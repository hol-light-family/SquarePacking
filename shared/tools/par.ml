(* ========================================================================= *)
(* Parallel proof steps on OCaml 5 domains.                                 *)
(*                                                                           *)
(* par_map nd f xs (par_map_named name nd f xs) computes List.map f xs, with *)
(* the items run by a pool of sq_domain_cap - 1 worker domains and the       *)
(* caller (shared/tools/domains.ml); nd <= 1 means serially.  The kernel     *)
(* (fusion.ml) has no mutable state apart from the lists of constants,       *)
(* types, axioms and definitions, which only definitions change, so running  *)
(* proof steps in parallel cannot change what is proved, only how fast.      *)
(* The mapped functions must not make definitions.                           *)
(*                                                                           *)
(* Several derived tools of HOL Light keep global mutable state.  This file  *)
(* makes the following safe for parallel steps (for the code loaded after    *)
(* it):                                                                      *)
(*   - the parser (the type-variable counter of preterm.ml): parse_term and  *)
(*     parse_type take a lock; they also cache parsed quotations (below);    *)
(*   - the printer (one buffer per printer): string_of_term etc. take a lock;*)
(*   - MESON (global tables in module Meson): its entry points, SET_TAC and  *)
(*     SET_RULE take a lock;                                                 *)
(*   - Compute compsets (filled on lookup): par_local makes one per domain;  *)
(*   - shared memo tables of the project: locked_find, locked_replace, ...;  *)
(*     registries that number new objects: par_critical.                     *)
(* NLIN (shared/tools/nlin.ml) keeps its tables per domain.  Not made safe:  *)
(* the simplifier (simp.ml keeps its frames in one global ref, so two        *)
(* simplifications at once can raise Simp_abandon) and the uses of the       *)
(* printer inside HOL Light itself (e.g. the failure messages of REAL_ARITH  *)
(* and ARITH_RULE, which can then raise Invalid_argument).  So only whole    *)
(* proof steps run in parallel, never the subgoals of one tactic, and an     *)
(* item that fails in parallel is retried alone once the parallel phase is   *)
(* over: a failure caused by a race (which can only make a step fail, never  *)
(* prove something else) does not stop the build.  The log reports each     *)
(* parallel step (PARSTAT), each retry (PARRETRY) and any MESON call that    *)
(* bypassed the lock (PARWARN).                                              *)
(* ========================================================================= *)

needs "shared/tools/domains.ml";;
#load "unix.cma";;

(* A reentrant lock: the parser may be called again while it is held, e.g.  *)
(* by a function of par_local that parses.                                   *)
let par_parse_lock = Mutex.create ();;
let par_parse_owner = Atomic.make (-1);;
let par_with_parse_lock f =
  let me = (Domain.self () :> int) in
  if Atomic.get par_parse_owner = me then f () else begin
    Mutex.lock par_parse_lock;
    Atomic.set par_parse_owner me;
    let r = (try f () with e ->
               Atomic.set par_parse_owner (-1); Mutex.unlock par_parse_lock; raise e) in
    Atomic.set par_parse_owner (-1); Mutex.unlock par_parse_lock; r
  end;;

(* A cache of parsed quotations.  A quotation inside a function is parsed    *)
(* again at every call; the cache returns the term parsed before from the    *)
(* same string, provided that nothing that parsing depends on has changed    *)
(* since: the constants and types, the interface and overloading, the type   *)
(* abbreviations, implicit types, binders, prefixes, infixes and reserved    *)
(* words (compared by physical equality: each change makes a new list).      *)
(* Terms with invented type variables (?n) are not cached, since each parse  *)
(* invents new ones.  The parser is not part of the logical kernel: a term   *)
(* is just the statement to be proved.                                       *)
type par_parse_state = { ps_consts : (string * hol_type) list; ps_types : (string * int) list;
  ps_iface : (string * (string * hol_type)) list; ps_over : (string * hol_type) list;
  ps_abbr : (string * hol_type) list; ps_impl : (string * hol_type) list;
  ps_bind : string list; ps_pref : string list; ps_inf : (string * (int * string)) list;
  ps_res : string list; ps_icv : bool };;
let par_parse_state () = { ps_consts = constants (); ps_types = types ();
  ps_iface = !the_interface; ps_over = !the_overload_skeletons;
  ps_abbr = type_abbrevs (); ps_impl = !the_implicit_types;
  ps_bind = binders (); ps_pref = prefixes (); ps_inf = infixes ();
  ps_res = reserved_words (); ps_icv = !ignore_constant_varstruct };;
let par_same_state a b =
  a.ps_consts == b.ps_consts && a.ps_types == b.ps_types && a.ps_iface == b.ps_iface &&
  a.ps_over == b.ps_over && a.ps_abbr == b.ps_abbr && a.ps_impl == b.ps_impl &&
  a.ps_bind == b.ps_bind && a.ps_pref == b.ps_pref && a.ps_inf == b.ps_inf &&
  a.ps_res == b.ps_res && a.ps_icv = b.ps_icv;;
let par_hidden_gen = ref 0;;
let hide_constant = let f = hide_constant in fun c -> incr par_hidden_gen; f c;;
let unhide_constant = let f = unhide_constant in fun c -> incr par_hidden_gen; f c;;

let par_cache_lock = Mutex.create ();;
let par_cache_state = ref (par_parse_state (), 0);;
let par_term_cache : (string, term) Hashtbl.t = Hashtbl.create 10000;;
let par_type_cache : (string, hol_type) Hashtbl.t = Hashtbl.create 1000;;
let par_cache_enabled = ref true;;

(* under par_cache_lock: empty the caches if the parsing state has changed *)
let par_cache_check () =
  let (st, hg) = !par_cache_state in
  if not (hg = !par_hidden_gen) || not (par_same_state st (par_parse_state ())) then begin
    Hashtbl.reset par_term_cache; Hashtbl.reset par_type_cache;
    par_cache_state := (par_parse_state (), !par_hidden_gen)
  end;;

let par_invented ty = exists (fun v -> let n = dest_vartype v in n <> "" && n.[0] = '?') (tyvars ty);;

let par_cached tbl ok raw s =
  if not !par_cache_enabled then par_with_parse_lock (fun () -> raw s) else
  match Mutex.protect par_cache_lock (fun () ->
          par_cache_check (); Hashtbl.find_opt tbl s) with
    Some x -> x
  | None ->
      let st0 = Mutex.protect par_cache_lock (fun () -> fst !par_cache_state) in
      let x = par_with_parse_lock (fun () -> raw s) in
      if ok x then Mutex.protect par_cache_lock (fun () ->
          par_cache_check ();
          if fst !par_cache_state == st0 then Hashtbl.replace tbl s x);
      x;;

let parse_term = let f = parse_term in
  par_cached par_term_cache
    (fun tm -> not (exists par_invented (map type_of (variables tm @ frees tm))) &&
               not (can (find_term (fun t -> is_const t && par_invented (type_of t))) tm)) f;;
let parse_type = let f = parse_type in
  par_cached par_type_cache (fun ty -> not (par_invented ty)) f;;

let par_print_lock = Mutex.create ();;
let string_of_term = let f = string_of_term in
  fun t -> Mutex.protect par_print_lock (fun () -> f t);;
let string_of_type = let f = string_of_type in
  fun t -> Mutex.protect par_print_lock (fun () -> f t);;
let string_of_thm = let f = string_of_thm in
  fun t -> Mutex.protect par_print_lock (fun () -> f t);;

(* ------------------------------------------------------------------------- *)
(* The pool.  Worker k (1 <= k < par_max_slots) is a domain started once;   *)
(* the main domain is slot 0.  par_slot () is the slot of the caller.        *)
(* ------------------------------------------------------------------------- *)

let par_max_slots = 256;;
let par_slot_tbl = Array.make 4096 0;;
let par_slot () = par_slot_tbl.((Domain.self () :> int) land 4095);;

(* The minor heap of each domain: OCaml 5 collects the minor heaps of all     *)
(* domains together (stop the world), so small ones make many domains wait   *)
(* for each other.  4M words (32 MB) per domain gave 3x the speed of the     *)
(* default (256k words) on 96 domains.                                       *)
let par_minor_heap_words = ref 4194304;;
let par_set_minor_heap () =
  let g = Gc.get () in
  if g.Gc.minor_heap_size < !par_minor_heap_words then
    Gc.set { g with Gc.minor_heap_size = !par_minor_heap_words };;

(* The pool is a queue of tasks served by the workers.  A parallel step puts *)
(* its items on the queue and, while they are not all done, runs tasks from  *)
(* the queue itself (its own or others'), so parallel steps can be nested:   *)
(* a worker that reaches a parallel step inside a task helps with it.        *)
let par_lock = Mutex.create ();;
let par_wake = Condition.create ();;
let par_queue : (unit -> unit) Queue.t = Queue.create ();;
let par_workers = ref 0;;

let par_worker slot () =
  par_slot_tbl.((Domain.self () :> int) land 4095) <- slot;
  par_set_minor_heap ();
  Mutex.lock par_lock;
  while true do
    while Queue.is_empty par_queue do Condition.wait par_wake par_lock done;
    let task = Queue.pop par_queue in
    Mutex.unlock par_lock;
    (try task () with _ -> ());
    Mutex.lock par_lock
  done;;

let par_ensure_workers k =
  let k = min k (par_max_slots - 1) in
  while !par_workers < k do
    incr par_workers;
    ignore (Domain.spawn (par_worker !par_workers))
  done;;

(* Run the tasks (which must not raise) and return when all are done.       *)
let par_run_tasks (tasks : (unit -> unit) list) =
  let n = List.length tasks in
  let remaining = ref n in                    (* under par_lock *)
  let fin = Condition.create () in
  let wrap t () =
    (try t () with _ -> ());
    Mutex.lock par_lock;
    decr remaining;
    if !remaining = 0 then Condition.broadcast fin;
    Mutex.unlock par_lock in
  par_set_minor_heap ();
  Mutex.lock par_lock;
  par_ensure_workers (sq_domain_cap - 1);
  List.iter (fun t -> Queue.push (wrap t) par_queue; Condition.signal par_wake) tasks;
  while !remaining > 0 do
    if Queue.is_empty par_queue then Condition.wait fin par_lock
    else begin
      let task = Queue.pop par_queue in
      Mutex.unlock par_lock;
      (try task () with _ -> ());
      Mutex.lock par_lock
    end
  done;
  Mutex.unlock par_lock;;

(* Per-slot values, e.g. compsets: par_local mk is a function returning the  *)
(* value of the calling slot, made by mk () on its first use there (under    *)
(* the parse lock, since mk may parse).                                      *)
let par_local (mk : unit -> 'a) : unit -> 'a =
  let tbl = Array.make par_max_slots None in
  fun () -> let s = par_slot () in
    match tbl.(s) with
      Some v -> v
    | None -> let v = par_with_parse_lock mk in tbl.(s) <- Some v; v;;

let par_meson_sentinel = -1000000007;;

(* The core: the results (Ok/Error) and wall times of f on the items.         *)
(* MESON calls that bypass the lock below are detected (Meson.inferences is  *)
(* set to a sentinel during the outermost parallel step).                    *)
let par_depth = Atomic.make 0;;
let par_core (f : 'a -> 'b) (arr : 'a array) =
  let n = Array.length arr in
  let res = Array.make n None in
  let times = Array.make n 0.0 in
  let item i () =
    let t = Unix.gettimeofday () in
    res.(i) <- Some (try Ok (f arr.(i)) with e -> Error e);
    times.(i) <- Unix.gettimeofday () -. t in
  let outer = Atomic.fetch_and_add par_depth 1 = 0 in
  let saved_inf = !Meson.inferences in
  if outer then Meson.inferences := par_meson_sentinel;
  par_run_tasks (List.init n item);
  let meson = outer && !Meson.inferences <> par_meson_sentinel in
  if outer then Meson.inferences := saved_inf;
  ignore (Atomic.fetch_and_add par_depth (-1));
  (res, times, meson);;

let par_map_named (name : string) (nd : int) (f : 'a -> 'b) (items : 'a list) : 'b list =
  let arr = Array.of_list items in
  let n = Array.length arr in
  let nd = min (sq_ndomains nd) n in
  if nd <= 1 then List.map f items else begin
  let w0 = Unix.gettimeofday () in
  let (res, times, meson) = par_core f arr in
  if meson then Printf.printf "PARWARN %s: MESON was called during the parallel step\n%!" name;
  let imax = ref 0 in
  Array.iteri (fun i t -> if t > times.(!imax) then imax := i) times;
  Printf.printf "PARSTAT %s: %d items on %d domains, wall %.1fs, sum %.1fs, longest %.1fs (item %d)\n%!"
    name n nd (Unix.gettimeofday () -. w0) (Array.fold_left (+.) 0.0 times) times.(!imax) !imax;
  Array.to_list (Array.mapi (fun i r -> match r with
      Some (Ok x) -> x
    | Some (Error e) ->
        Printf.printf "PARRETRY %s item %d (failed in parallel: %s); retrying alone\n%!"
          name i (Printexc.to_string e);
        f arr.(i)
    | None -> failwith (name ^ ": missing result")) res)
  end;;

let par_map nd f items = par_map_named "par_map" nd f items;;

(* Memo tables shared by parallel steps: Hashtbl operations under one lock.  *)
(* (A value computed twice by two domains is the same theorem, so only the  *)
(* table operations themselves need the lock.)                               *)
let par_memo_lock = Mutex.create ();;
let locked_find tbl k = Mutex.protect par_memo_lock (fun () -> Hashtbl.find tbl k);;
let locked_mem tbl k = Mutex.protect par_memo_lock (fun () -> Hashtbl.mem tbl k);;
let locked_add tbl k v = Mutex.protect par_memo_lock (fun () -> Hashtbl.add tbl k v);;
let locked_replace tbl k v = Mutex.protect par_memo_lock (fun () -> Hashtbl.replace tbl k v);;

(* A reentrant lock for steps that update shared registries (e.g. new spec   *)
(* numbers): par_critical f runs f () while holding it.                      *)
let par_crit_lock = Mutex.create ();;
let par_crit_owner = Atomic.make (-1);;
let par_critical f =
  let me = (Domain.self () :> int) in
  if Atomic.get par_crit_owner = me then f () else begin
    Mutex.lock par_crit_lock;
    Atomic.set par_crit_owner me;
    let r = (try f () with e ->
               Atomic.set par_crit_owner (-1); Mutex.unlock par_crit_lock; raise e) in
    Atomic.set par_crit_owner (-1); Mutex.unlock par_crit_lock; r
  end;;

(* MESON keeps global tables (module Meson), so calls of MESON from         *)
(* several domains must not overlap: the MESON entry points (and SET_TAC and *)
(* SET_RULE, which call MESON) take a reentrant lock.  Each locked call puts *)
(* back the counter Meson.inferences as it found it, so that a MESON call    *)
(* that bypasses the lock during par_map is still reported (PARWARN).        *)
let par_meson_lock = Mutex.create ();;
let par_meson_owner = Atomic.make (-1);;
let par_meson f x =
  let me = (Domain.self () :> int) in
  if Atomic.get par_meson_owner = me then f x else begin
    Mutex.lock par_meson_lock;
    Atomic.set par_meson_owner me;
    let saved = !Meson.inferences in
    let fin () = Meson.inferences := saved; Atomic.set par_meson_owner (-1);
                 Mutex.unlock par_meson_lock in
    let r = (try f x with e -> fin (); raise e) in
    fin (); r
  end;;
let GEN_MESON_TAC = let f = GEN_MESON_TAC in
  fun min max step ths -> let t = f min max step ths in fun g -> par_meson t g;;
let ASM_MESON_TAC = let f = ASM_MESON_TAC in fun ths -> let t = f ths in fun g -> par_meson t g;;
let MESON_TAC = let f = MESON_TAC in fun ths -> let t = f ths in fun g -> par_meson t g;;
let MESON = let f = MESON in fun ths tm -> par_meson (f ths) tm;;
let SET_TAC = let f = SET_TAC in fun ths -> let t = f ths in fun g -> par_meson t g;;
let SET_RULE = let f = SET_RULE in fun tm -> par_meson f tm;;

(* Futures: par_future f starts f () on the pool and returns at once;        *)
(* par_force waits for the result (running pool tasks meanwhile).  A future  *)
(* that failed is redone in the calling domain once no other future is       *)
(* running, as for par_map.  Used for runs of independent top-level phrases: *)
(*   let A = par_future (fun () -> ...);;  let B = par_future (fun () -> ...);; *)
(*   let A = par_force A and B = par_force B;;                              *)
type 'a par_fut = { pf_f : unit -> 'a; mutable pf_res : ('a, exn) result option };;
let par_futures_running = ref 0;;                 (* under par_lock *)
let par_fut_done = Condition.create ();;
let par_future (f : unit -> 'a) : 'a par_fut =
  let fu = { pf_f = f; pf_res = None } in
  let task () =
    let r = (try Ok (f ()) with e -> Error e) in
    Mutex.lock par_lock;
    fu.pf_res <- Some r;
    decr par_futures_running;
    ignore (Atomic.fetch_and_add par_depth (-1));
    Condition.broadcast par_fut_done;
    Mutex.unlock par_lock in
  par_set_minor_heap ();
  Mutex.lock par_lock;
  par_ensure_workers (sq_domain_cap - 1);
  incr par_futures_running;
  ignore (Atomic.fetch_and_add par_depth 1);
  Queue.push task par_queue; Condition.signal par_wake;
  Mutex.unlock par_lock;
  fu;;
(* wait (helping with queued tasks) until cond () holds; under par_lock *)
let par_wait_until cond =
  while not (cond ()) do
    if Queue.is_empty par_queue then Condition.wait par_fut_done par_lock
    else begin
      let task = Queue.pop par_queue in
      Mutex.unlock par_lock;
      (try task () with _ -> ());
      Mutex.lock par_lock
    end
  done;;
let par_force (fu : 'a par_fut) : 'a =
  Mutex.lock par_lock;
  par_wait_until (fun () -> match fu.pf_res with None -> false | Some _ -> true);
  let r = fu.pf_res in
  (match r with Some (Error _) -> par_wait_until (fun () -> !par_futures_running = 0) | _ -> ());
  Mutex.unlock par_lock;
  match r with
    Some (Ok x) -> x
  | Some (Error e) ->
      Printf.printf "PARRETRY future (failed in parallel: %s); retrying alone\n%!" (Printexc.to_string e);
      fu.pf_f ()
  | None -> failwith "par_force";;

(* Definitions are not domain safe: the kernel checks that a new constant is *)
(* new and then adds it, so two definitions at once could both succeed for   *)
(* the same name.  So the definitional principles refuse to run while a      *)
(* parallel step is running (the item then fails and is redone alone).      *)
let par_no_def name =
  if Atomic.get par_depth > 0 then failwith (name ^ ": definition inside a parallel step");;
let new_constant = let f = new_constant in fun x -> par_no_def "new_constant"; f x;;
let new_type = let f = new_type in fun x -> par_no_def "new_type"; f x;;
let new_axiom = let f = new_axiom in fun x -> par_no_def "new_axiom"; f x;;
let new_basic_definition = let f = new_basic_definition in fun x -> par_no_def "new_basic_definition"; f x;;
let new_basic_type_definition = let f = new_basic_type_definition in
  fun x -> par_no_def "new_basic_type_definition"; f x;;
let new_definition = let f = new_definition in fun x -> par_no_def "new_definition"; f x;;
let new_specification = let f = new_specification in fun x -> par_no_def "new_specification"; f x;;
let new_recursive_definition = let f = new_recursive_definition in
  fun x -> par_no_def "new_recursive_definition"; f x;;
let new_type_definition = let f = new_type_definition in fun x -> par_no_def "new_type_definition"; f x;;
let new_inductive_definition = let f = new_inductive_definition in
  fun x -> par_no_def "new_inductive_definition"; f x;;
let define = let f = define in fun x -> par_no_def "define"; f x;;
let define_type = let f = define_type in fun x -> par_no_def "define_type"; f x;;
