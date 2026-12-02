(* shared helpers for the case drivers *)
(* Wall-clock time of one case (the cases of a driver run in parallel, so the
   CPU time of the process would mix them). *)
let case_timer f c cid =
  let t1 = Unix.gettimeofday () in
  let r = try Some (f c) with Failure m -> (Printf.printf "case %d FAIL: %s\n%!" cid m; None)
                            | e -> (Printf.printf "case %d EXN: %s\n%!" cid (Printexc.to_string e); None) in
  Printf.printf "case %d %s %.0fs\n%!" cid (if r = None then "failed" else "done") (Unix.gettimeofday () -. t1);
  r;;
(* The cases of a driver are independent: they are proved in parallel
   (shared/tools/par.ml), and the results are kept in the given order. *)
let run_cases name f cid_of cases =
  let rs = par_map_named name max_int (fun c -> case_timer f c (cid_of c)) cases in
  (* a case that failed in parallel is tried once more alone (see par.ml) *)
  let rs = map2 (fun c r -> if (match r with Some _ -> true | None -> false) || List.length cases < 2 then r else
      (Printf.printf "PARRETRY %s case %d: retrying alone\n%!" name (cid_of c);
       case_timer f c (cid_of c))) cases rs in
  let res = mapfilter (fun r -> match r with Some x -> x | None -> failwith "") rs in
  Printf.printf "%s: %d of %d cases proved\n%!" name (length res) (length cases);
  res;;
let check_case_thm (ri, th) =
  if hyp th <> [] || not (aconv (concl th) (EXCLUDED_ROW ri)) then failwith "check_case_thm" else (ri, th);;
