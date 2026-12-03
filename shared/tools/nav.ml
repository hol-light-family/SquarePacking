(* ========================================================================= *)
(* Nonavoidance trees: the HOL replay of the trees found by the untrusted    *)
(* search shared/tools/nav_search.py.                                        *)
(*                                                                           *)
(* A claim: every closed unit square  rsq c1 c2 a b  (a, b >= 0,             *)
(* a^2 + b^2 = 1) inside the container [0,s]^2 (s = !nav_side) whose centre  *)
(* satisfies the region constraints meets one of a list of objects: a point  *)
(* (Npt), all points of a list (Nall), or a segment (Nseg).  The tree splits *)
(* the centre region (c1 <= m, c2 <= m, linear conditions such as c1 <= c2)  *)
(* and the directions (sectors between rational unit vectors, b <= a); at a  *)
(* leaf each inequality of an object is refuted in its negation by a linear  *)
(* combination of products of the cell constraints (Positivstellensatz      *)
(* certificates of degree 2, checked by REAL_POLY_CONV), possibly after a    *)
(* case split on one inequality of another object.  The search only finds    *)
(* the certificates; every step is checked here.                             *)
(* ========================================================================= *)

needs "shared/squares_rsq.ml";;
needs "shared/tools/nlin.ml";;
needs "shared/tools/par.ml";;

let IN_RSQ_VEC = prove
 (`forall x y c1 c2 a b.
     vector[x; y] IN rsq c1 c2 a b <=>
     (x - c1) * a + (y - c2) * b <= &1 / &2 /\ -- (&1 / &2) <= (x - c1) * a + (y - c2) * b /\
     (y - c2) * a - (x - c1) * b <= &1 / &2 /\ -- (&1 / &2) <= (y - c2) * a - (x - c1) * b`,
  REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;

(* For directions d0, d1 at an angle in (0, pi) and a unit vector (a,b) between them:
   the chord inequality. *)
let CHORD = prove
 (`forall a0 b0 a1 b1 a b.
     a0 * a0 + b0 * b0 = &1 /\ a1 * a1 + b1 * b1 = &1 /\ a * a + b * b = &1 /\
     &0 < a0 * b1 - b0 * a1 /\ &0 <= a0 * b - b0 * a /\ &0 <= b1 * a - a1 * b
     ==> &1 + a0 * a1 + b0 * b1 <= a * (a0 + a1) + b * (b0 + b1)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `p = a0 * b - b0 * a` THEN ABBREV_TAC `q = b1 * a - a1 * b` THEN
  ABBREV_TAC `d = a0 * b1 - b0 * a1` THEN ABBREV_TAC `c = a0 * a1 + b0 * b1` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `d * (a * (a0 + a1) + b * (b0 + b1)) = (p + q) * (&1 + c)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "q"; "d"; "c"] THEN
    UNDISCH_TAC `a0 * a0 + b0 * b0 = &1` THEN UNDISCH_TAC `a1 * a1 + b1 * b1 = &1` THEN
    CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN `d * d = p * p + q * q + &2 * p * q * c` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "q"; "d"; "c"] THEN
    UNDISCH_TAC `a0 * a0 + b0 * b0 = &1` THEN UNDISCH_TAC `a1 * a1 + b1 * b1 = &1` THEN
    UNDISCH_TAC `a * a + b * b = &1` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN `c * c + d * d = &1` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d"; "c"] THEN
    UNDISCH_TAC `a0 * a0 + b0 * b0 = &1` THEN UNDISCH_TAC `a1 * a1 + b1 * b1 = &1` THEN
    CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN `abs c <= &1` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `abs c <= &1 <=> -- &1 <= c /\ c <= &1`] THEN CONJ_TAC THEN
    NLIN_TAC[SQ_NONNEG `d:real`]; ALL_TAC] THEN
  SUBGOAL_THEN `d <= p + q` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `~(p + q < d) ==> d <= p + q`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p + q) * (p + q) < d * d` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`p:real`; `q:real`] REAL_LE_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p * q:real`; `&1 - c`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `d * (&1 + c) <= d * (a * (a0 + a1) + b * (b0 + b1))` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Convexity along a segment.                                                *)
(* ------------------------------------------------------------------------- *)

let RSQ_SEGMENT = prove
 (`forall x0 y0 x1 y1 t c1 c2 a b.
     vector[x0; y0] IN rsq c1 c2 a b /\ vector[x1; y1] IN rsq c1 c2 a b /\
     &0 <= t /\ t <= &1
     ==> vector[(&1 - t) * x0 + t * x1; (&1 - t) * y0 + t * y1] IN rsq c1 c2 a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN
  REWRITE_TAC[REAL_ARITH `abs x <= h <=> --h <= x /\ x <= h`] THEN STRIP_TAC THEN
  ABBREV_TAC `u0 = (x0 - c1) * a + (y0 - c2) * b` THEN
  ABBREV_TAC `v0 = (y0 - c2) * a - (x0 - c1) * b` THEN
  ABBREV_TAC `u1 = (x1 - c1) * a + (y1 - c2) * b` THEN
  ABBREV_TAC `v1 = (y1 - c2) * a - (x1 - c1) * b` THEN
  SUBGOAL_THEN
   `(((&1 - t) * x0 + t * x1) - c1) * a + (((&1 - t) * y0 + t * y1) - c2) * b =
      (&1 - t) * u0 + t * u1 /\
    (((&1 - t) * y0 + t * y1) - c2) * a - (((&1 - t) * x0 + t * x1) - c1) * b =
      (&1 - t) * v0 + t * v1` (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY EXPAND_TAC ["u0"; "v0"; "u1"; "v1"] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &1 - t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN NLIN_TAC[]);;


(* Squares meeting segments: the vertices of a square, and an edge crossing a segment. *)

let VERTEX_IN_RSQ = prove
 (`forall c1 c2 a b e f. a * a + b * b = &1 /\ abs e <= &1 / &2 /\ abs f <= &1 / &2
     ==> vector[c1 + e * a - f * b; c2 + e * b + f * a] IN rsq c1 c2 a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN
  SUBGOAL_THEN `((c1 + e * a - f * b) - c1) * a + ((c2 + e * b + f * a) - c2) * b = e /\
                ((c2 + e * b + f * a) - c2) * a - ((c1 + e * a - f * b) - c1) * b = f`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  UNDISCH_TAC `a * a + b * b = &1` THEN CONV_TAC REAL_RING);;

let SEG_CROSS = prove
 (`forall x1 y1 x2 y2 px py qx qy c1 c2 a b.
     vector[x1; y1] IN rsq c1 c2 a b /\ vector[x2; y2] IN rsq c1 c2 a b /\
     (qy - py) * (x1 - px) - (qx - px) * (y1 - py) <= &0 /\
     &0 <= (qy - py) * (x2 - px) - (qx - px) * (y2 - py) /\
     &0 < ((qy - py) * (x2 - px) - (qx - px) * (y2 - py)) -
          ((qy - py) * (x1 - px) - (qx - px) * (y1 - py)) /\
     &0 <= ((qx - px) * (x1 - px) + (qy - py) * (y1 - py)) *
           (((qy - py) * (x2 - px) - (qx - px) * (y2 - py)) -
            ((qy - py) * (x1 - px) - (qx - px) * (y1 - py))) -
           (((qx - px) * (x2 - px) + (qy - py) * (y2 - py)) -
            ((qx - px) * (x1 - px) + (qy - py) * (y1 - py))) *
           ((qy - py) * (x1 - px) - (qx - px) * (y1 - py)) /\
     ((qx - px) * (x1 - px) + (qy - py) * (y1 - py)) *
           (((qy - py) * (x2 - px) - (qx - px) * (y2 - py)) -
            ((qy - py) * (x1 - px) - (qx - px) * (y1 - py))) -
           (((qx - px) * (x2 - px) + (qy - py) * (y2 - py)) -
            ((qx - px) * (x1 - px) + (qy - py) * (y1 - py))) *
           ((qy - py) * (x1 - px) - (qx - px) * (y1 - py))
     <= ((qx - px) * (qx - px) + (qy - py) * (qy - py)) *
        (((qy - py) * (x2 - px) - (qx - px) * (y2 - py)) -
         ((qy - py) * (x1 - px) - (qx - px) * (y1 - py)))
     ==> exists t. &0 <= t /\ t <= &1 /\
                   vector[(&1 - t) * px + t * qx; (&1 - t) * py + t * qy] IN rsq c1 c2 a b`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `s1 = (qy - py) * (x1 - px) - (qx - px) * (y1 - py)` THEN
  ABBREV_TAC `s2 = (qy - py) * (x2 - px) - (qx - px) * (y2 - py)` THEN
  ABBREV_TAC `w1 = (qx - px) * (x1 - px) + (qy - py) * (y1 - py)` THEN
  ABBREV_TAC `w2 = (qx - px) * (x2 - px) + (qy - py) * (y2 - py)` THEN
  ABBREV_TAC `dd = (qx - px) * (qx - px) + (qy - py) * (qy - py)` THEN
  STRIP_TAC THEN
  ABBREV_TAC `mu = --s1 / (s2 - s1)` THEN
  SUBGOAL_THEN `&0 <= mu /\ mu <= &1 /\ s1 + mu * (s2 - s1) = &0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[REAL_LE_LDIV_EQ; ASSUME `&0 < s2 - s1`] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ; ASSUME `&0 < s2 - s1`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[(&1 - mu) * x1 + mu * x2; (&1 - mu) * y1 + mu * y2] IN rsq c1 c2 a b`
  MP_TAC THENL [MATCH_MP_TAC RSQ_SEGMENT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `w = w1 + mu * (w2 - w1)` THEN
  SUBGOAL_THEN `&0 < dd` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `~(dd = &0) /\ &0 <= dd ==> &0 < dd`) THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(qx - px) * (qx - px) = &0 /\ (qy - py) * (qy - py) = &0` MP_TAC THENL
       [MP_TAC(SPEC `qx - px:real` REAL_LE_SQUARE) THEN MP_TAC(SPEC `qy - py:real` REAL_LE_SQUARE) THEN
        UNDISCH_TAC `(qx - px) * (qx - px) + (qy - py) * (qy - py) = dd` THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ENTIRE] THEN STRIP_TAC] THEN
      UNDISCH_TAC `&0 < s2 - s1` THEN MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
      REWRITE_TAC[ASSUME `qx - px = &0`; ASSUME `qy - py = &0`] THEN REAL_ARITH_TAC;
      EXPAND_TAC "dd" THEN NLIN_TAC[SQ_NONNEG `qx - px:real`; SQ_NONNEG `qy - py:real`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= w /\ w <= dd` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `w * (s2 - s1) = w1 * (s2 - s1) - (w2 - w1) * s1` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN EXPAND_TAC "mu" THEN
      UNDISCH_TAC `&0 < s2 - s1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `~(x < y) ==> y <= x`) THEN DISCH_TAC THEN
    NLIN_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN EXISTS_TAC `w / dd` THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC EQ_IMP) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CONS_11] THEN
  (* both coordinates: the crossing point is p + (w/dd) (q - p) *)
  SUBGOAL_THEN `(qy - py) * (((&1 - mu) * x1 + mu * x2) - px) -
                (qx - px) * (((&1 - mu) * y1 + mu * y2) - py) = &0 /\
                (qx - px) * (((&1 - mu) * x1 + mu * x2) - px) +
                (qy - py) * (((&1 - mu) * y1 + mu * y2) - py) = w`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `s1 + mu * (s2 - s1) = &0` THEN MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
      CONV_TAC REAL_RING;
      EXPAND_TAC "w" THEN MAP_EVERY EXPAND_TAC ["w1"; "w2"] THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  ABBREV_TAC `zx = (&1 - mu) * x1 + mu * x2` THEN
  ABBREV_TAC `zy = (&1 - mu) * y1 + mu * y2` THEN
  UNDISCH_TAC `&0 < dd` THEN EXPAND_TAC "dd" THEN
  POP_ASSUM_LIST(fun ths -> MAP_EVERY MP_TAC (filter (fun th ->
     let c = concl th in is_eq c && (free_in `zx:real` c || free_in `zy:real` c) &&
       not (is_var (lhand c))) ths)) THEN
  CONV_TAC REAL_FIELD);;

let nav_r = `sqrt(&2)`;;
let NAV_R2 = prove(`sqrt(&2) * sqrt(&2) - &2 = &0`,
  SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_POS] THEN REAL_ARITH_TAC);;
let NAV_RLO = prove(`&7071 / &5000 <= sqrt(&2)`,
  MATCH_MP_TAC REAL_LE_RSQRT THEN CONV_TAC REAL_RAT_REDUCE_CONV);;
let NAV_RHI = prove(`sqrt(&2) <= &707107 / &500000`,
  MATCH_MP_TAC REAL_LE_LSQRT THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

(* directions from the tan-half-angle parameter t *)
let nav_dir t = let d = num 1 +/ t */ t in
  ((num 1 -/ t */ t) // d, (num 2 */ t) // d);;

let nav_mul_c = `( * ):real->real->real` and nav_add_c = `(+):real->real->real`
and nav_sub_c = `(-):real->real->real` and nav_le_c = `(<=):real->real->bool`
and nav_pow_c = `(pow):real->num->real` and nav_zero = `&0`
and nav_half = `&1 / &2` and nav_mhalf = `-- (&1 / &2)`
and nav_in_c = `(IN):real^2->(real^2->bool)->bool` and nav_vector_c = `vector:(real)list->real^2`
and nav_rsq_c = `rsq` and nav_real_ty = `:real`;;
let rmul x y = mk_binop nav_mul_c x y;;
let radd x y = mk_binop nav_add_c x y;;
let rsub x y = mk_binop nav_sub_c x y;;
let rle x y = mk_binop nav_le_c x y;;
let rr q = term_of_rat q;;
let va = `a:real` and vb = `b:real` and vc1 = `c1:real` and vc2 = `c2:real`;;
let nav_exact p q = if q =/ num 0 then rr p else radd (rr p) (rmul (rr q) nav_r);;

let sp_term (a0, b0) = rle nav_zero (rsub (rmul (rr a0) vb) (rmul (rr b0) va));;
let sq_term (a1, b1) = rle nav_zero (rsub (rmul (rr b1) va) (rmul (rr a1) vb));;
let CIRCLE_TM = `a * a + b * b = &1`;;

let NAV_NOT_SP = REAL_ARITH `forall am bm a b. ~(&0 <= am * b - bm * a) ==> &0 <= bm * a - am * b`;;
let nav_chord (a0, b0) (a1, b1) th_sp th_sq =
  let th = SPECL [rr a0; rr b0; rr a1; rr b1; va; vb] CHORD in
  let ants = conjuncts (lhand (concl th)) in
  let pieces = map (fun t ->
     if t = CIRCLE_TM then ASSUME CIRCLE_TM
     else if aconv t (concl th_sp) then th_sp
     else if aconv t (concl th_sq) then th_sq
     else EQT_ELIM (REAL_RAT_REDUCE_CONV t)) ants in
  MP th (end_itlist CONJ pieces);;

(* ------------------------------------------------------------------------- *)
(* The tree.                                                                 *)
(* ------------------------------------------------------------------------- *)

type navent = Navp of int * int * num | Navh of int * num | Navq of num | Navg of int * num
            | Navz | Navw of num;;
type navcert = { nc_ents : navent list; nc_q : ((int * int * int * int * int) * num) list };;
type navtree =
    Nav_t of num * navtree * navtree            (* sector split at t *)
  | Nav_x of term * navtree * navtree           (* c1 <= m | ~ *)
  | Nav_y of term * navtree * navtree           (* c2 <= m | ~ *)
  | Nav_g of term * navtree * navtree           (* &0 <= h | ~ *)
  | Nav_leaf of int * int * string list * navcert list
  | Nav_pair of int * int * int * int * int * string list * navcert list
  | Nav_chain of (int * int * int) list * (int * int) * string list * navcert list
  | Nav_empty of string list * navcert;;

let nav_parse toks =
  let toks = ref toks in
  let next () = match !toks with t :: r -> toks := r; t | [] -> failwith "nav: eof" in
  let int () = int_of_string (next ()) and rat () = nlin_rat (next ()) in
  let cert () =
    let nt = int () in
    let ents = List.init nt (fun _ ->
      match next () with
        "P" -> let i = int () in let j = int () in let c = rat () in Navp (i, j, c)
      | "H" -> let i = int () in let c = rat () in Navh (i, c)
      | "Q" -> let c = rat () in Navq c
      | "G" -> let i = int () in let c = rat () in Navg (i, c)
      | "Z" -> Navz
      | "W" -> let c = rat () in Navw c
      | s -> failwith ("nav_parse cert: " ^ s)) in
    let nq = int () in
    let q = List.init nq (fun _ ->
      let ex = int () in let ey = int () in let ea = int () in
      let eb = int () in let er = int () in let c = rat () in ((ex, ey, ea, eb, er), c)) in
    { nc_ents = ents; nc_q = q } in
  let names () = let n = int () in List.init n (fun _ -> next ()) in
  let rec certs () =
    match !toks with
      t :: _ when t <> "" && (t.[0] = '-' || (t.[0] >= '0' && t.[0] <= '9')) ->
        let c = cert () in c :: certs ()
    | _ -> [] in
  let rec tree () =
    match next () with
      "T" -> let m = rat () in let l = tree () in let h = tree () in Nav_t (m, l, h)
    | "X" -> let p = rat () in let q = rat () in let l = tree () in let h = tree () in
             Nav_x (nav_exact p q, l, h)
    | "Y" -> let p = rat () in let q = rat () in let l = tree () in let h = tree () in
             Nav_y (nav_exact p q, l, h)
    | "G" -> let cx = rat () in let cy = rat () in let ca = rat () in let cb = rat () in
             let p = rat () in let q = rat () in
             let hterm = radd (rmul (rr cx) vc1) (radd (rmul (rr cy) vc2)
                           (radd (rmul (rr ca) va) (radd (rmul (rr cb) vb) (nav_exact p q)))) in
             let l = tree () in let h = tree () in Nav_g (hterm, l, h)
    | "E" -> let ns = names () in Nav_empty (ns, cert ())
    | "D" -> let k1 = int () in let m1 = int () in let k2 = int () in let m2 = int () in
             let gi = int () in let ns = names () in
             Nav_pair (k1, m1, k2, m2, gi, ns, certs ())
    | "C" -> let n = int () in
             let steps = List.init n (fun _ -> let k = int () in let m = int () in let gi = int () in (k, m, gi)) in
             let kl = int () in let ml = int () in let ns = names () in
             Nav_chain (steps, (kl, ml), ns, certs ())
    | "L" -> let k = int () in let m = int () in let ns = names () in
             Nav_leaf (k, m, ns, certs ())
    | s -> failwith ("nav_parse: " ^ s) in
  (* header *)
  if next () <> "R" then failwith "nav_parse: header";
  let ne = int () in
  let edges = List.init ne (fun _ ->
    let g () = let p = rat () in let q = rat () in nav_exact p q in
    let cx = g () in let cy = g () in let c0 = g () in (cx, cy, c0)) in
  (edges, tree, (fun () -> !toks));;

let nav_read_file f =
  let ic = Stdlib.open_in f in
  let n = in_channel_length ic in
  let s = really_input_string ic n in Stdlib.close_in ic;
  filter (fun t -> t <> "")
    (String.split_on_char ' ' (String.map (fun c -> if c = '\n' then ' ' else c) s));;

(* ------------------------------------------------------------------------- *)
(* Certificate check.                                                        *)
(* ------------------------------------------------------------------------- *)

let mono_term (ex, ey, ea, eb, er) c =
  let pw v k = if k = 0 then [] else [mk_binop nav_pow_c v (mk_small_numeral k)] in
  itlist rmul (pw vc1 ex @ pw vc2 ey @ pw va ea @ pw vb eb @ pw nav_r er) (rr c);;

(* each fact is put in polynomial normal form once per domain *)
let nav_norm_tbl = par_local (fun () -> (Hashtbl.create 10000 : (term, thm) Hashtbl.t));;
let nav_norm (k, th) =
  let tbl = nav_norm_tbl () in
  let c = concl th in
  let th' = try Hashtbl.find tbl c with Not_found ->
    let r = if k = Neq then CONV_RULE (LAND_CONV REAL_POLY_CONV) th
            else CONV_RULE (RAND_CONV REAL_POLY_CONV) th in
    Hashtbl.replace tbl c r; r in
  (k, th');;

(* nlin_check_at (shared/tools/nlin.ml), with the term constants made once *)
let nav_lt_c = `(<):real->real->bool`;;
let nav_check_at fact cert =
  let scaled = map (fun (i,c) ->
    let (k,th) = fact i in
    let ct = term_of_rat c in
    match k with
      Neq -> (Neq, SPEC ct (MATCH_MP NLIN_SCALE_EQ th))
    | Nge -> let pos = EQT_ELIM(REAL_RAT_REDUCE_CONV(mk_binop nav_le_c real_zero ct)) in
             (Nge, MATCH_MP NLIN_SCALE_GE (CONJ pos th))
    | Ngt -> let pos = EQT_ELIM(REAL_RAT_REDUCE_CONV(mk_binop nav_lt_c real_zero ct)) in
             (Ngt, MATCH_MP NLIN_SCALE_GT (CONJ pos th))) cert in
  let add (k1,t1) (k2,t2) =
    let c = CONJ t1 t2 in
    match k1,k2 with
      Nge,Nge -> (Nge, MATCH_MP NLIN_ADD_GE c)
    | Ngt,Nge -> (Ngt, MATCH_MP NLIN_ADD_GT c)
    | Nge,Ngt -> (Ngt, MATCH_MP NLIN_ADD_GT2 c)
    | Ngt,Ngt -> (Ngt, MATCH_MP NLIN_ADD_GT (CONJ t1 (MATCH_MP REAL_LT_IMP_LE t2)))
    | Nge,Neq -> (Nge, MATCH_MP NLIN_ADD_EQ c)
    | Ngt,Neq -> (Ngt, MATCH_MP NLIN_ADD_EQ2 c)
    | Neq,Nge -> (Nge, MATCH_MP NLIN_ADD_EQ (CONJ t2 t1))
    | Neq,Ngt -> (Ngt, MATCH_MP NLIN_ADD_EQ2 (CONJ t2 t1))
    | Neq,Neq -> (Neq, MATCH_MP NLIN_EQ_EQ c) in
  let (k,th) = end_itlist add scaled in
  let th' = CONV_RULE (RAND_CONV REAL_POLY_CONV) (if k = Neq then
              CONV_RULE (LAND_CONV REAL_POLY_CONV) th else th) in
  EQ_MP (REAL_RAT_REDUCE_CONV (concl th')) th';;

let nav_check hf extra cert =
  let facts = ref [] and cf = ref [] and n = ref 0 in
  let add f c = facts := (!n, nav_norm f) :: !facts; cf := (!n, c) :: !cf; incr n in
  let hom = List.exists (function Navz -> true | _ -> false) cert.nc_ents in
  (match extra with Some f when not hom -> add f (num 1) | _ -> ());
  List.iter (fun e -> match e with
      Navz -> ()
    | Navw c -> (match extra with Some f -> add f c | None -> failwith "nav: W without goal")
    | Navg (i, c) -> (match extra with
          Some f -> (match mul_facts f hf.(i) with Some p -> add p c | None -> failwith "mul")
        | None -> failwith "nav: goal product without goal")
    | Navp (i, j, c) -> (match mul_facts hf.(i) hf.(j) with Some f -> add f c | None -> failwith "mul")
    | Navh (i, c) -> add hf.(i) c
    | Navq c -> add (fact_of_thm (ASSUME CIRCLE_TM)) c) cert.nc_ents;
  if cert.nc_q <> [] then begin
    let q = end_itlist radd (map (fun (m, c) -> mono_term m c) cert.nc_q) in
    add (Neq, SPEC q (MATCH_MP REAL_EQ_MUL0 NAV_R2)) (num (-1))
  end;
  let fa = !facts in
  nav_check_at (fun i -> assoc i fa) (rev !cf);;

let nav_point_goals (x, y) =
  let dx = rsub x vc1 and dy = rsub y vc2 in
  let u = radd (rmul dx va) (rmul dy vb) and v = rsub (rmul dy va) (rmul dx vb) in
  let h = nav_half and mh = nav_mhalf in
  [rle u h; rle mh u; rle v h; rle mh v];;

let nav_member (x, y) ths =
  EQ_MP (SYM (SPECL [x; y; vc1; vc2; va; vb] IN_RSQ_VEC)) (end_itlist CONJ ths);;

let rec nav_disj_intro tms k th =
  match tms with
    [_] -> th
  | t :: rest -> if k = 0 then DISJ1 th (list_mk_disj rest)
                 else DISJ2 t (nav_disj_intro rest (k - 1) th)
  | [] -> failwith "nav_disj_intro";;

type navobj = Npt of term * term | Nall of (term * term) list
            | Nseg of (term * term) * (term * term);;

let nav_mem_term (x, y) =
  mk_comb (mk_comb (nav_in_c, mk_comb (nav_vector_c, mk_list ([x; y], nav_real_ty))),
           list_mk_comb (nav_rsq_c, [vc1; vc2; va; vb]));;
(* vector [x; y] with canonical coordinates *)
let nav_vector_c = `vector:(real)list->real^2`;;
let VEC2_CANON_CONV t =
  if is_comb t && rator t = nav_vector_c then
    RAND_CONV (COMB2_CONV (RAND_CONV REAL_POLY_CONV)
                 (COMB2_CONV (RAND_CONV REAL_POLY_CONV) ALL_CONV)) t
  else failwith "VEC2_CANON_CONV";;
let VEC_CANON_RULE = CONV_RULE (ONCE_DEPTH_CONV VEC2_CANON_CONV);;

let nav_seg_vec (px, py) (qx, qy) t =
  (radd (rmul (rsub `&1` t) px) (rmul t qx), radd (rmul (rsub `&1` t) py) (rmul t qy));;
let nav_obj_term ob = match ob with
    Npt (x, y) -> nav_mem_term (x, y)
  | Nall ps -> list_mk_conj (map nav_mem_term ps)
  | Nseg (p, q) ->
      let t = `t:real` in
      mk_exists (t, list_mk_conj [`&0 <= t`; `t <= &1`; nav_mem_term (nav_seg_vec p q t)]);;

(* the vertices of the square, as in VERTEX_IN_RSQ, and the directed edges *)
let nav_verts = [(num (-1) // num 2, num (-1) // num 2); (num 1 // num 2, num (-1) // num 2);
                 (num 1 // num 2, num 1 // num 2); (num (-1) // num 2, num 1 // num 2)];;
let nav_edges = [(0, 1); (1, 2); (2, 3); (3, 0); (1, 0); (2, 1); (3, 2); (0, 3)];;
let nav_vertex (e, f) =
  (radd vc1 (rsub (rmul (rr e) va) (rmul (rr f) vb)), radd vc2 (radd (rmul (rr e) vb) (rmul (rr f) va)));;
let nav_vertex_th (e, f) =
  let th = SPECL [vc1; vc2; va; vb; rr e; rr f] VERTEX_IN_RSQ in
  let ants = conjuncts (lhand (concl th)) in
  MP th (end_itlist CONJ (map (fun t -> if t = CIRCLE_TM then ASSUME t
                                         else EQT_ELIM (REAL_RAT_REDUCE_CONV t)) ants));;
let nav_cross_th (p, q) ei =
  let (i, j) = el ei nav_edges in
  let vi = el i nav_verts and vj = el j nav_verts in
  let (x1, y1) = nav_vertex vi and (x2, y2) = nav_vertex vj in
  let th = SPECL [x1; y1; x2; y2; fst p; snd p; fst q; snd q; vc1; vc2; va; vb] SEG_CROSS in
  (th, nav_vertex_th vi, nav_vertex_th vj);;

(* the goals of an object in a mode, and the proof of the disjunct from their theorems *)
let nav_mode_goals ob mode =
  match ob, mode with
    Npt (x, y), -1 -> nav_point_goals (x, y)
  | Nall ps, -1 -> List.concat (map nav_point_goals ps)
  | Nseg (p, q), m when m >= 100 -> nav_point_goals (if m = 100 then p else q)
  | Nseg (p, q), e ->
      let (th, _, _) = nav_cross_th (p, q) e in
      let ants = conjuncts (lhand (concl th)) in
      List.filteri (fun i _ -> i >= 2) ants
  | _ -> failwith "nav_mode_goals";;

let rec nav_groups l = match l with
    a :: b :: c :: d :: r -> [a; b; c; d] :: nav_groups r | [] -> [] | _ -> failwith "groups";;

let nav_obj_proof ob mode ths =
  match ob, mode with
    Npt (x, y), -1 -> nav_member (x, y) ths
  | Nall ps, -1 -> end_itlist CONJ (map2 nav_member ps (nav_groups ths))
  | Nseg (p, q), m when m >= 100 ->
      let pt = if m = 100 then p else q in
      let mem = nav_member pt ths in
      let tv = if m = 100 then `&0` else `&1` in
      let inst = nav_mem_term (nav_seg_vec p q tv) in
      let eq = ONCE_DEPTH_CONV VEC2_CANON_CONV inst in
      let mem' = CONV_RULE (ONCE_DEPTH_CONV VEC2_CANON_CONV) mem in
      let m2 = EQ_MP (SYM eq) mem' in
      let n0 = EQT_ELIM (REAL_RAT_REDUCE_CONV (rle `&0` tv))
      and n1 = EQT_ELIM (REAL_RAT_REDUCE_CONV (rle tv `&1`)) in
      EXISTS (nav_obj_term ob, tv) (end_itlist CONJ [n0; n1; m2])
  | Nseg (p, q), e ->
      let (th, v1, v2) = nav_cross_th (p, q) e in
      MP th (end_itlist CONJ (v1 :: v2 :: ths))
  | _ -> failwith "nav_obj_proof";;

(* ------------------------------------------------------------------------- *)
(* Replay: |- disjunction, under the claim hypotheses.  Subtrees above depth *)
(* nav_par_depth are proved in parallel (par.ml futures).                    *)
(* ------------------------------------------------------------------------- *)

let nav_par_min = ref 8;;
let rec nav_size t = match t with
    Nav_t (_, l, h) | Nav_x (_, l, h) | Nav_y (_, l, h) | Nav_g (_, l, h) -> nav_size l + nav_size h
  | _ -> 1;;

let rec nav_prove objs disj env sec nc depth t =
  let get nm = try assoc nm env with Not_found -> failwith ("nav: hyp " ^ nm) in
  let both f1 f2 =
    let big = match t with
        Nav_t (_, l, h) | Nav_x (_, l, h) | Nav_y (_, l, h) | Nav_g (_, l, h) ->
          nav_size l >= !nav_par_min && nav_size h >= !nav_par_min
      | _ -> false in
    if big then
      let fu = par_future f1 in let th2 = f2 () in (par_force fu, th2)
    else let th1 = f1 () in (th1, f2 ()) in
  match t with
    Nav_t (tm, lo, hi) ->
      let (d0, d1) = sec in
      let dm = nav_dir tm in
      let ct = sp_term dm in
      let lo_th = MP (SPECL [rr (fst dm); rr (snd dm); va; vb] NAV_NOT_SP) (ASSUME (mk_neg ct)) in
      let hi_th = ASSUME ct in
      let sp0 = get "sp" and sq1 = get "sq" in
      let env_lo = ("sq", lo_th) :: ("ch", nav_chord d0 dm sp0 lo_th) ::
                   filter (fun (n, _) -> n <> "sq" && n <> "ch") env in
      let env_hi = ("sp", hi_th) :: ("ch", nav_chord dm d1 hi_th sq1) ::
                   filter (fun (n, _) -> n <> "sp" && n <> "ch") env in
      let (th_lo, th_hi) =
        both (fun () -> nav_prove objs disj env_lo (d0, dm) nc (depth + 1) lo)
             (fun () -> nav_prove objs disj env_hi (dm, d1) nc (depth + 1) hi) in
      DISJ_CASES (SPEC ct EXCLUDED_MIDDLE) th_hi th_lo
  | Nav_g (h, lo, hi) ->
      let ct = rle nav_zero h in
      let name = "s" ^ string_of_int nc in
      let (th_lo, th_hi) =
        both (fun () -> nav_prove objs disj ((name, ASSUME ct) :: env) sec (nc + 1) (depth + 1) lo)
             (fun () -> nav_prove objs disj ((name, ASSUME (mk_neg ct)) :: env) sec (nc + 1) (depth + 1) hi) in
      DISJ_CASES (SPEC ct EXCLUDED_MIDDLE) th_lo th_hi
  | Nav_x (m, lo, hi) | Nav_y (m, lo, hi) ->
      let v = match t with Nav_x _ -> vc1 | _ -> vc2 in
      let ct = rle v m in
      let name = "s" ^ string_of_int nc in
      let (th_lo, th_hi) =
        both (fun () -> nav_prove objs disj ((name, ASSUME ct) :: env) sec (nc + 1) (depth + 1) lo)
             (fun () -> nav_prove objs disj ((name, ASSUME (mk_neg ct)) :: env) sec (nc + 1) (depth + 1) hi) in
      DISJ_CASES (SPEC ct EXCLUDED_MIDDLE) th_lo th_hi
  | Nav_empty (names, cert) ->
      let hf = Array.of_list (map (fun nm -> fact_of_thm (get nm)) names) in
      CONTR (list_mk_disj disj) (nav_check hf None cert)
  | Nav_pair (k1, m1, k2, m2, gi, names, certs) ->
      let base = map (fun nm -> fact_of_thm (get nm)) names in
      let o1 = el k1 objs and o2 = el k2 objs in
      let g1 = nav_mode_goals o1 m1 and g2 = nav_mode_goals o2 m2 in
      let g = el gi g1 in
      let n1 = length g1 - 1 in
      let c1 = List.filteri (fun i _ -> i < n1) certs and c2 = List.filteri (fun i _ -> i >= n1) certs in
      if length c2 <> length g2 then failwith "nav: pair certificate count";
      let prove_goals hf gs cs =
        map2 (fun g c -> CCONTR g (nav_check hf (Some (fact_of_thm (ASSUME (mk_neg g)))) c)) gs cs in
      let hyes = Array.of_list (base @ [fact_of_thm (ASSUME g)]) in
      let ths1 = prove_goals hyes (List.filteri (fun i _ -> i <> gi) g1) c1 in
      let ths1 = List.filteri (fun i _ -> i < gi) ths1 @ [ASSUME g] @ List.filteri (fun i _ -> i >= gi) ths1 in
      let th_yes = nav_disj_intro disj k1 (nav_obj_proof o1 m1 ths1) in
      let hno = Array.of_list (base @ [fact_of_thm (ASSUME (mk_neg g))]) in
      let ths2 = prove_goals hno g2 c2 in
      let th_no = nav_disj_intro disj k2 (nav_obj_proof o2 m2 ths2) in
      DISJ_CASES (SPEC g EXCLUDED_MIDDLE) th_yes th_no
  | Nav_chain (steps, (kl, ml), names, certs) ->
      let base = map (fun nm -> fact_of_thm (get nm)) names in
      let prove_goals hf gs cs =
        map2 (fun g c -> CCONTR g (nav_check hf (Some (fact_of_thm (ASSUME (mk_neg g)))) c)) gs cs in
      let take n l = List.filteri (fun i _ -> i < n) l and drop n l = List.filteri (fun i _ -> i >= n) l in
      let rec go steps ext certs =
        match steps with
          [] ->
            let ob = el kl objs in
            let gs = nav_mode_goals ob ml in
            if length certs <> length gs then failwith "nav: chain certificate count";
            let ths = prove_goals (Array.of_list (base @ ext)) gs certs in
            nav_disj_intro disj kl (nav_obj_proof ob ml ths)
        | (k, m, gi) :: rest ->
            let ob = el k objs in
            let gs = nav_mode_goals ob m in
            let g = el gi gs in
            let n = length gs - 1 in
            let cy = take n certs and crest = drop n certs in
            let hyes = Array.of_list (base @ ext @ [fact_of_thm (ASSUME g)]) in
            let ths = prove_goals hyes (List.filteri (fun i _ -> i <> gi) gs) cy in
            let ths = take gi ths @ [ASSUME g] @ drop gi ths in
            let th_yes = nav_disj_intro disj k (nav_obj_proof ob m ths) in
            let th_no = go rest (ext @ [fact_of_thm (ASSUME (mk_neg g))]) crest in
            DISJ_CASES (SPEC g EXCLUDED_MIDDLE) th_yes th_no in
      go steps [] certs
  | Nav_leaf (k, mode, names, certs) ->
      let hf = Array.of_list (map (fun nm -> fact_of_thm (get nm)) names) in
      let ob = el k objs in
      let goals = nav_mode_goals ob mode in
      if length certs <> length goals then failwith "nav: certificate count";
      let ths = map2 (fun g c ->
          CCONTR g (nav_check hf (Some (fact_of_thm (ASSUME (mk_neg g)))) c)) goals certs in
      nav_disj_intro disj k (nav_obj_proof ob mode ths);;

let NAV_AB1 = prove
 (`forall a b. a * a + b * b = &1 ==> a <= &1 /\ b <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `~(&1 < x) ==> x <= &1`) THEN DISCH_TAC THEN
  NLIN_TAC[SQ_NONNEG `a:real`; SQ_NONNEG `b:real`]);;
let NAV_T45 = prove
 (`forall a b. a * a + b * b = &1 ==> a + b <= sqrt(&2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
  MP_TAC(SPEC `a - b:real` REAL_LE_SQUARE) THEN
  UNDISCH_TAC `a * a + b * b = &1` THEN REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;
(* the container side (a term in sqrt 2) *)
let nav_side = ref `&3 + sqrt(&2) / &2`;;
let nav_claim_base () =
  let s = !nav_side in
  let hab = `(a + b) / &2` in
  [ "a0", `&0 <= a`; "b0", `&0 <= b`;
    "wL", rle hab vc1; "wR", rle vc1 (rsub s hab);
    "wB", rle hab vc2; "wT", rle vc2 (rsub s hab) ];;

(* nav_replay file objs: the theorem
     a^2+b^2 = 1, a,b >= 0, walls, region edges |- disjunction of the objects *)
let nav_replay file objs =
  let (edges, tree, rest) = nav_parse (nav_read_file file) in
  let t = tree () in
  if rest () <> [] then failwith "nav_replay: trailing tokens";
  let es = List.mapi (fun i (cx, cy, c0) ->
    ("e" ^ string_of_int i, rle `&0` (radd (rmul cx vc1) (radd (rmul cy vc2) c0)))) edges in
  let disj = map nav_obj_term objs in
  let d0 = nav_dir (num 0) and d1 = nav_dir (num 1) in
  let sp = ASSUME (sp_term d0) and sq = ASSUME (sq_term d1) in
  let env = map (fun (n, t) -> (n, ASSUME t)) (nav_claim_base () @ es) @
            ["rlo", NAV_RLO; "rhi", NAV_RHI; "sp", sp; "sq", sq; "ch", nav_chord d0 d1 sp sq;
             "a1", CONJUNCT1 (UNDISCH (SPEC_ALL NAV_AB1)); "b1", CONJUNCT2 (UNDISCH (SPEC_ALL NAV_AB1));
             "t45", UNDISCH (SPEC_ALL NAV_T45)] in
  let th = nav_prove objs disj env (d0, d1) (length edges) 0 t in
  let th = PROVE_HYP (MP (REAL_ARITH `&0 <= b ==> &0 <= &1 * b - &0 * a`) (ASSUME `&0 <= b`)) th in
  let th = PROVE_HYP (MP (REAL_ARITH `&0 <= a ==> &0 <= &1 * a - &0 * b`) (ASSUME `&0 <= a`)) th in
  (th, map snd es);;
