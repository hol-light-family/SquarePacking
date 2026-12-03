(* ========================================================================= *)
(* s(10) = 3 + sqrt(2)/2.                                                    *)
(*                                                                           *)
(* Upper bound: n10/upper.ml.  Lower bound: the six nonavoidance claims are  *)
(* found by the untrusted search n10/claims.py (run here, into temporary    *)
(* files) and replayed by shared/tools/nav.ml; n10/lower.ml combines them.   *)
(* ========================================================================= *)

needs "n10/upper.ml";;
needs "n10/lower.ml";;

(* run the search for one claim and replay its tree *)
let n10_quarter = mk_conj (mk_binop `(<=):real->real->bool` vc1 h_tm,
                           mk_binop `(<=):real->real->bool` vc2 h_tm);;
let n10_claim name objs quarter =
  let out = Filename.temp_file ("sq_n10_" ^ name) ".txt" in
  let cmd = Printf.sprintf "%s n10/claims.py %s %s%s --jobs %d" (sq_python ()) name out
              (if quarter then " --quarter" else "") (max 1 sq_domain_cap) in
  if Sys.command cmd <> 0 then failwith ("n10: the search failed for claim " ^ name);
  let t0 = Unix.gettimeofday () in
  let (th, _) = nav_replay out objs in
  (try Sys.remove out with Sys_error _ -> ());
  Printf.printf "n10: claim %s replayed in %.1f s\n%!" name (Unix.gettimeofday () -. t0);
  if quarter then NAV_SYM_EXTEND (NAV_CLOSE th n10_quarter) else NAV_CLOSE th `true`;;

(* the claims (n10/PROOF_STRUCTURE.md) *)
let CLAIM_U1 = n10_claim "U1" objs_U1 true;;
let CLAIM_U1V = NAV_MAP CLAIM_U1 ([vc2; vc1; vb; va], NSQ_SW, RSQ_SW_VEC) (nsq_disj PV1);;
let CLAIM_U2 = n10_claim "U2" objs_U2 false;;
let CLAIM_U3 = n10_claim "U3" objs_U3 false;;
let CLAIM_U4 = n10_claim "U4" objs_U4 false;;
let CLAIM_U5 = n10_claim "U5" objs_U5 false;;
let CLAIM_F = n10_claim "F" objs_F true;;

(* ten disjoint squares in normal form are impossible *)
let NO_TEN = final_false CLAIM_U1 CLAIM_U1V CLAIM_U2 CLAIM_U3 CLAIM_U4 CLAIM_U5 CLAIM_F;;

let LOWER10 = prove
 (`!t. packs 10 t ==> &3 + sqrt(&2) / &2 <= t`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `~(t < s) ==> s <= t`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`10`; `&3 + sqrt(&2) / &2`; `t:real`] PACKS_NSQ) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 10`] THEN STRIP_TAC THEN
  ACCEPT_TAC (PROVE_HYP (ASSUME HN_TM) (PROVE_HYP (ASSUME HD_TM) NO_TEN)));;

let PACKS_10 = prove
 (`forall t. packs 10 t <=> &3 + sqrt(&2) / &2 <= t`,
  GEN_TAC THEN EQ_TAC THEN REWRITE_TAC[LOWER10] THEN DISCH_TAC THEN
  MATCH_MP_TAC PACKS_MONO THEN EXISTS_TAC `&3 + sqrt(&2) / &2` THEN
  ASM_REWRITE_TAC[UPPER10]);;

let SQUARE_PACKING_SIDE_10 = prove
 (`square_packing_side 10 = &3 + sqrt(&2) / &2`,
  REWRITE_TAC[square_packing_side; PACKS_10] THEN
  MATCH_MP_TAC REAL_INF_UNIQUE THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MESON_TAC[REAL_LE_REFL; REAL_LT_IMP_LE]);;
