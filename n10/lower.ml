(* ========================================================================= *)
(* n = 10, lower bound: the points and claims, and the argument.             *)
(*                                                                           *)
(* The points of Stromquist's proof (n10/PROOF_STRUCTURE.md), the objects of *)
(* the six nonavoidance claims (in the order of n10/claims.py), the closure  *)
(* of a replayed tree to  !c1 c2 a b. nsq s c1 c2 a b ==> disjunction, the   *)
(* symmetries, and the ownership argument: the H-box meets the segment       *)
(* (2,1)-(2.12,0.9) (hlemma_core), its seven images, and the contradiction   *)
(* (final_false).                                                            *)
(* ========================================================================= *)

needs "n10/lower_lib.ml";;
needs "shared/tools/nav.ml";;

let s_tm = `&3 + sqrt(&2) / &2`;;
let canon t = rhs (concl (REAL_POLY_CONV t));;
let sub_s t = canon (mk_binop `(-):real->real->real` s_tm t);;
let h_tm = canon `(&3 + sqrt(&2) / &2) / &2`;;
let ptv x y = (canon x, canon y);;

let pA = ptv `&1` `&1` and pB = ptv `&97 / &100` h_tm and pC = (canon `&1`, sub_s `&1`)
and pD = (h_tm, sub_s `&97 / &100`) and pE = (sub_s `&1`, sub_s `&1`)
and pF = (sub_s `&97 / &100`, h_tm) and pG = (sub_s `&1`, canon `&1`)
and pH = (h_tm, canon `&97 / &100`) and pI = (canon `&7 / &5`, h_tm)
and pJ = (sub_s `&7 / &5`, h_tm) and pIv = (h_tm, canon `&7 / &5`)
and pJv = (h_tm, sub_s `&7 / &5`) and pBp = (canon `&3 / &4`, sub_s `&49 / &25`)
and pAp = ptv `&1` `&787 / &1000` and pApp = ptv `&6 / &5` `&1`
and pHp = ptv `&2` `&1` and pO = (h_tm, h_tm);;

let segpts (x0, y0) (x1, y1) n =
  List.init (n + 1) (fun k ->
    let t = rr (num k // num n) in
    (canon (radd (rmul (rsub `&1` t) x0) (rmul t x1)), canon (radd (rmul (rsub `&1` t) y0) (rmul t y1))));;

let pSig1 = ptv `&53 / &25` `&9 / &10`;;
let sig_base = [ (pHp, pSig1); ((sub_s `&2`, canon `&1`), (sub_s `&53 / &25`, canon `&9 / &10`)) ];;
let sig_maps = [ (fun (x, y) -> (x, y)); (fun (x, y) -> (y, x));
                 (fun (x, y) -> (x, sub_s y)); (fun (x, y) -> (sub_s y, x)) ];;
let sigs = List.concat (map (fun (p, q) -> map (fun f -> (f p, f q)) sig_maps) sig_base);;

let P1 = [pA; pB; pC; pD; pE; pF; pG; pH; pI; pJ];;
let both = [pI; pJ; pIv; pJv];;
let objs_U1 = map (fun (x, y) -> Npt (x, y)) P1;;
let objs_U2 = map (fun (x, y) -> Npt (x, y)) ([pA; pBp; pC; pD; pE; pF; pG; pH] @ both);;
let objs_U3 = map (fun (x, y) -> Npt (x, y)) ([pAp; pApp; pBp; pC; pD; pE; pF; pG; pH] @ both);;
let objs_U4 = map (fun (x, y) -> Npt (x, y)) ([pA; pApp; pBp; pC; pD; pE; pF; pG; pHp] @ both);;
let objs_U5 = map (fun (x, y) -> Npt (x, y)) ([pB; pBp; pC; pD; pE; pF; pG] @ both) @
              [Nseg (pAp, pA); Nseg (pHp, pSig1)];;
let objs_F = map (fun (x, y) -> Npt (x, y)) [pA; pB; pC; pD; pE; pF; pG; pH; pO] @
             map (fun (p, q) -> Nall [p; q]) sigs;;

(* ------------------------------------------------------------------------- *)
(* From a replayed tree to  |- !c1 c2 a b. nsq s c1 c2 a b /\ R ==> disj.    *)
(* ------------------------------------------------------------------------- *)

let NAV_CLOSE th rtm =
  let gl = list_mk_forall ([vc1; vc2; va; vb],
             mk_imp ((if rtm = `true` then list_mk_comb (`nsq`, [s_tm; vc1; vc2; va; vb])
                      else mk_conj (list_mk_comb (`nsq`, [s_tm; vc1; vc2; va; vb]), rtm)),
                     concl th)) in
  let th' = itlist DISCH (hyp th) th in
  prove (gl, REPEAT GEN_TAC THEN REWRITE_TAC[nsq] THEN STRIP_TAC THEN
             MP_TAC th' THEN REPEAT (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
             REWRITE_TAC[]);;

(* th: |- d1 \/ ... \/ dn, each di among the disjuncts of tgt: |- tgt *)
let DISJ_SUBSET th tgt =
  let ts = disjuncts tgt in
  let rec go th =
    let c = concl th in
    if is_disj c then
      DISJ_CASES th (go (ASSUME (lhand c))) (go (ASSUME (rand c)))
    else
      let k = try index c ts with Failure _ ->
        failwith ("DISJ_SUBSET: " ^ string_of_term c) in
      nav_disj_intro ts k th in
  go th;;

let RSQ_RXY_VEC = prove
 (`forall m x y c1 c2 a b.
     vector[x; y] IN rsq (m - c1) (m - c2) a b <=> vector[m - x; m - y] IN rsq c1 c2 a b`,
  REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;
let NSQ_RXY = prove
 (`forall m c1 c2 a b. nsq m c1 c2 a b ==> nsq m (m - c1) (m - c2) a b`,
  REWRITE_TAC[nsq] THEN REAL_ARITH_TAC);;

(* qth: |- !c1 c2 a b. nsq s c1 c2 a b /\ c1 <= h /\ c2 <= h ==> D, D invariant under
   the reflections x -> s - x and y -> s - y:  |- !c1 c2 a b. nsq s c1 c2 a b ==> D *)
let NAV_SYM_EXTEND qth =
  let d = rand (snd (strip_forall (concl qth))) in
  let le x y = mk_binop `(<=):real->real->bool` x y in
  let ms x = mk_binop `(-):real->real->real` s_tm x in
  let gl = list_mk_forall ([vc1; vc2; va; vb],
             mk_imp (list_mk_comb (`nsq`, [s_tm; vc1; vc2; va; vb]), d)) in
  let case (args, nth, rw) =
    MP_TAC (SPECL args qth) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[nth] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN (fun th -> ACCEPT_TAC (DISJ_SUBSET (VEC_CANON_RULE (ONCE_REWRITE_RULE [rw] th)) d)) in
  prove (gl,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC (le vc1 h_tm) THEN ASM_CASES_TAC (le vc2 h_tm) THENL
     [MATCH_MP_TAC (SPEC_ALL qth) THEN ASM_REWRITE_TAC[];
      case ([vc1; ms vc2; vb; va], NSQ_RY, RSQ_RY_VEC);
      case ([ms vc1; vc2; vb; va], NSQ_RX, RSQ_RX_VEC);
      case ([ms vc1; ms vc2; va; vb], NSQ_RXY, RSQ_RXY_VEC)]);;

(* ------------------------------------------------------------------------- *)
(* The ownership argument.                                                   *)
(* ------------------------------------------------------------------------- *)

let vC1 = `C1:num->real` and vC2 = `C2:num->real` and vA = `A:num->real` and vB = `B:num->real`;;
let sq_of i = list_mk_comb (`rsq`, [mk_comb (vC1, i); mk_comb (vC2, i); mk_comb (vA, i); mk_comb (vB, i)]);;
let mem_of (x, y) i =
  mk_comb (mk_comb (`(IN):real^2->(real^2->bool)->bool`,
    mk_comb (`vector:(real)list->real^2`, mk_list ([x; y], `:real`))), sq_of i);;

let HN_TM = `!i. i < 10 ==> nsq (&3 + sqrt(&2) / &2) (C1 i) (C2 i) (A i) (B i)`;;
let HD_TM = `!i j. i < 10 /\ j < 10 /\ ~(i = j)
               ==> DISJOINT (rsq (C1 i) (C2 i) (A i) (B i)) (rsq (C1 j) (C2 j) (A j) (B j))`;;

let UNIQ = prove
 (`(!i j. i < 10 /\ j < 10 /\ ~(i = j)
          ==> DISJOINT (rsq (C1 i) (C2 i) (A i) (B i)) (rsq (C1 j) (C2 j) (A j) (B j)))
   ==> !z i j. i < 10 /\ j < 10 /\ z IN rsq (C1 i) (C2 i) (A i) (B i) /\
               z IN rsq (C1 j) (C2 j) (A j) (B j) ==> i = j`,
  REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN MESON_TAC[]);;

let LT10_CASES = prove
 (`forall k. k < 10 <=> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/
                  k = 7 \/ k = 8 \/ k = 9`,
  GEN_TAC THEN EQ_TAC THENL
   [SPEC_TAC(`k:num`,`k:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;
let EX_LT_10 = prove
 (`!P. (?k. k < 10 /\ P k) <=> P 0 \/ P 1 \/ P 2 \/ P 3 \/ P 4 \/ P 5 \/ P 6 \/ P 7 \/ P 8 \/ P 9`,
  REWRITE_TAC[LT10_CASES; RIGHT_OR_DISTRIB; LEFT_OR_DISTRIB; EXISTS_OR_THM; UNWIND_THM2]);;

(* the environment of the argument *)
let hn = ASSUME HN_TM and hdj = ASSUME HD_TM;;
let uniq = MP UNIQ hdj;;

(* claim at box i:  i < 10 |- D_i *)
let claim_at cl i =
  MP (SPECL [mk_comb (vC1, i); mk_comb (vC2, i); mk_comb (vA, i); mk_comb (vB, i)] cl)
     (UNDISCH (SPEC i hn));;

let num_list_ty = `:real^2`;;
let vec_tm (x, y) = mk_comb (`vector:(real)list->real^2`, mk_list ([x; y], `:real`));;

(* ONE_EACH for a claim whose disjuncts are exactly the 10 points pts, in order:
   returns (own k : |- ?i. i < 10 /\ p_k IN SQ i,
            exc k k' j : j < 10, p_k IN SQ j, p_k' IN SQ j |- false) *)
let one_each cl pts =
  let ltm = mk_list (map vec_tm pts, num_list_ty) in
  let p = mk_abs (`k:num`, mk_comb (mk_comb (`EL:num->(real^2)list->real^2`, `k:num`), ltm)) in
  let s = mk_abs (`i:num`, sq_of `i:num`) in
  let oe = CONV_RULE (DEPTH_CONV BETA_CONV) (ISPECL [`10`; s; p] ONE_EACH) in
  let a2 =
    let iv = `i:num` in
    let pk = mk_abs (`k:num`, mk_comb (mk_comb (`(IN):real^2->(real^2->bool)->bool`,
               mk_comb (mk_comb (`EL:num->(real^2)list->real^2`, `k:num`), ltm)), sq_of iv)) in
    let eq = CONV_RULE (RAND_CONV (DEPTH_CONV BETA_CONV THENC ONCE_DEPTH_CONV EL_CONV))
               (CONV_RULE (LAND_CONV (DEPTH_CONV BETA_CONV)) (ISPEC pk EX_LT_10)) in
    let th = EQ_MP (SYM eq) (claim_at cl iv) in
    GEN iv (DISCH (mk_binop `(<):num->num->bool` iv `10`) th) in
  let a1 = hdj in
  let r = MP oe (CONJ a1 a2) in
  let own k = CONV_RULE (ONCE_DEPTH_CONV EL_CONV THENC NUM_REDUCE_CONV)
                (MP (SPEC (mk_small_numeral k) (CONJUNCT1 r)) (EQT_ELIM (NUM_REDUCE_CONV
                   (mk_binop `(<):num->num->bool` (mk_small_numeral k) `10`)))) in
  let exc k k' j =
    let th = SPECL [j; mk_small_numeral k; mk_small_numeral k'] (CONJUNCT2 r) in
    let th = REWRITE_RULE[] (CONV_RULE (ONCE_DEPTH_CONV EL_CONV THENC NUM_REDUCE_CONV) th) in
    (* th: ~(j < 10 /\ p_k IN SQ j /\ p_k' IN SQ j) *)
    let ants = conjuncts (rand (concl th)) in
    MP (NOT_ELIM th) (end_itlist CONJ (map ASSUME ants)) in
  (own, exc);;

(* ------------------------------------------------------------------------- *)
(* Denials.  A box j is described by its P1 point index and its PV1 point    *)
(* index; owners: points known to lie in other boxes (with the box's P1       *)
(* index).  deny d box: from d = (x IN SQ j) derive false.                   *)
(* ------------------------------------------------------------------------- *)

type navbox = { bj : term; bp : int; bpv : int; bmem : thm; bmemv : thm };;
(* bmem: |- p1_(bp) IN SQ j ; bmemv: |- p1v_(bpv) IN SQ j *)

let index_opt x l = try Some (index x l) with Failure _ -> None;;

let mk_denier p1 exc1 p1v exc1v =
  fun owners (b : navbox) d ->
    (* d: term x IN SQ j *)
    let x = rand (rator d) in
    let xy = match dest_list (rand x) with [a; c] -> (a, c) | _ -> failwith "deny" in
    let dth = ASSUME d in
    match index_opt xy p1 with
      Some k when k <> b.bp ->
        PROVE_HYP b.bmem (PROVE_HYP dth (exc1 k b.bp b.bj))
    | _ ->
    match index_opt xy p1v with
      Some k when k <> b.bpv ->
        PROVE_HYP b.bmemv (PROVE_HYP dth (exc1v k b.bpv b.bj))
    | _ ->
    (* an owned point: x IN SQ k for another box k *)
    let (ob : navbox), oth = try find (fun ((ob : navbox), th) -> rand (rator (concl th)) = x &&
                               not (ob.bj = b.bj)) owners
                 with Failure _ -> failwith ("deny: " ^ string_of_term d) in
    (* j = k *)
    let ltj = ASSUME (mk_binop `(<):num->num->bool` b.bj `10`)
    and ltk = ASSUME (mk_binop `(<):num->num->bool` ob.bj `10`) in
    let eq = MP (SPECL [x; b.bj; ob.bj] uniq) (end_itlist CONJ [ltj; ltk; dth; oth]) in
    let memk = SUBS [eq] b.bmem in
    (* SQ k contains its own point and b's point *)
    if ob.bp = b.bp then failwith "deny: same point" else
    PROVE_HYP memk (PROVE_HYP ob.bmem (exc1 b.bp ob.bp ob.bj));;

(* keep the disjuncts satisfying keep, deny the others *)
let elim_disj denier owners b keep th =
  let ds = disjuncts (concl th) in
  let kept = filter keep ds in
  if kept = [] then failwith "elim_disj: nothing kept" else
  let tgt = list_mk_disj kept in
  let rec go th =
    let c = concl th in
    if is_disj c then DISJ_CASES th (go (ASSUME (lhand c))) (go (ASSUME (rand c)))
    else if keep c then nav_disj_intro kept (index c kept) th
    else CONTR tgt (PROVE_HYP th (denier owners b c)) in
  go th;;

(* th : |- !c1 c2 a b. nsq s c1 c2 a b ==> D, transformed by a symmetry *)
let NAV_MAP th (args, nth, rw) tgt =
  let gl = list_mk_forall ([vc1; vc2; va; vb],
             mk_imp (list_mk_comb (`nsq`, [s_tm; vc1; vc2; va; vb]), tgt)) in
  prove (gl,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC (SPECL args th) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[nth]; ALL_TAC] THEN
    DISCH_THEN (fun th -> ACCEPT_TAC (DISJ_SUBSET (VEC_CANON_RULE (ONCE_REWRITE_RULE [rw] th)) tgt)));;

let nsq_disj pts = list_mk_disj (map (fun p -> nav_mem_term p) pts);;

let PV1 = [pA; pB; pC; pD; pE; pF; pG; pH; pIv; pJv];;

let sig_vec t = nav_seg_vec pHp pSig1 t;;
let vt = `t:real`;;
let sig_target i =
  subst [mk_comb (vC1, i), vc1; mk_comb (vC2, i), vc2; mk_comb (vA, i), va; mk_comb (vB, i), vb]
        (nav_obj_term (Nseg (pHp, pSig1)));;

(* |- sig_target i from a canonical membership of the grid point k/8 *)
let sig_intro i k memth =
  let t = rr (num k // num 8) in
  let inst = mem_of (sig_vec t) i in
  let eq = ONCE_DEPTH_CONV VEC2_CANON_CONV inst in
  let m = EQ_MP (SYM eq) memth in
  let n0 = EQT_ELIM (REAL_RAT_REDUCE_CONV (mk_binop `(<=):real->real->bool` `&0` t))
  and n1 = EQT_ELIM (REAL_RAT_REDUCE_CONV (mk_binop `(<=):real->real->bool` t `&1`)) in
  EXISTS (sig_target i, t) (end_itlist CONJ [n0; n1; m]);;

let hlemma_core u1 u1v u2 u3 u4 u5 =
  let (own1, exc1) = one_each u1 P1 and (own1v, exc1v) = one_each u1v PV1 in
  let deny = mk_denier P1 exc1 PV1 exc1v in
  let iA = `iA:num` and iB = `iB:num` and iH = `iH:num` in
  let lt i = ASSUME (mk_binop `(<):num->num->bool` i `10`) in
  let box i k = let m = ASSUME (mem_of (el k P1) i) in
    ignore (lt i); { bj = i; bp = k; bpv = k; bmem = m; bmemv = m } in
  let bA = box iA 0 and bB = box iB 1 and bH = box iH 7 in
  let thBp = elim_disj deny [] bB (fun c -> c = mem_of pBp iB) (claim_at u2 iB) in
  let thA = elim_disj deny [(bB, thBp)] bA
              (fun c -> c = mem_of pAp iA || c = mem_of pApp iA) (claim_at u3 iA) in
  (* case A'' *)
  let mApp = ASSUME (mem_of pApp iA) in
  let th4 = elim_disj deny [(bA, mApp); (bB, thBp)] bH (fun c -> c = mem_of pHp iH)
              (claim_at u4 iH) in
  let case2 = sig_intro iH 0 th4 in
  (* case A' *)
  let mAp = ASSUME (mem_of pAp iA) in
  let segA = nav_obj_term (Nseg (pAp, pA)) and segS = nav_obj_term (Nseg (pHp, pSig1)) in
  let inst tm i = subst [mk_comb (vC1, i), vc1; mk_comb (vC2, i), vc2; mk_comb (vA, i), va;
                         mk_comb (vB, i), vb] tm in
  let segA_H = inst segA iH and segS_H = inst segS iH in
  let deny5 owners b c =
    if c = segA_H then
      (* a point of the segment A'A in the H-box: it is in the A-box *)
      let ex = ASSUME c in
      let (tv, body) = dest_exists c in
      let bth = ASSUME body in
      let [t0; t1; mH] = CONJUNCTS bth in
      let th = SPECL [fst pAp; snd pAp; fst pA; snd pA; tv; mk_comb (vC1, iA); mk_comb (vC2, iA);
                      mk_comb (vA, iA); mk_comb (vB, iA)] RSQ_SEGMENT in
      let mA = MP th (end_itlist CONJ [mAp; bA.bmem; t0; t1]) in
      let z = rand (rator (concl mH)) in
      let eq = MP (SPECL [z; iH; iA] uniq) (end_itlist CONJ [lt iH; lt iA; mH; mA]) in
      let fth = PROVE_HYP (SUBS [eq] bH.bmem) (PROVE_HYP bA.bmem (exc1 7 0 iA)) in
      CHOOSE (tv, ex) fth
    else deny owners b c in
  let th5 = elim_disj deny5 [(bB, thBp)] bH (fun c -> c = segS_H) (claim_at u5 iH) in
  let case1 = th5 in
  let sigH = DISJ_CASES thA case1 case2 in
  (* |- ?i. i < 10 /\ H IN SQ i /\ sig_target i *)
  let vi = `i:num` in
  let body = list_mk_conj [mk_binop `(<):num->num->bool` vi `10`; mem_of pH vi; sig_target vi] in
  let ex = EXISTS (mk_exists (vi, body), iH) (end_itlist CONJ [lt iH; bH.bmem; sigH]) in
  (* discharge the chosen boxes *)
  let choose i k th =
    let ow = own1 k in
    let v = i in
    let asm = mk_conj (mk_binop `(<):num->num->bool` v `10`, mem_of (el k P1) v) in
    let th1 = PROVE_HYP (CONJUNCT1 (ASSUME asm)) (PROVE_HYP (CONJUNCT2 (ASSUME asm)) th) in
    CHOOSE (v, ow) th1 in
  choose iH 7 (choose iB 1 (choose iA 0 ex));;

(* ------------------------------------------------------------------------- *)
(* The H-lemma as a theorem, and its images under the symmetries.            *)
(* ------------------------------------------------------------------------- *)

let HLEMMA_OF th =
  GENL [vC1; vC2; vA; vB] (DISCH HN_TM (DISCH HD_TM th));;

(* the D4 maps g on coordinates, and the family whose boxes map to SQ i:
   z IN F_i <=> g z IN SQ i *)
let s_minus x = mk_binop `(-):real->real->real` s_tm x;;
let d4 = [
  "id",    (fun (x, y) -> (x, y)),                  (fun i -> (mk_comb (vC1, i), mk_comb (vC2, i)));
  "sw",    (fun (x, y) -> (y, x)),                  (fun i -> (mk_comb (vC2, i), mk_comb (vC1, i)));
  "ry",    (fun (x, y) -> (x, s_minus y)),          (fun i -> (mk_comb (vC1, i), s_minus (mk_comb (vC2, i))));
  "rot",   (fun (x, y) -> (s_minus y, x)),          (fun i -> (mk_comb (vC2, i), s_minus (mk_comb (vC1, i))));
  "rx",    (fun (x, y) -> (s_minus x, y)),          (fun i -> (s_minus (mk_comb (vC1, i)), mk_comb (vC2, i)));
  "swrx",  (fun (x, y) -> (y, s_minus x)),          (fun i -> (s_minus (mk_comb (vC2, i)), mk_comb (vC1, i)));
  "ryrx",  (fun (x, y) -> (s_minus x, s_minus y)),  (fun i -> (s_minus (mk_comb (vC1, i)), s_minus (mk_comb (vC2, i))));
  "rotrx", (fun (x, y) -> (s_minus y, s_minus x)),  (fun i -> (s_minus (mk_comb (vC2, i)), s_minus (mk_comb (vC1, i))))];;

(* membership lemma for g: |- !x y. vector[x;y] IN rsq c1' c2' a' b' <=> vector[g(x,y)] IN SQ i *)
let d4_family (name, g, cf) =
  let i = `i:num` in
  let (c1', c2') = cf i in
  let x = `x:real` and y = `y:real` in
  let (gx, gy) = g (x, y) in
  let rhs = mem_of (gx, gy) i in
  let try_ab (a', b') =
    let lhs = mk_comb (mk_comb (`(IN):real^2->(real^2->bool)->bool`, vec_tm (x, y)),
                       list_mk_comb (`rsq`, [c1'; c2'; a'; b'])) in
    prove (list_mk_forall ([i; x; y], mk_eq (lhs, rhs)),
           REPEAT GEN_TAC THEN REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC) in
  let ai = mk_comb (vA, i) and bi = mk_comb (vB, i) in
  let mem = try try_ab (ai, bi) with Failure _ -> try_ab (bi, ai) in
  let lhs_sq = rand (lhand (snd (strip_forall (concl mem)))) in   (* rsq c1' c2' a' b' *)
  (name, g, mem, lhs_sq);;

let d4_fams = map d4_family d4;;

(* the H-lemma for the family of g: |- ?i. i < 10 /\ g H IN SQ i /\ ?t. ... g(sig t) IN SQ i *)
let hlemma_image hl (name, g, mem, lhs_sq) =
  let i = `i:num` in
  let args = map (fun k -> mk_abs (i, k)) (snd (strip_comb lhs_sq)) in
  let th = SPECL args hl in
  let th = CONV_RULE (DEPTH_CONV BETA_CONV) th in
  (* antecedents: HN, HD for the new family *)
  let hn' = prove (lhand (concl th) |> fun t -> mk_imp (HN_TM, t) ,
    DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[nsq] THEN REAL_ARITH_TAC) in
  let th = MP th (UNDISCH hn') in
  let hd' = prove (mk_imp (HD_TM, lhand (concl th)),
    DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    DISCH_TAC THEN X_GEN_TAC `z:real^2` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC (vec_tm (g (`(z:real^2)$1`, `(z:real^2)$2`)))) THEN
    REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC) in
  let th = MP th (UNDISCH hd') in
  (* rewrite the memberships to SQ i and canonicalise *)
  let th = ONCE_REWRITE_RULE [mem] th in
  VEC_CANON_RULE th;;

(* ------------------------------------------------------------------------- *)
(* The final step.                                                           *)
(* ------------------------------------------------------------------------- *)

(* the 8 segment owners, in the order of sigs: maps id, sw, ry, rot, then
   the same composed with rx *)
let sig_order = ["id"; "sw"; "ry"; "rot"; "rx"; "swrx"; "ryrx"; "rotrx"];;

let final_false u1 u1v u2 u3 u4 u5 uf =
  let hcore = hlemma_core u1 u1v u2 u3 u4 u5 in
  let hl = HLEMMA_OF hcore in
  let imgs = map (fun nm -> hlemma_image hl (find (fun (n, _, _, _) -> n = nm) d4_fams)) sig_order in
  let (own1, exc1) = one_each u1 P1 in
  (* for the box of point index k (I or J): O in that box *)
  let o_in k =
    let iv = mk_var ("i" ^ string_of_int k, `:num`) in
    let ltI = ASSUME (mk_binop `(<):num->num->bool` iv `10`) in
    let mI = ASSUME (mem_of (el k P1) iv) in
    let df = claim_at uf iv in
    let segs = sigs in
    let deny_f c =
      (* c: a disjunct of the final claim at box iv *)
      if is_conj c then begin
        (* both endpoints of segment j: contradiction with its owner *)
        let ths = CONJUNCTS (ASSUME c) in
        let e0 = hd ths and e1 = el 1 ths in
        let j = let pts = map (fun th -> let v = rand (rator (concl th)) in
                                 match dest_list (rand v) with [a; b] -> (a, b) | _ -> failwith "") ths in
                index (hd pts, el 1 pts) segs in
        let img = el j imgs in
        (* img: |- ?i. i < 10 /\ gH IN SQ i /\ ?t. 0 <= t /\ t <= 1 /\ g(sig t) IN SQ i *)
        let (jv, body) = dest_exists (concl img) in
        let jv' = mk_var ("jj", `:num`) in
        let body' = subst [jv', jv] body in
        let bth = ASSUME body' in
        let [ltj; mgH; ex] = CONJUNCTS bth in
        let (tv, tb) = dest_exists (concl ex) in
        let tth = ASSUME tb in
        let [t0; t1; mz] = CONJUNCTS tth in
        let (p, q) = el j segs in
        let segth = SPECL [fst p; snd p; fst q; snd q; tv; mk_comb (vC1, iv); mk_comb (vC2, iv);
                           mk_comb (vA, iv); mk_comb (vB, iv)] RSQ_SEGMENT in
        let mz' = VEC_CANON_RULE (MP segth (end_itlist CONJ [e0; e1; t0; t1])) in
        let z = rand (rator (concl mz)) in
        let z' = rand (rator (concl mz')) in
        if not (z = z') then failwith ("final: segment points differ " ^ string_of_term z ^ " / " ^ string_of_term z');
        let eq = MP (SPECL [z; iv; jv'] uniq) (end_itlist CONJ [ltI; ltj; mz'; mz]) in
        (* the box of I contains gH *)
        let gH = rand (rator (concl mgH)) in
        let gHxy = match dest_list (rand gH) with [a; b] -> (a, b) | _ -> failwith "" in
        let kg = index gHxy P1 in
        let mgH' = SUBS [SYM eq] mgH in
        let f = PROVE_HYP mgH' (PROVE_HYP mI (exc1 kg k iv)) in
        let f = CHOOSE (tv, ex) f in
        CHOOSE (jv', img) (INST [] f)
      end else begin
        let xy = match dest_list (rand (rand (rator c))) with [a; b] -> (a, b) | _ -> failwith "" in
        let kk = index xy P1 in
        PROVE_HYP (ASSUME c) (PROVE_HYP mI (exc1 kk k iv))
      end in
    let keep c = (c = mem_of pO iv) in
    let ds = disjuncts (concl df) in
    let rec go th =
      let c = concl th in
      if is_disj c then DISJ_CASES th (go (ASSUME (lhand c))) (go (ASSUME (rand c)))
      else if keep c then th
      else CONTR (mem_of pO iv) (PROVE_HYP th (deny_f c)) in
    ignore ds;
    (iv, ltI, mI, go df) in
  let (iI, ltI, mI, oI) = o_in 8 and (iJ, ltJ, mJ, oJ) = o_in 9 in
  let eq = MP (SPECL [vec_tm pO; iI; iJ] uniq) (end_itlist CONJ [ltI; ltJ; oI; oJ]) in
  let f = PROVE_HYP (SUBS [eq] mI) (PROVE_HYP mJ (exc1 8 9 iJ)) in
  let choose iv k th =
    let ow = own1 k in
    let asm = mk_conj (mk_binop `(<):num->num->bool` iv `10`, mem_of (el k P1) iv) in
    CHOOSE (iv, ow) (PROVE_HYP (CONJUNCT1 (ASSUME asm)) (PROVE_HYP (CONJUNCT2 (ASSUME asm)) th)) in
  choose iJ 9 (choose iI 8 f);;
