(* ========================================================================= *)
(* n = 10, upper bound: Goebel's five-square packing of side 2 + sqrt 2 / 2 *)
(* (shared/goebel.ml) plus three squares on top and two on the right give   *)
(* ten squares in the square of side 3 + sqrt 2 / 2.                         *)
(* ========================================================================= *)

needs "shared/goebel.ml";;
needs "shared/squares_rsq.ml";;

let AXIS_BOX = prove
 (`forall p1 p2 x:real^2.
     x IN sqbox (vector[p1; p2]) (vector[&1; &0]) (vector[&0; &1]) <=>
     p1 <= x$1 /\ x$1 <= p1 + &1 /\ p2 <= x$2 /\ x$2 <= p2 + &1`,
  REWRITE_TAC[sqbox; IN_ELIM_THM; DOT_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let AXIS_UNIT = prove
 (`forall p1 p2. unit_square (sqbox (vector[p1; p2]) (vector[&1; &0]) (vector[&0; &1]))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC BOX_IMP_UNIT_SQUARE THEN
  REWRITE_TAC[DOT_2; VECTOR_2] THEN REAL_ARITH_TAC);;

let ext_sq = new_definition
 `ext_sq v (sq:num->real^2->bool) i =
    if i < 5 then sq i
    else if i = 5 then sqbox (vector[&0; v]) (vector[&1; &0]) (vector[&0; &1])
    else if i = 6 then sqbox (vector[&1; v]) (vector[&1; &0]) (vector[&0; &1])
    else if i = 7 then sqbox (vector[&2; v]) (vector[&1; &0]) (vector[&0; &1])
    else if i = 8 then sqbox (vector[v; &0]) (vector[&1; &0]) (vector[&0; &1])
    else sqbox (vector[v; &1]) (vector[&1; &0]) (vector[&0; &1])`;;

let LT10_CASES' = prove
 (`forall i. i < 10 <=> i < 5 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9`,
  ARITH_TAC);;

(* the new squares: their coordinates *)
let EXT_NEW = prove
 (`forall v sq i x:real^2. 5 <= i /\ i < 10 /\ x IN ext_sq v sq i
     ==> (i = 5 /\ &0 <= x$1 /\ x$1 <= &1 /\ v <= x$2 /\ x$2 <= v + &1) \/
         (i = 6 /\ &1 <= x$1 /\ x$1 <= &2 /\ v <= x$2 /\ x$2 <= v + &1) \/
         (i = 7 /\ &2 <= x$1 /\ x$1 <= &3 /\ v <= x$2 /\ x$2 <= v + &1) \/
         (i = 8 /\ v <= x$1 /\ x$1 <= v + &1 /\ &0 <= x$2 /\ x$2 <= &1) \/
         (i = 9 /\ v <= x$1 /\ x$1 <= v + &1 /\ &1 <= x$2 /\ x$2 <= &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i:num = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const "ext_sq" (concl th))) THEN
  REWRITE_TAC[ext_sq] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[AXIS_BOX] THEN
  REAL_ARITH_TAC);;

let ext_bounds_tac k =
  (* goal: forall x. x IN ext_sq v sq k ==> linear bound; k a numeral, or -1 for an old square i *)
  X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
  (if k < 0 then
     FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `x:real^2`] o
       check (fun th -> is_forall (concl th) && not (has_const "DISJOINT" (concl th)) &&
                        has_const "ext_sq" (concl th)))
   else
     MP_TAC(SPECL [`v:real`; `sq:num->real^2->bool`; mk_small_numeral k; `x:real^2`] EXT_NEW)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;;

let ext_sep_tac a b ki kj =
  MATCH_MP_TAC DISJOINT_INTERIORS_SEPARATED THEN MAP_EVERY EXISTS_TAC [a; b] THEN
  REWRITE_TAC[DOT_2; VECTOR_2; CART_EQ; DIMINDEX_2; FORALL_2; VEC_COMPONENT] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID; REAL_ADD_LID; REAL_ADD_RID; REAL_MUL_LNEG] THEN
  CONJ_TAC THENL [ext_bounds_tac ki; ext_bounds_tac kj];;

let ext_cands = [`vector[&1; &0]:real^2`, `&1`; `vector[&1; &0]:real^2`, `&2`;
                 `vector[&0; &1]:real^2`, `v:real`; `vector[&1; &0]:real^2`, `v:real`;
                 `vector[&0; -- &1]:real^2`, `--v`; `vector[&0; &1]:real^2`, `&1`];;
let ext_try ki kj = FIRST (map (fun (a, b) -> ext_sep_tac a b ki kj) ext_cands);;

let PACKS_5_TO_10 = prove
 (`forall v. packs 5 v /\ &2 <= v ==> packs 10 (v + &1)`,
  GEN_TAC THEN REWRITE_TAC[packs] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `sq:num->real^2->bool` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `ext_sq v (sq:num->real^2->bool)` THEN
  SUBGOAL_THEN `forall i x:real^2. i < 5 /\ x IN ext_sq v sq i
                  ==> &0 <= x$1 /\ x$1 <= v /\ &0 <= x$2 /\ x$2 <= v` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `(x:real^2) IN ext_sq v sq i` THEN ASM_REWRITE_TAC[ext_sq] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM IN_CONTAINER] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_CASES_TAC `i:num < 5` THENL [ASM_SIMP_TAC[ext_sq]; ALL_TAC] THEN
      SUBGOAL_THEN `i:num = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9` MP_TAC THENL
       [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[ext_sq] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[AXIS_UNIT];
      REWRITE_TAC[SUBSET; IN_CONTAINER] THEN X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
      ASM_CASES_TAC `i:num < 5` THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `x:real^2`]) THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        MP_TAC(SPECL [`v:real`; `sq:num->real^2->bool`; `i:num`; `x:real^2`] EXT_NEW) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `forall i j. i < 10 /\ j < 10 /\ i < j
      ==> DISJOINT (interior (ext_sq v (sq:num->real^2->bool) i)) (interior (ext_sq v sq j))`
  ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE `~(i:num = j) ==> i < j \/ j < i`)) THEN
    ASM_MESON_TAC[DISJOINT_SYM]] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `j:num < 5` THENL
   [SUBGOAL_THEN `i:num < 5` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ext_sq] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (ASM_CASES_TAC `i:num < 5` THENL
   [SUBGOAL_THEN `j:num = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9` MP_TAC THENL
     [ASM_ARITH_TAC;
      STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST (map (fun k -> ext_try (-1) k) [5; 6; 7; 8; 9])];
    ALL_TAC]) THEN
  SUBGOAL_THEN `i:num = 5 \/ i = 6 \/ i = 7 \/ i = 8` MP_TAC THENL
   [ASM_ARITH_TAC; STRIP_TAC] THEN
  (SUBGOAL_THEN `j:num = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9` MP_TAC THENL
   [ASM_ARITH_TAC; STRIP_TAC]) THEN
  REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC (CONV_RULE NUM_REDUCE_CONV) THEN
  TRY (FIRST_ASSUM CONTR_TAC) THEN
  FIRST (List.concat (map (fun ki -> map (fun kj -> ext_try ki kj) [6; 7; 8; 9]) [5; 6; 7; 8])));;

let SQRT2_FACTS = prove
 (`&0 < sqrt(&2) /\ sqrt(&2) * sqrt(&2) = &2`,
  REWRITE_TAC[GSYM REAL_POW_2] THEN
  SIMP_TAC[SQRT_POW_2; SQRT_POS_LT; REAL_OF_NUM_LE; REAL_OF_NUM_LT; ARITH]);;

let UPPER10 = prove
 (`packs 10 (&3 + sqrt(&2) / &2)`,
  SUBGOAL_THEN `&3 + sqrt(&2) / &2 = (&2 + sqrt(&2) / &2) + &1` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC PACKS_5_TO_10 THEN SIMP_TAC[GOEBEL_PACKS; SQRT2_FACTS] THEN
  MP_TAC SQRT2_FACTS THEN REAL_ARITH_TAC);;
