(* ========================================================================= *)
(* Goebel's packing of five unit squares in a square of side 2 + r/2,        *)
(* r = sqrt 2: four corner squares and one at 45 degrees in the centre       *)
(* (used for n = 5 and, extended by five squares, for n = 10).               *)
(* ========================================================================= *)

needs "shared/squares_lib.ml";;

(* ------------------------------------------------------------------------- *)
(* Square-root bounds.                                                       *)
(* ------------------------------------------------------------------------- *)

let SQ_LE_IMP = prove
 (`forall x y. &0 <= y /\ x * x <= y * y ==> x <= y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `abs x <= abs y /\ &0 <= y ==> x <= y`) THEN
  ASM_REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC);;

let SQ_LT_IMP = prove
 (`forall x y. &0 <= y /\ x * x < y * y ==> x < y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `abs x < abs y /\ &0 <= y ==> x < y`) THEN
  ASM_REWRITE_TAC[REAL_LT_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC);;

let R2_BOUNDS = prove
 (`forall r. &0 < r /\ r * r = &2 ==> &1 < r /\ r < &3 / &2`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SQ_LT_IMP; MATCH_MP_TAC SQ_LT_IMP] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Goebel's packing.                                                         *)
(* ------------------------------------------------------------------------- *)

let goebel_sq = new_definition
 `goebel_sq r i =
    if i = 0 then sqbox (vector[&0; &0]) (vector[&1; &0]) (vector[&0; &1])
    else if i = 1 then
      sqbox (vector[&1 + r / &2; &0]) (vector[&1; &0]) (vector[&0; &1])
    else if i = 2 then
      sqbox (vector[&0; &1 + r / &2]) (vector[&1; &0]) (vector[&0; &1])
    else if i = 3 then
      sqbox (vector[&1 + r / &2; &1 + r / &2]) (vector[&1; &0]) (vector[&0; &1])
    else sqbox (vector[&1 + r / &4; &1 - r / &4])
               (vector[r / &2; r / &2]) (vector[--(r / &2); r / &2])`;;

let SCALE_R = prove
 (`forall r y A. &0 < r /\ r * r = &2 /\ y = r / &2 * A /\ &0 <= y /\ y <= &1
           ==> &0 <= A /\ A <= r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `A = r * y` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `r * r = &2` THEN CONV_TAC REAL_FIELD;
    MP_TAC(SPECL [`r:real`; `y:real`; `&0`; `&1`] BILIN) THEN
    ASM_REAL_ARITH_TAC]);;

let GOEBEL_MEM = prove
 (`forall r x:real^2.
        &0 < r /\ r * r = &2
        ==> (x IN goebel_sq r 0
             ==> &0 <= x$1 /\ x$1 <= &1 /\ &0 <= x$2 /\ x$2 <= &1) /\
            (x IN goebel_sq r 1
             ==> &1 + r / &2 <= x$1 /\ x$1 <= &2 + r / &2 /\
                 &0 <= x$2 /\ x$2 <= &1) /\
            (x IN goebel_sq r 2
             ==> &0 <= x$1 /\ x$1 <= &1 /\
                 &1 + r / &2 <= x$2 /\ x$2 <= &2 + r / &2) /\
            (x IN goebel_sq r 3
             ==> &1 + r / &2 <= x$1 /\ x$1 <= &2 + r / &2 /\
                 &1 + r / &2 <= x$2 /\ x$2 <= &2 + r / &2) /\
            (x IN goebel_sq r 4
             ==> &2 <= x$1 + x$2 /\ x$1 + x$2 <= &2 + r /\
                 --(r / &2) <= x$2 - x$1 /\ x$2 - x$1 <= r / &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[goebel_sq; ARITH_EQ; sqbox; IN_ELIM_THM; DOT_2;
              VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REPEAT CONJ_TAC THEN TRY(REAL_ARITH_TAC) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `((x:real^2)$1 - (&1 + r / &4)) * r / &2 +
                           ((x:real^2)$2 - (&1 - r / &4)) * r / &2`;
                `(x:real^2)$1 + x$2 - &2`] SCALE_R) THEN
  MP_TAC(SPECL [`r:real`; `((x:real^2)$1 - (&1 + r / &4)) * --(r / &2) +
                           ((x:real^2)$2 - (&1 - r / &4)) * r / &2`;
                `(x:real^2)$2 - x$1 + r / &2`] SCALE_R) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC]) THEN
  ASM_REAL_ARITH_TAC);;

let GOEBEL_MEMS =
  let th = UNDISCH(SPEC_ALL GOEBEL_MEM) in
  map (fun c -> GENL [`r:real`; `x:real^2`] (DISCH_ALL c)) (CONJUNCTS th);;

let GOEBEL_SEP_TAC a b =
  MATCH_MP_TAC DISJOINT_INTERIORS_SEPARATED THEN
  MAP_EVERY EXISTS_TAC [a; b] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT; DOT_2] THEN
  CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(SPECL [`r:real`; `x:real^2`] th)) GOEBEL_MEMS THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(fun th -> if is_imp(concl th) then ALL_TAC
                              else STRIP_ASSUME_TAC th)) THEN
  ASM_REAL_ARITH_TAC;;

let LT5_CASES = ARITH_RULE `i < 5 <=> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4`;;

let GOEBEL_DISJOINT = prove
 (`forall r. &0 < r /\ r * r = &2
       ==> forall i j. i < 5 /\ j < 5 /\ ~(i = j)
                 ==> DISJOINT (interior(goebel_sq r i)) (interior(goebel_sq r j))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `forall i j. i < 5 /\ j < 5 /\ i < j
          ==> DISJOINT (interior(goebel_sq r i)) (interior(goebel_sq r j))`
  ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE
     `~(i:num = j) ==> i < j \/ j < i`)) THEN
    ASM_MESON_TAC[DISJOINT_SYM]] THEN
  REWRITE_TAC[IMP_CONJ; LT5_CASES] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC(LAND_CONV NUM_LT_CONV) THEN REWRITE_TAC[]
  THENL
   [GOEBEL_SEP_TAC `vector[&1; &0]:real^2` `&1`;
    GOEBEL_SEP_TAC `vector[&0; &1]:real^2` `&1`;
    GOEBEL_SEP_TAC `vector[&1; &0]:real^2` `&1`;
    GOEBEL_SEP_TAC `vector[&1; &1]:real^2` `&2`;
    ONCE_REWRITE_TAC[DISJOINT_SYM] THEN
    GOEBEL_SEP_TAC `vector[&1; &0]:real^2` `&1`;
    GOEBEL_SEP_TAC `vector[&0; &1]:real^2` `&1`;
    GOEBEL_SEP_TAC `vector[-- &1; &1]:real^2` `--(r / &2)`;
    GOEBEL_SEP_TAC `vector[&1; &0]:real^2` `&1`;
    GOEBEL_SEP_TAC `vector[&1; -- &1]:real^2` `--(r / &2)`;
    ONCE_REWRITE_TAC[DISJOINT_SYM] THEN
    GOEBEL_SEP_TAC `vector[&1; &1]:real^2` `&2 + r`]);;

let GOEBEL_PACKS = prove
 (`forall r. &0 < r /\ r * r = &2 ==> packs 5 (&2 + r / &2)`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[packs] THEN
  EXISTS_TAC `goebel_sq r` THEN ASM_SIMP_TAC[GOEBEL_DISJOINT] THEN
  REWRITE_TAC[LT5_CASES] THEN GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[goebel_sq; ARITH_EQ] THEN MATCH_MP_TAC BOX_IMP_UNIT_SQUARE THEN
     REWRITE_TAC[DOT_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
     REWRITE_TAC[SUBSET; IN_CONTAINER] THEN X_GEN_TAC `x:real^2` THEN
     DISCH_TAC THEN
     MAP_EVERY (fun th -> MP_TAC(SPECL [`r:real`; `x:real^2`] th)) GOEBEL_MEMS THEN
     ASM_REWRITE_TAC[] THEN
     REPEAT(DISCH_THEN(fun th -> if is_imp(concl th) then ALL_TAC
                                 else STRIP_ASSUME_TAC th)) THEN
     MP_TAC(SPEC `r:real` R2_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
     ASM_REAL_ARITH_TAC]));;
