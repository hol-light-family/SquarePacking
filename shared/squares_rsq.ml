(* ========================================================================= *)
(* Unit squares by centre and direction (rsq), the normal form of a unit     *)
(* square inside a container, and scaling a packing of side t < m up to     *)
(* side m (used by n12/bounds/cover_lib.ml and by n10).                      *)
(* ========================================================================= *)

needs "shared/squares_lib.ml";;

(* ------------------------------------------------------------------------- *)
(* Unit squares by centre and direction.                                     *)
(* ------------------------------------------------------------------------- *)

let rsq = new_definition
 `rsq c1 c2 a b =
    {z:real^2 | abs((z$1 - c1) * a + (z$2 - c2) * b) <= &1 / &2 /\
                abs((z$2 - c2) * a - (z$1 - c1) * b) <= &1 / &2}`;;

let RSQ_ROT = prove
 (`forall c1 c2 a b. rsq c1 c2 (--b) a = rsq c1 c2 a b`,
  REWRITE_TAC[rsq; EXTENSION; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let RSQ_NEG = prove
 (`forall c1 c2 a b. rsq c1 c2 (--a) (--b) = rsq c1 c2 a b`,
  REWRITE_TAC[rsq; EXTENSION; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let SQBOX_RSQ = prove
 (`forall p u w:real^2.
        u dot u = &1 /\ w dot w = &1 /\ u dot w = &0
        ==> sqbox p u w = rsq (p$1 + (u$1 + w$1) / &2) (p$2 + (u$2 + w$2) / &2)
                              (u$1) (u$2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DOT_2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`(u:real^2)$1`; `(u:real^2)$2`; `(w:real^2)$1`; `(w:real^2)$2`]
               W_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[sqbox; rsq; EXTENSION; IN_ELIM_THM; DOT_2; VECTOR_SUB_COMPONENT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real^2` THEN
  UNDISCH_TAC `(u:real^2)$1 * (u:real^2)$1 + (u:real^2)$2 * (u:real^2)$2 = &1` THEN
  REAL_ARITH_TAC);;

(* Normal form of a unit square in the container [0,m]^2.                   *)

let UNIT_SQUARE_NORMAL = prove
 (`forall S m. unit_square S /\ S SUBSET interval[vec 0,m % vec 1]
         ==> exists c1 c2 a b. &0 <= a /\ &0 <= b /\ a * a + b * b = &1 /\
                         S = rsq c1 c2 a b /\
                         (a + b) / &2 <= c1 /\ c1 <= m - (a + b) / &2 /\
                         (a + b) / &2 <= c2 /\ c2 <= m - (a + b) / &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UNIT_SQUARE_BOX] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `p:real^2` (X_CHOOSE_THEN `u:real^2`
     (X_CHOOSE_THEN `w:real^2` STRIP_ASSUME_TAC))) MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:real^2`; `u:real^2`; `w:real^2`] SQBOX_CORNERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `forall x:real^2. x IN sqbox p u w ==> &0 <= x$1 /\ x$1 <= m /\ &0 <= x$2 /\ x$2 <= m`
  MP_TAC THENL
   [REWRITE_TAC[GSYM IN_CONTAINER] THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun t -> MP_TAC(MATCH_MP th (ASSUME t)))
     [`p IN sqbox p u w`; `p + u IN sqbox p u w`;
      `p + w IN sqbox p u w`; `p + u + w IN sqbox p u w`]) THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SQBOX_RSQ] THEN
  UNDISCH_TAC `(u:real^2) dot u = &1` THEN
  UNDISCH_TAC `(w:real^2) dot w = &1` THEN
  UNDISCH_TAC `(u:real^2) dot w = &0` THEN REWRITE_TAC[DOT_2] THEN
  REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(p:real^2)$1 + ((u:real^2)$1 + (w:real^2)$1) / &2`;
    `(p:real^2)$2 + ((u:real^2)$2 + (w:real^2)$2) / &2`] THEN
  MP_TAC(SPECL [`(u:real^2)$1`; `(u:real^2)$2`; `(w:real^2)$1`; `(w:real^2)$2`]
               W_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  (ASM_CASES_TAC `&0 <= (u:real^2)$1` THEN ASM_CASES_TAC `&0 <= (u:real^2)$2` THENL
   [MAP_EVERY EXISTS_TAC [`(u:real^2)$1`; `(u:real^2)$2`];
    MAP_EVERY EXISTS_TAC [`--((u:real^2)$2)`; `(u:real^2)$1`];
    MAP_EVERY EXISTS_TAC [`(u:real^2)$2`; `--((u:real^2)$1)`];
    MAP_EVERY EXISTS_TAC [`--((u:real^2)$1)`; `--((u:real^2)$2)`]] THEN
   REPEAT CONJ_TAC THEN
   TRY(REWRITE_TAC[rsq; EXTENSION; IN_ELIM_THM] THEN REAL_ARITH_TAC THEN NO_TAC) THEN
   ASM_REAL_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* The cover argument.                                                       *)
(* ------------------------------------------------------------------------- *)

let SCALE_IN_INTERIOR = prove
 (`forall p u w l z:real^2.
        u dot u = &1 /\ w dot w = &1 /\ u dot w = &0 /\ &1 < l /\
        z IN sqbox (l % (p + inv(&2) % (u + w)) - inv(&2) % (u + w)) u w
        ==> inv l % z IN interior(sqbox p u w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC IN_INTERIOR_SQBOX THEN
  SUBGOAL_THEN `w dot (u:real^2) = &0` ASSUME_TAC THENL
   [ASM_MESON_TAC[DOT_SYM]; ALL_TAC] THEN
  UNDISCH_TAC `z IN sqbox (l % (p + inv(&2) % (u + w)) - inv(&2) % (u + w)) u w` THEN
  REWRITE_TAC[sqbox; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[DOT_LSUB; DOT_LMUL; DOT_LADD] THEN
  SUBGOAL_THEN `&0 < l` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `forall A B. inv l * A - B = (A - l * B) / l`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT GEN_TAC THEN UNDISCH_TAC `&0 < l` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ; REAL_MUL_LZERO; REAL_MUL_LID] THEN
  REWRITE_TAC[REAL_ARITH `inv(&2) * (&1 + &0) = &1 / &2 /\
                          inv(&2) * (&0 + &1) = &1 / &2`] THEN
  ASM_REAL_ARITH_TAC);;

let UNIT_SQUARE_IN_CONTAINER_POS = prove
 (`forall S t. unit_square S /\ S SUBSET interval[vec 0,t % vec 1] ==> &0 < t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UNIT_SQUARE_BOX] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `p:real^2` (X_CHOOSE_THEN `u:real^2`
     (X_CHOOSE_THEN `w:real^2` STRIP_ASSUME_TAC))) MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:real^2`; `u:real^2`; `w:real^2`] SQBOX_CORNERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^2) IN interval[vec 0,t % vec 1] /\
                p + u IN interval[vec 0,t % vec 1]` MP_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_CONTAINER; VECTOR_ADD_COMPONENT] THEN
  UNDISCH_TAC `(u:real^2) dot u = &1` THEN REWRITE_TAC[DOT_2] THEN
  ASM_CASES_TAC `&0 < t` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:real^2)$1 = &0 /\ (u:real^2)$2 = &0` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(u:real^2)$1 * (u:real^2)$1 + (u:real^2)$2 * (u:real^2)$2 = &1` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let SCALE_CONTAINER = prove
 (`forall l t m z:real^2. &1 < l /\ l * t = m /\ inv l % z IN interval[vec 0,t % vec 1]
        ==> z IN interval[vec 0,m % vec 1]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CONTAINER; VECTOR_MUL_COMPONENT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:real^2)$1 = l * (inv l * z$1) /\ (z:real^2)$2 = l * (inv l * z$2)`
   (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&1 < l` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= l` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun tm -> MP_TAC(SPECL [`l:real`; tm; `&0`; `t:real`] BILIN))
      [`inv l * (z:real^2)$1`; `inv l * (z:real^2)$2`] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let has_const name tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name)) tm;;
