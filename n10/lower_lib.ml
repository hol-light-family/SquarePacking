(* ========================================================================= *)
(* n = 10, lower bound: general lemmas.                                      *)
(*                                                                           *)
(* PACKS_NSQ: a packing of n squares of side t < m gives n pairwise          *)
(* disjoint closed unit squares in [0,m]^2 in normal form (nsq: centre,      *)
(* direction in the first quadrant).  The symmetries of the container act   *)
(* on normal forms (RSQ_RX ...).  ONE_EACH: if n pairwise disjoint sets each *)
(* contain one of n points, each contains exactly one.                       *)
(* ========================================================================= *)

needs "shared/squares_rsq.ml";;
needs "shared/tools/nlin.ml";;

(* A packing of side t < m gives n pairwise disjoint closed unit squares in  *)
(* [0,m]^2 (the squares scaled by m/t about their centres).                  *)

let PACKS_DISJOINT_UNIT = prove
 (`forall n m t. packs n t /\ t < m /\ 0 < n
        ==> exists U:num->real^2->bool.
              (forall i. i < n ==> unit_square(U i) /\ U i SUBSET interval[vec 0,m % vec 1]) /\
              (forall i j. i < n /\ j < n /\ ~(i = j) ==> DISJOINT (U i) (U j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[packs] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `sq:num->real^2->bool` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [MATCH_MP_TAC UNIT_SQUARE_IN_CONTAINER_POS THEN
    EXISTS_TAC `(sq:num->real^2->bool) 0` THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `l = m / t` THEN
  SUBGOAL_THEN `&1 < l /\ l * t = m` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_DIV_RMUL; REAL_LT_IMP_NZ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `forall i. exists p u w. i < n ==> u dot u = &1 /\ w dot w = &1 /\ u dot w = &0 /\
                          (sq:num->real^2->bool) i = sqbox p u w`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM UNIT_SQUARE_BOX] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->real^2` (X_CHOOSE_THEN `u:num->real^2`
    (X_CHOOSE_TAC `w:num->real^2`))) THEN
  EXISTS_TAC
   `\i. sqbox (l % ((p:num->real^2) i + inv(&2) % (u i + w i)) -
               inv(&2) % (u i + w i)) (u i) (w i)` THEN
  SUBGOAL_THEN
   `forall i z. i < n /\
          z IN sqbox (l % ((p:num->real^2) i + inv(&2) % (u i + w i)) -
                      inv(&2) % (u i + w i)) (u i) (w i)
          ==> inv l % z IN interior((sq:num->real^2->bool) i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(MP (SPEC `i:num` th) (ASSUME `i:num < n`))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SCALE_IN_INTERIOR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOX_IMP_UNIT_SQUARE THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC SCALE_CONTAINER THEN
    MAP_EVERY EXISTS_TAC [`l:real`; `t:real`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `interior((sq:num->real^2->bool) i) SUBSET interval[vec 0,t % vec 1]`
    MP_TAC THENL [ASM_MESON_TAC[INTERIOR_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    X_GEN_TAC `z:real^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `DISJOINT (interior((sq:num->real^2->bool) i)) (interior(sq j))` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `inv l % z:real^2`) THEN ASM_MESON_TAC[]]);;

(* The normal form of a square: centre (c1,c2), direction (a,b) in the first *)
(* quadrant, inside [0,m]^2.                                                 *)

let nsq = new_definition
 `nsq m c1 c2 a b <=>
    &0 <= a /\ &0 <= b /\ a * a + b * b = &1 /\
    (a + b) / &2 <= c1 /\ c1 <= m - (a + b) / &2 /\
    (a + b) / &2 <= c2 /\ c2 <= m - (a + b) / &2`;;

let PACKS_NSQ = prove
 (`forall n m t. packs n t /\ t < m /\ 0 < n
        ==> exists C1 C2 A B.
              (forall i. i < n ==> nsq m (C1 i) (C2 i) (A i) (B i)) /\
              (forall i j. i < n /\ j < n /\ ~(i = j)
                   ==> DISJOINT (rsq (C1 i) (C2 i) (A i) (B i)) (rsq (C1 j) (C2 j) (A j) (B j)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP PACKS_DISJOINT_UNIT) THEN
  DISCH_THEN(X_CHOOSE_THEN `U:num->real^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `forall i. exists c1 c2 a b. i < n ==> nsq m c1 c2 a b /\
                                    (U:num->real^2->bool) i = rsq c1 c2 a b`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i:num < n` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`(U:num->real^2->bool) i`; `m:real`] UNIT_SQUARE_NORMAL) THEN
    ANTS_TAC THENL [FIRST_ASSUM(fun th -> ACCEPT_TAC(MP (SPEC `i:num` th) (ASSUME `i:num < n`)));
                    ALL_TAC] THEN REWRITE_TAC[nsq] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(U:num->real^2->bool) i = rsq (c1 i) (c2 i) (a i) (b i) /\
                U j = rsq (c1 j) (c2 j) (a j) (b j)`
   (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Symmetries of the container [0,m]^2 act on the normal forms.              *)
(* ------------------------------------------------------------------------- *)

let RSQ_RX = prove
 (`forall m z c1 c2 a b. z IN rsq c1 c2 a b <=> vector[m - z$1; z$2] IN rsq (m - c1) c2 b a`,
  REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;
let RSQ_RY = prove
 (`forall m z c1 c2 a b. z IN rsq c1 c2 a b <=> vector[z$1; m - z$2] IN rsq c1 (m - c2) b a`,
  REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;
let RSQ_SW = prove
 (`forall z c1 c2 a b. z IN rsq c1 c2 a b <=> vector[z$2; z$1] IN rsq c2 c1 b a`,
  REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;

let NSQ_RX = prove
 (`forall m c1 c2 a b. nsq m c1 c2 a b ==> nsq m (m - c1) c2 b a`,
  REWRITE_TAC[nsq] THEN REAL_ARITH_TAC);;
let NSQ_RY = prove
 (`forall m c1 c2 a b. nsq m c1 c2 a b ==> nsq m c1 (m - c2) b a`,
  REWRITE_TAC[nsq] THEN REAL_ARITH_TAC);;
let NSQ_SW = prove
 (`forall m c1 c2 a b. nsq m c1 c2 a b ==> nsq m c2 c1 b a`,
  REWRITE_TAC[nsq] THEN REAL_ARITH_TAC);;

let VEC2_ETA_L = prove
 (`forall z:real^2. vector[z$1; z$2] = z`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let RSQ_RX_VEC = prove
 (`forall m x y c1 c2 a b.
     vector[x; y] IN rsq (m - c1) c2 b a <=> vector[m - x; y] IN rsq c1 c2 a b`,
  REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;
let RSQ_RY_VEC = prove
 (`forall m x y c1 c2 a b.
     vector[x; y] IN rsq c1 (m - c2) b a <=> vector[x; m - y] IN rsq c1 c2 a b`,
  REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;
let RSQ_SW_VEC = prove
 (`forall x y c1 c2 a b.
     vector[x; y] IN rsq c2 c1 b a <=> vector[y; x] IN rsq c1 c2 a b`,
  REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;

(* Disjointness is preserved. *)
let DISJOINT_RSQ_RX = prove
 (`forall m c1 c2 a b d1 d2 a' b'.
     DISJOINT (rsq c1 c2 a b) (rsq d1 d2 a' b')
     ==> DISJOINT (rsq (m - c1) c2 b a) (rsq (m - d1) d2 b' a')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
  DISCH_TAC THEN X_GEN_TAC `z:real^2` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[m - (z:real^2)$1; z$2]:real^2`) THEN
  REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;
let DISJOINT_RSQ_RY = prove
 (`forall m c1 c2 a b d1 d2 a' b'.
     DISJOINT (rsq c1 c2 a b) (rsq d1 d2 a' b')
     ==> DISJOINT (rsq c1 (m - c2) b a) (rsq d1 (m - d2) b' a')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
  DISCH_TAC THEN X_GEN_TAC `z:real^2` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[(z:real^2)$1; m - z$2]:real^2`) THEN
  REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;
let DISJOINT_RSQ_SW = prove
 (`forall c1 c2 a b d1 d2 a' b'.
     DISJOINT (rsq c1 c2 a b) (rsq d1 d2 a' b')
     ==> DISJOINT (rsq c2 c1 b a) (rsq d2 d1 b' a')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
  DISCH_TAC THEN X_GEN_TAC `z:real^2` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[(z:real^2)$2; z$1]:real^2`) THEN
  REWRITE_TAC[rsq; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Exactly one point per square.                                             *)
(* ------------------------------------------------------------------------- *)

let ONE_EACH = prove
 (`forall n (S:num->real^2->bool) (P:num->real^2).
     (forall i j. i < n /\ j < n /\ ~(i = j) ==> DISJOINT (S i) (S j)) /\
     (forall i. i < n ==> exists k. k < n /\ P k IN S i)
     ==> (forall k. k < n ==> exists i. i < n /\ P k IN S i) /\
         (forall i k k'. i < n /\ k < n /\ k' < n /\ P k IN S i /\ P k' IN S i ==> k = k')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `f:num->num`) THEN
  SUBGOAL_THEN `forall i j. i:num < n /\ j < n /\ (f:num->num) i = f j ==> i = j` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> false) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `(P:num->real^2) (f(i:num))`) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{i:num | i < n}`; `f:num->num`] SURJECTIVE_IFF_INJECTIVE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `forall i j z. i:num < n /\ j < n /\ z IN (S:num->real^2->bool) i /\ z IN S j
                  ==> i = j` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> false) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `DISJOINT ((S:num->real^2->bool) i') (S j)` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:num->num) i = k /\ f i = k'` (fun th -> REWRITE_TAC[GSYM th]) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1
                    then MP_TAC(SPEC `k:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `i:num = j` (fun th -> ASM_REWRITE_TAC[th]) THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1
                    then MP_TAC(SPEC `k':num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `i:num = j` (fun th -> ASM_REWRITE_TAC[th]) THEN ASM_MESON_TAC[]]);;
