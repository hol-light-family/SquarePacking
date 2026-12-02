(* ========================================================================= *)
(* Phase 2: Compact/Completion/FiniteCases/C997Domains.lean.                 *)
(* Seven authentic C997 owner domains (with the actual 3/3 budget), as      *)
(* theorems  |- cdom c997e_family mask [allowed]  (Lean CertifiedDomain     *)
(* family with these mask / allowed fields).  The private budget lemmas are *)
(* checked inside ro_combined / ro_transformed; cached = cdom_cache.         *)
(* ========================================================================= *)

needs "n12/geometry/CP_FiniteCases_C997Entrance.ml";;
needs "n12/geometry/Helpers.ml";;

(* Lean: budget_count (private) *)
let C997D_BUDGET_COUNT = par_future (fun () ->
 prove
 (`forall k. k < 2 ==> CARD (c997e_family INTER auxex k) = 3`,
  REWRITE_TAC[ARITH_RULE `k < 2 <=> k = 0 \/ k = 1`] THEN GEN_TAC THEN
  DISCH_THEN (DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[card_exempt C997E_F 0; card_exempt C997E_F 1]));;

(* Lean: southwest *)
let C997D_SOUTHWEST = par_future (fun () ->
 cdom_cache (ro_combined C997E_F 1) `[{2,12}; {2,10,12}]`);;

(* Lean: bottom *)
let C997D_BOTTOM = par_future (fun () ->
 cdom_cache (ro_combined C997E_F 19) `[{2,12}; {2,10,12}; {2,12,15}; {6,15}; {6,12,15}; {6,15,18}; {2,4,12}; {2,4,12,15}; {2,6,12,15}; {4,6,15}; {4,6,12,15}]`);;

(* Lean: southwestCentral *)
let C997D_SOUTHWEST_CENTRAL = par_future (fun () ->
 cdom_cache (ro_combined C997E_F 6) `[{0,10}; {0,12}; {0,13}; {0,10,12}; {0,10,13}; {0,12,13}; {2,10}; {2,12}; {2,13}; {2,10,12}; {2,10,13}; {2,12,13}; {4,10}; {4,12}; {4,13}; {4,10,12}; {4,10,13}; {4,12,13}; {4,12,15}; {4,12,16}; {4,13,15}; {4,13,16}; {0,1,13}; {0,1,10,13}; {0,1,11,13}; {0,1,12,13}; {0,2,10}; {0,2,12}; {0,2,13}; {0,2,10,12}; {0,2,10,13}; {0,2,12,13}; {0,4,10}; {0,4,12}; {0,4,13}; {0,4,10,12}; {0,4,10,13}; {0,4,12,13}; {0,4,12,15}; {0,4,12,16}; {0,4,13,15}; {0,4,13,16}; {0,5,13}; {0,5,10,13}; {0,5,12,13}; {1,4,13}; {1,4,12,13}; {1,4,13,15}; {1,4,13,16}; {2,4,10}; {2,4,12}; {2,4,13}; {2,4,10,12}; {2,4,10,13}; {2,4,12,13}; {2,4,12,15}; {2,4,12,16}; {2,4,13,16}; {4,5,13}; {4,5,10,13}; {4,5,12,13}; {4,5,13,15}; {4,5,13,16}; {4,6,12,15}]`);;

(* Lean: top *)
let C997D_TOP = par_future (fun () ->
 cdom_cache (ro_combined C997E_F 24) `[{3,14}; {3,11,14}; {3,14,17}; {7,17}; {7,14,17}; {7,17,19}; {3,5,14}; {3,5,14,17}; {3,7,14,17}; {5,7,17}; {5,7,14,17}]`);;

(* Lean: southeast *)
let C997D_SOUTHEAST = par_future (fun () ->
 cdom_cache (ro_combined C997E_F 8) `[{4,15}; {4,16}; {4,18}; {4,12,15}; {4,12,16}; {4,13,15}; {4,13,16}; {4,15,16}; {4,15,18}; {4,16,18}; {6,15}; {6,16}; {6,18}; {6,15,16}; {6,15,18}; {6,16,18}; {8,15}; {8,16}; {8,18}; {8,15,16}; {8,15,18}; {8,16,18}; {2,4,12,15}; {4,5,16}; {4,5,12,16}; {4,5,13,16}; {4,5,15,16}; {4,5,16,18}; {4,6,15}; {4,6,16}; {4,6,18}; {4,6,12,15}; {4,6,13,15}; {4,6,13,16}; {4,6,15,16}; {4,6,15,18}; {4,6,16,18}; {4,8,15}; {4,8,16}; {4,8,18}; {4,8,12,15}; {4,8,12,16}; {4,8,13,15}; {4,8,13,16}; {4,8,15,16}; {4,8,15,18}; {4,8,16,18}; {4,9,16}; {4,9,12,16}; {4,9,13,16}; {4,9,15,16}; {5,8,16}; {5,8,15,16}; {5,8,16,18}; {6,8,15}; {6,8,16}; {6,8,18}; {6,8,15,16}; {6,8,15,18}; {6,8,16,18}; {8,9,16}; {8,9,15,16}; {8,9,16,18}; {8,9,16,19}]`);;

(* Lean: right *)
let C997D_RIGHT = par_future (fun () ->
 cdom_cache (ro_combined C997E_F 21) `[{8,18}; {8,16,18}; {9,19}; {9,16,19}; {6,8,18}; {7,9,19}; {8,9,18}; {8,9,19}; {8,9,16,18}; {8,9,16,19}; {8,9,18,19}]`);;

(* Lean: northeast (reflected_checked / reflected_included are the list
   computation inside ro_transformed) *)
let C997D_NORTHEAST = par_future (fun () ->
 ro_transformed C997E_F 1024 (false, true, false) 13 RO_REFLECTXF RO_REFLECTXG
    `[{9,19}; {9,16}; {9,17}; {9,16,19}; {9,17,19}; {9,16,17}; {7,19}; {7,16}; {7,17}; {7,16,19}; {7,17,19}; {7,16,17}; {5,19}; {5,16}; {5,17}; {5,16,19}; {5,17,19}; {5,16,17}; {5,13,16}; {5,14,16}; {5,13,17}; {5,14,17}; {8,9,16}; {8,9,16,18}; {8,9,16,19}; {8,9,16,17}; {5,8,16}; {5,8,16,17}; {5,8,13,16}; {5,8,14,16}; {7,9,19}; {7,9,16}; {7,9,17}; {7,9,16,19}; {7,9,17,19}; {7,9,16,17}; {4,9,16}; {4,9,16,19}; {4,9,16,17}; {5,9,19}; {5,9,16}; {5,9,17}; {5,9,16,19}; {5,9,17,19}; {5,9,16,17}; {5,9,13,16}; {5,9,14,16}; {5,9,13,17}; {5,9,14,17}; {5,7,19}; {5,7,16}; {5,7,17}; {5,7,16,19}; {5,7,17,19}; {5,7,16,17}; {5,7,13,16}; {5,7,13,17}; {5,7,14,17}; {4,5,16}; {4,5,16,19}; {4,5,16,17}; {4,5,13,16}; {4,5,14,16}; {3,5,14,17}]`);;
(* the 8 computations above are independent and run in parallel (par.ml) *)
let C997D_BUDGET_COUNT = par_force C997D_BUDGET_COUNT
and C997D_SOUTHWEST = par_force C997D_SOUTHWEST
and C997D_BOTTOM = par_force C997D_BOTTOM
and C997D_SOUTHWEST_CENTRAL = par_force C997D_SOUTHWEST_CENTRAL
and C997D_TOP = par_force C997D_TOP
and C997D_SOUTHEAST = par_force C997D_SOUTHEAST
and C997D_RIGHT = par_force C997D_RIGHT
and C997D_NORTHEAST = par_force C997D_NORTHEAST;;
