(* ========================================================================= *)
(* The 11 FourSquareVariant cases (Jatloe: Compact/Cases/FourSquareVariant,  *)
(* Bridge/FourSquareCaseVariant): the template FourSquareLowerBarrier with   *)
(* extra forced owners, discharged by the generic bridge.                    *)
(* Result: VARIANT_CASE_THMS : (int * thm) list  (row index, |- EXCLUDED_ROW) *)
(* ========================================================================= *)
needs "n12/cases/case_util.ml";;
needs "n12/geometry/gen_bridge.ml";;
needs "n12/geometry/cornerpair.ml";;
needs "n12/geometry/var_data.ml";;
needs "n12/geometry/FourSquareLowerBarrier.ml";;


let var_case_thm (cid, fam, doms, trf, masks, owned, lb, rb) =
  let (mk, me) = chop_list 4 masks and (ok, oe) = chop_list 4 owned in
  gen_case_thm_x (zip me oe) FSLB_IMPOSSIBLE (cid, fam, doms, trf, mk, ok);;

let VARIANT_CASE_THMS =
  run_cases "VARIANT" var_case_thm (fun (cid,_,_,_,_,_,_,_) -> cid) VAR_FourSquareVariant;;
