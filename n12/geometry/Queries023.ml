(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries023.lean                          *)
(* (N12Compact.HistoricalOwnership.Queries): exact historical local queries.*)
(* Each Lean checked_local_query is registered with slq_hist n               *)
(* (SharedLocalQueries.ml): the HOL kernel re-proves the query from its     *)
(* inside / outside points (a .hull query: its three hull points inside,    *)
(* its fourth point outside; a .four query: the transformed FourPointDatum *)
(* A, B inside, P, E outside; a .short query: its cluster points inside,   *)
(* the transformed pattern points outside).                                 *)
(* HOQ_QUERYN : |- !c1 c2 a b l. &1 < l ==> l <= &1001 / &1000 ==>          *)
(*   a * a + b * b = &1 ==> owalls .. ==> owned .. = set_of_list (bits m)   *)
(*   ==> auxown k c1 c2 a b l = set_of_list owned ==> F   (LocalQuery.sound) *)
(* ========================================================================= *)

needs "n12/geometry/SharedLocalQueries.ml";;

(* Lean: query736 *)
let HOQ_QUERY736 = par_future (fun () ->
 slq_hist 736 (32, 1, [1; 4; 9],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query737 *)
let HOQ_QUERY737 = par_future (fun () ->
 slq_hist 737 (32, 1, [2; 4; 9],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query738 *)
let HOQ_QUERY738 = par_future (fun () ->
 slq_hist 738 (32, 1, [3; 4; 9],
  [(nlin_rat "1543/500", nlin_rat "3"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query739 *)
let HOQ_QUERY739 = par_future (fun () ->
 slq_hist 739 (32, 1, [5; 9],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "1543/500", nlin_rat "2")]));;
(* Lean: query740 *)
let HOQ_QUERY740 = par_future (fun () ->
 slq_hist 740 (32, 1, [0; 5; 9],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query741 *)
let HOQ_QUERY741 = par_future (fun () ->
 slq_hist 741 (32, 1, [1; 5; 9],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query742 *)
let HOQ_QUERY742 = par_future (fun () ->
 slq_hist 742 (32, 1, [2; 5; 9],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query743 *)
let HOQ_QUERY743 = par_future (fun () ->
 slq_hist 743 (32, 1, [3; 5; 9],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query744 *)
let HOQ_QUERY744 = par_future (fun () ->
 slq_hist 744 (32, 1, [4; 5; 9],
  [(nlin_rat "87/50", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query745 *)
let HOQ_QUERY745 = par_future (fun () ->
 slq_hist 745 (32, 1, [6; 9],
  [(nlin_rat "1543/500", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query746 *)
let HOQ_QUERY746 = par_future (fun () ->
 slq_hist 746 (32, 1, [0; 6; 9],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query747 *)
let HOQ_QUERY747 = par_future (fun () ->
 slq_hist 747 (32, 1, [1; 6; 9],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "2"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query748 *)
let HOQ_QUERY748 = par_future (fun () ->
 slq_hist 748 (32, 1, [2; 6; 9],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query749 *)
let HOQ_QUERY749 = par_future (fun () ->
 slq_hist 749 (32, 1, [3; 6; 9],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query750 *)
let HOQ_QUERY750 = par_future (fun () ->
 slq_hist 750 (32, 1, [4; 6; 9],
  [(nlin_rat "87/50", nlin_rat "3"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query751 *)
let HOQ_QUERY751 = par_future (fun () ->
 slq_hist 751 (32, 1, [5; 6; 9],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query752 *)
let HOQ_QUERY752 = par_future (fun () ->
 slq_hist 752 (32, 1, [7; 9],
  [(nlin_rat "1543/500", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "3", nlin_rat "1543/500"); (nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query753 *)
let HOQ_QUERY753 = par_future (fun () ->
 slq_hist 753 (32, 1, [0; 7; 9],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query754 *)
let HOQ_QUERY754 = par_future (fun () ->
 slq_hist 754 (32, 1, [1; 7; 9],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query755 *)
let HOQ_QUERY755 = par_future (fun () ->
 slq_hist 755 (32, 1, [2; 7; 9],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query756 *)
let HOQ_QUERY756 = par_future (fun () ->
 slq_hist 756 (32, 1, [3; 7; 9],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query757 *)
let HOQ_QUERY757 = par_future (fun () ->
 slq_hist 757 (32, 1, [4; 7; 9],
  [(nlin_rat "1543/500", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "3", nlin_rat "1543/500"); (nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query758 *)
let HOQ_QUERY758 = par_future (fun () ->
 slq_hist 758 (32, 1, [5; 7; 9],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query759 *)
let HOQ_QUERY759 = par_future (fun () ->
 slq_hist 759 (32, 1, [6; 7; 9],
  [(nlin_rat "113/50", nlin_rat "2"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query760 *)
let HOQ_QUERY760 = par_future (fun () ->
 slq_hist 760 (32, 1, [8; 9],
  [(nlin_rat "3", nlin_rat "8/5"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "1543/500", nlin_rat "2")]));;
(* Lean: query761 *)
let HOQ_QUERY761 = par_future (fun () ->
 slq_hist 761 (32, 1, [0; 8; 9],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query762 *)
let HOQ_QUERY762 = par_future (fun () ->
 slq_hist 762 (32, 1, [1; 8; 9],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query763 *)
let HOQ_QUERY763 = par_future (fun () ->
 slq_hist 763 (32, 1, [2; 8; 9],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query764 *)
let HOQ_QUERY764 = par_future (fun () ->
 slq_hist 764 (32, 1, [3; 8; 9],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query765 *)
let HOQ_QUERY765 = par_future (fun () ->
 slq_hist 765 (32, 1, [4; 8; 9],
  [(nlin_rat "87/50", nlin_rat "3"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query766 *)
let HOQ_QUERY766 = par_future (fun () ->
 slq_hist 766 (32, 1, [5; 8; 9],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "1543/500", nlin_rat "2")]));;
(* Lean: query767 *)
let HOQ_QUERY767 = par_future (fun () ->
 slq_hist 767 (32, 1, [6; 8; 9],
  [(nlin_rat "113/50", nlin_rat "2"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "1543/500", nlin_rat "2")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY736 = par_force HOQ_QUERY736
and HOQ_QUERY737 = par_force HOQ_QUERY737
and HOQ_QUERY738 = par_force HOQ_QUERY738
and HOQ_QUERY739 = par_force HOQ_QUERY739
and HOQ_QUERY740 = par_force HOQ_QUERY740
and HOQ_QUERY741 = par_force HOQ_QUERY741
and HOQ_QUERY742 = par_force HOQ_QUERY742
and HOQ_QUERY743 = par_force HOQ_QUERY743
and HOQ_QUERY744 = par_force HOQ_QUERY744
and HOQ_QUERY745 = par_force HOQ_QUERY745
and HOQ_QUERY746 = par_force HOQ_QUERY746
and HOQ_QUERY747 = par_force HOQ_QUERY747
and HOQ_QUERY748 = par_force HOQ_QUERY748
and HOQ_QUERY749 = par_force HOQ_QUERY749
and HOQ_QUERY750 = par_force HOQ_QUERY750
and HOQ_QUERY751 = par_force HOQ_QUERY751
and HOQ_QUERY752 = par_force HOQ_QUERY752
and HOQ_QUERY753 = par_force HOQ_QUERY753
and HOQ_QUERY754 = par_force HOQ_QUERY754
and HOQ_QUERY755 = par_force HOQ_QUERY755
and HOQ_QUERY756 = par_force HOQ_QUERY756
and HOQ_QUERY757 = par_force HOQ_QUERY757
and HOQ_QUERY758 = par_force HOQ_QUERY758
and HOQ_QUERY759 = par_force HOQ_QUERY759
and HOQ_QUERY760 = par_force HOQ_QUERY760
and HOQ_QUERY761 = par_force HOQ_QUERY761
and HOQ_QUERY762 = par_force HOQ_QUERY762
and HOQ_QUERY763 = par_force HOQ_QUERY763
and HOQ_QUERY764 = par_force HOQ_QUERY764
and HOQ_QUERY765 = par_force HOQ_QUERY765
and HOQ_QUERY766 = par_force HOQ_QUERY766
and HOQ_QUERY767 = par_force HOQ_QUERY767;;
