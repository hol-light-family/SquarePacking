(* ========================================================================= *)
(* Port of Compact/Bridge/C981DomainReuse/Queries05.lean                     *)
(* (N12Compact.C981DomainSubset): exact inherited local queries.  Each Lean *)
(* checked_local_query is registered with slq_new (SharedLocalQueries.ml):  *)
(* the HOL kernel re-proves the query from its inside / outside points     *)
(* (a .hull query: its three hull points inside, its fourth point outside; *)
(* a .four query: the transformed FourPointDatum A, B inside, P, E outside; *)
(* a .short query: its cluster points inside, the pattern points outside).  *)
(* C981DSQ_QUERY976_N : |- !c1 c2 a b l. &1 < l ==> l <= &1001 / &1000 ==>  *)
(*   a * a + b * b = &1 ==> owalls .. ==> owned .. = set_of_list (bits m)   *)
(*   ==> auxown k c1 c2 a b l = set_of_list owned ==> F   (LocalQuery.sound) *)
(* ========================================================================= *)

needs "n12/geometry/SharedLocalQueries.ml";;

(* Lean: query976_629 *)
let C981DSQ_QUERY976_629 = par_future (fun () ->
 slq_new (1024, 1, [5; 6],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "113/50", nlin_rat "1")],
  [(nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query976_630 *)
let C981DSQ_QUERY976_630 = par_future (fun () ->
 slq_new (1024, 1, [0; 7],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query976_631 *)
let C981DSQ_QUERY976_631 = par_future (fun () ->
 slq_new (1024, 1, [1; 7],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query976_632 *)
let C981DSQ_QUERY976_632 = par_future (fun () ->
 slq_new (1024, 1, [2; 7],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query976_633 *)
let C981DSQ_QUERY976_633 = par_future (fun () ->
 slq_new (1024, 1, [5; 7],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query976_634 *)
let C981DSQ_QUERY976_634 = par_future (fun () ->
 slq_new (1024, 1, [8],
  [(nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query976_635 *)
let C981DSQ_QUERY976_635 = par_future (fun () ->
 slq_new (1024, 1, [0; 8],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query976_636 *)
let C981DSQ_QUERY976_636 = par_future (fun () ->
 slq_new (1024, 1, [1; 8],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query976_637 *)
let C981DSQ_QUERY976_637 = par_future (fun () ->
 slq_new (1024, 1, [2; 8],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query976_638 *)
let C981DSQ_QUERY976_638 = par_future (fun () ->
 slq_new (1024, 1, [3; 8],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query976_639 *)
let C981DSQ_QUERY976_639 = par_future (fun () ->
 slq_new (1024, 1, [4; 8],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query976_640 *)
let C981DSQ_QUERY976_640 = par_future (fun () ->
 slq_new (1024, 1, [5; 8],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query976_641 *)
let C981DSQ_QUERY976_641 = par_future (fun () ->
 slq_new (1024, 1, [7; 8],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "3", nlin_rat "8/5")],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query976_642 *)
let C981DSQ_QUERY976_642 = par_future (fun () ->
 slq_new (1024, 1, [0; 9],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query976_643 *)
let C981DSQ_QUERY976_643 = par_future (fun () ->
 slq_new (1024, 1, [1; 9],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query976_644 *)
let C981DSQ_QUERY976_644 = par_future (fun () ->
 slq_new (1024, 1, [2; 9],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query976_645 *)
let C981DSQ_QUERY976_645 = par_future (fun () ->
 slq_new (1024, 1, [3; 9],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query976_646 *)
let C981DSQ_QUERY976_646 = par_future (fun () ->
 slq_new (1024, 1, [4; 9],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query976_647 *)
let C981DSQ_QUERY976_647 = par_future (fun () ->
 slq_new (1024, 1, [5; 9],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query976_648 *)
let C981DSQ_QUERY976_648 = par_future (fun () ->
 slq_new (1024, 1, [8; 9],
  [(nlin_rat "3", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query976_649 *)
let C981DSQ_QUERY976_649 = par_future (fun () ->
 slq_new (1024, 2, [5; 16; 18],
  [(nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query976_650 *)
let C981DSQ_QUERY976_650 = par_future (fun () ->
 slq_new (1024, 2, [3; 5; 16],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query976_651 *)
let C981DSQ_QUERY976_651 = par_future (fun () ->
 slq_new (1024, 2, [3; 5; 13; 16],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query976_652 *)
let C981DSQ_QUERY976_652 = par_future (fun () ->
 slq_new (1024, 2, [3; 5; 14; 16],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query976_653 *)
let C981DSQ_QUERY976_653 = par_future (fun () ->
 slq_new (1024, 2, [3; 5; 17],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* the 25 computations above are independent and run in parallel (par.ml) *)
let C981DSQ_QUERY976_629 = par_force C981DSQ_QUERY976_629
and C981DSQ_QUERY976_630 = par_force C981DSQ_QUERY976_630
and C981DSQ_QUERY976_631 = par_force C981DSQ_QUERY976_631
and C981DSQ_QUERY976_632 = par_force C981DSQ_QUERY976_632
and C981DSQ_QUERY976_633 = par_force C981DSQ_QUERY976_633
and C981DSQ_QUERY976_634 = par_force C981DSQ_QUERY976_634
and C981DSQ_QUERY976_635 = par_force C981DSQ_QUERY976_635
and C981DSQ_QUERY976_636 = par_force C981DSQ_QUERY976_636
and C981DSQ_QUERY976_637 = par_force C981DSQ_QUERY976_637
and C981DSQ_QUERY976_638 = par_force C981DSQ_QUERY976_638
and C981DSQ_QUERY976_639 = par_force C981DSQ_QUERY976_639
and C981DSQ_QUERY976_640 = par_force C981DSQ_QUERY976_640
and C981DSQ_QUERY976_641 = par_force C981DSQ_QUERY976_641
and C981DSQ_QUERY976_642 = par_force C981DSQ_QUERY976_642
and C981DSQ_QUERY976_643 = par_force C981DSQ_QUERY976_643
and C981DSQ_QUERY976_644 = par_force C981DSQ_QUERY976_644
and C981DSQ_QUERY976_645 = par_force C981DSQ_QUERY976_645
and C981DSQ_QUERY976_646 = par_force C981DSQ_QUERY976_646
and C981DSQ_QUERY976_647 = par_force C981DSQ_QUERY976_647
and C981DSQ_QUERY976_648 = par_force C981DSQ_QUERY976_648
and C981DSQ_QUERY976_649 = par_force C981DSQ_QUERY976_649
and C981DSQ_QUERY976_650 = par_force C981DSQ_QUERY976_650
and C981DSQ_QUERY976_651 = par_force C981DSQ_QUERY976_651
and C981DSQ_QUERY976_652 = par_force C981DSQ_QUERY976_652
and C981DSQ_QUERY976_653 = par_force C981DSQ_QUERY976_653;;
