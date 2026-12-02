(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries048.lean                          *)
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

(* Lean: query1536 *)
let HOQ_QUERY1536 = par_future (fun () ->
 slq_hist 1536 (1024, 2, [8; 9; 19],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1537 *)
let HOQ_QUERY1537 = par_future (fun () ->
 slq_hist 1537 (1024, 2, [8; 9; 17; 19],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1538 *)
let HOQ_QUERY1538 = par_future (fun () ->
 slq_hist 1538 (33792, 0, [0],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1539 *)
let HOQ_QUERY1539 = par_future (fun () ->
 slq_hist 1539 (33792, 0, [1],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1540 *)
let HOQ_QUERY1540 = par_future (fun () ->
 slq_hist 1540 (33792, 0, [0; 1],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1541 *)
let HOQ_QUERY1541 = par_future (fun () ->
 slq_hist 1541 (33792, 0, [2],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query1542 *)
let HOQ_QUERY1542 = par_future (fun () ->
 slq_hist 1542 (33792, 0, [0; 2],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1543 *)
let HOQ_QUERY1543 = par_future (fun () ->
 slq_hist 1543 (33792, 0, [1; 2],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1544 *)
let HOQ_QUERY1544 = par_future (fun () ->
 slq_hist 1544 (33792, 0, [0; 3],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1545 *)
let HOQ_QUERY1545 = par_future (fun () ->
 slq_hist 1545 (33792, 0, [1; 3],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1546 *)
let HOQ_QUERY1546 = par_future (fun () ->
 slq_hist 1546 (33792, 0, [2; 3],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1547 *)
let HOQ_QUERY1547 = par_future (fun () ->
 slq_hist 1547 (33792, 0, [4],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1548 *)
let HOQ_QUERY1548 = par_future (fun () ->
 slq_hist 1548 (33792, 0, [0; 4],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1549 *)
let HOQ_QUERY1549 = par_future (fun () ->
 slq_hist 1549 (33792, 0, [1; 4],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1550 *)
let HOQ_QUERY1550 = par_future (fun () ->
 slq_hist 1550 (33792, 0, [2; 4],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1551 *)
let HOQ_QUERY1551 = par_future (fun () ->
 slq_hist 1551 (33792, 0, [3; 4],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1552 *)
let HOQ_QUERY1552 = par_future (fun () ->
 slq_hist 1552 (33792, 0, [0; 5],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1553 *)
let HOQ_QUERY1553 = par_future (fun () ->
 slq_hist 1553 (33792, 0, [1; 5],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "2", nlin_rat "113/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1554 *)
let HOQ_QUERY1554 = par_future (fun () ->
 slq_hist 1554 (33792, 0, [2; 5],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query1555 *)
let HOQ_QUERY1555 = par_future (fun () ->
 slq_hist 1555 (33792, 0, [6],
  [(nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1556 *)
let HOQ_QUERY1556 = par_future (fun () ->
 slq_hist 1556 (33792, 0, [0; 6],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1557 *)
let HOQ_QUERY1557 = par_future (fun () ->
 slq_hist 1557 (33792, 0, [1; 6],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1558 *)
let HOQ_QUERY1558 = par_future (fun () ->
 slq_hist 1558 (33792, 0, [2; 6],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query1559 *)
let HOQ_QUERY1559 = par_future (fun () ->
 slq_hist 1559 (33792, 0, [3; 6],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1560 *)
let HOQ_QUERY1560 = par_future (fun () ->
 slq_hist 1560 (33792, 0, [4; 6],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1561 *)
let HOQ_QUERY1561 = par_future (fun () ->
 slq_hist 1561 (33792, 0, [5; 6],
  [(nlin_rat "2", nlin_rat "113/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1562 *)
let HOQ_QUERY1562 = par_future (fun () ->
 slq_hist 1562 (33792, 0, [0; 7],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1563 *)
let HOQ_QUERY1563 = par_future (fun () ->
 slq_hist 1563 (33792, 0, [1; 7],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1564 *)
let HOQ_QUERY1564 = par_future (fun () ->
 slq_hist 1564 (33792, 0, [2; 7],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query1565 *)
let HOQ_QUERY1565 = par_future (fun () ->
 slq_hist 1565 (33792, 0, [4; 7],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1566 *)
let HOQ_QUERY1566 = par_future (fun () ->
 slq_hist 1566 (33792, 0, [6; 7],
  [(nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1567 *)
let HOQ_QUERY1567 = par_future (fun () ->
 slq_hist 1567 (33792, 0, [8],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "2", nlin_rat "113/50")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY1536 = par_force HOQ_QUERY1536
and HOQ_QUERY1537 = par_force HOQ_QUERY1537
and HOQ_QUERY1538 = par_force HOQ_QUERY1538
and HOQ_QUERY1539 = par_force HOQ_QUERY1539
and HOQ_QUERY1540 = par_force HOQ_QUERY1540
and HOQ_QUERY1541 = par_force HOQ_QUERY1541
and HOQ_QUERY1542 = par_force HOQ_QUERY1542
and HOQ_QUERY1543 = par_force HOQ_QUERY1543
and HOQ_QUERY1544 = par_force HOQ_QUERY1544
and HOQ_QUERY1545 = par_force HOQ_QUERY1545
and HOQ_QUERY1546 = par_force HOQ_QUERY1546
and HOQ_QUERY1547 = par_force HOQ_QUERY1547
and HOQ_QUERY1548 = par_force HOQ_QUERY1548
and HOQ_QUERY1549 = par_force HOQ_QUERY1549
and HOQ_QUERY1550 = par_force HOQ_QUERY1550
and HOQ_QUERY1551 = par_force HOQ_QUERY1551
and HOQ_QUERY1552 = par_force HOQ_QUERY1552
and HOQ_QUERY1553 = par_force HOQ_QUERY1553
and HOQ_QUERY1554 = par_force HOQ_QUERY1554
and HOQ_QUERY1555 = par_force HOQ_QUERY1555
and HOQ_QUERY1556 = par_force HOQ_QUERY1556
and HOQ_QUERY1557 = par_force HOQ_QUERY1557
and HOQ_QUERY1558 = par_force HOQ_QUERY1558
and HOQ_QUERY1559 = par_force HOQ_QUERY1559
and HOQ_QUERY1560 = par_force HOQ_QUERY1560
and HOQ_QUERY1561 = par_force HOQ_QUERY1561
and HOQ_QUERY1562 = par_force HOQ_QUERY1562
and HOQ_QUERY1563 = par_force HOQ_QUERY1563
and HOQ_QUERY1564 = par_force HOQ_QUERY1564
and HOQ_QUERY1565 = par_force HOQ_QUERY1565
and HOQ_QUERY1566 = par_force HOQ_QUERY1566
and HOQ_QUERY1567 = par_force HOQ_QUERY1567;;
