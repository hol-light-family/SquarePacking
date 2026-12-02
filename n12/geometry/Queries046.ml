(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries046.lean                          *)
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

(* Lean: query1472 *)
let HOQ_QUERY1472 = par_future (fun () ->
 slq_hist 1472 (1024, 1, [5; 8],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1473 *)
let HOQ_QUERY1473 = par_future (fun () ->
 slq_hist 1473 (1024, 1, [7; 8],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "3", nlin_rat "8/5")],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1474 *)
let HOQ_QUERY1474 = par_future (fun () ->
 slq_hist 1474 (1024, 1, [0; 9],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query1475 *)
let HOQ_QUERY1475 = par_future (fun () ->
 slq_hist 1475 (1024, 1, [1; 9],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1476 *)
let HOQ_QUERY1476 = par_future (fun () ->
 slq_hist 1476 (1024, 1, [2; 9],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1477 *)
let HOQ_QUERY1477 = par_future (fun () ->
 slq_hist 1477 (1024, 1, [3; 9],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1478 *)
let HOQ_QUERY1478 = par_future (fun () ->
 slq_hist 1478 (1024, 1, [4; 9],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1479 *)
let HOQ_QUERY1479 = par_future (fun () ->
 slq_hist 1479 (1024, 1, [5; 9],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1480 *)
let HOQ_QUERY1480 = par_future (fun () ->
 slq_hist 1480 (1024, 1, [8; 9],
  [(nlin_rat "3", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1481 *)
let HOQ_QUERY1481 = par_future (fun () ->
 slq_hist 1481 (1024, 2, [5; 16; 18],
  [(nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1482 *)
let HOQ_QUERY1482 = par_future (fun () ->
 slq_hist 1482 (1024, 2, [3; 5; 16],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1483 *)
let HOQ_QUERY1483 = par_future (fun () ->
 slq_hist 1483 (1024, 2, [3; 5; 13; 16],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1484 *)
let HOQ_QUERY1484 = par_future (fun () ->
 slq_hist 1484 (1024, 2, [3; 5; 14; 16],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1485 *)
let HOQ_QUERY1485 = par_future (fun () ->
 slq_hist 1485 (1024, 2, [3; 5; 17],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query1486 *)
let HOQ_QUERY1486 = par_future (fun () ->
 slq_hist 1486 (1024, 2, [3; 5; 13; 17],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query1487 *)
let HOQ_QUERY1487 = par_future (fun () ->
 slq_hist 1487 (1024, 2, [3; 5; 16; 17],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query1488 *)
let HOQ_QUERY1488 = par_future (fun () ->
 slq_hist 1488 (1024, 2, [3; 5; 16; 18],
  [(nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1489 *)
let HOQ_QUERY1489 = par_future (fun () ->
 slq_hist 1489 (1024, 2, [3; 5; 19],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1490 *)
let HOQ_QUERY1490 = par_future (fun () ->
 slq_hist 1490 (1024, 2, [3; 5; 16; 19],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1491 *)
let HOQ_QUERY1491 = par_future (fun () ->
 slq_hist 1491 (1024, 2, [3; 5; 17; 19],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query1492 *)
let HOQ_QUERY1492 = par_future (fun () ->
 slq_hist 1492 (1024, 2, [4; 5; 17],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "2", nlin_rat "87/50")],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1493 *)
let HOQ_QUERY1493 = par_future (fun () ->
 slq_hist 1493 (1024, 2, [4; 5; 13; 17],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "2", nlin_rat "87/50")],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1494 *)
let HOQ_QUERY1494 = par_future (fun () ->
 slq_hist 1494 (1024, 2, [4; 5; 14; 17],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "2", nlin_rat "87/50")],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1495 *)
let HOQ_QUERY1495 = par_future (fun () ->
 slq_hist 1495 (1024, 2, [4; 5; 16; 18],
  [(nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1496 *)
let HOQ_QUERY1496 = par_future (fun () ->
 slq_hist 1496 (1024, 2, [4; 5; 19],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1497 *)
let HOQ_QUERY1497 = par_future (fun () ->
 slq_hist 1497 (1024, 2, [4; 5; 17; 19],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1498 *)
let HOQ_QUERY1498 = par_future (fun () ->
 slq_hist 1498 (1024, 2, [7; 13; 16],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1499 *)
let HOQ_QUERY1499 = par_future (fun () ->
 slq_hist 1499 (1024, 2, [7; 14; 16],
  [(nlin_rat "87/50", nlin_rat "3"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query1500 *)
let HOQ_QUERY1500 = par_future (fun () ->
 slq_hist 1500 (1024, 2, [7; 13; 17],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1501 *)
let HOQ_QUERY1501 = par_future (fun () ->
 slq_hist 1501 (1024, 2, [7; 14; 17],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1502 *)
let HOQ_QUERY1502 = par_future (fun () ->
 slq_hist 1502 (1024, 2, [7; 16; 18],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "3", nlin_rat "8/5")],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1503 *)
let HOQ_QUERY1503 = par_future (fun () ->
 slq_hist 1503 (1024, 2, [5; 7; 14; 16],
  [(nlin_rat "87/50", nlin_rat "3"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY1472 = par_force HOQ_QUERY1472
and HOQ_QUERY1473 = par_force HOQ_QUERY1473
and HOQ_QUERY1474 = par_force HOQ_QUERY1474
and HOQ_QUERY1475 = par_force HOQ_QUERY1475
and HOQ_QUERY1476 = par_force HOQ_QUERY1476
and HOQ_QUERY1477 = par_force HOQ_QUERY1477
and HOQ_QUERY1478 = par_force HOQ_QUERY1478
and HOQ_QUERY1479 = par_force HOQ_QUERY1479
and HOQ_QUERY1480 = par_force HOQ_QUERY1480
and HOQ_QUERY1481 = par_force HOQ_QUERY1481
and HOQ_QUERY1482 = par_force HOQ_QUERY1482
and HOQ_QUERY1483 = par_force HOQ_QUERY1483
and HOQ_QUERY1484 = par_force HOQ_QUERY1484
and HOQ_QUERY1485 = par_force HOQ_QUERY1485
and HOQ_QUERY1486 = par_force HOQ_QUERY1486
and HOQ_QUERY1487 = par_force HOQ_QUERY1487
and HOQ_QUERY1488 = par_force HOQ_QUERY1488
and HOQ_QUERY1489 = par_force HOQ_QUERY1489
and HOQ_QUERY1490 = par_force HOQ_QUERY1490
and HOQ_QUERY1491 = par_force HOQ_QUERY1491
and HOQ_QUERY1492 = par_force HOQ_QUERY1492
and HOQ_QUERY1493 = par_force HOQ_QUERY1493
and HOQ_QUERY1494 = par_force HOQ_QUERY1494
and HOQ_QUERY1495 = par_force HOQ_QUERY1495
and HOQ_QUERY1496 = par_force HOQ_QUERY1496
and HOQ_QUERY1497 = par_force HOQ_QUERY1497
and HOQ_QUERY1498 = par_force HOQ_QUERY1498
and HOQ_QUERY1499 = par_force HOQ_QUERY1499
and HOQ_QUERY1500 = par_force HOQ_QUERY1500
and HOQ_QUERY1501 = par_force HOQ_QUERY1501
and HOQ_QUERY1502 = par_force HOQ_QUERY1502
and HOQ_QUERY1503 = par_force HOQ_QUERY1503;;
