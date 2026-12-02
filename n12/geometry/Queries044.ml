(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries044.lean *)
(* (N12Compact.HistoricalOwnership.Queries): exact inherited local queries.  Each Lean *)
(* checked_local_query is registered with slq_hist n (SharedLocalQueries.ml):*)
(* the HOL kernel re-proves the query from its inside / outside points     *)
(* (a .hull query: its three hull points inside, its fourth point outside; *)
(* a .four query: the transformed FourPointDatum A, B inside, P, E outside; *)
(* a .short query: its cluster points inside, the pattern points outside).  *)
(* HOQ_QUERYn : |- !c1 c2 a b l. &1 < l ==> l <= &1001 / &1000 ==>  *)
(*   a * a + b * b = &1 ==> owalls .. ==> owned .. = set_of_list (bits m)   *)
(*   ==> auxown k c1 c2 a b l = set_of_list owned ==> F   (LocalQuery.sound) *)
(* ========================================================================= *)

needs "n12/geometry/SharedLocalQueries.ml";;

(* Lean: query1408 *)
let HOQ_QUERY1408 = par_future (fun () ->
 slq_hist 1408 (1024, 0, [0; 2],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1409 *)
let HOQ_QUERY1409 = par_future (fun () ->
 slq_hist 1409 (1024, 0, [1; 2],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1410 *)
let HOQ_QUERY1410 = par_future (fun () ->
 slq_hist 1410 (1024, 0, [0; 3],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1411 *)
let HOQ_QUERY1411 = par_future (fun () ->
 slq_hist 1411 (1024, 0, [1; 3],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1412 *)
let HOQ_QUERY1412 = par_future (fun () ->
 slq_hist 1412 (1024, 0, [2; 3],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1413 *)
let HOQ_QUERY1413 = par_future (fun () ->
 slq_hist 1413 (1024, 0, [0; 4],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "87/50")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1414 *)
let HOQ_QUERY1414 = par_future (fun () ->
 slq_hist 1414 (1024, 0, [1; 4],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1415 *)
let HOQ_QUERY1415 = par_future (fun () ->
 slq_hist 1415 (1024, 0, [2; 4],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "87/50")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1416 *)
let HOQ_QUERY1416 = par_future (fun () ->
 slq_hist 1416 (1024, 0, [3; 4],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1417 *)
let HOQ_QUERY1417 = par_future (fun () ->
 slq_hist 1417 (1024, 0, [0; 5],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "1", nlin_rat "87/50")],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query1418 *)
let HOQ_QUERY1418 = par_future (fun () ->
 slq_hist 1418 (1024, 0, [1; 5],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "1", nlin_rat "113/50")],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query1419 *)
let HOQ_QUERY1419 = par_future (fun () ->
 slq_hist 1419 (1024, 0, [2; 5],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "113/50")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query1420 *)
let HOQ_QUERY1420 = par_future (fun () ->
 slq_hist 1420 (1024, 0, [0; 6],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1421 *)
let HOQ_QUERY1421 = par_future (fun () ->
 slq_hist 1421 (1024, 0, [1; 6],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query1422 *)
let HOQ_QUERY1422 = par_future (fun () ->
 slq_hist 1422 (1024, 0, [2; 6],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1423 *)
let HOQ_QUERY1423 = par_future (fun () ->
 slq_hist 1423 (1024, 0, [3; 6],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1424 *)
let HOQ_QUERY1424 = par_future (fun () ->
 slq_hist 1424 (1024, 0, [4; 6],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1425 *)
let HOQ_QUERY1425 = par_future (fun () ->
 slq_hist 1425 (1024, 0, [5; 6],
  [(nlin_rat "2", nlin_rat "113/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1426 *)
let HOQ_QUERY1426 = par_future (fun () ->
 slq_hist 1426 (1024, 0, [0; 7],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1427 *)
let HOQ_QUERY1427 = par_future (fun () ->
 slq_hist 1427 (1024, 0, [1; 7],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1428 *)
let HOQ_QUERY1428 = par_future (fun () ->
 slq_hist 1428 (1024, 0, [2; 7],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query1429 *)
let HOQ_QUERY1429 = par_future (fun () ->
 slq_hist 1429 (1024, 0, [3; 7],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1430 *)
let HOQ_QUERY1430 = par_future (fun () ->
 slq_hist 1430 (1024, 0, [4; 7],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "87/50")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1431 *)
let HOQ_QUERY1431 = par_future (fun () ->
 slq_hist 1431 (1024, 0, [6; 7],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "12/5", nlin_rat "1")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1432 *)
let HOQ_QUERY1432 = par_future (fun () ->
 slq_hist 1432 (1024, 0, [0; 8],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query1433 *)
let HOQ_QUERY1433 = par_future (fun () ->
 slq_hist 1433 (1024, 0, [1; 8],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1434 *)
let HOQ_QUERY1434 = par_future (fun () ->
 slq_hist 1434 (1024, 0, [2; 8],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1435 *)
let HOQ_QUERY1435 = par_future (fun () ->
 slq_hist 1435 (1024, 0, [3; 8],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1436 *)
let HOQ_QUERY1436 = par_future (fun () ->
 slq_hist 1436 (1024, 0, [4; 8],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1437 *)
let HOQ_QUERY1437 = par_future (fun () ->
 slq_hist 1437 (1024, 0, [6; 8],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1438 *)
let HOQ_QUERY1438 = par_future (fun () ->
 slq_hist 1438 (1024, 0, [7; 8],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "3", nlin_rat "113/50"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query1439 *)
let HOQ_QUERY1439 = par_future (fun () ->
 slq_hist 1439 (1024, 0, [0; 9],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "113/50")],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "87/50")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY1408 = par_force HOQ_QUERY1408
and HOQ_QUERY1409 = par_force HOQ_QUERY1409
and HOQ_QUERY1410 = par_force HOQ_QUERY1410
and HOQ_QUERY1411 = par_force HOQ_QUERY1411
and HOQ_QUERY1412 = par_force HOQ_QUERY1412
and HOQ_QUERY1413 = par_force HOQ_QUERY1413
and HOQ_QUERY1414 = par_force HOQ_QUERY1414
and HOQ_QUERY1415 = par_force HOQ_QUERY1415
and HOQ_QUERY1416 = par_force HOQ_QUERY1416
and HOQ_QUERY1417 = par_force HOQ_QUERY1417
and HOQ_QUERY1418 = par_force HOQ_QUERY1418
and HOQ_QUERY1419 = par_force HOQ_QUERY1419
and HOQ_QUERY1420 = par_force HOQ_QUERY1420
and HOQ_QUERY1421 = par_force HOQ_QUERY1421
and HOQ_QUERY1422 = par_force HOQ_QUERY1422
and HOQ_QUERY1423 = par_force HOQ_QUERY1423
and HOQ_QUERY1424 = par_force HOQ_QUERY1424
and HOQ_QUERY1425 = par_force HOQ_QUERY1425
and HOQ_QUERY1426 = par_force HOQ_QUERY1426
and HOQ_QUERY1427 = par_force HOQ_QUERY1427
and HOQ_QUERY1428 = par_force HOQ_QUERY1428
and HOQ_QUERY1429 = par_force HOQ_QUERY1429
and HOQ_QUERY1430 = par_force HOQ_QUERY1430
and HOQ_QUERY1431 = par_force HOQ_QUERY1431
and HOQ_QUERY1432 = par_force HOQ_QUERY1432
and HOQ_QUERY1433 = par_force HOQ_QUERY1433
and HOQ_QUERY1434 = par_force HOQ_QUERY1434
and HOQ_QUERY1435 = par_force HOQ_QUERY1435
and HOQ_QUERY1436 = par_force HOQ_QUERY1436
and HOQ_QUERY1437 = par_force HOQ_QUERY1437
and HOQ_QUERY1438 = par_force HOQ_QUERY1438
and HOQ_QUERY1439 = par_force HOQ_QUERY1439;;
