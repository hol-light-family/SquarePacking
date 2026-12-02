(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries013.lean                          *)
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

(* Lean: query416 *)
let HOQ_QUERY416 = par_future (fun () ->
 slq_hist 416 (12, 1, [2; 7],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "1")],
  [(nlin_rat "113/50", nlin_rat "1")]));;
(* Lean: query417 *)
let HOQ_QUERY417 = par_future (fun () ->
 slq_hist 417 (12, 1, [3; 7],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "3", nlin_rat "457/500"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query418 *)
let HOQ_QUERY418 = par_future (fun () ->
 slq_hist 418 (12, 1, [4; 7],
  [(nlin_rat "87/50", nlin_rat "3"); (nlin_rat "3", nlin_rat "457/500"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query419 *)
let HOQ_QUERY419 = par_future (fun () ->
 slq_hist 419 (12, 1, [5; 7],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query420 *)
let HOQ_QUERY420 = par_future (fun () ->
 slq_hist 420 (12, 1, [6; 7],
  [(nlin_rat "113/50", nlin_rat "2"); (nlin_rat "3", nlin_rat "457/500"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query421 *)
let HOQ_QUERY421 = par_future (fun () ->
 slq_hist 421 (12, 1, [0; 8],
  [(nlin_rat "3", nlin_rat "457/500"); (nlin_rat "1", nlin_rat "8/5")],
  [(nlin_rat "2", nlin_rat "457/500"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query422 *)
let HOQ_QUERY422 = par_future (fun () ->
 slq_hist 422 (12, 1, [1; 8],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "3", nlin_rat "457/500"); (nlin_rat "3", nlin_rat "8/5")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query423 *)
let HOQ_QUERY423 = par_future (fun () ->
 slq_hist 423 (12, 1, [2; 8],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "1")],
  [(nlin_rat "113/50", nlin_rat "1")]));;
(* Lean: query424 *)
let HOQ_QUERY424 = par_future (fun () ->
 slq_hist 424 (12, 1, [3; 8],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "3", nlin_rat "457/500"); (nlin_rat "3", nlin_rat "8/5")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query425 *)
let HOQ_QUERY425 = par_future (fun () ->
 slq_hist 425 (12, 1, [4; 8],
  [(nlin_rat "1543/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query426 *)
let HOQ_QUERY426 = par_future (fun () ->
 slq_hist 426 (12, 1, [6; 8],
  [(nlin_rat "1543/500", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query427 *)
let HOQ_QUERY427 = par_future (fun () ->
 slq_hist 427 (12, 1, [7; 8],
  [(nlin_rat "1543/500", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query428 *)
let HOQ_QUERY428 = par_future (fun () ->
 slq_hist 428 (12, 1, [9],
  [(nlin_rat "3", nlin_rat "457/500"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "3", nlin_rat "8/5")]));;
(* Lean: query429 *)
let HOQ_QUERY429 = par_future (fun () ->
 slq_hist 429 (12, 1, [0; 9],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "457/500"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query430 *)
let HOQ_QUERY430 = par_future (fun () ->
 slq_hist 430 (12, 1, [1; 9],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "3", nlin_rat "457/500"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query431 *)
let HOQ_QUERY431 = par_future (fun () ->
 slq_hist 431 (12, 1, [2; 9],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "1")],
  [(nlin_rat "113/50", nlin_rat "1")]));;
(* Lean: query432 *)
let HOQ_QUERY432 = par_future (fun () ->
 slq_hist 432 (12, 1, [3; 9],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "3", nlin_rat "457/500"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query433 *)
let HOQ_QUERY433 = par_future (fun () ->
 slq_hist 433 (12, 1, [4; 9],
  [(nlin_rat "87/50", nlin_rat "3"); (nlin_rat "3", nlin_rat "457/500"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query434 *)
let HOQ_QUERY434 = par_future (fun () ->
 slq_hist 434 (12, 1, [5; 9],
  [(nlin_rat "3", nlin_rat "457/500"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "3", nlin_rat "8/5")]));;
(* Lean: query435 *)
let HOQ_QUERY435 = par_future (fun () ->
 slq_hist 435 (12, 1, [6; 9],
  [(nlin_rat "3", nlin_rat "457/500"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "3", nlin_rat "8/5")]));;
(* Lean: query436 *)
let HOQ_QUERY436 = par_future (fun () ->
 slq_hist 436 (12, 1, [7; 9],
  [(nlin_rat "3", nlin_rat "457/500"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "3", nlin_rat "8/5")]));;
(* Lean: query437 *)
let HOQ_QUERY437 = par_future (fun () ->
 slq_hist 437 (12, 1, [8; 9],
  [(nlin_rat "1543/500", nlin_rat "1"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query438 *)
let HOQ_QUERY438 = par_future (fun () ->
 slq_hist 438 (12, 2, [15],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "1")],
  [(nlin_rat "12/5", nlin_rat "1")]));;
(* Lean: query439 *)
let HOQ_QUERY439 = par_future (fun () ->
 slq_hist 439 (12, 2, [15; 18],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "1")],
  [(nlin_rat "12/5", nlin_rat "1")]));;
(* Lean: query440 *)
let HOQ_QUERY440 = par_future (fun () ->
 slq_hist 440 (16, 1, [0; 1],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "1543/500"); (nlin_rat "213/100", nlin_rat "81/25")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query441 *)
let HOQ_QUERY441 = par_future (fun () ->
 slq_hist 441 (16, 1, [0; 2],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query442 *)
let HOQ_QUERY442 = par_future (fun () ->
 slq_hist 442 (16, 1, [1; 2],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query443 *)
let HOQ_QUERY443 = par_future (fun () ->
 slq_hist 443 (16, 1, [0; 1; 2],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query444 *)
let HOQ_QUERY444 = par_future (fun () ->
 slq_hist 444 (16, 1, [0; 3],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "87/50", nlin_rat "2"); (nlin_rat "213/100", nlin_rat "81/25")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query445 *)
let HOQ_QUERY445 = par_future (fun () ->
 slq_hist 445 (16, 1, [1; 3],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "87/50", nlin_rat "2"); (nlin_rat "3", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query446 *)
let HOQ_QUERY446 = par_future (fun () ->
 slq_hist 446 (16, 1, [0; 1; 3],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "87/50", nlin_rat "2"); (nlin_rat "213/100", nlin_rat "81/25")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query447 *)
let HOQ_QUERY447 = par_future (fun () ->
 slq_hist 447 (16, 1, [2; 3],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "1543/500"); (nlin_rat "213/100", nlin_rat "81/25")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY416 = par_force HOQ_QUERY416
and HOQ_QUERY417 = par_force HOQ_QUERY417
and HOQ_QUERY418 = par_force HOQ_QUERY418
and HOQ_QUERY419 = par_force HOQ_QUERY419
and HOQ_QUERY420 = par_force HOQ_QUERY420
and HOQ_QUERY421 = par_force HOQ_QUERY421
and HOQ_QUERY422 = par_force HOQ_QUERY422
and HOQ_QUERY423 = par_force HOQ_QUERY423
and HOQ_QUERY424 = par_force HOQ_QUERY424
and HOQ_QUERY425 = par_force HOQ_QUERY425
and HOQ_QUERY426 = par_force HOQ_QUERY426
and HOQ_QUERY427 = par_force HOQ_QUERY427
and HOQ_QUERY428 = par_force HOQ_QUERY428
and HOQ_QUERY429 = par_force HOQ_QUERY429
and HOQ_QUERY430 = par_force HOQ_QUERY430
and HOQ_QUERY431 = par_force HOQ_QUERY431
and HOQ_QUERY432 = par_force HOQ_QUERY432
and HOQ_QUERY433 = par_force HOQ_QUERY433
and HOQ_QUERY434 = par_force HOQ_QUERY434
and HOQ_QUERY435 = par_force HOQ_QUERY435
and HOQ_QUERY436 = par_force HOQ_QUERY436
and HOQ_QUERY437 = par_force HOQ_QUERY437
and HOQ_QUERY438 = par_force HOQ_QUERY438
and HOQ_QUERY439 = par_force HOQ_QUERY439
and HOQ_QUERY440 = par_force HOQ_QUERY440
and HOQ_QUERY441 = par_force HOQ_QUERY441
and HOQ_QUERY442 = par_force HOQ_QUERY442
and HOQ_QUERY443 = par_force HOQ_QUERY443
and HOQ_QUERY444 = par_force HOQ_QUERY444
and HOQ_QUERY445 = par_force HOQ_QUERY445
and HOQ_QUERY446 = par_force HOQ_QUERY446
and HOQ_QUERY447 = par_force HOQ_QUERY447;;
