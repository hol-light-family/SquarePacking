(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries002.lean                          *)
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

(* Lean: query64 *)
let HOQ_QUERY64 = par_future (fun () ->
 slq_hist 64 (1536, 0, [2],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "33/20")],
  [(nlin_rat "2", nlin_rat "457/500"); (nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query65 *)
let HOQ_QUERY65 = par_future (fun () ->
 slq_hist 65 (1536, 0, [3],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query66 *)
let HOQ_QUERY66 = par_future (fun () ->
 slq_hist 66 (1536, 1, [0],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query67 *)
let HOQ_QUERY67 = par_future (fun () ->
 slq_hist 67 (1536, 1, [1],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query68 *)
let HOQ_QUERY68 = par_future (fun () ->
 slq_hist 68 (1536, 1, [2],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query69 *)
let HOQ_QUERY69 = par_future (fun () ->
 slq_hist 69 (1536, 1, [3],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query70 *)
let HOQ_QUERY70 = par_future (fun () ->
 slq_hist 70 (1536, 1, [4],
  [(nlin_rat "87/50", nlin_rat "3"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query71 *)
let HOQ_QUERY71 = par_future (fun () ->
 slq_hist 71 (1536, 1, [5],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "3", nlin_rat "8/5"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query72 *)
let HOQ_QUERY72 = par_future (fun () ->
 slq_hist 72 (1536, 1, [7],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "47/20", nlin_rat "33/20")],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query73 *)
let HOQ_QUERY73 = par_future (fun () ->
 slq_hist 73 (1536, 1, [8],
  [(nlin_rat "3", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query74 *)
let HOQ_QUERY74 = par_future (fun () ->
 slq_hist 74 (1536, 1, [9],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "33/20")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query75 *)
let HOQ_QUERY75 = par_future (fun () ->
 slq_hist 75 (34816, 0, [0],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "1", nlin_rat "87/50")],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "33/20", nlin_rat "33/20"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query76 *)
let HOQ_QUERY76 = par_future (fun () ->
 slq_hist 76 (34816, 0, [1],
  [(nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "1", nlin_rat "113/50")],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query77 *)
let HOQ_QUERY77 = par_future (fun () ->
 slq_hist 77 (34816, 0, [0; 1],
  [(nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "1", nlin_rat "113/50")],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query78 *)
let HOQ_QUERY78 = par_future (fun () ->
 slq_hist 78 (34816, 0, [2],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "33/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query79 *)
let HOQ_QUERY79 = par_future (fun () ->
 slq_hist 79 (34816, 0, [0; 2],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "8/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query80 *)
let HOQ_QUERY80 = par_future (fun () ->
 slq_hist 80 (34816, 0, [1; 2],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "8/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query81 *)
let HOQ_QUERY81 = par_future (fun () ->
 slq_hist 81 (34816, 0, [0; 3],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "1", nlin_rat "87/50")],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "33/20", nlin_rat "33/20"); (nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query82 *)
let HOQ_QUERY82 = par_future (fun () ->
 slq_hist 82 (34816, 0, [2; 3],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query83 *)
let HOQ_QUERY83 = par_future (fun () ->
 slq_hist 83 (34816, 0, [4],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query84 *)
let HOQ_QUERY84 = par_future (fun () ->
 slq_hist 84 (34816, 0, [0; 4],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query85 *)
let HOQ_QUERY85 = par_future (fun () ->
 slq_hist 85 (34816, 0, [1; 4],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query86 *)
let HOQ_QUERY86 = par_future (fun () ->
 slq_hist 86 (34816, 0, [2; 4],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "33/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query87 *)
let HOQ_QUERY87 = par_future (fun () ->
 slq_hist 87 (34816, 0, [3; 4],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query88 *)
let HOQ_QUERY88 = par_future (fun () ->
 slq_hist 88 (34816, 0, [2; 5],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "113/50"); (nlin_rat "33/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query89 *)
let HOQ_QUERY89 = par_future (fun () ->
 slq_hist 89 (34816, 0, [6],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query90 *)
let HOQ_QUERY90 = par_future (fun () ->
 slq_hist 90 (34816, 0, [0; 6],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query91 *)
let HOQ_QUERY91 = par_future (fun () ->
 slq_hist 91 (34816, 0, [1; 6],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query92 *)
let HOQ_QUERY92 = par_future (fun () ->
 slq_hist 92 (34816, 0, [2; 6],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "33/20", nlin_rat "47/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query93 *)
let HOQ_QUERY93 = par_future (fun () ->
 slq_hist 93 (34816, 0, [3; 6],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "1")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query94 *)
let HOQ_QUERY94 = par_future (fun () ->
 slq_hist 94 (34816, 0, [4; 6],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query95 *)
let HOQ_QUERY95 = par_future (fun () ->
 slq_hist 95 (34816, 0, [5; 6],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY64 = par_force HOQ_QUERY64
and HOQ_QUERY65 = par_force HOQ_QUERY65
and HOQ_QUERY66 = par_force HOQ_QUERY66
and HOQ_QUERY67 = par_force HOQ_QUERY67
and HOQ_QUERY68 = par_force HOQ_QUERY68
and HOQ_QUERY69 = par_force HOQ_QUERY69
and HOQ_QUERY70 = par_force HOQ_QUERY70
and HOQ_QUERY71 = par_force HOQ_QUERY71
and HOQ_QUERY72 = par_force HOQ_QUERY72
and HOQ_QUERY73 = par_force HOQ_QUERY73
and HOQ_QUERY74 = par_force HOQ_QUERY74
and HOQ_QUERY75 = par_force HOQ_QUERY75
and HOQ_QUERY76 = par_force HOQ_QUERY76
and HOQ_QUERY77 = par_force HOQ_QUERY77
and HOQ_QUERY78 = par_force HOQ_QUERY78
and HOQ_QUERY79 = par_force HOQ_QUERY79
and HOQ_QUERY80 = par_force HOQ_QUERY80
and HOQ_QUERY81 = par_force HOQ_QUERY81
and HOQ_QUERY82 = par_force HOQ_QUERY82
and HOQ_QUERY83 = par_force HOQ_QUERY83
and HOQ_QUERY84 = par_force HOQ_QUERY84
and HOQ_QUERY85 = par_force HOQ_QUERY85
and HOQ_QUERY86 = par_force HOQ_QUERY86
and HOQ_QUERY87 = par_force HOQ_QUERY87
and HOQ_QUERY88 = par_force HOQ_QUERY88
and HOQ_QUERY89 = par_force HOQ_QUERY89
and HOQ_QUERY90 = par_force HOQ_QUERY90
and HOQ_QUERY91 = par_force HOQ_QUERY91
and HOQ_QUERY92 = par_force HOQ_QUERY92
and HOQ_QUERY93 = par_force HOQ_QUERY93
and HOQ_QUERY94 = par_force HOQ_QUERY94
and HOQ_QUERY95 = par_force HOQ_QUERY95;;
