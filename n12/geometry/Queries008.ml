(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries008.lean                          *)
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

(* Lean: query256 *)
let HOQ_QUERY256 = par_future (fun () ->
 slq_hist 256 (1, 1, [5; 7; 9],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query257 *)
let HOQ_QUERY257 = par_future (fun () ->
 slq_hist 257 (1, 1, [6; 7; 9],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query258 *)
let HOQ_QUERY258 = par_future (fun () ->
 slq_hist 258 (1, 1, [0; 8; 9],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "3", nlin_rat "12/5"); (nlin_rat "1", nlin_rat "8/5")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query259 *)
let HOQ_QUERY259 = par_future (fun () ->
 slq_hist 259 (1, 1, [1; 8; 9],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "1", nlin_rat "8/5")]));;
(* Lean: query260 *)
let HOQ_QUERY260 = par_future (fun () ->
 slq_hist 260 (1, 1, [2; 8; 9],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "3", nlin_rat "8/5")],
  [(nlin_rat "2", nlin_rat "457/500")]));;
(* Lean: query261 *)
let HOQ_QUERY261 = par_future (fun () ->
 slq_hist 261 (1, 1, [3; 8; 9],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query262 *)
let HOQ_QUERY262 = par_future (fun () ->
 slq_hist 262 (1, 1, [4; 8; 9],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query263 *)
let HOQ_QUERY263 = par_future (fun () ->
 slq_hist 263 (1, 1, [5; 8; 9],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "3", nlin_rat "8/5")],
  [(nlin_rat "87/50", nlin_rat "1")]));;
(* Lean: query264 *)
let HOQ_QUERY264 = par_future (fun () ->
 slq_hist 264 (1, 1, [6; 8; 9],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "3", nlin_rat "8/5")],
  [(nlin_rat "87/50", nlin_rat "1")]));;
(* Lean: query265 *)
let HOQ_QUERY265 = par_future (fun () ->
 slq_hist 265 (1, 1, [7; 8; 9],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query266 *)
let HOQ_QUERY266 = par_future (fun () ->
 slq_hist 266 (2, 1, [0; 1; 2],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query267 *)
let HOQ_QUERY267 = par_future (fun () ->
 slq_hist 267 (2, 1, [0; 1; 3],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query268 *)
let HOQ_QUERY268 = par_future (fun () ->
 slq_hist 268 (2, 1, [0; 2; 3],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query269 *)
let HOQ_QUERY269 = par_future (fun () ->
 slq_hist 269 (2, 1, [1; 2; 3],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query270 *)
let HOQ_QUERY270 = par_future (fun () ->
 slq_hist 270 (2, 1, [0; 1; 4],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query271 *)
let HOQ_QUERY271 = par_future (fun () ->
 slq_hist 271 (2, 1, [0; 2; 4],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query272 *)
let HOQ_QUERY272 = par_future (fun () ->
 slq_hist 272 (2, 1, [1; 2; 4],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query273 *)
let HOQ_QUERY273 = par_future (fun () ->
 slq_hist 273 (2, 1, [0; 3; 4],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query274 *)
let HOQ_QUERY274 = par_future (fun () ->
 slq_hist 274 (2, 1, [1; 3; 4],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query275 *)
let HOQ_QUERY275 = par_future (fun () ->
 slq_hist 275 (2, 1, [2; 3; 4],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query276 *)
let HOQ_QUERY276 = par_future (fun () ->
 slq_hist 276 (2, 1, [0; 1; 5],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query277 *)
let HOQ_QUERY277 = par_future (fun () ->
 slq_hist 277 (2, 1, [0; 2; 5],
  [(nlin_rat "457/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "1")],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query278 *)
let HOQ_QUERY278 = par_future (fun () ->
 slq_hist 278 (2, 1, [1; 2; 5],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query279 *)
let HOQ_QUERY279 = par_future (fun () ->
 slq_hist 279 (2, 1, [0; 3; 5],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query280 *)
let HOQ_QUERY280 = par_future (fun () ->
 slq_hist 280 (2, 1, [1; 3; 5],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query281 *)
let HOQ_QUERY281 = par_future (fun () ->
 slq_hist 281 (2, 1, [2; 3; 5],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "1")],
  [(nlin_rat "1", nlin_rat "8/5")]));;
(* Lean: query282 *)
let HOQ_QUERY282 = par_future (fun () ->
 slq_hist 282 (2, 1, [0; 4; 5],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query283 *)
let HOQ_QUERY283 = par_future (fun () ->
 slq_hist 283 (2, 1, [1; 4; 5],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query284 *)
let HOQ_QUERY284 = par_future (fun () ->
 slq_hist 284 (2, 1, [2; 4; 5],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query285 *)
let HOQ_QUERY285 = par_future (fun () ->
 slq_hist 285 (2, 1, [3; 4; 5],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query286 *)
let HOQ_QUERY286 = par_future (fun () ->
 slq_hist 286 (2, 1, [0; 1; 6],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "457/500", nlin_rat "2")]));;
(* Lean: query287 *)
let HOQ_QUERY287 = par_future (fun () ->
 slq_hist 287 (2, 1, [0; 2; 6],
  [(nlin_rat "19/25", nlin_rat "187/100"); (nlin_rat "457/500", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY256 = par_force HOQ_QUERY256
and HOQ_QUERY257 = par_force HOQ_QUERY257
and HOQ_QUERY258 = par_force HOQ_QUERY258
and HOQ_QUERY259 = par_force HOQ_QUERY259
and HOQ_QUERY260 = par_force HOQ_QUERY260
and HOQ_QUERY261 = par_force HOQ_QUERY261
and HOQ_QUERY262 = par_force HOQ_QUERY262
and HOQ_QUERY263 = par_force HOQ_QUERY263
and HOQ_QUERY264 = par_force HOQ_QUERY264
and HOQ_QUERY265 = par_force HOQ_QUERY265
and HOQ_QUERY266 = par_force HOQ_QUERY266
and HOQ_QUERY267 = par_force HOQ_QUERY267
and HOQ_QUERY268 = par_force HOQ_QUERY268
and HOQ_QUERY269 = par_force HOQ_QUERY269
and HOQ_QUERY270 = par_force HOQ_QUERY270
and HOQ_QUERY271 = par_force HOQ_QUERY271
and HOQ_QUERY272 = par_force HOQ_QUERY272
and HOQ_QUERY273 = par_force HOQ_QUERY273
and HOQ_QUERY274 = par_force HOQ_QUERY274
and HOQ_QUERY275 = par_force HOQ_QUERY275
and HOQ_QUERY276 = par_force HOQ_QUERY276
and HOQ_QUERY277 = par_force HOQ_QUERY277
and HOQ_QUERY278 = par_force HOQ_QUERY278
and HOQ_QUERY279 = par_force HOQ_QUERY279
and HOQ_QUERY280 = par_force HOQ_QUERY280
and HOQ_QUERY281 = par_force HOQ_QUERY281
and HOQ_QUERY282 = par_force HOQ_QUERY282
and HOQ_QUERY283 = par_force HOQ_QUERY283
and HOQ_QUERY284 = par_force HOQ_QUERY284
and HOQ_QUERY285 = par_force HOQ_QUERY285
and HOQ_QUERY286 = par_force HOQ_QUERY286
and HOQ_QUERY287 = par_force HOQ_QUERY287;;
