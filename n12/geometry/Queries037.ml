(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries037.lean                          *)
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

(* Lean: query1184 *)
let HOQ_QUERY1184 = par_future (fun () ->
 slq_hist 1184 (16384, 1, [0; 4; 7],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1185 *)
let HOQ_QUERY1185 = par_future (fun () ->
 slq_hist 1185 (16384, 1, [1; 4; 7],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1186 *)
let HOQ_QUERY1186 = par_future (fun () ->
 slq_hist 1186 (16384, 1, [2; 4; 7],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query1187 *)
let HOQ_QUERY1187 = par_future (fun () ->
 slq_hist 1187 (16384, 1, [3; 4; 7],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1188 *)
let HOQ_QUERY1188 = par_future (fun () ->
 slq_hist 1188 (16384, 1, [0; 5; 7],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1189 *)
let HOQ_QUERY1189 = par_future (fun () ->
 slq_hist 1189 (16384, 1, [1; 5; 7],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1190 *)
let HOQ_QUERY1190 = par_future (fun () ->
 slq_hist 1190 (16384, 1, [2; 5; 7],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1191 *)
let HOQ_QUERY1191 = par_future (fun () ->
 slq_hist 1191 (16384, 1, [3; 5; 7],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1192 *)
let HOQ_QUERY1192 = par_future (fun () ->
 slq_hist 1192 (16384, 1, [4; 5; 7],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1193 *)
let HOQ_QUERY1193 = par_future (fun () ->
 slq_hist 1193 (16384, 1, [0; 6; 7],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query1194 *)
let HOQ_QUERY1194 = par_future (fun () ->
 slq_hist 1194 (16384, 1, [1; 6; 7],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1195 *)
let HOQ_QUERY1195 = par_future (fun () ->
 slq_hist 1195 (16384, 1, [2; 6; 7],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1196 *)
let HOQ_QUERY1196 = par_future (fun () ->
 slq_hist 1196 (16384, 1, [3; 6; 7],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query1197 *)
let HOQ_QUERY1197 = par_future (fun () ->
 slq_hist 1197 (16384, 1, [4; 6; 7],
  [(nlin_rat "87/50", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "2"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query1198 *)
let HOQ_QUERY1198 = par_future (fun () ->
 slq_hist 1198 (16384, 1, [5; 6; 7],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1199 *)
let HOQ_QUERY1199 = par_future (fun () ->
 slq_hist 1199 (16384, 1, [0; 1; 8],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1200 *)
let HOQ_QUERY1200 = par_future (fun () ->
 slq_hist 1200 (16384, 1, [0; 2; 8],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1201 *)
let HOQ_QUERY1201 = par_future (fun () ->
 slq_hist 1201 (16384, 1, [1; 2; 8],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "8/5")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1202 *)
let HOQ_QUERY1202 = par_future (fun () ->
 slq_hist 1202 (16384, 1, [0; 3; 8],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1203 *)
let HOQ_QUERY1203 = par_future (fun () ->
 slq_hist 1203 (16384, 1, [1; 3; 8],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1204 *)
let HOQ_QUERY1204 = par_future (fun () ->
 slq_hist 1204 (16384, 1, [2; 3; 8],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1205 *)
let HOQ_QUERY1205 = par_future (fun () ->
 slq_hist 1205 (16384, 1, [0; 4; 8],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1206 *)
let HOQ_QUERY1206 = par_future (fun () ->
 slq_hist 1206 (16384, 1, [1; 4; 8],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1207 *)
let HOQ_QUERY1207 = par_future (fun () ->
 slq_hist 1207 (16384, 1, [2; 4; 8],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query1208 *)
let HOQ_QUERY1208 = par_future (fun () ->
 slq_hist 1208 (16384, 1, [3; 4; 8],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1209 *)
let HOQ_QUERY1209 = par_future (fun () ->
 slq_hist 1209 (16384, 1, [0; 5; 8],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1210 *)
let HOQ_QUERY1210 = par_future (fun () ->
 slq_hist 1210 (16384, 1, [1; 5; 8],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "8/5")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query1211 *)
let HOQ_QUERY1211 = par_future (fun () ->
 slq_hist 1211 (16384, 1, [2; 5; 8],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "1")],
  [(nlin_rat "1543/500", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query1212 *)
let HOQ_QUERY1212 = par_future (fun () ->
 slq_hist 1212 (16384, 1, [3; 5; 8],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1213 *)
let HOQ_QUERY1213 = par_future (fun () ->
 slq_hist 1213 (16384, 1, [4; 5; 8],
  [(nlin_rat "87/50", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "8/5")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1214 *)
let HOQ_QUERY1214 = par_future (fun () ->
 slq_hist 1214 (16384, 1, [0; 6; 8],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "8/5"); (nlin_rat "1543/500", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1215 *)
let HOQ_QUERY1215 = par_future (fun () ->
 slq_hist 1215 (16384, 1, [1; 6; 8],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "47/20", nlin_rat "33/20")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY1184 = par_force HOQ_QUERY1184
and HOQ_QUERY1185 = par_force HOQ_QUERY1185
and HOQ_QUERY1186 = par_force HOQ_QUERY1186
and HOQ_QUERY1187 = par_force HOQ_QUERY1187
and HOQ_QUERY1188 = par_force HOQ_QUERY1188
and HOQ_QUERY1189 = par_force HOQ_QUERY1189
and HOQ_QUERY1190 = par_force HOQ_QUERY1190
and HOQ_QUERY1191 = par_force HOQ_QUERY1191
and HOQ_QUERY1192 = par_force HOQ_QUERY1192
and HOQ_QUERY1193 = par_force HOQ_QUERY1193
and HOQ_QUERY1194 = par_force HOQ_QUERY1194
and HOQ_QUERY1195 = par_force HOQ_QUERY1195
and HOQ_QUERY1196 = par_force HOQ_QUERY1196
and HOQ_QUERY1197 = par_force HOQ_QUERY1197
and HOQ_QUERY1198 = par_force HOQ_QUERY1198
and HOQ_QUERY1199 = par_force HOQ_QUERY1199
and HOQ_QUERY1200 = par_force HOQ_QUERY1200
and HOQ_QUERY1201 = par_force HOQ_QUERY1201
and HOQ_QUERY1202 = par_force HOQ_QUERY1202
and HOQ_QUERY1203 = par_force HOQ_QUERY1203
and HOQ_QUERY1204 = par_force HOQ_QUERY1204
and HOQ_QUERY1205 = par_force HOQ_QUERY1205
and HOQ_QUERY1206 = par_force HOQ_QUERY1206
and HOQ_QUERY1207 = par_force HOQ_QUERY1207
and HOQ_QUERY1208 = par_force HOQ_QUERY1208
and HOQ_QUERY1209 = par_force HOQ_QUERY1209
and HOQ_QUERY1210 = par_force HOQ_QUERY1210
and HOQ_QUERY1211 = par_force HOQ_QUERY1211
and HOQ_QUERY1212 = par_force HOQ_QUERY1212
and HOQ_QUERY1213 = par_force HOQ_QUERY1213
and HOQ_QUERY1214 = par_force HOQ_QUERY1214
and HOQ_QUERY1215 = par_force HOQ_QUERY1215;;
