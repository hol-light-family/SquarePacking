(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries067.lean *)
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

(* Lean: query2144 *)
let HOQ_QUERY2144 = par_future (fun () ->
 slq_hist 2144 (3072, 2, [0; 5; 17; 19],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query2145 *)
let HOQ_QUERY2145 = par_future (fun () ->
 slq_hist 2145 (3072, 2, [3; 5; 17],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query2146 *)
let HOQ_QUERY2146 = par_future (fun () ->
 slq_hist 2146 (3072, 2, [3; 5; 11; 17],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query2147 *)
let HOQ_QUERY2147 = par_future (fun () ->
 slq_hist 2147 (3072, 2, [3; 5; 13; 17],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query2148 *)
let HOQ_QUERY2148 = par_future (fun () ->
 slq_hist 2148 (3072, 2, [3; 5; 16; 17],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query2149 *)
let HOQ_QUERY2149 = par_future (fun () ->
 slq_hist 2149 (3072, 2, [3; 5; 17; 19],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query2150 *)
let HOQ_QUERY2150 = par_future (fun () ->
 slq_hist 2150 (3072, 2, [4; 5; 11],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query2151 *)
let HOQ_QUERY2151 = par_future (fun () ->
 slq_hist 2151 (3072, 2, [4; 5; 11; 14],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query2152 *)
let HOQ_QUERY2152 = par_future (fun () ->
 slq_hist 2152 (3072, 2, [4; 5; 11; 16],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query2153 *)
let HOQ_QUERY2153 = par_future (fun () ->
 slq_hist 2153 (3072, 2, [4; 5; 11; 17],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query2154 *)
let HOQ_QUERY2154 = par_future (fun () ->
 slq_hist 2154 (3072, 2, [4; 5; 19],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2155 *)
let HOQ_QUERY2155 = par_future (fun () ->
 slq_hist 2155 (3072, 2, [4; 5; 11; 19],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query2156 *)
let HOQ_QUERY2156 = par_future (fun () ->
 slq_hist 2156 (3072, 2, [4; 5; 13; 19],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2157 *)
let HOQ_QUERY2157 = par_future (fun () ->
 slq_hist 2157 (3072, 2, [4; 5; 14; 19],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2158 *)
let HOQ_QUERY2158 = par_future (fun () ->
 slq_hist 2158 (3072, 2, [4; 5; 17; 19],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2159 *)
let HOQ_QUERY2159 = par_future (fun () ->
 slq_hist 2159 (3072, 2, [5; 7; 14],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query2160 *)
let HOQ_QUERY2160 = par_future (fun () ->
 slq_hist 2160 (3072, 2, [5; 7; 11; 14],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query2161 *)
let HOQ_QUERY2161 = par_future (fun () ->
 slq_hist 2161 (3072, 2, [5; 7; 13; 14],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query2162 *)
let HOQ_QUERY2162 = par_future (fun () ->
 slq_hist 2162 (3072, 2, [5; 7; 14; 16],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query2163 *)
let HOQ_QUERY2163 = par_future (fun () ->
 slq_hist 2163 (3072, 2, [5; 7; 14; 19],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query2164 *)
let HOQ_QUERY2164 = par_future (fun () ->
 slq_hist 2164 (3072, 2, [5; 8],
  [(nlin_rat "3", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2165 *)
let HOQ_QUERY2165 = par_future (fun () ->
 slq_hist 2165 (3072, 2, [5; 8; 11],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2166 *)
let HOQ_QUERY2166 = par_future (fun () ->
 slq_hist 2166 (3072, 2, [5; 8; 13],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "87/50", nlin_rat "2"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2167 *)
let HOQ_QUERY2167 = par_future (fun () ->
 slq_hist 2167 (3072, 2, [5; 8; 11; 13],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2168 *)
let HOQ_QUERY2168 = par_future (fun () ->
 slq_hist 2168 (3072, 2, [5; 8; 14],
  [(nlin_rat "3", nlin_rat "87/50"); (nlin_rat "47/20", nlin_rat "47/20")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2169 *)
let HOQ_QUERY2169 = par_future (fun () ->
 slq_hist 2169 (3072, 2, [5; 8; 11; 14],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2170 *)
let HOQ_QUERY2170 = par_future (fun () ->
 slq_hist 2170 (3072, 2, [5; 8; 13; 14],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "87/50", nlin_rat "2"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2171 *)
let HOQ_QUERY2171 = par_future (fun () ->
 slq_hist 2171 (3072, 2, [5; 8; 17],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2172 *)
let HOQ_QUERY2172 = par_future (fun () ->
 slq_hist 2172 (3072, 2, [5; 8; 11; 17],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2173 *)
let HOQ_QUERY2173 = par_future (fun () ->
 slq_hist 2173 (3072, 2, [5; 8; 13; 17],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "87/50", nlin_rat "2"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2174 *)
let HOQ_QUERY2174 = par_future (fun () ->
 slq_hist 2174 (3072, 2, [5; 8; 14; 17],
  [(nlin_rat "113/50", nlin_rat "3"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "3", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query2175 *)
let HOQ_QUERY2175 = par_future (fun () ->
 slq_hist 2175 (3072, 2, [5; 8; 19],
  [(nlin_rat "3", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "3", nlin_rat "113/50")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY2144 = par_force HOQ_QUERY2144
and HOQ_QUERY2145 = par_force HOQ_QUERY2145
and HOQ_QUERY2146 = par_force HOQ_QUERY2146
and HOQ_QUERY2147 = par_force HOQ_QUERY2147
and HOQ_QUERY2148 = par_force HOQ_QUERY2148
and HOQ_QUERY2149 = par_force HOQ_QUERY2149
and HOQ_QUERY2150 = par_force HOQ_QUERY2150
and HOQ_QUERY2151 = par_force HOQ_QUERY2151
and HOQ_QUERY2152 = par_force HOQ_QUERY2152
and HOQ_QUERY2153 = par_force HOQ_QUERY2153
and HOQ_QUERY2154 = par_force HOQ_QUERY2154
and HOQ_QUERY2155 = par_force HOQ_QUERY2155
and HOQ_QUERY2156 = par_force HOQ_QUERY2156
and HOQ_QUERY2157 = par_force HOQ_QUERY2157
and HOQ_QUERY2158 = par_force HOQ_QUERY2158
and HOQ_QUERY2159 = par_force HOQ_QUERY2159
and HOQ_QUERY2160 = par_force HOQ_QUERY2160
and HOQ_QUERY2161 = par_force HOQ_QUERY2161
and HOQ_QUERY2162 = par_force HOQ_QUERY2162
and HOQ_QUERY2163 = par_force HOQ_QUERY2163
and HOQ_QUERY2164 = par_force HOQ_QUERY2164
and HOQ_QUERY2165 = par_force HOQ_QUERY2165
and HOQ_QUERY2166 = par_force HOQ_QUERY2166
and HOQ_QUERY2167 = par_force HOQ_QUERY2167
and HOQ_QUERY2168 = par_force HOQ_QUERY2168
and HOQ_QUERY2169 = par_force HOQ_QUERY2169
and HOQ_QUERY2170 = par_force HOQ_QUERY2170
and HOQ_QUERY2171 = par_force HOQ_QUERY2171
and HOQ_QUERY2172 = par_force HOQ_QUERY2172
and HOQ_QUERY2173 = par_force HOQ_QUERY2173
and HOQ_QUERY2174 = par_force HOQ_QUERY2174
and HOQ_QUERY2175 = par_force HOQ_QUERY2175;;
