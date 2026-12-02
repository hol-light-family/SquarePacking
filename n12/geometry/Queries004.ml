(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries004.lean                          *)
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

(* Lean: query128 *)
let HOQ_QUERY128 = par_future (fun () ->
 slq_hist 128 (34816, 2, [3; 13],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query129 *)
let HOQ_QUERY129 = par_future (fun () ->
 slq_hist 129 (34816, 2, [1; 3; 11],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query130 *)
let HOQ_QUERY130 = par_future (fun () ->
 slq_hist 130 (34816, 2, [1; 3; 13],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query131 *)
let HOQ_QUERY131 = par_future (fun () ->
 slq_hist 131 (34816, 2, [0; 5; 11],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "1", nlin_rat "113/50")]));;
(* Lean: query132 *)
let HOQ_QUERY132 = par_future (fun () ->
 slq_hist 132 (34816, 2, [0; 5; 14],
  [(nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "1", nlin_rat "87/50")],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query133 *)
let HOQ_QUERY133 = par_future (fun () ->
 slq_hist 133 (34816, 2, [3; 5; 11],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query134 *)
let HOQ_QUERY134 = par_future (fun () ->
 slq_hist 134 (34816, 2, [3; 5; 13],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query135 *)
let HOQ_QUERY135 = par_future (fun () ->
 slq_hist 135 (34816, 2, [4; 5; 11],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query136 *)
let HOQ_QUERY136 = par_future (fun () ->
 slq_hist 136 (34816, 2, [4; 5; 14],
  [(nlin_rat "2", nlin_rat "1543/500"); (nlin_rat "2", nlin_rat "87/50")],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query137 *)
let HOQ_QUERY137 = par_future (fun () ->
 slq_hist 137 (34816, 2, [7; 11],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "12/5", nlin_rat "3"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query138 *)
let HOQ_QUERY138 = par_future (fun () ->
 slq_hist 138 (34816, 2, [7; 13],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "3"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query139 *)
let HOQ_QUERY139 = par_future (fun () ->
 slq_hist 139 (34816, 2, [7; 14],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query140 *)
let HOQ_QUERY140 = par_future (fun () ->
 slq_hist 140 (34816, 2, [3; 7; 11],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query141 *)
let HOQ_QUERY141 = par_future (fun () ->
 slq_hist 141 (34816, 2, [3; 7; 13],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "3")]));;
(* Lean: query142 *)
let HOQ_QUERY142 = par_future (fun () ->
 slq_hist 142 (34816, 2, [3; 7; 14],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query143 *)
let HOQ_QUERY143 = par_future (fun () ->
 slq_hist 143 (34816, 2, [5; 7; 11],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "12/5", nlin_rat "3"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query144 *)
let HOQ_QUERY144 = par_future (fun () ->
 slq_hist 144 (34816, 2, [5; 7; 13],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "12/5", nlin_rat "3"); (nlin_rat "2", nlin_rat "1543/500")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query145 *)
let HOQ_QUERY145 = par_future (fun () ->
 slq_hist 145 (34816, 2, [5; 7; 14],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "3")]));;
(* Lean: query146 *)
let HOQ_QUERY146 = par_future (fun () ->
 slq_hist 146 (1, 1, [0; 1; 2],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "457/500", nlin_rat "1"); (nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query147 *)
let HOQ_QUERY147 = par_future (fun () ->
 slq_hist 147 (1, 1, [0; 1; 3],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query148 *)
let HOQ_QUERY148 = par_future (fun () ->
 slq_hist 148 (1, 1, [0; 2; 3],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query149 *)
let HOQ_QUERY149 = par_future (fun () ->
 slq_hist 149 (1, 1, [1; 2; 3],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "1", nlin_rat "8/5")]));;
(* Lean: query150 *)
let HOQ_QUERY150 = par_future (fun () ->
 slq_hist 150 (1, 1, [0; 1; 4],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query151 *)
let HOQ_QUERY151 = par_future (fun () ->
 slq_hist 151 (1, 1, [0; 2; 4],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query152 *)
let HOQ_QUERY152 = par_future (fun () ->
 slq_hist 152 (1, 1, [1; 2; 4],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "1", nlin_rat "8/5")]));;
(* Lean: query153 *)
let HOQ_QUERY153 = par_future (fun () ->
 slq_hist 153 (1, 1, [0; 3; 4],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query154 *)
let HOQ_QUERY154 = par_future (fun () ->
 slq_hist 154 (1, 1, [1; 3; 4],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "1", nlin_rat "8/5")]));;
(* Lean: query155 *)
let HOQ_QUERY155 = par_future (fun () ->
 slq_hist 155 (1, 1, [2; 3; 4],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query156 *)
let HOQ_QUERY156 = par_future (fun () ->
 slq_hist 156 (1, 1, [0; 1; 5],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query157 *)
let HOQ_QUERY157 = par_future (fun () ->
 slq_hist 157 (1, 1, [0; 2; 5],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "113/50", nlin_rat "1")],
  [(nlin_rat "2", nlin_rat "457/500")]));;
(* Lean: query158 *)
let HOQ_QUERY158 = par_future (fun () ->
 slq_hist 158 (1, 1, [1; 2; 5],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "1", nlin_rat "8/5")]));;
(* Lean: query159 *)
let HOQ_QUERY159 = par_future (fun () ->
 slq_hist 159 (1, 1, [0; 3; 5],
  [(nlin_rat "1", nlin_rat "457/500"); (nlin_rat "187/100", nlin_rat "19/25"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY128 = par_force HOQ_QUERY128
and HOQ_QUERY129 = par_force HOQ_QUERY129
and HOQ_QUERY130 = par_force HOQ_QUERY130
and HOQ_QUERY131 = par_force HOQ_QUERY131
and HOQ_QUERY132 = par_force HOQ_QUERY132
and HOQ_QUERY133 = par_force HOQ_QUERY133
and HOQ_QUERY134 = par_force HOQ_QUERY134
and HOQ_QUERY135 = par_force HOQ_QUERY135
and HOQ_QUERY136 = par_force HOQ_QUERY136
and HOQ_QUERY137 = par_force HOQ_QUERY137
and HOQ_QUERY138 = par_force HOQ_QUERY138
and HOQ_QUERY139 = par_force HOQ_QUERY139
and HOQ_QUERY140 = par_force HOQ_QUERY140
and HOQ_QUERY141 = par_force HOQ_QUERY141
and HOQ_QUERY142 = par_force HOQ_QUERY142
and HOQ_QUERY143 = par_force HOQ_QUERY143
and HOQ_QUERY144 = par_force HOQ_QUERY144
and HOQ_QUERY145 = par_force HOQ_QUERY145
and HOQ_QUERY146 = par_force HOQ_QUERY146
and HOQ_QUERY147 = par_force HOQ_QUERY147
and HOQ_QUERY148 = par_force HOQ_QUERY148
and HOQ_QUERY149 = par_force HOQ_QUERY149
and HOQ_QUERY150 = par_force HOQ_QUERY150
and HOQ_QUERY151 = par_force HOQ_QUERY151
and HOQ_QUERY152 = par_force HOQ_QUERY152
and HOQ_QUERY153 = par_force HOQ_QUERY153
and HOQ_QUERY154 = par_force HOQ_QUERY154
and HOQ_QUERY155 = par_force HOQ_QUERY155
and HOQ_QUERY156 = par_force HOQ_QUERY156
and HOQ_QUERY157 = par_force HOQ_QUERY157
and HOQ_QUERY158 = par_force HOQ_QUERY158
and HOQ_QUERY159 = par_force HOQ_QUERY159;;
