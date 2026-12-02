(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries028.lean                          *)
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

(* Lean: query896 *)
let HOQ_QUERY896 = par_future (fun () ->
 slq_hist 896 (3072, 1, [0; 9],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "12/5"); (nlin_rat "33/20", nlin_rat "47/20")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query897 *)
let HOQ_QUERY897 = par_future (fun () ->
 slq_hist 897 (3072, 1, [2; 9],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query898 *)
let HOQ_QUERY898 = par_future (fun () ->
 slq_hist 898 (3072, 1, [5; 9],
  [(nlin_rat "33/20", nlin_rat "47/20"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query899 *)
let HOQ_QUERY899 = par_future (fun () ->
 slq_hist 899 (3072, 1, [8; 9],
  [(nlin_rat "3", nlin_rat "8/5"); (nlin_rat "3", nlin_rat "12/5")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query900 *)
let HOQ_QUERY900 = par_future (fun () ->
 slq_hist 900 (4096, 1, [0; 1; 2],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1")],
  [(nlin_rat "457/500", nlin_rat "1"); (nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query901 *)
let HOQ_QUERY901 = par_future (fun () ->
 slq_hist 901 (4096, 1, [0; 2; 3],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query902 *)
let HOQ_QUERY902 = par_future (fun () ->
 slq_hist 902 (4096, 1, [1; 2; 3],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query903 *)
let HOQ_QUERY903 = par_future (fun () ->
 slq_hist 903 (4096, 1, [0; 1; 4],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "457/500", nlin_rat "3"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query904 *)
let HOQ_QUERY904 = par_future (fun () ->
 slq_hist 904 (4096, 1, [0; 2; 4],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query905 *)
let HOQ_QUERY905 = par_future (fun () ->
 slq_hist 905 (4096, 1, [1; 2; 4],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query906 *)
let HOQ_QUERY906 = par_future (fun () ->
 slq_hist 906 (4096, 1, [0; 3; 4],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query907 *)
let HOQ_QUERY907 = par_future (fun () ->
 slq_hist 907 (4096, 1, [1; 3; 4],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query908 *)
let HOQ_QUERY908 = par_future (fun () ->
 slq_hist 908 (4096, 1, [2; 3; 4],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query909 *)
let HOQ_QUERY909 = par_future (fun () ->
 slq_hist 909 (4096, 1, [0; 1; 5],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query910 *)
let HOQ_QUERY910 = par_future (fun () ->
 slq_hist 910 (4096, 1, [0; 2; 5],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1")],
  [(nlin_rat "457/500", nlin_rat "1"); (nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query911 *)
let HOQ_QUERY911 = par_future (fun () ->
 slq_hist 911 (4096, 1, [1; 2; 5],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query912 *)
let HOQ_QUERY912 = par_future (fun () ->
 slq_hist 912 (4096, 1, [0; 3; 5],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query913 *)
let HOQ_QUERY913 = par_future (fun () ->
 slq_hist 913 (4096, 1, [1; 3; 5],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query914 *)
let HOQ_QUERY914 = par_future (fun () ->
 slq_hist 914 (4096, 1, [2; 3; 5],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query915 *)
let HOQ_QUERY915 = par_future (fun () ->
 slq_hist 915 (4096, 1, [0; 4; 5],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query916 *)
let HOQ_QUERY916 = par_future (fun () ->
 slq_hist 916 (4096, 1, [1; 4; 5],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query917 *)
let HOQ_QUERY917 = par_future (fun () ->
 slq_hist 917 (4096, 1, [2; 4; 5],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query918 *)
let HOQ_QUERY918 = par_future (fun () ->
 slq_hist 918 (4096, 1, [3; 4; 5],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query919 *)
let HOQ_QUERY919 = par_future (fun () ->
 slq_hist 919 (4096, 1, [0; 1; 6],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query920 *)
let HOQ_QUERY920 = par_future (fun () ->
 slq_hist 920 (4096, 1, [0; 2; 6],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query921 *)
let HOQ_QUERY921 = par_future (fun () ->
 slq_hist 921 (4096, 1, [1; 2; 6],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query922 *)
let HOQ_QUERY922 = par_future (fun () ->
 slq_hist 922 (4096, 1, [0; 3; 6],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query923 *)
let HOQ_QUERY923 = par_future (fun () ->
 slq_hist 923 (4096, 1, [1; 3; 6],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query924 *)
let HOQ_QUERY924 = par_future (fun () ->
 slq_hist 924 (4096, 1, [2; 3; 6],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query925 *)
let HOQ_QUERY925 = par_future (fun () ->
 slq_hist 925 (4096, 1, [0; 4; 6],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query926 *)
let HOQ_QUERY926 = par_future (fun () ->
 slq_hist 926 (4096, 1, [1; 4; 6],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "113/50", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query927 *)
let HOQ_QUERY927 = par_future (fun () ->
 slq_hist 927 (4096, 1, [2; 4; 6],
  [(nlin_rat "457/500", nlin_rat "2"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY896 = par_force HOQ_QUERY896
and HOQ_QUERY897 = par_force HOQ_QUERY897
and HOQ_QUERY898 = par_force HOQ_QUERY898
and HOQ_QUERY899 = par_force HOQ_QUERY899
and HOQ_QUERY900 = par_force HOQ_QUERY900
and HOQ_QUERY901 = par_force HOQ_QUERY901
and HOQ_QUERY902 = par_force HOQ_QUERY902
and HOQ_QUERY903 = par_force HOQ_QUERY903
and HOQ_QUERY904 = par_force HOQ_QUERY904
and HOQ_QUERY905 = par_force HOQ_QUERY905
and HOQ_QUERY906 = par_force HOQ_QUERY906
and HOQ_QUERY907 = par_force HOQ_QUERY907
and HOQ_QUERY908 = par_force HOQ_QUERY908
and HOQ_QUERY909 = par_force HOQ_QUERY909
and HOQ_QUERY910 = par_force HOQ_QUERY910
and HOQ_QUERY911 = par_force HOQ_QUERY911
and HOQ_QUERY912 = par_force HOQ_QUERY912
and HOQ_QUERY913 = par_force HOQ_QUERY913
and HOQ_QUERY914 = par_force HOQ_QUERY914
and HOQ_QUERY915 = par_force HOQ_QUERY915
and HOQ_QUERY916 = par_force HOQ_QUERY916
and HOQ_QUERY917 = par_force HOQ_QUERY917
and HOQ_QUERY918 = par_force HOQ_QUERY918
and HOQ_QUERY919 = par_force HOQ_QUERY919
and HOQ_QUERY920 = par_force HOQ_QUERY920
and HOQ_QUERY921 = par_force HOQ_QUERY921
and HOQ_QUERY922 = par_force HOQ_QUERY922
and HOQ_QUERY923 = par_force HOQ_QUERY923
and HOQ_QUERY924 = par_force HOQ_QUERY924
and HOQ_QUERY925 = par_force HOQ_QUERY925
and HOQ_QUERY926 = par_force HOQ_QUERY926
and HOQ_QUERY927 = par_force HOQ_QUERY927;;
