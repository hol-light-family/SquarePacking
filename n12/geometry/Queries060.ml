(* ========================================================================= *)
(* Port of Compact/HistoricalOwnership/Queries060.lean                          *)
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

(* Lean: query1920 *)
let HOQ_QUERY1920 = par_future (fun () ->
 slq_hist 1920 (512, 1, [0; 1; 5],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1", nlin_rat "12/5")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1921 *)
let HOQ_QUERY1921 = par_future (fun () ->
 slq_hist 1921 (512, 1, [0; 2; 5],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "1", nlin_rat "8/5")],
  [(nlin_rat "2", nlin_rat "457/500"); (nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1922 *)
let HOQ_QUERY1922 = par_future (fun () ->
 slq_hist 1922 (512, 1, [1; 2; 5],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "1")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1923 *)
let HOQ_QUERY1923 = par_future (fun () ->
 slq_hist 1923 (512, 1, [0; 3; 5],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1924 *)
let HOQ_QUERY1924 = par_future (fun () ->
 slq_hist 1924 (512, 1, [1; 3; 5],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "1")],
  [(nlin_rat "33/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1925 *)
let HOQ_QUERY1925 = par_future (fun () ->
 slq_hist 1925 (512, 1, [0; 4; 5],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1926 *)
let HOQ_QUERY1926 = par_future (fun () ->
 slq_hist 1926 (512, 1, [1; 4; 5],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1927 *)
let HOQ_QUERY1927 = par_future (fun () ->
 slq_hist 1927 (512, 1, [2; 4; 5],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query1928 *)
let HOQ_QUERY1928 = par_future (fun () ->
 slq_hist 1928 (512, 1, [3; 4; 5],
  [(nlin_rat "113/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1929 *)
let HOQ_QUERY1929 = par_future (fun () ->
 slq_hist 1929 (512, 1, [0; 1; 6],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1930 *)
let HOQ_QUERY1930 = par_future (fun () ->
 slq_hist 1930 (512, 1, [0; 2; 6],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1931 *)
let HOQ_QUERY1931 = par_future (fun () ->
 slq_hist 1931 (512, 1, [1; 2; 6],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "33/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1932 *)
let HOQ_QUERY1932 = par_future (fun () ->
 slq_hist 1932 (512, 1, [0; 3; 6],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1933 *)
let HOQ_QUERY1933 = par_future (fun () ->
 slq_hist 1933 (512, 1, [1; 3; 6],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1934 *)
let HOQ_QUERY1934 = par_future (fun () ->
 slq_hist 1934 (512, 1, [0; 4; 6],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1935 *)
let HOQ_QUERY1935 = par_future (fun () ->
 slq_hist 1935 (512, 1, [1; 4; 6],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1936 *)
let HOQ_QUERY1936 = par_future (fun () ->
 slq_hist 1936 (512, 1, [2; 4; 6],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query1937 *)
let HOQ_QUERY1937 = par_future (fun () ->
 slq_hist 1937 (512, 1, [3; 4; 6],
  [(nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1938 *)
let HOQ_QUERY1938 = par_future (fun () ->
 slq_hist 1938 (512, 1, [0; 5; 6],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1939 *)
let HOQ_QUERY1939 = par_future (fun () ->
 slq_hist 1939 (512, 1, [1; 5; 6],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "2")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query1940 *)
let HOQ_QUERY1940 = par_future (fun () ->
 slq_hist 1940 (512, 1, [4; 5; 6],
  [(nlin_rat "87/50", nlin_rat "3"); (nlin_rat "113/50", nlin_rat "1")],
  [(nlin_rat "47/20", nlin_rat "47/20"); (nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query1941 *)
let HOQ_QUERY1941 = par_future (fun () ->
 slq_hist 1941 (512, 1, [0; 1; 7],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1942 *)
let HOQ_QUERY1942 = par_future (fun () ->
 slq_hist 1942 (512, 1, [0; 2; 7],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1943 *)
let HOQ_QUERY1943 = par_future (fun () ->
 slq_hist 1943 (512, 1, [1; 2; 7],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "87/50", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "33/20")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1944 *)
let HOQ_QUERY1944 = par_future (fun () ->
 slq_hist 1944 (512, 1, [0; 3; 7],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1945 *)
let HOQ_QUERY1945 = par_future (fun () ->
 slq_hist 1945 (512, 1, [1; 3; 7],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1946 *)
let HOQ_QUERY1946 = par_future (fun () ->
 slq_hist 1946 (512, 1, [2; 3; 7],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1947 *)
let HOQ_QUERY1947 = par_future (fun () ->
 slq_hist 1947 (512, 1, [0; 4; 7],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query1948 *)
let HOQ_QUERY1948 = par_future (fun () ->
 slq_hist 1948 (512, 1, [1; 4; 7],
  [(nlin_rat "1", nlin_rat "12/5"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query1949 *)
let HOQ_QUERY1949 = par_future (fun () ->
 slq_hist 1949 (512, 1, [2; 4; 7],
  [(nlin_rat "87/50", nlin_rat "1"); (nlin_rat "87/50", nlin_rat "3")],
  [(nlin_rat "87/50", nlin_rat "2")]));;
(* Lean: query1950 *)
let HOQ_QUERY1950 = par_future (fun () ->
 slq_hist 1950 (512, 1, [3; 4; 7],
  [(nlin_rat "87/50", nlin_rat "2"); (nlin_rat "47/20", nlin_rat "33/20"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "113/50", nlin_rat "2")]));;
(* Lean: query1951 *)
let HOQ_QUERY1951 = par_future (fun () ->
 slq_hist 1951 (512, 1, [0; 5; 7],
  [(nlin_rat "1", nlin_rat "8/5"); (nlin_rat "113/50", nlin_rat "1"); (nlin_rat "113/50", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* the 32 computations above are independent and run in parallel (par.ml) *)
let HOQ_QUERY1920 = par_force HOQ_QUERY1920
and HOQ_QUERY1921 = par_force HOQ_QUERY1921
and HOQ_QUERY1922 = par_force HOQ_QUERY1922
and HOQ_QUERY1923 = par_force HOQ_QUERY1923
and HOQ_QUERY1924 = par_force HOQ_QUERY1924
and HOQ_QUERY1925 = par_force HOQ_QUERY1925
and HOQ_QUERY1926 = par_force HOQ_QUERY1926
and HOQ_QUERY1927 = par_force HOQ_QUERY1927
and HOQ_QUERY1928 = par_force HOQ_QUERY1928
and HOQ_QUERY1929 = par_force HOQ_QUERY1929
and HOQ_QUERY1930 = par_force HOQ_QUERY1930
and HOQ_QUERY1931 = par_force HOQ_QUERY1931
and HOQ_QUERY1932 = par_force HOQ_QUERY1932
and HOQ_QUERY1933 = par_force HOQ_QUERY1933
and HOQ_QUERY1934 = par_force HOQ_QUERY1934
and HOQ_QUERY1935 = par_force HOQ_QUERY1935
and HOQ_QUERY1936 = par_force HOQ_QUERY1936
and HOQ_QUERY1937 = par_force HOQ_QUERY1937
and HOQ_QUERY1938 = par_force HOQ_QUERY1938
and HOQ_QUERY1939 = par_force HOQ_QUERY1939
and HOQ_QUERY1940 = par_force HOQ_QUERY1940
and HOQ_QUERY1941 = par_force HOQ_QUERY1941
and HOQ_QUERY1942 = par_force HOQ_QUERY1942
and HOQ_QUERY1943 = par_force HOQ_QUERY1943
and HOQ_QUERY1944 = par_force HOQ_QUERY1944
and HOQ_QUERY1945 = par_force HOQ_QUERY1945
and HOQ_QUERY1946 = par_force HOQ_QUERY1946
and HOQ_QUERY1947 = par_force HOQ_QUERY1947
and HOQ_QUERY1948 = par_force HOQ_QUERY1948
and HOQ_QUERY1949 = par_force HOQ_QUERY1949
and HOQ_QUERY1950 = par_force HOQ_QUERY1950
and HOQ_QUERY1951 = par_force HOQ_QUERY1951;;
