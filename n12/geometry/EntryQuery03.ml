(* ========================================================================= *)
(* Port of Compact/Cases/C713/EntryQuery03.lean (namespace S12): the exact   *)
(* local queries of the C713 entry.  A Lean alias                             *)
(*   def queryC_j : LocalQuery := localQueryN  with  c713_query_at ..._checked  *)
(* is slq_select N (the Phase-1 local query N of S12.localQueries re-proved  *)
(* by the kernel; the Lean chunk index is only the decide mechanism), giving  *)
(* (mask, kind, owned, |- LocalQuery.sound); a literal query proved by        *)
(* decide is registered with slq_new from its inside / outside points (.hull:*)
(* three hull points inside, target outside; .four: the transformed          *)
(* FourPointDatum A, B inside, P, E outside), giving |- LocalQuery.sound:      *)
(*   |- !c1 c2 a b l. &1 < l ==> l <= &1001 / &1000 ==> a * a + b * b = &1    *)
(*        ==> owalls .. ==> owned .. = set_of_list (bits m)                   *)
(*        ==> auxown k c1 c2 a b l = set_of_list owned ==> F                  *)
(* Both register the query in LQ_TABLE for the domain checkers.               *)
(* Tag C713EQ03_.                                                                *)
(* ========================================================================= *)

needs "n12/geometry/Cases_C713_EntryQueryBase.ml";;

(* Lean: query713_192, query713_192_checked *)
let C713EQ03_QUERY713_192 = par_future (fun () ->
 slq_select 397);;
(* Lean: query713_193, query713_193_checked *)
let C713EQ03_QUERY713_193 = par_future (fun () ->
 slq_select 398);;
(* Lean: query713_194, query713_194_checked *)
let C713EQ03_QUERY713_194 = par_future (fun () ->
 slq_select 399);;
(* Lean: query713_195, query713_195_checked *)
let C713EQ03_QUERY713_195 = par_future (fun () ->
 slq_select 400);;
(* Lean: query713_196, query713_196_checked *)
let C713EQ03_QUERY713_196 = par_future (fun () ->
 slq_select 401);;
(* Lean: query713_197, query713_197_checked *)
let C713EQ03_QUERY713_197 = par_future (fun () ->
 slq_select 402);;
(* Lean: query713_198, query713_198_checked *)
let C713EQ03_QUERY713_198 = par_future (fun () ->
 slq_select 403);;
(* Lean: query713_199, query713_199_checked *)
let C713EQ03_QUERY713_199 = par_future (fun () ->
 slq_new (32, 0, [0; 1],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "1543/500", nlin_rat "3"); (nlin_rat "1", nlin_rat "113/50")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query713_200, query713_200_checked *)
let C713EQ03_QUERY713_200 = par_future (fun () ->
 slq_select 404);;
(* Lean: query713_201, query713_201_checked *)
let C713EQ03_QUERY713_201 = par_future (fun () ->
 slq_new (32, 0, [0; 2],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "8/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query713_202, query713_202_checked *)
let C713EQ03_QUERY713_202 = par_future (fun () ->
 slq_new (32, 0, [1; 2],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "8/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query713_203, query713_203_checked *)
let C713EQ03_QUERY713_203 = par_future (fun () ->
 slq_select 405);;
(* Lean: query713_204, query713_204_checked *)
let C713EQ03_QUERY713_204 = par_future (fun () ->
 slq_new (32, 0, [0; 3],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query713_205, query713_205_checked *)
let C713EQ03_QUERY713_205 = par_future (fun () ->
 slq_new (32, 0, [1; 3],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query713_206, query713_206_checked *)
let C713EQ03_QUERY713_206 = par_future (fun () ->
 slq_new (32, 0, [2; 3],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "8/5", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query713_207, query713_207_checked *)
let C713EQ03_QUERY713_207 = par_future (fun () ->
 slq_select 406);;
(* Lean: query713_208, query713_208_checked *)
let C713EQ03_QUERY713_208 = par_future (fun () ->
 slq_new (32, 0, [0; 4],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query713_209, query713_209_checked *)
let C713EQ03_QUERY713_209 = par_future (fun () ->
 slq_new (32, 0, [1; 4],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query713_210, query713_210_checked *)
let C713EQ03_QUERY713_210 = par_future (fun () ->
 slq_new (32, 0, [2; 4],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query713_211, query713_211_checked *)
let C713EQ03_QUERY713_211 = par_future (fun () ->
 slq_new (32, 0, [3; 4],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "2", nlin_rat "87/50"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query713_212, query713_212_checked *)
let C713EQ03_QUERY713_212 = par_future (fun () ->
 slq_select 407);;
(* Lean: query713_213, query713_213_checked *)
let C713EQ03_QUERY713_213 = par_future (fun () ->
 slq_new (32, 0, [0; 5],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query713_214, query713_214_checked *)
let C713EQ03_QUERY713_214 = par_future (fun () ->
 slq_new (32, 0, [1; 5],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query713_215, query713_215_checked *)
let C713EQ03_QUERY713_215 = par_future (fun () ->
 slq_new (32, 0, [2; 5],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "2", nlin_rat "113/50")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query713_216, query713_216_checked *)
let C713EQ03_QUERY713_216 = par_future (fun () ->
 slq_new (32, 0, [3; 5],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "2", nlin_rat "113/50"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query713_217, query713_217_checked *)
let C713EQ03_QUERY713_217 = par_future (fun () ->
 slq_new (32, 0, [4; 5],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "1543/500", nlin_rat "3"); (nlin_rat "2", nlin_rat "113/50")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query713_218, query713_218_checked *)
let C713EQ03_QUERY713_218 = par_future (fun () ->
 slq_select 408);;
(* Lean: query713_219, query713_219_checked *)
let C713EQ03_QUERY713_219 = par_future (fun () ->
 slq_new (32, 0, [0; 6],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "33/20", nlin_rat "33/20")]));;
(* Lean: query713_220, query713_220_checked *)
let C713EQ03_QUERY713_220 = par_future (fun () ->
 slq_new (32, 0, [1; 6],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query713_221, query713_221_checked *)
let C713EQ03_QUERY713_221 = par_future (fun () ->
 slq_new (32, 0, [2; 6],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query713_222, query713_222_checked *)
let C713EQ03_QUERY713_222 = par_future (fun () ->
 slq_new (32, 0, [3; 6],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query713_223, query713_223_checked *)
let C713EQ03_QUERY713_223 = par_future (fun () ->
 slq_new (32, 0, [4; 6],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query713_224, query713_224_checked *)
let C713EQ03_QUERY713_224 = par_future (fun () ->
 slq_new (32, 0, [5; 6],
  [(nlin_rat "2", nlin_rat "113/50"); (nlin_rat "12/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query713_225, query713_225_checked *)
let C713EQ03_QUERY713_225 = par_future (fun () ->
 slq_select 409);;
(* Lean: query713_226, query713_226_checked *)
let C713EQ03_QUERY713_226 = par_future (fun () ->
 slq_new (32, 0, [0; 7],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query713_227, query713_227_checked *)
let C713EQ03_QUERY713_227 = par_future (fun () ->
 slq_new (32, 0, [1; 7],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query713_228, query713_228_checked *)
let C713EQ03_QUERY713_228 = par_future (fun () ->
 slq_new (32, 0, [2; 7],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query713_229, query713_229_checked *)
let C713EQ03_QUERY713_229 = par_future (fun () ->
 slq_new (32, 0, [3; 7],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "3", nlin_rat "113/50")]));;
(* Lean: query713_230, query713_230_checked *)
let C713EQ03_QUERY713_230 = par_future (fun () ->
 slq_new (32, 0, [4; 7],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "12/5", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query713_231, query713_231_checked *)
let C713EQ03_QUERY713_231 = par_future (fun () ->
 slq_new (32, 0, [5; 7],
  [(nlin_rat "2", nlin_rat "113/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query713_232, query713_232_checked *)
let C713EQ03_QUERY713_232 = par_future (fun () ->
 slq_new (32, 0, [6; 7],
  [(nlin_rat "12/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "3", nlin_rat "113/50")]));;
(* Lean: query713_233, query713_233_checked *)
let C713EQ03_QUERY713_233 = par_future (fun () ->
 slq_select 410);;
(* Lean: query713_234, query713_234_checked *)
let C713EQ03_QUERY713_234 = par_future (fun () ->
 slq_new (32, 0, [0; 8],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "87/50")],
  [(nlin_rat "2", nlin_rat "87/50")]));;
(* Lean: query713_235, query713_235_checked *)
let C713EQ03_QUERY713_235 = par_future (fun () ->
 slq_new (32, 0, [1; 8],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query713_236, query713_236_checked *)
let C713EQ03_QUERY713_236 = par_future (fun () ->
 slq_new (32, 0, [2; 8],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query713_237, query713_237_checked *)
let C713EQ03_QUERY713_237 = par_future (fun () ->
 slq_new (32, 0, [3; 8],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query713_238, query713_238_checked *)
let C713EQ03_QUERY713_238 = par_future (fun () ->
 slq_new (32, 0, [4; 8],
  [(nlin_rat "2", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "3", nlin_rat "113/50")]));;
(* Lean: query713_239, query713_239_checked *)
let C713EQ03_QUERY713_239 = par_future (fun () ->
 slq_new (32, 0, [5; 8],
  [(nlin_rat "2", nlin_rat "113/50"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query713_240, query713_240_checked *)
let C713EQ03_QUERY713_240 = par_future (fun () ->
 slq_new (32, 0, [6; 8],
  [(nlin_rat "3", nlin_rat "87/50"); (nlin_rat "3", nlin_rat "72/25")],
  [(nlin_rat "3", nlin_rat "113/50")]));;
(* Lean: query713_241, query713_241_checked *)
let C713EQ03_QUERY713_241 = par_future (fun () ->
 slq_new (32, 0, [7; 8],
  [(nlin_rat "12/5", nlin_rat "3"); (nlin_rat "3", nlin_rat "87/50"); (nlin_rat "81/25", nlin_rat "213/100")],
  [(nlin_rat "3", nlin_rat "113/50")]));;
(* Lean: query713_242, query713_242_checked *)
let C713EQ03_QUERY713_242 = par_future (fun () ->
 slq_new (32, 0, [0; 9],
  [(nlin_rat "1", nlin_rat "87/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "2", nlin_rat "113/50")]));;
(* Lean: query713_243, query713_243_checked *)
let C713EQ03_QUERY713_243 = par_future (fun () ->
 slq_new (32, 0, [1; 9],
  [(nlin_rat "1", nlin_rat "113/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "33/20", nlin_rat "47/20")]));;
(* Lean: query713_244, query713_244_checked *)
let C713EQ03_QUERY713_244 = par_future (fun () ->
 slq_new (32, 0, [2; 9],
  [(nlin_rat "8/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "33/20")]));;
(* Lean: query713_245, query713_245_checked *)
let C713EQ03_QUERY713_245 = par_future (fun () ->
 slq_new (32, 0, [3; 9],
  [(nlin_rat "8/5", nlin_rat "3"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "12/5", nlin_rat "3")]));;
(* Lean: query713_246, query713_246_checked *)
let C713EQ03_QUERY713_246 = par_future (fun () ->
 slq_new (32, 0, [4; 9],
  [(nlin_rat "1543/500", nlin_rat "3"); (nlin_rat "2", nlin_rat "87/50")],
  [(nlin_rat "1543/500", nlin_rat "2"); (nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query713_247, query713_247_checked *)
let C713EQ03_QUERY713_247 = par_future (fun () ->
 slq_new (32, 0, [5; 9],
  [(nlin_rat "2", nlin_rat "113/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "47/20", nlin_rat "47/20")]));;
(* Lean: query713_248, query713_248_checked *)
let C713EQ03_QUERY713_248 = par_future (fun () ->
 slq_new (32, 0, [6; 9],
  [(nlin_rat "12/5", nlin_rat "1"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "1543/500", nlin_rat "2")]));;
(* Lean: query713_249, query713_249_checked *)
let C713EQ03_QUERY713_249 = par_future (fun () ->
 slq_new (32, 0, [8; 9],
  [(nlin_rat "3", nlin_rat "87/50"); (nlin_rat "81/25", nlin_rat "213/100"); (nlin_rat "1543/500", nlin_rat "3")],
  [(nlin_rat "1543/500", nlin_rat "2")]));;
(* Lean: query713_250, query713_250_checked *)
let C713EQ03_QUERY713_250 = par_future (fun () ->
 slq_select 411);;
(* Lean: query713_251, query713_251_checked *)
let C713EQ03_QUERY713_251 = par_future (fun () ->
 slq_select 412);;
(* Lean: query713_252, query713_252_checked *)
let C713EQ03_QUERY713_252 = par_future (fun () ->
 slq_select 413);;
(* Lean: query713_253, query713_253_checked *)
let C713EQ03_QUERY713_253 = par_future (fun () ->
 slq_select 414);;
(* Lean: query713_254, query713_254_checked *)
let C713EQ03_QUERY713_254 = par_future (fun () ->
 slq_select 415);;
(* Lean: query713_255, query713_255_checked *)
let C713EQ03_QUERY713_255 = par_future (fun () ->
 slq_select 416);;
(* the 64 computations above are independent and run in parallel (par.ml) *)
let C713EQ03_QUERY713_192 = par_force C713EQ03_QUERY713_192
and C713EQ03_QUERY713_193 = par_force C713EQ03_QUERY713_193
and C713EQ03_QUERY713_194 = par_force C713EQ03_QUERY713_194
and C713EQ03_QUERY713_195 = par_force C713EQ03_QUERY713_195
and C713EQ03_QUERY713_196 = par_force C713EQ03_QUERY713_196
and C713EQ03_QUERY713_197 = par_force C713EQ03_QUERY713_197
and C713EQ03_QUERY713_198 = par_force C713EQ03_QUERY713_198
and C713EQ03_QUERY713_199 = par_force C713EQ03_QUERY713_199
and C713EQ03_QUERY713_200 = par_force C713EQ03_QUERY713_200
and C713EQ03_QUERY713_201 = par_force C713EQ03_QUERY713_201
and C713EQ03_QUERY713_202 = par_force C713EQ03_QUERY713_202
and C713EQ03_QUERY713_203 = par_force C713EQ03_QUERY713_203
and C713EQ03_QUERY713_204 = par_force C713EQ03_QUERY713_204
and C713EQ03_QUERY713_205 = par_force C713EQ03_QUERY713_205
and C713EQ03_QUERY713_206 = par_force C713EQ03_QUERY713_206
and C713EQ03_QUERY713_207 = par_force C713EQ03_QUERY713_207
and C713EQ03_QUERY713_208 = par_force C713EQ03_QUERY713_208
and C713EQ03_QUERY713_209 = par_force C713EQ03_QUERY713_209
and C713EQ03_QUERY713_210 = par_force C713EQ03_QUERY713_210
and C713EQ03_QUERY713_211 = par_force C713EQ03_QUERY713_211
and C713EQ03_QUERY713_212 = par_force C713EQ03_QUERY713_212
and C713EQ03_QUERY713_213 = par_force C713EQ03_QUERY713_213
and C713EQ03_QUERY713_214 = par_force C713EQ03_QUERY713_214
and C713EQ03_QUERY713_215 = par_force C713EQ03_QUERY713_215
and C713EQ03_QUERY713_216 = par_force C713EQ03_QUERY713_216
and C713EQ03_QUERY713_217 = par_force C713EQ03_QUERY713_217
and C713EQ03_QUERY713_218 = par_force C713EQ03_QUERY713_218
and C713EQ03_QUERY713_219 = par_force C713EQ03_QUERY713_219
and C713EQ03_QUERY713_220 = par_force C713EQ03_QUERY713_220
and C713EQ03_QUERY713_221 = par_force C713EQ03_QUERY713_221
and C713EQ03_QUERY713_222 = par_force C713EQ03_QUERY713_222
and C713EQ03_QUERY713_223 = par_force C713EQ03_QUERY713_223
and C713EQ03_QUERY713_224 = par_force C713EQ03_QUERY713_224
and C713EQ03_QUERY713_225 = par_force C713EQ03_QUERY713_225
and C713EQ03_QUERY713_226 = par_force C713EQ03_QUERY713_226
and C713EQ03_QUERY713_227 = par_force C713EQ03_QUERY713_227
and C713EQ03_QUERY713_228 = par_force C713EQ03_QUERY713_228
and C713EQ03_QUERY713_229 = par_force C713EQ03_QUERY713_229
and C713EQ03_QUERY713_230 = par_force C713EQ03_QUERY713_230
and C713EQ03_QUERY713_231 = par_force C713EQ03_QUERY713_231
and C713EQ03_QUERY713_232 = par_force C713EQ03_QUERY713_232
and C713EQ03_QUERY713_233 = par_force C713EQ03_QUERY713_233
and C713EQ03_QUERY713_234 = par_force C713EQ03_QUERY713_234
and C713EQ03_QUERY713_235 = par_force C713EQ03_QUERY713_235
and C713EQ03_QUERY713_236 = par_force C713EQ03_QUERY713_236
and C713EQ03_QUERY713_237 = par_force C713EQ03_QUERY713_237
and C713EQ03_QUERY713_238 = par_force C713EQ03_QUERY713_238
and C713EQ03_QUERY713_239 = par_force C713EQ03_QUERY713_239
and C713EQ03_QUERY713_240 = par_force C713EQ03_QUERY713_240
and C713EQ03_QUERY713_241 = par_force C713EQ03_QUERY713_241
and C713EQ03_QUERY713_242 = par_force C713EQ03_QUERY713_242
and C713EQ03_QUERY713_243 = par_force C713EQ03_QUERY713_243
and C713EQ03_QUERY713_244 = par_force C713EQ03_QUERY713_244
and C713EQ03_QUERY713_245 = par_force C713EQ03_QUERY713_245
and C713EQ03_QUERY713_246 = par_force C713EQ03_QUERY713_246
and C713EQ03_QUERY713_247 = par_force C713EQ03_QUERY713_247
and C713EQ03_QUERY713_248 = par_force C713EQ03_QUERY713_248
and C713EQ03_QUERY713_249 = par_force C713EQ03_QUERY713_249
and C713EQ03_QUERY713_250 = par_force C713EQ03_QUERY713_250
and C713EQ03_QUERY713_251 = par_force C713EQ03_QUERY713_251
and C713EQ03_QUERY713_252 = par_force C713EQ03_QUERY713_252
and C713EQ03_QUERY713_253 = par_force C713EQ03_QUERY713_253
and C713EQ03_QUERY713_254 = par_force C713EQ03_QUERY713_254
and C713EQ03_QUERY713_255 = par_force C713EQ03_QUERY713_255;;
