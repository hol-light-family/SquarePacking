# shared/

This folder holds what every case `n<N>/` has in common: the definitions that the statements
depend on, general lemmas, the proof tools and the build script.  Paths are relative to the
project root, and every build runs from there.

## Definitions and lemmas

| file | content |
|---|---|
| `squares_defs.ml` | **The definitions used in every statement**: `unit_square`, `packs`, `square_packing_side`.  It loads only HOL Light's `Multivariate/convex.ml`.  This is the only project file that a case's `statement.ml` depends on, and it should not change. |
| `squares_lib.ml` | General lemmas about unit squares and packings (loads `squares_defs.ml`). <br>`UNIT_SQUARE_BOX`: a unit square is a box `sqbox p u w` with corner `p` over an orthonormal frame `u, w`. <br>`IN_INTERIOR_SQBOX`: points strictly inside the box are in its interior. <br>`DISJOINT_INTERIORS_SEPARATED`: two sets separated by a line have disjoint interiors. <br>`PACKS_MONO`: `packs n t /\ t <= t' ==> packs n t'`. <br>`PIGEONHOLE_POINTS`: n points taken from fewer than n values cannot all be distinct. |
| `squares_rsq.ml` | Unit squares by centre and direction: `rsq c1 c2 a b`; `UNIT_SQUARE_NORMAL` (every unit square in `[0,m]^2` is an `rsq` with `a, b >= 0`, `a^2 + b^2 = 1`, and its centre at least `(a+b)/2` from the walls); `SCALE_IN_INTERIOR`, `SCALE_CONTAINER` (scaling a packing of side `t < m` up to side `m`).  Used by `n12/bounds/cover_lib.ml` and by n = 10. |
| `goebel.ml` | Göbel's packing of five unit squares in a square of side `2 + sqrt 2 / 2` (`GOEBEL_PACKS`), used by n = 5 and n = 10. |

## Proof tools (`tools/`)

Each tool pairs an untrusted search with a kernel-checked proof.  The search, in OCaml or in a
Python oracle, only proposes a certificate; HOL Light proves the goal from it.  A wrong
certificate can only make the tactic fail.

| file | content |
|---|---|
| `tools/nlin.ml` | `NLIN_TAC`, an `nlinarith`-style prover for real polynomial inequalities.  Pairwise products of the hypotheses are formed; the LP oracle `tools/nlin_lp.py` picks a subset with a linear contradiction; the kernel checks that linear combination.  Variants: `DISJ_NLIN_TAC`, `NLIN_FACTS_TAC`. <br>`LP_ARITH_TAC`: the same without products, i.e. linear arithmetic by an LP certificate.  `RASM_ARITH_TAC`, `ASM_REAL_ARITH_TAC` and `REAL_ARITH` (for goals with at least 6 hypotheses) are redefined here to try it first and to fall back to `REAL_ARITH` when it fails: with dozens of hypotheses `REAL_ARITH` (Fourier–Motzkin elimination) can take minutes where the LP certificate takes milliseconds.  The theorems are the same. |
| `tools/nlin_lp.py` | The untrusted LP oracle for `NLIN_TAC`.  It solves an LP with SciPy and reports which facts the linear certificate uses.  It runs as a subprocess server. |
| `tools/bernstein.ml` | `ARC_NONNEG`: proves that a polynomial in `(c, s)` is nonnegative on the quarter unit arc.  It uses the rational parametrisation `c = 2t/(1+t^2)`, `s = (1-t^2)/(1+t^2)` and Bernstein subdivision.  This gives bounds over all orientations of a square without trigonometry.  Loads `tools/nlin.ml`. |
| `tools/cover_tac.ml` | `COVER_TAC`: proves that a polygon of square centres is covered by triangle lemmas.  It replays a case tree with case splits and `REAL_ARITH`.  Loads `tools/nlin.ml`. |
| `tools/cover_search.py` | The untrusted search that finds the case tree for `COVER_TAC`.  `COVER_TAC` passes it the problem and reads back the tree through temporary files (`Filename.temp_file`, in `$TMPDIR` or `/tmp`), which it then deletes. |
| `tools/nav.ml` | Nonavoidance trees: the HOL replay (`nav_replay`) of a tree found by `tools/nav_search.py`.  It proves that every closed unit square `rsq c1 c2 a b` in the container whose centre lies in a region meets one of a list of objects (points, pairs of points, segments).  The tree splits the centres (`c1 <= m`, `c2 <= m`, `c1 <= c2`) and the directions (sectors between rational unit vectors, `b <= a`); each leaf refutes the negation of each inequality of an object by a linear combination of products of the cell constraints (degree-2 Positivstellensatz certificates, checked by `REAL_POLY_CONV`), or crosses a segment with an edge of the square (`SEG_CROSS`), or chains such leaves by case splits on single inequalities.  Subtrees run in parallel (`tools/par.ml`).  Loads `squares_rsq.ml`, `tools/nlin.ml`, `tools/par.ml`. |
| `tools/nav_search.py` | The untrusted search for `tools/nav.ml`: splits cells until each has a leaf, finding the certificates by LP (SciPy) and making them exact by Gaussian elimination over the rationals.  Used through a case's driver (e.g. `n10/claims.py`), which writes the tree to a temporary file. |
| `tools/domains.ml` | The cap on the number of OCaml domains: the environment variable `SQ_DOMAINS` if set, else `Domain.recommended_domain_count ()`; the log prints it as `parallel steps use at most cap domains`.  `sq_ndomains n` is `min n cap`.  Needs OCaml 5. |
| `tools/par.ml` | Parallel proof steps: a pool of `cap - 1` worker domains; `par_map_named name n f xs` (= `List.map f xs`, the items in parallel), and futures `par_future`/`par_force` for runs of independent top-level phrases.  The kernel is purely functional, so parallelism changes only the speed.  Several derived tools of HOL Light are not domain safe; this file makes the parser, the printer and MESON take locks (and caches parsed quotations), gives one compset per domain (`par_local`), locks the shared memo tables of the project (`locked_find`, ...) and the registries that number new specs (`par_critical`), and makes the definitional principles refuse to run during a parallel step.  The simplifier and HOL Light's own uses of the printer remain unsafe, so only whole proof steps run in parallel (not the subgoals of a tactic), and an item that fails in parallel is redone alone afterwards.  The log reports every parallel step (`PARSTAT`) and retry (`PARRETRY`). |

The Python oracles are run with `$SQ_PYTHON` if set, else `.venv/bin/python` under the project
root if it exists, else `python3`.  Both need SciPy.

## Build script

`build.sh` builds one case in a fresh HOL Light session:

```
HOLLIGHT_DIR=/path/to/hol-light shared/build.sh n<N>/make.ml
```

- It pipes the make file into HOL Light's launcher `$HOLLIGHT_DIR/hol.sh`.
- An error in one phrase does not stop the rest of the build, and shows up in the log.
- The log is written next to the make file (`n<N>/make.log`), and the summary lines are printed
  at the end.
- There is no time limit.  Wrap the call in `timeout` if you want one.
- Exit status: 0 if the log contains a `STATEMENT CHECKED` line, printed only after the
  mechanical check of the statement has passed, and no error line (`Error`, `Exception`,
  `FAILED`, `STAGEFAIL`); 1 otherwise.
