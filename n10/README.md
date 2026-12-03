# n = 10:  s(10) = 3 + √2/2

```
SQUARE_PACKING_SIDE_10 : |- square_packing_side 10 = &3 + sqrt(&2) / &2
PACKS_10               : |- forall t. packs 10 t <=> &3 + sqrt(&2) / &2 <= t
```

| file | content |
|---|---|
| `statement.ml` | the two theorems, every constant they use with its definition site, and the mechanical check |
| `PROOF_STRUCTURE.md` | the structure of the proof |
| `upper.ml` | the upper bound: Göbel's five-square packing (`shared/goebel.ml`) and five more squares |
| `lower_lib.ml` | packings as disjoint unit squares in normal form, symmetries, convexity, one point per square |
| `lower.ml` | the points and claims, and the argument that ten disjoint squares are impossible |
| `claims.py` | the untrusted search for the six nonavoidance claims (with `shared/tools/nav_search.py`) |
| `square10.ml` | runs the search, replays the trees (`shared/tools/nav.ml`), and proves the main theorems |
| `make.ml` | the build: loads `square10.ml`, then `statement.ml` |

The upper bound is Göbel's packing.  The lower bound follows Stromquist's proof (memorandum
II, 1984; Electronic J. Combin. 10 (2003) R8, Theorem 1).  Every region argument is replaced
by a tree of cells that HOL Light checks.  One step of the published proof is repaired:
- **The gap.**  Steps 3 and 4 claim that certain point sets are unavoidable, but a unit
  square can miss all of them.
- **The repair.**  The memorandum's rotated inner pair (Iv, Jv) is added to both sets.

The details are in `PROOF_STRUCTURE.md`.

## Build

From the project root:

```
HOLLIGHT_DIR=/path/to/hol-light shared/build.sh n10/make.ml
```

The build needs Python 3 with NumPy and SciPy (`$SQ_PYTHON`, or `.venv/bin/python`, or
`python3`).
- It runs the search `n10/claims.py` once per claim, on as many processes as the build uses
  domains (`SQ_DOMAINS`, see the top-level README).
- The trees go to temporary files (`$TMPDIR`), which are deleted after the replay.
- The search is deterministic.  Its trees are not stored: they are regenerated in each build,
  in about 6 minutes on 96 cores.

The log `n10/make.log` ends with:

```
n=10 STATEMENT CHECKED: |- square_packing_side 10 = &3 + sqrt(&2) / &2 (no hypotheses; axioms: INFINITY_AX, SELECT_AX, ETA_AX only)
```

For each claim, the log has a line from the search (`U1: 2167 leaves, 0 fails, ...`) and a
line for its replay (`n10: claim U1 replayed in ... s`).

## Build environment

The build was checked on 2026-12-03 with:

| | |
|---|---|
| HOL Light | [jrh13/hol-light](https://github.com/jrh13/hol-light) master, commit `bafe174fda3fb2a4d1e8f29479687d21f56c9c03` (2026-12-02), switch made with `make switch-5`, built with `HOLLIGHT_USE_MODULE=1 make` |
| OCaml | 5.5.2, camlp5 8.05.03, zarith 1.14 |
| Python | 3.12, NumPy 2.5.4, SciPy 1.18.1 (HiGHS) |
| machine | 96-core Arm Neoverse-V2, 185 GB RAM, Linux 7.0 |
| wall-clock time | 15 min 36 s: loading HOL Light about 6 min, the search 6 min, the replays 2.7 min |
| peak memory | 7.2 GB (maximum resident set size) |
