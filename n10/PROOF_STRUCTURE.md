# Structure of the proof of s(10) = 3 + √2/2

Write r = √2 and s = 3 + r/2 ≈ 3.7071.  The proof follows Stromquist's proof (memorandum II,
1984; Electronic J. Combin. 10 (2003) R8, Theorem 1), with one step repaired (below), and with
every "nonavoidance" region argument replaced by a computer-found case tree that HOL Light
checks.

```
SQUARE_PACKING_SIDE_10 : square_packing_side 10 = s
  └─ PACKS_10 : forall t. packs 10 t <=> s <= t
       ├─ UPPER10  : packs 10 s                                        (n10/upper.ml)
       │    └─ PACKS_5_TO_10 : packs 5 v /\ 2 <= v ==> packs 10 (v + 1)
       │         └─ GOEBEL_PACKS (shared/goebel.ml): packs 5 (2 + r/2)
       └─ LOWER10  : packs 10 t ==> s <= t                             (n10/square10.ml)
            ├─ PACKS_NSQ (n10/lower_lib.ml): a packing of side t < s gives 10 pairwise
            │      disjoint closed unit squares in [0,s]^2 in normal form
            └─ NO_TEN = final_false ... : ten such squares are impossible   (n10/lower.ml)
                 ├─ the claims U1, U1v, U2, U3, U4, U5, F           (n10/claims.py, nav.ml)
                 ├─ ONE_EACH: each square holds exactly one point of a 10-point cover
                 ├─ hlemma_core: the H-box meets the segment (2,1)-(2.12,0.9)
                 └─ its images under the 8 symmetries of the square, and the end
```

## Upper bound

Göbel's packing of five unit squares in a square of side 2 + r/2 (four corner squares and
one at 45° in the centre; `shared/goebel.ml`, shared with n = 5) together with three unit
squares on top and two on the right (`ext_sq`) is a packing of ten squares in a square of side
3 + r/2.  `PACKS_5_TO_10` separates every pair of squares by a line.

## Lower bound

### Normal form (`n10/lower_lib.ml`)

`PACKS_NSQ`: if `packs 10 t` with t < s, scaling each square by s/t about its centre gives
ten closed unit squares in [0,s]^2 that are pairwise disjoint (as sets).  Each is
`rsq c1 c2 a b` (`shared/squares_rsq.ml`): centre (c1,c2), direction (a,b) with a, b ≥ 0,
a² + b² = 1, and (a+b)/2 ≤ c1, c2 ≤ s − (a+b)/2 (`nsq s c1 c2 a b`).  No strictness is left:
the whole argument is about closed squares and closed memberships.

### The points

```
A  = (1, 1)          B  = (0.97, s/2)      C = (1, s-1)        D = (s/2, s-0.97)
E  = (s-1, s-1)      F  = (s-0.97, s/2)    G = (s-1, 1)        H = (s/2, 0.97)
I  = (1.4, s/2)      J  = (s-1.4, s/2)     Iv = (s/2, 1.4)     Jv = (s/2, s-1.4)
B' = (0.75, s-1.96)  A' = (1, 0.787)       A'' = (1.2, 1)      H' = (2, 1)
O  = (s/2, s/2)      sigma_H = the segment from (2,1) to (2.12, 0.9)
```

These are Stromquist's points.  A' is moved from Stromquist's (1, s−2.92) ≈ (1, 0.78711)
down to (1, 0.787), a rational point, which the certificates need.  Iv and Jv are the
rotated inner pair of the memorandum (its U and V).

### The claims

Each claim says: every closed unit square in [0,s]^2 meets one of a list of objects
(points, pairs of points, segments).  The objects, in the order of the disjunctions
(`n10/lower.ml`, `objs_*`, and `n10/claims.py`, `CLAIMS`):

| claim | objects | use |
|---|---|---|
| U1 | A B C D E F G H I J | each square holds exactly one of these ten points |
| U1v | A B C D E F G H Iv Jv | (U1 transposed) the same for the rotated inner pair |
| U2 | A B' C D E F G H I J Iv Jv | the B-box contains B' |
| U3 | A' A'' B' C D E F G H I J Iv Jv | the A-box contains A' or A'' |
| U4 | A A'' B' C D E F G H' I J Iv Jv | if A'' is in the A-box: the H-box contains H' |
| U5 | B B' C D E F G I J Iv Jv, segment A'A, segment sigma_H | if A': the H-box meets sigma_H |
| F | A B C D E F G H O, and both ends of each of the 8 images of sigma_H | the I-box contains O |

U1 and F are symmetric under the reflections x ↦ s−x and y ↦ s−y; they are proved for
centres in [0,s/2]^2 and extended (`NAV_SYM_EXTEND`).  The others are proved on the whole
square.

**The repair.**  Stromquist's steps 3 and 4 (in the published paper) say that the sets of
U4 and U5 without Iv and Jv are unavoidable.  They are not: the unit square with centre
(1.802, 1.499) at 35.2° misses all of {A, A'', B', C, ..., G, I, J, (2,1)} by about 0.022
(also as a square of side up to about 1.04), and also misses the objects of step 4.  It slips
between I and (2,1), which are 1.044 apart.  The memorandum also uses the rotated inner pair
U, V (here Iv, Jv): U1v shows that Iv and Jv lie in the I- and J-boxes, so the H-box does
not contain them, and with them in the lists U4 and U5 hold.

### The ownership argument (`n10/lower.ml`)

Take ten pairwise disjoint squares `SQ i` in normal form.
1. U1 and `ONE_EACH`: each square contains exactly one of the ten points of U1, and each point
   is in some square; name the squares by their points (the A-box, ...).  The same for U1v.
2. U2 at the B-box: every other object of U2 lies in another box (a box contains exactly one
   point of each cover), so the B-box contains B'.
3. U3 at the A-box: it contains A' or A''.
4. If A'': U4 at the H-box gives H' = (2,1), the first point of sigma_H.
   If A': the A-box contains the segment A'A (convexity, `RSQ_SEGMENT`); U5 at the H-box gives
   a point of sigma_H.  So (`hlemma_core`): the box containing H contains a point of sigma_H.
5. The same holds for the images of the configuration under the 8 symmetries of the square
   (`hlemma_image`): the boxes of B, D, F, H each contain points of two of the 8 images of
   sigma_H (the "asterisks").
6. F at the I-box: it does not contain A, ..., H (other boxes); if it contained both ends of
   one of the 8 segments it would contain that segment's asterisk, which lies in another box;
   so it contains O.  The same for the J-box, and two disjoint boxes cannot both contain O.

## The claims: search and replay

The claims are proved by trees of cells found by an untrusted search (`n10/claims.py`, using
`shared/tools/nav_search.py`) and checked by HOL Light (`shared/tools/nav.ml`).  Both run in
the build; nothing is stored.

- **Cells.**  A cell is a set of centres (bounded by lines c1 = m, c2 = m, c1 = c2) times a set
  of directions: a sector between two rational unit vectors ((1−t²)/(1+t²), 2t/(1+t²)), and
  possibly b ≤ a or a ≤ b.  The sector constraints are two cross products ≥ 0; the chord
  inequality between the two directions is derived in HOL (`CHORD`).  Other hypotheses: the
  wall constraints of `nsq`, a, b ≥ 0, a, b ≤ 1, a + b ≤ r, rational bounds on r.
- **Leaves.**  A leaf shows that one object lies in (meets) every square of its cell.  Each
  inequality is refuted in its negation by a linear combination of products of the cell's
  hypotheses (and possibly products with the negated inequality), checked by
  `REAL_POLY_CONV` (`nav_check`).  A segment is met either at an end or where an edge of the
  square crosses it (`SEG_CROSS`).  Where the square contains different objects in different
  parts of the cell along a curve, a leaf is a decision chain: if one inequality of object 1
  holds, object 1; otherwise, with that inequality negated as a strict hypothesis, object 2.
- **Tightness.**  s is the optimal side, so the claims are tight: many squares touch their
  only point on the boundary (squares lying flat against a wall, the 45° squares on the
  diagonals in F, the square [1,2] x [0,1] in U5).  Exact certificates handle this; the cells
  near such squares end on the critical lines (c = point ± 1/2, c1 = c2, a = b).

| claim | cells (leaves) |
|---|---|
| U1 (quarter) | 2167 |
| U2 | 2714 |
| U3 | 2838 |
| U4 | 2376 |
| U5 | 2308 |
| F (quarter) | 2472 |
