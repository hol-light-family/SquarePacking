#!/usr/bin/env python3
"""Untrusted search for nonavoidance trees (replayed in HOL by shared/tools/nav.ml).

A claim: every closed unit square  rsq(X,Y,a,b)  (centre (X,Y), direction (a,b) with
a, b >= 0, a^2 + b^2 = 1) inside the container [0,s]^2, s = p + q r (r = sqrt 2, set by
set_side), whose centre lies in a region, meets one of a list of objects:
  ('any', [p])     the point p lies in the square;
  ('all', [p, q])  both points lie in the square;
  ('seg', [p, q])  the square meets the segment [p, q].
The search splits the centre region (X <= m, Y <= m, X <= Y) and the directions
(sectors [t0, t1] of the tan-half-angle parameter, and b <= a) into cells.  A leaf
proves one object for all poses of its cell:
  - each membership inequality g >= 0 by a certificate
        g = sum lam_ij h_i h_j + sum mu_i h_i + kappa + nu (a^2 + b^2 - 1)  (mod r^2 = 2)
    over the cell hypotheses h_i >= 0, or a homogeneous refutation of g < 0 that may
    also use products of -g with the h_i (lam, mu, kappa, ... >= 0), found by LP in
    floating point and made exact by Gaussian elimination on its support;
  - a segment by an edge of the square crossing it (the conditions of SEG_CROSS);
  - or a decision chain: if the i-th inequality of object 1 holds, object 1, else
    (with its negation as a strict hypothesis) object 2, and so on.
Only the tree and the certificates are output; HOL Light checks every step.
"""
import sys, json, math, itertools, time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

NV = 5  # X Y a b r
X_, Y_, A_, B_, R_ = range(5)
def mono(*e): return tuple(e)
ONE = (0,0,0,0,0)
def var(i):
    e = [0]*NV; e[i] = 1; return tuple(e)
def padd(p, q, c=Fr(1)):
    out = dict(p)
    for m, v in q.items():
        out[m] = out.get(m, Fr(0)) + c*v
        if out[m] == 0: del out[m]
    return out
def pscale(p, c): return {m: c*v for m, v in p.items()} if c != 0 else {}
def pmul(p, q):
    """product, reduced modulo r^2 = 2"""
    out = {}
    for m1, v1 in p.items():
        for m2, v2 in q.items():
            m = [x+y for x, y in zip(m1, m2)]
            c = v1*v2
            if m[4] >= 2:
                c *= 2**(m[4]//2); m[4] %= 2
            m = tuple(m)
            out[m] = out.get(m, Fr(0)) + c
    return {m: v for m, v in out.items() if v != 0}
def pconst(c): return {ONE: Fr(c)} if c != 0 else {}
PX, PY, PA, PB, PR = ({var(i): Fr(1)} for i in range(5))

# exact numbers p + q r
def num(p, q=0): return (Fr(p), Fr(q))
def npoly(n): return padd(pconst(n[0]), pscale(PR, n[1]))
RT2 = math.sqrt(2)
def nflt(n): return float(n[0]) + float(n[1])*RT2
import os
VERBOSE = bool(os.environ.get('NAV_VERBOSE'))
S_ = num(3, Fr(1, 2))              # the container side (set_side)
H_ = num(Fr(3, 2), Fr(1, 4))       # s/2
def nsub(a, b): return (a[0]-b[0], a[1]-b[1])

# directions from tan-half-angle t
def dirt(t):
    t = Fr(t); d = 1 + t*t
    return ((1 - t*t)/d, 2*t/d)

# ---------------------------------------------------------------- hyps
# A hyp is (name, poly) meaning poly >= 0; equalities separately.
EQS = [padd(padd(pmul(PA, PA), pmul(PB, PB)), pconst(-1))]
RLO, RHI = Fr(14142, 10000), Fr(707107, 500000)
def nn(c): return c if isinstance(c, tuple) else (Fr(c), Fr(0))
def nmul(x, y): x, y = nn(x), nn(y); return (x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def nadd(x, y): x, y = nn(x), nn(y); return (x[0]+y[0], x[1]+y[1])
def lin(cx, cy, c0):            # cx X + cy Y + c0 >= 0, coefficients exact numbers p + q r
    return padd(padd(pmul(npoly(nn(cx)), PX), pmul(npoly(nn(cy)), PY)), npoly(nn(c0)))
HALFAB = padd(pscale(PA, Fr(1, 2)), pscale(PB, Fr(1, 2)))
WALLS = {
  'wL': padd(PX, HALFAB, Fr(-1)),
  'wR': padd(padd(npoly(S_), PX, Fr(-1)), HALFAB, Fr(-1)),
  'wB': padd(PY, HALFAB, Fr(-1)),
  'wT': padd(padd(npoly(S_), PY, Fr(-1)), HALFAB, Fr(-1)),
}
def set_side(p, q=0):
    """the container side s = p + q sqrt 2"""
    global S_, H_
    S_ = num(p, q); H_ = (S_[0] / 2, S_[1] / 2)
    WALLS['wR'] = padd(padd(npoly(S_), PX, Fr(-1)), HALFAB, Fr(-1))
    WALLS['wT'] = padd(padd(npoly(S_), PY, Fr(-1)), HALFAB, Fr(-1))
BASE = [('a0', PA), ('b0', PB), ('a1', padd(pconst(1), PA, Fr(-1))), ('b1', padd(pconst(1), PB, Fr(-1))), ('t45', padd(padd(PR, PA, Fr(-1)), PB, Fr(-1))), ('rlo', padd(PR, pconst(-RLO))), ('rhi', padd(pconst(RHI), PR, Fr(-1)))]
def sector_hyps(t0, t1):
    (a0, b0), (a1, b1) = dirt(t0), dirt(t1)
    p = padd(pscale(PB, a0), pscale(PA, -b0))           # cross(d0,w) >= 0
    q = padd(pscale(PA, b1), pscale(PB, -a1))           # cross(w,d1) >= 0
    ch = padd(padd(pscale(PA, a0+a1), pscale(PB, b0+b1)), pconst(-(1 + a0*a1 + b0*b1)))
    return [('sp', p), ('sq', q), ('ch', ch)]

# ---------------------------------------------------------------- objects
def member_goals(pt):
    """the 4 polys >= 0 for point pt=(nx,ny) in rsq X Y a b"""
    dx = padd(npoly(pt[0]), PX, Fr(-1)); dy = padd(npoly(pt[1]), PY, Fr(-1))
    u = padd(pmul(dx, PA), pmul(dy, PB)); v = padd(pmul(dy, PA), pmul(dx, PB), Fr(-1))
    h = pconst(Fr(1, 2))
    return [padd(h, u, Fr(-1)), padd(h, u), padd(h, v, Fr(-1)), padd(h, v)]

VERTS = [(Fr(-1, 2), Fr(-1, 2)), (Fr(1, 2), Fr(-1, 2)), (Fr(1, 2), Fr(1, 2)), (Fr(-1, 2), Fr(1, 2))]
EDGES = [(0, 1), (1, 2), (2, 3), (3, 0), (1, 0), (2, 1), (3, 2), (0, 3)]
def vertex(e, f):
    vx = padd(padd(PX, pscale(PA, e)), pscale(PB, -f))
    vy = padd(padd(PY, pscale(PB, e)), pscale(PA, f))
    return vx, vy
def cross_goals(p, q, ei):
    """the 5 polys of SEG_CROSS for the directed edge ei; the third is strict"""
    i, j = EDGES[ei]
    (x1, y1), (x2, y2) = vertex(*VERTS[i]), vertex(*VERTS[j])
    px, py, qx, qy = npoly(p[0]), npoly(p[1]), npoly(q[0]), npoly(q[1])
    dx, dy = padd(qx, px, Fr(-1)), padd(qy, py, Fr(-1))
    def sv(x, y): return padd(pmul(dy, padd(x, px, Fr(-1))), pmul(dx, padd(y, py, Fr(-1))), Fr(-1))
    def wv(x, y): return padd(pmul(dx, padd(x, px, Fr(-1))), pmul(dy, padd(y, py, Fr(-1))))
    s1, s2, w1, w2 = sv(x1, y1), sv(x2, y2), wv(x1, y1), wv(x2, y2)
    ds = padd(s2, s1, Fr(-1))
    c1 = padd(pmul(w1, ds), pmul(padd(w2, w1, Fr(-1)), s1), Fr(-1))
    dd = padd(pmul(dx, dx), pmul(dy, dy))
    c2 = padd(pmul(dd, ds), c1, Fr(-1))
    return [pscale(s1, Fr(-1)), s2, ds, c1, c2]
def mode_goals(ob, mode):
    """(goals, strict index or None)"""
    kind, pts = ob
    if mode == -1:
        return [g for p in pts for g in member_goals(p)], None
    if mode >= 100:
        return member_goals(pts[mode - 100]), None
    return cross_goals(pts[0], pts[1], mode), 2
def modes_of(ob):
    if ob[0] == 'seg': return [100, 101] + list(range(8))
    return [-1]

# ---------------------------------------------------------------- LP certificate
def certify(goal, hyps, use_pairs=None, strict=False, strict_hyps=(), goalmult=None, wts=None):
    """find exact cert of goal >= 0 (goal > 0 if strict: then kappa > 0 or a strict hyp
    is used linearly with a positive coefficient) from hyps (polys >= 0) and EQS.
    goalmult: also products of the goal with hyps (goal (1 + sum rho_i h_i) = ...)."""
    if goalmult is None:
        c = certify(goal, hyps, use_pairs, strict, strict_hyps, False, wts)
        return c if c is not None else certify_hom(goal, hyps, strict, strict_hyps, wts)
    n = len(hyps)
    pairs = [(i, j) for i in range(n) for j in range(i, n)] if use_pairs is None else use_pairs
    cols = []   # (kind, data, poly)
    for (i, j) in pairs: cols.append(('pp', (i, j), pmul(hyps[i], hyps[j])))
    for i in range(n): cols.append(('p', i, hyps[i]))
    if goalmult:
        for i in range(n): cols.append(('g', i, pscale(pmul(goal, hyps[i]), Fr(-1))))
    cols.append(('k', None, pconst(1)))
    free = [('e', k, EQS[k]) for k in range(len(EQS))]
    allc = cols + free
    monos = sorted({m for c in allc for m in c[2]} | set(goal))
    mi = {m: k for k, m in enumerate(monos)}
    Aeq = np.zeros((len(monos), len(allc)))
    for k, c in enumerate(allc):
        for m, v in c[2].items(): Aeq[mi[m], k] = float(v)
    beq = np.zeros(len(monos))
    for m, v in goal.items(): beq[mi[m]] = float(v)
    nc = len(cols)
    bounds = [(0, None)]*nc + [(None, None)]*len(free)
    # unit columns and an L1 objective: sparse vertex solutions, which are made exact easily
    nrm = np.linalg.norm(Aeq, axis=0); nrm[nrm == 0] = 1
    As = Aeq / nrm
    obj = colweights(allc, nc, wts)
    Aub = None; bub = None
    if strict:
        row = np.zeros(len(allc))
        row[nc-1] = -1.0 / nrm[nc-1]
        for k, c in enumerate(allc):
            if c[0] == 'p' and c[1] in strict_hyps: row[k] = -1.0 / nrm[k]
        Aub = np.array([row]); bub = np.array([-1e-6])
    for meth, opts in (('highs', {}), ('highs-ipm', {}), ('highs-ds', {'presolve': False})):
        res = linprog(obj, A_eq=As, b_eq=beq, A_ub=Aub, b_ub=bub, bounds=bounds, method=meth, options=opts)
        if res.status != 0: continue
        x = res.x / nrm
        for thr in (1e-9, 1e-7, 1e-5, 1e-11):
            for den in (10**6, 10**9, 10**3, 10**12):
                c = exact(allc, nc, x, goal, monos, thr, den)
                if c is None: continue
                if strict and not any(v > 0 and (kind == 'k' or (kind == 'p' and d in strict_hyps))
                                      for kind, d, v in c):
                    continue
                return c
    return None

def colweights(allc, nc, wts):
    obj = np.ones(len(allc))
    if wts is not None:
        for k, c in enumerate(allc[:nc]):
            if c[0] == 'pp': obj[k] = wts[c[1][0]] * wts[c[1][1]]
            elif c[0] in ('p', 'g'): obj[k] = wts[c[1]]
    obj[nc:] = 0
    return obj

def certify_hom(goal, hyps, strict=False, strict_hyps=(), wts=None):
    """homogeneous refutation of goal < 0 (goal <= 0 if strict):
         z (-goal) + sum rho_i (-goal) h_i + sum lam h h + sum mu h + kappa + nu eq = 0,
       z, rho, lam, mu, kappa >= 0, normalised by z + kappa + sum_strict mu = 1 (z only when
       the negated goal is strict, i.e. the goal is non-strict)."""
    n = len(hyps)
    ng = pscale(goal, Fr(-1))
    cols = []
    for i in range(n):
        for j in range(i, n): cols.append(('pp', (i, j), pmul(hyps[i], hyps[j])))
    for i in range(n): cols.append(('p', i, hyps[i]))
    for i in range(n): cols.append(('g', i, pmul(ng, hyps[i])))
    cols.append(('z', None, ng))
    cols.append(('k', None, pconst(1)))
    free = [('e', k, EQS[k]) for k in range(len(EQS))]
    allc = cols + free
    monos = sorted({m for c in allc for m in c[2]})
    mi = {m: k for k, m in enumerate(monos)}
    Aeq = np.zeros((len(monos) + 1, len(allc)))
    for k, c in enumerate(allc):
        for m, v in c[2].items(): Aeq[mi[m], k] = float(v)
    # normalisation row
    for k, c in enumerate(allc):
        if c[0] == 'k' or (c[0] == 'z' and not strict) or (c[0] == 'p' and c[1] in strict_hyps):
            Aeq[len(monos), k] = 1.0
    beq = np.zeros(len(monos) + 1); beq[-1] = 1.0
    nc = len(cols)
    bounds = [(0, None)]*nc + [(None, None)]*len(free)
    nrm = np.linalg.norm(Aeq, axis=0); nrm[nrm == 0] = 1
    obj = colweights(allc, nc, wts)
    for meth, opts in (('highs', {}), ('highs-ipm', {})):
        res = linprog(obj, A_eq=Aeq / nrm, b_eq=beq, bounds=bounds, method=meth, options=opts)
        if res.status != 0: continue
        x = res.x / nrm
        for thr in (1e-9, 1e-7, 1e-5, 1e-11):
            for den in (10**6, 10**9, 10**3, 10**12):
                c = exact_hom(allc, nc, x, monos, Aeq[len(monos)], thr, den)
                if c is not None: return c
    return None

def exact_hom(allc, nc, x, monos, normrow, thr, den):
    S = [k for k in range(len(allc)) if (k >= nc or abs(x[k]) > thr)]
    rows = [[allc[k][2].get(m, Fr(0)) for k in S] + [Fr(0)] for m in monos]
    rows.append([Fr(int(round(normrow[k]))) for k in S] + [Fr(1)])
    nS = len(S)
    A = [r[:] for r in rows if any(r)]
    piv = []; row = 0
    for col in range(nS):
        pr = next((j for j in range(row, len(A)) if A[j][col] != 0), None)
        if pr is None: continue
        A[row], A[pr] = A[pr], A[row]
        inv = 1 / A[row][col]
        A[row] = [v*inv for v in A[row]]
        for j in range(len(A)):
            if j != row and A[j][col] != 0:
                f = A[j][col]; A[j] = [u - f*w for u, w in zip(A[j], A[row])]
        piv.append(col); row += 1
    for j in range(row, len(A)):
        if A[j][nS] != 0: return None
    fr = [c for c in range(nS) if c not in piv]
    val = [None]*nS
    for c in fr: val[c] = Fr(x[S[c]]).limit_denominator(den)
    for r_, c in enumerate(piv):
        val[c] = A[r_][nS] - sum(A[r_][f]*val[f] for f in fr)
    for c in range(nS):
        if S[c] < nc and val[c] < 0: return None
    cert = [(allc[S[c]][0], allc[S[c]][1], val[c]) for c in range(nS) if val[c] != 0]
    tot = {}
    for kind, d, v in cert:
        tot = padd(tot, [cc for cc in allc if cc[0] == kind and cc[1] == d][0][2], v)
    if tot: return None
    nv = sum(v * Fr(int(round(normrow[[k for k in range(len(allc)) if allc[k][0] == kind and allc[k][1] == d][0]])))
             for kind, d, v in cert)
    if nv <= 0: return None
    return [('hom', None, Fr(1))] + cert

def exact(allc, nc, x, goal, monos, thr, den):
    S = [k for k in range(len(allc)) if (k >= nc or abs(x[k]) > thr)]
    # exact elimination on support S
    rows = []
    for m in monos:
        rows.append([allc[k][2].get(m, Fr(0)) for k in S] + [goal.get(m, Fr(0))])
    nS = len(S)
    A = [r[:] for r in rows if any(r)]
    piv = []; row = 0
    for col in range(nS):
        pr = next((j for j in range(row, len(A)) if A[j][col] != 0), None)
        if pr is None: continue
        A[row], A[pr] = A[pr], A[row]
        inv = 1 / A[row][col]
        A[row] = [v*inv for v in A[row]]
        for j in range(len(A)):
            if j != row and A[j][col] != 0:
                f = A[j][col]; A[j] = [u - f*w for u, w in zip(A[j], A[row])]
        piv.append(col); row += 1
    for j in range(row, len(A)):
        if A[j][nS] != 0: return None
    fr = [c for c in range(nS) if c not in piv]
    val = [None]*nS
    for c in fr: val[c] = Fr(x[S[c]]).limit_denominator(den)
    for r_, c in enumerate(piv):
        val[c] = A[r_][nS] - sum(A[r_][f]*val[f] for f in fr)
    for c in range(nS):
        if S[c] < nc and val[c] < 0: return None
    cert = [(allc[S[c]][0], allc[S[c]][1], val[c]) for c in range(nS) if val[c] != 0]
    # verify
    tot = {}
    for kind, d, v in cert:
        tot = padd(tot, [cc for cc in allc if cc[0] == kind and cc[1] == d][0][2], v)
    if tot != {m: v for m, v in goal.items() if v != 0}: return None
    return cert

# ---------------------------------------------------------------- numeric
def depth_np(pt, X, Y, A, B):
    dx = nflt(pt[0]) - X; dy = nflt(pt[1]) - Y
    u = dx*A + dy*B; v = dy*A - dx*B
    return 0.5 - np.maximum(abs(u), abs(v))

def obj_depth(ob, X, Y, A, B):
    kind, pts = ob
    if kind == 'seg':
        (px, py), (qx, qy) = [(nflt(p[0]), nflt(p[1])) for p in pts]
        ds = [depth_np(((Fr(0), Fr(0)), (Fr(0), Fr(0))), X - (px + k/20*(qx-px)), Y - (py + k/20*(qy-py)), A, B)
              for k in range(21)]
        return np.maximum.reduce(ds)
    ds = [depth_np(p, X, Y, A, B) for p in pts]
    return np.minimum.reduce(ds) if kind == 'all' else np.maximum.reduce(ds)

def pev(p, X, Y, A, B):
    """evaluate a polynomial at sample arrays"""
    tot = np.zeros(X.shape)
    for m, v in p.items():
        t = float(v)
        term = np.full(X.shape, t)
        if m[0]: term = term * X**m[0]
        if m[1]: term = term * Y**m[1]
        if m[2]: term = term * A**m[2]
        if m[3]: term = term * B**m[3]
        if m[4]: term = term * RT2**m[4]
        tot += term
    return tot

# polygon helpers (floats for sampling)
def clip(poly, cx, cy, c0):
    """keep part of polygon (list of (x,y) floats) with cx x + cy y + c0 >= 0"""
    out = []
    n = len(poly)
    for k in range(n):
        p, q = poly[k], poly[(k+1) % n]
        fp = cx*p[0] + cy*p[1] + c0; fq = cx*q[0] + cy*q[1] + c0
        if fp >= 0: out.append(p)
        if (fp >= 0) != (fq >= 0):
            t = fp/(fp - fq); out.append((p[0] + t*(q[0]-p[0]), p[1] + t*(q[1]-p[1])))
    return out

ANG = []   # extra angle constraints (ca, cb): ca a + cb b >= 0, set by the engine
def sample_cell(poly, t0, t1, k=7):
    ts = np.linspace(float(t0), float(t1), k)
    th = 2*np.arctan(ts)
    xs = [p[0] for p in poly]; ys = [p[1] for p in poly]
    gx = np.linspace(min(xs), max(xs), k); gy = np.linspace(min(ys), max(ys), k)
    G = np.array([(x, y, t) for x in gx for y in gy for t in th])
    X, Y, T = G[:, 0], G[:, 1], G[:, 2]
    A, B = np.cos(T), np.sin(T)
    s = nflt(S_); w = (A + B)/2
    ok = (X >= w - 1e-12) & (X <= s - w + 1e-12) & (Y >= w - 1e-12) & (Y <= s - w + 1e-12)
    for (ca, cb) in ANG:
        ok &= (float(ca) * A + float(cb) * B >= -1e-12)
    # inside polygon (convex): test all edges
    n = len(poly)
    for e in range(n):
        p, q = poly[e], poly[(e+1) % n]
        ok &= (q[0]-p[0])*(Y-p[1]) - (q[1]-p[1])*(X-p[0]) >= -1e-9
    # also push wall-violating points onto the wall to sample the boundary
    return X[ok], Y[ok], A[ok], B[ok]

# ---------------------------------------------------------------- search
class Engine:
    def __init__(self, objects, maxdepth=40):
        self.objects = objects; self.maxdepth = maxdepth
        self.nleaf = 0; self.nlp = 0; self.nfail = 0; self.t0 = time.time(); self.gm = False; self.wts = None; self.diag = False
        # special split values: coordinates of the objects +- 1/2 (flush contacts)
        sx, sy = {}, {}
        for _, pts in objects:
            for p in pts:
                for d in (Fr(1, 2), Fr(-1, 2)):
                    vx = nadd(p[0], d); vy = nadd(p[1], d)
                    sx[vx] = nflt(vx); sy[vy] = nflt(vy)
        self.spx = sorted(sx.items(), key=lambda z: z[1]); self.spy = sorted(sy.items(), key=lambda z: z[1])
    def leaf_hyps(self, cons, t0, t1, poly):
        hyps = [(nm, (c[1] if c[0] == 'poly' else lin(*c))) for nm, c in cons] + sector_hyps(t0, t1) + BASE
        # walls that can be active
        xs = [p[0] for p in poly]; ys = [p[1] for p in poly]; s = nflt(S_)
        if min(xs) < 0.7072: hyps.append(('wL', WALLS['wL']))
        if max(xs) > s - 0.7072: hyps.append(('wR', WALLS['wR']))
        if min(ys) < 0.7072: hyps.append(('wB', WALLS['wB']))
        if max(ys) > s - 0.7072: hyps.append(('wT', WALLS['wT']))
        return hyps
    def try_leaf(self, cons, t0, t1, poly):
        X, Y, A, B = sample_cell(poly, t0, t1)
        if len(X) == 0:
            hyps = self.leaf_hyps(cons, t0, t1, poly)
            self.nlp += 1
            c = certify(pconst(-1), [h for _, h in hyps])
            if c is not None:
                return {'leaf': 'empty', 'hyps': [nm for nm, _ in hyps], 'hp': [h for _, h in hyps], 'certs': [c]}
            return None
        small = max(max(p[0] for p in poly) - min(p[0] for p in poly),
                    max(p[1] for p in poly) - min(p[1] for p in poly)) < 0.002
        self.gm = None if small else False
        cands = []
        for k, ob in enumerate(self.objects):
            d = obj_depth(ob, X, Y, A, B).min()
            if d > -1e-9: cands.append((-d, k))
        cands.sort()
        hyps = self.leaf_hyps(cons, t0, t1, poly)
        hp = [h for _, h in hyps]
        self.wts = [10.0 if (nm[0] == 'e' or (nm[0] == 's' and nm[1:].isdigit())) else 1.0 for nm, _ in hyps]
        for _, k in cands[:3]:
            for mode in modes_of(self.objects[k]):
                gs, st = mode_goals(self.objects[k], mode)
                if any(pev(g, X, Y, A, B).min() < -1e-12 for g in gs): continue
                certs = []
                for gi, g in enumerate(gs):
                    self.nlp += 1
                    c = certify(g, hp, strict=(gi == st), goalmult=self.gm, wts=self.wts)
                    if c is None: break
                    certs.append(c)
                if len(certs) == len(gs):
                    return {'leaf': 'obj', 'k': k, 'mode': mode,
                            'hyps': [nm for nm, _ in hyps], 'hp': hp, 'certs': certs}
        # two objects: split on one inequality of the first
        if max(max(p[0] for p in poly) - min(p[0] for p in poly),
               max(p[1] for p in poly) - min(p[1] for p in poly)) > 0.02:
            return None
        deps = [(obj_depth(ob, X, Y, A, B), k) for k, ob in enumerate(self.objects)]
        good = sorted([(-d.mean(), d, k) for d, k in deps if d.max() > 0], key=lambda z: z[0])[:4]
        ks = [k for (_, _, k) in good]
        for nsteps in (1, 2):
            r = self.try_chain(ks, hp, hyps, (X, Y, A, B), maxsteps=nsteps)
            if r is not None: return r
        return None
    def try_pair(self, k1, k2, hp, hyps, smp=None):
        return self.try_chain([k1, k2], hp, hyps, smp)
    def try_chain(self, ks, hp, hyps, smp, maxsteps=2):
        """decision chain over the objects ks: split on a goal of a point-type mode of one
        object; yes: that object; no: continue with the rest (hyps + negated goal)"""
        X, Y, A, B = smp
        def rec(ext, mask, avail, steps):
            # last object: full certificate
            for k in avail:
                for m in modes_of(self.objects[k]):
                    gs, st = mode_goals(self.objects[k], m)
                    if mask.any() and any((pev(g, X, Y, A, B)[mask] < -1e-12).any() for g in gs): continue
                    certs = []
                    hyx = hp + ext
                    strict_idx = tuple(range(len(hp), len(hyx)))
                    for gi, g in enumerate(gs):
                        self.nlp += 1
                        c = certify(g, hyx, strict=(gi == st), strict_hyps=strict_idx,
                                    goalmult=self.gm, wts=self.wts + [1.0]*len(ext))
                        if c is None: break
                        certs.append(c)
                    if len(certs) == len(gs):
                        return steps, (k, m, certs, hyx)
            if len(steps) >= maxsteps: return None
            for k in avail:
                for m in [m for m in modes_of(self.objects[k]) if m == -1 or m >= 100]:
                    gs, _ = mode_goals(self.objects[k], m)
                    vs = [pev(g, X, Y, A, B) for g in gs]
                    for gi, g in enumerate(gs):
                        yes = mask & (vs[gi] >= 0)
                        if not yes.any() or not (mask & (vs[gi] < 0)).any(): continue
                        if any((vs[j][yes] < -1e-12).any() for j in range(len(gs)) if j != gi): continue
                        hyx = hp + ext + [g]
                        strict_idx = tuple(range(len(hp), len(hp) + len(ext)))
                        cy = []
                        for j, gg in enumerate(gs):
                            if j == gi: continue
                            self.nlp += 1
                            c = certify(gg, hyx, strict_hyps=strict_idx, goalmult=self.gm,
                                        wts=self.wts + [1.0]*(len(ext) + 1))
                            if c is None: break
                            cy.append(c)
                        if len(cy) != len(gs) - 1: continue
                        r = rec(ext + [pscale(g, Fr(-1))], mask & (vs[gi] < 0),
                                avail, steps + [(k, m, gi, cy, hyx)])
                        if r is not None: return r
            return None
        r = rec([], np.ones(X.shape, dtype=bool), ks, [])
        if r is None or not r[0]: return None
        steps, last = r
        return {'leaf': 'chain', 'steps': steps, 'last': last, 'hyps': [nm for nm, _ in hyps]}
    def search(self, cons, poly, t0, t1, depth):
        if len(poly) < 3 or polyarea(poly) < 1e-14:
            return {'empty': True}
        lf = self.try_leaf(cons, t0, t1, poly)
        if lf is not None:
            self.nleaf += 1
            if VERBOSE and self.nleaf % 50 == 0:
                print("  leaves %d lps %d fails %d depth %d %.0fs  cell x[%.4f,%.4f] y[%.4f,%.4f] t[%s,%s]" % (
                    self.nleaf, self.nlp, self.nfail, depth, time.time()-self.t0,
                    min(p[0] for p in poly), max(p[0] for p in poly), min(p[1] for p in poly),
                    max(p[1] for p in poly), t0, t1), flush=True)
            return lf
        if depth >= self.maxdepth:
            self.nfail += 1
            return {'fail': True, 'poly': poly, 't': (str(t0), str(t1))}
        # split choice: compare angular extent (times lever ~0.7) vs spatial extent
        xs = [p[0] for p in poly]; ys = [p[1] for p in poly]
        dx, dy = max(xs)-min(xs), max(ys)-min(ys)
        dth = 2*(math.atan(float(t1)) - math.atan(float(t0)))
        def special(sp, lo, hi):
            c = [(abs(f - (lo+hi)/2), v) for v, f in sp if lo + 1e-9 < f < hi - 1e-9]
            return min(c)[1] if c else None
        if self.diag and max(dx, dy) < 0.05:
            # the diagonal X = Y and the direction 45 degrees (b = a)
            dmin = min(p[0] - p[1] for p in poly); dmax = max(p[0] - p[1] for p in poly)
            if dmin < -1e-9 and dmax > 1e-9 and not any(c[2] == 'diag' for _, c in cons if c[0] == 'poly'):
                return self.split_lin(cons, poly, t0, t1, depth, 'diag')
            T45 = math.tan(math.pi / 8)
            if float(t0) < T45 - 1e-12 and float(t1) > T45 + 1e-12 and \
               not any(c[2] == 'ab' for _, c in cons if c[0] == 'poly'):
                return self.split_lin(cons, poly, t0, t1, depth, 'ab')
        if max(dx, dy) < 0.05:
            vx = special(self.spx, min(xs), max(xs)); vy = special(self.spy, min(ys), max(ys))
            if vx is not None: return self.split_x(cons, poly, t0, t1, depth, vx)
            if vy is not None: return self.split_y(cons, poly, t0, t1, depth, vy)
        if dth*0.8 >= max(dx, dy):
            tm = simple_mid(t0, t1)
            return {'split': 't', 'at': str(tm),
                    'lo': self.search(cons, poly, t0, tm, depth+1),
                    'hi': self.search(cons, poly, tm, t1, depth+1)}
        if dx >= dy:
            xm = simple_mid(Fr(min(xs)).limit_denominator(10**6), Fr(max(xs)).limit_denominator(10**6))
            return self.split_x(cons, poly, t0, t1, depth, (xm, Fr(0)))
        ym = simple_mid(Fr(min(ys)).limit_denominator(10**6), Fr(max(ys)).limit_denominator(10**6))
        return self.split_y(cons, poly, t0, t1, depth, (ym, Fr(0)))
    def split_lin(self, cons, poly, t0, t1, depth, kind):
        if kind == 'diag':
            h = padd(PX, PY, Fr(-1)); coef = (Fr(1), Fr(-1), Fr(0), Fr(0))
            hi = clip(poly, 1, -1, 0.0); lo = clip(poly, -1, 1, 0.0)
            r1 = self.search(cons + [('s%d' % len(cons), ('poly', h, 'diag'))], hi, t0, t1, depth+1)
            r2 = self.search(cons + [('s%d' % len(cons), ('poly', pscale(h, Fr(-1)), 'diag'))], lo, t0, t1, depth+1)
        else:
            h = padd(PB, PA, Fr(-1)); coef = (Fr(0), Fr(0), Fr(-1), Fr(1))
            ANG.append((-1, 1))
            r1 = self.search(cons + [('s%d' % len(cons), ('poly', h, 'ab'))], poly, t0, t1, depth+1)
            ANG.pop(); ANG.append((1, -1))
            r2 = self.search(cons + [('s%d' % len(cons), ('poly', pscale(h, Fr(-1)), 'ab'))], poly, t0, t1, depth+1)
            ANG.pop()
        return {'split': 'g', 'at': '%s %s %s %s 0 0' % coef, 'lo': r1, 'hi': r2}
    def split_x(self, cons, poly, t0, t1, depth, xm):
        f = nflt(xm)
        lo = clip(poly, -1, 0, f); hi = clip(poly, 1, 0, -f)
        return {'split': 'x', 'at': '%s %s' % xm,
                'lo': self.search(cons + [('s%d' % len(cons), (-1, 0, xm))], lo, t0, t1, depth+1),
                'hi': self.search(cons + [('s%d' % len(cons), (1, 0, nmul(-1, xm)))], hi, t0, t1, depth+1)}
    def split_y(self, cons, poly, t0, t1, depth, ym):
        f = nflt(ym)
        lo = clip(poly, 0, -1, f); hi = clip(poly, 0, 1, -f)
        return {'split': 'y', 'at': '%s %s' % ym,
                'lo': self.search(cons + [('s%d' % len(cons), (0, -1, ym))], lo, t0, t1, depth+1),
                'hi': self.search(cons + [('s%d' % len(cons), (0, 1, nmul(-1, ym)))], hi, t0, t1, depth+1)}

def polyarea(p):
    return abs(sum(p[k][0]*p[(k+1) % len(p)][1] - p[(k+1) % len(p)][0]*p[k][1] for k in range(len(p))))/2

def simple_mid(a, b):
    """a simple rational strictly between a and b, near the midpoint"""
    a, b = Fr(a), Fr(b); m = (a + b)/2; w = (b - a)
    for den in (2, 4, 8, 16, 32, 64, 100, 128, 256, 512, 1000, 1024, 2048, 4096, 10**4, 2**14, 2**16, 10**6):
        c = Fr(round(m*den), den)
        if abs(c - m) <= w/4: return c
    return m

def region_cons(poly):
    """constraints (cx,cy,c0): cx X + cy Y + c0 >= 0 for a ccw convex polygon of exact points"""
    out = []
    n = len(poly)
    for k in range(n):
        p, q = [tuple(nn(c) for c in v) for v in (poly[k], poly[(k+1) % n])]
        ex, ey = nsub(q[0], p[0]), nsub(q[1], p[1])
        # (q-p) x (P-p) = ex (Y - py) - ey (X - px) >= 0
        cx = nmul(-1, ey); cy = ex; c0 = nadd(nmul(ey, p[0]), nmul(-1, nmul(ex, p[1])))
        # axis-parallel edges with unit coefficients (keeps them rational)
        def sgn(z): return 1 if nflt(z) > 0 else -1
        if ey == (Fr(0), Fr(0)):
            g = sgn(ex); cx, cy, c0 = (Fr(0), Fr(0)), (Fr(g), Fr(0)), nmul(-g, p[1])
        elif ex == (Fr(0), Fr(0)):
            g = -sgn(ey); cx, cy, c0 = (Fr(g), Fr(0)), (Fr(0), Fr(0)), nmul(-g, p[0])
        out.append(('e%d' % k, (cx, cy, c0)))
    return out

# ---------------------------------------------------------------- serialisation
def pmul_raw(p, q):
    out = {}
    for m1, v1 in p.items():
        for m2, v2 in q.items():
            m = tuple(x+y for x, y in zip(m1, m2))
            out[m] = out.get(m, Fr(0)) + v1*v2
    return {m: v for m, v in out.items() if v != 0}

def r2_quotient(U):
    U = dict(U); q = {}
    while True:
        ms = [m for m in U if m[4] >= 2]
        if not ms: break
        m = ms[0]; c = U[m]
        m2 = m[:4] + (m[4]-2,)
        q[m2] = q.get(m2, Fr(0)) + c
        U = padd(U, padd({m: Fr(1)}, {m2: Fr(-2)}), -c)    # subtract c * m2 * (r^2 - 2)
    assert not U, U
    return {m: v for m, v in q.items() if v != 0}

def ser_cert(cert, hp, goal):
    hom = bool(cert) and cert[0][0] == 'hom'
    U = {} if hom else padd({}, goal, Fr(-1))
    toks = ['Z'] if hom else []
    ng = pscale(goal, Fr(-1))
    for kind, d, v in cert:
        if kind == 'hom': continue
        if hom and kind == 'g':
            U = padd(U, pmul_raw(ng, hp[d]), v); toks.append('G %d %s' % (d, v)); continue
        if kind == 'z':
            U = padd(U, ng, v); toks.append('W %s' % v); continue
        if kind == 'pp':
            i, j = d; U = padd(U, pmul_raw(hp[i], hp[j]), v); toks.append('P %d %d %s' % (i, j, v))
        elif kind == 'p':
            U = padd(U, hp[d], v); toks.append('H %d %s' % (d, v))
        elif kind == 'k':
            U = padd(U, pconst(1), v)
        elif kind == 'e':
            U = padd(U, EQS[d], v); toks.append('Q %s' % v)
        elif kind == 'g':
            U = padd(U, pmul_raw(goal, hp[d]), -v); toks.append('G %d %s' % (d, v))
    q = r2_quotient(U)
    out = '%d %s %d %s' % (len(toks), ' '.join(toks), len(q),
                           ' '.join('%d %d %d %d %d %s' % (m + (v,)) for m, v in q.items()))
    return out

def pts_of(ob):
    kind, pts = ob
    return pts if kind == 'all' else [pts[0]]

def serialise(tree, objects, hypcache):
    """text for the HOL replay; hyps rebuilt from names via hypcache (name->poly) per leaf"""
    out = []
    def go(t):
        if 'empty' in t and len(t) == 1:
            out.append('N'); return
        if 'split' in t:
            out.append({'t': 'T', 'x': 'X', 'y': 'Y', 'g': 'G'}[t['split']] + ' ' + str(t['at']))
            go(t['lo']); go(t['hi']); return
        if 'fail' in t: raise Exception('fail leaf')
        hp = t.get('hp')
        names = t['hyps']
        if t['leaf'] == 'empty':
            out.append('E %d %s' % (len(names), ' '.join(names)))
            out.append(ser_cert(t['certs'][0], hp, pconst(-1)))
            return
        if t['leaf'] == 'chain':
            steps, last = t['steps'], t['last']
            out.append('C %d %s %d %d %d %s' % (len(steps),
                ' '.join('%d %d %d' % (k, m, gi) for (k, m, gi, _, _) in steps),
                last[0], last[1], len(names), ' '.join(names)))
            for (k, m, gi, cy, hyx) in steps:
                gs, _ = mode_goals(objects[k], m)
                for c, g in zip(cy, [g for j, g in enumerate(gs) if j != gi]):
                    out.append(ser_cert(c, hyx, g))
            k, m, certs, hyx = last
            gs, _ = mode_goals(objects[k], m)
            for c, g in zip(certs, gs): out.append(ser_cert(c, hyx, g))
            return
        if t['leaf'] == 'pair':
            k1, m1, k2, m2, gi = t['k1'], t['m1'], t['k2'], t['m2'], t['gi']
            out.append('D %d %d %d %d %d %d %s' % (k1, m1, k2, m2, gi, len(names), ' '.join(names)))
            g1, _ = mode_goals(objects[k1], m1); g2, _ = mode_goals(objects[k2], m2)
            gs1 = [g for j, g in enumerate(g1) if j != gi]
            for c, g in zip(t['c1'], gs1): out.append(ser_cert(c, t['hyes'], g))
            for c, g in zip(t['c2'], g2): out.append(ser_cert(c, t['hno'], g))
            return
        k, mode = t['k'], t['mode']
        out.append('L %d %d %d %s' % (k, mode, len(names), ' '.join(names)))
        gs, _ = mode_goals(objects[k], mode)
        for c, g in zip(t['certs'], gs):
            out.append(ser_cert(c, hp, g))
    go(tree)
    return '\n'.join(out) + '\n'
