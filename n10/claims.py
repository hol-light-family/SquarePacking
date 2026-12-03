#!/usr/bin/env python3
"""n10/claims.py NAME OUT [--quarter] [--tiles K] [--jobs J]

The nonavoidance claims of the n = 10 proof (n10/PROOF_STRUCTURE.md): the objects of each
claim, in the order of the disjunctions in n10/lower.ml.  Runs the untrusted search
(shared/tools/nav_search.py) on the centre domain (the whole square, or the quarter
[0,s/2]^2 for the claims with the symmetries of the square) split into K x K tiles on J
processes, and writes the tree for the HOL replay (shared/tools/nav.ml) to OUT."""
import sys, os, time, argparse
from multiprocessing import Pool
from fractions import Fraction as Fr
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shared', 'tools'))
from nav_search import *

h = H_; s = S_
sm1 = nsub(s, num(1))
def R(x): return num(x)
PTS = {
 'A': (R(1), R(1)), 'B': (R(Fr(97, 100)), h), 'C': (R(1), sm1), 'D': (h, nsub(s, R(Fr(97, 100)))),
 'E': (sm1, sm1), 'F': (nsub(s, R(Fr(97, 100))), h), 'G': (sm1, R(1)), 'H': (h, R(Fr(97, 100))),
 'I': (R(Fr(7, 5)), h), 'J': (nsub(s, R(Fr(7, 5))), h),
 'Iv': (h, R(Fr(7, 5))), 'Jv': (h, nsub(s, R(Fr(7, 5)))),
 'Bp': (R(Fr(3, 4)), nsub(s, R(Fr(49, 25)))), 'Ap': (R(1), R(Fr(787, 1000))),
 'App': (R(Fr(6, 5)), R(1)), 'Hp': (R(2), R(1)), 'O': (h, h),
}
def segpts(p, q, n):
    return [(nadd(p[0], nmul(Fr(k, n), nsub(q[0], p[0]))), nadd(p[1], nmul(Fr(k, n), nsub(q[1], p[1]))))
            for k in range(n + 1)]
SIG = []   # the 8 asterisk segments
def _sig():
    base = [((R(2), R(1)), (R(Fr(53, 25)), R(Fr(9, 10)))),
            ((nsub(s, R(2)), R(1)), (nsub(s, R(Fr(53, 25))), R(Fr(9, 10))))]
    maps = [lambda x, y: (x, y), lambda x, y: (y, x), lambda x, y: (x, nsub(s, y)), lambda x, y: (nsub(s, y), x)]
    for p, q in base:
        for f in maps:
            SIG.append((f(*p), f(*q)))
_sig()

both = ['I', 'J', 'Iv', 'Jv']
CLAIMS = {
 'U1': [('any', [PTS[n]]) for n in 'ABCDEFGHIJ'],
 'U2': [('any', [PTS[n]]) for n in ['A', 'Bp'] + list('CDEFGH') + both],
 'U3': [('any', [PTS[n]]) for n in ['Ap', 'App', 'Bp'] + list('CDEFGH') + both],
 'U4': [('any', [PTS[n]]) for n in ['A', 'App', 'Bp'] + list('CDEFG') + ['Hp'] + both],
 'U5': [('any', [PTS[n]]) for n in ['B', 'Bp'] + list('CDEFG') + both] +
       [('seg', [PTS['Ap'], PTS['A']]), ('seg', [PTS['Hp'], (R(Fr(53, 25)), R(Fr(9, 10)))])],
 'F': [('any', [PTS[n]]) for n in list('ABCDEFGH') + ['O']] + [('all', [p, q]) for p, q in SIG],
}

def tile_job(args):
    name, x0, x1, y0, y1, maxdepth, cons = args
    objs = CLAIMS[name]
    poly = [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
    E = Engine(objs, maxdepth)
    E.diag = (name == 'F')
    fpoly = [(nflt(nn(x)), nflt(nn(y))) for x, y in poly]
    t = time.time()
    tree = E.search(cons, fpoly, Fr(0), Fr(1), 0)
    tt = time.time() - t
    if E.nfail:
        fl = []
        def walk(t):
            if 'fail' in t: fl.append((t['poly'], t['t']))
            for k in ('lo', 'hi'):
                if k in t: walk(t[k])
        walk(tree)
        return (E.nleaf, E.nfail, tt, fl, None)
    txt = serialise(tree, objs, None)
    return (E.nleaf, E.nfail, tt, txt, time.time() - t - tt)

def tile_job_k(kj):
    return (kj[0], tile_job(kj[1]))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('name'); ap.add_argument('out')
    ap.add_argument('--quarter', action='store_true')
    ap.add_argument('--tiles', type=int, default=8)
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 1)
    ap.add_argument('--maxdepth', type=int, default=48)
    a = ap.parse_args()
    top = h if a.quarter else s
    # tile boundaries: rationals k/2 below top, then top
    K = a.tiles
    bnd = [R(0)] + [R(Fr(k * 37, 10 * K)) for k in range(1, K)] + [top]   # 3.7/K steps
    if a.quarter:
        bnd = [R(0)] + [R(Fr(k * 185, 100 * K)) for k in range(1, K)] + [top]
    dom = region_cons([(R(0), R(0)), (top, R(0)), (top, top), (R(0), top)])
    # the constraints along the path to each tile, as the HOL replay names them
    paths = {}
    def ysim(i, jlo, jhi, cons):
        if jhi - jlo == 1: paths[(i, jlo)] = cons; return
        jm = (jlo + jhi) // 2; ym = bnd[jm][0]
        ysim(i, jlo, jm, cons + [('s%d' % len(cons), (0, -1, bnd[jm]))])
        ysim(i, jm, jhi, cons + [('s%d' % len(cons), (0, 1, nmul(-1, bnd[jm])))])
    def xsim(ilo, ihi, cons):
        if ihi - ilo == 1: ysim(ilo, 0, K, cons); return
        im = (ilo + ihi) // 2; xm = bnd[im][0]
        xsim(ilo, im, cons + [('s%d' % len(cons), (-1, 0, bnd[im]))])
        xsim(im, ihi, cons + [('s%d' % len(cons), (1, 0, nmul(-1, bnd[im])))])
    xsim(0, K, dom)
    jobs = [(a.name, bnd[i], bnd[i + 1], bnd[j], bnd[j + 1], a.maxdepth, paths[(i, j)])
            for i in range(K) for j in range(K)]
    t = time.time()
    res = [None] * len(jobs)
    with Pool(a.jobs) as P:
        for k, r in P.imap_unordered(tile_job_k, list(enumerate(jobs))):
            res[k] = r
            if VERBOSE:
                print("  tile %d done: %d leaves %d fails %.0fs (t=%.0f)" % (k, r[0], r[1], r[2], time.time() - t), flush=True)
    nl = sum(r[0] for r in res); nf = sum(r[1] for r in res)
    print("%s: %d leaves, %d fails, wall %.0fs, cpu %.0fs (+ serialise %.0fs)" % (a.name, nl, nf, time.time() - t,
          sum(r[2] for r in res), sum(r[4] or 0 for r in res)), flush=True)
    if nf:
        for jb, r in zip(jobs, res):
            if r[1]:
                print("  fails in tile", [nflt(v) for v in jb[1:5]], r[1])
                for poly, tt in r[3][:6]:
                    print("    cell", [(round(a, 6), round(b, 6)) for a, b in poly], tt)
        sys.exit(1)
    # one tree: X splits at the inner tile boundaries, then Y splits
    objs = CLAIMS[a.name]
    out = []
    def ycol(i, jlo, jhi):
        if jhi - jlo == 1:
            return res[i * K + jlo][3]
        jm = (jlo + jhi) // 2
        return 'Y %s %s\n' % bnd[jm] + ycol(i, jlo, jm) + ycol(i, jm, jhi)
    def xrow(ilo, ihi):
        if ihi - ilo == 1:
            return ycol(ilo, 0, K)
        im = (ilo + ihi) // 2
        return 'X %s %s\n' % bnd[im] + xrow(ilo, im) + xrow(im, ihi)
    # the region of the whole claim: the domain rectangle
    hdr = 'R %d ' % len(dom) + ' '.join(' '.join('%s %s' % nn(c) for c in cc) for _, cc in dom) + '\n'
    open(a.out, 'w').write(hdr + xrow(0, K))

if __name__ == '__main__':
    main()
