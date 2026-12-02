#!/usr/bin/env python3
"""par_batch.py FILE...: make runs of independent top-level computations of a geometry file run
in parallel (shared/tools/par.ml).  A run is a sequence of phrases

    let NAME = EXPR;;        (NAME in upper case: by the naming convention a theorem)

possibly with inert phrases in between (literals and function definitions, which stay as they
are); each computation becomes  let NAME = par_future (fun () -> EXPR);;  and the run ends with
let NAME1 = par_force NAME1 and NAME2 = par_force NAME2 ...;;  so that the names have their
old values from there on.  A run stops before a phrase that mentions one of its names, before
definitions, needs/loadt, multiple bindings and any other phrase.  The theorems are the same;
an item that fails in parallel is redone alone (par_force).  Applied (2026-12-02) to the 300
geometry files that took longest in a profiled build.  Prints, for each file, the number of
runs made parallel."""
import re, sys

def phrases(s):
    """split s into (text, end) at top-level ;; (outside comments, strings, quotations)"""
    out = []; i = 0; n = len(s); d = 0; start = 0
    while i < n:
        c = s[i]
        if d == 0 and c == '"':
            i += 1
            while i < n and s[i] != '"':
                if s[i] == '\\': i += 1
                i += 1
            i += 1; continue
        if d == 0 and c == '`':
            j = s.index('`', i + 1); i = j + 1; continue
        if s.startswith('(*', i): d += 1; i += 2; continue
        if d and s.startswith('*)', i): d -= 1; i += 2; continue
        if d == 0 and s.startswith(';;', i):
            out.append(s[start:i + 2]); i += 2; start = i; continue
        i += 1
    out.append(s[start:])
    return out

def strip_comments(s):
    out = []; i = 0; n = len(s); d = 0
    while i < n:
        if s.startswith('(*', i): d += 1; i += 2; continue
        if d and s.startswith('*)', i): d -= 1; i += 2; continue
        if d == 0: out.append(s[i])
        i += 1
    return ''.join(out)

PAT = re.compile(r"^\s*let\s+([A-Z][A-Z0-9_']*)\s*=\s*(.*?)\s*;;\s*$", re.S)

DEFS = re.compile(r"\b(new_definition|new_basic_definition|new_recursive_definition|define|define_type|new_inductive_definition|new_specification|new_type_definition|new_basic_type_definition|new_constant|new_type|new_axiom|needs|loadt|cr_get_or_define)\b")

def transform(path):
    s = open(path).read()
    phs = phrases(s)
    out = []; run = []; nb = 0
    def flush():
        nonlocal nb
        futs = [r for r in run if r[0] == 'F']
        if len(futs) >= 2:
            nb += 1
            for r in run:
                if r[0] == 'D': out.append(r[1]); continue
                (_, pre, name, expr, ph) = r
                k = ph.find('let ')
                m2 = re.match(r"let\s+" + re.escape(name) + r"\s*=\s*", ph[k:])
                body = ph[k + m2.end():]
                e = body.rstrip()
                assert e.endswith(';;')
                out.append(ph[:k] + 'let ' + name + ' = par_future (fun () ->\n ' + e[:-2] + ');;' + body[len(e):])
            names = [r[2] for r in futs]
            out.append('\n(* the %d computations above are independent and run in parallel (par.ml) *)\n'
                       'let %s;;' % (len(futs), '\nand '.join('%s = par_force %s' % (n, n) for n in names)))
        else:
            out.extend(r[-1] for r in run)
        run.clear()
    def run_names():
        return [r[2] for r in run if r[0] == 'F']
    for ph in phs:
        code = strip_comments(ph)
        noq = re.sub(r"`[^`]*`", " ", code)
        toks = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", code))
        m = PAT.match(code)
        k = ph.find('let ')
        multi = re.search(r"\band\s+[A-Za-z_][A-Za-z0-9_']*\s*=", noq) is not None
        clean_pre = k >= 0 and strip_comments(ph[:k]).strip() == ''
        if m and not multi and clean_pre and not DEFS.search(noq):
            name = m.group(1)
            m2 = re.match(r"let\s+" + re.escape(name) + r"\s*=\s*(.*?)\s*;;\s*$", ph[k:], re.S)
            if not m2: flush(); out.append(ph); continue
            t2 = set(toks); t2.discard(name)
            if any(n in t2 for n in run_names()) or name in run_names(): flush()
            run.append(('F', ph[:k], name, m2.group(1), ph))
        elif ((re.match(r"\s*let\s+[a-z_][A-Za-z0-9_']*\s*=\s*[\[{`\"0-9]", code) or
               re.match(r"\s*let\s+(rec\s+)?[a-z_][A-Za-z0-9_']*\s+[a-z_(]", code) or
               re.match(r"\s*let\s+[a-z_][A-Za-z0-9_']*\s*=\s*fun\b", code)) and not multi
              and not DEFS.search(noq) and not any(n in toks for n in run_names())
              and not re.match(r"\s*let\s+\(\)", code)):
            # a data or function definition: kept in place inside the run
            run.append(('D', ph))
        else:
            flush(); out.append(ph)
    flush()
    if nb:
        open(path, 'w').write(''.join(out))
    return nb

for p in sys.argv[1:]:
    print(p, transform(p))
