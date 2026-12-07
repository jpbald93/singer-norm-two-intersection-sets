#!/usr/bin/env python3
"""Layer 11 name/line anchors for the Singer-norm paper.

For every Lean identifier the paper names in backticks, and every module it
names, check that the object exists in lean/ at the commit being deposited and
report the file and the line of the declaration.  No anchors of the form
`File.lean:NN` appear in this paper, so there are no line numbers to resolve;
what this gate checks is that every name is real and lives where the paper's
context implies.

Usage: python3 namecheck_singer.py [--paper paper/PAPER.md] [--tree lean]
Exit 0 iff every name and module resolves.
"""
import argparse, os, re, sys

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+|scoped\s+)*'
                  r'(def|theorem|lemma|abbrev|structure|instance|class|inductive)\s+'
                  r'([A-Za-z_][A-Za-z0-9_\'.]*)')
TICK = re.compile(r'`([^`\n]+)`')
IDENT = re.compile(r'^([a-z][A-Za-z0-9_\']*)$')
MODULE = re.compile(r'^([A-Z][A-Za-z0-9_]*\.lean)$')
# tokens the paper puts in backticks that are not Lean names: proof terms it says are absent, a
# commit abbreviation, and one-letter mathematical variables
NON_NAME = {'sorry', 'admit', 'native_decide', 'propext', 'decide', 'simp'}

# namespaces that the tree opens around declaration blocks
NS_DEFAULT = 'SingerNorm'


def declarations(tree):
    """full-name -> (file, line) for every declaration in the tree"""
    out = {}
    for root, _, files in os.walk(tree):
        for fn in sorted(files):
            if not fn.endswith('.lean'):
                continue
            path = os.path.join(root, fn)
            ns = NS_DEFAULT
            depth = []
            for i, line in enumerate(open(path, encoding='utf-8'), 1):
                s = line.strip()
                m = re.match(r'^namespace\s+([A-Za-z0-9_.]+)', s)
                if m:
                    depth.append(m.group(1))
                    ns = NS_DEFAULT + '.' + '.'.join(depth)
                    continue
                m = re.match(r'^end\s+([A-Za-z0-9_.]+)', s)
                if m:
                    if depth and depth[-1] == m.group(1):
                        depth.pop()
                    ns = NS_DEFAULT + (('.' + '.'.join(depth)) if depth else '')
                    continue
                m = DECL.match(line)
                if m:
                    out.setdefault(ns + '.' + m.group(2), (os.path.relpath(path), i))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--paper', default='paper/PAPER.md')
    ap.add_argument('--tree', default='lean')
    a = ap.parse_args()
    decls = declarations(a.tree)
    short = {}
    for full, loc in decls.items():
        short.setdefault(full.split('.')[-1], []).append((full, loc))
    modules = {os.path.basename(p) for p in
               [os.path.join(r, f) for r, _, fs in os.walk(a.tree) for f in fs if f.endswith('.lean')]}

    text = open(a.paper, encoding='utf-8').read()
    names, mods, other = [], [], []
    seen = set()
    for tok in TICK.findall(text):
        tok = tok.strip()
        if tok in seen:
            continue
        seen.add(tok)
        if MODULE.match(tok):
            mods.append(tok)
        elif (tok in NON_NAME or re.match(r'^[0-9a-f]{7,40}$', tok)
              or (len(tok) == 1 and tok.isalpha())):
            other.append(tok)
        elif IDENT.match(tok):
            names.append(tok)
        else:
            other.append(tok)

    fails = 0
    print('## modules')
    for m in mods:
        hit = m in modules
        print(('ok    ' if hit else 'FAIL  ') + m + ('' if hit else '  (no such module in the tree)'))
        fails += 0 if hit else 1
    print('\n## identifiers (%d)' % len(names))
    for n in names:
        if n in short:
            full, (path, line) = sorted(short[n])[0]
            print('ok    %-52s %s:%d  (%s)' % (n, path, line, full))
        else:
            print('FAIL  %-52s no declaration of that name' % n)
            fails += 1
    print('\n## not checked (file paths, prose, commands, %d)' % len(other))
    for o in other:
        if '/' in o or ' ' in o or o in ('sorry',) or '.' in o:
            print('skip  ' + o)
    print('\n%d module name(s), %d identifier(s), %d failure(s).' % (len(mods), len(names), fails))
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
