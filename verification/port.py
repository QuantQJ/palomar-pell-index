#!/usr/bin/env python3
"""Mechanical port of Lean source files of QuantQJ/oeis-proofs (directory lean/) to Lean's module
system.
Usage: port.py <checkout of QuantQJ/oeis-proofs> <this repository> <Dir/File.lean> ...
Each argument is a path relative to the directory lean/ of the checkout (for example
`Smooth139/Stormer.lean`); the file is written to the same relative path in this repository.
For each file: a leading ordinary comment, if any, stays first; then a line `module` and a blank
line are inserted; each `import X` becomes `public import X`; a blank line and
`@[expose] public section` are inserted after the last import. Nothing else is touched."""
import os, sys
src, dst, paths = sys.argv[1], sys.argv[2], sys.argv[3:]
mods = {p[:-5].replace('/', '.') for p in paths}
for p in paths:
    lines = open(os.path.join(src, 'lean', p)).read().split('\n')
    pre = []
    if lines[0].startswith('/-') and not lines[0].startswith('/-!'):
        e = next(i for i, l in enumerate(lines) if l.rstrip().endswith('-/'))
        pre, lines = lines[:e + 1], lines[e + 1:]
    k = 0; last = -1
    while k < len(lines) and (lines[k].startswith('import ') or lines[k].strip() == ''):
        if lines[k].startswith('import '): last = k
        k += 1
    assert last >= 0 and not any(l.startswith('import ') for l in lines[last + 1:]), p
    head = []
    for l in lines[:last + 1]:
        if l.startswith('import '):
            m = l[len('import '):].strip()
            assert m == 'Mathlib' or m.startswith('Mathlib.') or m in mods, (p, m)
            l = 'public ' + l
        head.append(l)
    out = pre + ['module', ''] + head + ['', '@[expose] public section'] + lines[last + 1:]
    os.makedirs(os.path.dirname(os.path.join(dst, p)), exist_ok=True)
    open(os.path.join(dst, p), 'w').write('\n'.join(out))
    print('ported', 'lean/' + p, '->', p, len(out) - 1 if out[-1] == '' else len(out), 'lines')
