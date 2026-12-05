# Port to Lean's module system

Source: https://github.com/QuantQJ/oeis-proofs at commit
`68a3540e7bf787f7332b67f20e4e9f3a7b86cc0a`, directory `lean/PellIndex`, Lean `v4.35.0`, Mathlib `v4.35.0`
(revision `56a005855ea17e0b0958f73ec801ae140b0a1679`). Lean and Mathlib versions are unchanged here.

## What was copied

| Source file | Lines in source | File here |
|---|---|---|
| `lean/PellIndex/Defs.lean` | 331 | `PellIndex/Defs.lean` |
| `lean/PellIndex/Factorizations.lean` | 194 | `PellIndex/Factorizations.lean` |
| `lean/PellIndex/SmoothBound.lean` | 665 | `PellIndex/SmoothBound.lean` |
| `lean/PellIndex/EvenIndex.lean` | 157 | `PellIndex/EvenIndex.lean` |
| `lean/PellIndex/Compute.lean` | 220 | `PellIndex/Compute.lean` |
| `lean/PellIndex/UpperBounds.lean` | 206 | `PellIndex/UpperBounds.lean` |
| `lean/PellIndex/Index8Data.lean` | 291 | `PellIndex/Index8Data.lean` |
| `lean/PellIndex/Index8.lean` | 300 | `PellIndex/Index8.lean` |

These eight files are the import closure of `PellIndex/Index8.lean` inside the source repository;
apart from each other they import only Mathlib. The other five files of the source directory
(`Index7`, `Index9`, `Index12`, `Index16`, `Main`) are not included.

## Mechanical changes (by script, `verification/port.py`)

1. A line `module` and a blank line are inserted at the top of each file (after a leading ordinary
   comment, if there is one; these files have none).
2. Every `import X` becomes `public import X`.
3. A blank line and the line `@[expose] public section` are inserted after the last import.

Nothing else differs. Undoing these edits gives back each source file byte for byte
(`verification/port_check.py`, `verification/port_check.txt`). No declaration, statement, proof,
attribute, option, comment or docstring was edited, and no `private` modifier was added or removed.
Module names are unchanged (`PellIndex.Defs` and so on).

## Non-mechanical changes

None in the ported files. The mechanical port compiled without further edits.

## Things a reader should know

- `@[expose] public section` makes every declaration of a file public and exposes every definition
  body, including helpers that a hand-written port might keep private. This was chosen because it
  changes no declaration.
- The module docstrings of the ported files are those of the source. They may mention files that
  are not part of this repository (for example `sequence/a8.gp`, a program of the source
  repository, and the files for the indices 7, 9, 12 and 16).
- `PellIndex/UpperBounds.lean` also proves the upper bounds `a 7 ≤ 239`, `a 9 ≤ 181`, `a 12 ≤ 167`
  and `a 16 ≤ 607`, with the definition `PellIndex.a` of the proof modules.
- The source files end without `#print axioms` commands; the axioms are printed by `Verify.lean`.
- The source project's Lake configuration is replaced by the `lakefile.toml` of this repository;
  `lake-manifest.json` pins the same Mathlib revision and the same revisions of Mathlib's
  dependencies.

## New files (not in the source repository)

`Challenge.lean`, `Solution.lean`, `Statements.lean`, `Verify.lean`, `PellIndex.lean`, `comparator.json`,
`formalization.yaml`, `lakefile.toml`, `README.md`, `PORTING.md`, `.github/workflows/palomar-preflight.yml`,
`verification/`. The first statement of `Challenge.lean` is that of `PellIndex.pell_smooth_index_le`.
The definition `HasIndex` and the second statement are written for this repository; `Solution.lean`
proves `hasIndex_iff_pellIndex` (agreement with `PellIndex.pellIndex` for `k ≥ 1`) from
`PellIndex.pellIndex_eq_of_fundamental` and `PellIndex.pellIndex_eq_iff`, and derives the second
statement from `PellIndex.pellIndex_9408`, `PellIndex.maxPrimeFac_9408` and
`PellIndex.Index8.index8_lower_bound`. `LICENSE` is the Apache-2.0 text, as in the source repository.
