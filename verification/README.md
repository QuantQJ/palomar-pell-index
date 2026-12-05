# Verification record

| | |
|---|---|
| Lean | 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), official release, arm64 macOS |
| Mathlib | `v4.35.0`, revision `56a005855ea17e0b0958f73ec801ae140b0a1679`; its dependencies as pinned in `lake-manifest.json` |
| Command | `lake build`, after deleting the project's build directory |
| Result | `Build completed successfully (9064 jobs).`, exit code 0, 2026-12-05 |

All 13 project modules (`PellIndex.Defs`, `PellIndex.Factorizations`, `PellIndex.SmoothBound`,
`PellIndex.EvenIndex`, `PellIndex.Compute`, `PellIndex.UpperBounds`, `PellIndex.Index8Data`,
`PellIndex.Index8`, `PellIndex`, `Challenge`, `Solution`, `Statements`, `Verify`) were compiled from
source in that run. Mathlib and its dependencies were taken from prebuilt object files at the pinned
revisions.

## Files

- `build.log`: full output of the command; `build_exit.txt`: its exit code. The warnings are
  `declaration uses sorry` for the theorems of `Challenge.lean`.
- `axioms.txt`: every `depends on axioms` line of `build.log`. The lines of `Verify.lean`
  (`Verify.lehmerBound`, `Verify.indexExistsUnique`, `Verify.indexEightLeast`, `Verify.aEight`,
  `Verify.attainingPairs`, `Verify.solution_lehmerBound`, `Verify.solution_indexEightLeast`,
  `PellExponent.smooth_index_le`, `PellExponent.least_prime_index_eight`)
  show `propext`, `Classical.choice`, `Quot.sound` only; the last two are the theorems of
  `Solution.lean`. The proof modules print no axioms themselves. No line shows `Lean.ofReduceBool` or `Lean.trustCompiler`: the
  proofs by evaluation use `decide +kernel`, not `native_decide`.
- `grep.txt`: word search for `sorry`, `axiom`, `native_decide`, `admit`, `ofReduceBool` in all
  `.lean` files. The only hits are `Challenge.lean:39` and `Challenge.lean:54`, the placeholder proofs of the
  Challenge theorems, which are required there.
- `port.py`: the script that produced the ported proof files from the source repository
  (arguments used: `<source checkout> . PellIndex/Defs.lean PellIndex/Factorizations.lean PellIndex/SmoothBound.lean
  PellIndex/EvenIndex.lean PellIndex/Compute.lean PellIndex/UpperBounds.lean
  PellIndex/Index8Data.lean PellIndex/Index8.lean`).
- `port_check.py`, `port_check.txt`: with the same arguments, undoes the mechanical edits of
  `PORTING.md` and compares each ported file with its source in QuantQJ/oeis-proofs at commit
  `68a3540e7bf787f7332b67f20e4e9f3a7b86cc0a` (directory `lean/PellIndex`), byte for byte (no difference);
  checks the `module` header and the length of every `.lean` file and the size of `Challenge.lean`;
  repeats the keyword search with comments removed (one file with a hit: the `sorry`s of
  `Challenge.lean`).
- `PrintChallenge.lean`, `PrintSolution.lean`, `statement_Challenge.txt`, `statement_Solution.txt`:
  the definition `HasIndex` and the types of the two theorems, printed fully elaborated (`pp.all`) from `Challenge`
  and from `Solution` with `lake env lean verification/PrintChallenge.lean` and the same for
  `PrintSolution.lean`. The two outputs are identical byte for byte.

## Not done

- Comparator (`lake comparator`, or Palomar's workflow) was not run. The comparison of the two
  printouts above is a weaker substitute: it shows that the statements elaborate to the same terms
  in both modules, and `Verify.lean` shows the axioms.
- No independent kernel (NanoDa and others) was run. Whether such a kernel replays the
  `decide +kernel` proofs within the limits of Palomar's pipeline is not known.
- The workflow `.github/workflows/palomar-preflight.yml` has not been run.
