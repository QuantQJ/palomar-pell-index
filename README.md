# Lehmer's exponent bound for Pell solutions, and the least prime for Pell index 8

Lean 4 / Mathlib proof of two statements about the Pell equation x^2 - d y^2 = 1 and consecutive
smooth numbers. The theorem compared by `comparator.json` is the first one,
`PellExponent.smooth_index_le`. The second one is stated in `Challenge.lean` and proved in
`Solution.lean` and `Verify.lean`, and is not in the comparison list.

1. **Lehmer's bound** (`PellExponent.smooth_index_le`). Let a = (x, y) be a solution with x > 1
   and y > 0, and let (X_n, Y_n) be its n-th power, X_n + Y_n √d = (x + y √d)^n. If every prime
   factor of Y_n is at most P, then n <= max(3, (P+1)/2). This is the bound of D. H. Lehmer, *On a
   problem of Størmer*, Illinois J. Math. 8 (1964), 57-79: Lemma 5 (p. 61), "If n > 3, y_n is
   divisible by a prime >= 2n - 1", used as the condition 1 <= n <= M, M = max(3, (q_t + 1)/2), of
   his Theorem 1 (p. 62). It limits the powers of each fundamental solution that have to be
   examined in Lehmer's form of Størmer's method for pairs of consecutive P-smooth numbers (one
   Pell equation for each squarefree D; Størmer's own procedure of 1897 uses more equations and
   their fundamental solutions only).

2. **Pell index 8** (`PellExponent.least_prime_index_eight`). For k >= 1, the number 2k+1 is the
   first coordinate of a solution of x^2 - D y^2 = 1 with D the squarefree part of 4k(k+1), and
   that solution is the n-th power of the fundamental solution for exactly one n >= 1, the *Pell
   index* of k. The theorem says that among the k of Pell index 8, the least value of the largest
   prime factor of k(k+1) is 97. It is attained at k = 9408 (9408 = 2^6 * 3 * 7^2, 9409 = 97^2,
   2 * 9408 + 1 = 18817 is the first coordinate of (2 + √3)^8), and no k of index 8 has k(k+1)
   composed of primes below 97.

The second statement is the value a(8) = 97 of the sequence a(n) = least value of the largest
prime factor of k(k+1) over the k of Pell index n, introduced by the author in
[QuantQJ/oeis-proofs](https://github.com/QuantQJ/oeis-proofs/tree/68a3540e7bf787f7332b67f20e4e9f3a7b86cc0a/sequence)
(archived as [doi:10.5281/zenodo.24834118](https://doi.org/10.5281/zenodo.24834118)). The sequence
is a draft: the OEIS number A403127 is allocated for it and the entry is not published as of
2026-12-05. There the value was proved with a PARI/GP program; here the finite check is done in
the Lean kernel.

## Method

- `PellIndex/SmoothBound.lean`: for n >= 2 some prime p divides Y_n and no Y_{n/q}, q a prime
  factor of n (`exists_primitive`, by a lower bound for the norm of a cyclotomic value). If p does
  not divide d, then 2n <= p + 1 (`two_mul_le_of_primitive`); if p divides d, then n = p and
  another prime factor is found. This gives `pell_smooth_index_le`.
- `PellIndex/Defs.lean`: the index, its existence and uniqueness, and (a^n).x = T_n(a.x) with T_n
  the Chebyshev polynomial.
- `PellIndex/EvenIndex.lean`, `PellIndex/Index8.lean`: a pair of index 8 with all prime factors
  below 97 gives v = T_4(u) such that v and v+1 = 2 s^2 have all prime factors below 97 and every
  prime factor of v is one of 17, 31, 47, 79. So 2v+1 is the first coordinate of a solution of
  x^2 - 2M y^2 = 1 with M a product of a subset of these four primes, and by the first theorem
  the exponent is at most 45. The sixteen equations are checked with the data of
  `PellIndex/Index8Data.lean` by evaluation in the kernel (`decide +kernel`).

## What is and is not included

`Statements.lean` and `Verify.lean` also contain: every k >= 1 has exactly one Pell index; the
equality with the index defined in the proof modules; a(8) = 97 written with an infimum; and pairs
of index 7, 9, 12 and 16 with largest prime factors 239, 181, 167 and 607, which are upper bounds
for a(7), a(9), a(12) and a(16).

The source directory also proves a(7) = 239, a(9) = 181, a(12) = 167 and a(16) = 607 from named
hypotheses that are not proved in Lean (finite checks done by external programs and, for index 7,
facts about a cubic field and an elliptic curve). Those files are not part of this repository, and
the exact values for the indices 7, 9, 12 and 16 are not proved here.

Størmer's theorem (a Pell solution whose second coordinate has only prime factors dividing d is
the fundamental one; Théorème 2 of C. Størmer, *Quelques théorèmes sur l'équation de Pell
x^2 - Dy^2 = ±1 et leurs applications*, Christiania, 1897) had been formalized in Lean 4 earlier by others: Alexander Benjamin Worth
Burns ([`CollatzPrimeSupport/Stormer.lean`](https://github.com/fqlx/CollatzPrimeSupport/blob/2d485e09cb9be45146227d3fd32fb5cf5d40851a/CollatzPrimeSupport/Stormer.lean)),
Meta Platforms ([atlas-lean](https://github.com/facebookresearch/atlas-lean/blob/9a61b5e72b7240d51b15d4617b38b1607318cfa9/MathlibExt/NumberTheory/Stormer.lean)),
Cameron Lyons ([`Erdos387.lean`](https://github.com/Cameron-Lyons/formal-math-lab/blob/4cbcb41787013bc995e9f2841f1965fbcd227dc9/erdos/387-schinzel/Erdos387.lean))
and npnelson ([pull request 57009 of open-math-agents](https://github.com/lefttosolve2/open-math-agents/pull/57009)).
Lehmer's bound in terms of the largest prime factor is not in those files. No code from them is
used here.

## Files

- `Challenge.lean`: the definition of the index and the two statements, with `sorry` in place of
  the proofs. Imports only Mathlib.
- `Solution.lean`: the same text with the proofs, which use `PellIndex/`, and one more theorem
  (`hasIndex_iff_pellIndex`) relating the definition of the index to that of the proof modules.
- `PellIndex/`: the proof (eight modules), ported to Lean's module system from `lean/PellIndex/` of
  [QuantQJ/oeis-proofs](https://github.com/QuantQJ/oeis-proofs/tree/68a3540e7bf787f7332b67f20e4e9f3a7b86cc0a/lean/PellIndex)
  with no change to statements or proofs (`PORTING.md`).
- `Statements.lean`: the claims as `Prop`s, importing only Mathlib, with no proofs.
- `Verify.lean`: proves the `Prop`s of `Statements.lean` from the proof and from `Solution.lean`,
  and prints the axioms.
- `comparator.json`, `formalization.yaml`: Palomar registry metadata.
- `verification/`: record of the local build and checks.

## Building

Lean 4.35.0 (`lean-toolchain`), Mathlib v4.35.0 (`lake-manifest.json`, revision
56a005855ea17e0b0958f73ec801ae140b0a1679); no other dependency.

    lake exe cache get
    lake build

Axioms of both theorems: `propext`, `Classical.choice`, `Quot.sound`. `comparator.json` lists
`PellExponent.smooth_index_le` only.

## How this was made

The Lean proof was written by an AI coding agent directed by the author, James Campbell Ross Stuart Kerr, and compiled
locally. It has not been reviewed by a third party.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/palomar-pell-index/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## Licence

Apache-2.0 (`LICENSE`).
