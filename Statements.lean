module

public import Mathlib

/-!
# Statements

The claims of this repository, isolated from their proofs. This file imports only Mathlib and
contains no proofs. `Verify.lean` proves each `Prop` below from the proof modules (and the two
main statements also from `Solution.lean`), and prints the axioms used.
-/

@[expose] public section

namespace Statements

/-- Lehmer's bound. Let `a = (x, y)` solve `x ^ 2 - d * y ^ 2 = 1` with `x > 1`, `y > 0`. If every
prime factor of the second coordinate of `a ^ n` is at most `P`, then `n ≤ max 3 ((P + 1) / 2)`.
Source: D. H. Lehmer, "On a problem of Størmer", Illinois J. Math. 8 (1964), 57-79: Lemma 5
(p. 61), "If n > 3, y_n is divisible by a prime ≥ 2n - 1", used as the condition `1 ≤ n ≤ M`,
`M = max (3, (q_t + 1)/2)`, of Theorem 1 (p. 62). Proof file: `PellIndex/SmoothBound.lean`,
`pell_smooth_index_le`. -/
def LehmerBound : Prop :=
  ∀ (d : ℤ) (a : Pell.Solution₁ d), 1 < a.x → 0 < a.y → ∀ n P : ℕ,
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (a ^ n).y → p ≤ P) → n ≤ max 3 ((P + 1) / 2)

/-- `k` has Pell index `n`: for some squarefree `D`, `2 * k + 1` is the first coordinate of the
`n`-th power of the fundamental solution of `x ^ 2 - D * y ^ 2 = 1`. -/
def HasIndex (k n : ℕ) : Prop :=
  ∃ D : ℕ, Squarefree D ∧ ∃ a : Pell.Solution₁ (D : ℤ),
    Pell.IsFundamental a ∧ (a ^ n).x = 2 * k + 1

/-- Every `k ≥ 1` has exactly one Pell index. Proof file: `PellIndex/Defs.lean`,
`existsUnique_hasIndex`, `pellIndex_eq_iff`, `pellIndex_eq_of_fundamental`. -/
def IndexExistsUnique : Prop := ∀ k : ℕ, 1 ≤ k → ∃! n : ℕ, HasIndex k n

/-- The values of the largest prime factor of `k * (k + 1)` over the `k ≥ 1` of Pell index `n`. -/
def valueSet (n : ℕ) : Set ℕ :=
  {p : ℕ | ∃ k : ℕ, 1 ≤ k ∧ HasIndex k n ∧ Nat.maxPrimeFac (k * (k + 1)) = p}

/-- Among the `k ≥ 1` of Pell index 8, the least value of the largest prime factor of
`k * (k + 1)` is 97. Source: QuantQJ/oeis-proofs, `sequence/ENTRY.txt` and `sequence/a8.gp`
(a(8) = 97 of a draft sequence that is not in the OEIS). Proof file: `PellIndex/Index8.lean`,
`index8_lower_bound`, `a_eight`. -/
def IndexEightLeast : Prop := IsLeast (valueSet 8) 97

/-- The same as an infimum: `a(8) = 97`, where `a(n) = sInf (valueSet n)`. -/
def AEight : Prop := sInf (valueSet 8) = 97

/-- Pairs of Pell index 7, 9, 12 and 16 and their largest prime factors, which give the upper
bounds `a(7) ≤ 239`, `a(9) ≤ 181`, `a(12) ≤ 167`, `a(16) ≤ 607`. Proof file:
`PellIndex/UpperBounds.lean`. -/
def AttainingPairs : Prop :=
  (HasIndex 57121 7 ∧ Nat.maxPrimeFac (57121 * (57121 + 1)) = 239) ∧
  (HasIndex 229568340458699 9 ∧
    Nat.maxPrimeFac (229568340458699 * (229568340458699 + 1)) = 181) ∧
  (HasIndex 14177903040 12 ∧ Nat.maxPrimeFac (14177903040 * (14177903040 + 1)) = 167) ∧
  (HasIndex 354079488 16 ∧ Nat.maxPrimeFac (354079488 * (354079488 + 1)) = 607)

end Statements
