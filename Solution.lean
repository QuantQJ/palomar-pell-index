module

public import Mathlib
public import PellIndex.Index8

/-!
# Smooth second coordinates of Pell solutions, and the least prime for Pell index 8

Let `a = (x, y)` be an integer solution of the Pell equation `x ^ 2 - d * y ^ 2 = 1` with `x > 1`
and `y > 0`, and write `a ^ n = (X_n, Y_n)` for its powers in the group of solutions
(`Pell.Solution₁ d` of Mathlib), so that `X_n + Y_n √d = (x + y √d) ^ n`.

* `PellExponent.smooth_index_le`: if every prime factor of `Y_n` is at most `P`, then
  `n ≤ max 3 ((P + 1) / 2)`. This is the bound of D. H. Lehmer, "On a problem of Størmer",
  Illinois J. Math. 8 (1964), 57-79 (Lemma 5, used as the condition `n ≤ M` of Theorem 1). In his
  form of Størmer's method, with one Pell equation for each squarefree `D`, only the first
  `max 3 ((P + 1) / 2)` powers of the fundamental solution can give consecutive `P`-smooth numbers.

For an integer `k ≥ 1`, the number `2 * k + 1` is the first coordinate of a solution of
`x ^ 2 - D * y ^ 2 = 1` for exactly one squarefree `D` (the squarefree part of `4 * k * (k + 1)`),
and that solution is the `n`-th power of the fundamental solution for exactly one `n ≥ 1`, the
*Pell index* of `k` (`PellExponent.HasIndex k n`). It is the exponent at which the pair
`k`, `k + 1` appears in Lehmer's form of Størmer's method.

* `PellExponent.least_prime_index_eight`: among the `k ≥ 1` of Pell index 8, the least value of
  the largest prime factor of `k * (k + 1)` is 97. It is attained at `k = 9408`
  (`9408 = 2^6 * 3 * 7^2`, `9409 = 97^2`, `2 * 9408 + 1 = 18817` is the first coordinate of
  `(2 + √3) ^ 8`), and no `k` of index 8 has `k * (k + 1)` free of prime factors `≥ 97`.

This file is `Challenge.lean` with the proofs filled in, from the modules `PellIndex.SmoothBound`
(`PellIndex.pell_smooth_index_le`) and `PellIndex.Index8` (`PellIndex.Index8.index8_lower_bound`,
with the pair `k = 9408` from `PellIndex.UpperBounds`). Those modules define the index with the
squarefree part of `(2 * k + 1) ^ 2 - 1` (`PellIndex.pellIndex`); `hasIndex_iff_pellIndex` below
shows that the two definitions agree for `k ≥ 1`. It is the only declaration of this file that is
not in `Challenge.lean`.
-/

@[expose] public section

namespace PellExponent

/-- **Lehmer's bound.** Let `a = (x, y)` be a solution of `x ^ 2 - d * y ^ 2 = 1` with `x > 1` and
`y > 0`. If every prime factor of the second coordinate of `a ^ n` is at most `P`, then
`n ≤ max 3 ((P + 1) / 2)` (the division is that of natural numbers). -/
theorem smooth_index_le {d : ℤ} (a : Pell.Solution₁ d) (hx : 1 < a.x) (hy : 0 < a.y) (n P : ℕ)
    (hsm : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (a ^ n).y → p ≤ P) : n ≤ max 3 ((P + 1) / 2) := by
  exact PellIndex.pell_smooth_index_le a hx hy n P hsm

/-- `k` has Pell index `n`: for some squarefree `D`, the number `2 * k + 1` is the first
coordinate of the `n`-th power of the fundamental solution of `x ^ 2 - D * y ^ 2 = 1`
(`Pell.IsFundamental`: the solution with `x > 1`, `y > 0` and least `x`). For `k ≥ 1` such a `D`
is the squarefree part of `(2 * k + 1) ^ 2 - 1 = 4 * k * (k + 1)`, and `n` exists and is
unique. -/
def HasIndex (k n : ℕ) : Prop :=
  ∃ D : ℕ, Squarefree D ∧ ∃ a : Pell.Solution₁ (D : ℤ),
    Pell.IsFundamental a ∧ (a ^ n).x = 2 * k + 1

/-- For `k ≥ 1`, `HasIndex k n` holds exactly when `n` is the index `PellIndex.pellIndex k` of the
proof modules. -/
theorem hasIndex_iff_pellIndex {k n : ℕ} (hk : 1 ≤ k) :
    HasIndex k n ↔ PellIndex.pellIndex k = n := by
  constructor
  · rintro ⟨D, hD, a, ha, hx⟩
    have hn : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      rw [pow_zero, Pell.Solution₁.x_one] at hx
      omega
    exact PellIndex.pellIndex_eq_of_fundamental hk hn hD a ha hx
  · intro h
    obtain ⟨a, ha, hx, -⟩ := (PellIndex.pellIndex_eq_iff hk).1 h
    exact ⟨PellIndex.pellD k, PellIndex.squarefree_sqfreePart _, a, ha, hx⟩

/-- **The least prime for Pell index 8 is 97.** The set of values of the largest prime factor of
`k * (k + 1)`, over the integers `k ≥ 1` of Pell index 8, has least element 97. -/
theorem least_prime_index_eight :
    IsLeast {p : ℕ | ∃ k : ℕ, 1 ≤ k ∧ HasIndex k 8 ∧ Nat.maxPrimeFac (k * (k + 1)) = p} 97 := by
  refine ⟨⟨9408, by norm_num, (hasIndex_iff_pellIndex (by norm_num)).2 PellIndex.pellIndex_9408,
    PellIndex.maxPrimeFac_9408⟩, ?_⟩
  rintro p ⟨k, hk, hi, rfl⟩
  exact PellIndex.Index8.index8_lower_bound k hk ((hasIndex_iff_pellIndex hk).1 hi)

end PellExponent
