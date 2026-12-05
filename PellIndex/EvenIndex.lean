module

public import PellIndex.Factorizations
public import PellIndex.SmoothBound
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

/-!
# Indices divisible by four: reduction to auxiliary Pell equations

Let `k` have index `n = 4m` and suppose every prime factor of `k(k+1)` is `< B`.  With
`2k+1 = T_n(u)`, `s = T_m(u)` and `v = T_{2m}(u) = 2s² − 1`, the pair is `(v² − 1, v²)`, and
`(v, v+1) = (v, 2s²)` is again a pair of consecutive integers with all prime factors `< B`.
If the primes `q < B` that can divide a value `T_{2m}(u)` all lie in a list `Q`, the squarefree
part of `4v(v+1)` is `2M` with `M ∣ ∏ Q`, and `2v+1` is the first coordinate of a solution of
`x² − 2M y² = 1` whose second coordinate has all prime factors `< B`.

* `even_index_reduction` : the statement above.
* `AuxCheck Q B N j` : the finite statement checked by the programs for the equations
  `x² − 2M y² = 1`, `M ∣ ∏ Q`.
* `no_pair_of_auxCheck` : `AuxCheck` with `N ≥ max 3 ((P+1)/2)`, `P` the largest prime below `B`,
  excludes every pair of index `4m` with all prime factors `< B`.
-/

namespace PellIndex

open Pell

/-- A squarefree number all of whose prime factors lie in `Q` divides `∏ Q`. -/
theorem dvd_prod_of_squarefree {M : ℕ} {Q : List ℕ} (hM : Squarefree M)
    (h : ∀ p : ℕ, p.Prime → p ∣ M → p ∈ Q) : M ∣ Q.prod := by
  rw [← Nat.prod_primeFactors_of_squarefree hM]
  refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp => ?_
  exact List.dvd_prod (h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))

/-- The candidate conditions of the programs: `v > 1`, every prime factor of `v` lies in `Q`,
`v + 1` is twice a square, and every prime factor of `v + 1` is `< B`. -/
def IsCandidate (Q : List ℕ) (B v : ℕ) : Prop :=
  1 < v ∧ (∀ p : ℕ, p.Prime → p ∣ v → p ∈ Q) ∧ (∃ w : ℕ, v + 1 = 2 * w ^ 2) ∧
    ∀ p : ℕ, p.Prime → p ∣ v + 1 → p < B

/-- Reduction of a pair of index `4m` with all prime factors `< B` to an auxiliary Pell equation
`x² − 2M y² = 1`, `M ∣ ∏ Q`. -/
theorem even_index_reduction (m : ℕ) (B : ℕ) (Q : List ℕ)
    (hQ : ∀ q : ℕ, q.Prime → q < B → ∀ u : ℤ, (q : ℤ) ∣ cheb (2 * m) u → q ∈ Q)
    (k : ℕ) (hk : 1 ≤ k) (hidx : pellIndex k = 4 * m)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ k * (k + 1) → p < B) :
    ∃ (u : ℤ) (v M : ℕ) (c : Solution₁ ((2 * M : ℕ) : ℤ)), 2 ≤ u ∧ cheb (2 * m) u = v ∧
      M ∣ Q.prod ∧ c.x = 2 * v + 1 ∧ 0 < c.y ∧ (∀ p : ℕ, p.Prime → (p : ℤ) ∣ c.y → p < B) ∧
      IsCandidate Q B v := by
  obtain ⟨-, D, a, -, ha, hx⟩ := exists_fundamental_of_pellIndex hk hidx
  have hu : 2 ≤ a.x := ha.1
  have hs0 : 0 < cheb m a.x := by rw [← pow_x_eq_cheb]; exact Solution₁.x_pow_pos ha.x_pos _
  have hv0 : 0 < cheb (2 * m) a.x := by
    rw [← pow_x_eq_cheb]; exact Solution₁.x_pow_pos ha.x_pos _
  obtain ⟨h1, h2⟩ := cheb_four_mul m a.x
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le hv0.le
  obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le hs0.le
  rw [hv] at h1 h2
  rw [hw] at h1
  rw [h2] at hx
  -- `v² = k + 1` and `v + 1 = 2w²`
  have hvk : v ^ 2 = k + 1 := by
    have : (v : ℤ) ^ 2 = k + 1 := by linarith
    exact_mod_cast this
  have hvw : v + 1 = 2 * w ^ 2 := by
    have : (v : ℤ) + 1 = 2 * (w : ℤ) ^ 2 := by linarith
    exact_mod_cast this
  have hv1 : 1 < v := by
    by_contra h
    have : v ≤ 1 := not_lt.1 h
    have : v ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left this 2
    omega
  have hkv : k = (v - 1) * (v + 1) := by
    have h3 : (v - 1) * (v + 1) + 1 = v ^ 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, v = j + 1 := ⟨v - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    omega
  -- prime factors of `v` and `v + 1`
  have hpv : ∀ p : ℕ, p.Prime → p ∣ v → p < B := fun p hp hpv =>
    hsm p hp (Dvd.dvd.mul_left (by rw [← hvk]; exact dvd_pow hpv two_ne_zero) _)
  have hpv1 : ∀ p : ℕ, p.Prime → p ∣ v + 1 → p < B := fun p hp hpv =>
    hsm p hp (Dvd.dvd.mul_right (by rw [hkv]; exact Dvd.dvd.mul_left hpv _) _)
  have hpQ : ∀ p : ℕ, p.Prime → p ∣ v → p ∈ Q := fun p hp hpv' =>
    hQ p hp (hpv p hp hpv') a.x (by rw [hv]; exact_mod_cast hpv')
  -- the squarefree part of `v`
  have hv0' : v ≠ 0 := by omega
  obtain ⟨hMsq, t, ht⟩ := (sqfreePart_eq_iff (d := sqfreePart v) hv0').1 rfl
  set M := sqfreePart v with hM
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
    exact hv0' ht
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hvw
  have hMQ : M ∣ Q.prod := dvd_prod_of_squarefree hMsq fun p hp hpM =>
    hpQ p hp (hpM.trans ⟨t ^ 2, ht⟩)
  have hprop : (2 * (v : ℤ) + 1) ^ 2 - ((2 * M : ℕ) : ℤ) * (2 * (w : ℤ) * t) ^ 2 = 1 := by
    have e1 : (v : ℤ) = M * (t : ℤ) ^ 2 := by exact_mod_cast ht
    have e2 : (v : ℤ) + 1 = 2 * (w : ℤ) ^ 2 := by exact_mod_cast hvw
    push_cast
    linear_combination (4 * (v : ℤ)) * e2 + (8 * (w : ℤ) ^ 2) * e1
  refine ⟨a.x, v, M, Solution₁.mk (2 * v + 1) (2 * w * t) hprop, hu, hv, hMQ, by simp, ?_, ?_,
    hv1, hpQ, ⟨w, hvw⟩, hpv1⟩
  · simp only [Solution₁.y_mk]
    have : 0 < w * t := Nat.mul_pos (Nat.pos_of_ne_zero hw0) (Nat.pos_of_ne_zero ht0)
    have : (0 : ℤ) < (w : ℤ) * t := by exact_mod_cast this
    linarith
  · intro p hp hpy
    simp only [Solution₁.y_mk] at hpy
    have hpy' : p ∣ 2 * w * t := by exact_mod_cast hpy
    rcases (Nat.Prime.dvd_mul hp).1 hpy' with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · exact hpv1 p hp (h.trans ⟨w ^ 2, hvw⟩)
      · exact hpv1 p hp (by rw [hvw]; exact Dvd.dvd.mul_left (dvd_pow h two_ne_zero) _)
    · exact hpv p hp (by rw [ht]; exact Dvd.dvd.mul_left (dvd_pow h two_ne_zero) _)

/-- The finite statement checked for the auxiliary equations `x² − 2M y² = 1`, `M ∣ ∏ Q`:
either the least positive solution has a second coordinate with a prime factor `≥ B`, or no
solution of exponent `1 ≤ i ≤ N` gives a candidate `v` of the form `T_j(u)`, `u ≥ 2`. -/
def AuxCheck (Q : List ℕ) (B N j : ℕ) : Prop :=
  ∀ M : ℕ, M ∣ Q.prod → ∀ a : Solution₁ ((2 * M : ℕ) : ℤ), IsFundamental a →
    (∃ p : ℕ, p.Prime ∧ B ≤ p ∧ (p : ℤ) ∣ a.y) ∨
    ∀ i ∈ Finset.Icc 1 N, ∀ v : ℕ, (a ^ i).x = 2 * v + 1 → IsCandidate Q B v →
      ∀ u : ℤ, 2 ≤ u → cheb j u ≠ v

/-- If the auxiliary check holds up to an exponent `N ≥ max 3 ((P+1)/2)`, where every prime below
`B` is at most `P`, then no pair of index `4m` has all prime factors `< B`. -/
theorem no_pair_of_auxCheck (m B P N : ℕ) (Q : List ℕ)
    (hQ : ∀ q : ℕ, q.Prime → q < B → ∀ u : ℤ, (q : ℤ) ∣ cheb (2 * m) u → q ∈ Q)
    (hP : ∀ p : ℕ, p.Prime → p < B → p ≤ P) (hN : max 3 ((P + 1) / 2) ≤ N)
    (hcheck : AuxCheck Q B N (2 * m))
    (k : ℕ) (hk : 1 ≤ k) (hidx : pellIndex k = 4 * m) :
    ¬ ∀ p : ℕ, p.Prime → p ∣ k * (k + 1) → p < B := by
  intro hsm
  obtain ⟨u, v, M, c, hu, hv, hMQ, hcx, hcy, hcsm, hcand⟩ :=
    even_index_reduction m B Q hQ k hk hidx hsm
  have hcx1 : 1 < c.x := by rw [hcx]; have := hcand.1; omega
  have hd0 : (0 : ℤ) < ((2 * M : ℕ) : ℤ) := Solution₁.d_pos_of_one_lt_x hcx1
  obtain ⟨a, ha⟩ := IsFundamental.exists_of_not_isSquare hd0
    (Solution₁.d_nonsquare_of_one_lt_x hcx1)
  obtain ⟨i, hi⟩ := ha.eq_pow_of_nonneg (by omega) hcy.le
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hi
    rw [hi] at hcx1
    simp at hcx1
  have hile : i ≤ max 3 ((P + 1) / 2) := by
    refine pell_smooth_index_le a ha.1 ha.2.1 i P fun p hp hpy => hP p hp (hcsm p hp ?_)
    rwa [hi]
  rcases hcheck M hMQ a ha with ⟨p, hp, hBp, hpa⟩ | hsmall
  · have h1 : (p : ℤ) ∣ c.y := by
      rw [hi]
      exact hpa.trans (by simpa using y_dvd_y_of_dvd a (one_dvd i))
    exact absurd (hcsm p hp h1) (by omega)
  · exact hsmall i (Finset.mem_Icc.2 ⟨by omega, hile.trans hN⟩) v (by rw [← hi, hcx]) hcand u hu hv

end PellIndex
