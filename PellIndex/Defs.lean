module

public import Mathlib.NumberTheory.Pell
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic

@[expose] public section

/-!
# Pell index of a pair of consecutive integers

For `k ≥ 1` put `X = 2k+1`, let `D` be the squarefree part of `X² − 1` and write
`X² − 1 = D·Y²`.  Then `X + Y√D = (u + w√D)^n` for a unique `n ≥ 1`, where `(u, w)` is the
least positive solution of `u² − D·w² = 1`.  This `n` is the Pell index of `k`, and `a n` is
the least value of the largest prime factor of `k(k+1)` over all `k` of index `n`.

Main statements:

* `sqfreePart_eq_iff` : characterisation of the squarefree part.
* `existsUnique_hasIndex` : the index exists and is unique.
* `pow_x_eq_cheb` : `(a^n).x = T_n(a.x)` for a Pell solution `a`.
* `cheb_comp` : `T_i(T_j(u)) = T_{ij}(u)`.
* `pellIndex_eq_of_fundamental` : `X = T_n(u)` with `(u,w)` fundamental for a squarefree `D`
  gives index exactly `n`.
* `dvd_pellIndex_of_cheb` : if `2k+1 = T_n(u)` for an integer `u ≥ 2`, then `n` divides the
  index of `k`.
* `exists_fundamental_of_pellIndex` : an index-`n` pair has `2k+1 = T_n(u)` with `u` the first
  coordinate of a fundamental solution for a squarefree `D`.
* `a_eq_of_isLeast` : how values of `a` are established.
-/

namespace PellIndex

open Polynomial Pell

/-! ### Squarefree part -/

/-- The positive squarefree part of `m` (and `0` for `m = 0`). -/
noncomputable def sqfreePart (m : ℕ) : ℕ :=
  (exists_sq_mul_squarefree m).choose_spec.choose

theorem sqfreePart_spec (m : ℕ) : ∃ e : ℕ, e ^ 2 * sqfreePart m = m ∧ Squarefree (sqfreePart m) :=
  ⟨_, (exists_sq_mul_squarefree m).choose_spec.choose_spec⟩

theorem squarefree_sqfreePart (m : ℕ) : Squarefree (sqfreePart m) :=
  (sqfreePart_spec m).choose_spec.2

/-- Two squarefree numbers that differ by square factors are equal. -/
theorem squarefree_unique {d d' y y' : ℕ} (hd : Squarefree d) (hd' : Squarefree d')
    (hy : y ≠ 0) (hy' : y' ≠ 0) (h : d * y ^ 2 = d' * y' ^ 2) : d = d' := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hd0' : d' ≠ 0 := hd'.ne_zero
  refine Nat.eq_of_factorization_eq hd0 hd0' fun p => ?_
  have h1 := (Nat.squarefree_iff_factorization_le_one hd0).1 hd p
  have h2 := (Nat.squarefree_iff_factorization_le_one hd0').1 hd' p
  have h3 := congrArg (fun m => m.factorization p) h
  simp only [Nat.factorization_mul hd0 (pow_ne_zero 2 hy),
    Nat.factorization_mul hd0' (pow_ne_zero 2 hy'), Nat.factorization_pow,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3
  omega

theorem sqfreePart_eq_iff {m d : ℕ} (hm : m ≠ 0) :
    sqfreePart m = d ↔ Squarefree d ∧ ∃ y : ℕ, m = d * y ^ 2 := by
  obtain ⟨e, he, hs⟩ := sqfreePart_spec m
  have he0 : e ≠ 0 := by rintro rfl; simp at he; exact hm he.symm
  constructor
  · rintro rfl
    exact ⟨hs, e, by rw [mul_comm]; exact he.symm⟩
  · rintro ⟨hd, y, hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy; exact hm hy
    exact squarefree_unique hs hd he0 hy0 (by rw [← hy, mul_comm]; exact he)

/-! ### Chebyshev polynomials and powers of Pell solutions -/

/-- The Chebyshev polynomial `T_n` evaluated at an integer. -/
noncomputable def cheb (n : ℕ) (u : ℤ) : ℤ := (Chebyshev.T ℤ n).eval u

@[simp] theorem cheb_zero (u : ℤ) : cheb 0 u = 1 := by simp [cheb]

@[simp] theorem cheb_one (u : ℤ) : cheb 1 u = u := by simp [cheb]

theorem cheb_add_two (n : ℕ) (u : ℤ) : cheb (n + 2) u = 2 * u * cheb (n + 1) u - cheb n u := by
  simp [cheb, Chebyshev.T_add_two]

/-- `T_i(T_j(u)) = T_{ij}(u)`. -/
theorem cheb_comp (i j : ℕ) (u : ℤ) : cheb i (cheb j u) = cheb (i * j) u := by
  simp [cheb, Chebyshev.T_mul, eval_comp]

variable {d : ℤ}

theorem pow_add_two_x (a : Solution₁ d) (n : ℕ) :
    (a ^ (n + 2)).x = 2 * a.x * (a ^ (n + 1)).x - (a ^ n).x := by
  have h := a.prop
  simp only [pow_succ, Solution₁.x_mul, Solution₁.y_mul]
  linear_combination (-(a ^ n).x) * h

theorem pow_add_two_y (a : Solution₁ d) (n : ℕ) :
    (a ^ (n + 2)).y = 2 * a.x * (a ^ (n + 1)).y - (a ^ n).y := by
  have h := a.prop
  simp only [pow_succ, Solution₁.x_mul, Solution₁.y_mul]
  linear_combination (-(a ^ n).y) * h

/-- The first coordinate of the `n`-th power of a Pell solution is `T_n` of its first
coordinate. -/
theorem pow_x_eq_cheb (a : Solution₁ d) (n : ℕ) : (a ^ n).x = cheb n a.x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 => rw [pow_add_two_x, cheb_add_two, h0, h1]

/-! ### The index -/

/-- `D`, the squarefree part of `(2k+1)² − 1`. -/
noncomputable def pellD (k : ℕ) : ℕ := sqfreePart ((2 * k + 1) ^ 2 - 1)

/-- `k` has index `n`: `2k+1` is the first coordinate of the `n`-th power of the fundamental
solution of `x² − D y² = 1`, `D = pellD k` (the second coordinate is then positive). -/
def HasIndex (k n : ℕ) : Prop :=
  ∃ a : Solution₁ (pellD k : ℤ), IsFundamental a ∧ (a ^ n).x = 2 * k + 1 ∧ 0 < (a ^ n).y

theorem sq_sub_one_ne_zero {k : ℕ} (hk : 1 ≤ k) : (2 * k + 1) ^ 2 - 1 ≠ 0 := by
  have : 1 < (2 * k + 1) ^ 2 := by nlinarith
  omega

theorem pellD_eq_iff {k D : ℕ} (hk : 1 ≤ k) :
    pellD k = D ↔ Squarefree D ∧ ∃ y : ℕ, (2 * k + 1) ^ 2 - 1 = D * y ^ 2 :=
  sqfreePart_eq_iff (sq_sub_one_ne_zero hk)

/-- If `2k+1` is the first coordinate of a solution for a squarefree `D`, then `D = pellD k`. -/
theorem pellD_eq_of_solution {k D : ℕ} (hk : 1 ≤ k) (hD : Squarefree D) (b : Solution₁ (D : ℤ))
    (hb : b.x = 2 * k + 1) : pellD k = D := by
  rw [pellD_eq_iff hk]
  refine ⟨hD, b.y.natAbs, ?_⟩
  have h := b.prop
  rw [hb] at h
  have h1 : (1 : ℕ) ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  zify [h1]
  rw [sq_abs]
  linarith

theorem one_lt_pellD {k : ℕ} (hk : 1 ≤ k) : 1 < pellD k := by
  obtain ⟨e, he, hs⟩ := sqfreePart_spec ((2 * k + 1) ^ 2 - 1)
  change e ^ 2 * pellD k = _ at he
  have h0 : pellD k ≠ 0 := hs.ne_zero
  by_contra hlt
  have h1 : pellD k = 1 := by change ¬ 1 < pellD k at hlt; omega
  rw [h1, mul_one] at he
  -- `e² = (2k+1)² − 1` is impossible
  have h2 : e ^ 2 + 1 = (2 * k + 1) ^ 2 := by
    have : (1 : ℕ) ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have h3 : e < 2 * k + 1 := by
    by_contra h
    have := Nat.pow_le_pow_left (not_lt.1 h) 2
    omega
  have h4 : e ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

theorem not_isSquare_pellD {k : ℕ} (hk : 1 ≤ k) : ¬ IsSquare ((pellD k : ℕ) : ℤ) := by
  have h1 := one_lt_pellD hk
  have hs := squarefree_sqfreePart ((2 * k + 1) ^ 2 - 1)
  change Squarefree (pellD k) at hs
  rw [Int.isSquare_natCast_iff]
  rintro ⟨r, hr⟩
  have : IsUnit r := hs r ⟨1, by rw [hr]; ring⟩
  rw [Nat.isUnit_iff] at this
  subst this
  omega

/-- The solution `(2k+1, Y)` of `x² − D y² = 1` with `D = pellD k` and `Y > 0`. -/
theorem exists_solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ b : Solution₁ (pellD k : ℤ), b.x = 2 * k + 1 ∧ 0 < b.y := by
  obtain ⟨hs, y, hy⟩ := (pellD_eq_iff (D := pellD k) hk).1 rfl
  have h1 : (1 : ℕ) ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact sq_sub_one_ne_zero hk (by simpa using hy)
  have hy' : ((2 * k + 1 : ℕ) : ℤ) ^ 2 - 1 = (pellD k : ℤ) * (y : ℤ) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hy
    push_cast [h1] at this ⊢
    linarith
  refine ⟨Solution₁.mk (2 * k + 1) y (by push_cast at hy'; linarith), by simp, ?_⟩
  simp only [Solution₁.y_mk]
  exact_mod_cast Nat.pos_of_ne_zero hy0

theorem existsUnique_hasIndex {k : ℕ} (hk : 1 ≤ k) : ∃! n, HasIndex k n := by
  obtain ⟨b, hbx, hby⟩ := exists_solution k hk
  have hd0 : (0 : ℤ) < pellD k := by exact_mod_cast (one_lt_pellD hk).le.trans_lt' zero_lt_one
  obtain ⟨a, ha⟩ := IsFundamental.exists_of_not_isSquare hd0 (not_isSquare_pellD hk)
  obtain ⟨n, hn⟩ := ha.eq_pow_of_nonneg (by rw [hbx]; positivity) hby.le
  refine ⟨n, ⟨a, ha, by rw [← hn, hbx], by rw [← hn]; exact hby⟩, ?_⟩
  rintro m ⟨a', ha', hx, hy⟩
  obtain rfl := ha'.subsingleton ha
  have h1 : a' ^ m = a' ^ n := Solution₁.ext (by rw [hx, ← hn, hbx]) (by
    have e1 := (a' ^ m).prop
    have e2 := (a' ^ n).prop
    have hxx : (a' ^ m).x = (a' ^ n).x := by rw [hx, ← hn, hbx]
    rw [hxx] at e1
    have hyn : 0 < (a' ^ n).y := by rw [← hn]; exact hby
    have : (a' ^ m).y ^ 2 = (a' ^ n).y ^ 2 := by
      have : (pellD k : ℤ) * ((a' ^ m).y ^ 2 - (a' ^ n).y ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · omega
      · linarith
    nlinarith [sq_nonneg ((a' ^ m).y - (a' ^ n).y), sq_nonneg ((a' ^ m).y + (a' ^ n).y)])
  have h2 : a' ^ ((m : ℤ) - n) = 1 := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, h1, mul_inv_cancel]
  have := (ha'.zpow_eq_one_iff _).1 h2
  omega

open Classical in
/-- The Pell index of `k` (and `0` for `k = 0`). -/
noncomputable def pellIndex (k : ℕ) : ℕ := if h : ∃ n, HasIndex k n then h.choose else 0

theorem pellIndex_eq_iff {k n : ℕ} (hk : 1 ≤ k) : pellIndex k = n ↔ HasIndex k n := by
  have hex : ∃ n, HasIndex k n := (existsUnique_hasIndex hk).exists
  have hspec : HasIndex k (pellIndex k) := by
    unfold pellIndex
    split
    · next h => exact h.choose_spec
    · next h => exact absurd hex h
  constructor
  · rintro rfl; exact hspec
  · intro h; exact (existsUnique_hasIndex hk).unique hspec h

theorem pellIndex_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ pellIndex k := by
  obtain ⟨a, -, hx, -⟩ := (pellIndex_eq_iff hk).1 rfl
  by_contra h
  have h0 : pellIndex k = 0 := by omega
  rw [h0] at hx
  simp at hx
  omega

/-- If `2k+1 = (a^n).x` for a fundamental solution `a` of `x² − D y² = 1` with `D` squarefree
and `n ≥ 1`, then `k` has index exactly `n`. -/
theorem pellIndex_eq_of_fundamental {k n D : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hD : Squarefree D)
    (a : Solution₁ (D : ℤ)) (ha : IsFundamental a) (hx : (a ^ n).x = 2 * k + 1) :
    pellIndex k = n := by
  have hDk : pellD k = D := pellD_eq_of_solution hk hD (a ^ n) hx
  subst hDk
  rw [pellIndex_eq_iff hk]
  refine ⟨a, ha, hx, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Solution₁.y_pow_succ_pos ha.x_pos ha.2.1 m

/-- The same with `2k+1 = T_n(u)`. -/
theorem pellIndex_eq_of_cheb {k n D : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hD : Squarefree D)
    (a : Solution₁ (D : ℤ)) (ha : IsFundamental a) (hx : cheb n a.x = 2 * k + 1) :
    pellIndex k = n :=
  pellIndex_eq_of_fundamental hk hn hD a ha (by rw [pow_x_eq_cheb, hx])

/-- An index-`n` pair has `2k+1 = T_n(u)`, where `u` is the first coordinate of the fundamental
solution for the squarefree `D = pellD k`. -/
theorem exists_fundamental_of_pellIndex {k n : ℕ} (hk : 1 ≤ k) (h : pellIndex k = n) :
    1 ≤ n ∧ ∃ (D : ℕ) (a : Solution₁ (D : ℤ)), Squarefree D ∧ IsFundamental a ∧
      cheb n a.x = 2 * k + 1 := by
  refine ⟨h ▸ pellIndex_pos hk, pellD k, ?_⟩
  obtain ⟨a, ha, hx, -⟩ := (pellIndex_eq_iff hk).1 h
  exact ⟨a, squarefree_sqfreePart _, ha, by rw [← pow_x_eq_cheb, hx]⟩

/-- A solution with first coordinate `u ≥ 2`, for the squarefree part of `u² − 1`. -/
theorem exists_solution_of_two_le (u : ℤ) (hu : 2 ≤ u) :
    ∃ (D : ℕ) (b : Solution₁ (D : ℤ)), Squarefree D ∧ b.x = u ∧ 0 < b.y := by
  lift u to ℕ using by omega
  have hu' : 2 ≤ u := by exact_mod_cast hu
  have hne : u ^ 2 - 1 ≠ 0 := by
    have : 1 < u ^ 2 := by nlinarith
    omega
  obtain ⟨hs, y, hy⟩ := (sqfreePart_eq_iff (d := sqfreePart (u ^ 2 - 1)) hne).1 rfl
  have h1 : (1 : ℕ) ≤ u ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hy)
  have hy' : ((u : ℕ) : ℤ) ^ 2 - 1 = (sqfreePart (u ^ 2 - 1) : ℤ) * (y : ℤ) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hy
    push_cast [h1] at this ⊢
    linarith
  refine ⟨_, Solution₁.mk u y (by linarith), hs, by simp, ?_⟩
  simp only [Solution₁.y_mk]
  exact_mod_cast Nat.pos_of_ne_zero hy0

/-- If `2k+1 = T_n(u)` for an integer `u ≥ 2` and `n ≥ 1`, then `n` divides the index of `k`.
Thus the index is the largest `n` for which `2k+1` is a value `T_n(u)`, `u ≥ 2`; a value
`T_i(u)` with `u = T_j(u')`, `j ≥ 2`, has index a multiple of `i·j`, not `i`. -/
theorem dvd_pellIndex_of_cheb {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (u : ℤ) (hu : 2 ≤ u)
    (h : cheb n u = 2 * k + 1) : n ∣ pellIndex k := by
  obtain ⟨D, b, hD, hbx, hby⟩ := exists_solution_of_two_le u hu
  have hd0 : (0 : ℤ) < D := Solution₁.d_pos_of_one_lt_x (a := b) (by omega)
  obtain ⟨a, ha⟩ := IsFundamental.exists_of_not_isSquare hd0
    (Solution₁.d_nonsquare_of_one_lt_x (a := b) (by omega))
  obtain ⟨j, hj⟩ := ha.eq_pow_of_nonneg (by omega) hby.le
  have hx : (a ^ (j * n)).x = 2 * k + 1 := by
    rw [pow_mul, ← hj, pow_x_eq_cheb, hbx, h]
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    rw [hj] at hbx
    simp at hbx
    omega
  have := pellIndex_eq_of_fundamental hk (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hj0 (by omega)))
    hD a ha hx
  rw [this]
  exact Dvd.intro_left j rfl

/-! ### The sequence `a(n)` -/

/-- Values of the largest prime factor of `k(k+1)` over pairs of index `n`. -/
def valueSet (n : ℕ) : Set ℕ :=
  {p | ∃ k : ℕ, 1 ≤ k ∧ pellIndex k = n ∧ Nat.maxPrimeFac (k * (k + 1)) = p}

/-- `a(n)`: the least value of the largest prime factor of `k(k+1)` over pairs of index `n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf (valueSet n)

theorem a_eq_of_isLeast {n v : ℕ} (h : IsLeast (valueSet n) v) : a n = v :=
  h.csInf_eq

/-- `a(n) = v` follows from an attaining pair and a lower bound for all pairs of index `n`. -/
theorem a_eq {n v : ℕ} (k : ℕ) (hk : 1 ≤ k) (hidx : pellIndex k = n)
    (hval : Nat.maxPrimeFac (k * (k + 1)) = v)
    (hlow : ∀ k' : ℕ, 1 ≤ k' → pellIndex k' = n → v ≤ Nat.maxPrimeFac (k' * (k' + 1))) :
    a n = v :=
  a_eq_of_isLeast ⟨⟨k, hk, hidx, hval⟩, by rintro p ⟨k', hk', hi, rfl⟩; exact hlow k' hk' hi⟩

/-- The largest prime factor of `m ≥ 2` is below `B` iff every prime factor is. -/
theorem maxPrimeFac_lt_iff {m B : ℕ} (hm : 1 < m) :
    Nat.maxPrimeFac m < B ↔ ∀ p : ℕ, p.Prime → p ∣ m → p < B := by
  constructor
  · intro h p hp hpm
    exact (Nat.le_maxPrimeFac (by omega) hp hpm).trans_lt h
  · intro h
    exact h _ (Nat.prime_maxPrimeFac_of_one_lt hm) Nat.maxPrimeFac_dvd

end PellIndex
