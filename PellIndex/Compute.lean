module

public import PellIndex.Factorizations

@[expose] public section

/-!
# Kernel-checkable computations with Chebyshev values and Pell solutions

* `chebN n w` : a computable version of `T_n(w)` on natural numbers (`chebN_eq`).
* `cheb_mono`, `two_pow_le_cheb`, `cheb_ne_of_between` : `T_n` is monotone on `[1, ∞)`,
  `T_n(w) ≥ 2^n` for `w ≥ 2`, and a value strictly between `T_j(w)` and `T_j(w+1)` is not a
  value of `T_j` at an integer `≥ 1`.
* `isFundamental_of_fundCheck` : a solution `(x, y)` with `x > 1`, `y > 0` is fundamental if `x`
  is not `T_j(u)` for any `j ≥ 2`, `u ≥ 2`; the certificate lists, for each `2 ≤ j < N` with
  `x < 2^N`, a `w` with `T_j(w) < x < T_j(w+1)`.
* `mem_of_rootCheck` : primes `q < B` dividing a value of an integer polynomial lie in a list
  `Q`, by exhaustion over residues.
-/

namespace PellIndex

open Pell

/-! ### A computable `T_n` -/

/-- The pair `(T_n(w), T_{n+1}(w))`. -/
def chebPair : ℕ → ℕ → ℕ × ℕ
  | 0, w => (1, w)
  | n + 1, w => ((chebPair n w).2, 2 * w * (chebPair n w).2 - (chebPair n w).1)

/-- `T_n(w)` for natural `w`. -/
def chebN (n w : ℕ) : ℕ := (chebPair n w).1

theorem cheb_pos_le (n : ℕ) (w : ℤ) (hw : 1 ≤ w) : 0 < cheb n w ∧ cheb n w ≤ cheb (n + 1) w := by
  induction n with
  | zero => simp only [cheb_zero, zero_add, cheb_one]; omega
  | succ n ih =>
    refine ⟨lt_of_lt_of_le ih.1 ih.2, ?_⟩
    rw [cheb_add_two]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ w - 1) (by linarith : (0 : ℤ) ≤ cheb (n + 1) w)]

theorem chebPair_eq (n w : ℕ) (hw : 1 ≤ w) :
    ((chebPair n w).1 : ℤ) = cheb n w ∧ ((chebPair n w).2 : ℤ) = cheb (n + 1) w := by
  induction n with
  | zero => simp [chebPair]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hw' : (1 : ℤ) ≤ w := by exact_mod_cast hw
    obtain ⟨hpos, hle⟩ := cheb_pos_le n w hw'
    obtain ⟨hpos', -⟩ := cheb_pos_le (n + 1) w hw'
    refine ⟨by simp only [chebPair]; exact h2, ?_⟩
    simp only [chebPair]
    have hsub : (chebPair n w).1 ≤ 2 * w * (chebPair n w).2 := by
      have : ((chebPair n w).1 : ℤ) ≤ 2 * w * (chebPair n w).2 := by
        rw [h1, h2]; nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub hsub, cheb_add_two]
    push_cast
    rw [h1, h2]

theorem chebN_eq (n w : ℕ) (hw : 1 ≤ w) : (chebN n w : ℤ) = cheb n w :=
  (chebPair_eq n w hw).1

/-! ### Monotonicity -/

theorem cheb_diff_mono (n : ℕ) {w w' : ℤ} (hw : 1 ≤ w) (hww : w ≤ w') :
    0 ≤ cheb n w' - cheb n w ∧ cheb n w' - cheb n w ≤ cheb (n + 1) w' - cheb (n + 1) w := by
  induction n with
  | zero => simp only [cheb_zero, zero_add, cheb_one]; omega
  | succ n ih =>
    refine ⟨le_trans ih.1 ih.2, ?_⟩
    rw [cheb_add_two, cheb_add_two]
    have h1 := (cheb_pos_le (n + 1) w hw).1
    have h2 : 0 ≤ cheb (n + 1) w' - cheb (n + 1) w := le_trans ih.1 ih.2
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ w' - 1) h2,
      mul_nonneg (by linarith : (0 : ℤ) ≤ w' - w) h1.le]

/-- `T_n` is monotone on integers `≥ 1`. -/
theorem cheb_mono (n : ℕ) {w w' : ℤ} (hw : 1 ≤ w) (hww : w ≤ w') : cheb n w ≤ cheb n w' := by
  have := (cheb_diff_mono n hw hww).1
  linarith

/-- `T_n(w) ≥ 2^n` for `w ≥ 2`. -/
theorem two_pow_le_cheb (n : ℕ) {w : ℤ} (hw : 2 ≤ w) :
    2 ^ n ≤ cheb n w ∧ 2 * cheb n w ≤ cheb (n + 1) w := by
  induction n with
  | zero => simp only [pow_zero, cheb_zero, zero_add, cheb_one]; omega
  | succ n ih =>
    refine ⟨by rw [pow_succ]; linarith, ?_⟩
    rw [cheb_add_two]
    have h1 := (cheb_pos_le (n + 1) w (by linarith)).1
    have h2 := (cheb_pos_le n w (by linarith)).2
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ w - 2) h1.le]

/-- A value strictly between `T_j(w)` and `T_j(w+1)` is not `T_j(u)` for an integer `u ≥ 1`. -/
theorem cheb_ne_of_between (j : ℕ) {w x : ℤ} (hw : 1 ≤ w) (h1 : cheb j w < x)
    (h2 : x < cheb j (w + 1)) : ∀ u : ℤ, 1 ≤ u → cheb j u ≠ x := by
  intro u hu he
  rcases le_or_gt u w with h | h
  · have := cheb_mono j hu h
    omega
  · have := cheb_mono j (by linarith : (1 : ℤ) ≤ w + 1) (by omega : w + 1 ≤ u)
    omega

/-- The natural-number form of `cheb_ne_of_between`. -/
theorem cheb_ne_of_between_nat (j w x : ℕ) (hw : 1 ≤ w) (h1 : chebN j w < x)
    (h2 : x < chebN j (w + 1)) : ∀ u : ℤ, 1 ≤ u → cheb j u ≠ x := by
  have e1 := chebN_eq j w hw
  have e2 := chebN_eq j (w + 1) (by omega)
  refine cheb_ne_of_between j (w := w) (by exact_mod_cast hw) ?_ ?_
  · rw [← e1]; exact_mod_cast h1
  · have : (x : ℤ) < chebN j (w + 1) := by exact_mod_cast h2
    rw [e2] at this
    exact_mod_cast this

/-! ### Fundamental solutions -/

theorem one_lt_pow_x {d : ℤ} (a : Solution₁ d) (h : IsFundamental a) {n : ℕ} (hn : n ≠ 0) :
    1 < (a ^ n).x := by
  have h1 := Solution₁.x_pow_pos h.x_pos n
  by_contra hle
  have hx1 : (a ^ n).x = 1 := by omega
  have := Solution₁.eq_one_of_x_eq_one h.d_pos.ne' hx1
  exact hn (by simpa using (h.zpow_eq_one_iff n).1 (by simpa using this))

/-- A solution whose first coordinate is not `T_j(u)` for any `j ≥ 2`, `u ≥ 2` is fundamental;
only `j < N` need to be tested when the first coordinate is below `2^N`. -/
theorem isFundamental_of_not_cheb {d : ℤ} (b : Solution₁ d) (hx : 1 < b.x) (hy : 0 < b.y)
    (N : ℕ) (hN : b.x < 2 ^ N)
    (h : ∀ j : ℕ, 2 ≤ j → j < N → ∀ u : ℤ, 1 ≤ u → cheb j u ≠ b.x) : IsFundamental b := by
  obtain ⟨a, ha⟩ := IsFundamental.exists_of_not_isSquare (Solution₁.d_pos_of_one_lt_x hx)
    (Solution₁.d_nonsquare_of_one_lt_x hx)
  obtain ⟨j, hj⟩ := ha.eq_pow_of_nonneg (by omega) hy.le
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    rw [hj] at hx
    simp at hx
  by_cases hj1 : j = 1
  · rw [hj1, pow_one] at hj
    rw [hj]; exact ha
  exfalso
  have hbx : b.x = cheb j a.x := by rw [hj, pow_x_eq_cheb]
  by_cases hjN : j < N
  · exact h j (by omega) hjN a.x (by have := ha.1; omega) hbx.symm
  · have h1 := (two_pow_le_cheb j (w := a.x) ha.1).1
    have h2 : (2 : ℤ) ^ N ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (not_lt.1 hjN)
    rw [← hbx] at h1
    omega

/-- The certificate check for `isFundamental_of_not_cheb`: `ws` lists, for `j = 2, 3, …`,
a `w ≥ 1` with `T_j(w) < x < T_j(w+1)`, and `x < 2^(|ws| + 2)`. -/
def fundCheck (x : ℕ) (ws : List ℕ) : Bool :=
  decide (x < 2 ^ (ws.length + 2)) &&
    (List.range ws.length).all fun i =>
      decide (1 ≤ ws.getD i 0) && decide (chebN (i + 2) (ws.getD i 0) < x) &&
        decide (x < chebN (i + 2) (ws.getD i 0 + 1))

theorem isFundamental_of_fundCheck {d : ℤ} (b : Solution₁ d) (x : ℕ) (hbx : b.x = x)
    (hx : 1 < x) (hy : 0 < b.y) (ws : List ℕ) (h : fundCheck x ws = true) :
    IsFundamental b := by
  simp only [fundCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨hN, hall⟩ := h
  refine isFundamental_of_not_cheb b (by rw [hbx]; exact_mod_cast hx) hy (ws.length + 2)
    (by rw [hbx]; exact_mod_cast hN) fun j hj2 hjN u hu => ?_
  obtain ⟨⟨hw, h1⟩, h2⟩ := hall (j - 2) (by omega)
  rw [show j - 2 + 2 = j by omega] at h1 h2
  rw [hbx]
  exact cheb_ne_of_between_nat j _ x hw h1 h2 u hu

/-! ### Primes dividing polynomial values -/

/-- `q` has a divisor `r` with `2 ≤ r < q`. -/
def hasSmallFactor (q : ℕ) : Bool :=
  (List.range q).any fun r => decide (2 ≤ r) && decide (q % r = 0)

theorem not_prime_of_hasSmallFactor {q : ℕ} (h : hasSmallFactor q = true) : ¬ q.Prime := by
  simp only [hasSmallFactor, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨r, hrq, hr2, hmod⟩ := h
  intro hp
  rcases hp.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

/-- The exhaustive check: every `2 ≤ q < B` lies in `Q`, or is composite, or `f t ≢ g t (mod q)`
for all residues `t`. -/
def rootCheck (B : ℕ) (Q : List ℕ) (f g : ℕ → ℕ) : Bool :=
  (List.range B).all fun q =>
    decide (q < 2) || Q.contains q || hasSmallFactor q ||
      (List.range q).all fun t => f t % q != g t % q

/-- If `F` is an integer polynomial function with `F t = f t − g t` on natural numbers, compatible
with congruences, and `rootCheck B Q f g` holds, then every prime `q < B` dividing a value of
`F` lies in `Q`. -/
theorem mem_of_rootCheck (B : ℕ) (Q : List ℕ) (f g : ℕ → ℕ) (F : ℤ → ℤ)
    (hF : ∀ t : ℕ, F t = (f t : ℤ) - g t)
    (hcong : ∀ (q : ℕ) (u : ℤ), F u ≡ F (u % q) [ZMOD q])
    (h : rootCheck B Q f g = true) :
    ∀ q : ℕ, q.Prime → q < B → ∀ u : ℤ, (q : ℤ) ∣ F u → q ∈ Q := by
  intro q hq hqB u hdiv
  simp only [rootCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, bne_iff_ne, ne_eq] at h
  rcases h q hqB with ((h | h) | h) | h
  · exact absurd hq.two_le (by omega)
  · exact h
  · exact absurd hq (not_prime_of_hasSmallFactor h)
  · exfalso
    have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
    have ht0 : 0 ≤ u % q := Int.emod_nonneg u hq0.ne'
    have htq : u % q < q := Int.emod_lt_of_pos u hq0
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le ht0
    have htq' : t < q := by rw [ht] at htq; exact_mod_cast htq
    have h1 : (q : ℤ) ∣ F t := by
      have := (hcong q u).dvd
      rw [ht] at this
      have h2 := dvd_add hdiv this
      simpa using h2
    rw [hF] at h1
    have h3 : (g t : ℤ) ≡ f t [ZMOD q] := (Int.modEq_iff_dvd).2 h1
    have h4 : g t ≡ f t [MOD q] := Int.natCast_modEq_iff.1 h3
    exact h t htq' h4.symm

end PellIndex
