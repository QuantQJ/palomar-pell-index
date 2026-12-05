module

public import PellIndex.Factorizations

@[expose] public section

/-!
# The attaining pairs

For `n = 7, 8, 9, 12, 16` the pair starting at
`k = 57121, 9408, 229568340458699, 14177903040, 354079488` has Pell index exactly `n`, and the
largest prime factor of `k(k+1)` is `239, 97, 181, 167, 607` respectively.

Exact index is obtained from `2k+1 = T_n(u)` together with the fact that `(u, w)` is the
fundamental solution of `x² − D y² = 1` for the squarefree
`(D, (u, w)) = (2, (3, 2)), (3, (2, 1)), (33, (23, 4)), (15, (4, 1)), (3, (2, 1))`.
-/

namespace PellIndex

open Pell

/-- A solution `(u, w)` with `u > 1`, `w > 0` is fundamental as soon as `1 + d·y²` is not a
square for `0 < y < w`. -/
theorem isFundamental_of_forall_lt {d : ℤ} (a : Solution₁ d) (hx : 1 < a.x) (hy : 0 < a.y)
    (h : ∀ y : ℤ, 0 < y → y < a.y → ¬ IsSquare (1 + d * y ^ 2)) : IsFundamental a := by
  refine ⟨hx, hy, fun {b} hb => ?_⟩
  by_contra hlt
  have hlt : b.x < a.x := not_le.1 hlt
  have hd : 0 < d := Solution₁.d_pos_of_one_lt_x hx
  have hb0 : b.y ≠ 0 := Solution₁.y_ne_zero_of_one_lt_x hb
  have h1 := b.prop_x
  have h2 := a.prop_x
  have h3 : |b.y| < a.y := by
    by_contra hge
    have hge := not_lt.1 hge
    have h4 : a.y ^ 2 ≤ b.y ^ 2 := by
      rw [← sq_abs b.y]; exact pow_le_pow_left₀ hy.le hge 2
    nlinarith
  exact h |b.y| (abs_pos.2 hb0) h3 ⟨b.x, by rw [sq_abs, ← h1]; ring⟩

theorem not_isSquare_of_between {n : ℤ} (r : ℤ) (_hr : 0 ≤ r) (h1 : r ^ 2 < n)
    (h2 : n < (r + 1) ^ 2) : ¬ IsSquare n := by
  rintro ⟨t, rfl⟩
  have h3 : r < |t| := by
    by_contra h
    have := pow_le_pow_left₀ (abs_nonneg t) (not_lt.1 h) 2
    rw [sq_abs] at this
    nlinarith
  have h4 : |t| < r + 1 := by
    by_contra h
    have := pow_le_pow_left₀ (by linarith) (not_lt.1 h) 2
    rw [sq_abs] at this
    nlinarith
  omega

/-- The largest prime factor of a product of prime powers. -/
theorem maxPrimeFac_prod (l : List (ℕ × ℕ)) (h : ∀ x ∈ l, x.1.Prime ∧ x.2 ≠ 0) :
    Nat.maxPrimeFac (l.map fun x => x.1 ^ x.2).prod = l.foldr (fun x acc => max x.1 acc) 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have hl : ∀ y ∈ l, y.1.Prime ∧ y.2 ≠ 0 := fun y hy => h y (by simp [hy])
    have hne : (l.map fun x => x.1 ^ x.2).prod ≠ 0 := by
      apply List.prod_ne_zero
      simp only [List.mem_map, not_exists, not_and]
      intro y hy h0
      exact (pow_ne_zero _ (hl y hy).1.ne_zero) h0
    simp only [List.map_cons, List.prod_cons, List.foldr_cons]
    rw [Nat.maxPrimeFac_mul (pow_ne_zero _ hx.1.ne_zero) hne, Nat.maxPrimeFac_pow hx.2,
      hx.1.maxPrimeFac_eq_self, ih hl]

/-! ### The five fundamental solutions -/

/-- `(3, 2)` for `D = 2`. -/
def sol2 : Solution₁ ((2 : ℕ) : ℤ) := Solution₁.mk 3 2 (by norm_num)

/-- `(2, 1)` for `D = 3`. -/
def sol3 : Solution₁ ((3 : ℕ) : ℤ) := Solution₁.mk 2 1 (by norm_num)

/-- `(23, 4)` for `D = 33`. -/
def sol33 : Solution₁ ((33 : ℕ) : ℤ) := Solution₁.mk 23 4 (by norm_num)

/-- `(4, 1)` for `D = 15`. -/
def sol15 : Solution₁ ((15 : ℕ) : ℤ) := Solution₁.mk 4 1 (by norm_num)

theorem sol2_fundamental : IsFundamental sol2 := by
  refine isFundamental_of_forall_lt _ (by simp [sol2]) (by simp [sol2]) fun y h0 h1 => ?_
  simp only [sol2, Solution₁.y_mk] at h1
  interval_cases y
  exact not_isSquare_of_between 1 (by norm_num) (by norm_num) (by norm_num)

theorem sol3_fundamental : IsFundamental sol3 := by
  refine isFundamental_of_forall_lt _ (by simp [sol3]) (by simp [sol3]) fun y h0 h1 => ?_
  simp only [sol3, Solution₁.y_mk] at h1
  omega

theorem sol33_fundamental : IsFundamental sol33 := by
  refine isFundamental_of_forall_lt _ (by simp [sol33]) (by simp [sol33]) fun y h0 h1 => ?_
  simp only [sol33, Solution₁.y_mk] at h1
  interval_cases y
  · exact not_isSquare_of_between 5 (by norm_num) (by norm_num) (by norm_num)
  · exact not_isSquare_of_between 11 (by norm_num) (by norm_num) (by norm_num)
  · exact not_isSquare_of_between 17 (by norm_num) (by norm_num) (by norm_num)

theorem sol15_fundamental : IsFundamental sol15 := by
  refine isFundamental_of_forall_lt _ (by simp [sol15]) (by simp [sol15]) fun y h0 h1 => ?_
  simp only [sol15, Solution₁.y_mk] at h1
  omega

theorem squarefree_two : Squarefree 2 := Nat.prime_two.squarefree

theorem squarefree_three : Squarefree 3 := Nat.prime_three.squarefree

theorem squarefree_fifteen : Squarefree 15 := by
  rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, Nat.prime_three.squarefree, Nat.prime_five.squarefree⟩

theorem squarefree_thirtyThree : Squarefree 33 := by
  rw [show (33 : ℕ) = 3 * 11 by norm_num, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, Nat.prime_three.squarefree, (by norm_num : Nat.Prime 11).squarefree⟩

/-! ### Exact indices -/

/-- `2·57121 + 1 = T_7(3)` and `(3, 2)` is fundamental for `D = 2`. -/
theorem pellIndex_57121 : pellIndex 57121 = 7 :=
  pellIndex_eq_of_cheb (by norm_num) (by norm_num) squarefree_two sol2 sol2_fundamental
    (by rw [cheb_seven]; simp [sol2])

/-- `2·9408 + 1 = T_8(2)` and `(2, 1)` is fundamental for `D = 3`. -/
theorem pellIndex_9408 : pellIndex 9408 = 8 :=
  pellIndex_eq_of_cheb (by norm_num) (by norm_num) squarefree_three sol3 sol3_fundamental
    (by rw [cheb_eight]; simp [sol3])

/-- `2·229568340458699 + 1 = T_9(23)` and `(23, 4)` is fundamental for `D = 33`. -/
theorem pellIndex_229568340458699 : pellIndex 229568340458699 = 9 :=
  pellIndex_eq_of_cheb (by norm_num) (by norm_num) squarefree_thirtyThree sol33
    sol33_fundamental (by rw [cheb_nine, cheb_three]; simp [sol33])

/-- `2·14177903040 + 1 = T_12(4)` and `(4, 1)` is fundamental for `D = 15`. -/
theorem pellIndex_14177903040 : pellIndex 14177903040 = 12 :=
  pellIndex_eq_of_cheb (by norm_num) (by norm_num) squarefree_fifteen sol15 sol15_fundamental
    (by rw [(cheb_twelve_eq _).2.1, cheb_six]; simp [sol15])

/-- `2·354079488 + 1 = T_16(2)` and `(2, 1)` is fundamental for `D = 3`. -/
theorem pellIndex_354079488 : pellIndex 354079488 = 16 :=
  pellIndex_eq_of_cheb (by norm_num) (by norm_num) squarefree_three sol3 sol3_fundamental
    (by rw [(cheb_sixteen_eq _).2.1, cheb_eight]; simp [sol3])

/-! ### Largest prime factors -/

/-- `57121 = 239²`, `57122 = 2·13⁴`. -/
theorem maxPrimeFac_57121 : Nat.maxPrimeFac (57121 * (57121 + 1)) = 239 := by
  have h := maxPrimeFac_prod [(239, 2), (2, 1), (13, 4)] (by simp; norm_num)
  norm_num at h ⊢
  exact h

/-- `9408 = 2⁶·3·7²`, `9409 = 97²`. -/
theorem maxPrimeFac_9408 : Nat.maxPrimeFac (9408 * (9408 + 1)) = 97 := by
  have h := maxPrimeFac_prod [(2, 6), (3, 1), (7, 2), (97, 2)] (by simp; norm_num)
  norm_num at h ⊢
  exact h

/-- `229568340458699 = 11·37⁴·47²·71²`, `229568340458700 = 2²·3⁷·5²·179²·181²`. -/
theorem maxPrimeFac_229568340458699 :
    Nat.maxPrimeFac (229568340458699 * (229568340458699 + 1)) = 181 := by
  have h := maxPrimeFac_prod
    [(11, 1), (37, 4), (47, 2), (71, 2), (2, 2), (3, 7), (5, 2), (179, 2), (181, 2)]
    (by simp; norm_num)
  norm_num at h ⊢
  exact h

/-- `14177903040 = 2⁶·3⁵·5·7²·61²`, `14177903041 = 23²·31²·167²`. -/
theorem maxPrimeFac_14177903040 :
    Nat.maxPrimeFac (14177903040 * (14177903040 + 1)) = 167 := by
  have h := maxPrimeFac_prod
    [(2, 6), (3, 5), (5, 1), (7, 2), (61, 2), (23, 2), (31, 2), (167, 2)] (by simp; norm_num)
  norm_num at h ⊢
  exact h

/-- `354079488 = 2⁸·3·7²·97²`, `354079489 = 31²·607²`. -/
theorem maxPrimeFac_354079488 : Nat.maxPrimeFac (354079488 * (354079488 + 1)) = 607 := by
  have h := maxPrimeFac_prod [(2, 8), (3, 1), (7, 2), (97, 2), (31, 2), (607, 2)]
    (by simp; norm_num)
  norm_num at h ⊢
  exact h

/-! ### Upper bounds for `a(n)` -/

theorem a_le_of_pair {n v k : ℕ} (hk : 1 ≤ k) (hidx : pellIndex k = n)
    (hval : Nat.maxPrimeFac (k * (k + 1)) = v) : a n ≤ v :=
  Nat.sInf_le ⟨k, hk, hidx, hval⟩

theorem a_seven_le : a 7 ≤ 239 :=
  a_le_of_pair (by norm_num) pellIndex_57121 maxPrimeFac_57121

theorem a_eight_le : a 8 ≤ 97 :=
  a_le_of_pair (by norm_num) pellIndex_9408 maxPrimeFac_9408

theorem a_nine_le : a 9 ≤ 181 :=
  a_le_of_pair (by norm_num) pellIndex_229568340458699 maxPrimeFac_229568340458699

theorem a_twelve_le : a 12 ≤ 167 :=
  a_le_of_pair (by norm_num) pellIndex_14177903040 maxPrimeFac_14177903040

theorem a_sixteen_le : a 16 ≤ 607 :=
  a_le_of_pair (by norm_num) pellIndex_354079488 maxPrimeFac_354079488

end PellIndex
