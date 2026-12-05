module

public import PellIndex.Defs

@[expose] public section

/-!
# Polynomial identities for the indices 7, 8, 9, 12, 16

* Closed forms of `T_n(u)` for the `n` that occur.
* Index 7: `T_7(u)² − 1 = (u² − 1)·F(2u)²·G(2u)²` with `F(z) = z³ + z² − 2z − 1` and
  `G(z) = z³ − z² − 2z + 1`; `F(z) = −G(−z)`, `F − G = 2(z² − 1)`, `G(1) = −1`, `G(−1) = 1`;
  `F(z)` and `G(z)` are odd and coprime for every integer `z`; for `z ≡ 2 (mod 4)` they are
  `7` and `1` modulo `8`.
* Index 9: `T_9(u) = T_3(v)` and `T_9(u)² − 1 = (v² − 1)(4v² − 1)²` with `v = T_3(u)`.
* Indices `n = 8, 12, 16`: with `s = T_{n/4}(u)` and `v = T_{n/2}(u)` one has `v = 2s² − 1`,
  `T_n(u) = 2v² − 1`, so the pair is `(v² − 1, v²)`, `v + 1 = 2s²`, `v − 1 = 2(s − 1)(s + 1)`
  and `(2s)² − 2 = 2v`.
-/

namespace PellIndex

/-! ### Closed forms -/

theorem cheb_two (u : ℤ) : cheb 2 u = 2 * u ^ 2 - 1 := by
  rw [cheb_add_two, cheb_one, cheb_zero]; ring

theorem cheb_three (u : ℤ) : cheb 3 u = 4 * u ^ 3 - 3 * u := by
  rw [cheb_add_two, cheb_two, cheb_one]; ring

theorem cheb_four (u : ℤ) : cheb 4 u = 8 * u ^ 4 - 8 * u ^ 2 + 1 := by
  rw [cheb_add_two, cheb_three, cheb_two]; ring

theorem cheb_five (u : ℤ) : cheb 5 u = 16 * u ^ 5 - 20 * u ^ 3 + 5 * u := by
  rw [cheb_add_two, cheb_four, cheb_three]; ring

theorem cheb_six (u : ℤ) : cheb 6 u = 32 * u ^ 6 - 48 * u ^ 4 + 18 * u ^ 2 - 1 := by
  rw [cheb_add_two, cheb_five, cheb_four]; ring

theorem cheb_seven (u : ℤ) : cheb 7 u = 64 * u ^ 7 - 112 * u ^ 5 + 56 * u ^ 3 - 7 * u := by
  rw [cheb_add_two, cheb_six, cheb_five]; ring

theorem cheb_eight (u : ℤ) :
    cheb 8 u = 128 * u ^ 8 - 256 * u ^ 6 + 160 * u ^ 4 - 32 * u ^ 2 + 1 := by
  rw [cheb_add_two, cheb_seven, cheb_six]; ring

/-- `T_{2m}(u) = 2·T_m(u)² − 1`. -/
theorem cheb_two_mul (m : ℕ) (u : ℤ) : cheb (2 * m) u = 2 * cheb m u ^ 2 - 1 := by
  rw [← cheb_comp, cheb_two]

/-- `T_{3m}(u) = 4·T_m(u)³ − 3·T_m(u)`. -/
theorem cheb_three_mul (m : ℕ) (u : ℤ) : cheb (3 * m) u = 4 * cheb m u ^ 3 - 3 * cheb m u := by
  rw [← cheb_comp, cheb_three]

/-! ### Index 7 -/

/-- `F(z) = z³ + z² − 2z − 1`. -/
def F (z : ℤ) : ℤ := z ^ 3 + z ^ 2 - 2 * z - 1

/-- `G(z) = z³ − z² − 2z + 1`. -/
def G (z : ℤ) : ℤ := z ^ 3 - z ^ 2 - 2 * z + 1

/-- `T_7(u)² − 1 = (u² − 1)·F(2u)²·G(2u)²`. -/
theorem cheb_seven_sq_sub_one (u : ℤ) :
    cheb 7 u ^ 2 - 1 = (u ^ 2 - 1) * F (2 * u) ^ 2 * G (2 * u) ^ 2 := by
  rw [cheb_seven]; unfold F G; ring

/-- `T_7(u) + 1 = (u + 1)·G(2u)²` and `T_7(u) − 1 = (u − 1)·F(2u)²`. -/
theorem cheb_seven_add_one (u : ℤ) : cheb 7 u + 1 = (u + 1) * G (2 * u) ^ 2 := by
  rw [cheb_seven]; unfold G; ring

theorem cheb_seven_sub_one (u : ℤ) : cheb 7 u - 1 = (u - 1) * F (2 * u) ^ 2 := by
  rw [cheb_seven]; unfold F; ring

theorem F_eq_neg_G_neg (z : ℤ) : F z = -G (-z) := by unfold F G; ring

theorem F_sub_G (z : ℤ) : F z - G z = 2 * (z ^ 2 - 1) := by unfold F G; ring

theorem G_one : G 1 = -1 := by norm_num [G]

theorem G_neg_one : G (-1) = 1 := by norm_num [G]

/-- A Bézout relation: `(z² − z − 1)·F(z) − (z² + z − 1)·G(z) = 2`. -/
theorem F_G_bezout (z : ℤ) : (z ^ 2 - z - 1) * F z - (z ^ 2 + z - 1) * G z = 2 := by
  unfold F G; ring

theorem F_odd (z : ℤ) : Odd (F z) := by
  rcases Int.even_or_odd' z with ⟨c, rfl | rfl⟩
  · exact ⟨4 * c ^ 3 + 2 * c ^ 2 - 2 * c - 1, by unfold F; ring⟩
  · exact ⟨4 * c ^ 3 + 8 * c ^ 2 + 3 * c - 1, by unfold F; ring⟩

theorem G_odd (z : ℤ) : Odd (G z) := by
  rcases Int.even_or_odd' z with ⟨c, rfl | rfl⟩
  · exact ⟨4 * c ^ 3 - 2 * c ^ 2 - 2 * c, by unfold G; ring⟩
  · exact ⟨4 * c ^ 3 + 4 * c ^ 2 - c - 1, by unfold G; ring⟩

/-- `F(z)` and `G(z)` are coprime for every integer `z`. -/
theorem F_G_coprime (z : ℤ) : IsCoprime (F z) (G z) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have h2 : (Int.gcd (F z) (G z) : ℤ) ∣ 2 := by
    rw [← F_G_bezout z]
    exact dvd_sub (Dvd.dvd.mul_left (Int.gcd_dvd_left _ _) _)
      (Dvd.dvd.mul_left (Int.gcd_dvd_right _ _) _)
  have hodd : ¬ (2 : ℤ) ∣ (Int.gcd (F z) (G z) : ℤ) := by
    intro h
    have := h.trans (Int.gcd_dvd_left (F z) (G z))
    exact (Int.not_even_iff_odd.2 (F_odd z)) (even_iff_two_dvd.2 this)
  have h3 : (Int.gcd (F z) (G z) : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2
  have h4 : (0 : ℤ) ≤ Int.gcd (F z) (G z) := Int.natCast_nonneg _
  have h5 : (Int.gcd (F z) (G z) : ℤ) ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  have h6 : (Int.gcd (F z) (G z) : ℤ) ≠ 2 := by
    intro h; rw [h] at hodd; exact hodd dvd_rfl
  omega

/-- For `z ≡ 2 (mod 4)`, `F(z) ≡ 7` and `G(z) ≡ 1 (mod 8)`. -/
theorem F_mod_eight {z : ℤ} (hz : z % 4 = 2) : F z % 8 = 7 := by
  obtain ⟨c, rfl⟩ : ∃ c, z = 4 * c + 2 := ⟨z / 4, by omega⟩
  have : F (4 * c + 2) = 8 * (8 * c ^ 3 + 14 * c ^ 2 + 7 * c) + 7 := by unfold F; ring
  omega

theorem G_mod_eight {z : ℤ} (hz : z % 4 = 2) : G z % 8 = 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, z = 4 * c + 2 := ⟨z / 4, by omega⟩
  have : G (4 * c + 2) = 8 * (8 * c ^ 3 + 10 * c ^ 2 + 3 * c) + 1 := by unfold G; ring
  omega

/-- `F(z) > 0` and `G(z) > 0` for `z ≥ 2`. -/
theorem F_pos {z : ℤ} (hz : 2 ≤ z) : 0 < F z := by
  unfold F; nlinarith [mul_nonneg (sub_nonneg.2 hz) (sq_nonneg z), sq_nonneg (z - 2)]

theorem G_pos {z : ℤ} (hz : 2 ≤ z) : 0 < G z := by
  have : G z = (z - 2) * (z ^ 2 + z) + 1 := by unfold G; ring
  rw [this]; nlinarith [mul_nonneg (sub_nonneg.2 hz) (sq_nonneg z)]

/-! ### Index 9 -/

/-- `T_9(u) = T_3(T_3(u))`. -/
theorem cheb_nine (u : ℤ) : cheb 9 u = 4 * cheb 3 u ^ 3 - 3 * cheb 3 u :=
  cheb_three_mul 3 u

/-- `T_9(u)² − 1 = (v² − 1)(4v² − 1)²` with `v = T_3(u)`. -/
theorem cheb_nine_sq_sub_one (u : ℤ) :
    cheb 9 u ^ 2 - 1 = (cheb 3 u ^ 2 - 1) * (4 * cheb 3 u ^ 2 - 1) ^ 2 := by
  rw [cheb_nine]; ring

/-- `T_9(u) + 1 = (v + 1)(2v − 1)²` and `T_9(u) − 1 = (v − 1)(2v + 1)²`, `v = T_3(u)`. -/
theorem cheb_nine_add_one (u : ℤ) :
    cheb 9 u + 1 = (cheb 3 u + 1) * (2 * cheb 3 u - 1) ^ 2 := by
  rw [cheb_nine]; ring

theorem cheb_nine_sub_one (u : ℤ) :
    cheb 9 u - 1 = (cheb 3 u - 1) * (2 * cheb 3 u + 1) ^ 2 := by
  rw [cheb_nine]; ring

/-! ### Indices divisible by four -/

/-- For `n = 4m`, with `s = T_m(u)` and `v = T_{2m}(u)`: `v = 2s² − 1` and `T_n(u) = 2v² − 1`. -/
theorem cheb_four_mul (m : ℕ) (u : ℤ) :
    cheb (2 * m) u = 2 * cheb m u ^ 2 - 1 ∧ cheb (4 * m) u = 2 * cheb (2 * m) u ^ 2 - 1 := by
  refine ⟨cheb_two_mul m u, ?_⟩
  rw [show 4 * m = 2 * (2 * m) by ring, cheb_two_mul]

/-- For `n = 4m`: `T_n(u)² − 1 = 4·(v² − 1)·v²`, i.e. `(k, k+1) = (v² − 1, v²)`. -/
theorem cheb_four_mul_sq_sub_one (m : ℕ) (u : ℤ) :
    cheb (4 * m) u ^ 2 - 1 = 4 * (cheb (2 * m) u ^ 2 - 1) * cheb (2 * m) u ^ 2 := by
  rw [(cheb_four_mul m u).2]; ring

/-- `v + 1 = 2s²`, `v − 1 = 2(s − 1)(s + 1)` and `(2s)² − 2 = 2v`. -/
theorem cheb_two_mul_add_one (m : ℕ) (u : ℤ) : cheb (2 * m) u + 1 = 2 * cheb m u ^ 2 := by
  rw [cheb_two_mul]; ring

theorem cheb_two_mul_sub_one (m : ℕ) (u : ℤ) :
    cheb (2 * m) u - 1 = 2 * (cheb m u - 1) * (cheb m u + 1) := by
  rw [cheb_two_mul]; ring

theorem two_mul_cheb_sq_sub_two (m : ℕ) (u : ℤ) :
    (2 * cheb m u) ^ 2 - 2 = 2 * cheb (2 * m) u := by
  rw [cheb_two_mul]; ring

/-- Index 8: `s = T_2(u)`, `v = T_4(u)`. -/
theorem cheb_eight_eq (u : ℤ) :
    cheb 4 u = 2 * cheb 2 u ^ 2 - 1 ∧ cheb 8 u = 2 * cheb 4 u ^ 2 - 1 ∧
      cheb 8 u ^ 2 - 1 = 4 * (cheb 4 u ^ 2 - 1) * cheb 4 u ^ 2 :=
  ⟨cheb_two_mul 2 u, cheb_two_mul 4 u, cheb_four_mul_sq_sub_one 2 u⟩

/-- Index 12: `s = T_3(u)`, `v = T_6(u)`. -/
theorem cheb_twelve_eq (u : ℤ) :
    cheb 6 u = 2 * cheb 3 u ^ 2 - 1 ∧ cheb 12 u = 2 * cheb 6 u ^ 2 - 1 ∧
      cheb 12 u ^ 2 - 1 = 4 * (cheb 6 u ^ 2 - 1) * cheb 6 u ^ 2 :=
  ⟨cheb_two_mul 3 u, cheb_two_mul 6 u, cheb_four_mul_sq_sub_one 3 u⟩

/-- Index 16: `s = T_4(u)`, `v = T_8(u)`. -/
theorem cheb_sixteen_eq (u : ℤ) :
    cheb 8 u = 2 * cheb 4 u ^ 2 - 1 ∧ cheb 16 u = 2 * cheb 8 u ^ 2 - 1 ∧
      cheb 16 u ^ 2 - 1 = 4 * (cheb 8 u ^ 2 - 1) * cheb 8 u ^ 2 :=
  ⟨cheb_two_mul 4 u, cheb_two_mul 8 u, cheb_four_mul_sq_sub_one 4 u⟩

end PellIndex
