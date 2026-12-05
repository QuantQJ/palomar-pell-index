module

public import PellIndex.Defs
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

/-!
# Smooth second coordinates of Pell solutions occur only at small exponents

Let `a = (x, y)` be a solution of `x² − d y² = 1` with `x > 1`, `y > 0`, and write
`a^n = (X_n, Y_n)`.  The main result is

* `pell_smooth_index_le` : if every prime factor of `Y_n` is at most `P`, then
  `n ≤ max 3 ((P + 1) / 2)`.

This is the bound of Lehmer (*On a problem of Størmer*, 1964, Theorem 1), proved here for every
`d` and every solution `a`.  The proof shows that for `n ≥ 2` some prime `p` divides `Y_n` and
no `Y_{n/q}`, `q` a prime factor of `n` (`exists_primitive`); such a prime, if it does not divide
`d`, satisfies `2n ∣ p ± 1` (`two_mul_le_of_primitive`).
-/

namespace PellIndex

open Pell Polynomial

variable {d : ℤ}

/-! ### Divisibility of second coordinates -/

/-- The solutions whose second coordinate is divisible by `m`. -/
def ySubgroup (d m : ℤ) : Subgroup (Solution₁ d) where
  carrier := {b | m ∣ b.y}
  one_mem' := by simp
  mul_mem' := by
    intro b c hb hc
    simp only [Set.mem_ofPred_eq, Solution₁.y_mul] at *
    exact dvd_add (Dvd.dvd.mul_left hc _) (Dvd.dvd.mul_right hb _)
  inv_mem' := by
    intro b hb
    simp only [Set.mem_ofPred_eq, Solution₁.y_inv] at *
    exact (dvd_neg).2 hb

theorem mem_ySubgroup {m : ℤ} {b : Solution₁ d} : b ∈ ySubgroup d m ↔ m ∣ b.y := Iff.rfl

/-- If `m` divides `Y_i` and `Y_j`, it divides `Y_{gcd(i,j)}`. -/
theorem dvd_y_gcd (a : Solution₁ d) {m : ℤ} {i j : ℕ} (hi : m ∣ (a ^ i).y)
    (hj : m ∣ (a ^ j).y) : m ∣ (a ^ Nat.gcd i j).y := by
  rw [← mem_ySubgroup] at *
  have h : a ^ Nat.gcd i j = (a ^ i) ^ Nat.gcdA i j * (a ^ j) ^ Nat.gcdB i j := by
    rw [← zpow_natCast a i, ← zpow_natCast a j, ← zpow_mul, ← zpow_mul, ← zpow_add,
      ← Nat.gcd_eq_gcd_ab, zpow_natCast]
  rw [h]
  exact mul_mem (zpow_mem hi _) (zpow_mem hj _)

/-- `Y_i ∣ Y_j` when `i ∣ j`. -/
theorem y_dvd_y_of_dvd (a : Solution₁ d) {i j : ℕ} (h : i ∣ j) : (a ^ i).y ∣ (a ^ j).y := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul, ← mem_ySubgroup]
  exact pow_mem (mem_ySubgroup.2 dvd_rfl) k

/-- `Y_{q+1} = (q+1)·x^q·y + d·y³·R` and `X_{q+1} = x^{q+1} + d·y²·S`. -/
theorem pow_succ_expand (b : Solution₁ d) (q : ℕ) :
    ∃ S R : ℤ, (b ^ (q + 1)).x = b.x ^ (q + 1) + d * b.y ^ 2 * S ∧
      (b ^ (q + 1)).y = (q + 1) * b.x ^ q * b.y + d * b.y ^ 3 * R := by
  induction q with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨S, R, hS, hR⟩ := ih
    refine ⟨b.x * S + (q + 1) * b.x ^ q + d * b.y ^ 2 * R, b.x * R + S, ?_, ?_⟩
    · rw [pow_succ, Solution₁.x_mul, hS, hR]; ring
    · rw [pow_succ, Solution₁.y_mul, hS, hR]; push_cast; ring

/-- A refinement of `pow_succ_expand` modulo `d²`. -/
theorem pow_add_three_expand (b : Solution₁ d) (m : ℕ) :
    ∃ S R : ℤ, (b ^ (m + 3)).x = b.x ^ (m + 3) + ((m + 3).choose 2 : ℤ) * b.x ^ (m + 1) * d * b.y ^ 2
        + d ^ 2 * b.y ^ 4 * S ∧
      (b ^ (m + 3)).y = (m + 3) * b.x ^ (m + 2) * b.y + ((m + 3).choose 3 : ℤ) * b.x ^ m * d * b.y ^ 3
        + d ^ 2 * b.y ^ 5 * R := by
  induction m with
  | zero =>
    refine ⟨0, 0, ?_, ?_⟩
    · simp only [pow_succ, pow_zero, one_mul, Solution₁.x_mul, Solution₁.y_mul]
      norm_num [Nat.choose]; ring
    · simp only [pow_succ, pow_zero, one_mul, Solution₁.x_mul, Solution₁.y_mul]
      norm_num [Nat.choose]; ring
  | succ m ih =>
    obtain ⟨S, R, hS, hR⟩ := ih
    have h2 : ((m + 1 + 3).choose 2 : ℤ) = (m + 3).choose 2 + (m + 3) := by
      have : (m + 1 + 3).choose 2 = (m + 3).choose 1 + (m + 3).choose 2 := Nat.choose_succ_succ _ _
      rw [this, Nat.choose_one_right]; push_cast; ring
    have h3 : ((m + 1 + 3).choose 3 : ℤ) = (m + 3).choose 3 + (m + 3).choose 2 := by
      have : (m + 1 + 3).choose 3 = (m + 3).choose 2 + (m + 3).choose 3 := Nat.choose_succ_succ _ _
      rw [this]; push_cast; ring
    refine ⟨b.x * S + ((m + 3).choose 3 : ℤ) * b.x ^ m + d * b.y ^ 2 * R, b.x * R + S, ?_, ?_⟩
    · rw [pow_succ, Solution₁.x_mul, hS, hR, h2]; ring
    · rw [pow_succ, Solution₁.y_mul, hS, hR, h3]; push_cast; ring

/-- A prime dividing `y` does not divide `x`. -/
theorem not_dvd_x_of_dvd_y (b : Solution₁ d) {p : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ b.y) :
    ¬ (p : ℤ) ∣ b.x := by
  intro hx
  have h1 : (p : ℤ) ∣ b.x ^ 2 - d * b.y ^ 2 :=
    dvd_sub (dvd_pow hx two_ne_zero) (Dvd.dvd.mul_left (dvd_pow h two_ne_zero) _)
  rw [b.prop] at h1
  exact hp.one_lt.ne' (by simpa using Int.eq_one_of_dvd_one (by positivity) h1)

/-- If `p ∣ d`, then `p ∣ Y_p`. -/
theorem dvd_y_pow_of_dvd_d (a : Solution₁ d) {p : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ d) :
    (p : ℤ) ∣ (a ^ p).y := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  obtain ⟨S, R, -, hR⟩ := pow_succ_expand a q
  rw [hR]
  refine dvd_add ?_ (Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _)
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (by push_cast; exact dvd_rfl) _) _

/-! ### The Frobenius step -/

theorem coe_pow_eq (a : Solution₁ d) (n : ℕ) : ((a ^ n : Solution₁ d) : ℤ√d) = (a : ℤ√d) ^ n :=
  rfl

/-- Modulo an odd prime `p`: `X_p ≡ x` and `Y_p ≡ y·d^((p-1)/2)`. -/
theorem pow_prime_mod (a : Solution₁ d) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (((a ^ p).x : ℤ) : ZMod p) = a.x ∧ (((a ^ p).y : ℤ) : ZMod p) = a.y * (d : ZMod p) ^ (p / 2) := by
  have := Fact.mk hp
  have hodd : p = 2 * (p / 2) + 1 := by
    have := hp.eq_one_or_self_of_dvd 2
    omega
  have he : (a : ℤ√d) = (a.x : ℤ√d) + (a.y : ℤ√d) * Zsqrtd.sqrtd := by
    ext <;> simp [Solution₁.x, Solution₁.y]
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (a.x : ℤ√d) ((a.y : ℤ√d) * Zsqrtd.sqrtd)
  have hs : (Zsqrtd.sqrtd : ℤ√d) ^ p = ((d ^ (p / 2) : ℤ) : ℤ√d) * Zsqrtd.sqrtd := by
    conv_lhs => rw [hodd]
    rw [pow_succ, pow_mul, sq, Zsqrtd.dmuld]
    push_cast; rfl
  rw [← he, ← coe_pow_eq, mul_pow, hs, mul_assoc, mul_assoc] at hr
  have hre := congrArg Zsqrtd.re hr
  have him := congrArg Zsqrtd.im hr
  rw [← Int.cast_pow, ← Int.cast_pow] at hre him
  simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_intCast,
    Zsqrtd.im_intCast, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd,
    mul_zero, zero_mul, add_zero, zero_add, mul_one] at hre him
  change (a ^ p).x = _ at hre
  change (a ^ p).y = _ at him
  constructor
  · rw [hre]; push_cast; simp [ZMod.pow_card]
  · rw [him]; push_cast; simp [ZMod.pow_card]

theorem x_two_mul (a : Solution₁ d) (m : ℕ) : (a ^ (2 * m)).x = 1 + 2 * d * (a ^ m).y ^ 2 := by
  have h := (a ^ m).prop
  rw [two_mul, pow_add, Solution₁.x_mul]
  linarith

/-- For an odd prime `p ∤ d`, `p` divides `Y_{(p-1)/2}` or `Y_{(p+1)/2}`. -/
theorem dvd_y_half (a : Solution₁ d) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : ¬ (p : ℤ) ∣ d) :
    (p : ℤ) ∣ (a ^ ((p - 1) / 2)).y ∨ (p : ℤ) ∣ (a ^ ((p + 1) / 2)).y := by
  have := Fact.mk hp
  obtain ⟨hx, hy⟩ := pow_prime_mod a hp hp2
  have hodd : p = 2 * (p / 2) + 1 := by
    have := hp.eq_one_or_self_of_dvd 2
    omega
  have hd0 : (d : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hprop : (a.x : ZMod p) ^ 2 - d * (a.y : ZMod p) ^ 2 = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod p) a.prop
    push_cast at this
    exact this
  -- from `X_{2m} ≡ 1` deduce `p ∣ Y_m`
  have key : ∀ m : ℕ, (((a ^ (2 * m)).x : ℤ) : ZMod p) = 1 → (p : ℤ) ∣ (a ^ m).y := by
    intro m hm
    rw [x_two_mul] at hm
    push_cast at hm
    have h0 : (2 : ZMod p) * d * ((a ^ m).y : ZMod p) ^ 2 = 0 := by linear_combination hm
    have h1 : ((a ^ m).y : ZMod p) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (mul_ne_zero h2 hd0)
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hd0 with h1 | h1
  · left
    have hm : (p - 1) / 2 = p / 2 := by omega
    rw [hm]
    apply key
    have e : a ^ (2 * (p / 2)) = a ^ p * a⁻¹ := by
      conv_rhs => rw [hodd]
      rw [pow_succ, mul_inv_cancel_right]
    rw [e, Solution₁.x_mul, Solution₁.x_inv, Solution₁.y_inv]
    push_cast
    rw [hx, hy, h1]
    linear_combination hprop
  · right
    have hm : (p + 1) / 2 = p / 2 + 1 := by omega
    rw [hm]
    apply key
    have e : a ^ (2 * (p / 2 + 1)) = a ^ p * a := by
      conv_rhs => rw [hodd]
      rw [← pow_succ]; congr 1
    rw [e, Solution₁.x_mul]
    push_cast
    rw [hx, hy, h1]
    linear_combination hprop

/-! ### The norms of `Φ_n(a²)` -/

/-- `Φ_n(a²)` in `ℤ√d`. -/
noncomputable def cycVal (a : Solution₁ d) (n : ℕ) : ℤ√d :=
  aeval ((a : ℤ√d) ^ 2) (cyclotomic n ℤ)

/-- The norm of `Φ_n(a²)`. -/
noncomputable def cycNorm (a : Solution₁ d) (n : ℕ) : ℤ := (cycVal a n).norm

theorem norm_pow_two_mul_sub_one (a : Solution₁ d) (m : ℕ) :
    ((a : ℤ√d) ^ (2 * m) - 1).norm = -4 * d * (a ^ m).y ^ 2 := by
  rw [← coe_pow_eq, Zsqrtd.norm_def]
  have h := (a ^ (2 * m)).prop
  have hx := x_two_mul a m
  have e1 : (((a ^ (2 * m) : Solution₁ d) : ℤ√d) - 1).re = (a ^ (2 * m)).x - 1 := by
    simp [Solution₁.x]
  have e2 : (((a ^ (2 * m) : Solution₁ d) : ℤ√d) - 1).im = (a ^ (2 * m)).y := by
    simp [Solution₁.y]
  rw [e1, e2]
  linear_combination h - 2 * hx

/-- `Y_k²·N(Φ_n(a²))` divides `Y_n²` for every proper divisor `k` of `n`. -/
theorem sq_mul_cycNorm_dvd (a : Solution₁ d) (hd : d ≠ 0) {k n : ℕ}
    (hk : k ∈ n.properDivisors) : (a ^ k).y ^ 2 * cycNorm a n ∣ (a ^ n).y ^ 2 := by
  have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hk
  have h1 := map_dvd (aeval ((a : ℤ√d) ^ 2)) h
  simp only [map_mul, map_sub, map_pow, aeval_X, map_one] at h1
  rw [← pow_mul, ← pow_mul] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 := congrArg Zsqrtd.norm hc
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, norm_pow_two_mul_sub_one, norm_pow_two_mul_sub_one] at h2
  refine ⟨c.norm, ?_⟩
  have h4 : (-4 * d : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hd
  apply mul_left_cancel₀ h4
  unfold cycNorm cycVal
  linear_combination h2

/-- A ring homomorphism to `ℝ` sends `Φ_n(a²)` to `Φ_n` evaluated at the image of `a²`. -/
theorem map_cycVal (g : ℤ√d →+* ℝ) (a : Solution₁ d) (n : ℕ) :
    g (cycVal a n) = (cyclotomic n ℝ).eval (g (a : ℤ√d) ^ 2) := by
  unfold cycVal
  rw [aeval_def, hom_eval₂, ← map_cyclotomic n (Int.castRingHom ℝ), eval_map, map_pow]
  congr 1
  exact RingHom.ext_int _ _

/-- `|q − 1|^φ(n) ≤ |Φ_n(q)|` for real `q ≥ 0`. -/
theorem abs_sub_one_pow_totient_le (n : ℕ) (hn : 0 < n) (q : ℝ) (hq : 0 ≤ q) :
    |q - 1| ^ n.totient ≤ |(cyclotomic n ℝ).eval q| := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have h1 : (cyclotomic n ℂ).eval (q : ℂ) = ((cyclotomic n ℝ).eval q : ℝ) :=
    cyclotomic.eval_apply q n (algebraMap ℝ ℂ)
  have h2 : |(cyclotomic n ℝ).eval q| = ‖(cyclotomic n ℂ).eval (q : ℂ)‖ := by
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  rw [h2, cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod]
  calc |q - 1| ^ n.totient = ∏ _ζ ∈ primitiveRoots n ℂ, |q - 1| := by
        rw [Finset.prod_const, Complex.card_primitiveRoots]
    _ ≤ ∏ ζ ∈ primitiveRoots n ℂ, ‖eval (q : ℂ) (X - C ζ)‖ := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun ζ hζ' => ?_
        rw [mem_primitiveRoots hn] at hζ'
        have := abs_norm_sub_norm_le (q : ℂ) ζ
        rw [Complex.norm_real, Real.norm_of_nonneg hq, hζ'.norm'_eq_one hn.ne'] at this
        simpa using this

/-- `(4·d·y²)^φ(n) ≤ |N(Φ_n(a²))|`. -/
theorem pow_totient_le_abs_cycNorm (a : Solution₁ d) (hx : 1 < a.x) (hy : 0 < a.y) (n : ℕ)
    (hn : 0 < n) : (4 * d * a.y ^ 2) ^ n.totient ≤ |cycNorm a n| := by
  have hd : 0 < d := Solution₁.d_pos_of_one_lt_x hx
  set f := Zsqrtd.toReal hd.le with hf
  set g := f.comp (starRingEnd (ℤ√d)) with hg
  set s := √(d : ℝ) with hs
  have hss : s * s = d := Real.mul_self_sqrt (by exact_mod_cast hd.le)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hfa : f (a : ℤ√d) = a.x + a.y * s := by
    simp [hf, Zsqrtd.toReal_apply, Solution₁.x, Solution₁.y, hs]
  have hga : g (a : ℤ√d) = a.x - a.y * s := by
    have e : g (a : ℤ√d) = f (star (a : ℤ√d)) := rfl
    rw [e]
    simp [hf, Zsqrtd.toReal_apply, Solution₁.x, Solution₁.y, hs]
    ring
  have hprop : (a.x : ℝ) ^ 2 - d * a.y ^ 2 = 1 := by exact_mod_cast a.prop
  have hx' : (2 : ℝ) ≤ a.x := by exact_mod_cast hx
  have hy' : (0 : ℝ) < a.y := by exact_mod_cast hy
  have hmul : f (a : ℤ√d) * g (a : ℤ√d) = 1 := by
    rw [hfa, hga]; linear_combination hprop + (-(a.y : ℝ) ^ 2) * hss
  have hf1 : 1 < f (a : ℤ√d) := by rw [hfa]; nlinarith [mul_nonneg hy'.le hs0]
  have hg0 : 0 < g (a : ℤ√d) := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ f (a : ℤ√d)) (not_lt.1 h)
    linarith
  have hnorm : (cycNorm a n : ℝ) = f (cycVal a n) * g (cycVal a n) := by
    have h := congrArg f (Zsqrtd.norm_eq_mul_conj (cycVal a n))
    rw [map_intCast, map_mul] at h
    exact h
  have h1 := abs_sub_one_pow_totient_le n hn (f (a : ℤ√d) ^ 2) (sq_nonneg _)
  have h2 := abs_sub_one_pow_totient_le n hn (g (a : ℤ√d) ^ 2) (sq_nonneg _)
  rw [← map_cycVal] at h1 h2
  have h3 : |f (a : ℤ√d) ^ 2 - 1| * |g (a : ℤ√d) ^ 2 - 1| = (4 : ℝ) * d * a.y ^ 2 := by
    rw [← abs_mul]
    have e : (f (a : ℤ√d) ^ 2 - 1) * (g (a : ℤ√d) ^ 2 - 1) = -((4 : ℝ) * d * a.y ^ 2) := by
      have e1 : f (a : ℤ√d) ^ 2 * g (a : ℤ√d) ^ 2 = 1 := by rw [← mul_pow, hmul, one_pow]
      have e2 : f (a : ℤ√d) ^ 2 + g (a : ℤ√d) ^ 2 = (2 : ℝ) + 4 * d * a.y ^ 2 := by
        rw [hfa, hga]; linear_combination 2 * hprop + (2 * (a.y : ℝ) ^ 2) * hss
      linear_combination e1 - e2
    rw [e, abs_neg, abs_of_nonneg]
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have h4 : ((4 * d * a.y ^ 2 : ℤ) : ℝ) ^ n.totient ≤ |(cycNorm a n : ℝ)| := by
    rw [hnorm, abs_mul]
    push_cast
    rw [← h3, mul_pow]
    exact mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
  exact_mod_cast h4

/-! ### Primitive prime divisors -/

/-- `p` divides `Y_n` and no `Y_{n/q}` with `q` a prime factor of `n`. -/
def IsPrimitive (a : Solution₁ d) (p n : ℕ) : Prop :=
  p.Prime ∧ (p : ℤ) ∣ (a ^ n).y ∧ ∀ q : ℕ, q.Prime → q ∣ n → ¬ (p : ℤ) ∣ (a ^ (n / q)).y

/-- A primitive prime of `Y_n` divides `Y_m` only when `n ∣ m`. -/
theorem IsPrimitive.dvd_of_dvd_y {a : Solution₁ d} {p n m : ℕ} (h : IsPrimitive a p n)
    (hm : (p : ℤ) ∣ (a ^ m).y) : n ∣ m := by
  have hgy := dvd_y_gcd a h.2.1 hm
  by_contra hnm
  set g := Nat.gcd n m with hgdef
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hne : g ≠ n := fun e => hnm (e ▸ Nat.gcd_dvd_right n m)
  obtain ⟨c, hc⟩ := hgn
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hne (by rw [hc, mul_one])
  obtain ⟨q, hq, e, rfl⟩ := Nat.exists_prime_and_dvd hc1
  have hqn : q ∣ n := ⟨g * e, by rw [hc]; ring⟩
  have hdiv : n / q = g * e := Nat.div_eq_of_eq_mul_right hq.pos (by rw [hc]; ring)
  refine h.2.2 q hq hqn ?_
  rw [hdiv]
  exact hgy.trans (y_dvd_y_of_dvd a (Dvd.intro _ rfl))

/-- For every prime `p` there is `0 < r ≤ p` with `p ∣ Y_r`. -/
theorem exists_dvd_y_le (a : Solution₁ d) {p : ℕ} (hp : p.Prime) :
    ∃ r : ℕ, 0 < r ∧ r ≤ p ∧ (p : ℤ) ∣ (a ^ r).y := by
  by_cases h2 : p = 2
  · subst h2
    refine ⟨2, by norm_num, le_rfl, ?_⟩
    rw [pow_two, Solution₁.y_mul]
    exact ⟨a.x * a.y, by push_cast; ring⟩
  by_cases hd : (p : ℤ) ∣ d
  · exact ⟨p, hp.pos, le_rfl, dvd_y_pow_of_dvd_d a hp hd⟩
  have := hp.two_le
  rcases dvd_y_half a hp h2 hd with h | h
  · exact ⟨(p - 1) / 2, by omega, by omega, h⟩
  · exact ⟨(p + 1) / 2, by omega, by omega, h⟩

theorem y_pos (a : Solution₁ d) (hx : 1 < a.x) (hy : 0 < a.y) {n : ℕ} (hn : 0 < n) :
    0 < (a ^ n).y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Solution₁.y_pow_succ_pos (by omega) hy m

/-- A prime `p` dividing `N(Φ_n(a²))` and `Y_{n/q}`, `q` a prime factor of `n`, equals `q`, and
`p³` does not divide `N(Φ_n(a²))`. -/
theorem eq_of_dvd_cycNorm (a : Solution₁ d) (hx : 1 < a.x) (hy : 0 < a.y) {n p q : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hq : q.Prime) (hqn : q ∣ n) (hpc : (p : ℤ) ∣ cycNorm a n)
    (hpy : (p : ℤ) ∣ (a ^ (n / q)).y) : p = q ∧ ¬ (p : ℤ) ^ 3 ∣ cycNorm a n := by
  have hd : 0 < d := Solution₁.d_pos_of_one_lt_x hx
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  set k := n / q with hk
  have hkq : n = k * q := (Nat.div_mul_cancel hqn).symm
  have hk0 : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq.pos
  have hkn : k ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨⟨q, hkq⟩, by rw [hkq]; exact lt_mul_of_one_lt_right hk0 hq.one_lt⟩
  have hA := sq_mul_cycNorm_dvd a hd.ne' hkn
  set b := a ^ k with hb
  have hby : 0 < b.y := y_pos a hx hy hk0
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  obtain ⟨S, R, -, hR⟩ := pow_succ_expand b q'
  have hyn : (a ^ n).y = b.y * (((q' + 1 : ℕ) : ℤ) * b.x ^ q' + d * b.y ^ 2 * R) := by
    rw [hkq, pow_mul, hR]; push_cast; ring
  set U := ((q' + 1 : ℕ) : ℤ) * b.x ^ q' + d * b.y ^ 2 * R with hU
  have hcU : cycNorm a n ∣ U ^ 2 := by
    rw [hyn, mul_pow] at hA
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hby.ne')).1 hA
  have hpx : ¬ (p : ℤ) ∣ b.x := not_dvd_x_of_dvd_y b hp hpy
  have hpxq : ¬ (p : ℤ) ∣ b.x ^ q' := fun h => hpx (hpZ.dvd_of_dvd_pow h)
  have hpU : (p : ℤ) ∣ U := hpZ.dvd_of_dvd_pow (hpc.trans hcU)
  have hpq : (p : ℤ) ∣ ((q' + 1 : ℕ) : ℤ) := by
    have h1 : (p : ℤ) ∣ ((q' + 1 : ℕ) : ℤ) * b.x ^ q' := by
      have h2 : (p : ℤ) ∣ d * b.y ^ 2 * R :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow hpy two_ne_zero) _) _
      have h3 := dvd_sub hpU h2
      rwa [hU, add_sub_cancel_right] at h3
    exact (hpZ.dvd_or_dvd h1).resolve_right hpxq
  have hpq' : p = q' + 1 :=
    (Nat.prime_dvd_prime_iff_eq hp hq).1 (Int.natCast_dvd_natCast.1 hpq)
  refine ⟨hpq', fun h3 => ?_⟩
  obtain ⟨t, ht⟩ := hpy
  have hU' : U = p * (b.x ^ q' + p * (d * t ^ 2 * R)) := by
    rw [hU, ← hpq', ht]; ring
  have h4 : (p : ℤ) ^ 3 ∣ (p : ℤ) ^ 2 * (b.x ^ q' + p * (d * t ^ 2 * R)) ^ 2 := by
    have := h3.trans hcU
    rwa [hU', mul_pow] at this
  have h5 : (p : ℤ) ∣ (b.x ^ q' + p * (d * t ^ 2 * R)) ^ 2 := by
    rw [pow_succ] at h4
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hpZ.ne_zero)).1 h4
  have h6 := hpZ.dvd_of_dvd_pow h5
  exact hpxq ((dvd_add_left (Dvd.intro _ rfl)).1 h6)

theorem sq_lt_twelve_pow (j : ℕ) (hj : 1 ≤ j) : (j + 1) ^ 2 < 12 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : (j + 1 + 1) ^ 2 ≤ 4 * (j + 1) ^ 2 := by nlinarith
    rw [pow_succ 12 j]; omega

theorem succ_lt_three_pow (j : ℕ) (hj : 1 ≤ j) : j + 1 < 3 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

/-- For `n ≥ 2` there is a prime dividing `Y_n` and no `Y_{n/q}`, `q` a prime factor of `n`. -/
theorem exists_primitive (a : Solution₁ d) (hx : 1 < a.x) (hy : 0 < a.y) {n : ℕ}
    (hn : 2 ≤ n) : ∃ p, IsPrimitive a p n := by
  have hd : 0 < d := Solution₁.d_pos_of_one_lt_x hx
  have hn0 : 0 < n := by omega
  by_contra hno
  have hcY : cycNorm a n ∣ (a ^ n).y ^ 2 := by
    have h1 : (1 : ℕ) ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; exact ⟨one_dvd _, by omega⟩
    exact (dvd_mul_left _ _).trans (sq_mul_cycNorm_dvd a hd.ne' h1)
  -- every prime dividing the norm divides `Y_{n/p}` with `p ∣ n`
  have hnon : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ cycNorm a n →
      p ∣ n ∧ (p : ℤ) ∣ (a ^ (n / p)).y ∧ ¬ (p : ℤ) ^ 3 ∣ cycNorm a n := by
    intro p hp hpc
    have hpY : (p : ℤ) ∣ (a ^ n).y :=
      (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow (hpc.trans hcY)
    have : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (p : ℤ) ∣ (a ^ (n / q)).y := by
      by_contra hcon
      exact hno ⟨p, hp, hpY, fun q hq hqn hdiv => hcon ⟨q, hq, hqn, hdiv⟩⟩
    obtain ⟨q, hq, hqn, hdiv⟩ := this
    obtain ⟨rfl, h3⟩ := eq_of_dvd_cycNorm a hx hy hn0 hp hq hqn hpc hdiv
    exact ⟨hqn, hdiv, h3⟩
  -- two such primes are equal
  have huniq : ∀ p p' : ℕ, p.Prime → p'.Prime → (p : ℤ) ∣ cycNorm a n →
      (p' : ℤ) ∣ cycNorm a n → p < p' → False := by
    intro p p' hp hp' hpc hpc' hlt
    obtain ⟨hpn, hpy, -⟩ := hnon p hp hpc
    obtain ⟨hpn', -, -⟩ := hnon p' hp' hpc'
    obtain ⟨r, hr0, hrp, hr⟩ := exists_dvd_y_le a hp
    have hpY : (p : ℤ) ∣ (a ^ n).y := hpy.trans (y_dvd_y_of_dvd a (Nat.div_dvd_of_dvd hpn))
    have hgy := dvd_y_gcd a hpY hr
    have hp'g : ¬ p' ∣ Nat.gcd n r := fun h =>
      absurd (Nat.le_of_dvd hr0 (h.trans (Nat.gcd_dvd_right n r))) (by omega)
    have hcop : Nat.Coprime (Nat.gcd n r) p' :=
      ((Nat.Prime.coprime_iff_not_dvd hp').2 hp'g).symm
    have hgdvd : Nat.gcd n r ∣ n / p' := by
      have h1 : Nat.gcd n r ∣ n / p' * p' := by
        rw [Nat.div_mul_cancel hpn']; exact Nat.gcd_dvd_left n r
      exact hcop.dvd_of_dvd_mul_right h1
    have h2 : (p : ℤ) ∣ (a ^ (n / p')).y := hgy.trans (y_dvd_y_of_dvd a hgdvd)
    have := (eq_of_dvd_cycNorm a hx hy hn0 hp hp' hpn' hpc h2).1
    omega
  -- size of the norm
  have hsize : (12 : ℤ) ^ n.totient ≤ |cycNorm a n| := by
    refine le_trans ?_ (pow_totient_le_abs_cycNorm a hx hy n hn0)
    have h1 : (12 : ℤ) ≤ 4 * d * a.y ^ 2 := by
      have := a.prop_y
      nlinarith
    exact pow_le_pow_left₀ (by norm_num) h1 _
  set m := (cycNorm a n).natAbs with hm
  have hmabs : |cycNorm a n| = (m : ℤ) := by rw [hm, Int.natCast_natAbs]
  have hsize' : 12 ^ n.totient ≤ m := by
    rw [hmabs] at hsize; exact_mod_cast hsize
  have htot : 0 < n.totient := Nat.totient_pos.2 hn0
  have hm1 : m ≠ 1 := by
    have : 12 ^ 1 ≤ 12 ^ n.totient := Nat.pow_le_pow_right (by norm_num) htot
    omega
  have hm0 : m ≠ 0 := by
    have : 0 < 12 ^ n.totient := by positivity
    omega
  have hdvd : ∀ p : ℕ, p ∣ m → (p : ℤ) ∣ cycNorm a n := fun p h => Int.natCast_dvd.2 h
  obtain ⟨p₀, hp₀, hp₀m⟩ := Nat.exists_prime_and_dvd hm1
  have hall : ∀ {p : ℕ}, p.Prime → p ∣ m → p = p₀ := by
    intro p hp hpm
    rcases lt_trichotomy p p₀ with h | h | h
    · exact (huniq p p₀ hp hp₀ (hdvd p hpm) (hdvd p₀ hp₀m) h).elim
    · exact h
    · exact (huniq p₀ p hp₀ hp (hdvd p₀ hp₀m) (hdvd p hpm) h).elim
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hm0 hall
  obtain ⟨hp₀n, -, hcube⟩ := hnon p₀ hp₀ (hdvd p₀ hp₀m)
  have hlen : m.primeFactorsList.length ≤ 2 := by
    by_contra hgt
    apply hcube
    have h3 : p₀ ^ 3 ∣ m := by
      rw [hpow]; exact pow_dvd_pow _ (by omega)
    have := hdvd (p₀ ^ 3) h3
    exact_mod_cast this
  have hle : m ≤ p₀ ^ 2 := by
    rw [hpow]; exact Nat.pow_le_pow_right hp₀.pos hlen
  have htot' : p₀ - 1 ≤ n.totient := by
    have := Nat.totient_dvd_of_dvd hp₀n
    rw [Nat.totient_prime hp₀] at this
    exact Nat.le_of_dvd htot this
  have h1 : 12 ^ (p₀ - 1) ≤ 12 ^ n.totient := Nat.pow_le_pow_right (by norm_num) htot'
  have h2 := sq_lt_twelve_pow (p₀ - 1) (by have := hp₀.two_le; omega)
  have h3 : p₀ - 1 + 1 = p₀ := by have := hp₀.pos; omega
  rw [h3] at h2
  omega

/-- A primitive prime of `Y_n`, `n ≥ 3`, not dividing `d` satisfies `2n ≤ p + 1`. -/
theorem two_mul_le_of_primitive {a : Solution₁ d} {p n : ℕ} (h : IsPrimitive a p n)
    (hn : 3 ≤ n) (hd : ¬ (p : ℤ) ∣ d) : 2 * n ≤ p + 1 := by
  have hp := h.1
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2 : ((2 : ℕ) : ℤ) ∣ (a ^ 2).y := by
      rw [pow_two, Solution₁.y_mul]
      exact ⟨a.x * a.y, by push_cast; ring⟩
    have := Nat.le_of_dvd (by norm_num) (h.dvd_of_dvd_y h2)
    omega
  have := hp.two_le
  rcases dvd_y_half a hp hp2 hd with h1 | h1
  · have := Nat.le_of_dvd (by omega) (h.dvd_of_dvd_y h1)
    omega
  · have := Nat.le_of_dvd (by omega) (h.dvd_of_dvd_y h1)
    omega

theorem x_gt_y (b : Solution₁ d) (hd : 0 < d) (hx : 0 < b.x) (hy : 0 < b.y) : b.y < b.x := by
  have h := b.prop
  by_contra hle
  have hle := not_lt.1 hle
  nlinarith [mul_pos hd (mul_pos hy hy)]

theorem three_pow_mul_le (a : Solution₁ d) (hx : 1 < a.x) (hy : 0 < a.y) (n : ℕ) :
    3 ^ n * a.y ≤ (a ^ (n + 1)).y := by
  have hd : 0 < d := Solution₁.d_pos_of_one_lt_x hx
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := x_gt_y (a ^ (n + 1)) hd (Solution₁.x_pow_pos (by omega) _)
      (y_pos a hx hy (Nat.succ_pos n))
    have h2 := y_pos a hx hy (Nat.succ_pos n)
    rw [pow_succ a (n + 1), Solution₁.y_mul, pow_succ 3 n]
    nlinarith

theorem not_dvd_x_of_dvd_d (b : Solution₁ d) {p : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ d) :
    ¬ (p : ℤ) ∣ b.x := by
  intro hx
  have h1 : (p : ℤ) ∣ b.x ^ 2 - d * b.y ^ 2 :=
    dvd_sub (dvd_pow hx two_ne_zero) (Dvd.dvd.mul_right h _)
  rw [b.prop] at h1
  exact hp.one_lt.ne' (by simpa using Int.eq_one_of_dvd_one (by positivity) h1)

/-- **Smooth second coordinates have small exponent.**  Let `a = (x, y)` solve
`x² − d y² = 1` with `x > 1`, `y > 0`.  If every prime factor of the second coordinate of `a^n`
is at most `P`, then `n ≤ max 3 ((P + 1) / 2)`. -/
theorem pell_smooth_index_le (a : Solution₁ d) (hx : 1 < a.x) (hy : 0 < a.y) (n P : ℕ)
    (hsm : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (a ^ n).y → p ≤ P) : n ≤ max 3 ((P + 1) / 2) := by
  by_cases hn3 : n ≤ 3
  · exact le_max_of_le_left hn3
  refine le_max_of_le_right ?_
  suffices 2 * n ≤ P + 1 by omega
  have hd : 0 < d := Solution₁.d_pos_of_one_lt_x hx
  obtain ⟨p, hprim⟩ := exists_primitive a hx hy (n := n) (by omega)
  have hp := hprim.1
  by_cases hpd : (p : ℤ) ∣ d
  swap
  · have h1 := two_mul_le_of_primitive hprim (by omega) hpd
    have h2 := hsm p hp hprim.2.1
    omega
  -- `p ∣ d`: then `n = p`, and `Y_p / y` has another prime factor
  have hnp : n = p := by
    rcases (Nat.dvd_prime hp).1 (hprim.dvd_of_dvd_y (dvd_y_pow_of_dvd_d a hp hpd)) with h | h
    · omega
    · exact h
  subst hnp
  have hpZ : Prime (n : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hny : ¬ (n : ℤ) ∣ a.y := by
    have := hprim.2.2 n hp dvd_rfl
    rwa [Nat.div_self hp.pos, pow_one] at this
  have hnx : ¬ (n : ℤ) ∣ a.x := not_dvd_x_of_dvd_d a hp hpd
  obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hnc : (n : ℤ) = m + 3 := by rw [hm]; push_cast; rfl
  obtain ⟨-, R₁, -, hR₁⟩ := pow_succ_expand a (m + 2)
  obtain ⟨-, R, -, hR⟩ := pow_add_three_expand a m
  rw [show m + 2 + 1 = n by omega] at hR₁
  rw [← hm] at hR
  have hc3 : (n : ℤ) ∣ (n.choose 3 : ℤ) :=
    Int.natCast_dvd_natCast.2 (Nat.Prime.dvd_choose_self hp (by norm_num) (by omega))
  obtain ⟨d', hd'⟩ := hpd
  obtain ⟨c', hc'⟩ := hc3
  set U' := a.x ^ (m + 2) + d' * a.y ^ 2 * R₁ with hU'
  have hY : (a ^ n).y = a.y * (n * U') := by
    rw [hR₁, hU']; push_cast
    linear_combination (a.y ^ 3 * R₁) * hd' - (a.x ^ (m + 2) * a.y) * hnc
  -- `U' > 1`
  have hgrow := three_pow_mul_le a hx hy (m + 2)
  rw [show m + 2 + 1 = n by omega] at hgrow
  have hlt := succ_lt_three_pow (m + 2) (by omega)
  have hU1 : 1 < U' := by
    by_contra hle
    have hle := not_lt.1 hle
    have h1 : (a ^ n).y ≤ a.y * n := by
      rw [hY]; nlinarith [mul_nonneg hy.le (Int.natCast_nonneg n)]
    have h2 : ((m + 2 + 1 : ℕ) : ℤ) < 3 ^ (m + 2) := by exact_mod_cast hlt
    rw [show m + 2 + 1 = n by omega] at h2
    nlinarith
  -- `n ∤ U'`
  have hnU : ¬ (n : ℤ) ∣ U' := by
    intro hdiv
    have e : a.y * U' = a.x ^ (m + 2) * a.y + n * (c' * a.x ^ m * d' * a.y ^ 3
        + d' ^ 2 * a.y ^ 5 * R) := by
      have h1 : a.y * (n * U') = n * (a.x ^ (m + 2) * a.y + n * (c' * a.x ^ m * d' * a.y ^ 3
          + d' ^ 2 * a.y ^ 5 * R)) := by
        rw [← hY, hR, hc']
        linear_combination (-(a.x ^ (m + 2) * a.y)) * hnc +
          (n * c' * a.x ^ m * a.y ^ 3 + a.y ^ 5 * R * (d + n * d')) * hd'
      have h2 : (n : ℤ) * (a.y * U') = n * (a.x ^ (m + 2) * a.y + n * (c' * a.x ^ m * d' * a.y ^ 3
          + d' ^ 2 * a.y ^ 5 * R)) := by rw [← h1]; ring
      exact mul_left_cancel₀ hpZ.ne_zero h2
    have h3 : (n : ℤ) ∣ a.x ^ (m + 2) * a.y := by
      have h4 : (n : ℤ) ∣ a.y * U' := Dvd.dvd.mul_left hdiv _
      rw [e] at h4
      exact (dvd_add_left (Dvd.intro _ rfl)).1 h4
    rcases hpZ.dvd_or_dvd h3 with h | h
    · exact hnx (hpZ.dvd_of_dvd_pow h)
    · exact hny h
  -- a prime factor `l` of `U'`
  have hU'nat : U'.natAbs ≠ 1 := by omega
  obtain ⟨l, hl, hlU⟩ := Nat.exists_prime_and_dvd hU'nat
  have hlU' : (l : ℤ) ∣ U' := Int.natCast_dvd.2 hlU
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 hl
  have hln : l ≠ n := by
    rintro rfl; exact hnU hlU'
  have hlY : (l : ℤ) ∣ (a ^ n).y := by
    rw [hY]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hlU' _) _
  have hly : ¬ (l : ℤ) ∣ a.y := by
    intro h
    have h1 : (l : ℤ) ∣ a.x ^ (m + 2) := by
      have h2 : (l : ℤ) ∣ d' * a.y ^ 2 * R₁ :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow h two_ne_zero) _) _
      have h3 := dvd_sub hlU' h2
      rwa [hU', add_sub_cancel_right] at h3
    exact not_dvd_x_of_dvd_y a hl h (hlZ.dvd_of_dvd_pow h1)
  have hlprim : IsPrimitive a l n := by
    refine ⟨hl, hlY, fun q hq hqn => ?_⟩
    have hqe : q = n := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqn
    rw [hqe, Nat.div_self hp.pos, pow_one]
    exact hly
  have hld : ¬ (l : ℤ) ∣ d := by
    intro h
    have h1 := hlprim.dvd_of_dvd_y (dvd_y_pow_of_dvd_d a hl h)
    exact hln ((Nat.prime_dvd_prime_iff_eq hp hl).1 h1).symm
  have h1 := two_mul_le_of_primitive hlprim (by omega) hld
  have h2 := hsm l hl hlY
  omega

end PellIndex
