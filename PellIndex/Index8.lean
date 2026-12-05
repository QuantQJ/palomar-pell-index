module

public import PellIndex.Index8Data
public import PellIndex.UpperBounds

@[expose] public section

/-!
# Index 8: `a(8) = 97`

A pair of index 8 with all prime factors below 97 gives `v = T_4(u)` with `(v, v+1) = (v, 2s²)`
a pair of consecutive integers with all prime factors below 97, and every prime factor of `v`
is one of `17, 31, 47, 79`.  So `2v+1` is the first coordinate of a solution of
`x² − 2M y² = 1` with `M` a product of a subset of these four primes, of exponent at most 45
by `pell_smooth_index_le`.

* `Index8FiniteCheck` : for the sixteen `M` and all exponents `1 ≤ i ≤ 45`, no solution gives a
  candidate `v` (`v > 1`, prime factors of `v` among `17, 31, 47, 79`, `v + 1` twice a square with
  prime factors below 97) of the form `T_4(u)`, `u ≥ 2`.  This is the statement checked by
  `sequence/a8.gp`.
* `index8FiniteCheck` : the check, proved from the certificates in `Index8Data.lean`.
* `index8_lower_bound`, `a_eight` : `a(8) = 97`.
-/

namespace PellIndex.Index8

open Pell

/-- The primes below 97 that divide a value `T_4(u)`. -/
def Q8 : List ℕ := [17, 31, 47, 79]

/-- The product of the primes below 97. -/
def N97 : ℕ :=
  2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 *
    73 * 79 * 83 * 89

theorem prime_dvd_N97 (p : ℕ) (hp : p.Prime) (hlt : p < 97) : p ∣ N97 := by
  have h : (List.range 97).all
      (fun p => decide (p < 2) || hasSmallFactor p || decide (N97 % p = 0)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h p hlt with (h | h) | h
  · exact absurd hp.two_le (by omega)
  · exact absurd hp (not_prime_of_hasSmallFactor h)
  · exact Nat.dvd_of_mod_eq_zero h

/-- The check attached to a certificate, for the first coordinate `X`. -/
def Cert.check (X : ℕ) : Cert → Bool
  | .even => decide (X % 2 = 0)
  | .small => decide ((X - 1) / 2 ≤ 1)
  | .nonres l => decide (1 ≤ l) &&
      (List.range l).all fun t => (2 * t * t) % l != ((X - 1) / 2 + 1) % l
  | .divV c => decide (1 < c) && decide (((X - 1) / 2) % c = 0) && decide (Nat.gcd c Q8.prod = 1)
  | .divV1 c => decide (1 < c) && decide (((X - 1) / 2 + 1) % c = 0) && decide (Nat.gcd c N97 = 1)
  | .bracket w => decide (1 ≤ w) && decide (chebN 4 w < (X - 1) / 2) &&
      decide ((X - 1) / 2 < chebN 4 (w + 1))

theorem Cert.sound (c : Cert) (X v : ℕ) (hX : X = 2 * v + 1) (h : c.check X = true)
    (hcand : IsCandidate Q8 97 v) : ∀ u : ℤ, 2 ≤ u → cheb 4 u ≠ v := by
  have hv : (X - 1) / 2 = v := by omega
  obtain ⟨hv1, hvQ, ⟨w, hw⟩, hv97⟩ := hcand
  cases c with
  | even =>
    simp only [Cert.check, decide_eq_true_eq] at h
    omega
  | small =>
    simp only [Cert.check, decide_eq_true_eq] at h
    omega
  | nonres l =>
    simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, bne_iff_ne, ne_eq, hv] at h
    obtain ⟨hl, hall⟩ := h
    exfalso
    refine hall (w % l) (Nat.mod_lt _ (by omega)) ?_
    have h1 : w % l ≡ w [MOD l] := Nat.mod_modEq w l
    have h2 : 2 * (w % l) * (w % l) ≡ 2 * w * w [MOD l] := ((Nat.ModEq.refl 2).mul h1).mul h1
    rw [hw, show 2 * w ^ 2 = 2 * w * w by ring]
    exact h2
  | divV c =>
    simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq, hv] at h
    obtain ⟨⟨hc1, hcv⟩, hgcd⟩ := h
    exfalso
    have hp := Nat.minFac_prime (by omega : c ≠ 1)
    have hpQ := hvQ _ hp ((Nat.minFac_dvd c).trans (Nat.dvd_of_mod_eq_zero hcv))
    have := Nat.dvd_gcd (Nat.minFac_dvd c) (List.dvd_prod hpQ)
    rw [hgcd] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  | divV1 c =>
    simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq, hv] at h
    obtain ⟨⟨hc1, hcv⟩, hgcd⟩ := h
    exfalso
    have hp := Nat.minFac_prime (by omega : c ≠ 1)
    have hlt := hv97 _ hp ((Nat.minFac_dvd c).trans (Nat.dvd_of_mod_eq_zero hcv))
    have := Nat.dvd_gcd (Nat.minFac_dvd c) (prime_dvd_N97 _ hp hlt)
    rw [hgcd] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  | bracket w' =>
    simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq, hv] at h
    obtain ⟨⟨hw', h1⟩, h2⟩ := h
    intro u hu
    exact cheb_ne_of_between_nat 4 w' v hw' h1 h2 u (by omega)

/-- The statement for one equation `x² − 2M y² = 1`. -/
def D8Check (M : ℕ) : Prop :=
  ∀ a : Solution₁ ((2 * M : ℕ) : ℤ), IsFundamental a → ∀ i ∈ Finset.Icc 1 45, ∀ v : ℕ,
    (a ^ i).x = 2 * v + 1 → IsCandidate Q8 97 v → ∀ u : ℤ, 2 ≤ u → cheb 4 u ≠ v

theorem fund_eq (M x y : ℕ) (hpell : x ^ 2 = 2 * M * y ^ 2 + 1) (hx : 1 < x) (hy : 0 < y)
    (ws : List ℕ) (hf : fundCheck x ws = true) (a : Solution₁ ((2 * M : ℕ) : ℤ))
    (ha : IsFundamental a) : a.x = x ∧ a.y = y := by
  have hprop : (x : ℤ) ^ 2 - ((2 * M : ℕ) : ℤ) * (y : ℤ) ^ 2 = 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hpell
    push_cast at this ⊢
    linarith
  have hb : IsFundamental (Solution₁.mk x y hprop) :=
    isFundamental_of_fundCheck _ x (by simp) hx (by simpa using hy) ws hf
  rw [ha.subsingleton hb]
  simp

theorem d8Check_of_live (M x y : ℕ) (hpell : x ^ 2 = 2 * M * y ^ 2 + 1) (hx : 1 < x)
    (hy : 0 < y) (ws : List ℕ) (hf : fundCheck x ws = true) (certs : List Cert)
    (hc : (List.range 45).all
      (fun i => (certs.getD i Cert.even).check (chebN (i + 1) x)) = true) : D8Check M := by
  intro a ha i hi v hxv hcand
  obtain ⟨hax, -⟩ := fund_eq M x y hpell hx hy ws hf a ha
  rw [Finset.mem_Icc] at hi
  have hX : (chebN i x : ℤ) = 2 * v + 1 := by
    rw [chebN_eq i x (by omega), ← hax, ← pow_x_eq_cheb, hxv]
  have hX' : chebN i x = 2 * v + 1 := by exact_mod_cast hX
  have h1 := (List.all_eq_true.1 hc) (i - 1) (List.mem_range.2 (by omega))
  rw [show i - 1 + 1 = i by omega] at h1
  exact Cert.sound _ _ v hX' h1 hcand

theorem d8Check_of_dead (M x y : ℕ) (hpell : x ^ 2 = 2 * M * y ^ 2 + 1) (hx : 1 < x)
    (hy : 0 < y) (ws : List ℕ) (hf : fundCheck x ws = true) (c : ℕ) (hc1 : 1 < c)
    (hcy : c ∣ y) (hcop : Nat.gcd c N97 = 1) : D8Check M := by
  intro a ha i hi v hxv hcand u _ _
  obtain ⟨-, hay⟩ := fund_eq M x y hpell hx hy ws hf a ha
  obtain ⟨hv1, hvQ, -, hv97⟩ := hcand
  have hp := Nat.minFac_prime (by omega : c ≠ 1)
  set p := c.minFac with hpdef
  have hpy : (p : ℤ) ∣ a.y := by
    rw [hay]; exact_mod_cast (Nat.minFac_dvd c).trans hcy
  have hpY : (p : ℤ) ∣ (a ^ i).y :=
    hpy.trans (by simpa using y_dvd_y_of_dvd a (one_dvd i))
  have hprop := (a ^ i).prop
  rw [hxv] at hprop
  have h4 : (p : ℤ) ∣ 4 * (v : ℤ) * (v + 1) := by
    have e : 4 * (v : ℤ) * (v + 1) = ((2 * M : ℕ) : ℤ) * (a ^ i).y ^ 2 := by linarith
    rw [e]; exact Dvd.dvd.mul_left (dvd_pow hpY two_ne_zero) _
  have h4' : p ∣ 4 * v * (v + 1) := by exact_mod_cast h4
  have hp97 : 97 ≤ p := by
    by_contra h
    have h5 := Nat.dvd_gcd (Nat.minFac_dvd c) (prime_dvd_N97 p hp (by omega))
    rw [hcop] at h5
    exact hp.one_lt.ne' (Nat.dvd_one.1 h5)
  rcases (Nat.Prime.dvd_mul hp).1 h4' with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · have := hvQ p hp h
      simp only [Q8, List.mem_cons, List.not_mem_nil, or_false] at this
      omega
  · have := hv97 p hp h
    omega

theorem d8_1 : D8Check 1 :=
  d8Check_of_live 1 x1 y1 (by decide +kernel) (by decide +kernel) (by decide +kernel) ws1
    (by decide +kernel) certs1 (by decide +kernel)

theorem d8_17 : D8Check 17 :=
  d8Check_of_live 17 x17 y17 (by decide +kernel) (by decide +kernel) (by decide +kernel) ws17
    (by decide +kernel) certs17 (by decide +kernel)

theorem d8_31 : D8Check 31 :=
  d8Check_of_live 31 x31 y31 (by decide +kernel) (by decide +kernel) (by decide +kernel) ws31
    (by decide +kernel) certs31 (by decide +kernel)

theorem d8_527 : D8Check 527 :=
  d8Check_of_dead 527 x527 y527 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ws527 (by decide +kernel) dead527 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem d8_47 : D8Check 47 :=
  d8Check_of_dead 47 x47 y47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ws47 (by decide +kernel) dead47 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem d8_799 : D8Check 799 :=
  d8Check_of_live 799 x799 y799 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ws799 (by decide +kernel) certs799 (by decide +kernel)

theorem d8_1457 : D8Check 1457 :=
  d8Check_of_live 1457 x1457 y1457 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ws1457 (by decide +kernel) certs1457 (by decide +kernel)

theorem d8_24769 : D8Check 24769 :=
  d8Check_of_live 24769 x24769 y24769 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ws24769 (by decide +kernel) certs24769 (by decide +kernel)

theorem d8_79 : D8Check 79 :=
  d8Check_of_live 79 x79 y79 (by decide +kernel) (by decide +kernel) (by decide +kernel) ws79
    (by decide +kernel) certs79 (by decide +kernel)

theorem d8_1343 : D8Check 1343 :=
  d8Check_of_dead 1343 x1343 y1343 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ws1343 (by decide +kernel) dead1343 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem d8_2449 : D8Check 2449 :=
  d8Check_of_live 2449 x2449 y2449 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ws2449 (by decide +kernel) certs2449 (by decide +kernel)

theorem d8_41633 : D8Check 41633 :=
  d8Check_of_dead 41633 x41633 y41633 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ws41633 (by decide +kernel) dead41633 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem d8_3713 : D8Check 3713 :=
  d8Check_of_live 3713 x3713 y3713 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ws3713 (by decide +kernel) certs3713 (by decide +kernel)

theorem d8_63121 : D8Check 63121 :=
  d8Check_of_dead 63121 x63121 y63121 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ws63121 (by decide +kernel) dead63121 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem d8_115103 : D8Check 115103 :=
  d8Check_of_dead 115103 x115103 y115103 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ws115103 (by decide +kernel) dead115103 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem d8_1956751 : D8Check 1956751 :=
  d8Check_of_dead 1956751 x1956751 y1956751 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ws1956751 (by decide +kernel) dead1956751 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The finite check of `sequence/a8.gp`: for each `M` dividing `17·31·47·79`, with `a` the least
positive solution of `x² − 2M y² = 1`, and each exponent `1 ≤ i ≤ 45`: if the first coordinate of
`a^i` is `2v+1` with `v` a candidate, then `v` is not `T_4(u)` for an integer `u ≥ 2`. -/
def Index8FiniteCheck : Prop :=
  ∀ M : ℕ, M ∣ 17 * 31 * 47 * 79 → ∀ a : Solution₁ ((2 * M : ℕ) : ℤ), IsFundamental a →
    ∀ i ∈ Finset.Icc 1 45, ∀ v : ℕ, (a ^ i).x = 2 * v + 1 → IsCandidate Q8 97 v →
      ∀ u : ℤ, 2 ≤ u → cheb 4 u ≠ v

theorem index8FiniteCheck : Index8FiniteCheck := by
  intro M hM
  change D8Check M
  obtain ⟨M', d4, hM', h4, rfl⟩ := (Nat.dvd_mul).1 hM
  obtain ⟨M'', d3, hM'', h3, rfl⟩ := (Nat.dvd_mul).1 hM'
  obtain ⟨d1, d2, h1, h2, rfl⟩ := (Nat.dvd_mul).1 hM''
  rcases (Nat.dvd_prime (by norm_num)).1 h1 with rfl | rfl <;>
  rcases (Nat.dvd_prime (by norm_num)).1 h2 with rfl | rfl <;>
  rcases (Nat.dvd_prime (by norm_num)).1 h3 with rfl | rfl <;>
  rcases (Nat.dvd_prime (by norm_num)).1 h4 with rfl | rfl
  · exact d8_1
  · exact d8_79
  · exact d8_47
  · exact d8_3713
  · exact d8_31
  · exact d8_2449
  · exact d8_1457
  · exact d8_115103
  · exact d8_17
  · exact d8_1343
  · exact d8_799
  · exact d8_63121
  · exact d8_527
  · exact d8_41633
  · exact d8_24769
  · exact d8_1956751

/-- Primes below 97 dividing a value `T_4(u)` are among `17, 31, 47, 79`. -/
theorem prime_dvd_cheb_four (q : ℕ) (hq : q.Prime) (hlt : q < 97) (u : ℤ)
    (h : (q : ℤ) ∣ cheb 4 u) : q ∈ Q8 := by
  refine mem_of_rootCheck 97 Q8 (fun t => 8 * t ^ 4 + 1) (fun t => 8 * t ^ 2) (fun u => cheb 4 u)
    (fun t => by rw [cheb_four]; push_cast; ring) (fun q u => ?_) (by decide +kernel) q hq hlt u h
  have h1 : u ≡ u % q [ZMOD q] := (Int.mod_modEq u q).symm
  simp only [cheb_four]
  exact ((h1.pow 4).mul_left 8 |>.sub ((h1.pow 2).mul_left 8)).add_right 1

theorem prime_lt_97 (p : ℕ) (hp : p.Prime) (hlt : p < 97) : p ≤ 89 := by
  by_contra h
  have h1 : 89 < p := not_le.1 h
  interval_cases p <;> norm_num at hp

/-- No pair of index 8 has all prime factors below 97. -/
theorem index8_lower_bound (k : ℕ) (hk : 1 ≤ k) (hidx : pellIndex k = 8) :
    97 ≤ Nat.maxPrimeFac (k * (k + 1)) := by
  by_contra h
  have h1 : 1 < k * (k + 1) := by nlinarith
  have hsm := (maxPrimeFac_lt_iff h1).1 (not_le.1 h)
  have hcheck : AuxCheck Q8 97 45 (2 * 2) := fun M hM a ha =>
    Or.inr (index8FiniteCheck M (by simpa [Q8] using hM) a ha)
  exact no_pair_of_auxCheck 2 97 89 45 Q8 prime_dvd_cheb_four prime_lt_97 (by norm_num) hcheck
    k hk hidx hsm

end PellIndex.Index8

namespace PellIndex

/-- `a(8) = 97`. -/
theorem a_eight : a 8 = 97 :=
  a_eq 9408 (by norm_num) pellIndex_9408 maxPrimeFac_9408 Index8.index8_lower_bound

end PellIndex
