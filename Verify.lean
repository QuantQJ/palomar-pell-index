module

public import Statements
public import Solution
public import PellIndex.Index8

/-!
# Verify

Proves the statements of `Statements.lean` from the proof modules and from `Solution.lean`, proves
that the index of `Statements.lean` is the index `PellIndex.pellIndex` of the proof modules, and
prints the axioms.
-/

@[expose] public section

namespace Verify

/-! ## Bridges -/

/-- `Statements.HasIndex` and the definition of `Challenge.lean` / `Solution.lean`. -/
theorem hasIndex_eq : Statements.HasIndex = PellExponent.HasIndex := rfl

/-- `Statements.HasIndex` and the index of the proof modules. -/
theorem hasIndex_iff_pellIndex {k n : ℕ} (hk : 1 ≤ k) :
    Statements.HasIndex k n ↔ PellIndex.pellIndex k = n :=
  PellExponent.hasIndex_iff_pellIndex hk

/-- `Statements.HasIndex` and `PellIndex.HasIndex` (stated with the squarefree part of
`(2 * k + 1) ^ 2 - 1`). -/
theorem hasIndex_iff_hasIndex {k n : ℕ} (hk : 1 ≤ k) :
    Statements.HasIndex k n ↔ PellIndex.HasIndex k n :=
  (hasIndex_iff_pellIndex hk).trans (PellIndex.pellIndex_eq_iff hk)

/-- The value set of `Statements.lean` is that of the proof modules. -/
theorem valueSet_eq (n : ℕ) : Statements.valueSet n = PellIndex.valueSet n := by
  ext p
  constructor
  · rintro ⟨k, hk, hi, hp⟩
    exact ⟨k, hk, (hasIndex_iff_pellIndex hk).1 hi, hp⟩
  · rintro ⟨k, hk, hi, hp⟩
    exact ⟨k, hk, (hasIndex_iff_pellIndex hk).2 hi, hp⟩

/-! ## The statements, from the proof modules -/

theorem lehmerBound : Statements.LehmerBound :=
  fun _ a hx hy n P hsm => PellIndex.pell_smooth_index_le a hx hy n P hsm

theorem indexExistsUnique : Statements.IndexExistsUnique :=
  fun k hk => ⟨PellIndex.pellIndex k, (hasIndex_iff_pellIndex hk).2 rfl,
    fun _ h => ((hasIndex_iff_pellIndex hk).1 h).symm⟩

theorem indexEightLeast : Statements.IndexEightLeast := by
  change IsLeast (Statements.valueSet 8) 97
  rw [valueSet_eq]
  exact ⟨⟨9408, by norm_num, PellIndex.pellIndex_9408, PellIndex.maxPrimeFac_9408⟩,
    by rintro p ⟨k, hk, hi, rfl⟩; exact PellIndex.Index8.index8_lower_bound k hk hi⟩

theorem aEight : Statements.AEight := by
  change sInf (Statements.valueSet 8) = 97
  rw [valueSet_eq]
  exact PellIndex.a_eight

theorem attainingPairs : Statements.AttainingPairs :=
  ⟨⟨(hasIndex_iff_pellIndex (by norm_num)).2 PellIndex.pellIndex_57121,
      PellIndex.maxPrimeFac_57121⟩,
    ⟨(hasIndex_iff_pellIndex (by norm_num)).2 PellIndex.pellIndex_229568340458699,
      PellIndex.maxPrimeFac_229568340458699⟩,
    ⟨(hasIndex_iff_pellIndex (by norm_num)).2 PellIndex.pellIndex_14177903040,
      PellIndex.maxPrimeFac_14177903040⟩,
    ⟨(hasIndex_iff_pellIndex (by norm_num)).2 PellIndex.pellIndex_354079488,
      PellIndex.maxPrimeFac_354079488⟩⟩

/-! ## The statements, from `Solution.lean` -/

/-- The theorems of `Solution.lean` have the types recorded in `Statements.lean`. -/
theorem solution_lehmerBound : Statements.LehmerBound :=
  fun _ a hx hy n P hsm => PellExponent.smooth_index_le a hx hy n P hsm

theorem solution_indexEightLeast : Statements.IndexEightLeast :=
  PellExponent.least_prime_index_eight

end Verify

#print axioms Verify.lehmerBound
#print axioms Verify.indexExistsUnique
#print axioms Verify.indexEightLeast
#print axioms Verify.aEight
#print axioms Verify.attainingPairs
#print axioms Verify.solution_lehmerBound
#print axioms Verify.solution_indexEightLeast
#print axioms PellExponent.smooth_index_le
#print axioms PellExponent.least_prime_index_eight
