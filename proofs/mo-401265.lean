import OMAStatements.S_mo_401265
import Mathlib

open scoped LaurentSeries in
theorem OMA.solution : type_of% @OMA.S_mo_401265.main := by
  intro k _ _ p _ _ K x
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) x) hp
  refine ⟨a, ha, ?_⟩
  intro L
  rintro ⟨D, hD⟩
  have hmem : a ∈ IntermediateField.adjoin K ({a} : Set (AlgebraicClosure K)) :=
    IntermediateField.subset_adjoin K _ (Set.mem_singleton a)
  set a' : L := ⟨a, hmem⟩ with ha'
  have hx : algebraMap K L x = a' ^ p := by
    apply Subtype.ext
    simp [a', ha]
  have hpK : ((p : ℕ) : K) = 0 := by
    rw [← map_natCast (algebraMap k K) p, CharP.cast_eq_zero, map_zero]
  have hpL : ((p : ℕ) : L) = 0 := by
    rw [← map_natCast (algebraMap K L) p, hpK, map_zero]
  have h1 : D (algebraMap K L x) = 0 := by
    rw [hx, Derivation.leibniz_pow, nsmul_eq_mul, hpL, zero_mul]
  have h2 := hD x
  rw [h1] at h2
  have h3 : LaurentSeries.hasseDeriv k 1 x = 1 := by
    simp only [x]
    rw [LaurentSeries.hasseDeriv_single]
    simp
  rw [h3, map_one] at h2
  exact zero_ne_one h2
