import OMAStatements.S_mo_161226
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161226.main := by
  intro B _ _ _ τ h1 htr hfaith F hF hnc
  have hFF : F * F = F := hF.isIdempotentElem.eq
  have hFF' : ∀ a : B, F * (F * a) = F * a := by
    intro a
    rw [← mul_assoc, hFF]
  have hstar : star F = F := hF.isSelfAdjoint.star_eq
  have hT : ∀ y : B, OMA.S_mo_161226.comm F y = y * F - F * y := by
    intro y
    simp [OMA.S_mo_161226.comm]
  have hT3 : ∀ y : B, OMA.S_mo_161226.comm F (OMA.S_mo_161226.comm F (OMA.S_mo_161226.comm F y))
      = OMA.S_mo_161226.comm F y := by
    intro y
    simp only [hT, sub_mul, mul_sub, mul_assoc, hFF, hFF']
    abel
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [LinearMap.mem_ker] at hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx'
    rw [← hT3 y, hx, map_zero]
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro z
    refine ⟨z - OMA.S_mo_161226.comm F (OMA.S_mo_161226.comm F z),
      OMA.S_mo_161226.comm F (OMA.S_mo_161226.comm F z), ?_, LinearMap.mem_range_self _ _, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hT3, sub_self]
  · intro p hp x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    have key : star (OMA.S_mo_161226.comm F y * F - F * OMA.S_mo_161226.comm F y)
        * (OMA.S_mo_161226.comm F y * F - F * OMA.S_mo_161226.comm F y)
        = star (OMA.S_mo_161226.comm F y) * OMA.S_mo_161226.comm F y := by
      simp only [hT, star_sub, star_mul, hstar, sub_mul, mul_sub, mul_assoc, hFF, hFF']
      abel
    have he : OMA.S_mo_161226.lpNorm τ p (OMA.S_mo_161226.comm F y)
        = OMA.S_mo_161226.lpNorm τ p
          (OMA.S_mo_161226.comm F y * F - F * OMA.S_mo_161226.comm F y) := by
      unfold OMA.S_mo_161226.lpNorm
      rw [key]
    exact he.le
