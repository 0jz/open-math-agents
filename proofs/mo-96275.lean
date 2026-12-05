import OMAStatements.S_mo_96275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hA hi hAB r hr hmin
  have hcomm : ∀ y, A (i y) = i (B y) := fun y => LinearMap.congr_fun hAB y
  constructor
  · rintro ⟨-, h⟩ s x _ hx hAx
    exact h s ⟨x, hx, hAx⟩
  · intro h
    constructor
    · obtain ⟨y, hy, hBy⟩ := hr
      refine ⟨i y, fun h0 => hy (hi (by rw [h0, map_zero])), ?_⟩
      rw [hcomm, hBy, map_smul]
    · rintro s ⟨x, hx, hAx⟩
      have : CompleteSpace (LinearMap.range i) := FiniteDimensional.complete ℝ _
      obtain ⟨x1, hx1, x2, hx2, hsum⟩ :=
        (LinearMap.range i).exists_add_mem_mem_orthogonal x
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx1
      have hAx2 : A x2 ∈ (LinearMap.range i)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.1 hu
        rw [← hA (i z) x2, hcomm]
        exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self i (B z)) hx2
      have heq : i (B y) - s • i y = s • x2 - A x2 := by
        have h1 := hAx
        rw [hsum, map_add, hcomm, smul_add] at h1
        rw [sub_eq_sub_iff_add_eq_add, h1, add_comm]
      have hL : i (B y) - s • i y ∈ LinearMap.range i :=
        Submodule.sub_mem _ (LinearMap.mem_range_self i (B y))
          (Submodule.smul_mem _ s (LinearMap.mem_range_self i y))
      have hR : i (B y) - s • i y ∈ (LinearMap.range i)ᗮ := by
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ s hx2) hAx2
      have hzero : i (B y) - s • i y = 0 := by
        have h1 : i (B y) - s • i y ∈ LinearMap.range i ⊓ (LinearMap.range i)ᗮ := ⟨hL, hR⟩
        rw [Submodule.inf_orthogonal_eq_bot] at h1
        exact (Submodule.mem_bot ℝ).1 h1
      have hzero2 : s • x2 - A x2 = 0 := by rw [← heq, hzero]
      by_cases hy0 : y = 0
      · have hx2ne : x2 ≠ 0 := by
          intro h0
          apply hx
          rw [hsum, hy0, map_zero, h0, add_zero]
        exact h s x2 hx2 hx2ne (sub_eq_zero.1 hzero2).symm
      · have h2 : i (B y) = i (s • y) := by
          rw [map_smul]
          exact sub_eq_zero.1 hzero
        exact hmin s ⟨y, hy0, hi h2⟩
