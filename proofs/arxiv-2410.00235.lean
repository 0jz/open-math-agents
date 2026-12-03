import OMAStatements.S_arxiv_2410_00235
import Mathlib

namespace OMA.S_arxiv_2410_00235

private lemma pow_self_adj {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (x : Module.End ℂ V)
    (hx : ∀ v w : V, B (x v) w = B v (x w)) (j : ℕ) :
    ∀ v w : V, B ((x ^ j) v) w = B v ((x ^ j) w) := by
  induction j with
  | zero => intro v w; simp
  | succ j ih =>
    intro v w
    calc B ((x ^ (j + 1)) v) w
        = B (x ((x ^ j) v)) w := by rw [pow_succ', Module.End.mul_apply]
      _ = B ((x ^ j) v) (x w) := hx _ _
      _ = B v ((x ^ j) (x w)) := ih _ _
      _ = B v ((x ^ (j + 1)) w) := by rw [← Module.End.mul_apply, ← pow_succ]

private lemma finrank_orthogonal_add {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : LinearMap.BilinForm ℂ V) (hB : B.Nondegenerate)
    (halt : B.IsAlt) (W : Submodule ℂ V) :
    Module.finrank ℂ (B.orthogonal W) + Module.finrank ℂ W = Module.finrank ℂ V := by
  let Φ : V →ₗ[ℂ] Module.Dual ℂ W :=
    (LinearMap.lcomp ℂ ℂ W.subtype).comp B.flip
  have hker : LinearMap.ker Φ = B.orthogonal W := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff, Φ, LinearMap.comp_apply,
      LinearMap.lcomp_apply, LinearMap.ext_iff, LinearMap.zero_apply, Submodule.coe_subtype,
      Subtype.forall]
    rfl
  have hBflip_inj : Function.Injective B.flip := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hkerB : LinearMap.ker B = ⊥ := hB.ker_eq_bot
    have hv_ker : v ∈ LinearMap.ker B := by
      rw [LinearMap.mem_ker]
      ext w
      have h1 : B w v = 0 := by
        have := LinearMap.congr_fun hv w
        simpa using this
      exact halt.isRefl w v h1
    rw [hkerB] at hv_ker
    exact hv_ker
  have hBflip_surj : Function.Surjective B.flip := by
    have hfin : Module.finrank ℂ V = Module.finrank ℂ (Module.Dual ℂ V) :=
      (Subspace.dual_finrank_eq (K := ℂ) (V := V)).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hBflip_inj
  have hres_surj : Function.Surjective (LinearMap.lcomp ℂ ℂ W.subtype :
      Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ W) := by
    intro φ
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    refine ⟨φ.comp (Submodule.projectionOnto W W' hcompl), ?_⟩
    ext w
    simp only [LinearMap.lcomp_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [Submodule.projectionOnto_apply_left]
  have hΦ_surj : Function.Surjective Φ := hres_surj.comp hBflip_surj
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hΦ_surj
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, hker, add_comm] at hrn
  exact hrn

lemma solution_aux : ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (_ : Module.finrank ℂ V = 2 * n)
    (B : LinearMap.BilinForm ℂ V) (_ : B.Nondegenerate) (_ : B.IsAlt)
    (x : Module.End ℂ V) (_ : ∀ v w : V, B (x v) w = B v (x w)) (j : ℕ),
    LinearMap.range (x ^ j) = B.orthogonal (LinearMap.ker (x ^ j)) := by
  intro _ V _ _ _ _ B hB halt x hx j
  have hle : LinearMap.range (x ^ j) ≤ B.orthogonal (LinearMap.ker (x ^ j)) := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    rw [← pow_self_adj B x hx j w v, hw, map_zero, LinearMap.zero_apply]
  have hfin1 := LinearMap.finrank_range_add_finrank_ker (x ^ j)
  have hfin2 := finrank_orthogonal_add B hB halt (LinearMap.ker (x ^ j))
  have hfeq : Module.finrank ℂ (LinearMap.range (x ^ j)) =
      Module.finrank ℂ (B.orthogonal (LinearMap.ker (x ^ j))) := by omega
  exact Submodule.eq_of_le_of_finrank_eq hle hfeq

end OMA.S_arxiv_2410_00235

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_00235.main := OMA.S_arxiv_2410_00235.solution_aux
