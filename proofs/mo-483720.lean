import OMAStatements.S_mo_483720
import Mathlib
open scoped InnerProductSpace
 theorem OMA.solution : type_of% @OMA.S_mo_483720.main := by
  intro E _ _ _ R hs hp hc S _ hout x
  let T : S →ₗ[ℝ] S := (S.orthogonalProjectionOnto.toLinearMap.comp R.toLinearMap).comp S.subtype
  have hT (a : S) : R (a : E) - (T a : E) ∈ Sᗮ := S.sub_starProjection_mem_orthogonal _
  have uniq (a b : S) (h : R (a : E) - (b : E) ∈ Sᗮ) : T a = b := by
    have hh := Sᗮ.sub_mem (hT a) h
    abel_nf at hh
    have hm : (b : E) - (T a : E) ∈ Sᗮ := by convert hh using 1 <;> abel
    have hz := hm (b - T a : S) (b - T a).property
    have he : (b : E) - (T a : E) = 0 := inner_self_eq_zero.mp hz
    exact Subtype.ext (sub_eq_zero.mp he).symm
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    by_contra hn
    have h := hT a
    rw [ha] at h
    simp only [Submodule.coe_zero, sub_zero] at h
    have hz := h (a : E) a.property
    have hp' := hp (a : E) (by simpa using hn)
    rw [real_inner_comm] at hz
    linarith
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.mp inj) x
  have h := hT a
  rw [ha] at h
  have hx := h (a : E) a.property
  rw [inner_sub_right] at hx
  have hsa := hs (a : E) (a : E)
  have val : ⟪(a : E) - (x : E), (x : E)⟫_ℝ = ⟪R (a : E), (a : E)⟫_ℝ - ‖(x : E)‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  refine ⟨a, ⟨h, ?_⟩, ?_⟩
  · rw [val]
    refine ⟨⟨a, h, rfl⟩, ?_⟩
    rintro q ⟨y, hy, rfl⟩
    have hy' := hy (a : E) a.property
    rw [inner_sub_right] at hy'
    have hn : 0 ≤ ⟪R (y - (a : E)), y - (a : E)⟫_ℝ := by
      by_cases he : y - (a : E) = 0
      · simp [he]
      · exact (hp _ he).le
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hs (a : E) y, real_inner_comm (a : E) (R y)] at hn
    linarith
  · intro b hb
    apply inj
    rw [uniq b x hb.1, ha]
