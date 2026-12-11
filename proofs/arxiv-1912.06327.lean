import OMAStatements.S_arxiv_1912_06327
import Mathlib

namespace OMA.S_arxiv_1912_06327

private noncomputable def phi (c u : ℝ) : ℝ :=
  c * Real.exp ((u - c) / c) / Real.cosh ((u - c) / c)

private lemma phi_nonneg {c : ℝ} (hc : 0 < c) (u : ℝ) : 0 ≤ phi c u := by
  unfold phi
  have := Real.cosh_pos ((u - c) / c)
  positivity

private lemma phi_le {c : ℝ} (hc : 0 < c) (u : ℝ) : |phi c u| ≤ 2 * c := by
  rw [abs_of_nonneg (phi_nonneg hc u)]
  unfold phi
  have hcosh_pos : 0 < Real.cosh ((u - c) / c) := Real.cosh_pos _
  have hcosh_ge : Real.exp ((u - c) / c) / 2 ≤ Real.cosh ((u - c) / c) := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-((u - c) / c))
    linarith
  rw [div_le_iff₀ hcosh_pos]
  nlinarith

private lemma phi_self {c : ℝ} (hc : 0 < c) : phi c c = c := by
  unfold phi
  simp

private lemma hasDerivAt_phi {c : ℝ} (hc : 0 < c) (u : ℝ) :
    HasDerivAt (phi c) (1 / (Real.cosh ((u - c) / c)) ^ 2) u := by
  unfold phi
  have hlin : HasDerivAt (fun x : ℝ => (x - c) / c) (1 / c) u := by
    simpa using ((hasDerivAt_id u).sub_const c).div_const c
  have hexp : HasDerivAt (fun x : ℝ => c * Real.exp ((x - c) / c))
      (c * (Real.exp ((u - c) / c) * (1 / c))) u :=
    ((Real.hasDerivAt_exp _).comp u hlin).const_mul c
  have hcosh : HasDerivAt (fun x : ℝ => Real.cosh ((x - c) / c))
      (Real.sinh ((u - c) / c) * (1 / c)) u :=
    (Real.hasDerivAt_cosh _).comp u hlin
  have hq := hexp.fun_div hcosh (Real.cosh_pos _).ne'
  have hcs : Real.cosh ((u - c) / c) - Real.sinh ((u - c) / c) = Real.exp (-((u - c) / c)) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hexpmul : Real.exp ((u - c) / c) * Real.exp (-((u - c) / c)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne : c ≠ 0 := hc.ne'
  have hnum : c * (Real.exp ((u - c) / c) * (1 / c)) * Real.cosh ((u - c) / c) -
      c * Real.exp ((u - c) / c) * (Real.sinh ((u - c) / c) * (1 / c)) = 1 := by
    calc c * (Real.exp ((u - c) / c) * (1 / c)) * Real.cosh ((u - c) / c) -
          c * Real.exp ((u - c) / c) * (Real.sinh ((u - c) / c) * (1 / c))
        = (c * (1 / c)) * (Real.exp ((u - c) / c) * (Real.cosh ((u - c) / c) - Real.sinh ((u - c) / c))) := by ring
      _ = 1 * (Real.exp ((u - c) / c) * Real.exp (-((u - c) / c))) := by
          rw [mul_one_div_cancel hne, hcs]
      _ = 1 := by rw [one_mul, hexpmul]
  rw [hnum] at hq
  exact hq

private lemma contDiff_phi {c : ℝ} : ContDiff ℝ 1 (phi c) := by
  unfold phi
  have hlin : ContDiff ℝ 1 (fun x : ℝ => (x - c) / c) :=
    (contDiff_id.sub contDiff_const).div_const c
  have hexp : ContDiff ℝ 1 (fun x : ℝ => c * Real.exp ((x - c) / c)) :=
    contDiff_const.mul (Real.contDiff_exp.comp hlin)
  have hcosh : ContDiff ℝ 1 (fun x : ℝ => Real.cosh ((x - c) / c)) :=
    Real.contDiff_cosh.comp hlin
  exact hexp.div hcosh (fun x => (Real.cosh_pos _).ne')

private lemma deriv_phi_abs_le {c : ℝ} (u : ℝ) : |1 / (Real.cosh ((u - c) / c)) ^ 2| ≤ 1 := by
  have hge : 1 ≤ Real.cosh ((u - c) / c) := Real.one_le_cosh _
  have hsq : 1 ≤ (Real.cosh ((u - c) / c)) ^ 2 := by nlinarith
  rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
  exact hsq

private theorem w_main : ∀ (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsCompact E → (∀ y ∈ E, 0 ≤ f y) → ∀ x ∈ E,
      (0 < f x → G f x = H f x) ∧ (f x = 0 → G f x = {0}) := by
  intro n E f _ _ x _
  constructor
  · intro hfx
    apply Set.Subset.antisymm
    · intro P hP
      exact hP.1
    · intro P hP
      refine ⟨hP, ?_⟩
      rcases hP with ⟨⟨a, L, hPeq⟩, hPx⟩
      let c := f x
      let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y => phi c (P y)
      have hP_cd : ContDiff ℝ 1 P := by
        have h : P = fun y => a + L y := funext hPeq
        rw [h]
        exact contDiff_const.add L.contDiff
      have hP_fderiv : ∀ y, HasFDerivAt P L y := by
        intro y
        have h : P = fun z => a + L z := funext hPeq
        rw [h]
        exact L.hasFDerivAt.const_add a
      have hF_fderiv : ∀ y, HasFDerivAt F ((1 / (Real.cosh ((P y - c) / c)) ^ 2) • L) y := by
        intro y
        have h1 : HasDerivAt (phi c) (1 / (Real.cosh ((P y - c) / c)) ^ 2) (P y) :=
          hasDerivAt_phi hfx (P y)
        exact h1.comp_hasFDerivAt y (hP_fderiv y)
      refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact contDiff_phi.comp hP_cd
      · exact ⟨2 * c, fun y => phi_le hfx (P y)⟩
      · refine ⟨‖L‖, fun y => ?_⟩
        rw [(hF_fderiv y).fderiv, norm_smul, Real.norm_eq_abs]
        calc |1 / (Real.cosh ((P y - c) / c)) ^ 2| * ‖L‖
            ≤ 1 * ‖L‖ := mul_le_mul_of_nonneg_right (deriv_phi_abs_le (P y)) (norm_nonneg L)
          _ = ‖L‖ := one_mul _
      · exact fun y => phi_nonneg hfx (P y)
      · funext y
        unfold jet1
        have hFx : F x = c := by
          show phi c (P x) = c
          rw [hPx]
          exact phi_self hfx
        have hfd : fderiv ℝ F x = L := by
          rw [(hF_fderiv x).fderiv, hPx]
          simp [c]
        rw [hFx, hfd, map_sub, hPeq y]
        show f x + (L y - L x) = a + L y
        rw [← hPx, hPeq x]
        ring
  · intro hfx0
    apply Set.Subset.antisymm
    · intro P hP
      rw [Set.mem_singleton_iff]
      rcases hP with ⟨⟨_, hPx⟩, F, ⟨hFcd, _, _, hFnn⟩, hjet⟩
      have hFx : F x = 0 := by
        have := congrFun hjet x
        simp only [jet1, sub_self, map_zero, add_zero] at this
        rw [this, hPx, hfx0]
      have hFdiff : DifferentiableAt ℝ F x := hFcd.differentiable one_ne_zero x
      have hfd0 : fderiv ℝ F x = 0 := by
        ext v
        simp only [ContinuousLinearMap.zero_apply]
        let g : ℝ → ℝ := fun t => F (x + t • v)
        have hmin : IsLocalMin g 0 := by
          refine Filter.Eventually.of_forall fun t => ?_
          show F (x + (0 : ℝ) • v) ≤ F (x + t • v)
          simp only [zero_smul, add_zero, hFx]
          exact hFnn _
        have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have hg : HasDerivAt g (fderiv ℝ F x v) 0 := by
          have h1 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
            simpa using hFdiff.hasFDerivAt
          exact h1.comp_hasDerivAt 0 hline
        rw [← hg.deriv]
        exact hmin.deriv_eq_zero
      rw [← hjet]
      funext y
      simp [jet1, hFx, hfd0]
    · intro P hP
      rw [Set.mem_singleton_iff] at hP
      subst hP
      refine ⟨⟨⟨0, 0, fun _ => by simp⟩, by simp [hfx0]⟩, 0, ⟨contDiff_const, ⟨0, fun _ => by simp⟩,
        ⟨0, fun _ => by simp⟩, fun _ => le_rfl⟩, ?_⟩
      funext y
      simp [jet1]

end OMA.S_arxiv_1912_06327

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06327.main := OMA.S_arxiv_1912_06327.w_main
