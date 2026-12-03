import OMAStatements.S_mo_381141

noncomputable section
open Set MeasureTheory
namespace OMA.S_mo_381141

def weight : V := ⟨fun t => 1 - t.val, continuous_const.sub continuous_subtype_val⟩
def mulWeight : V →L[ℝ] V := ContinuousLinearMap.mul ℝ V weight

theorem inj_weight : Function.Injective mulWeight := by
  intro f g h
  have hd : Dense (Iio (1 : I)) := by
    rw [dense_iff_closure_eq, closure_Iio' (show (Iio (1 : I)).Nonempty from ⟨0, show (0 : ℝ) < 1 from zero_lt_one⟩)]
    exact Iic_top
  apply DFunLike.ext'
  apply f.continuous.ext_on hd g.continuous
  intro t ht
  have ht' : t.val < 1 := ht
  have he : (1-t.val) * f t = (1-t.val) * g t := congrArg (fun v : V => v t) h
  exact mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt ht')) he

abbrev W := (LinearMap.range mulWeight.toLinearMap).topologicalClosure

def embed : V →L[ℝ] W :=
  mulWeight.codRestrict W (fun f => Submodule.le_topologicalClosure _ ⟨f,rfl⟩)

theorem embed_injective : Function.Injective embed := fun _ _ h =>
  inj_weight (congrArg Subtype.val h)

theorem embed_dense : DenseRange embed := by
  rw [DenseRange, Subtype.dense_iff]
  intro f hf
  have he : Subtype.val '' Set.range embed = (LinearMap.range mulWeight.toLinearMap : Set V) := by
    ext v
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩; exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩; exact ⟨embed u,⟨u,rfl⟩,rfl⟩
  change f ∈ closure (Subtype.val '' Set.range embed : Set V)
  exact (congrArg (fun s : Set V => f ∈ closure s) he).mpr hf

def mass (n : ℕ) : ℝ := 1 / 2 / 2 ^ n
theorem mass_pos (n : ℕ) : 0 < mass n := by unfold mass; positivity

/-- Under the weaker norm the samples stay in the unit ball. Their values at one grow. -/
def sample (n : ℕ) : V where
  toFun t := (1 - t.val + mass n)⁻¹
  continuous_toFun := ((continuous_const.sub continuous_subtype_val).add continuous_const).inv₀
    (fun t => ne_of_gt (add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mass_pos n)))

theorem sample_at_one (n : ℕ) : sample n 1 = (mass n)⁻¹ := by simp [sample]
theorem sample_weak_norm (n : ℕ) : ‖embed (sample n)‖ ≤ 1 := by
  change ‖mulWeight (sample n)‖ ≤ 1
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro t
  change |(1 - t.val) * (1 - t.val + mass n)⁻¹| ≤ 1
  have hw := sub_nonneg.mpr t.property.2
  have hp := mass_pos n
  rw [abs_of_nonneg (mul_nonneg hw (inv_nonneg.mpr (by linarith))), ← div_eq_mul_inv]
  exact (div_le_one (by linarith)).2 (by linarith)

local instance : MeasurableSpace V := borel V
local instance : BorelSpace V := ⟨rfl⟩

def law : Measure V := Measure.sum fun n => (ENNReal.ofReal (mass n)) • Measure.dirac (sample n)

instance : IsProbabilityMeasure law where
  measure_univ := by
    rw [law, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (mass_pos n).le) (hasSum_geometric_two' 1).summable,
      show (∑' n, mass n) = 1 from (hasSum_geometric_two' 1).tsum_eq, ENNReal.ofReal_one]

theorem finite_weak : Integrable embed law := by
  apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  apply Summable.of_nonneg_of_le _ _ (hasSum_geometric_two' 1).summable
  · intro n; positivity
  · intro n
    rw [ENNReal.toReal_ofReal (mass_pos n).le]
    change mass n * ‖embed (sample n)‖ ≤ mass n
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sample_weak_norm n) (mass_pos n).le

theorem divergent_evaluation : ¬ Integrable (ContinuousMap.evalCLM ℝ (1 : I) : V →L[ℝ] ℝ) law := by
  intro h
  have hs := h.summable_of_dirac
  have he (n : ℕ) : (ENNReal.ofReal (mass n)).toReal * ‖(ContinuousMap.evalCLM ℝ (1 : I) : V →L[ℝ] ℝ) (sample n)‖ = 1 := by
    change _ * ‖sample n 1‖ = 1
    rw [sample_at_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mass_pos n)),
      ENNReal.toReal_ofReal (mass_pos n).le, mul_inv_cancel₀ (mass_pos n).ne']
  simp_rw [he] at hs
  have h0 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) := hs.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

theorem contraction (f : V) : ‖mulWeight f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro t
  change ‖(1 - t.val) * f t‖ ≤ ‖f‖
  rw [norm_mul, Real.norm_eq_abs (1-t.val), abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.property.1)).trans (f.norm_coe_le_norm t)

theorem not_bochner : ¬ Integrable (id : V → V) law :=
  fun h => divergent_evaluation ((ContinuousMap.evalCLM ℝ (1 : I) : V →L[ℝ] ℝ).integrable_comp h)

theorem no_weak_mean : ¬ ∃ b : V, ∀ L : V →L[ℝ] ℝ,
    Integrable L law ∧ L b = ∫ f, L f ∂law := by
  rintro ⟨b,h⟩
  exact divergent_evaluation (h (ContinuousMap.evalCLM ℝ (1 : I))).1


section

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrate in each Banach completion. Every closed convex constraint survives, even
when the ambient product fails to be normable. -/
theorem mean_mem_closed_convex {s : Set (∀ i, E i)} (hc : Convex ℝ s) (hs : IsClosed s)
    (F : Ω → ∀ i, E i) (hf : ∀ᵐ x ∂μ, F x ∈ s)
    (hi : ∀ i, Integrable (fun x => F x i) μ) :
    (fun i => ∫ x, F x i ∂μ) ∈ s := by
  classical
  rw [← hs.closure_eq, mem_closure_iff]
  intro U hU hmean
  obtain ⟨J, u, hu, hsub⟩ := isOpen_pi_iff.mp hU _ hmean
  let P : (∀ i, E i) →ₗ[ℝ] (∀ j : J, E j.val) := LinearMap.pi fun j => LinearMap.proj j.val
  have hi' : Integrable (fun x => P (F x)) μ := integrable_pi_iff.mpr fun j => hi j.val
  have hin : (∫ x, P (F x) ∂μ) ∈ closure (P '' s) :=
    (hc.linear_image P).closure.integral_mem isClosed_closure
      (hf.mono fun _ h => subset_closure ⟨_, h, rfl⟩) hi'
  let O : Set (∀ j : J, E j.val) := univ.pi (fun j => u j.val)
  have ho : IsOpen O := isOpen_set_pi finite_univ fun j _ => (hu j.val j.property).1
  have hm : (∫ x, P (F x) ∂μ) ∈ O := by
    intro j _
    rw [eval_integral (fun k : J => (show Integrable (fun x => P (F x) k) μ from hi k.val))]
    exact (hu j.val j.property).2
  obtain ⟨_, hy, y, hys, rfl⟩ := mem_closure_iff.mp hin O ho hm
  exact ⟨y,hsub (fun j hj => hy (⟨j,hj⟩ : J) (mem_univ _)),hys⟩

/-- This gives a unique mean in any Fréchet space in its closed product representation. -/
theorem mean_in_space {V : Type*} [AddCommGroup V] [Module ℝ V]
    (j : V →ₗ[ℝ] (∀ i, E i)) (hclosed : IsClosed (Set.range j)) (hinj : Function.Injective j)
    (F : Ω → V) (hi : ∀ i, Integrable (fun x => j (F x) i) μ) :
    ∃! b : V, ∀ i, j b i = ∫ x, j (F x) i ∂μ := by
  have h := mean_mem_closed_convex (s := (LinearMap.range j : Set (∀ i, E i)))
    (LinearMap.range j).convex hclosed (fun x => j (F x))
    (Filter.Eventually.of_forall fun x => ⟨F x, rfl⟩) hi
  obtain ⟨b,hb⟩ := h
  exact ⟨b, fun i => congrFun hb i, fun y hy => hinj ((funext hy).trans hb.symm)⟩

theorem mean_of_completions {V : Type*} [AddCommGroup V] [Module ℝ V]
    [UniformSpace V] [CompleteSpace V]
    (j : V →ₗ[ℝ] (∀ i, E i)) (hj : IsUniformEmbedding j)
    (F : Ω → V) (hi : ∀ i, Integrable (fun x => j (F x) i) μ) :
    ∃! b : V, ∀ i, j b i = ∫ x, j (F x) i ∂μ :=
  mean_in_space j hj.isClosedEmbedding.isClosed_range hj.injective F hi

end
end OMA.S_mo_381141

open OMA.S_mo_381141 in
theorem OMA.solution : type_of% @OMA.S_mo_381141.main := by
  constructor
  · exact ⟨law, mulWeight, ContinuousMap.evalCLM ℝ (1 : I), inferInstance, inj_weight,
      contraction, embed_dense, finite_weak, not_bochner, divergent_evaluation, no_weak_mean⟩
  · intro E _ _ _ X _ _ _ _ j hj Ω _ μ _ F hi
    exact mean_of_completions j hj F hi
