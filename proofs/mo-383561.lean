import OMAStatements.S_mo_383561

/-!
# A saddle-supported probability measure

Take the law of (s,t,st) with s and t independently uniform on [1/4,1/2].
In the input Fourier integral the phase is a s + (b + c s)t. Integrating
in t bounds the inner integral by 2/|b+c s|. For large |c| the set where
this denominator is less than √|c| has length at most 2/√|c|. For a
dominant linear coefficient the bound follows directly, using Fubini
to exchange s and t when needed. This proves decay in every direction.

Put q = z - xy and take the height 3q + q². Its Hessian determinant
is -2(3+2q)², which is strictly negative on the cube. The height
vanishes on our saddle, so all vertical Fourier coefficients of the
graph measure are one. This proves the full existing repository statement.

Jacob Denson's question is at https://mathoverflow.net/questions/383561/.
-/

section
open Matrix
noncomputable section
namespace OMA.CurvedSaddle

def height (v : Fin 3 → ℝ) : ℝ :=
  let q := v 2 - v 0*v 1
  3*q + q^2

theorem height_smooth : ContDiff ℝ ⊤ height := by unfold height; fun_prop

theorem height_on_sheet (s t : ℝ) : height ![s,t,s*t] = 0 := by simp [height]

def secondMatrix (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let h := 3 + 2*(z-x*y)
  !![2*y*y, -h+2*x*y, -2*y; -h+2*x*y, 2*x*x, -2*x; -2*y,-2*x,2]

theorem determinant_secondMatrix (x y z : ℝ) : (secondMatrix x y z).det = -2*(3+2*(z-x*y))^2 := by
  simp [secondMatrix, Matrix.det_fin_three]; ring

theorem curvature_on_cube {x y z : ℝ} (hX : x ≤ 1) (hy : 0 ≤ y) (hY : y ≤ 1)
    (hz : 0 ≤ z) : (secondMatrix x y z).det ≠ 0 := by
  have h := mul_le_one₀ hX hy hY
  have hp : 0 < 3+2*(z-x*y) := by linarith
  rw [determinant_secondMatrix]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hp.ne')
end OMA.CurvedSaddle

end
end

section
open MeasureTheory Set Real
noncomputable section
namespace OMA.CurvedSaddle

def window : Set ℝ := Ioc (1/4) (1/2)
def wave (w : ℝ) : ℂ := Complex.exp ((w:ℂ)*Complex.I)

theorem wave_norm (w : ℝ) : ‖wave w‖ = 1 := by simp [wave,Complex.norm_exp]
theorem wave_add (w v : ℝ) : wave (w+v) = wave w * wave v := by
  simp [wave,add_mul,Complex.exp_add]

theorem window_volume : volume.real window = 1/4 := by
  rw [window,Real.volume_real_Ioc_of_le (by norm_num)]; norm_num

theorem window_finite : volume window < ⊤ := measure_Ioc_lt_top

theorem line_decay (k : ℝ) (hk : k ≠ 0) :
    ‖∫ t in window, wave (k*t)‖ ≤ 2/|k| := by
  let c := (k:ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  have eq (t : ℝ) : wave (k*t) = Complex.exp (c*t) := by
    unfold wave c; push_cast; congr 1; ring
  simp_rw [eq]
  rw [window,← intervalIntegral.integral_of_le (by norm_num : (1/4:ℝ) ≤ 1/2),
    integral_exp_mul_complex hc,norm_div]
  have H (t : ℝ) : ‖Complex.exp (c*t)‖ = 1 := by rw [← eq,wave_norm]
  have Z : ‖c‖=|k| := by simp [c,Real.norm_eq_abs]
  rw [Z]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have b := norm_sub_le (Complex.exp (c*(1/2:ℝ))) (Complex.exp (c*(1/4:ℝ)))
  rw [H,H] at b; norm_num at b ⊢; exact b

def row (a b c s : ℝ) : ℂ := ∫ t in window, wave (a*s+(b+c*s)*t)

theorem row_split (a b c s : ℝ) :
    row a b c s = wave (a*s) * ∫ t in window, wave ((b+c*s)*t) := by
  unfold row; simp_rw [wave_add]; rw [integral_const_mul]

theorem row_uniform (a b c s : ℝ) : ‖row a b c s‖ ≤ 1/4 := by
  have h := norm_setIntegral_le_of_norm_le_const (f:=fun t => wave (a*s+(b+c*s)*t))
    window_finite (fun t _ => (wave_norm _).le)
  simpa only [row,window_volume,one_mul] using h

theorem row_decay (a b c s : ℝ) (h : b+c*s ≠ 0) : ‖row a b c s‖ ≤ 2/|b+c*s| := by
  rw [row_split,norm_mul,wave_norm,one_mul]; exact line_decay _ h
end OMA.CurvedSaddle

end
end

section
open MeasureTheory Set Real
noncomputable section
namespace OMA.CurvedSaddle

def rectangle (a b c : ℝ) : ℂ := ∫ s in window, row a b c s

theorem measurable_rows (a b c : ℝ) : StronglyMeasurable (row a b c) := by
  have h : Continuous (fun u : ℝ × ℝ => wave (a*u.1 + (b+c*u.1)*u.2)) := by unfold wave; fun_prop
  exact h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict window)

theorem rows_integrable (a b c : ℝ) : IntegrableOn (row a b c) window := by
  let _ : IsFiniteMeasure (volume.restrict window) := ⟨by simp [window_finite]⟩
  exact Integrable.of_bound (measurable_rows a b c).aestronglyMeasurable (1/4)
    (Filter.Eventually.of_forall (row_uniform a b c))

theorem outside_band (b c u s : ℝ) (hc : c ≠ 0)
    (hs : s ∉ Icc (-b/c-u/|c|) (-b/c+u/|c|)) : u ≤ |b+c*s| := by
  have eq : b+c*s = c*(s-(-b/c)) := by field_simp; ring
  rw [eq,abs_mul]
  apply (div_le_iff₀' (abs_pos.mpr hc)).mp
  by_contra! h
  have d := abs_lt.mp h
  exact hs ⟨by linarith [d.1],by linarith [d.2]⟩

theorem rectangle_curved (a b c : ℝ) (hc : c ≠ 0) : ‖rectangle a b c‖ ≤ 1/√|c| := by
  let u := √|c|
  have hu : 0 < u := Real.sqrt_pos.mpr (abs_pos.mpr hc)
  have sq : u^2 = |c| := Real.sq_sqrt (abs_nonneg c)
  let B := Icc (-b/c-u/|c|) (-b/c+u/|c|)
  have rad : 0 ≤ u/|c| := div_nonneg hu.le (abs_nonneg _)
  have hb : volume.real B = 2*u/|c| := by
    dsimp only [B]; rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have e := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=row a b c)
    (lt_of_le_of_lt (measure_mono (inter_subset_left (s:=window) (t:=B))) window_finite)
    (fun s _ => row_uniform a b c s)
  have reg (s : ℝ) (hs : s ∈ window \ B) : ‖row a b c s‖ ≤ 2/u := by
    have h := outside_band b c u s hc hs.2
    have hne : b+c*s ≠ 0 := abs_pos.mp (hu.trans_le h)
    exact (row_decay a b c s hne).trans (div_le_div_of_nonneg_left (by norm_num) hu h)
  have f := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=row a b c)
    (lt_of_le_of_lt (measure_mono (sdiff_subset (s:=window) (t:=B))) window_finite) reg
  have e' : volume.real (window ∩ B) ≤ 2*u/|c| :=
    (measureReal_mono inter_subset_right (μ:=volume) (measure_Icc_lt_top.ne)).trans_eq hb
  have f' : volume.real (window \ B) ≤ 1/4 :=
    (measureReal_mono sdiff_subset window_finite.ne).trans_eq window_volume
  rw [rectangle,← integral_inter_add_sdiff (t:=B) measurableSet_Icc (rows_integrable a b c)]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (1/4)*(2*u/|c|) + (2/u)*(1/4) :=
      add_le_add (e.trans (mul_le_mul_of_nonneg_left e' (by norm_num))) (f.trans (mul_le_mul_of_nonneg_left f' (by positivity)))
    _ = 1/u := by rw [←sq]; field_simp; ring
end OMA.CurvedSaddle

end
end

section
open MeasureTheory Set Real Function
noncomputable section
namespace OMA.CurvedSaddle

theorem phase_integrable (a b c : ℝ) :
    Integrable (fun u : ℝ × ℝ => wave (a*u.1+(b+c*u.1)*u.2))
      ((volume.restrict window).prod (volume.restrict window)) := by
  let _ : IsFiniteMeasure (volume.restrict window) := ⟨by simp [window_finite]⟩
  apply Integrable.of_bound (C:=1)
  · apply Continuous.aestronglyMeasurable
    unfold wave; fun_prop
  · exact Filter.Eventually.of_forall fun _ => (wave_norm _).le

theorem rectangle_swap (a b c : ℝ) : rectangle a b c = rectangle b a c := by
  have h : Integrable (uncurry fun s t : ℝ => wave (a*s+(b+c*s)*t))
      ((volume.restrict window).prod (volume.restrict window)) := phase_integrable a b c
  unfold rectangle row
  rw [integral_integral_swap h]
  apply integral_congr_ae; filter_upwards with t
  apply integral_congr_ae; filter_upwards with s
  congr 1; ring

theorem linear_decay (a b c L : ℝ) (hp : 0 < L) (hb : L ≤ |b|) (hc : |c| ≤ L/2) :
    ‖rectangle a b c‖ ≤ 1/L := by
  have bd (s : ℝ) (hs : s ∈ window) : ‖row a b c s‖ ≤ 4/L := by
    have ss : |s| ≤ 1 := by
      obtain ⟨h1,h2⟩ := hs
      rw [abs_of_nonneg (by linarith : 0 ≤ s)]; linarith
    have cs : |c*s| ≤ |c| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ss
    have tri := abs_sub (b+c*s) (c*s)
    ring_nf at tri
    have hh : L/2 ≤ |b+c*s| := by linarith
    have ht := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 < L/2) hh
    calc
      _ ≤ _ := row_decay a b c s (abs_pos.mp (by linarith))
      _ ≤ _ := ht
      _ = _ := by ring
  have g := norm_setIntegral_le_of_norm_le_const window_finite bd
  rw [window_volume] at g
  unfold rectangle
  exact g.trans (le_of_eq (by ring))

theorem rectangle_decay (a b c L : ℝ) (hl : 1 ≤ L) (hm : L ≤ max |a| (max |b| |c|)) :
    ‖rectangle a b c‖ ≤ 2/√L := by
  have hp : 0 < L := by linarith
  have hsp := Real.sqrt_pos.mpr hp
  by_cases h : L/4 ≤ |c|
  · have hc : 0 < |c| := by linarith
    have hcs := Real.sqrt_pos.mpr hc
    apply (rectangle_curved a b c (abs_pos.mp hc)).trans
    apply (div_le_div_iff₀ hcs hsp).mpr
    have r := Real.sq_sqrt hp.le
    have q := Real.sq_sqrt hc.le
    rw [one_mul]
    apply (sq_le_sq₀ hsp.le (by positivity)).mp
    nlinarith [q,r]
  · have hsmall : |c| ≤ L/2 := by linarith
    have x : ‖rectangle a b c‖ ≤ 1/L := by
      rcases le_max_iff.mp hm with ha | hb
      · rw [rectangle_swap]; exact linear_decay b a c L hp ha hsmall
      · rcases le_max_iff.mp hb with hb|hc
        · exact linear_decay a b c L hp hb hsmall
        · linarith
    apply x.trans ((div_le_div_iff₀ hp hsp).mpr ?_)
    have q := Real.sq_sqrt hp.le
    nlinarith [sq_nonneg (√L - 1)]
end OMA.CurvedSaddle

end
end

section
open Matrix OMA.S_mo_383561 ContinuousLinearMap
noncomputable section
namespace OMA.CurvedSaddle

theorem coordinate_map (i : Fin 3) (v : Space 3) : fderiv ℝ (fun x : Space 3 => x i) v =
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i).hasFDerivAt.fderiv

theorem height_direction (v w : Space 3) :
    fderiv ℝ height v w = (3+2*(v 2-v 0*v 1))*(w 2-w 0*v 1-v 0*w 1) := by
  unfold height
  dsimp only
  simp (disch := fun_prop) only [pow_two,fderiv_fun_add,fderiv_fun_sub,fderiv_fun_mul,fderiv_fun_const, coordinate_map,
    _root_.add_apply,_root_.sub_apply,_root_.smul_apply,
    _root_.zero_apply,ContinuousLinearMap.proj_apply,Pi.zero_apply,smul_eq_mul]
  ring

theorem hess_formula (v : Space 3) : hess height v = secondMatrix (v 0) (v 1) (v 2) := by
  ext i j
  unfold hess
  simp_rw [height_direction]
  simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_sub,fderiv_fun_mul,fderiv_fun_const,coordinate_map,
    _root_.add_apply,_root_.sub_apply,_root_.smul_apply,
    _root_.zero_apply,ContinuousLinearMap.proj_apply,Pi.zero_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> norm_num [secondMatrix,Pi.single_apply,Fin.ext_iff] <;> ring
end OMA.CurvedSaddle

end
end

section
open MeasureTheory Set Real OMA.S_mo_383561
open scoped ENNReal
noncomputable section
namespace OMA.CurvedSaddle

def sheet (u : ℝ × ℝ) : Space 3 := ![u.1,u.2,u.1*u.2]
def raw : Measure (ℝ × ℝ) := (volume.restrict window).prod (volume.restrict window)
def parameter : Measure (ℝ × ℝ) := (16 : ℝ≥0∞) • raw
def surface : Measure (Space 3) := parameter.map sheet

theorem sheet_cont : Continuous sheet := by
  apply continuous_pi; intro i; fin_cases i <;> simp [sheet] <;> fun_prop

theorem parameter_prob : IsProbabilityMeasure parameter := by
  constructor
  rw [parameter,Measure.smul_apply,smul_eq_mul,raw,← Set.univ_prod_univ,Measure.prod_prod]
  simp [window,Real.volume_Ioc]
  norm_num
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul]

theorem surface_prob : IsProbabilityMeasure surface := by
  let _ := parameter_prob
  exact Measure.isProbabilityMeasure_map sheet_cont.measurable.aemeasurable

theorem surface_support :
    ∃ K : Set (Space 3), IsCompact K ∧ (∀ x ∈ K, ∀ i, 0 < x i ∧ x i < 1) ∧ surface Kᶜ = 0 := by
  let J : Set ℝ := Icc (1/4) (1/2)
  let K := sheet '' (J ×ˢ J)
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image sheet_cont
  refine ⟨K,hk,?_,?_⟩
  · rintro _ ⟨⟨s,t⟩,mem,rfl⟩ i
    obtain ⟨⟨sa,sb⟩,ta,tb⟩ := mem
    change 1/4 ≤ s at sa; change s ≤ 1/2 at sb
    change 1/4 ≤ t at ta; change t ≤ 1/2 at tb
    have sp : 0 < s := by linarith
    have tp : 0 < t := by linarith
    have hi := mul_le_mul sb tb tp.le (by norm_num : (0:ℝ) ≤ 1/2)
    fin_cases i <;> simp [sheet] <;> constructor <;> first | positivity | linarith
  · rw [surface,Measure.map_apply sheet_cont.measurable hk.measurableSet.compl,parameter,Measure.smul_apply,
      raw,Measure.prod_restrict,Measure.restrict_apply (sheet_cont.measurable hk.measurableSet.compl)]
    have em : (sheet ⁻¹' Kᶜ) ∩ window ×ˢ window = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro u ⟨h,hu⟩
      exact h ⟨u,⟨⟨hu.1.1.le,hu.1.2⟩,⟨hu.2.1.le,hu.2.2⟩⟩,rfl⟩
    rw [em]; simp

theorem graph_cont : Continuous (graph height) := by
  apply continuous_pi; intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [graph, Fin.snoc_last] using height_smooth.continuous
  · simpa [graph] using (continuous_apply j : Continuous (fun x : Space 3 => x j))

theorem character_cont {d : ℕ} (ξ : Space d) :
    Continuous (fun x : Space d => Complex.exp ((-2*Real.pi*∑ i, ξ i*x i:ℝ)*Complex.I)) := by fun_prop

theorem vertical (t : ℝ) : ‖transform (surface.map (graph height)) (Pi.single (3 : Fin 4) t)‖ = 1 := by
  let _ := parameter_prob
  unfold transform
  rw [integral_map graph_cont.measurable.aemeasurable ((character_cont _).aestronglyMeasurable)]
  unfold surface
  let χ := fun x : Space 3 => Complex.exp ((-2*Real.pi*∑ i, (Pi.single (3:Fin 4) t : Space 4) i*graph height x i : ℝ)*Complex.I)
  have hc : Continuous χ := (character_cont (Pi.single (3:Fin 4) t)).comp graph_cont
  change ‖∫ x, χ x ∂parameter.map sheet‖ = 1
  rw [integral_map sheet_cont.measurable.aemeasurable hc.aestronglyMeasurable]
  dsimp only [χ]
  have h (u : ℝ × ℝ) : (∑ i, (Pi.single (3 : Fin 4) t : Space 4) i * graph height (sheet u) i) = 0 := by
    simp [Fin.sum_univ_succ,Pi.single_apply,Fin.ext_iff,graph,sheet,Fin.snoc,height]
  simp_rw [h]; simp
end OMA.CurvedSaddle

end
end

section
open MeasureTheory Set Real OMA.S_mo_383561
open scoped ENNReal
noncomputable section
namespace OMA.CurvedSaddle

def freq (ξ : Space 3) (i : Fin 3) : ℝ := -2*Real.pi*ξ i

theorem transform_surface (ξ : Space 3) :
    transform surface ξ = (16:ℂ)*rectangle (freq ξ 0) (freq ξ 1) (freq ξ 2) := by
  rw [transform,surface,integral_map sheet_cont.measurable.aemeasurable (character_cont ξ).aestronglyMeasurable,
    parameter,integral_smul_measure]
  have eq (u : ℝ × ℝ) : Complex.exp ((-2*Real.pi*∑ i, ξ i*sheet u i : ℝ)*Complex.I) =
      wave (freq ξ 0*u.1+(freq ξ 1+freq ξ 2*u.1)*u.2) := by
    unfold wave; congr 2
    simp [Fin.sum_univ_succ,sheet,freq]; ring
  simp_rw [eq]
  rw [raw,integral_prod _ (phase_integrable _ _ _)]
  norm_num [rectangle,row,Complex.real_smul]

theorem freq_bound (ξ : Space 3) : ‖ξ‖ ≤ max |freq ξ 0| (max |freq ξ 1| |freq ξ 2|) := by
  have each (i : Fin 3) : ‖ξ i‖ ≤ |freq ξ i| := by
    simp only [freq,abs_mul,abs_neg,abs_of_nonneg Real.pi_pos.le,Real.norm_eq_abs]
    have h : 1 ≤ |(2:ℝ)| * Real.pi := by rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith [Real.pi_gt_three]
    exact le_mul_of_one_le_left (abs_nonneg _) h
  rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
  intro i; apply (each i).trans
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem input_decay (ξ : Space 3) (h : 1 ≤ ‖ξ‖) :
    ‖transform surface ξ‖ ≤ 32/Real.sqrt ‖ξ‖ := by
  rw [transform_surface,norm_mul]
  have q := rectangle_decay _ _ _ ‖ξ‖ h (freq_bound ξ)
  norm_num
  linarith [show 16*(2/Real.sqrt ‖ξ‖) = 32/Real.sqrt ‖ξ‖ by ring]
end OMA.CurvedSaddle

end
end

section
open OMA.S_mo_383561
noncomputable section
namespace OMA.CurvedSaddle
theorem finish : type_of% @OMA.S_mo_383561.main := by
  refine ⟨surface,height,surface_prob,surface_support,height_smooth,?_,⟨32,by norm_num,input_decay⟩,vertical⟩
  intro x hx
  rw [hess_formula]
  exact curvature_on_cube (hx 0).2 (hx 1).1 (hx 1).2 (hx 2).1
end OMA.CurvedSaddle

end
end

theorem OMA.solution : type_of% @OMA.S_mo_383561.main := by
  exact OMA.CurvedSaddle.finish
