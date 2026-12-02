import OMAStatements.S_mo_417348

open MeasureTheory OMA.S_mo_417348

private noncomputable def gaussPi (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, Real.exp (-(y i) ^ 2)

private lemma integrable_gaussPi : ∀ n : ℕ, Integrable (gaussPi n) (volume : Measure (Fin n → ℝ))
  | 0 => by
    have : gaussPi 0 = fun _ => (1 : ℝ) := by
      ext y
      simp [gaussPi]
    rw [this]
    exact integrable_const 1
  | n + 1 => by
    have h1 : Integrable (fun r : ℝ => Real.exp (-(r ^ 2))) volume := by
      simpa using integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1)
    have ih := integrable_gaussPi n
    have hprod :
        Integrable (fun p : ℝ × (Fin n → ℝ) => Real.exp (-(p.1 ^ 2)) * gaussPi n p.2)
          (volume.prod volume) :=
      h1.mul_prod ih
    have he := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hcomp :=
      (he.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurableEmbedding).mpr hprod
    have heq : gaussPi (n + 1) =
        (fun p : ℝ × (Fin n → ℝ) => Real.exp (-(p.1 ^ 2)) * gaussPi n p.2) ∘
          ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) := by
      ext y
      simp [gaussPi, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
    rw [heq]
    exact hcomp

private noncomputable def tanhFn (r : ℝ) : ℝ :=
  (Real.exp r - Real.exp (-r)) / (Real.exp r + Real.exp (-r))

private noncomputable def tanhDeriv (r : ℝ) : ℝ :=
  4 / (Real.exp r + Real.exp (-r)) ^ 2

private lemma contDiff_tanhFn : ContDiff ℝ ⊤ tanhFn := by
  unfold tanhFn
  refine (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div
    (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)) ?_
  intro r
  exact ne_of_gt (by positivity)

private lemma hasDerivAt_tanhFn (r : ℝ) : HasDerivAt tanhFn (tanhDeriv r) r := by
  have hneg : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-r)) r :=
    ((hasDerivAt_neg r).exp).congr_deriv (by ring)
  have h1 : HasDerivAt (fun x : ℝ => Real.exp x - Real.exp (-x)) (Real.exp r + Real.exp (-r)) r :=
    ((Real.hasDerivAt_exp r).sub hneg).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp x + Real.exp (-x)) (Real.exp r - Real.exp (-r)) r :=
    ((Real.hasDerivAt_exp r).add hneg).congr_deriv (by ring)
  have hden : Real.exp r + Real.exp (-r) ≠ 0 := ne_of_gt (by positivity)
  have hd := h1.div h2 hden
  have hnum :
      (Real.exp r + Real.exp (-r)) * (Real.exp r + Real.exp (-r)) -
        (Real.exp r - Real.exp (-r)) * (Real.exp r - Real.exp (-r)) = 4 := by
    have hexp : Real.exp r * Real.exp (-r) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  exact hd.congr_deriv (by unfold tanhDeriv; rw [hnum])

private lemma tanhFn_neg (r : ℝ) : tanhFn (-r) = -tanhFn r := by
  unfold tanhFn
  rw [neg_neg, add_comm (Real.exp (-r)) (Real.exp r)]
  ring

private lemma abs_tanhFn_le_one (r : ℝ) : |tanhFn r| ≤ 1 := by
  unfold tanhFn
  have hpos : 0 < Real.exp r + Real.exp (-r) := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
  constructor <;> linarith [Real.exp_pos r, Real.exp_pos (-r)]

private lemma tanhDeriv_pos (r : ℝ) : 0 < tanhDeriv r := by
  unfold tanhDeriv
  positivity

private lemma tanhDeriv_le_one (r : ℝ) : tanhDeriv r ≤ 1 := by
  unfold tanhDeriv
  have hpos : 0 < (Real.exp r + Real.exp (-r)) ^ 2 := by positivity
  rw [div_le_one hpos]
  have hexp : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [sq_nonneg (Real.exp r - Real.exp (-r))]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by
  intro hmain
  let W : Space → ℝ := gaussPi 3
  let k : Space → Space → ℝ := fun x t => W (x - t)
  let v : Space → Space := fun _ => Pi.single 0 1
  let f₁ : Space → ℝ := fun _ => 2
  let f₂ : Space → ℝ := fun u => 2 + tanhFn (u 0)
  have hW_pos : ∀ y : Space, 0 < W y := fun y =>
    Finset.prod_pos fun i _ => Real.exp_pos _
  have hk_pos : ∀ x t : Space, 0 < k x t := fun x t => hW_pos (x - t)
  obtain ⟨F, hF⟩ := hmain k v hk_pos
  have hW_int : Integrable W volume := integrable_gaussPi 3
  have hmul_int : ∀ (g : Space → ℝ) (C : ℝ), Continuous g → (∀ y, ‖g y‖ ≤ C) →
      Integrable (fun y => W y * g y) volume := by
    intro g C hg hC
    have h1 : Integrable (fun y => g y * W y) volume :=
      hW_int.bdd_mul hg.aestronglyMeasurable (Filter.Eventually.of_forall hC)
    simpa [mul_comm] using h1
  have hsub_int : ∀ (g : Space → ℝ), Integrable (fun y => W y * g y) volume →
      ∀ x : Space, Integrable (fun t => k x t * g (x - t)) volume := by
    intro g hg x
    have hmp := Measure.measurePreserving_sub_left (volume : Measure Space) x
    exact (hmp.integrable_comp_emb (Homeomorph.subLeft x).measurableEmbedding).mpr hg
  have hf1_diff : ContDiff ℝ ⊤ f₁ := contDiff_const
  have hf2_diff : ContDiff ℝ ⊤ f₂ :=
    contDiff_const.add (contDiff_tanhFn.comp (contDiff_apply ℝ ℝ 0))
  have hf1_pos : ∀ x, 0 < f₁ x := fun _ => by norm_num [f₁]
  have hf2_pos : ∀ x, 0 < f₂ x := fun x => by
    have h := (abs_le.mp (abs_tanhFn_le_one (x 0))).1
    dsimp [f₂]
    linarith
  have hdir1 : direction v f₁ = fun _ => 0 := by
    ext x
    simp [direction, f₁]
  have hdir2 : direction v f₂ = fun x => tanhDeriv (x 0) := by
    ext x
    unfold direction
    have hfun : (fun s : ℝ => f₂ (x + s • v x)) = fun s : ℝ => 2 + tanhFn (x 0 + s) := by
      ext s
      simp [f₂, v]
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ => 2 + tanhFn (x 0 + s)) (tanhDeriv (x 0)) 0 := by
      have hadd : HasDerivAt (fun s : ℝ => x 0 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
      have hcomp := (hasDerivAt_tanhFn (x 0 + 0)).comp (0 : ℝ) hadd
      simpa using hcomp.const_add (2 : ℝ)
    exact hd.deriv
  have hf1_int_y : Integrable (fun y => W y * f₁ y) volume :=
    hmul_int f₁ 2 continuous_const fun _ => by simp [f₁]
  have hf2_int_y : Integrable (fun y => W y * f₂ y) volume := by
    refine hmul_int f₂ 3 (continuous_const.add (contDiff_tanhFn.continuous.comp (continuous_apply 0))) ?_
    intro y
    rw [Real.norm_eq_abs]
    have h := abs_le.mp (abs_tanhFn_le_one (y 0))
    rw [abs_le]
    dsimp [f₂]
    constructor <;> linarith
  have hdir1_int_y : Integrable (fun y => W y * direction v f₁ y) volume := by
    rw [hdir1]
    simp
  have hdir2_int_y : Integrable (fun y => W y * direction v f₂ y) volume := by
    rw [hdir2]
    refine hmul_int (fun y => tanhDeriv (y 0)) 1 ?_ ?_
    · unfold tanhDeriv
      refine continuous_const.div ?_ (fun y => ne_of_gt (by positivity))
      exact ((Real.continuous_exp.comp (continuous_apply 0)).add
        (Real.continuous_exp.comp (continuous_neg.comp (continuous_apply 0)))).pow 2
    · intro y
      rw [Real.norm_eq_abs, abs_of_pos (tanhDeriv_pos (y 0))]
      exact tanhDeriv_le_one (y 0)
  have hEq1 := hF f₁ hf1_diff hf1_pos (hsub_int f₁ hf1_int_y) (hsub_int _ hdir1_int_y)
  have hEq2 := hF f₂ hf2_diff hf2_pos (hsub_int f₂ hf2_int_y) (hsub_int _ hdir2_int_y)
  have hodd_int : Integrable (fun y : Space => W y * tanhFn (y 0)) volume := by
    refine hmul_int (fun y => tanhFn (y 0)) 1 (contDiff_tanhFn.continuous.comp (continuous_apply 0)) ?_
    intro y
    rw [Real.norm_eq_abs]
    exact abs_tanhFn_le_one (y 0)
  have hodd_zero : ∫ y : Space, W y * tanhFn (y 0) = 0 := by
    have hneg : ∫ y : Space, W (-y) * tanhFn ((-y) 0) = ∫ y : Space, W y * tanhFn (y 0) :=
      MeasureTheory.integral_neg_eq_self (fun y : Space => W y * tanhFn (y 0)) volume
    have hW_neg : ∀ y : Space, W (-y) = W y := by
      intro y
      simp [W, gaussPi]
    have hfn : (fun y : Space => W (-y) * tanhFn ((-y) 0)) =
        fun y : Space => -(W y * tanhFn (y 0)) := by
      ext y
      rw [hW_neg y, Pi.neg_apply, tanhFn_neg, mul_neg]
    rw [hfn, integral_neg] at hneg
    linarith
  have htrans_eq : transform k f₁ = transform k f₂ := by
    ext x
    unfold transform
    have h1 : ∫ t : Space, k x t * f₁ (x - t) = ∫ y : Space, W y * f₁ y :=
      MeasureTheory.integral_sub_left_eq_self (fun y : Space => W y * f₁ y) volume x
    have h2 : ∫ t : Space, k x t * f₂ (x - t) = ∫ y : Space, W y * f₂ y :=
      MeasureTheory.integral_sub_left_eq_self (fun y : Space => W y * f₂ y) volume x
    rw [h1, h2]
    have hsplit : (fun y : Space => W y * f₂ y) =
        fun y : Space => W y * f₁ y + W y * tanhFn (y 0) := by
      ext y
      dsimp [f₁, f₂]
      ring
    rw [hsplit, integral_add hf1_int_y hodd_int, hodd_zero, add_zero]
  have hdir_eq : transform k (direction v f₁) 0 = transform k (direction v f₂) 0 := by
    have : transform k (direction v f₁) = transform k (direction v f₂) := by
      rw [← hEq1, ← hEq2, htrans_eq]
    exact congrFun this 0
  have hlhs : transform k (direction v f₁) 0 = 0 := by
    simp [transform, hdir1]
  have hrhs_pos : 0 < transform k (direction v f₂) 0 := by
    unfold transform
    have hsub : ∫ t : Space, k 0 t * direction v f₂ (0 - t) =
        ∫ y : Space, W y * direction v f₂ y :=
      MeasureTheory.integral_sub_left_eq_self (fun y : Space => W y * direction v f₂ y) volume 0
    rw [hsub]
    have hpos_all : ∀ y : Space, 0 < W y * direction v f₂ y := by
      intro y
      rw [hdir2]
      exact mul_pos (hW_pos y) (tanhDeriv_pos (y 0))
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y => le_of_lt (hpos_all y)) hdir2_int_y]
    have hsupp : Function.support (fun y : Space => W y * direction v f₂ y) = Set.univ := by
      ext y
      exact ⟨fun _ => trivial, fun _ => (hpos_all y).ne'⟩
    rw [hsupp]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  linarith
