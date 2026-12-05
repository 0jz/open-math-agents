import OMAStatements.S_mo_269433

namespace OMA.Mo269433Aux

open scoped ContDiff Topology
open Filter Set

abbrev E := EuclideanSpace ℝ (Fin 1)

noncomputable def p : E →L[ℝ] ℝ := EuclideanSpace.proj 0

noncomputable def e : E := EuclideanSpace.single 0 1

@[local simp] lemma p_e : p e = 1 := by simp [p, e]

lemma norm_coord (x : E) : ‖x‖ = |p x| := by
  have h : ‖x‖ ^ 2 = (p x) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, p]
  nlinarith [sq_abs (p x), norm_nonneg x, abs_nonneg (p x)]

lemma inner_coord (x y : E) : inner ℝ x y = p x * p y := by
  simp [PiLp.inner_apply, p, mul_comm]

lemma action (a : ℝ) (v : E) :
    Matrix.toEuclideanLin (Matrix.of (fun _ _ : Fin 1 => a)) v = a • v := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ => a)
  apply PiLp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change (((Matrix.toLpLin 2 2) M) v).ofLp 0 = _
  rw [Matrix.ofLp_toLpLin 2 2 M v]
  simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

lemma omega_nhds {x : E} (h : x ≠ 0) : {y : E | y ≠ 0} ∈ 𝓝 x :=
  isOpen_ne.mem_nhds h

lemma pos_nhds {x : E} (h : 0 < p x) : ∀ᶠ y in 𝓝 x, 0 < p y :=
  (isOpen_lt continuous_const p.continuous).mem_nhds h

lemma grad_pos {x : E} (h : 0 < p x) :
    gradientWithin (fun y : E => dist y 0) {y | y ≠ 0} x = e := by
  have hx : x ≠ 0 := by
    intro he
    simp [he] at h
  have heq : (fun y : E => dist y 0) =ᶠ[𝓝 x] p := by
    filter_upwards [pos_nhds h] with y hy
    rw [dist_zero_right, norm_coord, abs_of_pos hy]
  have hd : HasFDerivAt (fun y : E => dist y 0) p x :=
    p.hasFDerivAt.congr_of_eventuallyEq heq
  have hh := inner_gradientWithin_left (𝕜 := ℝ) (f := fun y : E => dist y 0)
    (s := {y | y ≠ 0}) (x := x) (y := e)
  rw [fderivWithin_of_mem_nhds (omega_nhds hx), hd.fderiv, inner_coord, p_e, mul_one] at hh
  apply PiLp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact hh

noncomputable def a (k : ℝ) (x : E) : ℝ := 2 + Real.sin (k * (p x - 1))

noncomputable def A (k : ℝ) (x : E) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of (fun _ _ => a k x)

lemma smooth (k : ℝ) (i j : Fin 1) : ContDiff ℝ ∞ (fun x => A k x i j) := by
  change ContDiff ℝ ∞ (fun x => 2 + Real.sin (k * (p x - 1)))
  fun_prop

lemma symm (k : ℝ) (x : E) : Matrix.IsSymm (A k x) := by
  ext i j
  rfl

lemma act (k : ℝ) (x v : E) : Matrix.toEuclideanLin (A k x) v = a k x • v :=
  action (a k x) v

lemma upper (k : ℝ) (x v w : E) :
    inner ℝ v (Matrix.toEuclideanLin (A k x) w) ≤ 3 * ‖v‖ * ‖w‖ := by
  have h₁ : 1 ≤ a k x := by unfold a; linarith [Real.neg_one_le_sin (k * (p x - 1))]
  have h₃ : a k x ≤ 3 := by unfold a; linarith [Real.sin_le_one (k * (p x - 1))]
  rw [act, real_inner_smul_right]
  calc
    a k x * inner ℝ v w ≤ a k x * (‖v‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm v w) (by linarith)
    _ ≤ 3 * ‖v‖ * ‖w‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right h₃ (by positivity)

lemma lower (k : ℝ) (x v : E) :
    1 * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanLin (A k x) v) := by
  have h₁ : 1 ≤ a k x := by unfold a; linarith [Real.neg_one_le_sin (k * (p x - 1))]
  rw [act, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)

lemma op_at (k : ℝ) (he : e ≠ 0) :
    OMA.S_mo_269433.ellipticOp {y | y ≠ 0} (A k) (fun y => dist y 0) e = k := by
  have hp : 0 < p e := by simp
  have hd : HasFDerivAt (a k) (k • p) e := by
    change HasFDerivAt (fun x => 2 + Real.sin (k * (p x - 1))) (k • p) e
    have h := (((p.hasFDerivAt (x := e)).sub_const 1).const_mul k).sin.const_add 2
    simpa using h
  have heq :
      (fun y => Matrix.toEuclideanLin (A k y) (gradientWithin (fun z => dist z 0) {z | z ≠ 0} y))
        =ᶠ[𝓝 e] (fun y => a k y • e) := by
    filter_upwards [pos_nhds hp] with y hy
    rw [grad_pos hy, act]
  have hv := (hd.smul_const e).congr_of_eventuallyEq heq
  unfold OMA.S_mo_269433.ellipticOp
  rw [fderivWithin_of_mem_nhds (omega_nhds he), hv.fderiv]
  change LinearMap.trace ℝ E ((k • p).toLinearMap.smulRight e) = k
  simp [LinearMap.trace_smulRight]

end OMA.Mo269433Aux

open OMA.Mo269433Aux in
theorem OMA.solution : type_of% @OMA.S_mo_269433.main := by
  intro h
  obtain ⟨K₁, K₂, hK⟩ := h 1 1 3 (by norm_num) (by norm_num) (by norm_num)
  have he : e ≠ 0 := by
    intro hzero
    have hp := congrArg p hzero
    norm_num [p_e] at hp
  let k := K₁ + K₂ + 1
  have hk := hK (A k) (smooth k) (symm k) (upper k) (lower k) e he
  rw [op_at k he, dist_zero_right, norm_coord, p_e, abs_one, div_one] at hk
  dsimp [k] at hk
  linarith