import OMAStatements.S_mo_218279

open scoped Matrix Matrix.Norms.Operator
open Matrix NormedSpace
namespace OMA.S_mo_218279

noncomputable def quat (a : ℝ) (x : Vec₃) : Mat₂ := (a : ℂ) • (1 : Mat₂) + purePauli x
lemma quat_one : quat 1 0 = 1 := by simp [quat, purePauli]
lemma quat_pure (x : Vec₃) : quat 0 x = purePauli x := by simp [quat]
lemma pure_zero : purePauli 0 = 0 := by simp [purePauli]
lemma quat_mul (a b : ℝ) (x y : Vec₃) : quat a x * quat b y = quat (a*b - x ⬝ᵥ y) (a • y + b • x + crossProduct x y) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quat, purePauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
      dotProduct, crossProduct, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im] <;> ring
lemma quat_star (a : ℝ) (x : Vec₃) : (quat a x).conjTranspose = quat a (-x) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quat, purePauli, pauliX, pauliY, pauliZ, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
lemma quat_det (a : ℝ) (x : Vec₃) : (quat a x).det = ((a^2 + x ⬝ᵥ x : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;>
    simp [quat, purePauli, pauliX, pauliY, pauliZ, Fin.sum_univ_succ, dotProduct, pow_two,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.sub_re, Complex.sub_im] <;> ring
lemma quat_unit (a : ℝ) (x : Vec₃) (h : a^2 + x ⬝ᵥ x = 1) :
    quat a x * (quat a x)ᴴ = 1 ∧ (quat a x)ᴴ * quat a x = 1 ∧ (quat a x).det = 1 := by
  have H (y : Vec₃) (hy : a^2 + y ⬝ᵥ y = 1) : quat a y * quat a (-y) = 1 := by
    rw [quat_mul, ← quat_one]
    congr 1
    · simp [pow_two, dotProduct, Fin.sum_univ_succ] at hy ⊢
      linear_combination hy
    · funext i
      fin_cases i <;> simp [crossProduct] <;> ring
  refine ⟨?_, ?_, by rw [quat_det, h, Complex.ofReal_one]⟩
  · rw [quat_star]; exact H x h
  · rw [quat_star]
    simpa only [neg_neg] using H (-x) (by simpa [dotProduct, Fin.sum_univ_succ] using h)
lemma pure_smul (a : ℝ) (x : Vec₃) : purePauli (a • x) = (a : ℂ) • purePauli x := by
  simp only [purePauli, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_add, smul_smul, mul_left_comm]
lemma pure_add (x y : Vec₃) : purePauli (x + y) = purePauli x + purePauli y := by
  simp [purePauli, add_smul, smul_add]; abel

lemma length_sq (x : Vec₃) : length3 x ^ 2 = x ⬝ᵥ x := by
  rw [length3, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, pow_two]
lemma length_nonneg (x : Vec₃) : 0 ≤ length3 x := norm_nonneg _
lemma length_pos {x : Vec₃} (hx : x ≠ 0) : 0 < length3 x := by
  apply norm_pos_iff.mpr
  exact fun h => hx ((WithLp.toLp_injective 2) h)
lemma length_of_sq {x : Vec₃} {r : ℝ} (hr : 0 ≤ r) (h : x ⬝ᵥ x = r^2) : length3 x = r := by
  nlinarith only [length_sq x, length_nonneg x, hr, h, mul_nonneg (length_nonneg x) hr]
lemma dot_scale (a b : ℝ) (x y : Vec₃) : (a • x) ⬝ᵥ (b • y) = a*b*(x ⬝ᵥ y) := by
  simp [dotProduct, Fin.sum_univ_succ]; ring
lemma dot_self_zero {x : Vec₃} (h : x ⬝ᵥ x ≤ 0) : x = 0 := by
  by_contra hn
  rw [← length_sq] at h
  exact (not_lt_of_ge h) (pow_pos (length_pos hn) 2)
lemma unit_unit {x : Vec₃} (hx : x ≠ 0) : unit3 x ⬝ᵥ unit3 x = 1 := by
  rw [unit3, dot_scale, ← length_sq]
  field_simp [(length_pos hx).ne']
lemma unit_restore (x : Vec₃) : length3 x • unit3 x = x := by
  by_cases h : x = 0
  · simp [h, unit3]
  · rw [unit3, smul_smul, mul_inv_cancel₀ (length_pos h).ne', one_smul]
lemma dot_add_bound (u v : Vec₃) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) : |u ⬝ᵥ v| ≤ 1 := by
  have h₁ : 0 ≤ (u+v) ⬝ᵥ (u+v) := by rw [←length_sq]; positivity
  have h₂ : 0 ≤ (u-v) ⬝ᵥ (u-v) := by rw [←length_sq]; positivity
  simp [dotProduct, Fin.sum_univ_succ] at *
  exact abs_le.mpr ⟨by nlinarith only [h₁,hu,hv], by nlinarith only [h₂,hu,hv]⟩
lemma perp_good {x : Vec₃} (hx : x ⬝ᵥ x = 1) :
    perpendicular3 x ⬝ᵥ perpendicular3 x = 1 ∧ perpendicular3 x ⬝ᵥ x = 0 := by
  let t := crossProduct x ![1,0,0]
  let t' := crossProduct x ![0,1,0]
  have hh : t = 0 → t' ≠ 0 := by
    intro ht ht'
    have h₁ := congrFun ht 1
    have h₂ := congrFun ht 2
    have h₃ := congrFun ht' 2
    simp [t, t', crossProduct] at h₁ h₂ h₃
    simp [dotProduct, Fin.sum_univ_succ, h₁, h₂, h₃] at hx
  have orth (y : Vec₃) : (crossProduct x y) ⬝ᵥ x = 0 := by
    simp [dotProduct, Fin.sum_univ_succ, crossProduct]; ring
  have osc (y : Vec₃) (hy : y ≠ 0) (ho : y ⬝ᵥ x = 0) :
      unit3 y ⬝ᵥ unit3 y = 1 ∧ unit3 y ⬝ᵥ x = 0 := by
    refine ⟨unit_unit hy, ?_⟩
    simp [unit3, dotProduct, Fin.sum_univ_succ] at *
    linear_combination (length3 y)⁻¹ * ho
  let p := unit3 (if t ⬝ᵥ t ≤ 0 then t' else t)
  change p ⬝ᵥ p = 1 ∧ p ⬝ᵥ x = 0
  by_cases ht : t ⬝ᵥ t ≤ 0
  · simpa only [p, if_pos ht] using osc t' (hh (dot_self_zero ht)) (orth _)
  · simpa only [p, if_neg ht] using osc t (by intro he; simp [he] at ht) (orth _)
lemma dot_cross_sq (u v : Vec₃) : (crossProduct u v) ⬝ᵥ (crossProduct u v) = (u ⬝ᵥ u)*(v ⬝ᵥ v) - (u ⬝ᵥ v)^2 := by
  simp [dotProduct, crossProduct, Fin.sum_univ_succ]; ring
lemma rot_nonop (u v : Vec₃) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (z : ℝ) :
    quat ((1+u ⬝ᵥ v)*z) (z • crossProduct u v) * purePauli u =
      purePauli v * quat ((1+u ⬝ᵥ v)*z) (z • crossProduct u v) := by
  rw [← quat_pure u, ← quat_pure v, quat_mul, quat_mul]
  congr 1
  · simp [dotProduct, crossProduct, Fin.sum_univ_succ]; ring
  · funext i
    simp [dotProduct, Fin.sum_univ_succ] at hu hv
    fin_cases i <;> simp [dotProduct, crossProduct, Fin.sum_univ_succ]
    · linear_combination z * v 0 * hu - z * u 0 * hv
    · linear_combination z * v 1 * hu - z * u 1 * hv
    · linear_combination z * v 2 * hu - z * u 2 * hv
lemma rot_op (u w : Vec₃) (h : w ⬝ᵥ u = 0) : quat 0 w * purePauli u = purePauli (-u) * quat 0 w := by
  rw [← quat_pure u, ← quat_pure (-u), quat_mul, quat_mul]
  congr 1
  · simp [dotProduct, Fin.sum_univ_succ] at h ⊢
    linear_combination -2 * h
  · funext i
    fin_cases i <;> simp [crossProduct] <;> ring
lemma antipodal (u v : Vec₃) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (h : u ⬝ᵥ v ≤ -1) : v = -u := by
  have hz : (u+v) ⬝ᵥ (u+v) ≤ 0 := by
    simp [dotProduct, Fin.sum_univ_succ] at *
    nlinarith only [hu,hv,h]
  have he := dot_self_zero hz
  calc
    v = (u+v)-u := by abel
    _ = -u := by rw [he, zero_sub]
lemma rot_norm (u v : Vec₃) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hd : -1 < u ⬝ᵥ v) :
    let d := u ⬝ᵥ v
    let k := Real.sqrt (2*(1+d))
    (((1+d)/k)^2 + (k⁻¹ • crossProduct u v) ⬝ᵥ (k⁻¹ • crossProduct u v)) = 1 := by
  dsimp only
  rw [dot_scale, dot_cross_sq, hu, hv]
  let d := u ⬝ᵥ v
  let k := Real.sqrt (2*(1+d))
  change ((1+d)/k)^2+k⁻¹*k⁻¹*(1*1-d^2) = 1
  calc
    _ = ((1+d)^2+(1-d^2))/k^2 := by rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring
    _ = 1 := by
      have hp : 0 < 2*(1+d) := by change -1 < d at hd; linarith
      rw [show k^2 = 2*(1+d) from Real.sq_sqrt hp.le]
      apply (div_eq_iff hp.ne').2
      ring

lemma rotate_good {x y : Vec₃} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : length3 x = length3 y) :
    let R := rotateTo x y
    R * Rᴴ = 1 ∧ R.det = 1 ∧ R * purePauli x * Rᴴ = purePauli y := by
  dsimp only
  let u := unit3 x
  let v := unit3 y
  have hu : u ⬝ᵥ u = 1 := unit_unit hx
  have hv : v ⬝ᵥ v = 1 := unit_unit hy
  have lift (R : Mat₂) (hR : Rᴴ * R = 1) (he : R * purePauli u = purePauli v * R) :
      R * purePauli x * Rᴴ = purePauli y := by
    have hR' : R * Rᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hR)
    calc
      _ = R * purePauli (length3 x • u) * Rᴴ := by rw [unit_restore x]
      _ = purePauli (length3 x • v) := by
        rw [pure_smul, pure_smul, Matrix.mul_smul, Matrix.smul_mul, he, mul_assoc, hR', mul_one]
      _ = purePauli y := by rw [hxy, unit_restore y]
  by_cases hd : u ⬝ᵥ v ≤ -1
  · let w := perpendicular3 u
    have hr : rotateTo x y = quat 0 w := by unfold rotateTo; dsimp only; rw [if_pos hd, quat_pure]
    obtain ⟨hw,ho⟩ := perp_good hu
    obtain ⟨h1,h2,h3⟩ := quat_unit 0 w (by simpa using hw)
    rw [hr]
    refine ⟨h1,h3,lift _ h2 ?_⟩
    have h := rot_op u w ho
    rwa [← antipodal u v hu hv hd] at h
  · let k := Real.sqrt (2*(1+u ⬝ᵥ v))
    have hr : rotateTo x y = quat ((1+u ⬝ᵥ v)/k) (k⁻¹ • crossProduct u v) := by
      unfold rotateTo; dsimp only; rw [if_neg hd]; rfl
    rw [hr]
    obtain ⟨h1,h2,h3⟩ := quat_unit _ _ (rot_norm u v hu hv (lt_of_not_ge hd))
    refine ⟨h1,h3,lift _ h2 ?_⟩
    simpa only [div_eq_mul_inv] using rot_nonop u v hu hv k⁻¹

noncomputable def quatHom (u : Vec₃) (hu : u ⬝ᵥ u = 1) : ℂ →+* Mat₂ where
  toFun z := quat z.re (z.im • u)
  map_zero' := by simp [quat, purePauli]
  map_one' := by simpa using quat_one
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, add_smul, Complex.ofReal_add, pure_add, quat]
    abel
  map_mul' z w := by
    rw [quat_mul, Complex.mul_re, Complex.mul_im, dot_scale, hu, mul_one]
    congr 1
    funext i
    fin_cases i <;> simp [crossProduct] <;> ring
lemma real_trig (r : ℝ) : (Complex.cos (r : ℂ)).re = Real.cos r ∧ (Complex.sin (r : ℂ)).re = Real.sin r := by
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact ⟨rfl,rfl⟩
lemma exp_pure_scale (u : Vec₃) (hu : u ⬝ᵥ u = 1) (r : ℝ) :
    exp (purePauli (r • u)) = quat (Real.cos r) (Real.sin r • u) := by
  let f := quatHom u hu
  have hf : Continuous f := by
    change Continuous (fun z : ℂ => quat z.re (z.im • u))
    simp only [quat, pure_smul]
    fun_prop
  have h := (NormedSpace.map_exp f hf ((r : ℂ)*Complex.I)).symm
  change exp (quat (((r : ℂ)*Complex.I).re) (((r : ℂ)*Complex.I).im • u)) =
    quat (exp ((r : ℂ)*Complex.I)).re ((exp ((r : ℂ)*Complex.I)).im • u) at h
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I] at h
  simpa [Complex.mul_re, Complex.mul_im, quat_pure, (real_trig r).1, (real_trig r).2] using h

lemma first_ge (p l : ℝ) : l ≤ firstAngle p l := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h := Int.le_ceil ((l-p)/(2*Real.pi))
  have h' := (div_le_iff₀ hp).mp h
  unfold firstAngle
  linarith
lemma first_le (p l : ℝ) (k : ℤ) (h : l ≤ p + (k : ℝ) * (2*Real.pi)) :
    firstAngle p l ≤ p + (k : ℝ) * (2*Real.pi) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h' : (l-p)/(2*Real.pi) ≤ (k : ℝ) := (div_le_iff₀ hp).2 (by linarith)
  have hk : (Int.ceil ((l-p)/(2*Real.pi)) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Int.ceil_le.mpr h')
  unfold firstAngle
  linarith [mul_le_mul_of_nonneg_right hk hp.le]
lemma cos_first (p l : ℝ) : Real.cos (firstAngle p l) = Real.cos p := by
  dsimp only [firstAngle]
  rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
lemma cos_roots (x y : ℝ) (h : Real.cos x = Real.cos y) :
    ∃ k : ℤ, x = y + (k : ℝ) * (2*Real.pi) ∨ x = -y + (k : ℝ) * (2*Real.pi) := by
  have hs := Real.cos_sub_cos x y
  rw [h, sub_self] at hs
  have hz : Real.sin ((x+y)/2) = 0 ∨ Real.sin ((x-y)/2) = 0 := by
    have h' : -2 * Real.sin ((x+y)/2) * Real.sin ((x-y)/2) = 0 := by linarith only [hs]
    simpa using h'
  rcases hz with hz | hz
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hz
    exact ⟨k, Or.inr (by linarith)⟩
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hz
    exact ⟨k, Or.inl (by linarith)⟩
lemma angle_bounds (r s d : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : |d| ≤ 1) :
    let c := ((1+d)*Real.cos (r+s) + (1-d)*Real.cos (r-s))/2
    let p := Real.arccos c
    let L := min (firstAngle p |r-s|) (firstAngle (-p) |r-s|)
    |r-s| ≤ L ∧ L ≤ r+s ∧ Real.cos L = c := by
  dsimp only
  let c := ((1+d)*Real.cos (r+s) + (1-d)*Real.cos (r-s))/2
  let p := Real.arccos c
  let l := |r-s|
  have hl : l ≤ r+s := by dsimp [l]; rw [abs_le]; constructor <;> linarith
  have hd₁ : 0 ≤ 1+d := by linarith [(abs_le.mp hd).1]
  have hd₂ : 0 ≤ 1-d := by linarith [(abs_le.mp hd).2]
  have he : Real.cos l = Real.cos (r-s) := Real.cos_abs _
  have hm : min (Real.cos l) (Real.cos (r+s)) ≤ c := by
    dsimp [c]; rw [← he]
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_left (Real.cos l) (Real.cos (r+s))) hd₂,
      mul_le_mul_of_nonneg_left (min_le_right (Real.cos l) (Real.cos (r+s))) hd₁]
  have hM : c ≤ max (Real.cos l) (Real.cos (r+s)) := by
    dsimp [c]; rw [← he]
    nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (Real.cos l) (Real.cos (r+s))) hd₂,
      mul_le_mul_of_nonneg_left (le_max_right (Real.cos l) (Real.cos (r+s))) hd₁]
  obtain ⟨t, ht, hc⟩ : ∃ t ∈ Set.Icc l (r+s), Real.cos t = c := by
    by_cases h : Real.cos l ≤ Real.cos (r+s)
    · exact intermediate_value_Icc hl Real.continuous_cos.continuousOn
        ⟨by simpa [min_eq_left h] using hm, by simpa [max_eq_right h] using hM⟩
    · have h' := le_of_not_ge h
      exact intermediate_value_Icc' hl Real.continuous_cos.continuousOn
        ⟨by simpa [min_eq_right h'] using hm, by simpa [max_eq_left h'] using hM⟩
  have hp : Real.cos p = c := Real.cos_arccos (hc ▸ Real.neg_one_le_cos t) (hc ▸ Real.cos_le_one t)
  change l ≤ min (firstAngle p l) (firstAngle (-p) l) ∧ _
  refine ⟨le_min (first_ge _ _) (first_ge _ _), ?_, ?_⟩
  · obtain ⟨k, hk | hk⟩ := cos_roots t p (hc.trans hp.symm)
    · exact (min_le_left _ _).trans (((first_le p l k (hk ▸ ht.1)).trans_eq hk.symm).trans ht.2)
    · exact (min_le_right _ _).trans (((first_le (-p) l k (hk ▸ ht.1)).trans_eq hk.symm).trans ht.2)
  · by_cases h : firstAngle p l ≤ firstAngle (-p) l
    · rw [min_eq_left h, cos_first, hp]
    · rw [min_eq_right (le_of_not_ge h), cos_first, Real.cos_neg, hp]

lemma square_combo (a b : ℝ) (n v : Vec₃) (hn : n ⬝ᵥ n = 1) (hv : v ⬝ᵥ v = 1) (ho : v ⬝ᵥ n = 0) :
    (a • n + b • v) ⬝ᵥ (a • n + b • v) = a^2 + b^2 := by
  simp [dotProduct, Fin.sum_univ_succ] at hn hv ho ⊢
  linear_combination a^2 * hn + b^2 * hv + 2*a*b*ho
lemma triangle_targets (r s L : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hL : 0 < L)
    (hlo : |r-s| ≤ L) (hhi : L ≤ r+s) (n v : Vec₃) (hn : n ⬝ᵥ n = 1) (hv : v ⬝ᵥ v = 1) (ho : v ⬝ᵥ n = 0) :
    let h := (L^2 + r^2 - s^2) / (2*L)
    let p := h • n + Real.sqrt (r^2 - h^2) • v
    length3 p = r ∧ length3 (L • n - p) = s := by
  dsimp only
  let h := (L^2 + r^2 - s^2) / (2*L)
  let b := Real.sqrt (r^2 - h^2)
  have hh : h * (2*L) = L^2+r^2-s^2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨hl, hl'⟩ := abs_le.mp hlo
  have h₁ : h ≤ r := by
    apply (div_le_iff₀ (by positivity : 0 < 2*L)).2
    nlinarith only [mul_nonneg (show 0 ≤ s-(L-r) by linarith) (show 0 ≤ s+(L-r) by linarith)]
  have h₂ : -r ≤ h := by
    apply (le_div_iff₀ (by positivity : 0 < 2*L)).2
    nlinarith only [mul_nonneg (show 0 ≤ L+r-s by linarith) (show 0 ≤ L+r+s by linarith)]
  have hb : b^2 = r^2-h^2 := Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ r+h by linarith)])
  change length3 (h • n + b • v) = r ∧ length3 (L • n - (h • n + b • v)) = s
  constructor
  · apply length_of_sq hr
    rw [square_combo _ _ _ _ hn hv ho, hb]; ring
  · have he : L • n - (h • n + b • v) = (L-h) • n + (-b) • v := by module
    rw [he]
    apply length_of_sq hs
    rw [square_combo _ _ _ _ hn hv ho]
    nlinarith only [hh,hb]
lemma axis_good (L : ℝ) (q : Vec₃) (hq : q ⬝ᵥ q = (Real.sin L)^2) :
    let n : Vec₃ := if q ⬝ᵥ q ≤ 0 then ![1,0,0] else (Real.sin L)⁻¹ • q
    n ⬝ᵥ n = 1 ∧ Real.sin L • n = q := by
  dsimp only
  split
  · rename_i h
    have hz : Real.sin L = 0 := by nlinarith [sq_nonneg (Real.sin L)]
    refine ⟨by norm_num [dotProduct, Fin.sum_univ_succ], ?_⟩
    rw [hz, zero_smul, dot_self_zero h]
  · rename_i h
    have hz : Real.sin L ≠ 0 := by intro he; simp [hq, he] at h
    refine ⟨?_, by rw [smul_smul, mul_inv_cancel₀ hz, one_smul]⟩
    rw [dot_scale, hq]
    field_simp [hz]

noncomputable def pairC (r s d : ℝ) : ℝ := ((1+d)*Real.cos (r+s)+(1-d)*Real.cos (r-s))/2
noncomputable def pairQ (r s : ℝ) (u v : Vec₃) : Vec₃ :=
  (Real.sin (r+s)/2) • (u+v) + (Real.sin (r-s)/2) • (u-v) +
    ((Real.cos (r-s)-Real.cos (r+s))/2) • crossProduct u v
lemma quat_trig_unit (r : ℝ) (u : Vec₃) (hu : u ⬝ᵥ u = 1) :
    (quat (Real.cos r) (Real.sin r • u)).det = 1 := by
  rw [quat_det, dot_scale, hu, mul_one]
  have he : Real.cos r ^ 2 + Real.sin r * Real.sin r = 1 := by nlinarith [Real.sin_sq_add_cos_sq r]
  rw [he, Complex.ofReal_one]
lemma quat_product (r s : ℝ) (u v : Vec₃) :
    quat (Real.cos r) (Real.sin r • u) * quat (Real.cos s) (Real.sin s • v) =
      quat (pairC r s (u ⬝ᵥ v)) (pairQ r s u v) := by
  rw [quat_mul, dot_scale]
  congr 1
  · simp only [pairC, Real.cos_add, Real.cos_sub]; ring
  · funext i
    fin_cases i <;> simp [pairQ, crossProduct, Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub] <;> ring

abbrev Good (U : Mat₂) : Prop := U * Uᴴ = 1 ∧ U.det = 1

set_option maxHeartbeats 1000000 in
lemma block_good (x y : Vec₃) (hx : x ≠ 0) (hy : y ≠ 0) :
    let U := (blockConjugators x y).1
    let V := (blockConjugators x y).2
    Good U ∧ Good V ∧ exp (purePauli x) * exp (purePauli y) =
      exp (U * purePauli x * Uᴴ + V * purePauli y * Vᴴ) := by
  dsimp only
  let r := length3 x
  let s := length3 y
  let u := unit3 x
  let v := unit3 y
  let d := u ⬝ᵥ v
  let c := pairC r s d
  let q := pairQ r s u v
  let L := min (firstAngle (Real.arccos c) |r-s|) (firstAngle (-Real.arccos c) |r-s|)
  let n : Vec₃ := if q ⬝ᵥ q ≤ 0 then ![1,0,0] else (Real.sin L)⁻¹ • q
  let h := (L^2+r^2-s^2)/(2*L)
  let p := h • n + Real.sqrt (r^2-h^2) • perpendicular3 n
  have hr : 0 < r := length_pos hx
  have hs : 0 < s := length_pos hy
  have hu : u ⬝ᵥ u = 1 := unit_unit hx
  have hv : v ⬝ᵥ v = 1 := unit_unit hy
  have hprod : exp (purePauli x) * exp (purePauli y) = quat c q := by
    have hx' := exp_pure_scale u hu r
    have hy' := exp_pure_scale v hv s
    change exp (purePauli (length3 x • unit3 x)) = _ at hx'
    change exp (purePauli (length3 y • unit3 y)) = _ at hy'
    rw [unit_restore] at hx' hy'
    rw [hx',hy']
    exact quat_product r s u v
  have hcs : Real.cos L = c := (angle_bounds r s d hr.le hs.le (dot_add_bound u v hu hv)).2.2
  have hlo : |r-s| ≤ L := (angle_bounds r s d hr.le hs.le (dot_add_bound u v hu hv)).1
  have hhi : L ≤ r+s := (angle_bounds r s d hr.le hs.le (dot_add_bound u v hu hv)).2.1
  have hq : q ⬝ᵥ q = Real.sin L ^ 2 := by
    have hd := congrArg Matrix.det (quat_product r s u v)
    change (_ * _ : Mat₂).det = (quat c q).det at hd
    rw [Matrix.det_mul, quat_trig_unit r u hu, quat_trig_unit s v hv, mul_one, quat_det] at hd
    have he : 1 = c^2+q ⬝ᵥ q := congrArg Complex.re hd
    nlinarith only [he, Real.sin_sq_add_cos_sq L,
      show Real.cos L ^ 2 = c^2 from congrArg (fun t : ℝ => t^2) hcs]
  have hab : blockConjugators x y = if L ≤ 0 then (1, rotateTo y (-x)) else (rotateTo x p, rotateTo y (L • n - p)) := rfl
  rw [hab, hprod]
  by_cases hz : L ≤ 0
  · rw [if_pos hz]
    have hzero : L = 0 := le_antisymm hz ((abs_nonneg _).trans hlo)
    have hrs : r = s := by linarith [le_abs_self (r-s), neg_le_abs (r-s)]
    have hneg : length3 (-x) = r := by
      apply length_of_sq hr.le
      simpa [dotProduct, Fin.sum_univ_succ] using (length_sq x).symm
    obtain ⟨H1,H2,H3⟩ := rotate_good hy (neg_ne_zero.mpr hx) (hrs.symm.trans hneg.symm)
    refine ⟨by simp [Good], ⟨H1,H2⟩, ?_⟩
    change quat c q = exp ((1 : Mat₂)*purePauli x*(1 : Mat₂)ᴴ + _)
    rw [one_mul, Matrix.conjTranspose_one, mul_one, H3, ← pure_add, add_neg_cancel, pure_zero, NormedSpace.exp_zero]
    rw [hzero, Real.cos_zero] at hcs
    rw [hzero, Real.sin_zero] at hq
    have hqz : q = 0 := dot_self_zero (by rw [hq]; norm_num)
    rw [← hcs, hqz, quat_one]
  · rw [if_neg hz]
    obtain ⟨hn, hnq⟩ := axis_good L q hq
    obtain ⟨hp,ht⟩ := triangle_targets r s L hr.le hs.le (lt_of_not_ge hz) hlo hhi n _ hn (perp_good hn).1 (perp_good hn).2
    have nz (a : Vec₃) (ha : 0 < length3 a) : a ≠ 0 := by
      intro he
      simp [he,length3] at ha
    obtain ⟨U1,U2,U3⟩ := rotate_good hx (nz p (hp ▸ hr)) hp.symm
    obtain ⟨V1,V2,V3⟩ := rotate_good hy (nz (L • n - p) (ht ▸ hs)) ht.symm
    refine ⟨⟨U1,U2⟩,⟨V1,V2⟩,?_⟩
    change quat c q = exp (rotateTo x p * purePauli x * (rotateTo x p)ᴴ + rotateTo y (L • n-p) * purePauli y * (rotateTo y (L • n-p))ᴴ)
    rw [U3,V3, ← pure_add, show p + (L • n-p) = L • n by abel, exp_pure_scale n hn L, hcs, hnq]

lemma exp_add_mat (A B : Mat₂) (h : Commute A B) : exp (A+B) = exp A * exp B := by
  apply Matrix.exp_add_of_commute
  exact h
lemma shift_apply (A B C D : Mat₂) (z : ℂ) (h : exp A * exp B = exp (C+D)) :
    exp (A+z • (1 : Mat₂)) * exp (B+z • (1 : Mat₂)) = exp (C+z • (1 : Mat₂) + (D+z • (1 : Mat₂))) := by
  have hc (M : Mat₂) : Commute M (z • (1 : Mat₂)) := by simp [Commute, SemiconjBy]
  rw [exp_add_mat _ _ (hc A), exp_add_mat _ _ (hc B)]
  have he : Commute (exp (z • (1 : Mat₂))) (exp B) := (hc B).symm.exp
  have hadd : C+z • (1 : Mat₂) + (D+z • (1 : Mat₂)) = C+D + (z • (1 : Mat₂) + z • (1 : Mat₂)) := by abel
  rw [hadd, exp_add_mat _ _ ((hc (C+D)).add_right (hc (C+D))),
    exp_add_mat _ _ (Commute.refl _), ← h]
  calc
    _ = exp A * (exp (z • (1 : Mat₂)) * exp B) * exp (z • (1 : Mat₂)) := by simp only [mul_assoc]
    _ = _ := by rw [he.eq]; simp only [mul_assoc]
lemma shift_conj (U A : Mat₂) (z : ℂ) (h : U * Uᴴ = 1) :
    U * (A+z • (1 : Mat₂)) * Uᴴ = U*A*Uᴴ + z • (1 : Mat₂) := by
  rw [mul_add, add_mul]
  simp [h]
lemma block_shift (x y : Vec₃) (z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    let U := (blockConjugators x y).1
    let V := (blockConjugators x y).2
    let A := purePauli x + z • (1 : Mat₂)
    let B := purePauli y + z • (1 : Mat₂)
    Good U ∧ Good V ∧ exp A * exp B = exp (U * A * Uᴴ + V * B * Vᴴ) := by
  dsimp only
  obtain ⟨hU,hV,h⟩ := block_good x y hx hy
  refine ⟨hU,hV,?_⟩
  rw [shift_conj _ _ _ hU.1, shift_conj _ _ _ hV.1]
  exact shift_apply _ _ _ _ z h

noncomputable def be : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun := ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]
  invFun := Sum.elim (![0, 3]) (![1, 2])
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; rcases i with i | i <;> fin_cases i <;> rfl
lemma assemble_mul (A B C D : Mat₂) :
    assembleBlocks A B * assembleBlocks C D = assembleBlocks (A*C) (B*D) := by
  change (Matrix.reindexAlgEquiv ℂ ℂ be.symm) (Matrix.fromBlocks A 0 0 B) *
    (Matrix.reindexAlgEquiv ℂ ℂ be.symm) (Matrix.fromBlocks C 0 0 D) = _
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp
  rfl
lemma assemble_add (A B C D : Mat₂) :
    assembleBlocks A B + assembleBlocks C D = assembleBlocks (A+C) (B+D) := by
  change (Matrix.reindexAlgEquiv ℂ ℂ be.symm) (Matrix.fromBlocks A 0 0 B) +
    (Matrix.reindexAlgEquiv ℂ ℂ be.symm) (Matrix.fromBlocks C 0 0 D) = _
  rw [← map_add, Matrix.fromBlocks_add]
  simp only [zero_add]
  rfl
lemma assemble_star (A B : Mat₂) :
    (assembleBlocks A B).conjTranspose = assembleBlocks A.conjTranspose B.conjTranspose := by
  apply Matrix.ext
  intro i j
  change star (Matrix.fromBlocks A 0 0 B (be j) (be i)) = Matrix.fromBlocks Aᴴ 0 0 Bᴴ (be i) (be j)
  rcases be i with i' | i' <;> rcases be j with j' | j' <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_apply, Matrix.zero_apply, star_zero]
lemma assemble_one : assembleBlocks (1 : Mat₂) 1 = 1 := by
  change (Matrix.reindexAlgEquiv ℂ ℂ be.symm) (Matrix.fromBlocks 1 0 0 1) = 1
  rw [Matrix.fromBlocks_one, map_one]
lemma assemble_det (A B : Mat₂) : (assembleBlocks A B).det = A.det * B.det := by
  change ((Matrix.fromBlocks A 0 0 B).submatrix be be).det = _
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
noncomputable def assembleHom : Mat₂ × Mat₂ →+* Mat₄ where
  toFun p := assembleBlocks p.1 p.2
  map_one' := assemble_one
  map_mul' p q := (assemble_mul p.1 p.2 q.1 q.2).symm
  map_zero' := by
    change (Matrix.reindexAlgEquiv ℂ ℂ be.symm) (Matrix.fromBlocks 0 0 0 0) = 0
    rw [Matrix.fromBlocks_zero, map_zero]
  map_add' p q := (assemble_add p.1 p.2 q.1 q.2).symm
lemma prod_exp (A B : Mat₂) : exp (A,B) = (exp A, exp B) := by
  apply Prod.ext
  · exact NormedSpace.map_exp (RingHom.fst Mat₂ Mat₂) continuous_fst (A,B)
  · exact NormedSpace.map_exp (RingHom.snd Mat₂ Mat₂) continuous_snd (A,B)
lemma assemble_exp (A B : Mat₂) : exp (assembleBlocks A B) = assembleBlocks (exp A) (exp B) := by
  have hf : Continuous assembleHom := by
    apply continuous_matrix
    intro i j
    change Continuous (fun p : Mat₂ × Mat₂ => Matrix.fromBlocks p.1 0 0 p.2 (be i) (be j))
    rcases be i with i' | i' <;> rcases be j with j' | j' <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] <;>
      first | exact continuous_const | exact continuous_fst.matrix_elem _ _ | exact continuous_snd.matrix_elem _ _
  have h := (NormedSpace.map_exp assembleHom hf (A,B)).symm
  change exp (assembleBlocks A B) = assembleHom (exp (A,B)) at h
  rw [prod_exp] at h
  exact h
lemma assemble_su (A B : Mat₂) (hA : Good A) (hB : Good B) : IsSpecialUnitary (assembleBlocks A B) := by
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, by rw [assemble_det, hA.2, hB.2, mul_one]⟩
  change assembleBlocks A B * (assembleBlocks A B).conjTranspose = 1
  rw [assemble_star, assemble_mul, hA.1, hB.1, assemble_one]

lemma kron_table (M N : Mat₂) : kron M N = !![
    M 0 0*N 0 0, M 0 0*N 0 1, M 0 1*N 0 0, M 0 1*N 0 1;
    M 0 0*N 1 0, M 0 0*N 1 1, M 0 1*N 1 0, M 0 1*N 1 1;
    M 1 0*N 0 0, M 1 0*N 0 1, M 1 1*N 0 0, M 1 1*N 0 1;
    M 1 0*N 1 0, M 1 0*N 1 1, M 1 1*N 1 0, M 1 1*N 1 1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
lemma ass_table (A B : Mat₂) : assembleBlocks A B = !![A 0 0,0,0,A 0 1;0,B 0 0,B 0 1,0;0,B 1 0,B 1 1,0;A 1 0,0,0,A 1 1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
set_option maxHeartbeats 1000000 in
lemma gen_as (Jx Jy Jz w : ℝ) : generatorA Jx Jy Jz + (w : ℂ) • generatorB =
    assembleBlocks (purePauli ![-Jx, -Jy, -w] + ((Jz : ℂ)*Complex.I) • 1)
      (purePauli ![-Jx, Jy, -w] + (-(Jz : ℂ)*Complex.I) • 1) := by
  unfold generatorA generatorB
  rw [ass_table]
  simp only [kron_table]
  apply Matrix.ext
  intro i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    apply Complex.ext <;>
    simp [purePauli, pauliX, pauliY, pauliZ,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im] <;> ring
lemma gen_coord (a b : ℂ) (x y : Vec₃) :
    (blockCoordinates (assembleBlocks (purePauli x + a • 1) (purePauli y + b • 1)) 0 3 = x) ∧
    (blockCoordinates (assembleBlocks (purePauli x + a • 1) (purePauli y + b • 1)) 1 2 = y) := by
  rw [ass_table]
  constructor <;> funext i <;> fin_cases i <;>
    simp [blockCoordinates, purePauli, pauliX, pauliY, pauliZ,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
lemma gen_nonzero (J y w : ℝ) (hJ : J ≠ 0) : (![-J,y,w] : Vec₃) ≠ 0 := by
  intro he
  have h := congrFun he 0
  exact hJ (neg_eq_zero.mp h)
end OMA.S_mo_218279

open OMA.S_mo_218279 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_218279.main := by
  intro Jx Jy Jz hx _ _ w₁ w₂
  dsimp only
  let x : Vec₃ := ![-Jx,-Jy,-w₁]
  let y : Vec₃ := ![-Jx,-Jy,-w₂]
  let x' : Vec₃ := ![-Jx,Jy,-w₁]
  let y' : Vec₃ := ![-Jx,Jy,-w₂]
  let z : ℂ := (Jz : ℂ) * Complex.I
  let z' : ℂ := (-(Jz : ℂ)) * Complex.I
  let A₁ := purePauli x + z • (1 : Mat₂)
  let B₁ := purePauli y + z • (1 : Mat₂)
  let A₂ := purePauli x' + z' • (1 : Mat₂)
  let B₂ := purePauli y' + z' • (1 : Mat₂)
  have ha : generatorA Jx Jy Jz + (w₁ : ℂ) • generatorB = assembleBlocks A₁ A₂ := gen_as _ _ _ _
  have hb : generatorA Jx Jy Jz + (w₂ : ℂ) • generatorB = assembleBlocks B₁ B₂ := gen_as _ _ _ _
  have hca : blockCoordinates (assembleBlocks A₁ A₂) 0 3 = x ∧ blockCoordinates (assembleBlocks A₁ A₂) 1 2 = x' := gen_coord z z' x x'
  have hcb : blockCoordinates (assembleBlocks B₁ B₂) 0 3 = y ∧ blockCoordinates (assembleBlocks B₁ B₂) 1 2 = y' := gen_coord z z' y y'
  have hc : conjugators (generatorA Jx Jy Jz) generatorB w₁ w₂ =
      (assembleBlocks (blockConjugators x y).1 (blockConjugators x' y').1,
        assembleBlocks (blockConjugators x y).2 (blockConjugators x' y').2) := by
    dsimp only [conjugators]
    rw [ha,hb,hca.1,hca.2,hcb.1,hcb.2]
  rw [ha,hb,hc]
  obtain ⟨U₁,V₁,E₁⟩ := block_shift x y z (gen_nonzero _ _ _ hx) (gen_nonzero _ _ _ hx)
  obtain ⟨U₂,V₂,E₂⟩ := block_shift x' y' z' (gen_nonzero _ _ _ hx) (gen_nonzero _ _ _ hx)
  refine ⟨assemble_su _ _ U₁ U₂, assemble_su _ _ V₁ V₂, ?_⟩
  dsimp only
  rw [assemble_star, assemble_star, assemble_mul, assemble_mul, assemble_mul, assemble_mul,
    assemble_add, assemble_exp, assemble_exp, assemble_exp, assemble_mul]
  exact congrArg₂ assembleBlocks E₁ E₂