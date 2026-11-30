import OMAStatements.S_mse_3531282

/-!
# Prescribed singular values on the disk, through 14/25

Credit: @vick33 (Codex, GPT-6 and GPT-6.2 Sol). Dmitri Panov gave the polar construction
for s < 1/2 in MathOverflow 352982. @perturbedmuffin (PR #118610) reported numerical
evidence for a translated target up to 0.55. Here a rational interval certificate and
the singular-value calculation prove existence for every 0 < s ≤ 14/25, including
the boundary. The remaining subproblems follow the original injectivity threshold.

For 1/2 ≤ s ≤ 14/25 place the source origin at (-100001/100000,0) and translate
the target by (-3/20,0). The source disk gives r ≤ 2a cos(t). Along a target ray
the squared norm is quadratic in the radius. The two bounding cosine polynomials
come from successive derivative inequalities; the 832 terminal rectangles in
the adaptive subdivision are checked by the Lean kernel.

Source: https://mathoverflow.net/questions/352982/
Earlier reduction: https://github.com/lefttosolve2/open-math-agents/pull/118610
-/

namespace OMA.DiskConstruction

open S_mse_3531282
open scoped ContDiff

/-- Open half-plane on which the translated first coordinate is positive. -/
private def domain (a : ℝ) : Set R2 := {x | 0 < a + x 0}

/-- Distance from the shifted polar origin. -/
private noncomputable def radius (a : ℝ) (x : R2) : ℝ :=
  Real.sqrt ((a + x 0)^2 + (x 1)^2)

/-- The polar angle after the reciprocal-square angular scaling. -/
private noncomputable def angle (a s : ℝ) (x : R2) : ℝ :=
  Real.arctan (x 1 / (a + x 0)) / s^2

/-- Radially stretch by `s`, scale the angle, and translate the image. -/
private noncomputable def diskMap (a c s : ℝ) (x : R2) : R2 :=
  WithLp.toLp 2 ![s * radius a x * Real.cos (angle a s x) - c,
    s * radius a x * Real.sin (angle a s x)]

@[simp] theorem diskMap_zero (a c s : ℝ) (x : R2) :
    diskMap a c s x 0 = s * radius a x * Real.cos (angle a s x) - c := rfl

@[simp] theorem diskMap_one (a c s : ℝ) (x : R2) :
    diskMap a c s x 1 = s * radius a x * Real.sin (angle a s x) := rfl

private noncomputable def coord (i : Fin 2) : R2 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

@[simp] private theorem coord_apply (i : Fin 2) (x : R2) : coord i x = x i := rfl

theorem domain_open (a : ℝ) : IsOpen (domain a) := by
  refine isOpen_lt continuous_const ?_
  exact continuous_const.add (coord 0).continuous

theorem disk_subset_domain {a : ℝ} (ha : 1 < a) : closedDisk ⊆ domain a := by
  intro x hx
  have hnorm : ‖x‖ ≤ 1 := by
    simpa only [closedDisk, Metric.mem_closedBall, dist_zero_right] using hx
  have hcoord : |x 0| ≤ 1 :=
    (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x (0 : Fin 2)).trans hnorm
  change 0 < a + x 0
  linarith [(abs_le.mp hcoord).1]

private theorem squared_radius_pos {a : ℝ} {x : R2} (hx : x ∈ domain a) :
    0 < (a + x 0)^2 + (x 1)^2 := by
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg _)

theorem diskMap_smooth (a c s : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (diskMap a c s) (domain a) := by
  have hc (i : Fin 2) :
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : R2 => v i) (domain a) :=
    (coord i).contDiff.contDiffOn
  have hw : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : R2 => a + v 0) (domain a) :=
    contDiffOn_const.add (hc 0)
  have hr : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radius a) (domain a) :=
    ((hw.pow 2).add ((hc 1).pow 2)).sqrt (fun _ hx => (squared_radius_pos hx).ne')
  have ht : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (angle a s) (domain a) :=
    (((hc 1).div hw (fun _ hx => (show 0 < a + _ from hx).ne')).arctan).div_const (s^2)
  apply (contDiffOn_piLp 2).2
  intro i
  fin_cases i
  · change ContDiffOn ℝ _ (fun v : R2 => s * radius a v * Real.cos (angle a s v) - c) _
    exact ((contDiffOn_const.mul hr).mul ht.cos).sub contDiffOn_const
  · change ContDiffOn ℝ _ (fun v : R2 => s * radius a v * Real.sin (angle a s v)) _
    exact (contDiffOn_const.mul hr).mul ht.sin


theorem radius_pos {a : ℝ} {x : R2} (hx : x ∈ domain a) :
    0 < radius a x :=
  Real.sqrt_pos.2 (squared_radius_pos hx)

theorem radius_sq (a : ℝ) (x : R2) :
    (radius a x)^2 = (a + x 0)^2 + (x 1)^2 :=
  Real.sq_sqrt (by positivity)

private theorem hasFDerivAt_w (a : ℝ) (x : R2) :
    HasFDerivAt (fun v : R2 => a + v 0) (coord 0) x :=
  (coord 0).hasFDerivAt.const_add a

private theorem hasFDerivAt_y (x : R2) :
    HasFDerivAt (fun v : R2 => v 1) (coord 1) x :=
  (coord 1).hasFDerivAt

private theorem hasFDerivAt_radius {a : ℝ} {x : R2} (hx : x ∈ domain a) :
    HasFDerivAt (radius a)
      (((a + x 0) / radius a x) • coord 0 + (x 1 / radius a x) • coord 1) x := by
  have h := (((hasFDerivAt_w a x).pow 2).add ((hasFDerivAt_y x).pow 2)).sqrt
    (squared_radius_pos hx).ne'
  change HasFDerivAt (radius a) _ x at h
  apply h.congr_fderiv
  ext v
  simp [radius, nsmul_eq_mul]
  field_simp [(Real.sqrt_pos.2 (squared_radius_pos hx)).ne']

private theorem hasFDerivAt_angle {a s : ℝ} {x : R2} (hx : x ∈ domain a) (hs : 0 < s) :
    HasFDerivAt (angle a s)
      ((-(x 1) / (s^2 * (radius a x)^2)) • coord 0 +
        ((a + x 0) / (s^2 * (radius a x)^2)) • coord 1) x := by
  have hw : 0 < a + x 0 := hx
  have hinv := (hasDerivAt_inv hw.ne').comp_hasFDerivAt x (hasFDerivAt_w a x)
  have h := ((hasFDerivAt_y x).mul hinv).arctan.mul_const (s^2)⁻¹
  change HasFDerivAt (angle a s) _ x at h
  apply h.congr_fderiv
  ext v
  simp [radius_sq, div_eq_mul_inv]
  field_simp [hw.ne', hs.ne', (squared_radius_pos hx).ne']


/-- The differential in radial and angular orthonormal frames is
`diag(s, s⁻¹)`. Its Cartesian matrix has determinant one and the stated
sum of squared entries. -/
theorem diskMap_jacobian {a c s : ℝ} {x : R2} (hx : x ∈ domain a) (hs : 0 < s) :
    let M := matrixOfCLM (fderiv ℝ (diskMap a c s) x)
    M.det = 1 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, (M i j)^2) = s^2 + 1/s^2 := by
  let u := (a + x 0) / radius a x
  let v := x 1 / radius a x
  let C := Real.cos (angle a s x)
  let S := Real.sin (angle a s x)
  have hr := radius_pos hx
  have huv : u^2 + v^2 = 1 := by
    dsimp [u,v]
    field_simp [hr.ne']
    exact (radius_sq a x).symm
  have hCS : C^2 + S^2 = 1 := Real.cos_sq_add_sin_sq _
  have hf : DifferentiableAt ℝ (diskMap a c s) x :=
    ((diskMap_smooth a c s).differentiableOn (by simp) x hx).differentiableAt
      ((domain_open a).mem_nhds hx)
  have p0 := (coord 0).hasFDerivAt.comp x hf.hasFDerivAt
  change HasFDerivAt (fun z => s * radius a z * Real.cos (angle a s z) - c)
    ((coord 0).comp (fderiv ℝ (diskMap a c s) x)) x at p0
  have p1 := (coord 1).hasFDerivAt.comp x hf.hasFDerivAt
  change HasFDerivAt (fun z => s * radius a z * Real.sin (angle a s z))
    ((coord 1).comp (fderiv ℝ (diskMap a c s) x)) x at p1
  have hR := hasFDerivAt_radius hx
  have hT := hasFDerivAt_angle hx hs
  have hg0 := (((hR.const_mul s).mul hT.cos).sub_const c)
  have hg1 := (hR.const_mul s).mul hT.sin
  have h0 (z : R2) : (fderiv ℝ (diskMap a c s) x z) 0 =
      (s*C*u+s⁻¹*S*v) * z 0 + (s*C*v-s⁻¹*S*u) * z 1 := by
    have e := congrArg (fun f : R2 →L[ℝ] ℝ => f z) (p0.unique hg0)
    simp at e
    rw [e]
    dsimp [C,S,u,v]
    field_simp [hs.ne', hr.ne']
    ring
  have h1 (z : R2) : (fderiv ℝ (diskMap a c s) x z) 1 =
      (s*S*u-s⁻¹*C*v) * z 0 + (s*S*v+s⁻¹*C*u) * z 1 := by
    have e := congrArg (fun f : R2 →L[ℝ] ℝ => f z) (p1.unique hg1)
    simp at e
    rw [e]
    dsimp [C,S,u,v]
    field_simp [hs.ne', hr.ne']
    ring
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![s*C*u+s⁻¹*S*v, s*C*v-s⁻¹*S*u; s*S*u-s⁻¹*C*v, s*S*v+s⁻¹*C*u]
  have hA : matrixOfCLM (fderiv ℝ (diskMap a c s) x) = A := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (fderiv ℝ (diskMap a c s) x (EuclideanSpace.single 0 1)) 0 = s*C*u+s⁻¹*S*v
      simpa [EuclideanSpace.single, PiLp.single_apply] using h0 (EuclideanSpace.single 0 1)
    · change (fderiv ℝ (diskMap a c s) x (EuclideanSpace.single 1 1)) 0 = s*C*v-s⁻¹*S*u
      simpa [EuclideanSpace.single, PiLp.single_apply] using h0 (EuclideanSpace.single 1 1)
    · change (fderiv ℝ (diskMap a c s) x (EuclideanSpace.single 0 1)) 1 = s*S*u-s⁻¹*C*v
      simpa [EuclideanSpace.single, PiLp.single_apply] using h1 (EuclideanSpace.single 0 1)
    · change (fderiv ℝ (diskMap a c s) x (EuclideanSpace.single 1 1)) 1 = s*S*v+s⁻¹*C*u
      simpa [EuclideanSpace.single, PiLp.single_apply] using h1 (EuclideanSpace.single 1 1)
  dsimp only
  rw [hA]
  constructor
  · rw [Matrix.det_fin_two]
    change (s*C*u+s⁻¹*S*v)*(s*S*v+s⁻¹*C*u)-(s*C*v-s⁻¹*S*u)*(s*S*u-s⁻¹*C*v) = 1
    calc
      _ = (s*s⁻¹)*(C^2+S^2)*(u^2+v^2) := by ring
      _ = _ := by simp [hCS, huv, hs.ne']
  · simp only [Fin.sum_univ_two]
    change (s*C*u+s⁻¹*S*v)^2+(s*C*v-s⁻¹*S*u)^2+
      ((s*S*u-s⁻¹*C*v)^2+(s*S*v+s⁻¹*C*u)^2) = s^2+1/s^2
    calc
      _ = (s^2+(s⁻¹)^2)*(C^2+S^2)*(u^2+v^2) := by ring
      _ = _ := by simp [hCS, huv, inv_pow, one_div]

end OMA.DiskConstruction



namespace OMA.DiskBounds
private def upper {α : Type*} [Field α] (t : α) : α := 1 - t^2/2 + t^4/24
private def lower {α : Type*} [Field α] (t : α) : α := 1 - t^2/2 + t^4/24 - t^6/720
private def checkBox (l h v w : ℚ) : Bool :=
  let z := v/h^2
  let Z := w/l^2
  let u := 2*(100001/100000:ℚ)*h*upper v
  decide (u^2 - 2*(3/20)*u*(lower ((z+Z)/2) - (Z-z)/2) + (3/20)^2 ≤ 1)
private def cert : ℕ → ℚ → ℚ → ℚ → ℚ → Bool
  | 0, l,h,v,w => checkBox l h v w
  | n+1, l,h,v,w =>
    if checkBox l h v w then true
    else if 8*(h-l)>w-v then
      cert n l ((l+h)/2) v w && cert n ((l+h)/2) h v w
    else
      cert n l h v ((v+w)/2) && cert n l h ((v+w)/2) w
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_all : cert 22 (1/2) (14/25) 0 (18/25) = true := by decide +kernel
private theorem cos_upper {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ upper t := by
  let f := fun t : ℝ => upper t - Real.cos t
  have der (z : ℝ) : deriv f z = Real.sin z - (z-z^3/6) := by
    dsimp [f, upper]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f,upper]; fun_prop) (by dsimp [f,upper]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (by simpa using (interior_subset hz : z ∈ Set.Ici (0:ℝ))))
  have hh := mono (by simp) ht ht
  dsimp [f, upper] at hh ⊢
  simpa using hh
private theorem sin_upper {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t-t^3/6+t^5/120 := by
  let f := fun t : ℝ => t-t^3/6+t^5/120-Real.sin t
  have der (z : ℝ) : deriv f z = upper z - Real.cos z := by
    dsimp [f, upper]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f]; fun_prop) (by dsimp [f]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (cos_upper (interior_subset hz))
  have hh := mono (by simp) ht ht
  dsimp [f] at hh
  simpa using hh
private theorem cos_lower {t : ℝ} (ht : 0 ≤ t) : lower t ≤ Real.cos t := by
  let f := fun t : ℝ => Real.cos t - lower t
  have der (z : ℝ) : deriv f z = (z-z^3/6+z^5/120) - Real.sin z := by
    dsimp [f, lower]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f,lower]; fun_prop) (by dsimp [f,lower]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (sin_upper (interior_subset hz))
  have hh := mono (by simp) ht ht
  dsimp [f,lower] at hh ⊢
  simpa using hh
private theorem quadratic_enclosure {u U m b : ℝ} (h0 : 0 ≤ u) (hu : u ≤ U) (hm : m ≤ b)
    (hb : U^2 - 2*(3/20)*U*m + (3/20)^2 ≤ 1) :
    u^2 - 2*(3/20)*u*b + (3/20)^2 ≤ 1 := by
  have hUb : u*(u-2*(3/20)*b) ≤ u*(u-2*(3/20)*m) :=
    mul_le_mul_of_nonneg_left (by linarith) h0
  by_cases ha : u - 2*(3/20)*m ≤ 0
  · have hh := mul_nonpos_of_nonneg_of_nonpos h0 ha
    nlinarith
  · have hprod := mul_le_mul hu (show u-2*(3/20)*m ≤ U-2*(3/20)*m by linarith)
                    (le_of_not_ge ha) (h0.trans hu)
    nlinarith

private def InBox (l h v w : ℚ) (s t : ℝ) : Prop :=
  l ≤ s ∧ s ≤ h ∧ v ≤ t ∧ t ≤ w

private theorem box_sound {l h v w : ℚ} {s t u : ℝ}
    (ok : checkBox l h v w = true) (hl : 0 < l) (hv : 0 ≤ v)
    (inside : InBox l h v w s t) (ht : t ≤ Real.pi / 2)
    (hu : 0 ≤ u) (hU : u ≤ 2*(100001/100000)*s*Real.cos t) :
    u^2 - 2*(3/20)*u*Real.cos (t/s^2) + (3/20)^2 ≤ 1 := by
  rcases inside with ⟨hls,hsh,hvt,htw⟩
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hv' : 0 ≤ (v:ℝ) := by exact_mod_cast hv
  have hs := hl'.trans_le hls
  have hh := hs.trans_le hsh
  have ht0 := hv'.trans hvt
  have hw := ht0.trans htw
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hv' (by linarith [Real.pi_pos]) hvt
  have hup := cos_upper hv'
  have hcos0 := Real.cos_nonneg_of_mem_Icc (show t ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],ht⟩)
  have hU' : u ≤ 2*(100001/100000)*(h:ℝ)*upper (v:ℝ) := by
    calc
      u ≤ 2*(100001/100000)*s*Real.cos t := hU
      _ ≤ 2*(100001/100000)*(h:ℝ)*upper (v:ℝ) :=
        mul_le_mul (by linarith) (hcos.trans hup) hcos0 (by positivity)
  let z : ℝ := (v:ℝ)/(h:ℝ)^2
  let Z : ℝ := (w:ℝ)/(l:ℝ)^2
  have he1 : z ≤ t/s^2 := by
    dsimp [z]
    exact div_le_div₀ ht0 hvt (by positivity) (by gcongr)
  have he2 : t/s^2 ≤ Z := by
    dsimp [Z]
    exact div_le_div₀ hw htw (by positivity) (by gcongr)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hm : 0 ≤ (z+Z)/2 := by linarith
  have hL := cos_lower hm
  have hLip := Real.abs_cos_sub_cos_le ((z+Z)/2) (t/s^2)
  have hdist : |(z+Z)/2 - t/s^2| ≤ (Z-z)/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlow : lower ((z+Z)/2) - (Z-z)/2 ≤ Real.cos (t/s^2) := by
    linarith [le_abs_self (Real.cos ((z+Z)/2) - Real.cos (t/s^2))]
  apply quadratic_enclosure hu hU' hlow
  simp only [checkBox, decide_eq_true_eq] at ok
  dsimp [upper,lower,z,Z] at ok ⊢
  have hc := (Rat.cast_le (K := ℝ)).2 ok
  push_cast at hc
  exact hc
private theorem cert_sound (n : ℕ) {l h v w : ℚ} {s t u : ℝ}
    (ok : cert n l h v w = true) (hl : 0 < l) (hv : 0 ≤ v)
    (inside : InBox l h v w s t) (ht : t ≤ Real.pi / 2)
    (hu : 0 ≤ u) (hU : u ≤ 2*(100001/100000)*s*Real.cos t) :
    u^2 - 2*(3/20)*u*Real.cos (t/s^2) + (3/20)^2 ≤ 1 := by
  induction n generalizing l h v w with
  | zero => exact box_sound ok hl hv inside ht hu hU
  | succ n ih =>
    simp only [cert] at ok
    split at ok
    · rename_i good
      exact box_sound good hl hv inside ht hu hU
    · rcases inside with ⟨hls,hsh,hvt,htw⟩
      have hlh : l ≤ h := by exact_mod_cast hls.trans hsh
      have hvw : v ≤ w := by exact_mod_cast hvt.trans htw
      split at ok
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hs : s ≤ ↑((l+h)/2 : ℚ)
        · exact ih left hl hv ⟨hls,hs,hvt,htw⟩
        · exact ih right (by linarith) hv ⟨le_of_not_ge hs,hsh,hvt,htw⟩
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hz : t ≤ ↑((v+w)/2 : ℚ)
        · exact ih left hl hv ⟨hls,hsh,hvt,hz⟩
        · exact ih right hl (by linarith) ⟨hls,hsh,le_of_not_ge hz,htw⟩

/-- Uniform radial containment for the translated polar map, including the endpoint 14/25. -/
theorem radial_enclosure {s t u : ℝ}
    (hs : 1/2 ≤ s) (hS : s ≤ 14/25) (ht : |t| ≤ Real.pi/2)
    (hu : 0 ≤ u) (hU : u ≤ 2*(100001/100000)*s*Real.cos t) :
    u^2 - 2*(3/20)*u*Real.cos (t/s^2) + (3/20)^2 ≤ 1 := by
  have hca : Real.cos |t| = Real.cos t := by rcases le_total 0 t with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]
  have hcb : Real.cos (|t|/s^2) = Real.cos (t/s^2) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_div, Real.cos_neg]
  rw [← hcb]
  rw [← hca] at hU
  by_cases small : |t| ≤ 18/25
  · apply cert_sound 22 cert_all (by norm_num) (by norm_num) _ ht hu hU
    exact ⟨by norm_num; exact hs, by norm_num; exact hS, by simp, by norm_num; exact small⟩
  · have ht0 := abs_nonneg t
    have hangle := Real.cos_le_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 18/25 by norm_num) (by linarith [Real.pi_pos] : |t| ≤ Real.pi) (le_of_not_ge small)
    have hup := cos_upper (show (0:ℝ) ≤ 18/25 by norm_num)
    have hcos0 : 0 ≤ Real.cos |t| := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],ht⟩
    have hrad : u ≤ 2*(100001/100000)*(14/25)*upper (18/25) :=
      hU.trans (mul_le_mul (by linarith) (hangle.trans hup) hcos0 (by norm_num))
    apply quadratic_enclosure hu hrad (Real.neg_one_le_cos _)
    norm_num [upper]
end OMA.DiskBounds

namespace OMA.DiskConstruction

open S_mse_3531282

private lemma disk_char {x : R2} : x ∈ closedDisk ↔ (x 0)^2 + (x 1)^2 ≤ 1 := by
  change x ∈ Metric.closedBall 0 1 ↔ _
  rw [Metric.mem_closedBall, dist_zero_right]
  have he := EuclideanSpace.norm_sq_eq x
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at he
  rw [← he]
  exact (sq_le_sq₀ (norm_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)).symm.trans (by norm_num)

private lemma norm_diskMap {a c s : ℝ} {x : R2} :
    diskMap a c s x ∈ closedDisk ↔
    (s*radius a x)^2-2*c*(s*radius a x)*Real.cos (angle a s x)+c^2 ≤ 1 := by
  rw [disk_char, diskMap_zero, diskMap_one]
  have h := Real.cos_sq_add_sin_sq (angle a s x)
  have he : (s*radius a x*Real.cos (angle a s x)-c)^2
             + (s*radius a x*Real.sin (angle a s x))^2
       = (s*radius a x)^2-2*c*(s*radius a x)*Real.cos (angle a s x)+c^2 := by
    linear_combination (s*radius a x)^2 * h
  rw [he]

private lemma radial_upper {a : ℝ} {x : R2} (ha : 1 < a) (hx : x ∈ closedDisk) :
    radius a x ≤ 2*a*Real.cos (Real.arctan (x 1/(a+x 0))) := by
  have hw : 0 < a+x 0 := disk_subset_domain ha hx
  have hr := radius_pos (disk_subset_domain ha hx)
  have hr2 := radius_sq a x
  have hd := disk_char.mp hx
  have he : Real.sqrt (1+(x 1/(a+x 0))^2) = radius a x / (a+x 0) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    field_simp [hw.ne']
    nlinarith
  rw [Real.cos_arctan, he, one_div, inv_div]
  rw [← mul_div_assoc, le_div_iff₀ hr]
  nlinarith [sq_nonneg (a-1)]

/-- Every disk point stays inside after translation for the certified middle interval. -/
theorem translated_mapsTo {s : ℝ} (hs : 1/2 ≤ s) (hS : s ≤ 14/25) :
    Set.MapsTo (diskMap (100001/100000) (3/20) s) closedDisk closedDisk := by
  intro x hx
  rw [norm_diskMap]
  let a : ℝ := 100001/100000
  let t := Real.arctan (x 1/(a+x 0))
  have ha : 1 < a := by norm_num [a]
  have htheta : |t| ≤ Real.pi/2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
  have hs0 : 0 ≤ s := by linarith
  have hr := radius_pos (disk_subset_domain ha hx)
  have htop := mul_le_mul_of_nonneg_left (radial_upper ha hx) hs0
  apply OMA.DiskBounds.radial_enclosure hs hS htheta (mul_nonneg hs0 hr.le)
  dsimp [t,a] at *
  linarith

/-- Panov's unshifted target for s below one half. -/
theorem unshifted_mapsTo {s : ℝ} (hs : 0 < s) (hS : s < 1/2) :
    Set.MapsTo (diskMap (1/s-1) 0 s) closedDisk closedDisk := by
  let a : ℝ := 1/s-1
  have ha : 1 < a := by dsimp [a]; rw [lt_sub_iff_add_lt, lt_div_iff₀ hs]; linarith
  intro x hx
  have hx0 : x 0 ≤ 1 := by
    have hd := disk_char.mp hx
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 0-1)]
  have hR := radius_pos (disk_subset_domain ha hx)
  have hr2 := radius_sq a x
  have hd := disk_char.mp hx
  have hbound : radius a x ≤ a+1 := by
    apply (sq_le_sq₀ hR.le (by linarith : 0 ≤ a+1)).mp
    nlinarith [mul_nonneg (by linarith : 0 ≤ a) (sub_nonneg.mpr hx0)]
  have e : s*(a+1) = 1 := by dsimp [a]; field_simp; ring
  have h1 : s*radius a x ≤ 1 := e ▸ mul_le_mul_of_nonneg_left hbound hs.le
  apply norm_diskMap.mpr
  change (s*radius a x)^2-2*0*(s*radius a x)*Real.cos (angle a s x)+0^2 ≤ 1
  simp only [mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  simpa only [one_pow] using (sq_le_sq₀ (mul_nonneg hs.le hR.le) (show (0:ℝ) ≤ 1 by norm_num)).2 h1
end OMA.DiskConstruction

namespace OMA.R_mse_3531282_R2
open S_mse_3531282 DiskConstruction
/-- The exact existence property in the original statement. -/
private def Admits (s S : ℝ) : Prop :=
  ∃ (U : Set R2) (f : R2 → R2), IsOpen U ∧ closedDisk ⊆ U ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U ∧ Set.MapsTo f closedDisk closedDisk ∧
    ∀ x ∈ closedDisk,
      let M := matrixOfCLM (fderiv ℝ f x)
      M.det = 1 ∧ (∑ i : Fin 2, ∑ j : Fin 2, (M i j)^2) = s^2+S^2

private lemma from_diskMap {a c s S : ℝ} (ha : 1 < a) (hs : 0 < s) (hprod : s*S = 1)
    (hinto : Set.MapsTo (diskMap a c s) closedDisk closedDisk) : Admits s S := by
  refine ⟨domain a, diskMap a c s, domain_open _, disk_subset_domain ha, diskMap_smooth _ _ _, hinto, ?_⟩
  intro x hx
  have j := diskMap_jacobian (c := c) (disk_subset_domain ha hx) hs
  dsimp only at *
  convert j using 2
  rw [show S = 1/s by field_simp; linarith]
  ring

/-- Panov's construction and a translated target certify all smaller singular values up to 0.56. -/
theorem up_to_fourteen_twentyfifths {s S : ℝ} (hs : 0 < s) (hp : s*S=1) (hmax : s ≤ 14/25) :
    Admits s S := by
  by_cases h : s < 1/2
  · exact from_diskMap (by rw [lt_sub_iff_add_lt, lt_div_iff₀ hs]; linarith) hs hp (unshifted_mapsTo hs h)
  · exact from_diskMap (by norm_num) hs hp (translated_mapsTo (le_of_not_gt h) hmax)

/-- Unsettled middle range above the certified threshold, up to the injectivity transition. -/
def H1 : Prop := ∀ s S : ℝ, 0 < s → s < S → s*S=1 → 14/25 < s → 2*s^2 ≤ 1 → Admits s S

/-- The range where Panov's injectivity argument applies. -/
def H2 : Prop := ∀ s S : ℝ, 0 < s → s < S → s*S=1 → 1 < 2*s^2 → Admits s S

theorem main : H1 → H2 → type_of% @OMA.S_mse_3531282.main := by
  intro h1 h2 s S hs hlt hp
  by_cases low : s ≤ 14/25
  · exact up_to_fourteen_twentyfifths hs hp low
  by_cases mid : 2*s^2 ≤ 1
  · exact h1 s S hs hlt hp (lt_of_not_ge low) mid
  · exact h2 s S hs hlt hp (lt_of_not_ge mid)
end OMA.R_mse_3531282_R2

namespace OMA.DiskObstruction

open S_mse_3531282 DiskConstruction
open Set

/-- The angular expansion increases the sine ratio as the input angle gets smaller. -/
private theorem sine_ratio_strict {k t₀ t₁ : ℝ} (hk : 1 < k)
    (ht₀ : 0 < t₀) (ht : t₀ < t₁) (ht₁ : t₁ < Real.pi) (hk₁ : k * t₁ ≤ Real.pi) :
    Real.sin (k * t₁) / Real.sin t₁ < Real.sin (k * t₀) / Real.sin t₀ := by
  let B := fun z : ℝ => Real.cos z * Real.sin (k*z) - k * Real.sin z * Real.cos (k*z)
  have hBder (z : ℝ) : deriv B z = (k^2-1) * Real.sin z * Real.sin (k*z) := by
    dsimp [B]
    simp (disch := fun_prop)
    ring
  have hBmono : StrictMonoOn B (Icc 0 t₁) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by dsimp [B]; fun_prop)
    intro z hz
    rw [interior_Icc] at hz
    rw [hBder]
    have hk₀ : 0 < k := by linarith
    exact mul_pos (mul_pos (by nlinarith) (Real.sin_pos_of_pos_of_lt_pi hz.1 (hz.2.trans ht₁)))
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk₀ hz.1)
        ((mul_lt_mul_of_pos_left hz.2 hk₀).trans_le hk₁))
  have hBpos {z : ℝ} (hz : 0 < z) (hzt : z ≤ t₁) : 0 < B z := by
    simpa [B] using hBmono (a := 0) ⟨le_rfl, hz.le.trans hzt⟩ ⟨hz.le, hzt⟩ hz
  let G := fun z : ℝ => Real.sin (k * z) / Real.sin z
  have hContinuous : ContinuousOn G (Icc t₀ t₁) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact (Real.sin_pos_of_pos_of_lt_pi (ht₀.trans_le hz.1) (hz.2.trans_lt ht₁)).ne'
  have hAnti : StrictAntiOn G (Icc t₀ t₁) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hContinuous
    intro z hz
    rw [interior_Icc] at hz
    have hzp : 0 < z := ht₀.trans hz.1
    have hsin := Real.sin_pos_of_pos_of_lt_pi hzp (hz.2.trans ht₁)
    have hGder : deriv G z = - (B z) / (Real.sin z)^2 := by
      dsimp [G, B]
      rw [deriv_fun_div (by fun_prop) (by fun_prop) hsin.ne']
      simp (disch := fun_prop)
      ring
    rw [hGder]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hBpos hzp hz.2.le)) (sq_pos_of_pos hsin)
  exact hAnti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht

private noncomputable def point (t : ℝ) : R2 :=
  WithLp.toLp 2 ![Real.cos (2*t), Real.sin (2*t)]

@[simp] private theorem point_zero (t : ℝ) : point t 0 = Real.cos (2*t) := rfl
@[simp] private theorem point_one (t : ℝ) : point t 1 = Real.sin (2*t) := rfl

private theorem point_in_disk (t : ℝ) : point t ∈ closedDisk := by
  change dist (point t) 0 ≤ 1
  rw [dist_zero_right]
  have h := EuclideanSpace.real_norm_sq_eq (point t)
  rw [Fin.sum_univ_two, point_zero, point_one, Real.cos_sq_add_sin_sq] at h
  nlinarith [norm_nonneg (point t)]

private theorem arctan_sin_radius (w y : ℝ) (hw : 0 < w) :
    Real.sqrt (w^2 + y^2) * Real.sin (Real.arctan (y/w)) = y := by
  have he : 1 + (y/w)^2 = (w^2+y^2)/w^2 := by
    field_simp [hw.ne']
  have hR : 0 < Real.sqrt (w^2+y^2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hw) (sq_nonneg _))
  rw [Real.sin_arctan, he, Real.sqrt_div (by positivity), Real.sqrt_sq hw.le]
  field_simp [hR.ne', hw.ne']

private theorem vertical_reflection (a s t : ℝ) :
    diskMap a 0 s (point (-t)) 1 = -diskMap a 0 s (point t) 1 := by
  have e : 2 * -t = -(2*t) := by ring
  simp [diskMap_one, radius, angle, e, Real.arctan_neg, neg_div]

/-- One symmetric pair on the source circle rules out every translation of the image. -/
private theorem obstruction_of_angle {a s t : ℝ} (ha : 1 < a) (hs : 0 < s) (hs₁ : s < 1)
    (ht : 0 < t) (htπ : t < Real.pi / 2) (hkt : t / s^2 ≤ Real.pi)
    (height : 1 ≤ 2*s*Real.cos t*Real.sin (t/s^2)) (d : R2) :
    ¬ MapsTo (fun x => diskMap a 0 s x + d) closedDisk closedDisk := by
  let y := Real.sin (2*t)
  let w := a + Real.cos (2*t)
  let w₀ := 1 + Real.cos (2*t)
  let k := (s^2)⁻¹
  let τ := Real.arctan (y/w)
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htπ⟩
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have hy : 0 < y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hw₀ : 0 < w₀ := by
    dsimp [w₀]
    rw [Real.cos_two_mul]
    nlinarith [sq_pos_of_pos hcos]
  have hwlt : w₀ < w := by dsimp [w₀,w]; linarith
  have hw : 0 < w := hw₀.trans hwlt
  have hratio : y/w₀ = Real.tan t := by
    dsimp [y,w₀]
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul]
    field_simp [hcos.ne', show 1 + (2 * Real.cos t^2 - 1) ≠ 0 by linarith [sq_pos_of_pos hcos]]
    ring
  have hτp : 0 < τ := Real.arctan_pos.2 (div_pos hy hw)
  have hτ : τ < t := by
    rw [← Real.arctan_tan (by linarith [Real.pi_pos]) htπ, ← hratio]
    exact Real.arctan_strictMono (div_lt_div_of_pos_left hy hw₀ hwlt)
  have hk : 1 < k := one_lt_inv₀ (by positivity) |>.2 (by nlinarith)
  have hkt' : k*t ≤ Real.pi := by simpa [k, div_eq_mul_inv, mul_comm] using hkt
  have hτsin : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτp (by linarith)
  have hcomp := sine_ratio_strict hk hτp hτ (by linarith [Real.pi_pos]) hkt'
  have hhigh : 1 < diskMap a 0 s (point t) 1 := by
    refine height.trans_lt ?_
    rw [diskMap_one]
    change 2*s*Real.cos t*Real.sin (t/s^2) <
      s * Real.sqrt (w^2+y^2) * Real.sin (τ/s^2)
    calc
      _ = s * y * (Real.sin (k*t) / Real.sin t) := by
        dsimp [k,y]
        rw [Real.sin_two_mul, show t / s^2 = (s^2)⁻¹ * t by ring]
        field_simp [hsin.ne']
      _ < s * y * (Real.sin (k*τ) / Real.sin τ) :=
        mul_lt_mul_of_pos_left hcomp (mul_pos hs hy)
      _ = s * (Real.sqrt (w^2+y^2) * Real.sin τ) * (Real.sin (k * τ) / Real.sin τ) :=
        congrArg (fun r => s * r * (Real.sin (k*τ) / Real.sin τ))
          (arctan_sin_radius w y hw).symm
      _ = _ := by
        rw [show k * τ = τ/s^2 by dsimp [k]; ring]
        field_simp [hτsin.ne']
  have coordinate_bound {z : R2} (hz : z ∈ closedDisk) : |z 1| ≤ 1 := by
    have hnorm : ‖z‖ ≤ 1 := by simpa only [closedDisk, Metric.mem_closedBall, dist_zero_right] using hz
    exact (Real.norm_eq_abs (z 1) ▸ PiLp.norm_apply_le z (1 : Fin 2)).trans hnorm
  intro h
  have hplus := (abs_le.mp (coordinate_bound (h (point_in_disk t)))).2
  have hminus := (abs_le.mp (coordinate_bound (h (point_in_disk (-t))))).1
  change diskMap a 0 s (point t) 1 + d 1 ≤ 1 at hplus
  change -1 ≤ diskMap a 0 s (point (-t)) 1 + d 1 at hminus
  rw [vertical_reflection] at hminus
  linarith


private def upperCos {F : Type*} [Field F] (z : F) : F := 1 - z^2/2 + z^4/24
private def upperSin {F : Type*} [Field F] (z : F) : F := z - z^3/6 + z^5/120
private def lowerCos {F : Type*} [Field F] (z : F) : F := upperCos z - z^6/720
private def lowerSin {F : Type*} [Field F] (z : F) : F := upperSin z - z^7/5040

private theorem upper_cos_bound {z : ℝ} (hz : 0 ≤ z) : Real.cos z ≤ upperCos z := by
  let f := fun t : ℝ => upperCos t - Real.cos t
  have hd (x : ℝ) : deriv f x = Real.sin x - (x - x^3/6) := by
    dsimp [f, upperCos]
    simp (disch := fun_prop)
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by dsimp [f, upperCos]; fun_prop) (by dsimp [f, upperCos]; fun_prop)
    intro x hx
    rw [hd]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hx))
  simpa [f, upperCos] using hm (a := 0) (by simp) hz hz

private theorem upper_sin_bound {z : ℝ} (hz : 0 ≤ z) : Real.sin z ≤ upperSin z := by
  let f := fun t : ℝ => upperSin t - Real.sin t
  have hd (x : ℝ) : deriv f x = upperCos x - Real.cos x := by
    dsimp [f, upperSin, upperCos]
    simp (disch := fun_prop)
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by dsimp [f, upperSin]; fun_prop) (by dsimp [f, upperSin]; fun_prop)
    intro x hx
    rw [hd]
    exact sub_nonneg.mpr (upper_cos_bound (interior_subset hx))
  simpa [f, upperSin] using hm (a := 0) (by simp) hz hz

private theorem lower_cos_bound {z : ℝ} (hz : 0 ≤ z) : lowerCos z ≤ Real.cos z := by
  let f := fun t : ℝ => Real.cos t - lowerCos t
  have hd (x : ℝ) : deriv f x = upperSin x - Real.sin x := by
    dsimp [f, lowerCos, upperCos, upperSin]
    simp (disch := fun_prop)
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by dsimp [f, lowerCos, upperCos]; fun_prop) (by dsimp [f, lowerCos, upperCos]; fun_prop)
    intro x hx
    rw [hd]
    exact sub_nonneg.mpr (upper_sin_bound (interior_subset hx))
  simpa [f, lowerCos, upperCos] using hm (a := 0) (by simp) hz hz

private theorem lower_sin_bound {z : ℝ} (hz : 0 ≤ z) : lowerSin z ≤ Real.sin z := by
  let f := fun t : ℝ => Real.sin t - lowerSin t
  have hd (x : ℝ) : deriv f x = Real.cos x - lowerCos x := by
    dsimp [f, lowerCos, upperCos, lowerSin, upperSin]
    simp (disch := fun_prop)
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by dsimp [f, lowerSin, upperSin]; fun_prop) (by dsimp [f, lowerSin, upperSin]; fun_prop)
    intro x hx
    rw [hd]
    exact sub_nonneg.mpr (lower_cos_bound (interior_subset hx))
  simpa [f, lowerSin, upperSin] using hm (a := 0) (by simp) hz hz

private def check (θ l h : ℚ) : Bool :=
  decide (1 ≤ 2*l*lowerCos θ*lowerSin (θ/h^2))

private def certify (θ : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, l, h => check θ l h
  | n+1, l, h => check θ l h ||
      (certify θ n l ((l+h)/2) && certify θ n ((l+h)/2) h)

private theorem check_sound {θ l h : ℚ} {s : ℝ}
    (hθ : 0 ≤ (θ:ℝ)) (hc : 0 ≤ lowerCos (θ:ℝ)) (hl : 0 ≤ (l:ℝ))
    (hls : (l:ℝ) ≤ s) (hsh : s ≤ (h:ℝ)) (hs : 0 < s)
    (hθs : (θ:ℝ)/s^2 ≤ Real.pi/2) (hcheck : check θ l h = true) :
    1 ≤ 2*s*Real.cos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) := by
  have hq : 1 ≤ 2*l*lowerCos θ*lowerSin (θ/h^2) := of_decide_eq_true hcheck
  have hr : 1 ≤ 2*(l:ℝ)*lowerCos (θ:ℝ)*lowerSin ((θ:ℝ)/(h:ℝ)^2) := by
    unfold lowerCos upperCos lowerSin upperSin at hq ⊢
    exact_mod_cast hq
  have hh : 0 < (h:ℝ) := hs.trans_le hsh
  have hz : 0 ≤ (θ:ℝ)/(h:ℝ)^2 := by positivity
  have hsq : s^2 ≤ (h:ℝ)^2 := by gcongr
  have hratio : (θ:ℝ)/(h:ℝ)^2 ≤ (θ:ℝ)/s^2 :=
    div_le_div_of_nonneg_left hθ (sq_pos_of_pos hs) hsq
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := (θ:ℝ)/(h:ℝ)^2) (by linarith [Real.pi_pos]) hθs hratio
  have hb := (lower_sin_bound hz).trans hsin
  have hc' := lower_cos_bound hθ
  have hsinn : 0 ≤ Real.sin ((θ:ℝ)/s^2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  calc
    1 ≤ 2*(l:ℝ)*lowerCos (θ:ℝ)*lowerSin ((θ:ℝ)/(h:ℝ)^2) := hr
    _ ≤ 2*(l:ℝ)*lowerCos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 2*s*Real.cos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) := by
      gcongr

private theorem certify_sound {θ : ℚ} {s : ℝ}
    (hθ : 0 ≤ (θ:ℝ)) (hc : 0 ≤ lowerCos (θ:ℝ)) (hs : 0 < s)
    (hθs : (θ:ℝ)/s^2 ≤ Real.pi/2) (n : ℕ) {l h : ℚ}
    (hl : 0 ≤ (l:ℝ)) (hls : (l:ℝ) ≤ s) (hsh : s ≤ (h:ℝ))
    (hcert : certify θ n l h = true) :
    1 ≤ 2*s*Real.cos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) := by
  induction n generalizing l h with
  | zero => exact check_sound hθ hc hl hls hsh hs hθs hcert
  | succ n ih =>
    rw [certify, Bool.or_eq_true, Bool.and_eq_true] at hcert
    rcases hcert with hgood | ⟨hlgood, hrgood⟩
    · exact check_sound hθ hc hl hls hsh hs hθs hgood
    · let m := (l+h)/2
      by_cases hm : s ≤ (m:ℝ)
      · exact ih hl hls hm hlgood
      · have hm' : 0 ≤ (m:ℝ) := by dsimp [m]; push_cast; linarith
        exact ih hm' (le_of_not_ge hm) hsh hrgood

private theorem angle_lo_height {s : ℝ} (hl : 561/1000 ≤ s) (hh : s ≤ 7/10) :
    1 ≤ 2*s*Real.cos (9/20)*Real.sin ((9/20)/s^2) := by
  have hs : 0 < s := by linarith
  have h : (9/20 : ℝ) / s^2 ≤ Real.pi/2 := by
    have hs2 : (561/1000:ℝ)^2 ≤ s^2 := by gcongr
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    have ht := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ Real.pi/2 by positivity)
    have ht' := mul_lt_mul_of_pos_right Real.pi_gt_three (show 0 < (561/1000:ℝ)^2 by norm_num)
    nlinarith
  have hcheck : certify (9/20) 12 (561/1000) (7/10) = true := by decide +kernel
  have hbound := certify_sound (θ := (9/20 : ℚ)) (s := s) (by norm_num)
    (by norm_num [lowerCos, upperCos]) hs (by norm_num; exact h) 12
    (by norm_num : 0 ≤ ((561/1000:ℚ):ℝ)) (by norm_num; exact hl) (by norm_num; exact hh) hcheck
  norm_num at hbound ⊢
  exact hbound

private theorem angle_mid_height {s : ℝ} (hl : 7/10 ≤ s) (hh : s ≤ 71/100) :
    1 ≤ 2*s*Real.cos (1/2)*Real.sin ((1/2)/s^2) := by
  have hs : 0 < s := by linarith
  have h : (1/2 : ℝ) / s^2 ≤ Real.pi/2 := by
    have hs2 : (7/10:ℝ)^2 ≤ s^2 := by gcongr
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    have ht := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ Real.pi/2 by positivity)
    have ht' := mul_lt_mul_of_pos_right Real.pi_gt_three (show 0 < (7/10:ℝ)^2 by norm_num)
    nlinarith
  have hcheck : certify (1/2) 0 (7/10) (71/100) = true := by decide +kernel
  have hbound := certify_sound (θ := (1/2 : ℚ)) (s := s) (by norm_num)
    (by norm_num [lowerCos, upperCos]) hs (by norm_num; exact h) 0
    (by norm_num : 0 ≤ ((7/10:ℚ):ℝ)) (by norm_num; exact hl) (by norm_num; exact hh) hcheck
  norm_num at hbound ⊢
  exact hbound

private theorem angle_hi_height {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hs₂ : 1/2 ≤ s^2) :
    1 ≤ 2*s*Real.cos (Real.pi/4)*Real.sin ((Real.pi/4)/s^2) := by
  let z := (Real.pi/4)/s^2
  have hsp : 0 < s^2 := sq_pos_of_pos hs
  have hs' : s^2 ≤ 1 := by nlinarith [mul_pos hs (sub_pos.mpr hs₁)]
  have hzl : Real.pi/4 ≤ z := (le_div_iff₀ hsp).2 <|
    by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs')]
  have hzu : z ≤ Real.pi/2 := (div_le_iff₀ hsp).2 <|
    by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs₂)]
  have hz : 0 ≤ z := by linarith [Real.pi_pos]
  have hb := Real.mul_le_sin (x := 2*z-Real.pi/2) (by linarith) (by linarith)
  rw [Real.sin_sub_pi_div_two, Real.cos_two_mul] at hb
  have hratio : 2/Real.pi*(2*z-Real.pi/2) = 1/s^2-1 := by
    dsimp [z]
    field_simp [hs.ne', Real.pi_ne_zero]
    ring
  rw [hratio] at hb
  have htrig := Real.sin_sq_add_cos_sq z
  have hr : 1/s^2 ≤ 2*(Real.sin z)^2 := by linarith
  have hr' := (div_le_iff₀ hsp).1 hr
  have hc : (Real.cos (Real.pi/4))^2 = 1/2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change 1 ≤ 2*s*Real.cos (Real.pi/4)*Real.sin z
  have hn : 0 ≤ 2*s*Real.cos (Real.pi/4)*Real.sin z := by
    have hcos : 0 ≤ Real.cos (Real.pi/4) := by rw [Real.cos_pi_div_four]; positivity
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith [Real.pi_pos])
    positivity
  apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) hn).mp
  calc
    1^2 = (1:ℝ) := by norm_num
    _ ≤ 2*(Real.sin z)^2 * s^2 := hr'
    _ = (2*s*Real.cos (Real.pi/4)*Real.sin z)^2 := by
      rw [mul_pow, mul_pow, mul_pow, hc]
      ring

/-- Above this threshold, no positive horizontal source shift and no output
translation put the shifted polar map inside the unit disk. -/
theorem no_translated_polar_disk {a s : ℝ} (ha : 1 < a)
    (hs₀ : 561/1000 ≤ s) (hs₁ : s < 1) (d : R2) :
    ¬ MapsTo (fun x => diskMap a 0 s x + d) closedDisk closedDisk := by
  have hs : 0 < s := by linarith
  have hsp := sq_pos_of_pos hs
  by_cases hlo : s ≤ 7/10
  · refine obstruction_of_angle (t := 9/20) ha hs hs₁ (by norm_num)
      (by linarith [Real.pi_gt_three]) ?_ (angle_lo_height hs₀ hlo) d
    have hsq : (561/1000:ℝ)^2 ≤ s^2 := by gcongr
    apply (div_le_iff₀ hsp).2
    have h := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
    have h' := mul_lt_mul_of_pos_right Real.pi_gt_three
      (show 0 < (561/1000:ℝ)^2 by norm_num)
    nlinarith
  · by_cases hmid : s ≤ 71/100
    · refine obstruction_of_angle (t := 1/2) ha hs hs₁ (by norm_num)
        (by linarith [Real.pi_gt_three]) ?_ (angle_mid_height (le_of_not_ge hlo) hmid) d
      have hl7 : (7/10:ℝ) ≤ s := le_of_not_ge hlo
      have hsq : (7/10:ℝ)^2 ≤ s^2 := by gcongr
      apply (div_le_iff₀ hsp).2
      have h := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
      have h' := mul_lt_mul_of_pos_right Real.pi_gt_three
        (show 0 < (7/10:ℝ)^2 by norm_num)
      nlinarith
    · have hl71 : (71/100:ℝ) ≤ s := le_of_not_ge hmid
      have hsq : (71/100:ℝ)^2 ≤ s^2 := by gcongr
      have hs₂ : 1/2 ≤ s^2 := by linarith
      refine obstruction_of_angle (t := Real.pi/4) ha hs hs₁ (by positivity)
        (by linarith [Real.pi_pos]) ?_ (angle_hi_height hs hs₁ hs₂) d
      apply (div_le_iff₀ hsp).2
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs₂)]

end OMA.DiskObstruction
