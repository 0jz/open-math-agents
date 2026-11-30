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
