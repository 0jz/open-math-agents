import OMAStatements.S_mse_3531282

/-!
# Prescribed singular values on the disk, through 56067/100000

Credit: @vick33 (Codex, GPT-6 and GPT-6.2 Sol). Dmitri Panov gave the polar construction
for s < 1/2 in MathOverflow 352982. @perturbedmuffin (PR #118610) reported numerical
evidence for a translated target up to 0.55. Here a rational interval certificate and
the singular-value calculation prove existence for every 0 < s ≤ 56067/100000, including
the boundary. The remaining subproblems follow the original injectivity threshold.

For 1/2 ≤ s ≤ 56067/100000 place the source origin at (-10000001/10000000,0) and translate
the target by (-753/5000,0). The source disk gives r ≤ 2a cos(t). Along a target ray
the squared norm is quadratic in the radius. The two bounding cosine polynomials
come from successive derivative inequalities; the 981 terminal intervals at the upper endpoint in
the angular subdivision are checked by the Lean kernel.

The obstruction also applies to variable-angle compressive chord frames. The scalar
comparison bounds the vertical extent below by the maximum radial reference height.
Separate lemmas identify the relation of the input and output angles in regular coordinates.

The sharp endpoint of the full translated polar family is formalized at the end of the file.
The same threshold classifies all normalized smooth regular fields of complete straight
compressive chords, including impossibility at equality.
It is the unique critical scale at which the continuous strictly increasing first-quadrant
height equals one. Equality already prevents every positive exterior source shift.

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


private theorem diskMap_components {a c s : ℝ} {x : R2} (hx : x ∈ domain a) (hs : 0 < s) :
    let u := (a + x 0) / radius a x
    let v := x 1 / radius a x
    let C := Real.cos (angle a s x)
    let S := Real.sin (angle a s x)
    ∀ z : R2, (fderiv ℝ (diskMap a c s) x z) 0 =
      (s*C*u+s⁻¹*S*v)*z 0 + (s*C*v-s⁻¹*S*u)*z 1 ∧
      (fderiv ℝ (diskMap a c s) x z) 1 =
      (s*S*u-s⁻¹*C*v)*z 0 + (s*S*v+s⁻¹*C*u)*z 1 := by
  let u := (a + x 0) / radius a x
  let v := x 1 / radius a x
  let C := Real.cos (angle a s x)
  let S := Real.sin (angle a s x)
  have hr := radius_pos hx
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
  exact fun z => ⟨h0 z,h1 z⟩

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
  have h0 (z : R2) := (diskMap_components (c:=c) hx hs z).1
  have h1 (z : R2) := (diskMap_components (c:=c) hx hs z).2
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
private def p7 {K : Type*} [Field K] (t : K) : K := t - t^3/6 + t^5/120 - t^7/5040
private def p8 {K : Type*} [Field K] (t : K) : K := 1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320
private def p9 {K : Type*} [Field K] (t : K) : K := t - t^3/6 + t^5/120 - t^7/5040 + t^9/362880
private def p10 {K : Type*} [Field K] (t : K) : K := 1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320 - t^10/3628800


private def checkBox (l h v w : ℚ) : Bool :=
  let z := v/h^2
  let Z := w/l^2
  let u := 2*(10000001/10000000:ℚ)*h*p8 v
  decide (u^2 - 2*(753/5000)*u*(p10 ((z+Z)/2) - (Z-z)/2) + (753/5000)^2 ≤ 1)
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
private theorem cert_all : cert 24 (56067/100000) (56067/100000) 0 (18/25) = true := by decide +kernel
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
private theorem bound7 {t : ℝ} (ht : 0 ≤ t) : p7 t ≤ Real.sin t := by
  let f := fun t : ℝ => Real.sin t - p7 t
  have der (z : ℝ) : deriv f z = Real.cos z - lower z := by
    dsimp [f, p7, lower]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f, p7]; fun_prop)
      (by dsimp [f, p7]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (cos_lower (interior_subset hz))
  have hh := mono (by simp) ht ht
  simpa [f, p7] using hh

private theorem bound8 {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ p8 t := by
  let f := fun t : ℝ => p8 t - Real.cos t
  have der (z : ℝ) : deriv f z = Real.sin z - p7 z := by
    dsimp [f, p8, p7]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f, p8]; fun_prop)
      (by dsimp [f, p8]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (bound7 (interior_subset hz))
  have hh := mono (by simp) ht ht
  simpa [f, p8] using hh

private theorem bound9 {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ p9 t := by
  let f := fun t : ℝ => p9 t - Real.sin t
  have der (z : ℝ) : deriv f z = p8 z - Real.cos z := by
    dsimp [f, p9, p8]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f, p9]; fun_prop)
      (by dsimp [f, p9]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (bound8 (interior_subset hz))
  have hh := mono (by simp) ht ht
  simpa [f, p9] using hh

private theorem bound10 {t : ℝ} (ht : 0 ≤ t) : p10 t ≤ Real.cos t := by
  let f := fun t : ℝ => Real.cos t - p10 t
  have der (z : ℝ) : deriv f z = p9 z - Real.sin z := by
    dsimp [f, p10, p9]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f, p10]; fun_prop)
      (by dsimp [f, p10]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (bound9 (interior_subset hz))
  have hh := mono (by simp) ht ht
  simpa [f, p10] using hh


private theorem quadratic_enclosure {u U m b : ℝ} (h0 : 0 ≤ u) (hu : u ≤ U) (hm : m ≤ b)
    (hb : U^2 - 2*(753/5000)*U*m + (753/5000)^2 ≤ 1) :
    u^2 - 2*(753/5000)*u*b + (753/5000)^2 ≤ 1 := by
  have hUb : u*(u-2*(753/5000)*b) ≤ u*(u-2*(753/5000)*m) :=
    mul_le_mul_of_nonneg_left (by linarith) h0
  by_cases ha : u - 2*(753/5000)*m ≤ 0
  · have hh := mul_nonpos_of_nonneg_of_nonpos h0 ha
    nlinarith
  · have hprod := mul_le_mul hu (show u-2*(753/5000)*m ≤ U-2*(753/5000)*m by linarith)
                    (le_of_not_ge ha) (h0.trans hu)
    nlinarith

private def InBox (l h v w : ℚ) (s t : ℝ) : Prop :=
  l ≤ s ∧ s ≤ h ∧ v ≤ t ∧ t ≤ w

private theorem box_sound {l h v w : ℚ} {s t u : ℝ}
    (ok : checkBox l h v w = true) (hl : 0 < l) (hv : 0 ≤ v)
    (inside : InBox l h v w s t) (ht : t ≤ Real.pi / 2)
    (hu : 0 ≤ u) (hU : u ≤ 2*(10000001/10000000)*s*Real.cos t) :
    u^2 - 2*(753/5000)*u*Real.cos (t/s^2) + (753/5000)^2 ≤ 1 := by
  rcases inside with ⟨hls,hsh,hvt,htw⟩
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hv' : 0 ≤ (v:ℝ) := by exact_mod_cast hv
  have hs := hl'.trans_le hls
  have hh := hs.trans_le hsh
  have ht0 := hv'.trans hvt
  have hw := ht0.trans htw
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hv' (by linarith [Real.pi_pos]) hvt
  have hup := bound8 hv'
  have hcos0 := Real.cos_nonneg_of_mem_Icc (show t ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],ht⟩)
  have hU' : u ≤ 2*(10000001/10000000)*(h:ℝ)*p8 (v:ℝ) := by
    calc
      u ≤ 2*(10000001/10000000)*s*Real.cos t := hU
      _ ≤ 2*(10000001/10000000)*(h:ℝ)*p8 (v:ℝ) :=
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
  have hL := bound10 hm
  have hLip := Real.abs_cos_sub_cos_le ((z+Z)/2) (t/s^2)
  have hdist : |(z+Z)/2 - t/s^2| ≤ (Z-z)/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlow : p10 ((z+Z)/2) - (Z-z)/2 ≤ Real.cos (t/s^2) := by
    linarith [le_abs_self (Real.cos ((z+Z)/2) - Real.cos (t/s^2))]
  apply quadratic_enclosure hu hU' hlow
  simp only [checkBox, decide_eq_true_eq] at ok
  dsimp [p8,p10,z,Z] at ok ⊢
  have hc := (Rat.cast_le (K := ℝ)).2 ok
  push_cast at hc
  exact hc
private theorem cert_sound (n : ℕ) {l h v w : ℚ} {s t u : ℝ}
    (ok : cert n l h v w = true) (hl : 0 < l) (hv : 0 ≤ v)
    (inside : InBox l h v w s t) (ht : t ≤ Real.pi / 2)
    (hu : 0 ≤ u) (hU : u ≤ 2*(10000001/10000000)*s*Real.cos t) :
    u^2 - 2*(753/5000)*u*Real.cos (t/s^2) + (753/5000)^2 ≤ 1 := by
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

open Set
private theorem derivative_factor {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 3) :
    Real.cos z + 2*z*Real.sin z ≤ 23/5 := by
  have hs := mul_le_mul_of_nonneg_left (Real.sin_le_one z) (by linarith : 0 ≤ 2*z)
  by_cases h : z ≤ 7/4
  · linarith [Real.cos_le_one z]
  have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (x := z)
    (by linarith [Real.pi_lt_d2]) (by linarith [Real.pi_gt_three])
  by_cases h' : z ≤ 23/10
  · linarith
  have hs' : Real.sin z ≤ Real.pi-z := by
    rw [← Real.sin_pi_sub z]
    exact Real.sin_le (by linarith [Real.pi_gt_three])
  have hprod := mul_le_mul_of_nonneg_left hs' (by linarith : 0 ≤ 2*z)
  have hn := mul_nonneg (by linarith : 0 ≤ z-2) (by linarith [Real.pi_lt_d2] : 0 ≤ z+2-Real.pi)
  nlinarith [Real.pi_lt_d2]
private theorem profile_mono {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 18/25) :
    MonotoneOn (fun s : ℝ =>
      (2*(10000001/10000000)*s*Real.cos t)^2 -
        2*(753/5000)*(2*(10000001/10000000)*s*Real.cos t)*Real.cos (t/s^2) + (753/5000)^2)
      (Icc (1/2) (56067/100000)) := by
  let A : ℝ := 2*(10000001/10000000)*Real.cos t
  let c : ℝ := 753/5000
  change MonotoneOn _ _
  have coslo : (74/100:ℝ) ≤ Real.cos t := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=t),
      mul_nonneg (by linarith : 0 ≤ 18/25-t) (by linarith : 0 ≤ 18/25+t)]
  have hA : 148/100 ≤ A := by dsimp [A]; linarith
  have hats (s : ℝ) (hs : 0 < s) : HasDerivAt (fun x : ℝ => (A*x)^2 -
      2*c*(A*x)*Real.cos (t/x^2) + c^2)
      (2*A*(A*s - c*(Real.cos (t/s^2) + 2*(t/s^2)*Real.sin (t/s^2)))) s := by
    have hl := (hasDerivAt_id s).const_mul A
    have hi := ((hasDerivAt_const s t).div ((hasDerivAt_id s).pow 2) (by change s^2 ≠ 0; positivity)).cos
    apply ((((hl.pow 2).sub ((hl.const_mul (2*c)).mul hi)).add_const (c^2))).congr_deriv
    dsimp
    field_simp [hs.ne']
    ring
  have mono : MonotoneOn (fun x : ℝ => (A*x)^2 - 2*c*(A*x)*Real.cos (t/x^2) + c^2)
      (Icc (1/2) (56067/100000)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro s hs
      exact (hats s (by linarith [hs.1])).continuousAt.continuousWithinAt
    · intro s hs
      exact (hats s (by linarith [(interior_subset hs : s ∈ Icc (1/2:ℝ) (56067/100000)).1])).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := (interior_subset hs : s ∈ Icc (1/2:ℝ) (56067/100000)).1
      have hp : 0 < s := by linarith
      rw [(hats s hp).deriv]
      have hz : t/s^2 ≤ 3 := (div_le_iff₀ (sq_pos_of_pos hp)).2 (by nlinarith [sq_nonneg (s-1/2)])
      have bd := derivative_factor (div_nonneg ht (sq_nonneg _)) hz
      have prod := mul_le_mul hA hs' (by norm_num) (by linarith : 0 ≤ A)
      apply mul_nonneg (by linarith)
      dsimp [c]
      linarith
  convert mono using 1
  dsimp [A,c]
  funext s
  ring

/-- Uniform radial containment for the translated polar map, including the endpoint 56067/100000. -/
theorem radial_enclosure {s t u : ℝ}
    (hs : 1/2 ≤ s) (hS : s ≤ 56067/100000) (ht : |t| ≤ Real.pi/2)
    (hu : 0 ≤ u) (hU : u ≤ 2*(10000001/10000000)*s*Real.cos t) :
    u^2 - 2*(753/5000)*u*Real.cos (t/s^2) + (753/5000)^2 ≤ 1 := by
  have hca : Real.cos |t| = Real.cos t := by rcases le_total 0 t with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]
  have hcb : Real.cos (|t|/s^2) = Real.cos (t/s^2) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_div, Real.cos_neg]
  rw [← hcb]
  rw [← hca] at hU
  by_cases small : |t| ≤ 18/25
  · let T : ℝ := 56067/100000
    let V : ℝ := 2*(10000001/10000000)*T*Real.cos |t|
    have hcos : 0 ≤ Real.cos |t| :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg t,Real.pi_pos],ht⟩
    have hv : 0 ≤ V := by dsimp [V,T]; positivity
    have htop := cert_sound 24 cert_all (by norm_num) (by norm_num)
      (s := T) (t := |t|) (u := V) (by dsimp [InBox,T]; push_cast; exact ⟨by norm_num,by norm_num, by simpa using abs_nonneg t,by simpa using small⟩)
      ht hv (by rfl)
    have m := profile_mono (abs_nonneg t) small (a := s) (b := T)
      ⟨hs,hS⟩ ⟨by norm_num [T],le_rfl⟩ hS
    apply quadratic_enclosure hu hU le_rfl
    exact m.trans htop
  · have ht0 := abs_nonneg t
    have hangle := Real.cos_le_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 18/25 by norm_num) (by linarith [Real.pi_pos] : |t| ≤ Real.pi) (le_of_not_ge small)
    have hup := bound8 (show (0:ℝ) ≤ 18/25 by norm_num)
    have hcos0 : 0 ≤ Real.cos |t| := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],ht⟩
    have hrad : u ≤ 2*(10000001/10000000)*(56067/100000)*p8 (18/25) :=
      hU.trans (mul_le_mul (by linarith) (hangle.trans hup) hcos0 (by norm_num))
    apply quadratic_enclosure hu hrad (Real.neg_one_le_cos _)
    norm_num [p8]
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
theorem translated_mapsTo {s : ℝ} (hs : 1/2 ≤ s) (hS : s ≤ 56067/100000) :
    Set.MapsTo (diskMap (10000001/10000000) (753/5000) s) closedDisk closedDisk := by
  intro x hx
  rw [norm_diskMap]
  let a : ℝ := 10000001/10000000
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
theorem up_to_56067 {s S : ℝ} (hs : 0 < s) (hp : s*S=1) (hmax : s ≤ 56067/100000) :
    Admits s S := by
  by_cases h : s < 1/2
  · exact from_diskMap (by rw [lt_sub_iff_add_lt, lt_div_iff₀ hs]; linarith) hs hp (unshifted_mapsTo hs h)
  · exact from_diskMap (by norm_num) hs hp (translated_mapsTo (le_of_not_gt h) hmax)

theorem up_to_fourteen_twentyfifths {s S : ℝ} (hs : 0 < s) (hp : s*S=1) (hmax : s ≤ 14/25) :
    Admits s S := up_to_56067 hs hp (by linarith)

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

namespace OMA.PolarCutoff
open Real Set

private noncomputable def sample (s w : ℝ) : ℝ := 2*s*cos (s^2*w)*sin w

/-- The maximum upward extent of Panov's limiting polar construction in its first quadrant. -/
private noncomputable def height (s : ℝ) : ℝ := sSup (sample s '' Icc 0 (π/2))

theorem height_attained (s : ℝ) :
    ∃ w ∈ Icc 0 (π/2), height s = sample s w ∧ ∀ u ∈ Icc 0 (π/2), sample s u ≤ sample s w :=
  isCompact_Icc.exists_sSup_image_eq_and_ge ⟨0,⟨le_rfl,by linarith [Real.pi_pos]⟩⟩
    (by unfold sample; fun_prop)

theorem sample_le_height (s : ℝ) {w : ℝ} (hw : w∈Icc 0 (π/2)) : sample s w ≤ height s := by
  obtain ⟨_,_,e,hm⟩ := height_attained s
  rw [e]
  exact hm w hw

theorem height_continuous : Continuous height := by
  apply isCompact_Icc.continuous_sSup (f := sample)
  unfold sample
  fun_prop

theorem height_pos {s : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000) : 0 < height s := by
  have sm : s^2 < 1 := by nlinarith [sq_le_sq₀ (by linarith : 0 ≤ s) (by norm_num : (0:ℝ)≤561/1000) |>.mpr hi]
  have hsc : 0 < cos (s^2*(π/2)) := by
    apply cos_pos_of_mem_Ioo
    constructor
    · nlinarith [mul_nonneg (sq_nonneg s) pi_pos.le,pi_pos]
    · nlinarith [mul_pos (sub_pos.mpr sm) pi_pos]
  have h := sample_le_height s (w:=π/2) ⟨by linarith [pi_pos],le_rfl⟩
  rw [sample, sin_pi_div_two,mul_one] at h
  exact lt_of_lt_of_le (mul_pos (by linarith) hsc) h

theorem height_strictMono : StrictMonoOn height (Icc (14/25) (561/1000)) := by
  intro a ha b hb hab
  obtain ⟨w,hw,e,hm⟩ := height_attained a
  have hp := height_pos ha.1 ha.2
  have hwpos : 0<w := lt_of_le_of_ne hw.1 (by rintro rfl; simp [sample] at e; linarith)
  have sw : 0<sin w := sin_pos_of_pos_of_lt_pi hwpos (by linarith [hw.2,pi_pos])
  have mono : StrictMonoOn (fun s => sample s w) (Icc (14/25) (561/1000)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold sample; fun_prop)
    intro s h
    rw [interior_Icc] at h
    have hs : 0<s := by linarith [h.1]
    have wlo : 0 ≤ s^2*w := mul_nonneg (sq_nonneg _) hw.1
    have wup : s^2*w ≤ 1/2 := by
      have hh := mul_le_mul ((sq_le_sq₀ hs.le (by norm_num : (0:ℝ)≤561/1000)).2 h.2.le)
        (hw.2.trans (show π/2 ≤ 315/200 by linarith [pi_lt_d2])) hw.1 (by norm_num)
      linarith
    have d : deriv (fun s => sample s w) s =
        2*sin w*(cos (s^2*w) - 2*(s^2*w)*sin (s^2*w)) := by
      unfold sample
      simp (disch := fun_prop)
      ring
    rw [d]
    apply mul_pos (by positivity)
    have hsq := (sq_le_sq₀ wlo (by norm_num : (0:ℝ)≤1/2)).2 wup
    have hmul := mul_le_mul_of_nonneg_left (Real.sin_le wlo) wlo
    nlinarith [one_sub_sq_div_two_le_cos (x:=s^2*w)]
  exact e.trans_lt ((mono ha hb hab).trans_le (sample_le_height b hw))

/-- The same height dominates every sample before the first zero of the angular sine. -/
theorem first_halfwave {s t : ℝ} (hs : 0<s) (ht : 0≤t) (ht' : t≤π/2) (hw : t/s^2≤π) :
    2*s*cos t*sin (t/s^2) ≤ height s := by
  let w := t/s^2
  have hw0 : 0≤w := div_nonneg ht (sq_nonneg _)
  have eq : s^2*w=t := by dsimp [w]; field_simp
  by_cases h : w≤π/2
  · have hh := sample_le_height s (w:=w) ⟨hw0,h⟩
    simpa only [sample,eq] using hh
  · have h' : π-w ∈ Icc 0 (π/2) := ⟨by change 0 ≤ π-(t/s^2); linarith, by linarith⟩
    have low := mul_nonneg (sq_nonneg s) h'.1
    have cmp : s^2*(π-w) ≤ t := eq ▸ mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have cm := cos_le_cos_of_nonneg_of_le_pi low (by linarith [pi_pos] : t≤π) cmp
    have sn := sin_nonneg_of_nonneg_of_le_pi hw0 hw
    have hh := sample_le_height s h'
    rw [sample,sin_pi_sub] at hh
    change 2*s*cos t*sin w ≤ height s
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cm (by linarith)) sn).trans hh

end OMA.PolarCutoff

namespace OMA.ChordBarrier
open Real Set
private noncomputable def rootNorm (s v : ℝ) := √(cos v^2+s^4*sin v^2)
private noncomputable def cutoff (s v : ℝ) := s^2*sin v / rootNorm s v
private noncomputable def envelope (s v : ℝ) := s*rootNorm s v
private noncomputable def polarCenter (s v : ℝ) :=
  s*cos v*sin (v/s^2)-s^3*sin v*cos (v/s^2)

private lemma norm_pos {s : ℝ} (hs : 0<s) (v : ℝ) : 0 < rootNorm s v := by
  apply sqrt_pos.mpr
  rcases eq_or_ne (cos v) 0 with h|h
  · have e := cos_sq_add_sin_sq v
    rw [h] at e ⊢
    have : sin v^2=1 := by linarith
    rw [this]
    positivity
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (by positivity)

private lemma norm_sq (s v : ℝ) : rootNorm s v^2 = cos v^2+s^4*sin v^2 :=
  Real.sq_sqrt (by positivity)

private lemma root_der {s : ℝ} (hs : 0<s) (v : ℝ) : HasDerivAt (rootNorm s)
    (((s^4-1)*sin v*cos v)/rootNorm s v) v := by
  have hh := (((hasDerivAt_cos v).pow 2).add (((hasDerivAt_sin v).pow 2).const_mul (s^4))).sqrt
      (Real.sqrt_pos.mp (norm_pos hs v)).ne'
  change HasDerivAt (rootNorm s) _ v at hh
  convert hh using 1
  simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat,Pi.add_apply,Pi.pow_apply]
  change (s^4-1)*sin v*cos v/rootNorm s v = ((2:ℝ)*cos v*(-sin v)+s^4*(2*sin v*cos v))/(2*rootNorm s v)
  field_simp [(norm_pos hs v).ne']
  ring

private lemma cut_der {s : ℝ} (hs : 0<s) (v : ℝ) : HasDerivAt (cutoff s)
    (s^2*cos v/(rootNorm s v)^3) v := by
  have hR := norm_pos hs v
  have hh := (((hasDerivAt_sin v).const_mul (s^2)).div (root_der hs v) hR.ne')
  change HasDerivAt (cutoff s) _ v at hh
  convert hh using 1
  field_simp [hR.ne']
  rw [norm_sq]
  linear_combination -cos v*(Real.cos_sq_add_sin_sq v)

private lemma env_der {s : ℝ} (hs : 0<s) (v : ℝ) : HasDerivAt (envelope s)
    (- (1/s-s^3)*cos v*cutoff s v) v := by
  have h := (root_der hs v).const_mul s
  change HasDerivAt (envelope s) _ v at h
  convert h using 1
  unfold cutoff
  field_simp
  ring

private lemma center_der {s : ℝ} (hs : 0<s) (v : ℝ) : HasDerivAt (polarCenter s)
    ((1/s-s^3)*cos v*cos (v/s^2)) v := by
  let w := (hasDerivAt_id v).div_const (s^2)
  have hh := ((((hasDerivAt_cos v).const_mul s).mul w.sin).sub
       (((hasDerivAt_sin v).const_mul (s^3)).mul w.cos))
  change HasDerivAt (polarCenter s) _ v at hh
  convert hh using 1
  dsimp
  field_simp
  ring

private lemma cos_nonneg_J {v : ℝ} (h : v ∈ Icc 0 (π/2)) : 0 ≤ cos v :=
  cos_nonneg_of_mem_Icc ⟨by linarith [h.1,pi_pos],h.2⟩

private lemma continuous_cut {s : ℝ} (hs : 0<s) : Continuous (cutoff s) :=
  continuous_iff_continuousAt.mpr (fun v => (cut_der hs v).continuousAt)
private lemma continuous_env {s : ℝ} (hs : 0<s) : Continuous (envelope s) :=
  continuous_iff_continuousAt.mpr (fun v => (env_der hs v).continuousAt)
private lemma continuous_center {s : ℝ} (hs : 0<s) : Continuous (polarCenter s) :=
  continuous_iff_continuousAt.mpr (fun v => (center_der hs v).continuousAt)

private lemma cutoff_mono {s : ℝ} (hs : 0<s) : MonotoneOn (cutoff s) (Icc 0 (π/2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (continuous_cut hs).continuousOn
    (fun v _ => (cut_der hs v).differentiableAt.differentiableWithinAt)
  intro v hv
  rw [(cut_der hs v).deriv]
  exact div_nonneg (mul_nonneg (sq_nonneg s) (cos_nonneg_J (interior_subset hv))) (by positivity [norm_pos hs v])

private lemma end_cut {s : ℝ} (hs : 0<s) : cutoff s (π/2)=1 := by
  have hR : rootNorm s (π/2)=s^2 := by
    unfold rootNorm
    rw [cos_pi_div_two,sin_pi_div_two]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (sq_nonneg _)).2
    ring
  simp [cutoff,hR,hs.ne']

private lemma first_contact {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (h₀ : 0 ≤ f 0) (h₁ : f T ≤ 0) :
    ∃ b ∈ Icc 0 T, f b=0 ∧ ∀ v ∈ Icc 0 b, 0 ≤ f v := by
  let S := {v | v ∈ Icc 0 T ∧ f v=0}
  have sc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hf continuousOn_const) (fun _ h => h.1)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hT hf (show (0:ℝ)∈Icc (f T) (f 0) from ⟨h₁,h₀⟩)
  obtain ⟨b,hb⟩ := sc.exists_isLeast ⟨u,hu,he⟩
  refine ⟨b,hb.1.1,hb.1.2,?_⟩
  intro v hv
  by_contra! neg
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) (hv.2.trans hb.1.1.2)
  obtain ⟨x,hx,zero⟩ := intermediate_value_Icc' hv.1 (hf.mono sub)
    (show (0:ℝ) ∈ Icc (f v) (f 0) from ⟨neg.le,h₀⟩)
  have hbx := hb.2 (show x∈S from ⟨sub hx,zero⟩)
  have e : v=b := le_antisymm hv.2 (hbx.trans hx.2)
  rw [e,hb.1.2] at neg
  exact (lt_irrefl _ neg)

private lemma projection_le {s : ℝ} (hs : 0<s) (v z : ℝ) :
    s^3*sin v*cos z+s*cos v*sin z ≤ envelope s v := by
  let A := s^3*sin v
  let B := s*cos v
  have ident : (A*cos z+B*sin z)^2+(A*sin z-B*cos z)^2 = (envelope s v)^2 := by
    calc
      _ = (A^2+B^2)*(cos z^2+sin z^2) := by ring
      _ = _ := by
        rw [cos_sq_add_sin_sq,mul_one]
        unfold A B envelope
        rw [mul_pow s (rootNorm s v),norm_sq]
        ring
  have right : 0 ≤ envelope s v := mul_nonneg hs.le (norm_pos hs v).le
  exact (le_abs_self (A*cos z+B*sin z)).trans
    ((sq_le_sq.mp (by nlinarith only [ident,sq_nonneg (A*sin z-B*cos z)])).trans_eq (abs_of_nonneg right))

private lemma projection_contact {s v z : ℝ} (hs : 0<s) (hv : v∈Icc 0 (π/2))
    (he : cos z=cutoff s v) :
    s^3*sin v*cos z+s*cos v*|sin z|=envelope s v := by
  have R := norm_pos hs v
  have cr : cos z*rootNorm s v=s^2*sin v := (eq_div_iff R.ne').mp he
  have sr : |sin z| *rootNorm s v=cos v := by
    apply (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) R.le) (cos_nonneg_J hv)).mp
    rw [mul_pow,sq_abs]
    have cs := congrArg (fun t : ℝ => t^2) cr
    linear_combination (rootNorm s v)^2*(cos_sq_add_sin_sq z) - cs + (norm_sq s v)
  apply (mul_left_inj' R.ne').mp
  unfold envelope
  linear_combination s^3*sin v*cr + s*cos v*sr - s*(norm_sq s v)

private lemma incr {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x∈Ioo a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  have mono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d,h,_⟩ := hd x hx
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d,h,nn⟩ := hd x hx
      simpa only [h.deriv] using nn
  exact mono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

/-- A straight-chord field on one half-disk incurs at least the vertical height of
the radial construction at any test angle t. -/
theorem one_side_sharp {s t : ℝ} (hs : 0<s) (h1 : s<1) (ht : t∈Icc 0 (π/2))
    (hk : t/s^2 ≤ π) {θ F : ℝ→ℝ} (hc : ContinuousOn θ (Icc 0 (π/2)))
    (bound : ∀ v∈Icc 0 (π/2), |θ v|≤v) (fc : ContinuousOn F (Icc 0 (π/2))) (zero : F 0=0)
    (der : ∀ v∈Ioo 0 (π/2), HasDerivAt F ((1/s-s^3)*cos v*cos (θ v/s^2)) v) :
    ∃ b∈Icc 0 (π/2), (2*s*cos t*sin (t/s^2) ≤ F b + s^3*sin b*cos (θ b/s^2) + s*cos b*|sin (θ b/s^2)|) ∧
      (0 < t → (∀ x∈Ioo 0 (π/2), |θ x|<x) → 2*s*cos t*sin (t/s^2) < F b + s^3*sin b*cos (θ b/s^2) + s*cos b*|sin (θ b/s^2)|) := by
  let J := Icc (0:ℝ) (π/2)
  have zJ : (0:ℝ)∈J := ⟨le_rfl,by linarith [pi_pos]⟩
  have t0 : θ 0=0 := abs_nonpos_iff.mp (bound 0 zJ)
  have coef : 0 ≤ 1/s-s^3 := by
    have p : s^4 ≤ 1^4 := pow_le_pow_left₀ hs.le h1.le 4
    apply sub_nonneg.mpr; apply (le_div_iff₀ hs).mpr
    nlinarith
  let g := fun v => cos (θ v/s^2)-cutoff s v
  have gc : ContinuousOn g J := (Real.continuous_cos.comp_continuousOn (hc.div_const _)).sub (continuous_cut hs).continuousOn
  have init : 0 ≤ g 0 := by simp [g,cutoff,t0]
  have last : g (π/2) ≤ 0 := by dsimp only [g]; rw [end_cut hs]; linarith [cos_le_one (θ (π/2)/s^2)]
  obtain ⟨b,hb,eqb,upto⟩ := first_contact zJ.2 gc init last
  have contact : cos (θ b/s^2)=cutoff s b := sub_eq_zero.mp eqb
  refine ⟨b,hb,?_⟩
  rw [add_assoc,projection_contact hs hb contact]
  have order_cos {v : ℝ} (hv : v∈Icc 0 t) : cos (v/s^2) ≤ cos (θ v/s^2) := by
    rw [←cos_abs (θ v/s^2)]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ((div_le_div_of_nonneg_right hv.2 (sq_nonneg s)).trans hk)
    rw [abs_div,abs_of_pos (sq_pos_of_pos hs)]
    exact div_le_div_of_nonneg_right (bound v ⟨hv.1,hv.2.trans ht.2⟩) (sq_nonneg s)
  have compare {u : ℝ} (hu : u∈Icc 0 t) : polarCenter s u ≤ F u := by
    have d : 0 ≤ F u-polarCenter s u := by
      have result := incr (f:=fun x => F x-polarCenter s x) hu.1
        ((fc.mono (Icc_subset_Icc le_rfl (hu.2.trans ht.2))).sub (continuous_center hs).continuousOn)
        (by
          intro x hx
          have H := der x ⟨hx.1,hx.2.trans_le (hu.2.trans ht.2)⟩
          refine ⟨_, H.sub (center_der hs x), ?_⟩
          apply sub_nonneg.mpr
          exact mul_le_mul_of_nonneg_left (order_cos ⟨hx.1.le,hx.2.le.trans hu.2⟩)
            (mul_nonneg coef (cos_nonneg_J ⟨hx.1.le,hx.2.le.trans (hu.2.trans ht.2)⟩)))
      simpa [zero,polarCenter] using result
    linarith
  have strict_compare {u : ℝ} (hu : 0 < u) (hut : u ≤ t)
      (strict : ∀ x∈Ioo 0 (π/2), |θ x| < x) : polarCenter s u < F u := by
    have cp : 0 < 1/s-s^3 := by
      have hh := pow_lt_pow_left₀ h1 hs.le (by decide : 4 ≠ 0)
      rw [sub_pos,lt_div_iff₀ hs]
      nlinarith
    have mono : StrictMonoOn (fun x => F x-polarCenter s x) (Icc 0 u) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((fc.mono (Icc_subset_Icc le_rfl (hut.trans ht.2))).sub (continuous_center hs).continuousOn)
      intro x hx
      rw [interior_Icc] at hx
      have hh : x∈Ioo 0 (π/2) := ⟨hx.1,hx.2.trans_le (hut.trans ht.2)⟩
      rw [((der x hh).sub (center_der hs x)).deriv]
      apply sub_pos.mpr
      apply mul_lt_mul_of_pos_left _ (mul_pos cp (cos_pos_of_mem_Ioo ⟨by linarith [hh.1,pi_pos],hh.2⟩))
      rw [←cos_abs (θ x/s^2)]
      apply cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
        ((div_le_div_of_nonneg_right (hx.2.le.trans hut) (sq_nonneg s)).trans hk)
      rw [abs_div,abs_of_pos (sq_pos_of_pos hs)]
      exact div_lt_div_of_pos_right (strict x hh) (sq_pos_of_pos hs)
    have hh := mono (a:=0) (b:=u) ⟨le_rfl,hu.le⟩ ⟨hu.le,le_rfl⟩ hu
    simpa [zero,polarCenter] using hh
  have bpos : 0 < b := lt_of_le_of_ne hb.1 (by
    rintro rfl
    simp [t0,cutoff] at contact)

  have polar_height : 2*s*cos t*sin (t/s^2) ≤ polarCenter s t+envelope s t := by
    have h := projection_le hs t (t/s^2)
    dsimp [polarCenter]
    linarith
  rcases le_total t b with tb|bt
  · have inc := incr (f:=fun x => F x+envelope s x) tb
      ((fc.mono (Icc_subset_Icc ht.1 hb.2)).add (continuous_env hs).continuousOn)
      (by
        intro x hx
        have df := der x ⟨ht.1.trans_lt hx.1,hx.2.trans_le hb.2⟩
        refine ⟨_,df.add (env_der hs x),?_⟩
        have before := upto x ⟨ht.1.trans hx.1.le,hx.2.le⟩
        change 0 ≤ cos (θ x/s^2)-cutoff s x at before
        have p := mul_nonneg (mul_nonneg coef (cos_nonneg_J ⟨ht.1.trans hx.1.le,hx.2.le.trans hb.2⟩)) before
        linarith)
    constructor
    · linarith [compare (u:=t) ⟨ht.1,le_rfl⟩]
    · intro tp strict
      linarith [strict_compare tp le_rfl strict]
  · have dec := incr (f:=fun x => -(polarCenter s x + envelope s x)) bt
      (((continuous_center hs).add (continuous_env hs)).neg.continuousOn)
      (by
        intro x hx
        refine ⟨_, ((center_der hs x).add (env_der hs x)).neg, ?_⟩
        have xb : b/s^2 ≤ x/s^2 := by gcongr; exact hx.1.le
        have xt : x/s^2 ≤ t/s^2 := by gcongr; exact hx.2.le
        have part := cos_le_cos_of_nonneg_of_le_pi (div_nonneg hb.1 (sq_nonneg _)) (xt.trans hk) xb
        have cmp := order_cos (v:=b) ⟨hb.1,bt⟩
        rw [contact] at cmp
        have jx : x∈J := ⟨hb.1.trans hx.1.le,hx.2.le.trans ht.2⟩
        have mid := cutoff_mono hs hb jx hx.1.le
        have nn := mul_nonneg (mul_nonneg coef (cos_nonneg_J jx)) (sub_nonneg.mpr (part.trans (cmp.trans mid)))
        linarith)
    constructor
    · linarith [compare (u:=b) ⟨hb.1,bt⟩]
    · intro _ strict
      linarith [strict_compare bpos bt strict]
theorem one_side_barrier {s t : ℝ} (hs : 0<s) (h1 : s<1) (ht : t∈Icc 0 (π/2))
    (hk : t/s^2 ≤ π) {θ F : ℝ→ℝ} (hc : ContinuousOn θ (Icc 0 (π/2)))
    (bound : ∀ v∈Icc 0 (π/2), |θ v|≤v) (fc : ContinuousOn F (Icc 0 (π/2))) (zero : F 0=0)
    (der : ∀ v∈Ioo 0 (π/2), HasDerivAt F ((1/s-s^3)*cos v*cos (θ v/s^2)) v) :
    ∃ b∈Icc 0 (π/2), 2*s*cos t*sin (t/s^2) ≤
      F b + s^3*sin b*cos (θ b/s^2) + s*cos b*|sin (θ b/s^2)| := by
  obtain ⟨b,hb,h,_⟩ := one_side_sharp hs h1 ht hk hc bound fc zero der
  exact ⟨b,hb,h⟩

end OMA.ChordBarrier

namespace OMA.ChordRegularity
open Real Set

/-- Nonvanishing of the chord-coordinate Jacobian throughout a chord bounds the turning rate. -/
theorem slope_of_regular (p : ℝ) (reg : ∀ t ∈ Ioo (-1:ℝ) 1, 1+t*p ≠ 0) : |p| ≤ 1 := by
  by_contra! h
  have hp : p ≠ 0 := by intro e; norm_num [e] at h
  have hinv : |-(1/p)| < 1 := by
    rw [abs_neg,abs_div,abs_one,div_lt_one (abs_pos.mpr hp)]
    exact h
  apply reg (-(1/p)) (abs_lt.mp hinv)
  field_simp
  norm_num

/-- Cartesian chord coordinates. The normalized chord coordinate t ranges between -1 and 1. -/
private noncomputable def chordX (a v t : ℝ) := -sin v*sin a + t*cos v*cos a
private noncomputable def chordY (a v t : ℝ) :=  sin v*cos a + t*cos v*sin a

/-- The Cartesian determinant is cos²(v) (1+t θ'(v)), in parameter order (t,v). -/
theorem chord_det {θ : ℝ → ℝ} {v p : ℝ} (d : HasDerivAt θ p v) (t : ℝ) :
    (deriv (fun z => chordX (θ v) v z) t) * (deriv (fun u => chordY (θ u) u t) v) -
    (deriv (fun z => chordY (θ v) v z) t) * (deriv (fun u => chordX (θ u) u t) v) =
    cos v ^ 2 * (1+t*p) := by
  have dx : HasDerivAt (fun u => chordX (θ u) u t) _ v :=
    (((hasDerivAt_sin v).neg.mul d.sin).add (((hasDerivAt_cos v).const_mul t).mul d.cos))
  have dy : HasDerivAt (fun u => chordY (θ u) u t) _ v :=
    (((hasDerivAt_sin v).mul d.cos).add (((hasDerivAt_cos v).const_mul t).mul d.sin))
  have ex : HasDerivAt (fun z => chordX (θ v) v z) ((1*cos v)*cos (θ v)) t :=
    (((hasDerivAt_id t).mul_const (cos v)).mul_const (cos (θ v))).const_add _
  have ey : HasDerivAt (fun z => chordY (θ v) v z) ((1*cos v)*sin (θ v)) t :=
    (((hasDerivAt_id t).mul_const (cos v)).mul_const (sin (θ v))).const_add _
  rw [dx.deriv,dy.deriv,ex.deriv,ey.deriv]
  simp only [Pi.neg_apply]
  linear_combination (cos v^2*(1+t*p))*(cos_sq_add_sin_sq (θ v))

/-- A regular chord coordinate system automatically satisfies the pointwise turning-rate bound. -/
theorem slope_of_cartesian_regular {θ : ℝ → ℝ} {v p : ℝ} (d : HasDerivAt θ p v)
    (reg : ∀ t∈Ioo (-1:ℝ) 1,
      (deriv (fun z => chordX (θ v) v z) t) * (deriv (fun u => chordY (θ u) u t) v) -
      (deriv (fun z => chordY (θ v) v z) t) * (deriv (fun u => chordX (θ u) u t) v) ≠ 0) :
    |p| ≤ 1 := by
  apply slope_of_regular
  intro t ht hzero
  apply reg t ht
  rw [chord_det d t,hzero,mul_zero]
end OMA.ChordRegularity

open Set


open Set

namespace OMA.NearThresholdSample

private noncomputable def cos4 (x : ℝ) : ℝ := 1-x^2/2+x^4/24
private noncomputable def sin5 (x : ℝ) : ℝ := x-x^3/6+x^5/120
private noncomputable def cos6 (x : ℝ) : ℝ := cos4 x-x^6/720
private noncomputable def sin7 (x : ℝ) : ℝ := sin5 x-x^7/5040
private noncomputable def cos8 (x : ℝ) : ℝ := cos6 x+x^8/40320
private noncomputable def sin9 (x : ℝ) : ℝ := sin7 x+x^9/362880
private noncomputable def cos10 (x : ℝ) : ℝ := cos8 x-x^10/3628800
private noncomputable def sin11 (x : ℝ) : ℝ := sin9 x-x^11/39916800

private theorem nonneg_from_deriv {f : ℝ → ℝ} (h0 : f 0 = 0) (hc : Continuous f)
    (hd : Differentiable ℝ f) (hder : ∀ t ≥ 0, 0 ≤ deriv f t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  rw [← h0]
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    hc.continuousOn hd.differentiableOn (fun t ht => hder t (interior_subset ht))
  exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

private theorem cos4_upper {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ cos4 x := by
  let f := fun t : ℝ => cos4 t - Real.cos t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4])
    (by dsimp [f, cos4]; fun_prop)
    (by dsimp [f, cos4]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = Real.sin t - (t-t^3/6) := by
    dsimp [f, cos4]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (Real.sin_ge_sub_cube ht)

private theorem sin5_upper {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sin5 x := by
  let f := fun t : ℝ => sin5 t - Real.sin t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, sin5])
    (by dsimp [f, cos4, sin5]; fun_prop)
    (by dsimp [f, cos4, sin5]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = cos4 t - Real.cos t := by
    dsimp [f, cos4, sin5]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (cos4_upper ht)

private theorem cos6_lower {x : ℝ} (hx : 0 ≤ x) : cos6 x ≤ Real.cos x := by
  let f := fun t : ℝ => Real.cos t - cos6 t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, sin5])
    (by dsimp [f, cos4, cos6, sin5]; fun_prop)
    (by dsimp [f, cos4, cos6, sin5]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = sin5 t - Real.sin t := by
    dsimp [f, cos4, cos6, sin5]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (sin5_upper ht)

private theorem sin7_lower {x : ℝ} (hx : 0 ≤ x) : sin7 x ≤ Real.sin x := by
  let f := fun t : ℝ => Real.sin t - sin7 t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, sin5, sin7])
    (by dsimp [f, cos4, cos6, sin5, sin7]; fun_prop)
    (by dsimp [f, cos4, cos6, sin5, sin7]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = Real.cos t - cos6 t := by
    dsimp [f, cos4, cos6, sin5, sin7]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (cos6_lower ht)

private theorem cos8_upper {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ cos8 x := by
  let f := fun t : ℝ => cos8 t - Real.cos t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, cos8, sin5, sin7])
    (by dsimp [f, cos4, cos6, cos8, sin5, sin7]; fun_prop)
    (by dsimp [f, cos4, cos6, cos8, sin5, sin7]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = Real.sin t - sin7 t := by
    dsimp [f, cos4, cos6, cos8, sin5, sin7]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (sin7_lower ht)

private theorem sin9_upper {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sin9 x := by
  let f := fun t : ℝ => sin9 t - Real.sin t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, cos8, sin5, sin7, sin9])
    (by dsimp [f, cos4, cos6, cos8, sin5, sin7, sin9]; fun_prop)
    (by dsimp [f, cos4, cos6, cos8, sin5, sin7, sin9]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = cos8 t - Real.cos t := by
    dsimp [f, cos4, cos6, cos8, sin5, sin7, sin9]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (cos8_upper ht)

private theorem cos10_lower {x : ℝ} (hx : 0 ≤ x) : cos10 x ≤ Real.cos x := by
  let f := fun t : ℝ => Real.cos t - cos10 t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9])
    (by dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9]; fun_prop)
    (by dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = sin9 t - Real.sin t := by
    dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (sin9_upper ht)

private theorem sin11_lower {x : ℝ} (hx : 0 ≤ x) : sin11 x ≤ Real.sin x := by
  let f := fun t : ℝ => Real.sin t - sin11 t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9, sin11])
    (by dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9, sin11]; fun_prop)
    (by dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9, sin11]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = Real.cos t - cos10 t := by
    dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9, sin11]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (cos10_lower ht)


private noncomputable def left : ℝ := 56068/100000
private noncomputable def right : ℝ := 561/1000
private noncomputable def w : ℝ := 14213/10000

private theorem height_left : 1 < 2*left*Real.cos (w*left^2)*Real.sin w := by
  have hT : 0 ≤ w*left^2 := by norm_num [w, left]
  have hw : 0 ≤ w := by norm_num [w]
  have hsin : 0 ≤ sin11 w := by norm_num [w, sin11, sin9, sin7, sin5]
  have hcos : 0 ≤ cos10 (w*left^2) := by norm_num [w, left, cos10, cos8, cos6, cos4]
  have hc : cos10 (w*left^2) ≤ Real.cos (w*left^2) := cos10_lower hT
  have hs : sin11 w ≤ Real.sin w := sin11_lower hw
  have h2 : 0 ≤ 2*left := by norm_num [left]
  calc
    1 < 2*left*cos10 (w*left^2)*sin11 w := by
      norm_num [left, w, cos10, cos8, cos6, cos4, sin11, sin9, sin7, sin5]
    _ ≤ 2*left*Real.cos (w*left^2)*sin11 w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc h2) hsin
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg h2 (hcos.trans hc))

private theorem t_bounds {s : ℝ} (hs : s ∈ Icc left right) : 0 ≤ w*s^2 ∧ w*s^2 ≤ 1/2 := by
  have hw : 0 ≤ w := by norm_num [w]
  constructor
  · exact mul_nonneg hw (sq_nonneg _)
  · have hlo : 0 ≤ s := (by norm_num [left] : 0 ≤ left).trans hs.1
    have hhi : 0 ≤ right := by norm_num [right]
    have h := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hlo hhi).2 hs.2) hw
    exact h.trans (by norm_num [w, right])

private theorem g_mono : MonotoneOn (fun s : ℝ => s*Real.cos (w*s^2)) (Icc left right) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc left right) (by fun_prop) (by fun_prop)
  intro s hs
  have hd : deriv (fun s : ℝ => s*Real.cos (w*s^2)) s =
      Real.cos (w*s^2)-(2*(w*s^2))*Real.sin (w*s^2) := by
    simp (disch := fun_prop)
    ring
  rw [hd]
  let t := w*s^2
  have ht := t_bounds (interior_subset hs)
  change 0 ≤ t ∧ t ≤ 1/2 at ht
  change 0 ≤ Real.cos t-2*t*Real.sin t
  have hc0 : 1-t^2/2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have hsin : 2*t*Real.sin t ≤ 2*t*t :=
    mul_le_mul_of_nonneg_left (Real.sin_le ht.1) (mul_nonneg (by norm_num) ht.1)
  have hsq : t^2 ≤ (1/2:ℝ)^2 := (sq_le_sq₀ ht.1 (by norm_num)).2 ht.2
  nlinarith

/-- The rational sample t = 1.4213 s² has strict height above one throughout
the interval from 0.56068 to 0.561. -/
theorem strict_sample_height_near_threshold {s : ℝ}
    (hs : 56068/100000 ≤ s) (hs' : s ≤ 561/1000) :
    ∃ t ∈ Icc 0 (Real.pi/2), t/s^2 ≤ Real.pi ∧
      1 < 2*s*Real.cos t*Real.sin (t/s^2) := by
  have hm : s ∈ Icc left right := ⟨hs, hs'⟩
  have hsp : 0 < s := lt_of_lt_of_le (by norm_num [left] : 0 < left) hm.1
  have ht := t_bounds hm
  have he : w*s^2/s^2 = w := by field_simp [hsp.ne']
  refine ⟨w*s^2, ⟨ht.1, by linarith [ht.2, Real.pi_gt_three]⟩, ?_, ?_⟩
  · rw [he]
    have hw : w ≤ 3 := by norm_num [w]
    linarith [Real.pi_gt_three]
  · rw [he]
    have hL : left ∈ Icc left right := ⟨le_rfl, by norm_num [left,right]⟩
    have h := g_mono hL hm hm.1
    have hsin : 0 ≤ Real.sin w := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num [w])
      (by
        have hw : w ≤ 3 := by norm_num [w]
        linarith [Real.pi_gt_three])
    exact height_left.trans_le (by
      have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*Real.sin w by positivity)
      linarith [hh])

end OMA.NearThresholdSample



namespace OMA.ChordBridge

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
  decide (1 < 2*l*lowerCos θ*lowerSin (θ/h^2))

private def certify (θ : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, l, h => check θ l h
  | n+1, l, h => check θ l h ||
      (certify θ n l ((l+h)/2) && certify θ n ((l+h)/2) h)

private theorem check_sound {θ l h : ℚ} {s : ℝ}
    (hθ : 0 ≤ (θ:ℝ)) (hc : 0 ≤ lowerCos (θ:ℝ)) (hl : 0 ≤ (l:ℝ))
    (hls : (l:ℝ) ≤ s) (hsh : s ≤ (h:ℝ)) (hs : 0 < s)
    (hθs : (θ:ℝ)/s^2 ≤ Real.pi/2) (hcheck : check θ l h = true) :
    1 < 2*s*Real.cos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) := by
  have hq : 1 < 2*l*lowerCos θ*lowerSin (θ/h^2) := of_decide_eq_true hcheck
  have hr : 1 < 2*(l:ℝ)*lowerCos (θ:ℝ)*lowerSin ((θ:ℝ)/(h:ℝ)^2) := by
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
    1 < 2*(l:ℝ)*lowerCos (θ:ℝ)*lowerSin ((θ:ℝ)/(h:ℝ)^2) := hr
    _ ≤ 2*(l:ℝ)*lowerCos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 2*s*Real.cos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) := by
      gcongr

private theorem certify_sound {θ : ℚ} {s : ℝ}
    (hθ : 0 ≤ (θ:ℝ)) (hc : 0 ≤ lowerCos (θ:ℝ)) (hs : 0 < s)
    (hθs : (θ:ℝ)/s^2 ≤ Real.pi/2) (n : ℕ) {l h : ℚ}
    (hl : 0 ≤ (l:ℝ)) (hls : (l:ℝ) ≤ s) (hsh : s ≤ (h:ℝ))
    (hcert : certify θ n l h = true) :
    1 < 2*s*Real.cos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) := by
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
    1 < 2*s*Real.cos (9/20)*Real.sin ((9/20)/s^2) := by
  have hs : 0 < s := by linarith
  have h : (9/20 : ℝ) / s^2 ≤ Real.pi/2 := by
    have hs2 : (561/1000:ℝ)^2 ≤ s^2 := by gcongr
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    have ht := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ Real.pi/2 by positivity)
    have ht' := mul_lt_mul_of_pos_right Real.pi_gt_three (show 0 < (561/1000:ℝ)^2 by norm_num)
    nlinarith
  have hcheck : certify (9/20) 14 (561/1000) (7/10) = true := by decide +kernel
  have hbound := certify_sound (θ := (9/20 : ℚ)) (s := s) (by norm_num)
    (by norm_num [lowerCos, upperCos]) hs (by norm_num; exact h) 14
    (by norm_num : 0 ≤ ((561/1000:ℚ):ℝ)) (by norm_num; exact hl) (by norm_num; exact hh) hcheck
  norm_num at hbound ⊢
  exact hbound

private theorem angle_mid_height {s : ℝ} (hl : 7/10 ≤ s) (hh : s ≤ 71/100) :
    1 < 2*s*Real.cos (1/2)*Real.sin ((1/2)/s^2) := by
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

private theorem angle_hi_height {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hs₂ : 1/2 < s^2) :
    1 < 2*s*Real.cos (Real.pi/4)*Real.sin ((Real.pi/4)/s^2) := by
  let z := (Real.pi/4)/s^2
  have hsp : 0 < s^2 := sq_pos_of_pos hs
  have hs' : s^2 < 1 := by nlinarith [mul_pos hs (sub_pos.mpr hs₁)]
  have hzl : Real.pi/4 < z := (lt_div_iff₀ hsp).2 <|
    by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hs')]
  have hzu : z < Real.pi/2 := (div_lt_iff₀ hsp).2 <|
    by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hs₂)]
  have hz : 0 ≤ z := by linarith [Real.pi_pos]
  have hb := Real.mul_lt_sin (x := 2*z-Real.pi/2) (by linarith) (by linarith)
  rw [Real.sin_sub_pi_div_two, Real.cos_two_mul] at hb
  have hratio : 2/Real.pi*(2*z-Real.pi/2) = 1/s^2-1 := by
    dsimp [z]
    field_simp [hs.ne', Real.pi_ne_zero]
    ring
  rw [hratio] at hb
  have htrig := Real.sin_sq_add_cos_sq z
  have hr : 1/s^2 < 2*(Real.sin z)^2 := by linarith
  have hr' := (div_lt_iff₀ hsp).1 hr
  have hc : (Real.cos (Real.pi/4))^2 = 1/2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change 1 < 2*s*Real.cos (Real.pi/4)*Real.sin z
  have hn : 0 ≤ 2*s*Real.cos (Real.pi/4)*Real.sin z := by
    have hcos : 0 ≤ Real.cos (Real.pi/4) := by rw [Real.cos_pi_div_four]; positivity
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith [Real.pi_pos])
    positivity
  apply (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1) hn).mp
  calc
    1^2 = (1:ℝ) := by norm_num
    _ < 2*(Real.sin z)^2 * s^2 := hr'
    _ = (2*s*Real.cos (Real.pi/4)*Real.sin z)^2 := by
      rw [mul_pow, mul_pow, mul_pow, hc]
      ring


/-- A sample with strict obstruction height for every s in the upper range. -/
private theorem strict_sample_height_coarse {s : ℝ} (hlo : 561/1000 ≤ s) (hhi : s < 1) :
    ∃ t ∈ Icc 0 (Real.pi/2), t/s^2 ≤ Real.pi ∧
      1 < 2*s*Real.cos t*Real.sin (t/s^2) := by
  have hs : 0 < s := by linarith
  have hp : 0 < s^2 := sq_pos_of_pos hs
  by_cases h : s ≤ 7/10
  · refine ⟨9/20, ⟨by norm_num, by linarith [Real.pi_gt_three]⟩,
      ?_, angle_lo_height hlo h⟩
    have hsq : (561/1000:ℝ)^2 ≤ s^2 := by gcongr
    apply (div_le_iff₀ hp).2
    nlinarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le,
      mul_lt_mul_of_pos_right Real.pi_gt_three (show 0 < (561/1000:ℝ)^2 by norm_num)]
  · by_cases h' : s ≤ 71/100
    · refine ⟨1/2, ⟨by norm_num, by linarith [Real.pi_gt_three]⟩,
        ?_, angle_mid_height (le_of_not_ge h) h'⟩
      have hl : (7/10:ℝ) ≤ s := le_of_not_ge h
      have hsq : (7/10:ℝ)^2 ≤ s^2 := by gcongr
      apply (div_le_iff₀ hp).2
      nlinarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le,
        mul_lt_mul_of_pos_right Real.pi_gt_three (show 0 < (7/10:ℝ)^2 by norm_num)]
    · have hl : (71/100:ℝ) ≤ s := le_of_not_ge h'
      have hsq : (71/100:ℝ)^2 ≤ s^2 := by gcongr
      have h₂ : 1/2 < s^2 := by linarith
      refine ⟨Real.pi/4, ⟨by positivity, by linarith [Real.pi_pos]⟩,
        ?_, angle_hi_height hs hhi h₂⟩
      apply (div_le_iff₀ hp).2
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h₂.le)]

theorem strict_sample_height {s : ℝ} (hlo : 56068/100000 ≤ s) (hhi : s < 1) :
    ∃ t ∈ Icc 0 (Real.pi/2), t/s^2 ≤ Real.pi ∧ 1 < 2*s*Real.cos t*Real.sin (t/s^2) := by
  by_cases h : s ≤ 561/1000
  · exact OMA.NearThresholdSample.strict_sample_height_near_threshold hlo h
  · exact strict_sample_height_coarse (le_of_not_ge h) hhi

end OMA.ChordBridge


namespace OMA.ChordBridge

/-- The signed midpoint derivative induced by scaling the tangential and normal
directions by s and 1/s, respectively. -/
private noncomputable def midpointSlope (s v θ q : ℝ) : ℝ :=
  (1 / s) * Real.cos v * Real.cos (θ / s^2) -
    s * Real.sin v * q * Real.sin (θ / s^2)

/-- Derivative of the midpoint height after subtracting its explicit boundary term. -/
theorem hasDerivAt_primitive {s v q : ℝ} {θ m : ℝ → ℝ} (hs : 0 < s)
    (hθ : HasDerivAt θ q v) (hm : HasDerivAt m (midpointSlope s v (θ v) q) v) :
    HasDerivAt
      (fun v => m v - m 0 - s^3 * (Real.sin v * Real.cos (θ v / s^2)))
      ((1/s-s^3)*Real.cos v*Real.cos (θ v/s^2)) v := by
  have hc := (hθ.div_const (s^2)).cos
  have hterm := ((Real.hasDerivAt_sin v).mul hc).const_mul (s^3)
  have hsub := (hm.sub_const (m 0)).sub hterm
  change HasDerivAt
    (fun v => m v - m 0 - s^3 * (Real.sin v * Real.cos (θ v / s^2))) _ v at hsub
  apply hsub.congr_deriv
  unfold midpointSlope
  field_simp [hs.ne']
  ring

/-- A chord angle starting at zero and turning at speed at most one has
absolute angle bounded by absolute signed foot parameter. -/
theorem angle_bound_of_slope {θ q : ℝ → ℝ} (hz : θ 0 = 0)
    (hd : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1) :
    ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |θ v| ≤ |v| := by
  intro v hv
  have hzmem : (0 : ℝ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [Real.pi_pos], by positivity⟩
  have h := (convex_Icc (-(Real.pi/2)) (Real.pi/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hq x hx) hzmem hv
  simpa only [hz, sub_zero, one_mul, Real.norm_eq_abs] using h

/-- The analytic barrier applied to one half of the chord family. -/
private def OneSideBarrier : Prop :=
  ∀ {s t : ℝ}, 0 < s → s < 1 → t ∈ Icc 0 (Real.pi/2) → t/s^2 ≤ Real.pi →
    ∀ {θ F : ℝ → ℝ}, ContinuousOn θ (Icc 0 (Real.pi/2)) →
      (∀ v ∈ Icc 0 (Real.pi/2), |θ v| ≤ v) →
      ContinuousOn F (Icc 0 (Real.pi/2)) → F 0 = 0 →
      (∀ v ∈ Ioo 0 (Real.pi/2),
        HasDerivAt F ((1/s-s^3)*Real.cos v*Real.cos (θ v/s^2)) v) →
      ∃ b ∈ Icc 0 (Real.pi/2),
        2*s*Real.cos t*Real.sin (t/s^2) ≤
          F b + s^3*Real.sin b*Real.cos (θ b/s^2) +
            s*Real.cos b*|Real.sin (θ b/s^2)|

private theorem one_side_endpoint_excess (hb : OneSideBarrier)
    {s t : ℝ} {θ q m : ℝ → ℝ} (hs : 0 < s) (h1 : s < 1)
    (ht : t ∈ Icc 0 (Real.pi/2)) (hk : t/s^2 ≤ Real.pi)
    (hθ : ContinuousOn θ (Icc 0 (Real.pi/2)))
    (bound : ∀ v ∈ Icc 0 (Real.pi/2), |θ v| ≤ v)
    (hm : ContinuousOn m (Icc 0 (Real.pi/2)))
    (hθ' : ∀ v ∈ Ioo 0 (Real.pi/2), HasDerivAt θ (q v) v)
    (hm' : ∀ v ∈ Ioo 0 (Real.pi/2), HasDerivAt m (midpointSlope s v (θ v) (q v)) v) :
    ∃ b ∈ Icc 0 (Real.pi/2),
      2*s*Real.cos t*Real.sin (t/s^2) ≤
        m b - m 0 + s*Real.cos b*|Real.sin (θ b/s^2)| := by
  let F : ℝ → ℝ := fun v => m v - m 0 - s^3 * (Real.sin v * Real.cos (θ v / s^2))
  have hF : ContinuousOn F (Icc 0 (Real.pi/2)) := by
    dsimp [F]
    fun_prop
  obtain ⟨b, hbi, hval⟩ :=
    hb hs h1 ht hk hθ bound hF (by simp [F])
      (fun v hv => hasDerivAt_primitive hs (hθ' v hv) (hm' v hv))
  refine ⟨b, hbi, hval.trans_eq ?_⟩
  dsimp [F]
  ring

private theorem signed_endpoint_strict
    {s t : ℝ} {θ q m : ℝ → ℝ} (hs : 0 < s) (h1 : s < 1)
    (ht : t ∈ Icc 0 (Real.pi/2)) (hk : t/s^2 ≤ Real.pi)
    (hθ : ContinuousOn θ (Icc 0 (Real.pi/2)))
    (bound : ∀ v ∈ Icc 0 (Real.pi/2), |θ v| ≤ v)
    (tp : 0<t) (strict : ∀ x∈Ioo 0 (Real.pi/2), |θ x|<x)
    (hm : ContinuousOn m (Icc 0 (Real.pi/2)))
    (hθ' : ∀ v ∈ Ioo 0 (Real.pi/2), HasDerivAt θ (q v) v)
    (hm' : ∀ v ∈ Ioo 0 (Real.pi/2), HasDerivAt m (midpointSlope s v (θ v) (q v)) v) :
    ∃ b ∈ Icc 0 (Real.pi/2),
      2*s*Real.cos t*Real.sin (t/s^2) <
        m b - m 0 + s*Real.cos b*|Real.sin (θ b/s^2)| := by
  let F : ℝ → ℝ := fun v => m v - m 0 - s^3 * (Real.sin v * Real.cos (θ v / s^2))
  have hF : ContinuousOn F (Icc 0 (Real.pi/2)) := by
    dsimp [F]
    fun_prop
  obtain ⟨b, hbi, _, hval⟩ :=
    OMA.ChordBarrier.one_side_sharp hs h1 ht hk hθ bound hF (by simp [F])
      (fun v hv => hasDerivAt_primitive hs (hθ' v hv) (hm' v hv))
  refine ⟨b, hbi, (hval tp strict).trans_eq ?_⟩
  dsimp [F]
  ring

theorem no_contained_vertical_at_test (hb : OneSideBarrier)
    {s t : ℝ} {θ q m : ℝ → ℝ} (hs : 0<s) (h1 : s < 1)
    (ht : t∈Icc 0 (Real.pi/2)) (hk : t/s^2≤Real.pi) (hheight : 1≤2*s*Real.cos t*Real.sin (t/s^2))
    (equality : 1=2*s*Real.cos t*Real.sin (t/s^2) → ∀ x∈Ioo 0 (Real.pi/2), |θ x|<x)
    (hθ : ContinuousOn θ (Icc (-(Real.pi/2)) (Real.pi/2)))
    (hm : ContinuousOn m (Icc (-(Real.pi/2)) (Real.pi/2)))
    (bound : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |θ v| ≤ |v|)
    (hθ' : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hm' : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2),
      HasDerivAt m (midpointSlope s v (θ v) (q v)) v)
    (endpoints : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2),
      |m v + s*Real.cos v*Real.sin (θ v/s^2)| ≤ 1 ∧
      |m v - s*Real.cos v*Real.sin (θ v/s^2)| ≤ 1) : False := by
  let I := Icc (-(Real.pi/2)) (Real.pi/2)
  let J := Icc 0 (Real.pi/2)
  have hsub : J ⊆ I := fun v hv => ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩
  have hsubo : Ioo 0 (Real.pi/2) ⊆ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    fun v hv => ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩
  have href : MapsTo (fun v : ℝ => -v) J I := by
    intro v hv
    exact ⟨by linarith [hv.2], by linarith [hv.1, Real.pi_pos]⟩
  have hrefo : MapsTo (fun v : ℝ => -v) (Ioo 0 (Real.pi/2))
      (Ioo (-(Real.pi/2)) (Real.pi/2)) := by
    intro v hv
    exact ⟨by linarith [hv.2], by linarith [hv.1, Real.pi_pos]⟩
  have hbound : ∀ v ∈ J, |θ v| ≤ v := by
    intro v hv
    simpa only [abs_of_nonneg hv.1] using bound v (hsub hv)
  have pos : ∃ v∈J, 1 < m v-m 0+s*Real.cos v*|Real.sin (θ v/s^2)| := by
    rcases hheight.lt_or_eq with hh | e
    · obtain ⟨v,hv,hvb⟩ := one_side_endpoint_excess hb hs h1 ht hk
        (hθ.mono hsub) hbound (hm.mono hsub)
        (fun v hv => hθ' v (hsubo hv)) (fun v hv => hm' v (hsubo hv))
      exact ⟨v,hv,hh.trans_le hvb⟩
    · have tp : 0<t := lt_of_le_of_ne ht.1 (by rintro rfl; norm_num at e)
      obtain ⟨v,hv,hvb⟩ := signed_endpoint_strict hs h1 ht hk (hθ.mono hsub) hbound tp
        (equality e) (hm.mono hsub) (fun v hv => hθ' v (hsubo hv)) (fun v hv => hm' v (hsubo hv))
      exact ⟨v,hv,e.trans_lt hvb⟩
  obtain ⟨v,hv,hvb⟩ := pos
  let θr := fun v : ℝ => -θ (-v)
  let mr := fun v : ℝ => -m (-v)
  have hθr : ContinuousOn θr J := (hθ.comp (continuous_neg.continuousOn) href).neg
  have hmr : ContinuousOn mr J := (hm.comp (continuous_neg.continuousOn) href).neg
  have hbr : ∀ v ∈ J, |θr v| ≤ v := by
    intro v hv
    simpa only [θr, abs_neg, abs_of_nonneg hv.1] using bound (-v) (href hv)
  have hθr' : ∀ v ∈ Ioo 0 (Real.pi/2), HasDerivAt θr (q (-v)) v := by
    intro v hv
    have hd := ((hθ' (-v) (hrefo hv)).comp v (hasDerivAt_id v).neg).neg
    change HasDerivAt (fun x => -θ (-x)) _ v at hd
    simpa only [θr, Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using hd
  have hmr' : ∀ v ∈ Ioo 0 (Real.pi/2),
      HasDerivAt mr (midpointSlope s v (θr v) (q (-v))) v := by
    intro v hv
    have hd := ((hm' (-v) (hrefo hv)).comp v (hasDerivAt_id v).neg).neg
    change HasDerivAt (fun x => -m (-x)) _ v at hd
    simpa only [mr, θr, Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg,
      midpointSlope, Real.cos_neg, Real.sin_neg, neg_div] using hd
  obtain ⟨w, hw, hwb⟩ := one_side_endpoint_excess hb hs h1 ht hk hθr hbr hmr hθr' hmr'
  have calc_v :
      m v + s*Real.cos v*|Real.sin (θ v/s^2)| ≤ 1 := by
    obtain ⟨hp, hq⟩ := endpoints v (hsub hv)
    rw [abs_le] at hp hq
    -- Split on the sign of the sine so the larger endpoint is explicit.
    by_cases h : 0 ≤ Real.sin (θ v/s^2)
    · simpa [abs_of_nonneg h] using hp.2
    · rw [abs_of_nonpos (le_of_not_ge h)]
      linarith [hq.2]
  have calc_w :
      -m (-w) + s*Real.cos w*|Real.sin (θr w/s^2)| ≤ 1 := by
    obtain ⟨hp, hq⟩ := endpoints (-w) (href hw)
    rw [abs_le] at hp hq
    simp only [θr, neg_div, Real.sin_neg, abs_neg]
    rw [Real.cos_neg] at hp hq
    by_cases h : 0 ≤ Real.sin (θ (-w)/s^2)
    · rw [abs_of_nonneg h]
      linarith [hq.1]
    · rw [abs_of_nonpos (le_of_not_ge h)]
      linarith [hp.1]
  dsimp only [mr] at hwb
  rw [neg_zero] at hwb
  linarith



/-- The two ends of a chord have vertical coordinates m(v) plus or minus
s cos(v) sin(θ(v)/s²). If all these ends lie in the vertical projection of
the unit disk, no such family exists in the certified upper range. -/
theorem no_contained_vertical_chords (hb : OneSideBarrier)
    {s : ℝ} {θ q m : ℝ → ℝ} (hlo : 56068/100000 ≤ s) (h1 : s < 1)
    (hθ : ContinuousOn θ (Icc (-(Real.pi/2)) (Real.pi/2)))
    (hm : ContinuousOn m (Icc (-(Real.pi/2)) (Real.pi/2)))
    (bound : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |θ v| ≤ |v|)
    (hθ' : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hm' : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2),
      HasDerivAt m (midpointSlope s v (θ v) (q v)) v)
    (endpoints : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2),
      |m v + s*Real.cos v*Real.sin (θ v/s^2)| ≤ 1 ∧
      |m v - s*Real.cos v*Real.sin (θ v/s^2)| ≤ 1) : False := by
  have hs : 0 < s := by linarith
  obtain ⟨t,ht,hk,h⟩ := strict_sample_height hlo h1
  exact no_contained_vertical_at_test hb hs h1 ht hk h.le (fun eq => False.elim (by linarith))
    hθ hm bound hθ' hm' endpoints

end OMA.ChordBridge



namespace OMA.ChordBridge

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def axisX : Plane := WithLp.toLp 2 ![1, 0]
private noncomputable def axisY : Plane := WithLp.toLp 2 ![0, 1]

/-- Unit direction along a chord. -/
private noncomputable def tangent (φ : ℝ) : Plane :=
  Real.cos φ • axisX + Real.sin φ • axisY

/-- Unit direction obtained by rotating the tangent by a positive right angle. -/
private noncomputable def normal (φ : ℝ) : Plane :=
  (-Real.sin φ) • axisX + Real.cos φ • axisY

/-- Location at signed distance r from the midpoint of the v-th chord. -/
private noncomputable def chord (θ : ℝ → ℝ) (v r : ℝ) : Plane :=
  Real.sin v • normal (θ v) + r • tangent (θ v)

private noncomputable def height : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

@[simp] private theorem height_tangent (φ : ℝ) : height (tangent φ) = Real.sin φ := by
  change Real.cos φ * 0 + Real.sin φ * 1 = _
  ring

@[simp] private theorem height_normal (φ : ℝ) : height (normal φ) = Real.cos φ := by
  change (-Real.sin φ) * 0 + Real.cos φ * 1 = _
  ring

private theorem chord_norm_sq (θ : ℝ → ℝ) (v r : ℝ) :
    ‖chord θ v r‖^2 = Real.sin v^2 + r^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (Real.sin v * (-Real.sin (θ v) * 1 + Real.cos (θ v) * 0) +
      r * (Real.cos (θ v) * 1 + Real.sin (θ v) * 0))^2 +
    (Real.sin v * (-Real.sin (θ v) * 0 + Real.cos (θ v) * 1) +
      r * (Real.cos (θ v) * 0 + Real.sin (θ v) * 1))^2 = _
  calc
    _ = (Real.sin v^2 + r^2) * (Real.cos (θ v)^2 + Real.sin (θ v)^2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

private theorem chord_mem_disk {θ : ℝ → ℝ} {v r : ℝ} (hr : |r| ≤ Real.cos v) :
    chord θ v r ∈ Metric.closedBall (0 : Plane) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hc : 0 ≤ Real.cos v := (abs_nonneg r).trans hr
  have hrsq : r^2 ≤ Real.cos v^2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg r) hc).2 hr
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).1
  rw [chord_norm_sq]
  nlinarith [Real.sin_sq_add_cos_sq v]

private theorem hasDerivAt_normal {θ : ℝ → ℝ} {v q : ℝ} (hθ : HasDerivAt θ q v) :
    HasDerivAt (fun u => normal (θ u)) ((-q) • tangent (θ v)) v := by
  have hn := (hθ.sin.neg.smul_const axisX).add (hθ.cos.smul_const axisY)
  apply hn.congr_deriv
  simp [tangent, smul_add, smul_smul]
  module

private theorem hasDerivAt_midpoint {θ : ℝ → ℝ} {v q : ℝ} (hθ : HasDerivAt θ q v) :
    HasDerivAt (fun u => chord θ u 0)
      (Real.cos v • normal (θ v) + (-Real.sin v * q) • tangent (θ v)) v := by
  have h := (Real.hasDerivAt_sin v).smul (hasDerivAt_normal hθ)
  change HasDerivAt (fun u => Real.sin u • normal (θ u)) _ v at h
  have h' : HasDerivAt (fun u => chord θ u 0)
      (Real.sin v • (-q) • tangent (θ v) + Real.cos v • normal (θ v)) v := by
    simpa [chord] using h
  apply h'.congr_deriv
  rw [smul_smul, add_comm]
  module

private theorem hasDerivAt_chord {θ : ℝ → ℝ} (v r : ℝ) :
    HasDerivAt (chord θ v) (tangent (θ v)) r := by
  have h := (hasDerivAt_const r (Real.sin v • normal (θ v))).add
    ((hasDerivAt_id r).smul_const (tangent (θ v)))
  change HasDerivAt (chord θ v) (0 + (1 : ℝ) • tangent (θ v)) r at h
  simpa only [one_smul, zero_add] using h

private theorem vertical_affine {a : ℝ} {f : ℝ → ℝ} {b r : ℝ}
    (hb : 0 ≤ b) (hr : r ∈ Icc (-b) b)
    (h : ∀ x ∈ Icc (-b) b, HasDerivAt f a x) :
    f r = f 0 + r * a := by
  let H : ℝ → ℝ := fun x => f x - x*a
  have hd (x : ℝ) (hx : x ∈ Icc (-b) b) :
      HasDerivWithinAt H 0 (Icc (-b) b) x := by
    have hd' := (h x hx).fun_sub ((hasDerivAt_id x).mul_const a)
    simpa [H] using hd'.hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ Icc (-b) b := ⟨by linarith, hb⟩
  have hh := (convex_Icc (-b) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun _ _ => le_rfl : ∀ x ∈ Icc (-b) b, ‖(0:ℝ)‖ ≤ ‖(0:ℝ)‖) h0 hr
  have he : H r = H 0 := sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hh))
  dsimp [H] at he
  linarith

open Real Set
/-- At a point whose differential already contracts the horizontal axis and expands
the vertical axis, every other contracting direction has zero vertical component. -/
private theorem unique_contracting_line {s θ φ : ℝ} (hs : 0<s) (h1 : s<1)
    {D : Plane →L[ℝ] Plane}
    (hx : D axisX = s • axisX) (hy : D axisY = (1/s) • axisY)
    (ht : D (tangent θ) = s • tangent φ) : sin θ = 0 := by
  have e : s • tangent φ = cos θ • s • axisX + sin θ • (1/s) • axisY := by
    rw [←ht,tangent,D.map_add,D.map_smul,D.map_smul,hx,hy]
  have x := congrArg (fun z : Plane => z 0) e
  have y := congrArg (fun z : Plane => z 1) e
  change s*(cos φ*1+sin φ*0) = cos θ*(s*1)+sin θ*((1/s)*0) at x
  change s*(cos φ*0+sin φ*1) = cos θ*(s*0)+sin θ*((1/s)*1) at y
  simp only [mul_zero,mul_one,add_zero,zero_add] at x y
  have hx2 := congrArg (fun z : ℝ => z^2) x
  have hy2 := congrArg (fun z : ℝ => z^2) y
  have eq : ((1/s)^2-s^2)*sin θ^2=0 := by
    linear_combination -hx2-hy2 + s^2*(Real.cos_sq_add_sin_sq φ) - s^2*(Real.cos_sq_add_sin_sq θ)
  have hi : 1<(1/s) := (one_lt_div hs).2 h1
  have gap : 0<(1/s)^2-s^2 := by nlinarith [mul_pos (by linarith : 0<1/s-s) (by linarith : 0<1/s+s)]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left gap.ne')

/-- Extremal turning makes the chord share an endpoint with the central diameter.
Smoothness there would give two distinct compressed principal directions. -/
theorem strict_turning {s : ℝ} {θ : ℝ→ℝ} {F : Plane→Plane} (hs : 0<s) (h1 : s<1)
    (h0 : θ 0=0)
    (hF : ∀ v ∈ Icc (-(π/2)) (π/2), ∀ r ∈ Icc (-(cos v)) (cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (θ v/s^2) ∧
        D (normal (θ v)) = (1/s) • normal (θ v/s^2))
    {v : ℝ} (hv : v∈Ioo 0 (π/2)) (bound : |θ v|≤v) : |θ v|<v := by
  apply lt_of_le_of_ne bound
  intro eq
  have vc := Real.cos_pos_of_mem_Ioo (show v∈Ioo (-(π/2)) (π/2) from ⟨by linarith [hv.1,pi_pos],hv.2⟩)
  have basis : tangent 0=axisX ∧ normal 0=axisY := by simp [tangent,normal]
  have impossible {r r₀ : ℝ} (hr : r∈Icc (-cos v) (cos v)) (hr₀ : r₀∈Icc (-1:ℝ) 1)
      (collide : chord θ v r=chord θ 0 r₀) : sin (θ v)=0 := by
    obtain ⟨D,hD,ht,_⟩ := hF v ⟨by linarith [hv.1,pi_pos],hv.2.le⟩ r hr
    obtain ⟨E,hE,hx,hy⟩ := hF 0 ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ r₀ (by simpa using hr₀)
    rw [collide] at hD
    have same := hD.unique hE
    rw [same] at ht
    simp only [h0,zero_div,basis.1,basis.2] at hx hy
    exact unique_contracting_line hs h1 hx hy ht
  have sv := sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hv.2,pi_pos])
  rcases le_total 0 (θ v) with e|e
  · rw [abs_of_nonneg e] at eq
    have coll : chord θ v (-cos v)=chord θ 0 (-1) := by
      ext i
      fin_cases i <;> simp [chord,tangent,normal,axisX,axisY,eq,h0] <;> nlinarith [cos_sq_add_sin_sq v]
    have bad := impossible (show -cos v ∈ Icc (-cos v) (cos v) from ⟨le_rfl,by linarith⟩)
      (show (-1:ℝ)∈Icc (-1) 1 from ⟨le_rfl,by norm_num⟩) coll
    rw [eq] at bad
    linarith
  · rw [abs_of_nonpos e] at eq
    have ev : θ v = -v := by linarith
    have coll : chord θ v (cos v)=chord θ 0 1 := by
      ext i
      fin_cases i <;> simp [chord,tangent,normal,axisX,axisY,ev,h0] <;> nlinarith [cos_sq_add_sin_sq v]
    have bad := impossible (show cos v ∈ Icc (-cos v) (cos v) from ⟨by linarith,le_rfl⟩)
      (show (1:ℝ)∈Icc (-1) 1 from ⟨by norm_num,le_rfl⟩) coll
    rw [ev,sin_neg] at bad
    linarith

theorem no_contained_chord_at_height
    {s : ℝ} {θ q : ℝ → ℝ} {F : Plane → Plane}
    (hs : 0<s) (h1 : s < 1) (threshold : 1 ≤ PolarCutoff.height s)
    (h0 : θ 0 = 0)
    (hθ : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1)
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (θ v/s^2) ∧
        D (normal (θ v)) = (1/s) • normal (θ v/s^2)) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  have barrier : OneSideBarrier := @OMA.ChordBarrier.one_side_barrier
  intro hmap
  let I := Icc (-(Real.pi/2)) (Real.pi/2)
  let m : ℝ → ℝ := fun v => height (F (chord θ v 0))
  have hcos (v : ℝ) (hv : v ∈ I) : 0 ≤ Real.cos v :=
    Real.cos_nonneg_of_mem_Icc hv
  have hmd (v : ℝ) (hv : v ∈ I) : HasDerivAt m (midpointSlope s v (θ v) (q v)) v := by
    obtain ⟨D, hD, ht, hn⟩ := hF v hv 0 ⟨by linarith [hcos v hv], hcos v hv⟩
    have hh := height.hasFDerivAt.comp_hasDerivAt v
      (hD.comp_hasDerivAt v (hasDerivAt_midpoint (hθ v hv)))
    apply hh.congr_deriv
    rw [D.map_add, D.map_smul, D.map_smul, hn, ht]
    simp [midpointSlope, smul_eq_mul]
    ring
  obtain ⟨w,hw,atw,_⟩ := PolarCutoff.height_attained s
  let t := s^2*w
  have eqw : t/s^2=w := by dsimp [t]; field_simp
  have ts : t∈Icc 0 (Real.pi/2) := by
    refine ⟨mul_nonneg (sq_nonneg _) hw.1,?_⟩
    have sm : s^2≤1 := by nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0<s+1)]
    exact (mul_le_of_le_one_left hw.1 sm).trans hw.2
  have strictTurn : ∀ x∈Ioo 0 (Real.pi/2), |θ x|<x := by
    intro x h
    apply strict_turning hs h1 h0 hF h
    have b := angle_bound_of_slope h0 hθ hq x ⟨by linarith [h.1,Real.pi_pos],h.2.le⟩
    simpa [abs_of_pos h.1] using b
  apply no_contained_vertical_at_test barrier hs h1 ts (by rw [eqw]; linarith [hw.2,Real.pi_pos])
      (by rw [eqw]; simpa [atw,PolarCutoff.sample,t] using threshold) (fun _ => strictTurn)
      (fun v hv => (hθ v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hmd v hv).continuousAt.continuousWithinAt)
      (angle_bound_of_slope h0 hθ hq)
      (fun v hv => hθ v ⟨hv.1.le, hv.2.le⟩)
      (fun v hv => hmd v ⟨hv.1.le, hv.2.le⟩)
  intro v hv
  have hc := hcos v hv
  let f : ℝ → ℝ := fun r => height (F (chord θ v r))
  have hd (r : ℝ) (hr : r ∈ Icc (-(Real.cos v)) (Real.cos v)) :
      HasDerivAt f (s * Real.sin (θ v/s^2)) r := by
    obtain ⟨D, hD, ht, _⟩ := hF v hv r hr
    have hh := height.hasFDerivAt.comp_hasDerivAt r (hD.comp_hasDerivAt r (hasDerivAt_chord v r))
    apply hh.congr_deriv
    rw [ht]
    simp [smul_eq_mul]
  have hbound (r : ℝ) (hr : r ∈ Icc (-(Real.cos v)) (Real.cos v)) :
      |m v + r * (s * Real.sin (θ v/s^2))| ≤ 1 := by
    have he := vertical_affine hc hr hd
    have hnorm := hmap (chord_mem_disk (θ := θ) (abs_le.mpr hr))
    have hle : ‖F (chord θ v r)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
    have hheight : |f r| ≤ 1 := by
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (F (chord θ v r)) (1 : Fin 2)).trans hle
    rwa [he] at hheight
  constructor
  · have h := hbound (Real.cos v) ⟨by linarith, le_rfl⟩
    convert h using 3
    ring
  · have h := hbound (-Real.cos v) ⟨le_rfl, by linarith⟩
    convert h using 3
    ring



/-- A map that scales the chord tangent and oriented normal by s and 1/s,
with turned angle θ/s², fails to map the whole disk into itself in the upper
range. It suffices to know the differential along the parameterized chords. -/
theorem no_contained_chord_map
    {s : ℝ} {θ q : ℝ → ℝ} {F : Plane → Plane}
    (hlo : 56068/100000 ≤ s) (h1 : s < 1)
    (h0 : θ 0 = 0)
    (hθ : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1)
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (θ v/s^2) ∧
        D (normal (θ v)) = (1/s) • normal (θ v/s^2)) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  have hs : 0 < s := by linarith
  obtain ⟨t,ht,hk,h⟩ := strict_sample_height hlo h1
  have hh := h.trans_le (PolarCutoff.first_halfwave hs ht.1 ht.2 hk)
  exact no_contained_chord_at_height hs h1 hh.le h0 hθ hq hF

end OMA.ChordBridge



namespace OMA.ChordBridge

private theorem hasDerivAt_tangent {φ : ℝ → ℝ} {x p : ℝ} (hφ : HasDerivAt φ p x) :
    HasDerivAt (fun x => tangent (φ x)) (p • normal (φ x)) x := by
  have ht := (hφ.cos.smul_const axisX).add (hφ.sin.smul_const axisY)
  apply ht.congr_deriv
  simp [normal, smul_add, smul_smul]
  module

private theorem frame_coeffs {φ a b c d : ℝ}
    (h : a • tangent φ + b • normal φ = c • tangent φ + d • normal φ) :
    a = c ∧ b = d := by
  have hx := congrArg (fun z : Plane => z 0) h
  have hy := congrArg (fun z : Plane => z 1) h
  change a*(Real.cos φ*1 + Real.sin φ*0) + b*(-Real.sin φ*1 + Real.cos φ*0) =
    c*(Real.cos φ*1 + Real.sin φ*0) + d*(-Real.sin φ*1 + Real.cos φ*0) at hx
  change a*(Real.cos φ*0 + Real.sin φ*1) + b*(-Real.sin φ*0 + Real.cos φ*1) =
    c*(Real.cos φ*0 + Real.sin φ*1) + d*(-Real.sin φ*0 + Real.cos φ*1) at hy
  have hs := Real.cos_sq_add_sin_sq φ
  constructor
  · linear_combination Real.cos φ*hx + Real.sin φ*hy + (c-a)*hs
  · linear_combination -Real.sin φ*hx + Real.cos φ*hy + (d-b)*hs

private theorem mixed_derivatives {G : ℝ × ℝ → Plane} {v r : ℝ} {U V : Plane}
    (hG : ContDiffAt ℝ 2 G (v,r))
    (hU : HasDerivAt (fun u => fderiv ℝ G (u,r) (0,1)) U v)
    (hV : HasDerivAt (fun x => fderiv ℝ G (v,x) (1,0)) V r) : U = V := by
  let D := fderiv ℝ (fderiv ℝ G) (v,r)
  have hD : HasFDerivAt (fderiv ℝ G) D (v,r) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      |>.hasFDerivAt
  have hu := ((ContinuousLinearMap.apply ℝ Plane (0,1)).hasFDerivAt.comp (v,r) hD)
    |>.comp_hasDerivAt v ((hasDerivAt_id v).prodMk (hasDerivAt_const v r))
  have hv := ((ContinuousLinearMap.apply ℝ Plane (1,0)).hasFDerivAt.comp (v,r) hD)
    |>.comp_hasDerivAt r ((hasDerivAt_const r v).prodMk (hasDerivAt_id r))
  change HasDerivAt (fun u => fderiv ℝ G (u,r) (0,1)) (D (1,0) (0,1)) v at hu
  change HasDerivAt (fun x => fderiv ℝ G (v,x) (1,0)) (D (0,1) (1,0)) r at hv
  calc
    U = D (1,0) (0,1) := hU.unique hu
    _ = D (0,1) (1,0) := (hG.isSymmSndFDerivAt (by simp)).eq (1,0) (0,1)
    _ = V := hv.unique hV

/-- At a regular point of the chord chart, symmetry of the second differential
forces the output angle to be independent of the chord coordinate and to turn
at the input angle speed divided by s² in the transverse coordinate. -/
theorem output_angle_partials {G : ℝ × ℝ → Plane} {φ : ℝ × ℝ → ℝ}
    {s v r q pV pR : ℝ} (hs : 0 < s) (hreg : Real.cos v + r*q ≠ 0)
    (hG : ContDiffAt ℝ 2 G (v,r))
    (hφv : HasDerivAt (fun u => φ (u,r)) pV v)
    (hφr : HasDerivAt (fun x => φ (v,x)) pR r)
    (hr : (fun u => fderiv ℝ G (u,r) (0,1)) =ᶠ[nhds v]
      (fun u => s • tangent (φ (u,r))))
    (hv : (fun x => fderiv ℝ G (v,x) (1,0)) =ᶠ[nhds r]
      (fun x => (-s*Real.sin v*q) • tangent (φ (v,x)) +
        ((Real.cos v+x*q)/s) • normal (φ (v,x)))) :
    pR = 0 ∧ pV = q / s^2 := by
  let A := -s*Real.sin v*q
  let B := (Real.cos v+r*q)/s
  let φ₀ := φ (v,r)
  have hu := (hasDerivAt_const v s).smul (hasDerivAt_tangent hφv)
  change HasDerivAt (fun u => s • tangent (φ (u,r))) _ v at hu
  have hu' : HasDerivAt (fun u => s • tangent (φ (u,r))) ((s*pV) • normal φ₀) v :=
    hu.congr_deriv (by simp [φ₀, smul_smul])
  have hBc : HasDerivAt (fun x => (Real.cos v+x*q)/s) (q/s) r := by
    simpa only [one_mul, zero_add, id_eq] using
      ((hasDerivAt_const r (Real.cos v)).fun_add ((hasDerivAt_id r).mul_const q)).div_const s
  have he := ((hasDerivAt_const r A).smul (hasDerivAt_tangent hφr)).add
    (hBc.smul (hasDerivAt_normal hφr))
  change HasDerivAt (fun x => A • tangent (φ (v,x)) +
    ((Real.cos v+x*q)/s) • normal (φ (v,x))) _ r at he
  have he' : HasDerivAt (fun x => A • tangent (φ (v,x)) +
      ((Real.cos v+x*q)/s) • normal (φ (v,x)))
      ((-B*pR) • tangent φ₀ + (A*pR+q/s) • normal φ₀) r := by
    apply he.congr_deriv
    change A • pR • normal φ₀ + 0 • tangent φ₀ +
      (B • (-pR) • tangent φ₀ + (q/s) • normal φ₀) = _
    module
  have heq := mixed_derivatives hG (hu'.congr_of_eventuallyEq hr)
    (he'.congr_of_eventuallyEq hv)
  have hframe := frame_coeffs (φ := φ₀) (a := 0) (b := s*pV) (c := -B*pR)
    (d := A*pR+q/s) (by simpa using heq)
  have hB : B ≠ 0 := div_ne_zero hreg hs.ne'
  have hR : pR = 0 := (mul_eq_zero.mp hframe.1.symm).resolve_left (neg_ne_zero.mpr hB)
  refine ⟨hR, ?_⟩
  have hV : s*pV = q/s := by simpa [hR] using hframe.2
  calc
    pV = (s*pV)/s := by field_simp
    _ = (q/s)/s := by rw [hV]
    _ = q/s^2 := by rw [div_div, pow_two]

end OMA.ChordBridge



namespace OMA.ChordBridge

private theorem hasDerivAt_chord_index {θ : ℝ → ℝ} {v r q : ℝ}
    (hθ : HasDerivAt θ q v) :
    HasDerivAt (fun u => chord θ u r)
      (((-Real.sin v)*q) • tangent (θ v) +
        (Real.cos v+r*q) • normal (θ v)) v := by
  have hn := (Real.hasDerivAt_sin v).smul (hasDerivAt_normal hθ)
  have ht := (hasDerivAt_const v r).smul (hasDerivAt_tangent hθ)
  have hh := hn.add ht
  change HasDerivAt (fun u => chord θ u r) _ v at hh
  apply hh.congr_deriv
  module

private theorem transport_closed
    {φ : ℝ × ℝ → ℝ} {θ q : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiff ℝ 1 φ) (hθ : ContDiff ℝ 2 θ)
    (hφ₀ : φ (0,0) = 0) (hθ₀ : θ 0 = 0)
    (hd : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hpartials : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      deriv (fun x => φ (v,x)) r = 0 ∧ deriv (fun u => φ (u,r)) v = q v/s^2) :
    ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      φ (v,r) = θ v/s^2 := by
  let a := -(Real.pi/2)
  let b := Real.pi/2
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨by dsimp [a]; linarith [Real.pi_pos], by dsimp [b]; positivity⟩
  have hvcont : Continuous (fun v : ℝ => φ (v,0)) := by fun_prop
  have hvdiff : Differentiable ℝ (fun v : ℝ => φ (v,0)) := by fun_prop
  have hcont : Continuous (fun v : ℝ => θ v/s^2) := by fun_prop
  have hdiff : Differentiable ℝ (fun v : ℝ => θ v/s^2) := by
    exact (hθ.differentiable (by norm_num)).div_const _
  have hcenter : EqOn (fun v : ℝ => φ (v,0)) (fun v : ℝ => θ v/s^2) (Ioo a b) := by
    refine isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
      hvdiff.differentiableOn hdiff.differentiableOn ?_ h0 ?_
    · intro v hv
      have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo hv
      rw [(hpartials v hv 0 (by simpa using hc)).2]
      exact ((hd v ⟨hv.1.le, hv.2.le⟩).div_const (s^2)).deriv.symm
    · simp [hφ₀, hθ₀]
  have hcenter' := hcenter.closure hvcont hcont
  rw [closure_Ioo (by linarith [h0.1, h0.2])] at hcenter'
  intro v hv r hr
  suffices hh : φ (v,r) = φ (v,0) by exact hh.trans (hcenter' hv)
  by_cases hvi : v ∈ Ioo a b
  · have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo hvi
    have hrd : Differentiable ℝ (fun x : ℝ => φ (v,x)) := by fun_prop
    have hrc : Continuous (fun x : ℝ => φ (v,x)) := by fun_prop
    have he : EqOn (fun x : ℝ => φ (v,x)) (fun _ => φ (v,0))
        (Ioo (-(Real.cos v)) (Real.cos v)) := by
      intro x hx
      apply isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
        hrd.differentiableOn _ hx ⟨by linarith, hc⟩
      intro y hy
      exact (hpartials v hvi y (abs_lt.mpr hy)).1
    have hcl := he.closure hrc continuous_const
    rw [closure_Ioo (by linarith)] at hcl
    exact hcl hr
  · have hends : v = a ∨ v = b := by
      by_contra! hh
      exact hvi ⟨lt_of_le_of_ne hv.1 hh.1.symm, lt_of_le_of_ne hv.2 hh.2⟩
    have hcos : Real.cos v = 0 := by
      rcases hends with h | h <;> simp [h, a, b]
    have hr0 : r = 0 := by have h := abs_le.mpr hr; rw [hcos] at h; simpa using h
    rw [hr0]

/-- A normalized smooth oriented chord chart determines the image frame
from its source angle. The argument uses the derivatives in the interior and
continuous extension to the boundary endpoints. -/
theorem angle_transport {F : Plane → Plane} {θ q : ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    {s : ℝ} (hs : 0 < s) (hθ₀ : θ 0 = 0) (hφ₀ : φ (0,0) = 0)
    (hθ : ContDiff ℝ 2 θ) (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1)
    (hF₂ : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      ContDiffAt ℝ 2 F (chord θ v r))
    (hF : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      (fderiv ℝ F (chord θ v r)) (tangent (θ v)) = s • tangent (φ (v,r)) ∧
      (fderiv ℝ F (chord θ v r)) (normal (θ v)) = (1/s) • normal (φ (v,r))) :
    ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      φ (v,r) = θ v/s^2 := by
  apply transport_closed hφ hθ hφ₀ hθ₀ hd
  let J := Ioo (-(Real.pi/2)) (Real.pi/2)
  let C : Set (ℝ × ℝ) := {z | z.1 ∈ J ∧ |z.2| < Real.cos z.1}
  let γ : ℝ × ℝ → Plane := fun z => chord θ z.1 z.2
  let G : ℝ × ℝ → Plane := F ∘ γ
  have hC : IsOpen C := by
    exact (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_lt continuous_snd.abs (Real.continuous_cos.comp continuous_fst))
  have hγ : ContDiff ℝ 2 γ := by
    dsimp [γ, chord, normal, tangent]
    fun_prop
  have hG (v r : ℝ) (hp : (v,r) ∈ C) : ContDiffAt ℝ 2 G (v,r) :=
    (hF₂ v hp.1 r hp.2).comp (v,r) hγ.contDiffAt
  have derivative (v r : ℝ) (hp : (v,r) ∈ C) :
      (fderiv ℝ G (v,r) (0,1) = s • tangent (φ (v,r))) ∧
      (fderiv ℝ G (v,r) (1,0) = (-s*Real.sin v*q v) • tangent (φ (v,r)) +
        ((Real.cos v+r*q v)/s) • normal (φ (v,r))) := by
    let D := fderiv ℝ F (chord θ v r)
    have hdf : HasFDerivAt F D (chord θ v r) :=
      ((hF₂ v hp.1 r hp.2).differentiableAt (by norm_num)).hasFDerivAt
    have hdg := ((hG v r hp).differentiableAt (by norm_num)).hasFDerivAt
    have hcr := hdg.comp_hasDerivAt r ((hasDerivAt_const r v).prodMk (hasDerivAt_id r))
    have hcv := hdg.comp_hasDerivAt v ((hasDerivAt_id v).prodMk (hasDerivAt_const v r))
    have htr := hdf.comp_hasDerivAt r (hasDerivAt_chord v r (θ := θ))
    have htv := hdf.comp_hasDerivAt v
      (hasDerivAt_chord_index (hd v ⟨hp.1.1.le, hp.1.2.le⟩) (r := r))
    have hD := hF v hp.1 r hp.2
    constructor
    · exact (hcr.unique htr).trans hD.1
    · rw [hcv.unique htv]
      change D (_ + _) = _
      rw [D.map_add, D.map_smul, D.map_smul, hD.1, hD.2, smul_smul, smul_smul]
      congr 2 <;> ring
  intro v hv r hr
  have hp : (v,r) ∈ C := ⟨hv, hr⟩
  have hrC : IsOpen ((fun u : ℝ => (u,r)) ⁻¹' C) := hC.preimage (by fun_prop)
  have hvC : IsOpen ((fun x : ℝ => (v,x)) ⁻¹' C) := hC.preimage (by fun_prop)
  have hR : (fun u => fderiv ℝ G (u,r) (0,1)) =ᶠ[nhds v]
      (fun u => s • tangent (φ (u,r))) := by
    filter_upwards [hrC.mem_nhds hp] with u hu using (derivative u r hu).1
  have hV : (fun x => fderiv ℝ G (v,x) (1,0)) =ᶠ[nhds r]
      (fun x => (-s*Real.sin v*q v) • tangent (φ (v,x)) +
        ((Real.cos v+x*q v)/s) • normal (φ (v,x))) := by
    filter_upwards [hvC.mem_nhds hp] with x hx using (derivative v x hx).2
  have hφd := hφ.differentiable (by norm_num)
  have hpr : DifferentiableAt ℝ (fun x : ℝ => φ (v,x)) r :=
    hφd.differentiableAt.comp r
      (((hasDerivAt_const r v).prodMk (hasDerivAt_id r)).differentiableAt)
  have hpv : DifferentiableAt ℝ (fun u : ℝ => φ (u,r)) v :=
    hφd.differentiableAt.comp v
      (((hasDerivAt_id v).prodMk (hasDerivAt_const v r)).differentiableAt)
  have hreg : Real.cos v + r*q v ≠ 0 := by
    have habs : |r*q v| < Real.cos v := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg r)
        (hq v ⟨hv.1.le, hv.2.le⟩)) hr
    linarith [(abs_lt.mp habs).1]
  exact output_angle_partials hs hreg (hG v r hp) hpv.hasDerivAt hpr.hasDerivAt hR hV

theorem no_contained_smooth_at_height
    {s : ℝ} {θ q : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {F : Plane → Plane}
    (hs : 0<s) (h1 : s < 1) (threshold : 1 ≤ PolarCutoff.height s)
    (hθ₀ : θ 0 = 0) (hφ₀ : φ (0,0) = 0)
    (hθ : ContDiff ℝ 2 θ) (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1)
    (hF₂ : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      ContDiffAt ℝ 2 F (chord θ v r))
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (φ (v,r)) ∧
        D (normal (θ v)) = (1/s) • normal (φ (v,r))) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  have hφeq := angle_transport hs hθ₀ hφ₀ hθ hφ hd hq hF₂ (F := F)
    (fun v hv r hr => by
      obtain ⟨D, hD, ht, hn⟩ := hF v ⟨hv.1.le, hv.2.le⟩ r (abs_le.mp hr.le)
      simpa only [hD.fderiv] using (show D (tangent (θ v)) = _ ∧ D (normal (θ v)) = _ from ⟨ht, hn⟩))
  apply no_contained_chord_at_height hs h1 threshold hθ₀ hd hq
  intro v hv r hr
  obtain ⟨D, hD, ht, hn⟩ := hF v hv r hr
  rw [hφeq v hv r hr] at ht hn
  exact ⟨D, hD, ht, hn⟩



/-- With a smooth choice of the normalized oriented output angle, the
Jacobian's singular-vector frame along the straight chords is sufficient.
The transport law is derived from the symmetry of the second derivative. -/
theorem no_contained_smooth_chord_map
    {s : ℝ} {θ q : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {F : Plane → Plane}
    (hlo : 56068/100000 ≤ s) (h1 : s < 1)
    (hθ₀ : θ 0 = 0) (hφ₀ : φ (0,0) = 0)
    (hθ : ContDiff ℝ 2 θ) (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1)
    (hF₂ : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      ContDiffAt ℝ 2 F (chord θ v r))
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (φ (v,r)) ∧
        D (normal (θ v)) = (1/s) • normal (φ (v,r))) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  have hs : 0 < s := by linarith
  obtain ⟨t,ht,hk,h⟩ := strict_sample_height hlo h1
  have hh := h.trans_le (PolarCutoff.first_halfwave hs ht.1 ht.2 hk)
  exact no_contained_smooth_at_height hs h1 hh.le hθ₀ hφ₀ hθ hφ hd hq hF₂ hF

end OMA.ChordBridge


namespace OMA.ChordBridge
open Set

theorem no_contained_regular_at_height {s : ℝ} {θ : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {F : Plane → Plane}
    (hs : 0<s) (h1 : s < 1) (threshold : 1 ≤ PolarCutoff.height s)
    (hθ₀ : θ 0 = 0) (hφ₀ : φ (0,0) = 0)
    (hθ : ContDiff ℝ 2 θ) (hφ : ContDiff ℝ 1 φ)
    (hreg : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ t ∈ Ioo (-1:ℝ) 1,
      Real.cos v ^ 2 * (1+t*deriv θ v) ≠ 0)
    (hF₂ : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      ContDiffAt ℝ 2 F (chord θ v r))
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (φ (v,r)) ∧
        D (normal (θ v)) = (1/s) • normal (φ (v,r))) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  apply no_contained_smooth_at_height hs h1 threshold hθ₀ hφ₀ hθ hφ (q := deriv θ)
    (fun v _ => (hθ.differentiable (by norm_num) v).hasDerivAt) _ hF₂ hF
  have hcont : Continuous (fun v => |deriv θ v|) := (hθ.continuous_deriv (by norm_num)).abs
  have hsub : Ioo (-(Real.pi/2)) (Real.pi/2) ⊆ {v | |deriv θ v| ≤ 1} := by
    intro v hv
    apply OMA.ChordRegularity.slope_of_regular
    intro t ht hz
    exact hreg v hv t ht (by rw [hz,mul_zero])
  have cl := closure_minimal hsub (isClosed_le hcont continuous_const)
  rw [closure_Ioo (by linarith [Real.pi_pos])] at cl
  exact fun _ hv => cl hv

/-- The open chord Jacobian is sufficient. Continuous differentiability of the
source angle extends its turning-rate estimate to the two collapsed endpoint chords. -/
theorem no_contained_regular_map {s : ℝ} {θ : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {F : Plane → Plane}
    (hlo : 56068/100000 ≤ s) (h1 : s < 1)
    (hθ₀ : θ 0 = 0) (hφ₀ : φ (0,0) = 0)
    (hθ : ContDiff ℝ 2 θ) (hφ : ContDiff ℝ 1 φ)
    (hreg : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ t ∈ Ioo (-1:ℝ) 1,
      Real.cos v ^ 2 * (1+t*deriv θ v) ≠ 0)
    (hF₂ : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      ContDiffAt ℝ 2 F (chord θ v r))
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (φ (v,r)) ∧
        D (normal (θ v)) = (1/s) • normal (φ (v,r))) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  have hs : 0 < s := by linarith
  obtain ⟨t,ht,hk,h⟩ := strict_sample_height hlo h1
  have hh := h.trans_le (PolarCutoff.first_halfwave hs ht.1 ht.2 hk)
  exact no_contained_regular_at_height hs h1 hh.le hθ₀ hφ₀ hθ hφ hreg hF₂ hF

end OMA.ChordBridge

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
private theorem height_of_angle {a s t : ℝ} (ha : 1 < a) (hs : 0 < s) (hs₁ : s < 1)
    (ht : 0 < t) (htπ : t < Real.pi / 2) (hkt : t / s^2 ≤ Real.pi)
    (height : 1 ≤ 2*s*Real.cos t*Real.sin (t/s^2)) :
    1 < diskMap a 0 s (point t) 1 := by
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
  exact hhigh

private theorem high_pair {a s : ℝ} (ha : 1 < a)
    (hs₀ : 56068/100000 ≤ s) (hs₁ : s < 1) : ∃ t, 1 < diskMap a 0 s (point t) 1 := by
  obtain ⟨t,ht,hk,height⟩ := ChordBridge.strict_sample_height hs₀ hs₁
  have low : 0 < t := by
    rcases ht.1.eq_or_lt with e|e
    · subst t; norm_num at height
    · exact e
  have high : t < Real.pi/2 := by
    rcases ht.2.eq_or_lt with e|e
    · rw [e,Real.cos_pi_div_two] at height; norm_num at height
    · exact e
  exact ⟨t, height_of_angle ha (by linarith) hs₁ low high hk height.le⟩

private noncomputable def rotateImage (u : ℝ) (x : R2) : R2 :=
  WithLp.toLp 2 ![Real.cos u*x 0 - Real.sin u*x 1, Real.sin u*x 0 + Real.cos u*x 1]

private theorem rotate_norm (u : ℝ) (x : R2) : ‖rotateImage u x‖ = ‖x‖ := by
  have he : ‖rotateImage u x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    change (_ - _)^2 + (_ + _)^2 = _
    dsimp [rotateImage]
    linear_combination ((x 0)^2+(x 1)^2) * (Real.cos_sq_add_sin_sq u)
  nlinarith [norm_nonneg (rotateImage u x),norm_nonneg x]

private theorem rotate_dist (u : ℝ) (x y : R2) :
    dist (rotateImage u x) (rotateImage u y) = dist x y := by
  have h : rotateImage u x - rotateImage u y = rotateImage u (x-y) := by
    ext i
    fin_cases i <;> simp [rotateImage] <;> ring
  simpa only [dist_eq_norm,h] using rotate_norm u (x-y)

private theorem diameter {x y : R2} (hx : x ∈ closedDisk) (hy : y ∈ closedDisk) :
    dist x y ≤ 2 := by
  change dist x 0 ≤ 1 at hx
  change dist y 0 ≤ 1 at hy
  linarith [dist_triangle x 0 y,dist_comm y 0]

private theorem reflected_radius (a t : ℝ) : radius a (point (-t)) = radius a (point t) := by
  simp [radius,show 2*(-t) = -(2*t) by ring]

/-- Arbitrary rotations depending on the polar radius preserve the distance of every
symmetric boundary pair. This includes logarithmic spirals with curved principal directions. -/
theorem no_translated_radial_twist {a s : ℝ} (ha : 1 < a)
    (hs₀ : 56068/100000 ≤ s) (hs₁ : s < 1) (ψ : ℝ → ℝ) (d : R2) :
    ¬ MapsTo (fun x => rotateImage (ψ (radius a x)) (diskMap a 0 s x) + d) closedDisk closedDisk := by
  intro h
  obtain ⟨t,ht⟩ := high_pair ha hs₀ hs₁
  have hd := diameter (h (point_in_disk t)) (h (point_in_disk (-t)))
  change dist (rotateImage (ψ (radius a (point t))) (diskMap a 0 s (point t)) + d)
    (rotateImage (ψ (radius a (point (-t)))) (diskMap a 0 s (point (-t))) + d) ≤ 2 at hd
  rw [dist_add_right,reflected_radius,rotate_dist, dist_eq_norm] at hd
  have hc := PiLp.norm_apply_le (diskMap a 0 s (point t) - diskMap a 0 s (point (-t))) (1 : Fin 2)
  change ‖diskMap a 0 s (point t) 1 - diskMap a 0 s (point (-t)) 1‖ ≤ _ at hc
  rw [Real.norm_eq_abs, vertical_reflection] at hc
  linarith [(abs_le.mp (hc.trans hd)).2]

theorem no_translated_polar_disk {a s : ℝ} (ha : 1 < a)
    (hs₀ : 56068/100000 ≤ s) (hs₁ : s < 1) (d : R2) :
    ¬ MapsTo (fun x => diskMap a 0 s x + d) closedDisk closedDisk := by
  have rot (x : R2) : rotateImage 0 x = x := by ext i; fin_cases i <;> simp [rotateImage]
  simpa only [rot] using no_translated_radial_twist ha hs₀ hs₁ (fun _ => 0) d

private theorem polar_norm {s : ℝ} (hs : 0 ≤ s) (a : ℝ) (x : R2) :
    ‖diskMap a 0 s x‖ = s*radius a x := by
  have hsq := EuclideanSpace.real_norm_sq_eq (diskMap a 0 s x)
  rw [Fin.sum_univ_two,diskMap_one,diskMap_zero] at hsq
  have e := Real.cos_sq_add_sin_sq (angle a s x)
  have hp : 0 ≤ s*radius a x := mul_nonneg hs (Real.sqrt_nonneg _)
  have h : ‖diskMap a 0 s x‖^2 = (s*radius a x)^2 := by
    rw [hsq, sub_zero]
    linear_combination (s*radius a x)^2 * e
  nlinarith [norm_nonneg (diskMap a 0 s x)]

/-- Radial expansion alone obstructs containment, regardless of the choice of phase. -/
theorem no_translated_radial_expansion {a s : ℝ} (ha : 1 < a) (hs : 1 < s)
    (ψ : ℝ → ℝ) (d : R2) :
    ¬ MapsTo (fun x => rotateImage (ψ (radius a x)) (diskMap a 0 s x) + d) closedDisk closedDisk := by
  intro h
  have hd := diameter (h (point_in_disk 0)) (h (point_in_disk (Real.pi/2)))
  let f := fun x : R2 => rotateImage (ψ (radius a x)) (diskMap a 0 s x)
  change dist (f (point 0)+d) (f (point (Real.pi/2))+d) ≤ 2 at hd
  rw [dist_add_right,dist_eq_norm] at hd
  have hp := norm_sub_norm_le (f (point 0)) (f (point (Real.pi/2)))
  have rad (x : R2) : ‖f x‖ = s*radius a x := (rotate_norm _ _).trans (polar_norm (by linarith) _ _)
  rw [rad,rad] at hp
  have h0 : radius a (point 0) = a+1 := by simp [radius, Real.sqrt_sq (by linarith : 0 ≤ a+1)]
  have hπ : radius a (point (Real.pi/2)) = a-1 := by
    simp [radius,show 2*(Real.pi/2)=Real.pi by ring,sub_eq_add_neg,Real.sqrt_sq (by linarith : 0 ≤ a+ -1)]
  rw [h0,hπ] at hp
  linarith [hp.trans hd]

/-- In a logarithmic spiral with constant singular values s,1/s the Frobenius equation
forces the radial scale to be at least s. -/
theorem spiral_radial_scale {s k b : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hk : 0 < k)
    (frob : k^2+(k*b)^2+1/k^2 = s^2+1/s^2) : s ≤ k := by
  by_contra! h
  have hi : 1 < 1/s := by rw [one_lt_div hs]; exact hs₁
  have hprod : 0 < (s^2-k^2)*((1/s)^2-k^2) :=
    mul_pos (by nlinarith) (by nlinarith)
  field_simp at frob hprod
  nlinarith [sq_nonneg (k^2*b*s)]
end OMA.DiskObstruction



open Set

namespace OMA.RadialTwist

/-- Unit rotation at distance r from the origin. -/
private noncomputable def spin (b r : ℝ) : ℂ :=
  Complex.exp ((b : ℂ) * Complex.I * (Real.log r : ℂ))

/-- The logarithmic rotation at unit radial scale. -/
private noncomputable def twist (b : ℝ) (z : ℂ) : ℂ := z * spin b ‖z‖

@[simp] theorem norm_spin (b r : ℝ) : ‖spin b r‖ = 1 := by
  rw [spin, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

@[simp] theorem norm_twist (b : ℝ) (z : ℂ) : ‖twist b z‖ = ‖z‖ := by
  simp [twist]

private theorem norm_between_centers {a b : ℝ} {C : ℂ} (ha : 1 < a)
    (h : MapsTo (twist b) (Metric.closedBall (a:ℂ) 1) (Metric.closedBall C 1)) :
    ‖C‖ = a := by
  let zPlus := ((a+1:ℝ):ℂ)
  let zMinus := ((a-1:ℝ):ℂ)
  have hmPlus : zPlus ∈ Metric.closedBall (a:ℂ) 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have he : zPlus - (a:ℂ) = 1 := by dsimp [zPlus]; push_cast; ring
    rw [he, norm_one]
  have hmMinus : zMinus ∈ Metric.closedBall (a:ℂ) 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have he : zMinus - (a:ℂ) = -1 := by dsimp [zMinus]; push_cast; ring
    rw [he, norm_neg, norm_one]
  have hp : ‖twist b zPlus - C‖ ≤ 1 := by simpa only [Metric.mem_closedBall, Complex.dist_eq] using h hmPlus
  have hm : ‖twist b zMinus - C‖ ≤ 1 := by simpa only [Metric.mem_closedBall, Complex.dist_eq] using h hmMinus
  have hnPlus : ‖twist b zPlus‖ = a+1 := by
    rw [norm_twist, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hnMinus : ‖twist b zMinus‖ = a-1 := by
    rw [norm_twist, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hlo := (norm_sub_norm_le (twist b zPlus) C).trans hp
  have hhi := norm_sub_norm_le C (twist b zMinus)
  rw [norm_sub_rev] at hhi
  linarith

private theorem choose_boundary_pair {a r : ℝ} (ha : 1 < a)
    (hr : r ∈ Ioo (a-1) (a+1)) :
    ∃ x y : ℝ, 0 < x ∧ x^2+y^2 = r^2 ∧ x^2+y^2-2*a*x+a^2 = 1 := by
  let x := (r^2+a^2-1)/(2*a)
  have hx : 0 < x := by
    dsimp [x]
    apply div_pos (by nlinarith [sq_nonneg r]) (by positivity)
  have hrp : 0 < r := by linarith [hr.1]
  have hd : |r-a| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hds : (r-a)^2 ≤ 1 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (r-a)) (by norm_num : (0:ℝ) ≤ 1)).2 hd
  have hxle : x ≤ r := (div_le_iff₀ (by positivity : 0 < 2*a)).2 (by nlinarith)
  have hdiff : 0 ≤ r^2-x^2 := sub_nonneg.mpr ((sq_le_sq₀ hx.le hrp.le).2 hxle)
  refine ⟨x, Real.sqrt (r^2-x^2), hx, ?_, ?_⟩
  · rw [Real.sq_sqrt hdiff]
    ring
  · rw [Real.sq_sqrt hdiff]
    dsimp [x]
    field_simp [show a ≠ 0 by linarith]
    ring

private theorem norm_mk_sq (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖^2 = x^2+y^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change x*x+y*y = _
  ring

private theorem norm_sub_mk_sq (x y : ℝ) (U : ℂ) :
    ‖(⟨x,y⟩ : ℂ)-U‖^2 = (x-U.re)^2+(y-U.im)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change (x-U.re)*(x-U.re)+(y-U.im)*(y-U.im) = _
  ring

private theorem spin_fixed {a b : ℝ} {C : ℂ} (ha : 1 < a)
    (h : MapsTo (twist b) (Metric.closedBall (a:ℂ) 1) (Metric.closedBall C 1)) :
    ∀ r ∈ Ioo (a-1) (a+1), spin b r = C/(a:ℂ) := by
  intro r hr
  have hrp : 0 < r := by linarith [hr.1]
  obtain ⟨x,y,hx,hrxy,hxy⟩ := choose_boundary_pair ha hr
  let w := spin b r
  let U := C * (starRingEnd ℂ) w
  have hw : ‖w‖ = 1 := norm_spin _ _
  have hwstar : (starRingEnd ℂ) w * w = 1 := by
    have hwq : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw]; norm_num
    rw [mul_comm, Complex.mul_conj, hwq, Complex.ofReal_one]
  have hU : U*w=C := by dsimp [U]; rw [mul_assoc, hwstar, mul_one]
  have hU_norm : ‖U‖ = a := by
    simp [U, hw, norm_between_centers ha h]
  have hnorm_z (e : ℝ) (he : e^2 = y^2) : ‖(⟨x,e⟩ : ℂ)‖ = r := by
    have heq : ‖(⟨x,e⟩ : ℂ)‖^2 = r^2 := by rw [norm_mk_sq, he, hrxy]
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) hrp.le).1 heq.le)
      ((sq_le_sq₀ hrp.le (norm_nonneg _)).1 heq.ge)
  have hboundary (e : ℝ) (he : e^2 = y^2) :
      (⟨x,e⟩ : ℂ) ∈ Metric.closedBall (a:ℂ) 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).1
    rw [norm_sub_mk_sq, Complex.ofReal_re, Complex.ofReal_im, sub_zero, he]
    nlinarith
  have hdis (e : ℝ) (he : e^2 = y^2) :
      (x-U.re)^2 + (e-U.im)^2 ≤ 1 := by
    let z : ℂ := ⟨x,e⟩
    have hz := h (hboundary e he)
    have hz' : ‖z*w-C‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, Complex.dist_eq, twist, hnorm_z e he] using hz
    have heq : (z-U)*w = z*w-C := by rw [sub_mul, hU]
    rw [← heq, Complex.norm_mul, hw, mul_one] at hz'
    have hsq := (sq_le_sq₀ (norm_nonneg (z-U)) (by norm_num : (0:ℝ) ≤ 1)).2 hz'
    rw [norm_sub_mk_sq] at hsq
    linarith
  have hPlus := hdis y rfl
  have hMinus := hdis (-y) (neg_sq _)
  have hUsq : U.re^2+U.im^2 = a^2 := by
    have e := Complex.sq_norm U
    rw [hU_norm, Complex.normSq_apply] at e
    linarith [pow_two U.re, pow_two U.im]
  have hprod : 0 ≤ x * (U.re-a) := by nlinarith [hPlus,hMinus,hUsq,hxy]
  have hre : a ≤ U.re := sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hx)
  have hre' : U.re ≤ a := by
    have hUa : 0 ≤ U.re := by linarith
    apply (sq_le_sq₀ hUa (by linarith : 0 ≤ a)).1
    nlinarith [sq_nonneg U.im]
  have hreq := le_antisymm hre' hre
  have hie : U.im = 0 := by
    rw [hreq] at hUsq
    have hsquare : U.im^2 = 0 := by linarith
    exact (mul_eq_zero.mp (show U.im * U.im = 0 by simpa [pow_two] using hsquare)).elim id id
  have heq : U = (a:ℂ) := by
    apply Complex.ext
    · simpa using hreq
    · simpa using hie
  rw [heq] at hU
  apply (eq_div_iff (show (a:ℂ) ≠ 0 by exact_mod_cast (show a ≠ 0 by linarith))).2
  change w*(a:ℂ) = C
  rwa [mul_comm]

/-- An offset unit disk can be contained in a unit disk after a logarithmic
rotation of unit radial scale only at zero angular twist. -/
theorem twist_eq_zero_of_mapsTo {a b : ℝ} {C : ℂ} (ha : 1 < a)
    (h : MapsTo (twist b) (Metric.closedBall (a:ℂ) 1) (Metric.closedBall C 1)) :
    b = 0 := by
  have hab : a ∈ Ioo (a-1) (a+1) := ⟨by linarith, by linarith⟩
  have hfix : spin b =ᶠ[nhds a] fun _ => C/(a:ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hab] with r hr using spin_fixed ha h r hr
  have hc := (hasDerivAt_const a (C/(a:ℂ))).congr_of_eventuallyEq hfix
  have hapos : a ≠ 0 := by linarith
  have hl := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a (Real.hasDerivAt_log hapos)
  change HasDerivAt (fun x : ℝ => (Real.log x:ℂ)) ((a⁻¹:ℝ):ℂ) a at hl
  have hd := (hl.const_mul ((b:ℂ)*Complex.I)).cexp
  change HasDerivAt (spin b) (spin b a * ((b:ℂ)*Complex.I*((a⁻¹:ℝ):ℂ))) a at hd
  have hz := hd.unique hc
  by_contra hbn
  exact (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (mul_ne_zero (by exact_mod_cast hbn) Complex.I_ne_zero)
       (by exact_mod_cast inv_ne_zero hapos))) hz

end OMA.RadialTwist




open Set Real

namespace OMA.PolarCutoff

/-- Squared distance of the limiting polar boundary from the center c. -/
private noncomputable def boundarySq (s k c t : ℝ) : ℝ :=
  (2*s*cos t)^2 - 2*c*(2*s*cos t)*cos (k*t) + c^2

private theorem cos_ratio {k a b : ℝ} (hk : 1 < k) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b < π/2) (hkb : k*b ≤ π) :
    cos (k*b)/cos b ≤ cos (k*a)/cos a := by
  let f := fun x : ℝ => cos (k*x)/cos x
  have pos (x : ℝ) (hx : x ∈ Icc a b) : 0 < cos x :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans_lt hb⟩
  have con : ContinuousOn f (Icc a b) := ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun x hx => (pos x hx).ne')
  have anti : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) con
    · intro x hx
      apply DifferentiableAt.differentiableWithinAt
      exact DifferentiableAt.div (by fun_prop) (by fun_prop) (pos x (interior_subset hx)).ne'
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 := ha.trans_lt hx.1
      have hc := pos x ⟨hx.1.le,hx.2.le⟩
      have hkp : 0 < k := by linarith
      have hkd := (mul_le_mul_of_nonneg_left hx.2.le hkp.le).trans hkb
      have hxx : x ≤ k*x := by nlinarith
      have hsp := sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith [hx.2,pi_pos])
      have hsk := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hkp.le hx0.le) hkd
      have der : deriv f x = (-(k*sin (k*x))*cos x + cos (k*x)*sin x)/(cos x)^2 := by
        dsimp [f]
        rw [deriv_fun_div (by fun_prop) (by fun_prop) hc.ne']
        simp (disch := fun_prop)
        ring
      rw [der]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      by_cases h : k*x ≤ π/2
      · have si := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hxx
        have co := cos_le_cos_of_nonneg_of_le_pi hx0.le hkd hxx
        have hprod := mul_le_mul co si hsp hc.le
        nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) (mul_nonneg hsk hc.le)]
      · have hn := cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge h) (by linarith [pi_pos])
        linarith [mul_nonpos_of_nonpos_of_nonneg hn hsp,
          mul_nonneg (mul_nonneg hkp.le hsk) hc.le]
  exact anti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

private noncomputable def turning (k t : ℝ) := k*cos t*cos (k*t)-sin t*sin (k*t)

/-- An angle maximizing the vertical coordinate in the first quadrant. -/
theorem critical_exists {k : ℝ} (hk : 2 < k) :
    ∃ z, 0 < z ∧ k*z < π/2 ∧ turning k z = 0 := by
  let u := (π/2)/k
  have hkp : 0 < k := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hku : k*u = π/2 := by dsimp [u]; field_simp
  have hup : u < π/2 := by
    rw [show u = (π/2)/k by rfl,div_lt_iff₀ hkp]
    nlinarith [mul_pos (by linarith : 0 < k-1) Real.pi_pos]
  have h0 : 0 < turning k 0 := by simpa [turning] using hkp
  have hneg : turning k u < 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.pi_pos])
    simpa [turning,hku] using this
  have con : Continuous (turning k) := by unfold turning; fun_prop
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hu.le con.continuousOn (show 0 ∈ Icc (turning k u)
    (turning k 0) from ⟨hneg.le,h0.le⟩)
  have hzlo : 0 < z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
  have hzhi : z < u := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
  exact ⟨z,hzlo,(mul_lt_mul_of_pos_left hzhi hkp).trans_eq hku,he⟩

private theorem curve_derivative (s k c x : ℝ) :
    HasDerivAt (boundarySq s k c) (4*s*(c*(sin x*cos (k*x)+k*cos x*sin (k*x))-
      2*s*sin x*cos x)) x := by
  have hr := (Real.hasDerivAt_cos x).const_mul (2*s)
  have hθ := ((hasDerivAt_id x).const_mul k).cos
  apply ((((hr.pow 2).sub ((hr.const_mul (2*c)).mul hθ)).add_const (c^2))).congr_deriv
  dsimp
  ring

/-- The first lobe of the polar curve is enclosed by the circle whose vertical diameter
passes through the two symmetric stationary-height points. -/
theorem first_lobe {s k z : ℝ} (hs : 0 < s) (hk : 2 < k) (hz : 0 < z)
    (hkz : k*z < π/2) (crit : turning k z = 0)
    {t : ℝ} (ht : 0 ≤ t) (hkt : k*t ≤ π) :
    boundarySq s k (2*s*cos z*cos (k*z)) t ≤ (2*s*cos z*sin (k*z))^2 := by
  let c := 2*s*cos z*cos (k*z)
  let A := fun x : ℝ => cos (k*x)/cos x + k*(sin (k*x)/sin x)
  let U := π/k
  have hkp : 0 < k := by linarith
  have hU : 0 < U := by dsimp [U]; positivity
  have hUπ : U < π/2 := by
    dsimp [U]; rw [div_lt_iff₀ hkp]; nlinarith [mul_pos (by linarith : 0<k-2) pi_pos]
  have zU : z < U := (lt_div_iff₀ hkp).mpr (by nlinarith [pi_pos])
  have tU : t ≤ U := (le_div_iff₀ hkp).mpr (by linarith)
  have hzcos : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],zU.trans hUπ⟩
  have hzsin : 0 < sin z := sin_pos_of_pos_of_lt_pi hz (by linarith [pi_pos])
  have hzkcos : 0 < cos (k*z) := cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos,mul_pos hkp hz],hkz⟩
  have hc : 0<c := by dsimp [c]; positivity
  have hcrit : k*cos z*cos (k*z) = sin z*sin (k*z) := sub_eq_zero.mp crit
  have eqA : c*A z = 2*s := by
    dsimp [c,A]
    field_simp [hzsin.ne',hzcos.ne']
    linear_combination sin (k*z)*hcrit + sin z*(Real.cos_sq_add_sin_sq (k*z))
  have ant {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ U) : A y ≤ A x := by
    rcases hxy.eq_or_lt with rfl | hxy
    · rfl
    have hky : k*y ≤ π := by have := (le_div_iff₀ hkp).mp hy; linarith
    have hcy := cos_ratio (by linarith : 1<k) hx.le hxy.le (hy.trans_lt hUπ) hky
    have hsy := DiskObstruction.sine_ratio_strict (by linarith : 1<k) hx hxy
      (by linarith [pi_pos]) hky
    exact add_le_add hcy (mul_le_mul_of_nonneg_left hsy.le hkp.le)
  have deriv' {x : ℝ} (hx : 0<x) (hxU : x≤U) :
      deriv (boundarySq s k c) x = 4*s*sin x*cos x * (c*A x-2*s) := by
    have hsc : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
    have hcc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hxU.trans_lt hUπ⟩
    rw [(curve_derivative s k c x).deriv]
    dsimp [A]; field_simp [hsc.ne',hcc.ne']
  have nn {x : ℝ} (hx : 0 ≤ x) (hU' : x ≤ U) : 0 ≤ 4*s*sin x*cos x := by
    have hsin := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
    have hcos := cos_nonneg_of_mem_Icc (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hU'.trans hUπ.le⟩)
    positivity
  have smooth (a b : ℝ) : DifferentiableOn ℝ (boundarySq s k c) (Ioo a b) :=
    fun x _ => (curve_derivative s k c x).differentiableAt.differentiableWithinAt
  have con : Continuous (boundarySq s k c) := by unfold boundarySq; fun_prop
  have peak : boundarySq s k c t ≤ boundarySq s k c z := by
    rcases le_total t z with h|h
    · have hmon : MonotoneOn (boundarySq s k c) (Icc 0 z) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) con.continuousOn
        · simpa only [interior_Icc] using smooth 0 z
        · intro x hx
          rw [interior_Icc] at hx
          rw [deriv' hx.1 (hx.2.le.trans zU.le)]
          exact mul_nonneg (nn hx.1.le (hx.2.le.trans zU.le)) (sub_nonneg.mpr
            (eqA ▸ mul_le_mul_of_nonneg_left (ant hx.1 hx.2.le zU.le) hc.le))
      exact hmon ⟨ht,h⟩ ⟨hz.le,le_rfl⟩ h
    · have hanti : AntitoneOn (boundarySq s k c) (Icc z U) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) con.continuousOn
        · simpa only [interior_Icc] using smooth z U
        · intro x hx
          rw [interior_Icc] at hx
          rw [deriv' (hz.trans hx.1) hx.2.le]
          exact mul_nonpos_of_nonneg_of_nonpos (nn (hz.trans hx.1).le hx.2.le) (sub_nonpos.mpr
            (eqA ▸ mul_le_mul_of_nonneg_left (ant hz hx.1.le hx.2.le) hc.le))
      exact hanti ⟨le_rfl,zU.le⟩ ⟨h,tU⟩ h
  have e : boundarySq s k c z = (2*s*cos z*sin (k*z))^2 := by
    dsimp [boundarySq,c]
    linear_combination -(2*s*cos z)^2 * (cos_sq_add_sin_sq (k*z))
  exact peak.trans_eq e

end OMA.PolarCutoff



open Real Set
namespace OMA.PolarCutoff

private theorem cos_ninetyeight : Real.cos (98/100 : ℝ) ≤ 57/100 := by
  have h := Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 49/100)
  have he : (98/100 : ℝ) = 2*(49/100) := by norm_num
  rw [he, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (49/100), sq_nonneg (Real.sin (49/100)-(47/100)),
    mul_nonneg (show 0 ≤ Real.sin (49/100)-47/100 by linarith)
      (show 0 ≤ Real.sin (49/100)+47/100 by linarith)]

/-- Tail estimates in the transition interval. The two outermost imaginary points are
more than 0.92 units above and below their midpoint, while the returning lobe is shorter. -/
theorem critical_bounds {s k z : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000)
    (ek : k = 1/s^2) (hz : 0 < z) (hkz : k*z < π/2) (crit : turning k z = 0) :
    0 < 2*s*cos z*cos (k*z) ∧ 2*s*cos z*cos (k*z) < 24/100 ∧
      92/100 < 2*s*cos z*sin (k*z) := by
  have hs : 0 < s := by linarith
  have hk : 3 < k := by rw [ek,lt_div_iff₀ (sq_pos_of_pos hs)]; nlinarith [sq_le_sq₀ hs.le (by norm_num : (0:ℝ) ≤ 561/1000) |>.mpr hi]
  have low : 0 < k*z := mul_pos (by linarith) hz
  have zs : z < 53/100 := by nlinarith [pi_lt_d2, mul_pos (by linarith : 0 < k-3) hz]
  have zpi : z < π/2 := by linarith [pi_gt_three]
  have hcz : 85/100 < cos z := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=z),
      mul_pos (by linarith : 0 < 53/100-z) (by linarith : 0 < 53/100+z)]
  have hsiz : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi hz.le (by linarith [pi_pos])
  have hsiz' : sin z < 53/100 := (Real.sin_le hz.le).trans_lt zs
  have hck : 0 < cos (k*z) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hkz⟩
  have hsk : 0 ≤ sin (k*z) := sin_nonneg_of_nonneg_of_le_pi low.le (by linarith [pi_pos])
  have H := sub_eq_zero.mp crit
  change k*cos z*cos (k*z) = sin z*sin (k*z) at H
  have hlprod : (3:ℝ)*(85/100) ≤ k*cos z := mul_le_mul hk.le hcz.le (by norm_num) (by linarith)
  have hcc : cos (k*z) < 21/100 := by
    nlinarith [mul_le_mul_of_nonneg_right hlprod hck.le,
      mul_le_mul_of_nonneg_left (sin_le_one (k*z)) hsiz]
  have hsk' : 97/100 < sin (k*z) := by
    by_contra! h
    have e₁ := (sq_le_sq₀ hsk (by norm_num : (0:ℝ) ≤ 97/100)).2 h
    have e₂ := (sq_le_sq₀ hck.le (by norm_num : (0:ℝ) ≤ 21/100)).2 hcc.le
    nlinarith [sin_sq_add_cos_sq (k*z)]
  have cap := mul_le_mul hi (cos_le_one z) (by linarith : 0 ≤ cos z) (by norm_num)
  have floor := mul_le_mul lo hcz.le (by norm_num) hs.le
  exact ⟨by positivity,by nlinarith [mul_le_mul cap hcc.le hck.le (by norm_num)],
    by nlinarith [mul_le_mul floor hsk'.le (by norm_num) (mul_nonneg hs.le (by linarith : 0 ≤ cos z))]⟩

theorem boundary_enclosure {s k z : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000)
    (ek : k = 1/s^2) (hz : 0 < z) (hkz : k*z < π/2) (crit : turning k z = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    boundarySq s k (2*s*cos z*cos (k*z)) t ≤ (2*s*cos z*sin (k*z))^2 := by
  have hs : 0 < s := by linarith
  have hsq := (sq_le_sq₀ (by norm_num : (0:ℝ)≤14/25) hs.le).2 lo
  have hk : 2 < k := by rw [ek,lt_div_iff₀ (sq_pos_of_pos hs)]; nlinarith [(sq_le_sq₀ hs.le (by norm_num : (0:ℝ) ≤ 561/1000)).2 hi]
  by_cases first : k*t ≤ π
  · exact first_lobe hs hk hz hkz crit ht first
  obtain ⟨hc,cap,floor⟩ := critical_bounds lo hi ek hz hkz crit
  let c := 2*s*cos z*cos (k*z)
  let H := 2*s*cos z*sin (k*z)
  change 0<c at hc
  change c < 24/100 at cap
  change 92/100<H at floor
  have tlo : (98/100:ℝ) ≤ t := by
    have h : π < t/s^2 := by
      have he := lt_of_not_ge first
      rw [ek] at he
      simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using he
    have hπ := (lt_div_iff₀ (sq_pos_of_pos hs)).mp h
    have hh := mul_le_mul (le_of_lt Real.pi_gt_d2) hsq (by norm_num) Real.pi_pos.le
    nlinarith
  have hctp := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],ht'⟩)
  have hct := (cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ)≤98/100)
    (by linarith [pi_pos] : t ≤ π) tlo).trans cos_ninetyeight
  let R := 2*s*cos t
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have hrc : R+c ≤ H := by
    have e := mul_le_mul hi hct hctp (by norm_num)
    dsimp [R]; linarith
  have hq := (sq_le_sq₀ (add_nonneg hr hc.le) (by linarith : 0 ≤ H)).2 hrc
  have htail := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (k*t)) (mul_nonneg (by linarith : 0 ≤ 2*c) hr)
  change R^2-2*c*R*cos (k*t)+c^2 ≤ H^2
  nlinarith

/-- All points on every radial segment lie in the same optimal circle. -/
theorem radial_enclosure {s k z : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000)
    (ek : k=1/s^2) (hz : 0<z) (hkz : k*z<π/2) (crit : turning k z=0)
    {t u : ℝ} (ht : |t|≤π/2) (hu : 0≤u) (hub : u≤2*s*cos t) :
    u^2-2*(2*s*cos z*cos (k*z))*u*cos (k*t)+(2*s*cos z*cos (k*z))^2 ≤
      (2*s*cos z*sin (k*z))^2 := by
  let c := 2*s*cos z*cos (k*z)
  let H := 2*s*cos z*sin (k*z)
  let R := 2*s*cos t
  have hb := boundary_enclosure lo hi ek hz hkz crit (abs_nonneg t) ht
  have ha : cos |t| = cos t := by rw [Real.cos_abs]
  have ha' : cos (k*|t|)=cos (k*t) := by
    rcases le_total 0 t with hh|hh
    · simp [abs_of_nonneg hh]
    · simp [abs_of_nonpos hh]
  unfold boundarySq at hb
  rw [ha,ha'] at hb
  change R^2-2*c*R*cos (k*t)+c^2 ≤ H^2 at hb
  obtain ⟨hc,hc',hH⟩ := critical_bounds lo hi ek hz hkz crit
  have c2 : c^2 ≤ H^2 := (sq_le_sq₀ hc.le (by dsimp [H]; linarith)).2 (by dsimp [c,H]; linarith)
  change u^2-2*c*u*cos (k*t)+c^2 ≤ H^2
  by_cases low : u-2*c*cos (k*t) ≤ 0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hu low]
  · have hh : u-2*c*cos (k*t) ≤ R-2*c*cos (k*t) := by dsimp [R]; linarith
    have pp := mul_le_mul hub hh (le_of_not_ge low) (hu.trans hub)
    dsimp [R] at hb pp
    nlinarith

end OMA.PolarCutoff


open Real Set




open Real Set
namespace OMA.PolarCutoff
open S_mse_3531282 DiskConstruction

/-- Some exterior source center and an arbitrary target translation fit in the unit disk. -/
private def PolarFits (s : ℝ) : Prop := ∃ a : ℝ, 1 < a ∧ ∃ d : R2,
  MapsTo (fun x => diskMap a 0 s x + d) closedDisk closedDisk

private theorem fits_of_map {s a c : ℝ} (ha : 1<a)
    (h : MapsTo (diskMap a c s) closedDisk closedDisk) : PolarFits s := by
  let d : R2 := WithLp.toLp 2 ![-c,0]
  have e (x : R2) : diskMap a 0 s x + d = diskMap a c s x := by
    ext i
    fin_cases i <;> simp [diskMap,d] <;> ring
  exact ⟨a,ha,d,fun x hx => by change diskMap a 0 s x + d ∈ closedDisk; rw [e x]; exact h hx⟩

private theorem fits_below {s : ℝ} (hs : 0 < s) (hmax : s ≤ 56067/100000) : PolarFits s := by
  by_cases sm : s < 1/2
  · apply fits_of_map _ (unshifted_mapsTo hs sm)
    rw [lt_sub_iff_add_lt,lt_div_iff₀ hs]
    linarith
  · exact fits_of_map (by norm_num) (translated_mapsTo (le_of_not_gt sm) hmax)

theorem necessary {s : ℝ} (hs : 0<s) (hs1 : s<1) (hf : PolarFits s) : height s < 1 := by
  by_contra! h
  obtain ⟨a,ha,d,contained⟩ := hf
  obtain ⟨w,hw,atw,_⟩ := height_attained s
  have hwpos : 0<w := lt_of_le_of_ne hw.1 (by rintro rfl; simp [sample] at atw; linarith)
  let t := s^2*w
  have ht : 0<t := mul_pos (sq_pos_of_pos hs) hwpos
  have hh : s^2<1 := by nlinarith [mul_pos (sub_pos.mpr hs1) (by linarith : 0<s+1)]
  have ht' : t<π/2 := (mul_lt_of_lt_one_left hwpos hh).trans_le hw.2
  have ew : t/s^2=w := by dsimp [t]; field_simp
  have high := DiskObstruction.height_of_angle ha hs hs1 ht ht' (by rw [ew]; linarith [hw.2,pi_pos])
    (by rw [ew]; simpa [atw,sample,t] using h)
  let p := DiskObstruction.point t
  let m := DiskObstruction.point (-t)
  have diam := DiskObstruction.diameter (contained (DiskObstruction.point_in_disk t))
    (contained (DiskObstruction.point_in_disk (-t)))
  change dist (diskMap a 0 s p + d) (diskMap a 0 s m + d) ≤ 2 at diam
  rw [dist_add_right,dist_eq_norm] at diam
  have hc := PiLp.norm_apply_le (diskMap a 0 s p - diskMap a 0 s m) (1 : Fin 2)
  change ‖diskMap a 0 s p 1-diskMap a 0 s m 1‖ ≤ _ at hc
  dsimp only [m,p] at hc
  rw [Real.norm_eq_abs,DiskObstruction.vertical_reflection] at hc
  linarith [(abs_le.mp (hc.trans diam)).2]

/-- Every sample below one suffices. The construction dilates a circle about the optimal
horizontal center by a factor a greater than one, preserving smoothness on the source disk. -/
theorem positive_construction {s : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000)
    (small : height s < 1) : ∃ a c : ℝ, 1 < a ∧ MapsTo (diskMap a c s) closedDisk closedDisk := by
  have hs : 0<s := by linarith
  let k := 1/s^2
  have hk : 2<k := by
    dsimp [k]; rw [lt_div_iff₀ (sq_pos_of_pos hs)]
    nlinarith [(sq_le_sq₀ hs.le (by norm_num : (0:ℝ)≤561/1000)).2 hi]
  obtain ⟨z,hz,hkz,crit⟩ := critical_exists hk
  let c := 2*s*cos z*cos (k*z)
  let H := 2*s*cos z*sin (k*z)
  have hz' : s^2*(k*z)=z := by dsimp [k]; field_simp
  have wt : k*z ∈ Icc 0 (π/2) := ⟨mul_nonneg (by linarith) hz.le,hkz.le⟩
  have hH : H<1 := by
    have hh := (sample_le_height s wt).trans_lt small
    simpa [sample,hz',H] using hh
  have hH0 : 0<H := by
    have q := (critical_bounds lo hi (k:=k) rfl hz hkz crit).2.2
    dsimp [H]; linarith
  let a := (1+1/H)/2
  have ha : 1<a := by dsimp [a]; have := (one_lt_div hH0).mpr hH; linarith
  have hap : 0<a := by linarith
  have ah : a*H<1 := by dsimp [a]; field_simp; linarith
  refine ⟨a,a*c,ha,?_⟩
  intro x hx
  let t := arctan (x 1/(a+x 0))
  let u := s*radius a x/a
  have hu : 0≤u := div_nonneg (mul_nonneg hs.le (radius_pos (disk_subset_domain ha hx)).le) hap.le
  have hub : u ≤ 2*s*cos t := (div_le_iff₀ hap).mpr (by
    have h := mul_le_mul_of_nonneg_left (radial_upper ha hx) hs.le
    dsimp [t]; linarith)
  have ta : |t| ≤ π/2 := abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
  have encl := radial_enclosure lo hi (k:=k) rfl hz hkz crit ta hu hub
  change u^2-2*c*u*cos (k*t)+c^2 ≤ H^2 at encl
  have scaled := mul_le_mul_of_nonneg_left encl (sq_nonneg a)
  have eu : a*u = s*radius a x := by dsimp [u]; field_simp
  have eθ : angle a s x = k*t := by dsimp [angle,k,t]; ring
  apply norm_diskMap.mpr
  rw [eθ,← eu]
  have hsq := (sq_le_sq₀ (mul_nonneg hap.le hH0.le) (by norm_num : (0:ℝ) ≤ 1)).2 ah.le
  nlinarith

theorem fits_iff_height {s : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000) :
    PolarFits s ↔ height s < 1 := by
  refine ⟨necessary (by linarith) (by linarith), fun h => ?_⟩
  obtain ⟨a,c,ha,hmap⟩ := positive_construction lo hi h
  exact fits_of_map ha hmap

/-- One critical singular value separates existence from impossibility for all translated
polar maps, including the endpoint where no exterior source shift works. -/
theorem unique_threshold :
    ∃! v : ℝ, (56067/100000 < v ∧ v < 56068/100000 ∧ height v=1) ∧
      ∀ s : ℝ, 0<s → s<1 → (PolarFits s ↔ s<v) := by
  let l : ℝ := 56067/100000
  let h : ℝ := 56068/100000
  have lo : height l < 1 := necessary (by norm_num [l]) (by norm_num [l])
    (fits_below (by norm_num [l]) (by rfl))
  have hi : 1<height h := by
    obtain ⟨t,ht,hw,hh⟩ := NearThresholdSample.strict_sample_height_near_threshold
      (s := h) (by rfl) (by norm_num [h])
    exact hh.trans_le (first_halfwave (by norm_num [h]) ht.1 ht.2 hw)
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc (show l≤h by norm_num [l,h]) height_continuous.continuousOn
    (show 1∈Icc (height l) (height h) from ⟨lo.le,hi.le⟩)
  have lv : l<v := lt_of_le_of_ne hv.1 (by rintro rfl; linarith)
  have vh : v<h := lt_of_le_of_ne hv.2 (by rintro rfl; linarith)
  have inc : Icc l h ⊆ Icc (14/25:ℝ) (561/1000) := by
    intro x h'
    exact ⟨(by norm_num [l] : 14/25 ≤ l).trans h'.1, h'.2.trans (by norm_num [h])⟩
  have vJ := inc hv
  refine ⟨v,⟨⟨lv,vh,eq⟩,?_⟩,?_⟩
  · intro s hs hs'
    by_cases low : s≤l
    · exact ⟨fun _ => low.trans_lt lv, fun _ => fits_below hs low⟩
    by_cases high : h ≤ s
    · refine ⟨fun hfit => ?_, fun hvs => False.elim (by linarith)⟩
      obtain ⟨a,ha,d,hm⟩ := hfit
      exact False.elim (DiskObstruction.no_translated_polar_disk ha high hs' d hm)
    have sJ := inc ⟨(le_of_not_ge low),(le_of_not_ge high)⟩
    rw [fits_iff_height sJ.1 sJ.2,← eq]
    exact height_strictMono.lt_iff_lt sJ vJ
  · intro y hy
    exact height_strictMono.injOn (inc ⟨hy.1.1.le,hy.1.2.1.le⟩) vJ (hy.1.2.2.trans eq.symm)

end OMA.PolarCutoff


open Real Set
namespace OMA.PolarCutoff
open S_mse_3531282 DiskConstruction ChordBridge

private noncomputable def sourceAngle (a v : ℝ) := arcsin (sin v/a)

private theorem inner_angle {a : ℝ} (ha : 1<a) (v : ℝ) :
    -(1:ℝ)<sin v/a ∧ sin v/a<1 := by
  have hp : 0<a := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith [neg_one_le_sin v]
  · rw [div_lt_iff₀ hp]; linarith [sin_le_one v]

private theorem angle_data {a : ℝ} (ha : 1<a) (v : ℝ) :
    sin (sourceAngle a v) = sin v/a ∧ sourceAngle a v ∈ Ioo (-(π/2)) (π/2) := by
  obtain ⟨hl,hu⟩ := inner_angle ha v
  exact ⟨sin_arcsin hl.le hu.le,
    lt_of_not_ge (fun h => (not_le_of_gt hl) (arcsin_le_neg_pi_div_two.mp h)),
    lt_of_not_ge (fun h => (not_le_of_gt hu) (pi_div_two_le_arcsin.mp h))⟩

theorem angle_smooth {a : ℝ} (ha : 1<a) : ContDiff ℝ 2 (sourceAngle a) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  obtain ⟨hl,hu⟩ := inner_angle ha v
  exact (contDiffAt_arcsin hl.ne' hu.ne).comp v (contDiff_sin.div_const a).contDiffAt

private theorem radial_margin {a : ℝ} (ha : 1<a) (v : ℝ) :
    |cos v| < a*cos (sourceAngle a v) := by
  obtain ⟨h,hh⟩ := angle_data ha v
  have ca := cos_pos_of_mem_Ioo hh
  have hp : 0<a := by linarith
  have e : sin (sourceAngle a v)*a=sin v := (eq_div_iff (by linarith)).mp h
  have sq : (a*cos (sourceAngle a v))^2 - (cos v)^2 = a^2-1 := by
    have e' := congrArg (fun x : ℝ => x^2) e
    linear_combination a^2*(Real.cos_sq_add_sin_sq (sourceAngle a v)) -
      (Real.cos_sq_add_sin_sq v) - e'
  apply (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg hp.le ca.le)).mp
  rw [sq_abs]
  nlinarith [mul_pos (by linarith : 0 < a-1) (by linarith : 0 < a+1)]

theorem chart_regular {a : ℝ} (ha : 1<a) :
    ∀ v ∈ Ioo (-(π/2)) (π/2), ∀ r ∈ Ioo (-1:ℝ) 1,
      cos v^2 * (1+r*deriv (sourceAngle a) v) ≠ 0 := by
  intro v hv r hr
  have hd := ((angle_smooth ha).differentiable (by norm_num) v).hasDerivAt
  have hd' := hd.sin
  have eq : (fun x => sin (sourceAngle a x)) = (fun x => sin x/a) :=
    funext fun x => (angle_data ha x).1
  change HasDerivAt (fun x => sin (sourceAngle a x)) _ v at hd'
  rw [eq] at hd'
  have d := hd'.unique ((hasDerivAt_sin v).div_const a)
  have hc := cos_pos_of_mem_Ioo (angle_data ha v).2
  have hp : 0<a := by linarith
  have dv : deriv (sourceAngle a) v = cos v/(a*cos (sourceAngle a v)) := by
    apply (eq_div_iff (mul_pos hp hc).ne').mpr
    have e := (eq_div_iff hp.ne').mp d
    linarith
  have db : |deriv (sourceAngle a) v|<1 := by
    rw [dv,abs_div,abs_of_pos (mul_pos hp hc),div_lt_one (mul_pos hp hc)]
    exact radial_margin ha v
  have er : |r*deriv (sourceAngle a) v| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_lt.mpr hr).le).trans_lt db
  exact mul_ne_zero (pow_ne_zero 2 (cos_pos_of_mem_Ioo hv).ne')
    (by linarith [(abs_lt.mp er).1])

private theorem polar_frame {s θ φ : ℝ} {D : Plane →L[ℝ] Plane}
    (comp : ∀ z : Plane, (D z) 0 =
      (s*cos φ*cos θ+s⁻¹*sin φ*sin θ)*z 0 + (s*cos φ*sin θ-s⁻¹*sin φ*cos θ)*z 1 ∧
      (D z) 1 =
      (s*sin φ*cos θ-s⁻¹*cos φ*sin θ)*z 0 + (s*sin φ*sin θ+s⁻¹*cos φ*cos θ)*z 1) :
    D (tangent θ)=s • tangent φ ∧ D (normal θ)=(1/s) • normal φ := by
  have t0 : tangent θ 0=cos θ := by simp [tangent,axisX,axisY]
  have t1 : tangent θ 1=sin θ := by simp [tangent,axisX,axisY]
  have n0 : normal θ 0= -sin θ := by simp [normal,axisX,axisY]
  have n1 : normal θ 1=cos θ := by simp [normal,axisX,axisY]
  have e0 := (comp (tangent θ)).1
  have e1 := (comp (tangent θ)).2
  have f0 := (comp (normal θ)).1
  have f1 := (comp (normal θ)).2
  rw [t0,t1] at e0 e1
  rw [n0,n1] at f0 f1
  constructor
  · ext i
    fin_cases i
    · change (D (tangent θ)) 0 = s*(cos φ*1+sin φ*0)
      linear_combination e0 + s*cos φ*(Real.cos_sq_add_sin_sq θ)
    · change (D (tangent θ)) 1 = s*(cos φ*0+sin φ*1)
      linear_combination e1 + s*sin φ*(Real.cos_sq_add_sin_sq θ)
  · ext i
    fin_cases i
    · change (D (normal θ)) 0 = (1/s)*(-sin φ*1+cos φ*0)
      rw [one_div]; linear_combination f0 - s⁻¹*sin φ*(Real.cos_sq_add_sin_sq θ)
    · change (D (normal θ)) 1 = (1/s)*(-sin φ*0+cos φ*1)
      rw [one_div]; linear_combination f1 + s⁻¹*cos φ*(Real.cos_sq_add_sin_sq θ)

theorem polar_chart_frame {a s c : ℝ} (ha : 1<a) (hs : 0<s) (v r : ℝ)
    (hr : -(cos v) ≤ r) :
    let θ := sourceAngle a
    let x := chord θ v r
    ∃ D : Plane →L[ℝ] Plane, HasFDerivAt (diskMap a c s) D x ∧
      D (tangent (θ v)) = s • tangent (θ v/s^2) ∧
      D (normal (θ v)) = (1/s) • normal (θ v/s^2) := by
  let θ := sourceAngle a v
  let x := chord (sourceAngle a) v r
  let R := a*cos θ+r
  have m := radial_margin ha v
  have hR : 0<R := by dsimp [R,θ]; linarith [le_abs_self (cos v)]
  obtain ⟨si,ang⟩ := angle_data ha v
  change sin θ=sin v/a at si
  have ya : sin v=sin θ*a := ((eq_div_iff (by linarith)).mp si).symm
  have hc : 0<cos θ := cos_pos_of_mem_Ioo ang
  have ex : a+x 0 = R*cos θ := by
    change a + (sin v*(-sin θ*1+cos θ*0)+r*(cos θ*1+sin θ*0))=_
    rw [ya]; dsimp [R]
    linear_combination -a*(Real.cos_sq_add_sin_sq θ)
  have ey : x 1 = R*sin θ := by
    change sin v*(-sin θ*0+cos θ*1)+r*(cos θ*0+sin θ*1)=_
    rw [ya]; dsimp [R]; ring
  have hx : x∈domain a := show 0<a+x 0 from ex ▸ mul_pos hR hc
  have er : radius a x=R := by
    apply (sq_eq_sq₀ (radius_pos hx).le hR.le).mp
    rw [radius_sq,ex,ey]
    linear_combination R^2*(Real.cos_sq_add_sin_sq θ)
  have ea : angle a s x=θ/s^2 := by
    unfold angle
    rw [ey,ex,mul_div_mul_left _ _ hR.ne',← Real.tan_eq_sin_div_cos,Real.arctan_tan ang.1 ang.2]
  have hf := ((diskMap_smooth a c s).differentiableOn (by simp) x hx).differentiableAt
    ((domain_open a).mem_nhds hx)
  refine ⟨fderiv ℝ (diskMap a c s) x,hf.hasFDerivAt,?_⟩
  apply polar_frame
  intro z
  have H := diskMap_components (c:=c) hx hs z
  dsimp only at H
  rw [er,ex,ey,ea] at H
  simpa only [mul_div_cancel_left₀ _ hR.ne'] using H

end OMA.PolarCutoff



open Real Set
namespace OMA.PolarCutoff
open S_mse_3531282 DiskConstruction ChordBridge

/-- A disk map with normalized regular coordinates by full straight compressive chords
and a smooth oriented choice of angle for their images. -/
private def RegularChordFits (s : ℝ) : Prop :=
  ∃ (θ : ℝ→ℝ) (φ : ℝ×ℝ→ℝ) (F : Plane→Plane),
    θ 0=0 ∧ φ (0,0)=0 ∧ ContDiff ℝ 2 θ ∧ ContDiff ℝ 1 φ ∧
    (∀ v ∈ Ioo (-(π/2)) (π/2), ∀ r ∈ Ioo (-1:ℝ) 1, cos v^2*(1+r*deriv θ v) ≠ 0) ∧
    (∀ v ∈ Ioo (-(π/2)) (π/2), ∀ r, |r|<cos v → ContDiffAt ℝ 2 F (chord θ v r)) ∧
    (∀ v ∈ Icc (-(π/2)) (π/2), ∀ r ∈ Icc (-cos v) (cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (φ (v,r)) ∧
        D (normal (θ v)) = (1/s) • normal (φ (v,r))) ∧
    MapsTo F (Metric.closedBall (0:Plane) 1) (Metric.closedBall (0:Plane) 1)

/-- The exterior source point produces straight chords with angle arcsin(sin v/a).
Positive distance of the source point from the disk makes the coordinates regular. -/
theorem regular_of_translated {a s : ℝ} (ha : 1<a) (hs : 0<s) (d : Plane)
    (contained : MapsTo (fun x => diskMap a 0 s x+d) closedDisk closedDisk) :
    RegularChordFits s := by
  let θ := sourceAngle a
  let φ : ℝ×ℝ→ℝ := fun z => θ z.1/s^2
  let F : Plane→Plane := fun x => diskMap a 0 s x+d
  have sm : ContDiff ℝ 2 θ := angle_smooth ha
  have sm1 : ContDiff ℝ 1 θ := sm.of_le (by norm_num)
  refine ⟨θ,φ,F,by simp [θ,sourceAngle],by simp [φ,θ,sourceAngle],sm,?_,chart_regular ha,?_,?_,contained⟩
  · exact (sm1.comp contDiff_fst).div_const _
  · intro v hv r hr
    have mem := chord_mem_disk (θ:=θ) hr.le
    have hx := disk_subset_domain ha mem
    have sf := ((diskMap_smooth a 0 s).contDiffAt ((domain_open a).mem_nhds hx)).of_le
      (show (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))
    exact sf.add contDiffAt_const
  · intro v hv r hr
    obtain ⟨D,hD,ht,hn⟩ := polar_chart_frame (c:=0) ha hs v r hr.1
    exact ⟨D,hD.add_const d,ht,hn⟩

theorem regular_requires_height {s : ℝ} (hs : 0<s) (h1 : s<1) (fits : RegularChordFits s) :
    PolarCutoff.height s < 1 := by
  obtain ⟨θ,φ,F,h0,p0,smθ,smφ,reg,smF,hF,map⟩ := fits
  by_contra! h
  exact no_contained_regular_at_height hs h1 h h0 p0 smθ smφ reg smF hF map
end OMA.PolarCutoff


namespace OMA.PolarCutoff
open Real Set S_mse_3531282 DiskConstruction

/-- A global form of the polar height criterion for every nonisometric scale. -/
theorem global_iff_height {s : ℝ} (hs : 0<s) (h1 : s<1) : PolarFits s ↔ height s<1 := by
  refine ⟨necessary hs h1, fun h => ?_⟩
  by_cases low : s≤56067/100000
  · exact fits_below hs low
  by_cases mid : s≤561/1000
  · exact (fits_iff_height (by linarith) mid).mpr h
  obtain ⟨t,ht,hw,hh⟩ := ChordBridge.strict_sample_height (by linarith : 56068/100000 ≤ s) h1
  exact False.elim ((not_lt_of_ge ((first_halfwave hs ht.1 ht.2 hw).trans h.le)) hh)

/-- Arbitrary normalized smooth regular straight-chord fields and translated polar
fields have exactly the same admissible scales. -/
theorem regular_iff_polar {s : ℝ} (hs : 0<s) (h1 : s<1) : RegularChordFits s ↔ PolarFits s := by
  refine ⟨fun h => (global_iff_height hs h1).mpr (regular_requires_height hs h1 h),?_⟩
  rintro ⟨a,ha,d,hd⟩
  exact regular_of_translated ha hs d hd

/-- The polar threshold classifies the entire normalized smooth regular chord class,
including exclusion at the threshold. Unrestricted maps exist at every smaller scale. -/
theorem regular_threshold :
    ∃! v : ℝ, (56067/100000 < v ∧ v < 56068/100000 ∧ height v=1) ∧
      (∀ s : ℝ, 0<s → s<1 → (RegularChordFits s ↔ s<v)) ∧
      (∀ s S : ℝ, 0<s → s<v → s*S=1 → R_mse_3531282_R2.Admits s S) := by
  obtain ⟨v,hv,un⟩ := unique_threshold
  refine ⟨v,⟨hv.1,fun s hs h1 => (regular_iff_polar hs h1).trans (hv.2 s hs h1),?_⟩,?_⟩
  · intro s S hs sv hp
    by_cases small : s≤56067/100000
    · exact R_mse_3531282_R2.up_to_56067 hs hp small
    have mid : s ≤ 561/1000 := by linarith [hv.1.2.1]
    have fits := (hv.2 s hs (by linarith)).mpr sv
    obtain ⟨a,c,ha,hm⟩ := positive_construction (by linarith) mid (necessary hs (by linarith) fits)
    exact R_mse_3531282_R2.from_diskMap ha hs hp hm
  · intro y hy
    apply un y
    exact ⟨hy.1,fun s hs h1 => (regular_iff_polar hs h1).symm.trans (hy.2.1 s hs h1)⟩
end OMA.PolarCutoff

