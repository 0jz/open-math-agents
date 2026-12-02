import OMAStatements.S_arxiv_2512_21154

open Set Filter MeasureTheory OMA.S_arxiv_2512_21154
open scoped Topology ENNReal

namespace OMA
abbrev U := ℝ × ℝ × ℝ
abbrev Z := {z : ℤ × ℤ // z ≠ 0}
noncomputable def pt (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]
noncomputable def X (p : Plane) : ℝ := p.ofLp 0
noncomputable def Y (p : Plane) : ℝ := p.ofLp 1
@[simp] lemma x_pt (a b : ℝ) : X (pt a b) = a := rfl
@[simp] lemma y_pt (a b : ℝ) : Y (pt a b) = b := rfl
@[simp] lemma x_add (p q : Plane) : X (p+q) = X p+X q := rfl
@[simp] lemma y_add (p q : Plane) : Y (p+q) = Y p+Y q := rfl
@[simp] lemma x_sub (p q : Plane) : X (p-q) = X p-X q := rfl
@[simp] lemma y_sub (p q : Plane) : Y (p-q) = Y p-Y q := rfl
@[simp] lemma x_smul (a : ℝ) (p : Plane) : X (a • p) = a*X p := rfl
@[simp] lemma y_smul (a : ℝ) (p : Plane) : Y (a • p) = a*Y p := rfl
@[simp] lemma x_zero : X 0 = 0 := rfl
@[simp] lemma y_zero : Y 0 = 0 := rfl
lemma xy_ext {p q : Plane} (hx : X p = X q) (hy : Y p = Y q) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hx
  · exact hy
lemma ip_xy (v p : Plane) : inner ℝ v p = X v * X p + Y v * Y p := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [X, Y, mul_comm]
lemma contX : Continuous X := by fun_prop [X]
lemma contY : Continuous Y := by fun_prop [Y]
noncomputable def vert : Fin 3 → Plane := ![pt 0 0, pt 1 0, pt 0 1]
def tri : Set Plane := convexHull ℝ (range vert)
def strictTri : Set Plane := {p | 0 < X p ∧ 0 < Y p ∧ X p + Y p < 1}
lemma vert_mem (i : Fin 3) : vert i ∈ tri := subset_convexHull ℝ _ (mem_range_self i)
lemma tri_cvx : Convex ℝ tri := convex_convexHull _ _
lemma tri_compact : IsCompact tri := (finite_range vert).isCompact_convexHull ℝ
lemma tri_iff (p : Plane) : p ∈ tri ↔ 0 ≤ X p ∧ 0 ≤ Y p ∧ X p + Y p ≤ 1 := by
  let D : Set Plane := {q | 0 ≤ X q ∧ 0 ≤ Y q ∧ X q + Y q ≤ 1}
  have hc : Convex ℝ D := by
    intro q hq r hr a b ha hb hab
    change 0 ≤ X q ∧ 0 ≤ Y q ∧ X q + Y q ≤ 1 at hq
    change 0 ≤ X r ∧ 0 ≤ Y r ∧ X r + Y r ≤ 1 at hr
    change 0 ≤ X (a • q + b • r) ∧ 0 ≤ Y (a • q + b • r) ∧ X (a • q + b • r) + Y (a • q + b • r) ≤ 1
    simp only [x_add, y_add, x_smul, y_smul]
    exact ⟨add_nonneg (mul_nonneg ha hq.1) (mul_nonneg hb hr.1), add_nonneg (mul_nonneg ha hq.2.1) (mul_nonneg hb hr.2.1), by nlinarith [mul_nonneg ha (sub_nonneg.mpr hq.2.2), mul_nonneg hb (sub_nonneg.mpr hr.2.2)]⟩
  constructor
  · intro hp
    exact convexHull_min (s := range vert) (t := D) (by rintro _ ⟨i,rfl⟩; fin_cases i <;> norm_num [D, vert]) hc hp
  · rintro ⟨hx, hy, hs⟩
    let w : Fin 3 → ℝ := ![1-X p-Y p, X p, Y p]
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i hi
      fin_cases i <;> simp [w] <;> linarith
    have hsum : ∑ i, w i = 1 := by simp [Fin.sum_univ_three, w]; ring
    have h := tri_cvx.sum_mem hw hsum (fun i _ => vert_mem i)
    convert h using 1
    apply xy_ext <;> simp [Fin.sum_univ_three, vert, w]
lemma strict_open : IsOpen strictTri := (isOpen_lt continuous_const contX).inter
  ((isOpen_lt continuous_const contY).inter (isOpen_lt (contX.add contY) continuous_const))
lemma strict_sub : strictTri ⊆ tri := by
  intro p hp
  exact (tri_iff p).mpr ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
lemma tri_int : (interior tri).Nonempty := ⟨pt (1/3) (1/3), interior_maximal strict_sub strict_open (by norm_num [strictTri])⟩
lemma support_vert (v : Plane) : ∃ i : Fin 3, sInf ((fun q : Plane => inner ℝ v q) '' tri) = inner ℝ v (vert i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun j => inner ℝ v (vert j)) Finset.univ_nonempty
  have hb : ∀ q ∈ tri, inner ℝ v (vert i) ≤ inner ℝ v q := by
    apply convexHull_min (s := range vert) (t := {q | inner ℝ v (vert i) ≤ inner ℝ v q})
    · rintro _ ⟨j,rfl⟩
      exact hi j (Finset.mem_univ j)
    · exact convex_halfSpace_ge (innerSL ℝ v).toLinearMap.isLinear _
  refine ⟨i, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨_, by rintro _ ⟨q,hq,rfl⟩; exact hb q hq⟩ ⟨vert i,vert_mem i,rfl⟩
  · exact le_csInf ⟨_, ⟨vert i,vert_mem i,rfl⟩⟩ (by rintro _ ⟨q,hq,rfl⟩; exact hb q hq)
lemma support_le (v : Plane) {q : Plane} (hq : q ∈ tri) :
    sInf ((fun q : Plane => inner ℝ v q) '' tri) ≤ inner ℝ v q :=
  csInf_le ((tri_compact.image (innerSL ℝ v).continuous).bddBelow) ⟨q,hq,rfl⟩

noncomputable def vR (u : U) (j k : ℝ) : Plane :=
  let r := Real.sqrt u.2.2
  let a := (j + u.2.1 * k) / r
  let b := r * k
  pt (Real.cos u.1 * a - Real.sin u.1 * b) (Real.sin u.1 * a + Real.cos u.1 * b)
lemma cov_vR (u : U) (z : Z) : latticeCovector u z = vR u z.val.1 z.val.2 := rfl
noncomputable def Lr (u : U) : Plane →ₗ[ℝ] Plane where
  toFun p := vR u (X p) (Y p)
  map_add' p q := by apply xy_ext <;> simp [vR, division_def] <;> ring
  map_smul' a p := by apply xy_ext <;> simp [vR, division_def] <;> ring
lemma Lr_inj (u : U) (hu : 0 < u.2.2) : Function.Injective (Lr u) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro p hp
  have hs : Real.sqrt u.2.2 ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hx := congrArg X hp
  have hy := congrArg Y hp
  change X (vR u (X p) (Y p)) = 0 at hx
  change Y (vR u (X p) (Y p)) = 0 at hy
  simp only [vR, x_pt, y_pt] at hx hy
  have hY : Y p = 0 := by
    apply (mul_eq_zero.mp (show Real.sqrt u.2.2 * Y p = 0 by
      linear_combination Real.cos u.1 * hy - Real.sin u.1 * hx -
        (Real.sqrt u.2.2 * Y p) * (Real.sin_sq_add_cos_sq u.1))).resolve_left hs
  have hX' : (X p + u.2.1 * Y p) / Real.sqrt u.2.2 = 0 := by
    linear_combination Real.cos u.1 * hx + Real.sin u.1 * hy -
      ((X p + u.2.1 * Y p) / Real.sqrt u.2.2) * (Real.sin_sq_add_cos_sq u.1)
  exact xy_ext (by simpa [hY, hs] using hX') hY
noncomputable def Le (u : U) (hu : 0 < u.2.2) : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofBijective (Lr u) ⟨Lr_inj u hu, LinearMap.injective_iff_surjective.mp (Lr_inj u hu)⟩
lemma Le_apply (u : U) (hu : 0 < u.2.2) (a b : ℝ) : Le u hu (pt a b) = vR u a b := rfl
lemma cov_finite (u : U) (hu : 0 < u.2.2) (R : ℝ) :
    {z : Z | ‖latticeCovector u z‖ ≤ R}.Finite := by
  let L := (Le u hu).symm.toContinuousLinearMap
  obtain ⟨m,hm⟩ := exists_int_gt (‖L‖ * R)
  have hfin : ((Icc (-m) m : Set ℤ) ×ˢ (Icc (-m) m : Set ℤ)).Finite := (finite_Icc _ _).prod (finite_Icc _ _)
  apply (hfin.preimage Subtype.val_injective.injOn).subset
  intro z hz
  have hL : L (latticeCovector u z) = pt z.val.1 z.val.2 := by
    change (Le u hu).symm (latticeCovector u z) = _
    rw [cov_vR, ← Le_apply u hu, LinearEquiv.symm_apply_apply]
  have h := (L.le_opNorm (latticeCovector u z)).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg L))
  rw [hL] at h
  have hx := (PiLp.norm_apply_le (pt z.val.1 z.val.2) 0).trans (h.trans hm.le)
  have hy := (PiLp.norm_apply_le (pt z.val.1 z.val.2) 1).trans (h.trans hm.le)
  change ‖(z.val.1 : ℝ)‖ ≤ (m : ℝ) at hx
  change ‖(z.val.2 : ℝ)‖ ≤ (m : ℝ) at hy
  simp only [Real.norm_eq_abs, abs_le] at hx hy
  change (-m ≤ z.val.1 ∧ z.val.1 ≤ m) ∧ (-m ≤ z.val.2 ∧ z.val.2 ≤ m)
  exact ⟨⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩, ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩⟩

noncomputable def g (u : U) (z : Z) (p : Plane) : ℝ :=
  inner ℝ (latticeCovector u z) p - sInf ((fun q : Plane => inner ℝ (latticeCovector u z) q) '' tri)
noncomputable abbrev F := tropicalDistance tri
noncomputable abbrev A := equiAffineDistance tri 1
def z0 : Z := ⟨(1,0), by decide⟩
instance : Nonempty Z := ⟨z0⟩
lemma g_nonneg {p : Plane} (hp : p ∈ tri) (u : U) (z : Z) : 0 ≤ g u z p :=
  sub_nonneg.mpr (support_le _ hp)
lemma g_bd {p : Plane} (hp : p ∈ tri) (u : U) : BddBelow (range (fun z : Z => g u z p)) :=
  ⟨0, by rintro _ ⟨z,rfl⟩; exact g_nonneg hp u z⟩
lemma F_le {p : Plane} (hp : p ∈ tri) (u : U) (z : Z) : F u p ≤ g u z p := ciInf_le (g_bd hp u) z
lemma F_nonneg {p : Plane} (hp : p ∈ tri) (u : U) : 0 ≤ F u p := le_ciInf (g_nonneg hp u)
lemma g_form (u : U) (z : Z) : ∃ i : Fin 3, ∀ p, g u z p = inner ℝ (latticeCovector u z) (p - vert i) := by
  obtain ⟨i,hi⟩ := support_vert (latticeCovector u z)
  exact ⟨i, fun p => by rw [g, hi, inner_sub_right]⟩
lemma g_meas (z : Z) (p : Plane) : Measurable (fun u => g u z p) := by
  have h : ∀ i : Fin 3, Measurable (fun u => inner ℝ (latticeCovector u z) (p - vert i)) := by
    intro i
    simp only [cov_vR, ip_xy, vR, x_pt, y_pt]
    fun_prop
  have hf : (fun u => g u z p) = fun u => ⨆ i : Fin 3, inner ℝ (latticeCovector u z) (p - vert i) := by
    funext u
    obtain ⟨i,hi⟩ := g_form u z
    rw [hi]
    apply le_antisymm
    · exact le_ciSup ((finite_range (fun j : Fin 3 => inner ℝ (latticeCovector u z) (p - vert j))).bddAbove) i
    · apply ciSup_le
      intro j
      rw [← hi, g, inner_sub_right]
      exact sub_le_sub_left (support_le _ (vert_mem j)) _
  rw [hf]
  exact Measurable.iSup h
lemma F_meas (p : Plane) : Measurable (fun u => F u p) := Measurable.iInf (fun z : Z => g_meas z p)
lemma F_concave (u : U) : ConcaveOn ℝ tri (F u) := by
  refine ⟨tri_cvx, ?_⟩
  intro p hp q hq a b ha hb hab
  change a * F u p + b * F u q ≤ ⨅ z : Z, g u z (a • p + b • q)
  apply le_ciInf
  intro z
  have h1 := mul_le_mul_of_nonneg_left (F_le hp u z) ha
  have h2 := mul_le_mul_of_nonneg_left (F_le hq u z) hb
  simp only [g, inner_add_right, inner_smul_right] at h1 h2 ⊢
  nlinarith [congrArg (fun a => a * sInf ((fun q : Plane => inner ℝ (latticeCovector u z) q) '' tri)) hab]

noncomputable def d (u : U) := 3 / (Real.pi ^ 2 * u.2.2 ^ 2)
noncomputable def mu : Measure U := volume.restrict latticeRegion
lemma reg_meas : MeasurableSet latticeRegion := by
  have hθ : Measurable (fun u : U => u.1) := measurable_fst
  have hx : Measurable (fun u : U => u.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun u : U => u.2.2) := measurable_snd.comp measurable_snd
  exact (measurableSet_le measurable_const hθ).inter ((measurableSet_lt hθ measurable_const).inter
    ((measurableSet_le hx.abs measurable_const).inter ((measurableSet_lt measurable_const hy).inter
      (measurableSet_le measurable_const ((hx.pow_const 2).add (hy.pow_const 2))))))
lemma reg_y {u : U} (hu : u ∈ latticeRegion) : (1 / 2 : ℝ) < u.2.2 := by
  rcases hu with ⟨-, -, hx, hy, hsum⟩
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  by_contra! hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ u.2.1 + 1/2 by linarith), mul_nonneg hy.le (sub_nonneg.mpr hh)]
lemma d_meas : Measurable d := by unfold d; fun_prop
lemma d_nn (u : U) : 0 ≤ d u := by unfold d; positivity
lemma d_int : Integrable d mu := by
  let T : Set ℝ := Icc 0 Real.pi
  let R : Set ℝ := Icc (-(1/2)) (1/2)
  let S : Set ℝ := Ioi (1/2)
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict T) := ⟨by simp [T]⟩
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict R) := ⟨by simp [R]⟩
  have hS : Integrable (fun y : ℝ => 3 / (Real.pi ^ 2 * y ^ 2)) ((volume : Measure ℝ).restrict S) := by
    have h := (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1/2) (by norm_num) (by norm_num)).const_mul (3 / Real.pi ^ 2)
    convert h using 1
    funext y
    simp only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [mu]
  apply Integrable.mono_measure (ν := (volume : Measure U).restrict (T ×ˢ (R ×ˢ S)))
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict]
    exact (hS.comp_snd ((volume : Measure ℝ).restrict R)).comp_snd ((volume : Measure ℝ).restrict T)
  · apply Measure.restrict_mono
    · intro u hu
      exact ⟨⟨hu.1,hu.2.1.le⟩, abs_le.mp hu.2.2.1, reg_y hu⟩
    · exact le_rfl
lemma g_upper {u : U} (hu : u ∈ latticeRegion) {p : Plane} (hp : p ∈ tri) : g u z0 p ≤ 4 := by
  obtain ⟨i,hi⟩ := g_form u z0
  obtain ⟨hx,hy,hs⟩ := (tri_iff p).mp hp
  obtain ⟨hx',hy',hs'⟩ := (tri_iff (vert i)).mp (vert_mem i)
  have ha : |X (p - vert i)| ≤ 1 := abs_le.mpr (by simp only [x_sub]; constructor <;> linarith)
  have hb : |Y (p - vert i)| ≤ 1 := abs_le.mpr (by simp only [y_sub]; constructor <;> linarith)
  have hrt : (1/2 : ℝ) < Real.sqrt u.2.2 := by
    by_contra! h
    nlinarith [Real.sq_sqrt hu.2.2.2.1.le, Real.sqrt_nonneg u.2.2, reg_y hu,
      mul_nonneg (sub_nonneg.mpr h) (Real.sqrt_nonneg u.2.2)]
  have hr : (Real.sqrt u.2.2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by positivity) (by linarith)]
    norm_num
    linarith
  rw [hi, ip_xy, cov_vR]
  simp only [z0, Int.cast_one, Int.cast_zero, vR, mul_zero, add_zero, sub_zero, one_div, x_pt, y_pt]
  have hC : |Real.cos u.1 * (Real.sqrt u.2.2)⁻¹| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _ |> inv_nonneg.mpr)]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)).trans (by simpa using hr)
  have hS : |Real.sin u.1 * (Real.sqrt u.2.2)⁻¹| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _ |> inv_nonneg.mpr)]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans (by simpa using hr)
  have h1 := mul_le_mul hC ha (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have h2 := mul_le_mul hS hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  rw [← abs_mul] at h1 h2
  grw [le_abs_self (_ * X (p-vert i)), le_abs_self (_ * Y (p-vert i)), h1, h2]
  norm_num
noncomputable def G (u : U) (p : Plane) := d u * F u p
lemma A_eq (p : Plane) : A p = ∫ u, G u p ∂mu := by
  simp [A, equiAffineDistance, G, d, mu]
lemma G_int {p : Plane} (hp : p ∈ tri) : Integrable (fun u => G u p) mu := by
  apply ((d_int.const_mul 4).mono' ((d_meas.mul (F_meas p)).aestronglyMeasurable))
  filter_upwards [ae_restrict_mem reg_meas] with u hu
  change ‖d u * F u p‖ ≤ 4 * d u
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (d_nn u) (F_nonneg hp u)), mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left ((F_le hp u z0).trans (g_upper hu hp)) (d_nn u)
lemma G_concave (u : U) : ConcaveOn ℝ tri (G u) := by
  refine ⟨tri_cvx, ?_⟩
  intro p hp q hq a b ha hb hab
  have h := mul_le_mul_of_nonneg_left ((F_concave u).2 hp hq ha hb hab) (d_nn u)
  simpa only [G, smul_eq_mul, mul_add, mul_left_comm (d u)] using h
lemma G_nn {p : Plane} (hp : p ∈ tri) (u : U) : 0 ≤ G u p := mul_nonneg (d_nn u) (F_nonneg hp u)
lemma A_nn {p : Plane} (hp : p ∈ tri) : 0 ≤ A p := by
  rw [A_eq]
  exact integral_nonneg (G_nn hp)

lemma approx_ray (a b ε : ℝ) (hv : a ≠ 0 ∨ b ≠ 0) (hε : 0 < ε) :
    ∃ (z : ℤ × ℤ), z ≠ 0 ∧ ∃ (k δ : ℝ), 0 < k ∧ |δ| < ε ∧
       (z.1 : ℝ) = k * a + δ ∧ (z.2 : ℝ) = k * b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (ε⁻¹)
  have hn0 : 0 < n := by exact_mod_cast (show 0 < (n : ℝ) from (inv_pos.mpr hε).trans hn)
  have hbnd : 1 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hh := mul_lt_mul_of_pos_left hn hε
    rw [mul_inv_cancel₀ hε.ne'] at hh
    nlinarith
  by_cases h : b = 0
  · rcases hv with ha | hb
    · let j : ℤ := if 0 < a then 1 else -1
      have hj : (j : ℝ) / a > 0 := by
        dsimp [j]
        split_ifs with hpos
        · positivity
        · exact div_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (not_lt.mp hpos) ha)
      refine ⟨(j,0), ?_, (j : ℝ) / a, 0, hj, by simpa, ?_, by simp [h]⟩
      · intro he
        have hz : j = 0 := congrArg Prod.fst he
        simp [hz] at hj
      · simp [ha]
    · exact (hb h).elim
  · obtain ⟨j,k,hk, -, hδ⟩ := Real.exists_int_int_abs_mul_sub_le (a / b) hn0
    let σ : ℤ := if 0 < b then 1 else -1
    have hσ : |(σ : ℝ)| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hkpos : 0 < (σ : ℝ) * k / b := by
      dsimp [σ]
      split_ifs with hh
      · positivity
      · exact div_pos_of_neg_of_neg (by push_cast; linarith) (lt_of_le_of_ne (not_lt.mp hh) h)
    refine ⟨(σ*j,σ*k), ?_, (σ : ℝ)*k/b, (σ : ℝ)*((j : ℝ)-k*(a/b)), hkpos, ?_, ?_,?_⟩
    · intro he
      have he' : σ * k = 0 := congrArg Prod.snd he
      have he'' : (σ : ℝ) * k = 0 := by exact_mod_cast he'
      simp [he''] at hkpos
    · rw [abs_mul, hσ, one_mul, abs_sub_comm]
      exact hδ.trans_lt hbnd
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp

lemma normal_of_edge {p : Plane} (hp : p ∈ tri) (hn : p ∉ strictTri) :
    ∃ w : Plane, w ≠ 0 ∧ ∀ q ∈ tri, inner ℝ w (p-q) ≤ 0 := by
  obtain ⟨hx,hy,hs⟩ := (tri_iff p).mp hp
  by_cases he : X p = 0
  · refine ⟨pt 1 0, by intro h; have h' := congrArg X h; norm_num at h', ?_⟩
    intro q hq
    simpa [ip_xy, he] using (neg_nonpos.mpr ((tri_iff q).mp hq).1)
  by_cases he' : Y p = 0
  · refine ⟨pt 0 1, by intro h; have h' := congrArg Y h; norm_num at h', ?_⟩
    intro q hq
    simpa [ip_xy, he'] using (neg_nonpos.mpr ((tri_iff q).mp hq).2.1)
  have he'' : X p + Y p = 1 := le_antisymm hs (le_of_not_gt (fun h => hn ⟨lt_of_le_of_ne hx (Ne.symm he), lt_of_le_of_ne hy (Ne.symm he'), h⟩))
  refine ⟨pt (-1) (-1), by intro h; have h' := congrArg X h; norm_num at h', ?_⟩
  intro q hq
  simp only [ip_xy, x_pt, y_pt, x_sub, y_sub]
  linarith [((tri_iff q).mp hq).2.2]

lemma F_boundary {p : Plane} (hp : p ∈ tri) (hn : p ∉ strictTri) {u : U} (hu : u ∈ latticeRegion) : F u p = 0 := by
  obtain ⟨w,hw,hw'⟩ := normal_of_edge hp hn
  let L := Le u hu.2.2.2.1
  let r := L.symm w
  have hr : X r ≠ 0 ∨ Y r ≠ 0 := by
    by_contra! hh
    exact hw (L.symm.injective (xy_ext hh.1 hh.2 |>.trans (map_zero L.symm).symm))
  apply le_antisymm _ (F_nonneg hp u)
  by_contra! hF
  let K := ‖vR u 1 0‖ * Metric.diam tri + 1
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨z,hz,k,δ,hk,hδ,hx,hy⟩ := approx_ray (X r) (Y r) (F u p / K) hr (div_pos hF hK)
  let zz : Z := ⟨z,hz⟩
  have hv : latticeCovector u zz = k • w + δ • vR u 1 0 := by
    have hpt : pt (z.1 : ℝ) (z.2 : ℝ) = k • r + δ • pt 1 0 := by
      apply xy_ext
      · simp [hx]
      · simp [hy]
    change L (pt (z.1 : ℝ) (z.2 : ℝ)) = _
    rw [hpt, map_add, map_smul, map_smul]
    simp only [r, LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨i,hi⟩ := g_form u zz
  have hle := F_le hp u zz
  rw [hi, hv, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hle
  have h1 := mul_nonpos_of_nonneg_of_nonpos hk.le (hw' (vert i) (vert_mem i))
  have hdiam : ‖p - vert i‖ ≤ Metric.diam tri := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem tri_compact.isBounded hp (vert_mem i)
  have h2 : δ * inner ℝ (vR u 1 0) (p - vert i) ≤ |δ| * K := calc
    _ ≤ |δ * inner ℝ (vR u 1 0) (p - vert i)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hdiam (norm_nonneg _)).trans (by dsimp [K]; linarith))
  linarith [(lt_div_iff₀ hK).mp hδ]
lemma A_strict {p : Plane} (hp : p ∈ tri) (hm : IsMaxOn A tri p)
    (hun : ∀ q ∈ tri, A q = A p → q = p) : p ∈ strictTri := by
  by_contra hn
  have hzero : A p = 0 := by
    rw [A_eq]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem reg_meas] with u hu
    simp [G, F_boundary hp hn hu]
  have hAll (i : Fin 3) : vert i = p := by
    apply hun _ (vert_mem i)
    refine le_antisymm (hm (vert_mem i)) ?_
    rw [hzero]
    exact A_nn (vert_mem i)
  have he := congrArg X ((hAll 0).trans (hAll 1).symm)
  norm_num [vert] at he

lemma linear_trig_ae (a b : ℝ) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, a * Real.cos t + b * Real.sin t ≠ 0 := by
  rw [ae_iff]
  simp only [not_ne_iff]
  let S := {t : ℝ | a * Real.cos t + b * Real.sin t = 0}
  change volume S = 0
  by_cases hs : S.Nonempty
  · obtain ⟨t₀, h₀⟩ := hs
    apply Set.Countable.measure_zero
    refine (countable_range (fun k : ℤ => t₀ + (k : ℝ) * Real.pi)).mono ?_
    intro t ht
    change a * Real.cos t + b * Real.sin t = 0 at ht
    change a * Real.cos t₀ + b * Real.sin t₀ = 0 at h₀
    have hh : Real.sin (t-t₀) = 0 := by
      rw [Real.sin_sub]
      rcases hn with ha | hb
      · apply (mul_left_cancel₀ ha : a * _ = a * _ → _)
        linear_combination Real.sin t * h₀ - Real.sin t₀ * ht
      · apply (mul_left_cancel₀ hb : b * _ = b * _ → _)
        linear_combination Real.cos t₀ * ht - Real.cos t * h₀
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hh
    exact ⟨k, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, measure_empty]
lemma affine_null (a b c : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (h : ∀ᵐ t : ℝ ∂volume, b t ≠ 0 ∨ (a t ≠ 0 ∧ c t = 0)) :
    (volume : Measure U) {u | a u.1 + u.2.1 * b u.1 + u.2.2 * c u.1 = 0} = 0 := by
  have hm : MeasurableSet {u : U | a u.1 + u.2.1 * b u.1 + u.2.2 * c u.1 = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  apply lintegral_eq_zero_iff' _ |>.mpr
  · filter_upwards [h] with t ht
    have hm2 : MeasurableSet {v : ℝ × ℝ | a t + v.1 * b t + v.2 * c t = 0} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    change volume {v : ℝ × ℝ | a t + v.1 * b t + v.2 * c t = 0} = 0
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm2]
    apply lintegral_eq_zero_iff' _ |>.mpr
    · exact ae_of_all _ fun y => by
        change volume {x : ℝ | a t + x * b t + y * c t = 0} = 0
        by_cases hb₀ : b t = 0
        · rcases ht with hd | ⟨hd,hc₀⟩
          · exact (hd hb₀).elim
          · simp [hb₀, hc₀, hd]
        · apply Set.Countable.measure_zero
          refine (countable_singleton (-(a t + y * c t) / b t)).mono ?_
          intro x hx
          change a t + x * b t + y * c t = 0 at hx
          exact (eq_div_iff hb₀).mpr (by linarith)
    · exact (measurable_measure_prodMk_right hm2).aemeasurable
  · exact (measurable_measure_prodMk_left hm).aemeasurable
lemma vert_coeff {p : Plane} (hp : p ∈ strictTri) (i j : Fin 3) (a b : ℝ)
    (h : a • (p - vert i) - b • (p - vert j) = 0) : a = b := by
  rcases hp with ⟨hX,hY,hS⟩
  have hx := congrArg X h
  have hy := congrArg Y h
  simp only [x_sub, x_smul, x_zero, y_sub, y_smul, y_zero] at hx hy
  by_cases he : i = j
  · subst j
    have hd : X (p-vert i) ≠ 0 := by
      fin_cases i <;> simp [vert] <;> linarith
    exact (mul_right_cancel₀ hd) (sub_eq_zero.mp hx)
  · let D := (X p - X (vert i)) * (Y p - Y (vert j)) - (Y p - Y (vert i)) * (X p - X (vert j))
    have hD : D ≠ 0 := by
      dsimp [D]
      fin_cases i <;> fin_cases j <;> first | exact (he rfl).elim | (simp [vert]; intro hz; nlinarith)
    have ha : a = 0 := (mul_eq_zero.mp (show a * D = 0 by
      dsimp [D]; linear_combination (Y p - Y (vert j)) * hx - (X p - X (vert j)) * hy)).resolve_right hD
    have hb : b = 0 := (mul_eq_zero.mp (show b * D = 0 by
      dsimp [D]; linear_combination (Y p - Y (vert i)) * hx - (X p - X (vert i)) * hy)).resolve_right hD
    exact ha.trans hb.symm
lemma tie_null {p : Plane} (hp : p ∈ strictTri) (i j : Fin 3) (m n : Z) (hne : m ≠ n) :
    ∀ᵐ u : U ∂mu, inner ℝ (latticeCovector u m) (p-vert i) ≠ inner ℝ (latticeCovector u n) (p-vert j) := by
  let a : Plane := (m.val.1 : ℝ) • (p-vert i) - (n.val.1 : ℝ) • (p-vert j)
  let b : Plane := (m.val.2 : ℝ) • (p-vert i) - (n.val.2 : ℝ) • (p-vert j)
  let aa := fun t => X a * Real.cos t + Y a * Real.sin t
  let bb := fun t => X b * Real.cos t + Y b * Real.sin t
  let cc := fun t => -(X b) * Real.sin t + Y b * Real.cos t
  have hnz : ∀ v : Plane, v ≠ 0 → X v ≠ 0 ∨ Y v ≠ 0 := by
    intro v hv
    by_contra! h
    exact hv (xy_ext h.1 h.2)
  have he : ∀ᵐ t : ℝ ∂volume, bb t ≠ 0 ∨ aa t ≠ 0 ∧ cc t = 0 := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by
        intro ha
        have H₁ := vert_coeff hp i j (m.val.1 : ℝ) n.val.1 ha
        have H₂ := vert_coeff hp i j (m.val.2 : ℝ) n.val.2 hb
        exact hne (Subtype.ext (Prod.ext (by exact_mod_cast H₁) (by exact_mod_cast H₂)))
      filter_upwards [linear_trig_ae _ _ (hnz a ha)] with t ht
      exact Or.inr ⟨ht, by simp [cc,hb]⟩
    · exact (linear_trig_ae _ _ (hnz b hb)).mono fun t ht => Or.inl ht
  have hh : ∀ᵐ u : U ∂volume, aa u.1 + u.2.1 * bb u.1 + u.2.2 * cc u.1 ≠ 0 := by
    rw [ae_iff]
    simp only [not_ne_iff]
    exact affine_null aa bb cc (by dsimp [aa]; fun_prop) (by dsimp [bb]; fun_prop) (by dsimp [cc]; fun_prop) he
  have hm := ae_mono (Measure.restrict_le_self (μ := (volume : Measure U)) (s := latticeRegion)) hh
  filter_upwards [hm, ae_restrict_mem reg_meas] with u hu hreg
  intro h
  apply hu
  have hy : 0 < u.2.2 := hreg.2.2.2.1
  have hr := (Real.sqrt_pos.mpr hy).ne'
  have hs := Real.sq_sqrt hy.le
  simp only [cov_vR, vR, ip_xy, x_pt, y_pt, x_sub, y_sub] at h
  dsimp [aa, bb, cc, a, b]
  try simp only [x_sub, y_sub, x_smul, y_smul]
  field_simp [hr] at h
  linear_combination h + (-(Real.sin u.1) * ((m.val.2 : ℝ) * (X p - X (vert i)) - (n.val.2 : ℝ) * (X p - X (vert j))) + Real.cos u.1 * ((m.val.2 : ℝ) * (Y p - Y (vert i)) - (n.val.2 : ℝ) * (Y p - Y (vert j)))) * (-hs)
lemma g_separated {p : Plane} (hp : p ∈ strictTri) : ∀ᵐ u ∂mu, ∀ m n : Z, m ≠ n → g u m p ≠ g u n p := by
  rw [ae_all_iff]
  intro m
  rw [ae_all_iff]
  intro n
  by_cases h : m = n
  · exact ae_of_all _ (fun _ h' => (h' h).elim)
  · have h' : ∀ᵐ u ∂mu, ∀ i j : Fin 3, inner ℝ (latticeCovector u m) (p-vert i) ≠ inner ℝ (latticeCovector u n) (p-vert j) := by
      simp_rw [ae_all_iff]
      exact fun i j => tie_null hp i j m n h
    filter_upwards [h'] with u hu _
    obtain ⟨i,hi⟩ := g_form u m
    obtain ⟨j,hj⟩ := g_form u n
    rw [hi, hj]
    exact hu i j

lemma g_lower {q : Plane} {r : ℝ} (hr : 0 < r) (hq : Metric.closedBall q r ⊆ tri) (u : U) (z : Z) :
    r * ‖latticeCovector u z‖ ≤ g u z q := by
  let v := latticeCovector u z
  have hqt : q ∈ tri := hq (Metric.mem_closedBall_self hr.le)
  by_cases hv : v = 0
  · change r * ‖v‖ ≤ g u z q
    simpa [hv] using g_nonneg hqt u z
  · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let a := r / ‖v‖
    have ha : 0 < a := div_pos hr hvp
    have hmul : a * ‖v‖ = r := div_mul_cancel₀ _ hvp.ne'
    have hmem : q - a • v ∈ tri := by
      apply hq
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hmul]
    have hh := support_le v hmem
    rw [inner_sub_right, real_inner_smul_self_right, ← mul_assoc, hmul] at hh
    change r * ‖v‖ ≤ inner ℝ v q - sInf ((fun q : Plane => inner ℝ v q) '' tri)
    linarith
lemma F_loc {p : Plane} (hp : p ∈ strictTri) {u : U} (hu : u ∈ latticeRegion)
    (hn : ∀ m n : Z, m ≠ n → g u m p ≠ g u n p) : ∃ z, (F u) =ᶠ[𝓝 p] g u z := by
  classical
  obtain ⟨R,hR,hb⟩ := Metric.isOpen_iff.mp strict_open p hp
  let r := R/3
  have hr : 0 < r := by dsimp [r]; positivity
  let S := {z : Z | ‖latticeCovector u z‖ ≤ 4/r}
  let s := (cov_finite u hu.2.2.2.1 (4/r)).toFinset
  have hs : ∀ z : Z, z ∈ s ↔ z ∈ S := fun z => Set.Finite.mem_toFinset _
  have hnbr : ∀ᶠ q : Plane in 𝓝 p, dist q p < r := Metric.ball_mem_nhds p hr
  have hball (q : Plane) (hq : dist q p < r) : Metric.closedBall q r ⊆ tri := by
    intro x hx
    apply strict_sub (hb _)
    change dist x p < R
    have hx' := Metric.mem_closedBall.mp hx
    dsimp [r] at hq hx'
    linarith [dist_triangle x q p]
  have hout (q : Plane) (hq : dist q p < r) (z : Z) (hz : z ∉ s) : 4 < g u z q := by
    have hz' : 4/r < ‖latticeCovector u z‖ := lt_of_not_ge (fun he => hz ((hs z).mpr he))
    exact ((div_lt_iff₀ hr).mp hz').trans_le (by simpa [mul_comm] using g_lower hr (hball q hq) u z)
  have hz0 : z0 ∈ s := by
    by_contra hz
    exact (not_lt_of_ge (g_upper hu (strict_sub hp))) (hout p (by simpa using hr) z0 hz)
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image s (fun z => g u z p) ⟨z0,hz0⟩
  have hcont (z : Z) : Continuous (g u z) := (innerSL ℝ (latticeCovector u z)).continuous.sub continuous_const
  have hnear : ∀ᶠ q in 𝓝 p, ∀ j ∈ s, g u z q ≤ g u j q := by
    apply (Filter.eventually_all_finset s).mpr
    intro j hj
    by_cases he : z = j
    · subst j
      exact Eventually.of_forall fun _ => le_rfl
    · have hev : ∀ᶠ q in 𝓝 p, g u z q < g u j q :=
        (isOpen_lt (hcont z) (hcont j)).mem_nhds (lt_of_le_of_ne (hmin j hj) (hn z j he))
      exact hev.mono (fun _ h => h.le)
  refine ⟨z, ?_⟩
  filter_upwards [hnbr,hnear] with q hq hnear
  have hqt : q ∈ tri := hball q hq (Metric.mem_closedBall_self hr.le)
  apply le_antisymm (F_le hqt u z)
  apply le_ciInf
  intro j
  by_cases hj : j ∈ s
  · exact hnear j hj
  · exact ((hnear z0 hz0).trans (g_upper hu hqt)).trans (hout q hq j hj).le
lemma G_loc {p : Plane} (hp : p ∈ strictTri) :
    ∀ᵐ u ∂mu, ∃ (w : Plane) (a : ℝ), (G u) =ᶠ[𝓝 p] (fun q => inner ℝ w q + a) := by
  filter_upwards [ae_restrict_mem reg_meas,g_separated hp] with u hu hn
  obtain ⟨z,hz⟩ := F_loc hp hu hn
  let v := latticeCovector u z
  refine ⟨d u • v, - (d u * sInf ((fun q : Plane => inner ℝ v q) '' tri)), ?_⟩
  filter_upwards [hz] with q hq
  change d u * F u q = _
  rw [hq, real_inner_smul_left, g]
  dsimp [v]
  ring

lemma avg_flat {μ : Measure U} {Ω : Set Plane} {G : U → Plane → ℝ} {p v : Plane}
    (hc : Convex ℝ Ω) (hp : p ∈ Ω) (hplus : p + v ∈ Ω) (hminus : p - v ∈ Ω)
    (hG : ∀ᵐ u ∂μ, ConcaveOn ℝ Ω (G u) ∧ ∀ q ∈ Ω, 0 ≤ G u q)
    (hI : ∀ q ∈ Ω, Integrable (fun u => G u q) μ)
    (hlocal : ∀ᵐ u ∂μ, ∃ (w : Plane) (a : ℝ), (G u) =ᶠ[𝓝 p] (fun q => inner ℝ w q + a))
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n ∧ s n ≤ 1) (hs0 : Tendsto s atTop (𝓝 0)) :
    let A := fun q => ∫ u, G u q ∂μ
    Tendsto (fun n => (2 * A p - A (p + s n • v) - A (p - s n • v)) / s n) atTop (𝓝 0) := by
  let q₁ := fun n => p + s n • v
  let q₂ := fun n => p - s n • v
  have hq₁ : Tendsto q₁ atTop (𝓝 p) := by
    simpa [q₁] using tendsto_const_nhds.add (hs0.smul (tendsto_const_nhds (x := v)))
  have hq₂ : Tendsto q₂ atTop (𝓝 p) := by
    simpa [q₂] using tendsto_const_nhds.sub (hs0.smul (tendsto_const_nhds (x := v)))
  have h₁ (n) : (1 - s n) • p + s n • (p + v) = q₁ n := by dsimp [q₁]; module
  have h₂ (n) : (1 - s n) • p + s n • (p - v) = q₂ n := by dsimp [q₂]; module
  have h₀ (n) : (1/2 : ℝ) • q₁ n + (1/2 : ℝ) • q₂ n = p := by dsimp [q₁, q₂]; module
  have hmix (n) : 1 - s n + s n = 1 := by ring
  have hmem₁ (n) : q₁ n ∈ Ω := h₁ n ▸ hc hp hplus (sub_nonneg.mpr (hs n).2) (hs n).1.le (hmix n)
  have hmem₂ (n) : q₂ n ∈ Ω := h₂ n ▸ hc hp hminus (sub_nonneg.mpr (hs n).2) (hs n).1.le (hmix n)
  let D := fun n u => (2 * G u p - G u (q₁ n) - G u (q₂ n)) / s n
  have hD (n) : Integrable (D n) μ := ((((hI p hp).const_mul 2).sub (hI _ (hmem₁ n))).sub (hI _ (hmem₂ n))).div_const _
  have hlim : Tendsto (fun n => ∫ u, D n u ∂μ) atTop (𝓝 (∫ _ : U, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun u => 2 * G u p) (fun n => (hD n).aestronglyMeasurable) ((hI p hp).const_mul 2)
    · intro n
      filter_upwards [hG] with u ⟨hco, hnn⟩
      have ha := hco.2 hp hplus (sub_nonneg.mpr (hs n).2) (hs n).1.le (hmix n)
      have hb := hco.2 hp hminus (sub_nonneg.mpr (hs n).2) (hs n).1.le (hmix n)
      have hm := hco.2 (hmem₁ n) (hmem₂ n) (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) + 1/2 = 1)
      rw [h₁] at ha
      rw [h₂] at hb
      rw [h₀] at hm
      simp only [smul_eq_mul] at ha hb hm
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ D n u from div_nonneg (by linarith) (hs n).1.le)]
      apply (div_le_iff₀ (hs n).1).mpr
      nlinarith [mul_nonneg (hs n).1.le (hnn _ hplus), mul_nonneg (hs n).1.le (hnn _ hminus)]
    · filter_upwards [hlocal] with u ⟨w,a,hwa⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hq₁.eventually hwa, hq₂.eventually hwa] with n hn₁ hn₂
      dsimp [D]
      rw [hn₁, hn₂, hwa.self_of_nhds]
      simp only [q₁,q₂,inner_add_right,inner_sub_right,inner_smul_right]
      ring
  simp only [integral_zero] at hlim
  convert hlim using 1
  funext n
  change (2 * (∫ u, G u p ∂μ) - (∫ u, G u (q₁ n) ∂μ) - (∫ u, G u (q₂ n) ∂μ)) / s n = ∫ u, D n u ∂μ
  rw [show D n = fun u => (2 * G u p - G u (q₁ n) - G u (q₂ n)) / s n from rfl, integral_div]
  congr 1
  symm
  calc
    (∫ u, 2 * G u p - G u (q₁ n) - G u (q₂ n) ∂μ) =
        (∫ u, 2 * G u p - G u (q₁ n) ∂μ) - (∫ u, G u (q₂ n) ∂μ) :=
      integral_sub (((hI p hp).const_mul 2).sub (hI _ (hmem₁ n))) (hI _ (hmem₂ n))
    _ = _ := by rw [integral_sub ((hI p hp).const_mul 2) (hI _ (hmem₁ n)), integral_const_mul]

lemma scaled_escape (Ω : Set Plane) (A : Plane → ℝ) (p : Plane)
    (q : ℕ → Plane) (s : ℕ → ℝ) (v : Plane) (hv : v ≠ 0)
    (hq : ∀ n, q n = p + s n • v) (hΩ : ∀ n, q n ∈ Ω)
    (hs : ∀ n, 0 < s n) (ht : ∀ n, A (q n) < A p)
    (hA : Tendsto (fun n => A (q n)) atTop (nhds (A p)))
    (hD : Tendsto (fun n => (A p - A (q n)) / s n) atTop (nhds 0))
    (c : Plane) (L : Plane ≃ₗ[ℝ] Plane)
    (hc : Tendsto
       (fun t : ℝ => Metric.hausdorffEDist
          ((fun r : Plane => p + (A p - t)⁻¹ • (r - p)) '' {r ∈ Ω | A r = t})
          ((fun w : Plane => c + L w) '' Metric.sphere (0 : Plane) 1))
       (nhdsWithin (A p) (Iio (A p))) (nhds 0)) : False := by
  let E := (fun w : Plane => c + L w) '' Metric.sphere (0 : Plane) 1
  have hE : IsCompact E := (isCompact_sphere _ _).image (continuous_const.add L.toLinearMap.continuous_of_finiteDimensional)
  obtain ⟨C,hC⟩ := hE.isBounded.subset_closedBall p
  have hT : Tendsto (fun n => A (q n)) atTop (nhdsWithin (A p) (Iio (A p))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hA, Eventually.of_forall ht⟩
  have hH := hc.comp hT
  have hM := hH.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))
  have hC' : 0 < |C| + 2 := by positivity
  have hV : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsmall := hD.eventually (gt_mem_nhds (show 0 < ‖v‖ / (|C| + 2) by positivity))
  obtain ⟨n, h₁, h₂⟩ := (hM.and hsmall).exists
  let w := p + (A p - A (q n))⁻¹ • (q n - p)
  have hw : w ∈ (fun r : Plane => p + (A p - A (q n))⁻¹ • (r - p)) '' {r ∈ Ω | A r = A (q n)} :=
    ⟨q n, ⟨hΩ n,rfl⟩, rfl⟩
  obtain ⟨e,he,hd⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hw h₁
  have he' := Metric.mem_closedBall.mp (hC he)
  have hd' : dist w e < 1 := by simpa [edist_dist] using hd
  have hup : dist w p ≤ C + 1 := by linarith [dist_triangle w e p]
  have hpos : 0 < A p - A (q n) := sub_pos.mpr (ht n)
  have hqp : q n - p = s n • v := by rw [hq, add_sub_cancel_left]
  have hwp : dist w p = s n * ‖v‖ / (A p - A (q n)) := by
    rw [dist_eq_norm]
    dsimp [w]
    rw [add_sub_cancel_left, hqp, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), abs_of_pos (hs n)]
    ring
  change (A p - A (q n)) / s n < ‖v‖ / (|C|+2) at h₂
  rw [hwp, div_le_iff₀ hpos] at hup
  have hcross := (div_lt_div_iff₀ (hs n) hC').mp h₂
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hpos.le]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2512_21154.main) := by
  intro h
  obtain ⟨p,hp,hm,hun,c,L,hlim⟩ := h tri 1 tri_compact tri_cvx tri_int (by norm_num)
  have hps := A_strict hp hm hun
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp strict_open p hps
  let v := pt (r/2) 0
  have hv : v ≠ 0 := by
    intro hn
    have hh := congrArg X hn
    simp [v] at hh
    linarith
  have hvn : ‖v‖ < r := by
    have he : ‖v‖ ^ 2 = (r/2)^2 := by
      rw [← real_inner_self_eq_norm_sq, ip_xy]
      simp [v]
      ring
    by_contra! hh
    nlinarith [norm_nonneg v, mul_nonneg (sub_nonneg.mpr hh) (norm_nonneg v)]
  have hplus : p + v ∈ tri := strict_sub (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hvn))
  have hminus : p - v ∈ tri := strict_sub (hball (by simpa [Metric.mem_ball, dist_comm (p-v) p, dist_eq_norm] using hvn))
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hs (n) : 0 < s n ∧ s n ≤ 1 := by
    dsimp [s]
    exact ⟨by positivity, div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let q := fun n => p + s n • v
  let q' := fun n => p - s n • v
  have hq (n) : q n ∈ tri := by
    have hcomb : (1 - s n) • p + s n • (p + v) = q n := by dsimp [q]; module
    rw [← hcomb]
    exact tri_cvx hp hplus (sub_nonneg.mpr (hs n).2) (hs n).1.le (by ring)
  have hq' (n) : q' n ∈ tri := by
    have hcomb : (1 - s n) • p + s n • (p - v) = q' n := by dsimp [q']; module
    rw [← hcomb]
    exact tri_cvx hp hminus (sub_nonneg.mpr (hs n).2) (hs n).1.le (by ring)
  have hlt (n) : A (q n) < A p := by
    refine lt_of_le_of_ne (hm (hq n)) ?_
    intro hn
    have hqp := hun _ (hq n) hn
    have he : s n • v = 0 := add_left_cancel (hqp.trans (add_zero p).symm)
    exact hv ((smul_eq_zero.mp he).resolve_left (hs n).1.ne')
  have hflat : Tendsto (fun n => (2 * A p - A (q n) - A (q' n)) / s n) atTop (𝓝 0) := by
    simp only [A_eq]
    exact avg_flat tri_cvx hp hplus hminus (ae_of_all _ fun u => ⟨G_concave u, fun p hp => G_nn hp u⟩)
      (fun p hp => G_int hp) (G_loc hps) s hs hs0
  have hsmall : Tendsto (fun n => (A p - A (q n)) / s n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hflat
    · intro n
      exact div_nonneg (sub_nonneg.mpr (hlt n).le) (hs n).1.le
    · intro n
      apply div_le_div_of_nonneg_right _ (hs n).1.le
      have hh : A (q' n) ≤ A p := hm (hq' n)
      linarith
  have hA : Tendsto (fun n => A (q n)) atTop (𝓝 (A p)) := by
    have hh := (tendsto_const_nhds (x := A p)).sub (hsmall.mul hs0)
    rw [mul_zero, sub_zero] at hh
    convert hh using 1
    funext n
    change A (q n) = A p - (A p - A (q n)) / s n * s n
    rw [div_mul_cancel₀ _ (hs n).1.ne', sub_sub_cancel]
  exact scaled_escape tri A p q s v hv (fun _ => rfl) hq (fun n => (hs n).1) hlt hA hsmall c L hlim
