import OMAStatements.S_mo_439360

namespace OMA.S_mo_439360

abbrev Domain439 := Set.Icc (-1 : ℝ) 1
abbrev Functions439 := ContinuousMap Domain439 ℂ

noncomputable def coordinate439 : Functions439 :=
  ⟨fun t => Complex.I * (t.val : ℂ),
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)⟩

lemma collapse439 {A : Type*} [CStarAlgebra A] {x y z : A}
    (h : relations x y z) : x = 0 ∧ y = 0 := by
  obtain ⟨hxx, _, hyy, _, hxy, hyx, _, _⟩ := h
  have hxoff : x * y + y * x = y := by
    rw [← hxy]
    calc
      _ = (x*x)*z - z*(x*x) := by noncomm_ring
      _ = _ := by rw [hxx]
  have hyoff : y * (-x) + (-x) * y = -x := by
    rw [← hyx]
    calc
      _ = (y*y)*z - z*(y*y) := by noncomm_ring
      _ = _ := by rw [hyy]
  have he : x = y := by
    rw [mul_neg, neg_mul, ← neg_add, add_comm (y*x), hxoff] at hyoff
    exact (neg_injective hyoff).symm
  have hxz : x = 0 := by
    rw [← he, hxx] at hxoff
    exact add_left_cancel (show x + x = x + 0 by simpa using hxoff)
  exact ⟨hxz, he ▸ hxz⟩

lemma model439 : relations 0 0 coordinate439 := by
  refine ⟨mul_zero _, star_zero _, mul_zero _, star_zero _, by simp, by simp, ?_, ?_⟩
  · ext t
    change star (Complex.I * (t.val : ℂ)) = -(Complex.I * (t.val : ℂ))
    rw [star_mul]
    simp [mul_comm]
  · apply (ContinuousMap.norm_le coordinate439 (by norm_num)).mpr
    intro t
    change ‖Complex.I * (t.val : ℂ)‖ ≤ 1
    simpa [Real.norm_eq_abs] using (abs_le.mpr t.property)

lemma homct439 {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (f : StarAlgHom ℂ A B) : Continuous f := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le f.toNonUnitalStarAlgHom (x-y)

lemma angle439 {A : Type*} [CStarAlgebra A] {z : A} (hz : star z = -z) :
    IsSelfAdjoint ((-Complex.I) • z) := by
  change star ((-Complex.I) • z) = _
  rw [star_smul, hz]
  simp

lemma spec439 {A : Type*} [CStarAlgebra A] [Nontrivial A] {z : A} (hz : star z = -z)
    (hn : ‖z‖ ≤ 1) {w : ℂ} (hw : w ∈ spectrum ℂ z) :
    w.im ∈ Domain439 ∧ Complex.I * (w.im : ℂ) = w := by
  have hmul : (-Complex.I) * w ∈ spectrum ℂ ((-Complex.I) • z) := by
    exact (spectrum.smul_mem_smul_iff (r := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero))).mpr hw
  have hr := (angle439 hz).mem_spectrum_eq_re hmul
  have hre : w.re = 0 := by
    have hh := congrArg Complex.im hr
    simp [Complex.mul_im] at hh
    linarith
  have hnw : ‖w‖ ≤ 1 := (spectrum.norm_le_norm_of_mem hw).trans hn
  have him : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hnw
  exact ⟨abs_le.mp him, by apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hre]⟩

noncomputable def clamp439 (w : ℂ) : Domain439 :=
  ⟨max (-1) (min 1 w.im), le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

lemma universal439 {A : Type*} [CStarAlgebra A] (z : A) (hz : star z = -z) (hn : ‖z‖ ≤ 1) :
    ∃! f : StarAlgHom ℂ Functions439 A, f coordinate439 = z := by
  have hnrm : IsStarNormal z := ⟨by simp [commute_iff_eq, hz]⟩
  have hc : Continuous clamp439 := by
    apply Continuous.subtype_mk
    exact continuous_const.max (continuous_const.min Complex.continuous_im)
  have hcl (w : ℂ) (h : w.im ∈ Domain439) : (clamp439 w).val = w.im := by
    exact congrArg (max (-1 : ℝ)) (min_eq_right h.2) |>.trans (max_eq_right h.1)
  let f : StarAlgHom ℂ Functions439 A := (cfcHom hnrm).comp (ContinuousMap.compStarAlgHom' ℂ ℂ
    ⟨fun w : spectrum ℂ z => clamp439 w, hc.comp continuous_subtype_val⟩)
  have hf : f coordinate439 = z := by
    nontriviality A
    calc
      _ = cfcHom hnrm (ContinuousMap.restrict (spectrum ℂ z) (ContinuousMap.id ℂ)) := by
        apply congrArg (cfcHom hnrm)
        ext w
        change Complex.I * ((clamp439 w).val : ℂ) = w.val
        obtain ⟨hm, he⟩ := spec439 hz hn w.property
        rw [hcl _ hm, he]
      _ = z := cfcHom_id hnrm
  refine ⟨f, hf, ?_⟩
  intro g hg
  ext b
  let G : ℂ → ℂ := fun w => b (clamp439 w)
  have hG : Continuous G := b.continuous.comp hc
  have hb : cfc G coordinate439 = b := by
    ext t
    let ev := ContinuousMap.evalStarAlgHom ℂ ℂ t
    change ev (cfc G coordinate439) = b t
    rw [StarAlgHom.map_cfc ev G coordinate439 hG.continuousOn (homct439 ev)]
    have he := cfc_algebraMap (A := ℂ) (ev coordinate439) G
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at he
    rw [he]
    apply congrArg b
    apply Subtype.ext
    change (clamp439 (coordinate439 t)).val = t.val
    have hct : (coordinate439 t).im = t.val := by simp [coordinate439, Complex.mul_im]
    rw [hcl]; exact hct
    rw [hct]; exact t.property
  rw [← hb, StarAlgHom.map_cfc g G coordinate439 hG.continuousOn (homct439 g), StarAlgHom.map_cfc f G coordinate439 hG.continuousOn (homct439 f), hg, hf]

end OMA.S_mo_439360

open OMA.S_mo_439360

theorem OMA.solution : type_of% @OMA.S_mo_439360.main := by
  refine ⟨Functions439, inferInstance, 0, 0, coordinate439, model439, ?_⟩
  intro A _ x y z h
  obtain ⟨rfl, rfl⟩ := collapse439 h
  obtain ⟨f, hf, hu⟩ := universal439 z h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  exact ⟨f, ⟨map_zero _, map_zero _, hf⟩, fun g hg => hu g hg.2.2⟩