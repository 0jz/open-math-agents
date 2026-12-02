import OMAStatements.S_mo_130149

open scoped Pointwise

section
variable {X : Type*} [AddCommGroup X] [Module ℝ X]

lemma oma_support_gauge {S : Set X} (hS : Convex ℝ S) (hA : Absorbent ℝ S)
    {x : X} (hx : x ∉ S) : ∃ f : X →ₗ[ℝ] ℝ, f x = 1 ∧ ∀ y ∈ S, f y ≤ 1 := by
  let g : X →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton x 1
    (ne_of_mem_of_not_mem hA.zero_mem hx).symm
  have hg := exists_extension_of_le_sublinear g (gauge S)
    (fun c hc => gauge_smul_of_nonneg hc.le) (gauge_add_le hS hA) ?_
  · obtain ⟨f, he, hb⟩ := hg
    refine ⟨f, ?_, fun y hy => (hb y).trans (gauge_le_one_of_mem hy)⟩
    have hxx : x ∈ g.domain := Submodule.mem_span_singleton_self x
    exact (he ⟨x, hxx⟩).trans
      (LinearPMap.mkSpanSingleton'_apply_self (σ := RingHom.id ℝ) x (1 : ℝ) _ _)
  · rintro ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [mul_one, smul_eq_mul]
    obtain ha | ha := le_or_gt a 0
    · exact ha.trans (gauge_nonneg _)
    · rw [gauge_smul_of_nonneg ha.le, smul_eq_mul, RingHom.id_apply,
        le_mul_iff_one_le_right ha]
      exact one_le_gauge_of_notMem (hS.starConvex hA.zero_mem) hA.absorbs hx

lemma oma_positive_hull {Y : Set X} (f : X →ₗ[ℝ] ℝ) (hf : ∀ y ∈ Y, 0 ≤ f y)
    {x : X} (hx : x ∈ PointedCone.hull ℝ Y) : 0 ≤ f x := by
  refine Submodule.span_induction (p := fun x _ => 0 ≤ f x) hf (by simp) ?_ ?_ hx
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_nonneg hx hy
  · intro a x _ hx
    change 0 ≤ f ((a : ℝ) • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg a.property hx

lemma oma_witness_of_separator {Y : Set X} (f : X →ₗ[ℝ] ℝ) (hn : f ≠ 0)
    (hf : ∀ y ∈ Y, 0 ≤ f y) : ∃ U : Set X, Convex ℝ U ∧ Absorbent ℝ U ∧
       (↑(PointedCone.hull ℝ Y) : Set X) + U ≠ Set.univ := by
  let p : Seminorm ℝ X := (normSeminorm ℝ ℝ).comp f
  refine ⟨p.ball 0 1, p.convex_ball _ _, p.absorbent_ball_zero zero_lt_one, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : X, f x ≠ 0 := by
    by_contra! h
    apply hn
    ext x
    simpa using h x
  let z : X := ((-2 : ℝ) / f x) • x
  have hz : f z = -2 := by
    dsimp [z]
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
  intro h
  have hm : z ∈ (↑(PointedCone.hull ℝ Y) : Set X) + p.ball 0 1 := by simp [h]
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.1 hm
  have hb' : ‖f b‖ < 1 := by
    simpa [Seminorm.ball, p] using hb
  have he : f a + f b = -2 := by rw [← map_add, hab, hz]
  have ha' := oma_positive_hull f hf ha
  rw [Real.norm_eq_abs, abs_lt] at hb'
  linarith
end

theorem OMA.solution : type_of% @OMA.S_mo_130149.main := by
  intro X _ _ Y _ _
  constructor
  · rintro ⟨U, hU, hA, hne⟩
    let C := PointedCone.hull ℝ Y
    let S : Set X := (C : Set X) + U
    have hS : Convex ℝ S := (PointedCone.convex C).add hU
    have hUS : U ⊆ S := by
      intro u hu
      exact Set.mem_add.2 ⟨0, C.zero_mem, u, hu, zero_add u⟩
    have hCS : (C : Set X) ⊆ S := by
      intro c hc
      exact Set.mem_add.2 ⟨c, hc, 0, hA.zero_mem, add_zero c⟩
    obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
      by_contra! h
      exact hne (Set.eq_univ_iff_forall.2 h)
    obtain ⟨f, hfx, hf⟩ := oma_support_gauge hS (hA.mono hUS) hx
    refine ⟨-f, ?_, ?_⟩
    · intro h
      have he := LinearMap.congr_fun h x
      simp [hfx] at he
    · intro y hy
      change 0 ≤ -f y
      by_contra! h
      have hy' : 0 < f y := by linarith
      have hcy : y ∈ C := PointedCone.subset_hull hy
      have hsc : (2 / f y) • y ∈ C := PointedCone.smul_mem C (by positivity) hcy
      have hh := hf _ (hCS hsc)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy'.ne'] at hh
      norm_num at hh
  · rintro ⟨f, hn, hf⟩
    exact oma_witness_of_separator f hn hf