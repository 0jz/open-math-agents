import OMAStatements.S_mo_182953

open OMA.S_mo_182953 MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

lemma OMA.oneDimIrreducible {G : Type*} [Monoid G]
    (ρ : Representation ℂ G (Fin 1 → ℂ)) : ρ.IsIrreducible := by
  let : IsSimpleModule ℂ (Fin 1 → ℂ) := isSimpleModule_iff_finrank_eq_one.mpr (by simp)
  change IsSimpleOrder (Subrepresentation ρ)
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    exact (bot_ne_top : (⊥ : Submodule ℂ (Fin 1 → ℂ)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  · intro W
    rcases eq_bot_or_eq_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

lemma OMA.notIntegral : ¬ IntegralClaim.{u} := by
  intro hc
  letI : MulAction PUnit.{u + 1} (Sphere 2) :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let : ContinuousSMul PUnit.{u + 1} (Sphere 2) := ⟨continuous_snd⟩
  let K : TopologicalSpace.PositiveCompacts PUnit.{u + 1} := ⊤
  let μ := Measure.haarMeasure K
  let : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K
  let ρ : Representation ℂ PUnit.{u + 1} (Fin 1 → ℂ) := 1
  let f : ContinuousMap (Sphere 2) (Matrix (Fin 1) (Fin 1) ℂ) := ⟨fun _ => 1, continuous_const⟩
  have hm (g : PUnit.{u + 1}) : LinearMap.toMatrix' (ρ g) = 1 := by
    change LinearMap.toMatrix' (1 : Module.End ℂ (Fin 1 → ℂ)) = 1
    exact map_one LinearMap.toMatrixAlgEquiv'
  obtain ⟨x, hx⟩ := hc PUnit.{u + 1} μ 1 ρ f (OMA.oneDimIrreducible ρ)
    (by simpa only [hm] using (continuous_const : Continuous (fun _ : PUnit.{u + 1} =>
      (1 : Matrix (Fin 1) (Fin 1) ℂ))))
    (by intro g; change LinearMap.toMatrix' (ρ g) ∈ _; rw [hm]; exact (Matrix.unitaryGroup (Fin 1) ℂ).one_mem)
  have hμ : μ Set.univ = 1 := by
    simpa only [K, TopologicalSpace.PositiveCompacts.coe_top] using (Measure.haarMeasure_self (K₀ := K))
  apply hx
  simp only [hm, one_mul]
  change IsUnit (∫ _ : PUnit.{u + 1}, (1 : Matrix (Fin 1) (Fin 1) ℂ) ∂μ)
  rw [integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul]
  exact isUnit_one

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182953.main) := by
  intro h
  exact OMA.notIntegral (h false)
