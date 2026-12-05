import OMAStatements.S_arxiv_2104_11713
import Mathlib

theorem OMA.aux_zpow_sum_2104 {ι G : Type*} [CommGroup G] (S : Finset ι) (s : G) (m : ι → ℤ) :
    ∏ i ∈ S, s ^ m i = s ^ ∑ i ∈ S, m i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11713.main := by
  intro n a ha b₀ b
  have P2 : ∀ m : Fin (n + 1) → ℤ, (∀ i, b₀ = b i + m i * a i) →
      OMA.S_arxiv_2104_11713.CharacterWeight a b₀ b (b₀ - ∑ i, m i) := by
    intro m hm t₀ t ht
    have h1 : ∀ i, t i ^ b i = t i ^ b₀ * (t₀ * ∏ j, t j) ^ (-m i) := by
      intro i
      rw [← ht i, ← zpow_natCast (t i) (a i), ← zpow_mul, ← zpow_add]
      congr 1
      linear_combination (-1 : ℤ) * hm i
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_zpow, OMA.aux_zpow_sum_2104, ← mul_assoc,
      ← mul_zpow, ← zpow_add]
    congr 1
    rw [Finset.sum_neg_distrib]
    ring
  refine ⟨⟨?_, ?_⟩, P2⟩
  · rintro ⟨u, hu⟩ i
    have hai : a i ≠ 0 := by
      have := ha i
      omega
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂˣ, IsPrimitiveRoot ζ (a i) := by
      have h := Complex.isPrimitiveRoot_exp (a i) hai
      obtain ⟨ζ, hζ⟩ := h.isUnit hai
      refine ⟨ζ, IsPrimitiveRoot.coe_units_iff.1 ?_⟩
      rw [hζ]
      exact h
    obtain ⟨t, hti, htj⟩ : ∃ t : Fin (n + 1) → ℂˣ, t i = ζ ∧ ∀ j, j ≠ i → t j = 1 :=
      ⟨Function.update (fun _ => 1) i ζ, Function.update_self _ _ _,
        fun j hj => Function.update_of_ne hj _ _⟩
    have hp1 : ∏ j, t j = ζ := by
      rw [Finset.prod_eq_single i (fun j _ hj => htj j hj)
        (fun h => absurd (Finset.mem_univ i) h), hti]
    have hp2 : ∏ j, t j ^ b j = t i ^ b i :=
      Finset.prod_eq_single i (fun j _ hj => by rw [htj j hj, one_zpow])
        (fun h => absurd (Finset.mem_univ i) h)
    have hcond : ∀ j, t j ^ a j = ζ⁻¹ * ∏ k, t k := by
      intro j
      rw [hp1, inv_mul_cancel]
      by_cases hj : j = i
      · rw [hj, hti]
        exact hζ.pow_eq_one
      · rw [htj j hj, one_pow]
    have key := hu ζ⁻¹ t hcond
    rw [hp1, hp2, hti, inv_mul_cancel, one_zpow, inv_zpow, ← zpow_neg, ← zpow_add,
      hζ.zpow_eq_one_iff_dvd] at key
    have e : b₀ - b i = -(-b₀ + b i) := by ring
    rw [e]
    exact (dvd_neg).2 key
  · intro h
    choose m hm using h
    exact ⟨b₀ - ∑ i, m i, P2 m (fun i => by linear_combination hm i)⟩
