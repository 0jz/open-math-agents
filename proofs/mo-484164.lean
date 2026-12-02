import OMAStatements.S_mo_484164

open OMA.S_mo_484164

private lemma two_three_indep (m n : ℤ) (h : (2 : ℂ) ^ m * (3 : ℂ) ^ n = 1) :
    m = 0 ∧ n = 0 := by
  have hreal : (2 : ℝ) ^ m * (3 : ℝ) ^ n = 1 := by
    have h1 : (((2 : ℝ) ^ m * (3 : ℝ) ^ n : ℝ) : ℂ) = (1 : ℝ) := by
      simpa using h
    exact Complex.ofReal_injective h1
  have hpow : ∀ k l : ℕ, (2 : ℕ) ^ k * 3 ^ l = 1 → k = 0 ∧ l = 0 := by
    intro k l hkl
    have h2 : 2 ^ k ∣ 1 := ⟨3 ^ l, hkl.symm⟩
    have hk : k = 0 := by
      by_contra hk0
      have : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
      have : 2 ∣ 1 := this.trans h2
      omega
    subst hk
    simp only [pow_zero, one_mul] at hkl
    have hl : l = 0 := by
      by_contra hl0
      have : 3 ∣ 3 ^ l := dvd_pow_self 3 hl0
      rw [hkl] at this
      omega
    exact ⟨rfl, hl⟩
  have hpeq : ∀ k l : ℕ, (2 : ℕ) ^ k = 3 ^ l → k = 0 ∧ l = 0 := by
    intro k l hkl
    have hk : k = 0 := by
      by_contra hk0
      have h2 : 2 ∣ 3 ^ l := hkl ▸ dvd_pow_self 2 hk0
      have : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
      omega
    subst hk
    simp only [pow_zero] at hkl
    have hl : l = 0 := by
      by_contra hl0
      have : 3 ∣ 3 ^ l := dvd_pow_self 3 hl0
      rw [← hkl] at this
      omega
    exact ⟨rfl, hl⟩
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩ <;>
    rcases Int.eq_nat_or_neg n with ⟨l, rfl | rfl⟩
  · have hnat : (2 : ℕ) ^ k * 3 ^ l = 1 := by exact_mod_cast hreal
    obtain ⟨rfl, rfl⟩ := hpow k l hnat
    exact ⟨rfl, rfl⟩
  · rw [zpow_neg, zpow_natCast, zpow_natCast, mul_inv_eq_one₀ (by positivity)] at hreal
    have hnat : (2 : ℕ) ^ k = 3 ^ l := by exact_mod_cast hreal
    obtain ⟨rfl, rfl⟩ := hpeq k l hnat
    exact ⟨rfl, rfl⟩
  · rw [zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_one₀ (by positivity)] at hreal
    have hnat : (2 : ℕ) ^ k = 3 ^ l := by exact_mod_cast hreal
    obtain ⟨rfl, rfl⟩ := hpeq k l hnat
    exact ⟨rfl, rfl⟩
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv, inv_eq_one] at hreal
    have hnat : (2 : ℕ) ^ k * 3 ^ l = 1 := by exact_mod_cast hreal
    obtain ⟨rfl, rfl⟩ := hpow k l hnat
    exact ⟨rfl, rfl⟩

private lemma point_isMaximal (u : ℂˣ × ℂˣ) : Ideal.IsMaximal (point u) := by
  have hsurj : Function.Surjective (evaluate u).toRingHom := fun c =>
    ⟨algebraMap ℂ (Laurent ℂ) c, (evaluate u).commutes c⟩
  exact RingHom.ker_isMaximal_of_surjective (evaluate u).toRingHom hsurj

private lemma point_eq_imp {u v : ℂˣ × ℂˣ} (h : point u = point v) : u = v := by
  have h1 : AddMonoidAlgebra.single (1, 0) (1 : ℂ) - algebraMap ℂ (Laurent ℂ) (u.1 : ℂ) ∈ point u := by
    change evaluate u (AddMonoidAlgebra.single (1, 0) (1 : ℂ) - algebraMap ℂ (Laurent ℂ) (u.1 : ℂ)) = 0
    simp [evaluate]
  have h2 : AddMonoidAlgebra.single (0, 1) (1 : ℂ) - algebraMap ℂ (Laurent ℂ) (u.2 : ℂ) ∈ point u := by
    change evaluate u (AddMonoidAlgebra.single (0, 1) (1 : ℂ) - algebraMap ℂ (Laurent ℂ) (u.2 : ℂ)) = 0
    simp [evaluate]
  rw [h] at h1 h2
  have hv1 : evaluate v (AddMonoidAlgebra.single (1, 0) (1 : ℂ) - algebraMap ℂ (Laurent ℂ) (u.1 : ℂ)) = 0 := h1
  have hv2 : evaluate v (AddMonoidAlgebra.single (0, 1) (1 : ℂ) - algebraMap ℂ (Laurent ℂ) (u.2 : ℂ)) = 0 := h2
  simp [evaluate] at hv1 hv2
  ext
  · exact (sub_eq_zero.mp hv1).symm
  · exact (sub_eq_zero.mp hv2).symm

theorem OMA.solution : type_of% @OMA.S_mo_484164.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _ u v
    ext P
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a * u * v⁻¹, ?_⟩
      simp [mul_assoc]
    · rintro ⟨a, rfl⟩
      refine ⟨a * v * u⁻¹, ?_⟩
      simp [mul_assoc]
  · intro hfin
    let a : ℂˣ × ℂˣ := (Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num))
    have ha_indep : ∀ m n : ℤ, (a.1 : ℂ) ^ m * (a.2 : ℂ) ^ n = 1 → m = 0 ∧ n = 0 :=
      two_three_indep
    let f : Laurent ℂ := AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (0, 0) 1
    let g : Laurent ℂ := AddMonoidAlgebra.single (0, 1) 1 - AddMonoidAlgebra.single (0, 0) 1
    have hf_card : 1 < f.coeff.support.card := by
      refine Finset.one_lt_card.mpr ⟨(1, 0), ?_, (0, 0), ?_, by decide⟩
      · simp [f, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      · simp [f, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hg_card : 1 < g.coeff.support.card := by
      refine Finset.one_lt_card.mpr ⟨(0, 1), ?_, (0, 0), ?_, by decide⟩
      · simp [g, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      · simp [g, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hset_fin := hfin ℂ a ha_indep f g hf_card hg_card
    let u : ℕ → ℂˣ × ℂˣ := fun r => (1, Units.mk0 ((3 : ℂ) ^ r) (pow_ne_zero r (by norm_num)))
    let O : ℕ → Set (Ideal (Laurent ℂ)) := fun r => orbit a (u r)
    have hO_mem : ∀ r : ℕ, O r ∈ {O | (∀ P ∈ O, Ideal.IsMaximal P) ∧
        ∃ u, O = orbit a u ∧ (∃ P ∈ O, f ∈ P) ∧ (∃ Q ∈ O, g ∈ Q)} := by
      intro r
      refine ⟨?_, u r, rfl, ?_, ?_⟩
      · rintro _ ⟨m, rfl⟩
        exact point_isMaximal _
      · refine ⟨point (a ^ (0 : ℤ) * u r), ⟨0, rfl⟩, ?_⟩
        change evaluate (a ^ (0 : ℤ) * u r) f = 0
        simp [f, u, evaluate]
      · refine ⟨point (a ^ (-(r : ℤ)) * u r), ⟨-(r : ℤ), rfl⟩, ?_⟩
        change evaluate (a ^ (-(r : ℤ)) * u r) g = 0
        simp [g, evaluate, a, u, inv_mul_cancel₀ (pow_ne_zero r (by norm_num : (3 : ℂ) ≠ 0))]
    have hO_inj : Function.Injective O := by
      intro r₁ r₂ hr
      have hmem : point (u r₁) ∈ orbit a (u r₂) := by
        change point (u r₁) ∈ O r₂
        rw [← hr]
        exact ⟨0, by simp⟩
      obtain ⟨m, hm⟩ := hmem
      have huv := point_eq_imp hm
      have h1 : (a.1 : ℂ) ^ m * 1 = 1 := by
        have := congrArg (fun p : ℂˣ × ℂˣ => (p.1 : ℂ)) huv
        simpa [u] using this
      have hm0 : m = 0 := (two_three_indep m 0 (by simpa [a] using h1)).1
      subst hm0
      have h2 := congrArg (fun p : ℂˣ × ℂˣ => (p.2 : ℂ)) huv
      simp only [zpow_zero, one_mul, u, Units.val_mk0] at h2
      have hreal : (3 : ℝ) ^ r₂ = (3 : ℝ) ^ r₁ := by
        exact Complex.ofReal_injective (by simpa using h2)
      exact ((StrictMono.injective (fun _ _ h => pow_lt_pow_right₀ (by norm_num) h)) hreal).symm
    have h_inf : (Set.range O).Infinite := Set.infinite_range_of_injective hO_inj
    exact h_inf (hset_fin.subset (Set.range_subset_iff.mpr hO_mem))
