import OMAStatements.S_mo_454669

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_454669.main := by
  intro G _ _ hcond p _ P H hHP
  have hconj_eq_iff : ∀ (g : G) (A : Subgroup G),
      MulAut.conj g • A = A ↔ ∀ a : G, a ∈ A ↔ g * a * g⁻¹ ∈ A := by
    intro g A
    constructor
    · intro h a
      constructor
      · intro ha
        rw [← h]
        exact ⟨a, ha, rfl⟩
      · intro hga
        have hmem : g * a * g⁻¹ ∈ MulAut.conj g • A := by rwa [h]
        rcases hmem with ⟨b, hb, hba⟩
        have hab : b = a := by
          have : g * b * g⁻¹ = g * a * g⁻¹ := hba
          simpa using this
        rwa [← hab]
    · intro h
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (h a).mp ha
      · intro hy
        refine ⟨g⁻¹ * y * g, ?_, ?_⟩
        · have h1 : g * (g⁻¹ * y * g) * g⁻¹ ∈ A := by simpa [mul_assoc] using hy
          exact (h (g⁻¹ * y * g)).mpr h1
        · change g * (g⁻¹ * y * g) * g⁻¹ = y
          group
  have hnorm_trans : ∀ (A B : Subgroup G), A ≤ B →
      (∀ b ∈ B, MulAut.conj b • A = A) →
      ∀ g : G, MulAut.conj g • B = B → MulAut.conj g • A = A := by
    intro A B hAB hAnorm g hgB
    obtain ⟨L, hL⟩ := hcond A B hAB
    have hall : ∀ x : G, B ⊓ (MulAut.conj x • L) = A := by
      intro x
      obtain ⟨k, hkB, hk⟩ := hL x
      rw [hk, hAnorm k hkB]
    have h1 : B ⊓ L = A := by
      simpa using hall 1
    have hinf : MulAut.conj g • (B ⊓ L) = (MulAut.conj g • B) ⊓ (MulAut.conj g • L) := by
      ext y
      simp only [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    calc
      MulAut.conj g • A = MulAut.conj g • (B ⊓ L) := by rw [h1]
      _ = (MulAut.conj g • B) ⊓ (MulAut.conj g • L) := hinf
      _ = B ⊓ (MulAut.conj g • L) := by rw [hgB]
      _ = A := hall g
  let K : Subgroup G := (P : Subgroup G) ⊓ Subgroup.normalizer (H : Set G)
  have hHK : H ≤ K := le_inf hHP Subgroup.le_normalizer
  have hH_norm_K : ∀ k ∈ K, MulAut.conj k • H = H := by
    intro k hk
    rw [hconj_eq_iff]
    intro a
    exact Subgroup.mem_normalizer_iff.mp hk.2 a
  have hKP : K = (P : Subgroup G) := by
    by_contra hne
    have hK_le_P : K ≤ (P : Subgroup G) := inf_le_left
    let K' : Subgroup P := K.subgroupOf (P : Subgroup G)
    have hK'_lt_top : K' < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hne
      apply le_antisymm hK_le_P
      intro x hxP
      have : (⟨x, hxP⟩ : P) ∈ K' := by rw [htop]; trivial
      exact this
    have : Group.IsNilpotent P := IsPGroup.isNilpotent P.isPGroup'
    have hlt : K' < Subgroup.normalizer (K' : Set P) :=
      normalizerCondition_of_isNilpotent K' hK'_lt_top
    obtain ⟨⟨x, hxP⟩, hxnorm, hxnot⟩ := SetLike.exists_of_lt hlt
    have hxK : MulAut.conj x • K = K := by
      rw [hconj_eq_iff]
      intro a
      constructor
      · intro haK
        have haP : a ∈ (P : Subgroup G) := hK_le_P haK
        have hmem := (Subgroup.mem_normalizer_iff.mp hxnorm ⟨a, haP⟩).mp haK
        exact hmem
      · intro hxaK
        have hxaP : x * a * x⁻¹ ∈ (P : Subgroup G) := hK_le_P hxaK
        have haP : a ∈ (P : Subgroup G) := by
          have : x⁻¹ * (x * a * x⁻¹) * x ∈ (P : Subgroup G) :=
            P.mul_mem (P.mul_mem (P.inv_mem hxP) hxaP) hxP
          simpa [mul_assoc] using this
        have hmem := (Subgroup.mem_normalizer_iff.mp hxnorm ⟨a, haP⟩).mpr hxaK
        exact hmem
    have hxH : MulAut.conj x • H = H := hnorm_trans H K hHK hH_norm_K x hxK
    have hx_in_norm : x ∈ Subgroup.normalizer (H : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro a
      exact (hconj_eq_iff x H).mp hxH a
    exact hxnot ⟨hxP, hx_in_norm⟩
  intro x hxP h hh
  have hxK : x ∈ K := by rwa [hKP]
  exact ((hconj_eq_iff x H).mp (hH_norm_K x hxK) h).mp hh
