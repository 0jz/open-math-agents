import OMAStatements.S_mo_128930

namespace OMA
open S_mo_128930
open scoped Pointwise

variable {G : Type*} [Group G]

lemma supplement_factor {H K : Subgroup G} (h : IsSupplement H K) (x : G) :
    ∃ a ∈ H, ∃ b ∈ K, a * b = x := by
  have hx : x ∈ (H : Set G) * (K : Set G) := by rw [h.2]; trivial
  exact Set.mem_mul.mp hx

lemma supplement_mono {H J K : Subgroup G} (h : IsSupplement H K) (hj : H ≤ J) :
    IsSupplement J K := by
  refine ⟨h.1, Set.eq_univ_iff_forall.mpr ?_⟩
  intro x
  obtain ⟨a, ha, b, hb, hab⟩ := supplement_factor h x
  exact Set.mem_mul.mpr ⟨a, hj ha, b, hb, hab⟩

lemma supplement_not_le {H K : Subgroup G} (h : IsSupplement H K) : ¬ H ≤ K := by
  intro hl
  apply h.1
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨a, ha, b, hb, rfl⟩ := supplement_factor h x
  exact K.mul_mem (hl ha) hb

lemma supplement_cyclic_index {a : G} {K : Subgroup G} (h : IsSupplement (Subgroup.zpowers a) K)
    {d : ℤ} (hd : 0 < d) (hm : a ^ d ∈ K) : K.FiniteIndex := by
  let f : Set.Ico (0 : ℤ) d → G ⧸ K := fun t => QuotientGroup.mk (a ^ (t : ℤ))
  let _ : Finite (Set.Ico (0 : ℤ) d) := (Set.finite_Ico _ _).to_subtype
  have : Finite (G ⧸ K) := by
    refine Finite.of_surjective f ?_
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, hb, k, hk, rfl⟩ := supplement_factor h x
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    refine ⟨⟨n % d, Int.emod_nonneg _ (ne_of_gt hd), Int.emod_lt_of_pos _ hd⟩, ?_⟩
    change (QuotientGroup.mk (a ^ (n % d)) : G ⧸ K) = QuotientGroup.mk (a ^ n * k)
    rw [QuotientGroup.mk_mul_of_mem _ hk]
    have hmul : a ^ (d * (n / d)) ∈ K := by
      rw [zpow_mul]
      exact K.zpow_mem hm _
    conv_rhs => rw [← Int.emod_add_mul_ediv n d, zpow_add]
    exact (QuotientGroup.mk_mul_of_mem _ hmul).symm
  exact Subgroup.finiteIndex_of_finite_quotient

lemma supplement_element_index
    (hs : ∀ H : Subgroup G, H ≠ ⊥ → ∃ K : Subgroup G, IsSupplement H K)
    {a : G} (ha : a ≠ 1) :
    ∃ K : Subgroup G, IsSupplement (Subgroup.zpowers a) K ∧ K.FiniteIndex := by
  by_cases h2 : a ^ (2 : ℤ) = 1
  · obtain ⟨K, hK⟩ := hs _ (Subgroup.zpowers_ne_bot.mpr ha)
    exact ⟨K, hK, supplement_cyclic_index hK (d := 2) (by omega) (h2 ▸ K.one_mem)⟩
  · obtain ⟨K, hK⟩ := hs _ (Subgroup.zpowers_ne_bot.mpr h2)
    have hj : Subgroup.zpowers (a ^ (2 : ℤ)) ≤ Subgroup.zpowers a :=
      Subgroup.zpowers_le.mpr (Subgroup.zpow_mem_zpowers a 2)
    have hKa := supplement_mono hK hj
    obtain ⟨b, hb, k, hk, he⟩ := supplement_factor hK a
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    have hm : a ^ (1 - 2 * n) ∈ K := by
      convert hk using 1
      rw [show 1 - 2 * n = -(2 * n) + 1 by omega, zpow_add, zpow_neg, zpow_one,
        zpow_mul]
      calc
        _ = ((a ^ (2 : ℤ)) ^ n)⁻¹ * ((a ^ (2 : ℤ)) ^ n * k) :=
          congrArg (fun u : G => ((a ^ (2 : ℤ)) ^ n)⁻¹ * u) he.symm
        _ = k := by simp
    refine ⟨K, hKa, ?_⟩
    by_cases hp : 0 < 1 - 2 * n
    · exact supplement_cyclic_index hKa hp hm
    · apply supplement_cyclic_index hKa (d := -(1 - 2 * n)) (by omega)
      rw [zpow_neg]
      exact K.inv_mem hm

lemma finite_maximal_of_supplements
    (hs : ∀ H : Subgroup G, H ≠ ⊥ → ∃ K : Subgroup G, IsSupplement H K)
    (M : Subgroup G) (hf : Set.Finite {K : Subgroup G | IsSupplement M K}) : Finite M := by
  let T := {K : Subgroup G | IsSupplement M K ∧ K.FiniteIndex}
  have hT : T.Finite := hf.subset fun _ hk => hk.1
  let _ : Finite T := hT.to_subtype
  let D : Subgroup M := ⨅ K : T, K.val.subgroupOf M
  have hD : D.FiniteIndex := by
    apply Subgroup.finiteIndex_iInf
    intro K
    have : K.val.FiniteIndex := K.property.2
    infer_instance
  have he : D = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    by_contra hna
    have ha1 : (a : G) ≠ 1 := by
      intro hn
      exact hna (Subgroup.mem_bot.mpr (Subtype.ext hn))
    obtain ⟨K, hK, hi⟩ := supplement_element_index hs ha1
    let k : T := ⟨K, supplement_mono hK (Subgroup.zpowers_le.mpr a.property), hi⟩
    have haK : (a : G) ∈ K := (iInf_le (fun K : T => K.val.subgroupOf M) k) ha
    exact supplement_not_le hK (Subgroup.zpowers_le.mpr haK)
  exact ((⊥ : Subgroup M).finite_iff_finite_and_finiteIndex).mpr ⟨inferInstance, he ▸ hD⟩

lemma finite_of_maximal_finite_residual
    (hs : ∀ H : Subgroup G, H ≠ ⊥ → ∃ K : Subgroup G, IsSupplement H K)
    (M : Subgroup G) (hM : IsCoatom M) [Finite M] : Finite G := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : G, x ∉ M := by
    by_contra! hc
    exact hM.1 (eq_top_iff.mpr fun y _ => hc y)
  have sep (m : M) : ∃ K : Subgroup G, K.FiniteIndex ∧ (m : G)⁻¹ * x ∉ K := by
    have hn : (m : G)⁻¹ * x ≠ 1 := by
      intro he
      exact hx ((inv_mul_eq_one.mp he) ▸ m.property)
    obtain ⟨K, hK, hi⟩ := supplement_element_index hs hn
    exact ⟨K, hi, fun hm => supplement_not_le hK (Subgroup.zpowers_le.mpr hm)⟩
  choose K hKi hKn using sep
  let N : Subgroup G := ⨅ m : M, (K m).normalCore
  have : N.Normal := by
    constructor
    intro y hy g
    apply Subgroup.mem_iInf.mpr
    intro m
    exact (inferInstance : ((K m).normalCore).Normal).conj_mem y
      (Subgroup.mem_iInf.mp hy m) g
  have : N.FiniteIndex := by
    apply Subgroup.finiteIndex_iInf
    intro m
    have : (K m).FiniteIndex := hKi m
    infer_instance
  let f := QuotientGroup.mk' N
  let J := (M.map f).comap f
  have hMJ : M ≤ J := fun m hm => ⟨m, hm, rfl⟩
  have hxJ : x ∉ J := by
    rintro ⟨m, hm, he⟩
    have hN : m⁻¹ * x ∈ N := QuotientGroup.eq.mp he
    have hNm : m⁻¹ * x ∈ (K ⟨m, hm⟩).normalCore :=
      (iInf_le (fun m : M => (K m).normalCore) ⟨m, hm⟩) hN
    exact hKn ⟨m, hm⟩ ((K ⟨m, hm⟩).normalCore_le hNm)
  have hJtop : J ≠ ⊤ := by
    intro h
    exact hxJ (h ▸ Subgroup.mem_top x)
  have he : J = M := (hM.le_iff_eq hJtop).mp hMJ
  have hJ : J.FiniteIndex := by
    apply Subgroup.finiteIndex_of_le (H := N)
    intro y hy
    change f y ∈ M.map f
    have hy1 : f y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
    rw [hy1]
    exact Subgroup.one_mem _
  exact (M.finite_iff_finite_and_finiteIndex).mpr ⟨inferInstance, he ▸ hJ⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_128930.main := by
  intro G inst _ hs h
  obtain ⟨M, hM, hf⟩ := h
  let _ : Finite M := OMA.finite_maximal_of_supplements hs M hf
  exact OMA.finite_of_maximal_finite_residual hs M hM
