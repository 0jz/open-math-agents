import OMAStatements.S_mo_117370

open OMA.S_mo_117370
open scoped BigOperators

namespace OMA

noncomputable def jointRank {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => p j < p i ∨ (p j = p i ∧ j < i))

lemma jointRank_mem {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) :
    j ∈ jointRank p i ↔ p j < p i ∨ (p j = p i ∧ j < i) := by
  classical
  simp [jointRank]

lemma jointRank_lt {n : ℕ} (p : Fin n → ℝ) {i j : Fin n}
    (h : p i < p j ∨ (p i = p j ∧ i < j)) : (jointRank p i).card < (jointRank p j).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk
    rw [jointRank_mem] at hk ⊢
    rcases hk with hk | ⟨hk, hki⟩ <;> rcases h with h | ⟨h, hij⟩
    · exact Or.inl (hk.trans h)
    · exact Or.inl (hk.trans_le h.le)
    · exact Or.inl (hk.le.trans_lt h)
    · exact Or.inr ⟨hk.trans h, hki.trans hij⟩
  · intro he
    have hi : i ∈ jointRank p j := (jointRank_mem p j i).mpr h
    rw [← he, jointRank_mem] at hi
    simp at hi

noncomputable def rankPermutation {n : ℕ} (p : Fin n → ℝ) : Equiv.Perm (Fin n) := by
  classical
  let f : Fin n → Fin n := fun i => ⟨(jointRank p i).card, by
    have h := Finset.card_lt_card (s := jointRank p i) (t := Finset.univ) (by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.subset_univ _, ?_⟩
      intro he
      have hi : i ∈ jointRank p i := he ▸ Finset.mem_univ i
      simp [jointRank_mem] at hi)
    simpa using h⟩
  have hf : Function.Injective f := by
    intro i j h
    have he : (jointRank p i).card = (jointRank p j).card := congrArg Fin.val h
    rcases lt_trichotomy (p i) (p j) with hp | hp | hp
    · exact False.elim ((jointRank_lt p (Or.inl hp)).ne he)
    · rcases lt_trichotomy i j with hij | hij | hij
      · exact False.elim ((jointRank_lt p (Or.inr ⟨hp, hij⟩)).ne he)
      · exact hij
      · exact False.elim ((jointRank_lt p (Or.inr ⟨hp.symm, hij⟩)).ne he.symm)
    · exact False.elim ((jointRank_lt p (Or.inl hp)).ne he.symm)
  exact Equiv.ofBijective f ⟨hf, (Finite.injective_iff_surjective (f := f)).mp hf⟩

lemma ranked_eq {n : ℕ} (θ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    rankedLengths θ t i = ((rankPermutation (fun j => Real.cos (θ j - t)) i).val : ℝ) + 1 := by
  rfl

lemma projection_max {n : ℕ} (θ : Fin n → ℝ) (t : ℝ) (σ : Equiv.Perm (Fin n)) :
    (∑ i, Real.cos (θ i - t) * ((σ i).val + 1 : ℝ)) ≤
      ∑ i, Real.cos (θ i - t) * rankedLengths θ t i := by
  let p : Fin n → ℝ := fun i => Real.cos (θ i - t)
  let g : Fin n → ℝ := fun i => rankedLengths θ t i
  let ρ := rankPermutation p
  have hm : Monovary g p := by
    intro i j hij
    change rankedLengths θ t i ≤ rankedLengths θ t j
    rw [ranked_eq, ranked_eq]
    have h : (ρ i).val ≤ (ρ j).val := (jointRank_lt p (Or.inl hij)).le
    exact add_le_add (show ((ρ i).val : ℝ) ≤ (ρ j).val by exact_mod_cast h) le_rfl
  have hh := hm.symm.sum_mul_comp_perm_le_sum_mul (σ := σ.trans ρ.symm)
  have he : ∀ i, g ((σ.trans ρ.symm) i) = ((σ i).val + 1 : ℝ) := by
    intro i
    change rankedLengths θ t (ρ.symm (σ i)) = _
    rw [ranked_eq]
    change ((ρ (ρ.symm (σ i))).val : ℝ) + 1 = _
    rw [ρ.apply_symm_apply]
  simpa only [he, p, g] using hh

noncomputable def directionMeans {n : ℕ} (θ : Fin n → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (Fin n × Fin n)).image (fun ij => (θ ij.1 + θ ij.2) / 2)

noncomputable def directionCuts {n : ℕ} (θ : Fin n → ℝ) : Finset ℝ := by
  classical
  let m := directionMeans θ
  exact ({-Real.pi, Real.pi} ∪ m ∪ m.image (fun x => x - Real.pi) ∪
    m.image (fun x => x + Real.pi)).filter (fun t => -Real.pi ≤ t ∧ t ≤ Real.pi)

set_option maxHeartbeats 1500000 in
lemma sample_mem {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) :
    x ∈ sampleDirections θ ↔ x ∈ directionCuts θ ∨
      ∃ a ∈ directionCuts θ, ∃ b ∈ directionCuts θ,
        a < b ∧ (∀ c ∈ directionCuts θ, ¬(a < c ∧ c < b)) ∧ (a+b)/2 = x := by
  classical
  unfold sampleDirections
  change x ∈ directionCuts θ ∪ (((directionCuts θ).product (directionCuts θ)).filter
    (fun ab => ab.1 < ab.2 ∧ (∀ c ∈ directionCuts θ, ¬ (ab.1 < c ∧ c < ab.2)))).image
    (fun ab => (ab.1 + ab.2) / 2) ↔ _
  simp only [Finset.mem_union, Finset.mem_image, Prod.exists, Finset.mem_filter]
  constructor
  · rintro (h | ⟨a, b, ⟨hp, hab, hg⟩, he⟩)
    · exact Or.inl h
    · obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact Or.inr ⟨a, ha, b, hb, hab, hg, he⟩
  · rintro (h | ⟨a, ha, b, hb, hab, hg, he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, b, ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab, hg⟩, he⟩

lemma cut_bounds {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) (hx : x ∈ directionCuts θ) :
    -Real.pi ≤ x ∧ x ≤ Real.pi := (Finset.mem_filter.mp hx).2

lemma cut_endpoints {n : ℕ} (θ : Fin n → ℝ) :
    -Real.pi ∈ directionCuts θ ∧ Real.pi ∈ directionCuts θ := by
  classical
  have hp : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simp [directionCuts, hp]

lemma cut_gap {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) (hl : -Real.pi ≤ x)
    (hr : x ≤ Real.pi) (hx : x ∉ directionCuts θ) :
    ∃ a ∈ directionCuts θ, ∃ b ∈ directionCuts θ,
      a < x ∧ x < b ∧ (∀ c ∈ directionCuts θ, ¬(a < c ∧ c < b)) := by
  classical
  let lo := (directionCuts θ).filter (· ≤ x)
  let hi := (directionCuts θ).filter (x ≤ ·)
  have hlo : lo.Nonempty := ⟨-Real.pi, Finset.mem_filter.mpr ⟨(cut_endpoints θ).1, hl⟩⟩
  have hhi : hi.Nonempty := ⟨Real.pi, Finset.mem_filter.mpr ⟨(cut_endpoints θ).2, hr⟩⟩
  let a := lo.max' hlo
  let b := hi.min' hhi
  obtain ⟨ha, hax⟩ := Finset.mem_filter.mp (Finset.max'_mem lo hlo)
  obtain ⟨hb, hxb⟩ := Finset.mem_filter.mp (Finset.min'_mem hi hhi)
  refine ⟨a, ha, b, hb, lt_of_le_of_ne hax ?_, lt_of_le_of_ne hxb ?_, ?_⟩
  · intro h; exact hx (h ▸ ha)
  · intro h; exact hx (h.symm ▸ hb)
  · intro c hc h
    rcases le_total c x with hlc | hrc
    · exact h.1.not_ge (Finset.le_max' lo c (Finset.mem_filter.mpr ⟨hc, hlc⟩))
    · exact h.2.not_ge (Finset.min'_le hi c (Finset.mem_filter.mpr ⟨hc, hrc⟩))

lemma cross_cut {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, -Real.pi ≤ θ i ∧ θ i ≤ Real.pi)
    (i j : Fin n) (x : ℝ) (hl : -Real.pi < x) (hr : x < Real.pi)
    (he : Real.cos (θ i - x) = Real.cos (θ j - x)) :
    (∀ y : ℝ, Real.cos (θ i - y) = Real.cos (θ j - y)) ∨ x ∈ directionCuts θ := by
  classical
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp he
  · left
    intro y
    exact Real.cos_eq_cos_iff.mpr ⟨k, Or.inl (by linarith)⟩
  · right
    let m := (θ i + θ j) / 2
    have hm : m ∈ directionMeans θ := Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩
    have hEq : x = m - (k : ℝ) * Real.pi := by dsimp [m]; linarith
    have hmlo : -Real.pi ≤ m := by dsimp [m]; linarith [(hθ i).1, (hθ j).1]
    have hmhi : m ≤ Real.pi := by dsimp [m]; linarith [(hθ i).2, (hθ j).2]
    have hklo : (-2 : ℝ) < (k : ℝ) := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) Real.pi_pos.le]
    have hkhi : (k : ℝ) < 2 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) Real.pi_pos.le]
    have hkl : (-2 : ℤ) < k := by exact_mod_cast hklo
    have hkh : k < (2 : ℤ) := by exact_mod_cast hkhi
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    apply Finset.mem_filter.mpr
    refine ⟨?_, hl.le, hr.le⟩
    rcases hcases with h | h | h
    · have he' : x = m + Real.pi := by rw [hEq, h]; push_cast; ring
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, he'.symm⟩)
    · have he' : x = m := by rw [hEq, h]; simp
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (he' ▸ hm)))
    · have he' : x = m - Real.pi := by rw [hEq, h]; simp
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, he'.symm⟩))

lemma rank_gap {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, -Real.pi ≤ θ i ∧ θ i ≤ Real.pi)
    {a b u v : ℝ} (ha : a ∈ directionCuts θ) (hb : b ∈ directionCuts θ)
    (hg : ∀ c ∈ directionCuts θ, ¬(a < c ∧ c < b))
    (hu : u ∈ Set.Ioo a b) (hv : v ∈ Set.Ioo a b) : rankedLengths θ u = rankedLengths θ v := by
  classical
  funext i
  change ((jointRank (fun j => Real.cos (θ j - u)) i).card : ℝ) + 1 =
    ((jointRank (fun j => Real.cos (θ j - v)) i).card : ℝ) + 1
  have he : jointRank (fun j => Real.cos (θ j - u)) i =
      jointRank (fun j => Real.cos (θ j - v)) i := by
    ext j
    simp only [jointRank_mem]
    by_cases h : ∀ x : ℝ, Real.cos (θ j - x) = Real.cos (θ i - x)
    · simp [h]
    · let f : ℝ → ℝ := fun x => Real.cos (θ j - x) - Real.cos (θ i - x)
      have hf : Continuous f := by fun_prop
      have hn (x : ℝ) (hx : x ∈ Set.Ioo a b) : f x ≠ 0 := by
        intro he
        rcases cross_cut θ hθ j i x ((cut_bounds θ a ha).1.trans_lt hx.1)
          (hx.2.trans_le (cut_bounds θ b hb).2) (sub_eq_zero.mp he) with he' | hc
        · exact h he'
        · exact hg x hc hx
      have hs (s t : ℝ) (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b)
          (hs' : f s < 0) : f t < 0 := by
        by_contra! ht'
        obtain ⟨x, hx, hx0⟩ := isPreconnected_Ioo.intermediate_value hs ht hf.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (f s) (f t) from ⟨hs'.le, ht'⟩)
        exact hn x hx hx0
      have hlt : f u < 0 ↔ f v < 0 := ⟨hs u v hu hv, hs v u hv hu⟩
      have heu : Real.cos (θ j - u) ≠ Real.cos (θ i - u) := fun h' => hn u hu (sub_eq_zero.mpr h')
      have hev : Real.cos (θ j - v) ≠ Real.cos (θ i - v) := fun h' => hn v hv (sub_eq_zero.mpr h')
      simp only [heu, hev, false_and, or_false]
      simpa only [f, sub_lt_zero] using hlt
  rw [he]

lemma sample_rank {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, -Real.pi ≤ θ i ∧ θ i ≤ Real.pi)
    (x : ℝ) (hl : -Real.pi ≤ x) (hr : x ≤ Real.pi) :
    ∃ y ∈ sampleDirections θ, rankedLengths θ x = rankedLengths θ y := by
  classical
  by_cases hx : x ∈ directionCuts θ
  · exact ⟨x, (sample_mem θ x).mpr (Or.inl hx), rfl⟩
  · obtain ⟨a, ha, b, hb, hax, hxb, hg⟩ := cut_gap θ x hl hr hx
    let y := (a + b) / 2
    refine ⟨y, (sample_mem θ y).mpr (Or.inr ⟨a, ha, b, hb, hax.trans hxb, hg, rfl⟩), ?_⟩
    apply rank_gap θ hθ ha hb hg ⟨hax, hxb⟩
    exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩

noncomputable def chainVec {n : ℕ} (θ w : Fin n → ℝ) : ℂ :=
  ⟨∑ i, w i * Real.cos (θ i), ∑ i, w i * Real.sin (θ i)⟩

lemma chainNorm {n : ℕ} (θ w : Fin n → ℝ) :
    endpointDistSq θ w = ‖chainVec θ w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [endpointDistSq, chainVec, Real.cos_sub]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma chainProj {n : ℕ} (θ w : Fin n → ℝ) (t : ℝ) :
    (∑ i, Real.cos (θ i - t) * w i) =
      (chainVec θ w).re * Real.cos t + (chainVec θ w).im * Real.sin t := by
  simp only [chainVec, Real.cos_sub, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma chainProj_arg {n : ℕ} (θ w : Fin n → ℝ) :
    (∑ i, Real.cos (θ i - (chainVec θ w).arg) * w i) = ‖chainVec θ w‖ := by
  rw [chainProj, ← Complex.norm_mul_cos_arg (chainVec θ w), ← Complex.norm_mul_sin_arg (chainVec θ w)]
  linear_combination ‖chainVec θ w‖ * Real.cos_sq_add_sin_sq (chainVec θ w).arg

lemma chainProj_bound {n : ℕ} (θ w : Fin n → ℝ) (t : ℝ) :
    (∑ i, Real.cos (θ i - t) * w i) ≤ ‖chainVec θ w‖ := by
  rw [chainProj, ← Complex.norm_mul_cos_arg (chainVec θ w), ← Complex.norm_mul_sin_arg (chainVec θ w)]
  calc
    _ = ‖chainVec θ w‖ * Real.cos ((chainVec θ w).arg - t) := by rw [Real.cos_sub]; ring
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)

lemma heading_bounds {n : ℕ} (α : Fin (n - 1) → ℝ) (hp : ∀ k, 0 < α k)
    (hs : (∑ k, α k) ≤ Real.pi / 2) (τ : Equiv.Perm (Fin (n - 1))) (i : Fin n) :
    -Real.pi ≤ heading α τ i ∧ heading α τ i ≤ Real.pi := by
  classical
  have h0 : 0 ≤ ∑ k : Fin (n - 1), if k.val < i.val then α (τ k) else 0 := by
    apply Finset.sum_nonneg
    intro k hk
    split_ifs
    · exact (hp _).le
    · exact le_rfl
  have h1 : (∑ k : Fin (n - 1), if k.val < i.val then α (τ k) else 0) ≤ ∑ k, α (τ k) := by
    apply Finset.sum_le_sum
    intro k hk
    split_ifs
    · exact le_rfl
    · exact (hp _).le
  rw [Equiv.sum_comp τ α] at h1
  unfold heading
  split_ifs <;> constructor <;> linarith [Real.pi_pos]

lemma candidate_exists_ge {n : ℕ} (α : Fin (n - 1) → ℝ) (hp : ∀ k, 0 < α k)
    (hs : (∑ k, α k) ≤ Real.pi / 2) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n - 1))) :
    ∃ s ∈ candidateScores (n := n) α, orderingScore α σ τ ≤ s := by
  classical
  let θ : Fin n → ℝ := heading α τ
  let w : Fin n → ℝ := fun i => ((σ i).val : ℝ) + 1
  let t := (chainVec θ w).arg
  obtain ⟨y, hy, hRank⟩ := sample_rank θ (heading_bounds α hp hs τ) t
    (Complex.neg_pi_lt_arg _).le (Complex.arg_le_pi _)
  refine ⟨endpointDistSq θ (rankedLengths θ y), ?_, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ _, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
  · change endpointDistSq θ w ≤ endpointDistSq θ (rankedLengths θ y)
    rw [← hRank, chainNorm, chainNorm]
    have hn : ‖chainVec θ w‖ ≤ ‖chainVec θ (rankedLengths θ t)‖ := calc
      _ = ∑ i, Real.cos (θ i - t) * w i := (chainProj_arg θ w).symm
      _ ≤ ∑ i, Real.cos (θ i - t) * rankedLengths θ t i := projection_max θ t σ
      _ ≤ _ := chainProj_bound θ (rankedLengths θ t) t
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2

lemma candidate_realized {n : ℕ} (α : Fin (n - 1) → ℝ) {s : ℝ}
    (hs : s ∈ candidateScores (n := n) α) :
    ∃ (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n - 1))), orderingScore α σ τ = s := by
  classical
  unfold candidateScores at hs
  obtain ⟨τ, _, ht⟩ := Finset.mem_biUnion.mp hs
  dsimp only at ht
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ht
  let θ : Fin n → ℝ := heading α τ
  exact ⟨rankPermutation (fun i => Real.cos (θ i - t)), τ, rfl⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_117370.main := by
  intro n hn α hp hs σ τ
  constructor
  · intro hmax
    obtain ⟨s, hs', hle⟩ := candidate_exists_ge α hp hs σ τ
    have hub : ∀ s ∈ candidateScores (n := n) α, s ≤ orderingScore α σ τ := by
      intro s hsm
      obtain ⟨σ', τ', rfl⟩ := candidate_realized α hsm
      exact hmax σ' τ'
    have he := hle.antisymm (hub s hs')
    exact ⟨he.symm ▸ hs', hub⟩
  · intro h σ' τ'
    obtain ⟨s, hs', hle⟩ := candidate_exists_ge α hp hs σ' τ'
    exact hle.trans (h.2 hs')
