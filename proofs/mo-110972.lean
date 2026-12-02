import OMAStatements.S_mo_110972

open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
open OMA.S_mo_110972

namespace OMA.JechAux

lemma choose_bound (m n : ℕ) : (m.choose n : ℝ) * (n : ℝ)^n ≤ (3 * m)^n := by
  have hex (j : ℕ) : Real.exp (j : ℝ) = Real.exp 1 ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ, Real.exp_add, ih, pow_succ]
  have hh : (n : ℝ)^n / n.factorial ≤ (3 : ℝ)^n := calc
    _ ≤ Real.exp (n : ℝ) := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
    _ = Real.exp 1 ^ n := hex n
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc
    _ ≤ ((m : ℝ)^n / n.factorial) * (n : ℝ)^n :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div n m) (by positivity)
    _ = (m : ℝ)^n * ((n : ℝ)^n / n.factorial) := by ring
    _ ≤ (m : ℝ)^n * (3 : ℝ)^n := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [mul_pow, mul_comm]

lemma geom_bound (k : ℕ) : (∑ i ∈ Finset.range k, (1/2 : ℝ)^(i+1)) = 1 - (1/2 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

set_option maxHeartbeats 1000000 in
lemma expander {m p k : ℕ} (hp : 0 < p) (hkp : k ≤ p)
    (hk : 18 * m * k ≤ p^2) :
    ∃ f : Fin m → Fin 3 → Fin p, ∀ s : Finset (Fin m), s.card ≤ k →
      s.card ≤ (s.biUnion fun i => Finset.univ.image (f i)).card := by
  let B (s : Finset (Fin m)) (t : Finset (Fin p)) : Finset (Fin m → Fin 3 → Fin p) :=
    Fintype.piFinset fun i => if i ∈ s then Fintype.piFinset fun _ : Fin 3 => t else Finset.univ
  have hB (s : Finset (Fin m)) (t : Finset (Fin p)) :
      (B s t).card = (t.card^3)^s.card * (p^3)^(m-s.card) := by
    simp only [B, Fintype.card_piFinset, apply_ite Finset.card, Finset.card_univ,
      Fintype.card_pi_const, Fintype.card_fin, Finset.prod_const]
    rw [Finset.prod_ite]
    have he : Finset.univ.filter (fun i => i ∈ s) = s := by ext i; simp
    have hd : Finset.univ.filter (fun i => i ∉ s) = Finset.univ \ s := by ext i; simp
    rw [he, hd, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  let U (n : ℕ) := ((Finset.univ : Finset (Fin m)).powersetCard n).product
    ((Finset.univ : Finset (Fin p)).powersetCard n)
  let D (n : ℕ) := (U n).biUnion fun st => B st.1 st.2
  have hD (n : ℕ) : (D n).card ≤ m.choose n * p.choose n * ((n^3)^n * (p^3)^(m-n)) := by
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    calc
      _ = ∑ _st ∈ U n, ((n^3)^n * (p^3)^(m-n)) := by
        apply Finset.sum_congr rfl
        intro st hst
        have hst' := Finset.mem_product.mp hst
        rw [hB, (Finset.mem_powersetCard.mp hst'.1).2, (Finset.mem_powersetCard.mp hst'.2).2]
      _ = _ := by simp [U, Finset.card_powersetCard]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hnD (n : ℕ) (hnk : n ≤ k) :
      ((D n).card : ℝ) / ((p : ℝ)^3)^m ≤ (1/2 : ℝ)^n := by
    by_cases hnm : n ≤ m
    · have hpow : ((p : ℝ)^3)^m = ((p : ℝ)^3)^n * ((p : ℝ)^3)^(m-n) := by
        rw [← pow_add, Nat.add_sub_of_le hnm]
      have hpp (x : ℝ) (l : ℕ) : (x^l)^n = (x^n)^l := by
        rw [← pow_mul x l n, ← pow_mul x n l, Nat.mul_comm l n]
      have hn' : (9*(m:ℝ)*n) / (p:ℝ)^2 ≤ 1/2 := by
        apply (div_le_iff₀ (by positivity)).2
        have hh : 18 * m * n ≤ p ^ 2 := (Nat.mul_le_mul_left _ hnk).trans hk
        have ht : (18 : ℝ) * m * n ≤ (p : ℝ)^2 := by exact_mod_cast hh
        linarith
      calc
        _ ≤ (m.choose n : ℝ) * (p.choose n : ℝ) * (((n : ℝ)^3)^n * ((p : ℝ)^3)^(m-n)) / ((p : ℝ)^3)^m := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast hD n
        _ = ((m.choose n : ℝ) * (n : ℝ)^n) * ((p.choose n : ℝ) * (n : ℝ)^n) * (n : ℝ)^n / ((p : ℝ)^3)^n := by
          rw [hpow, hpp (n : ℝ) 3]
          field_simp <;> ring
        _ ≤ (3 * (m : ℝ))^n * (3 * (p : ℝ))^n * (n : ℝ)^n / ((p : ℝ)^3)^n := by
          gcongr <;> apply choose_bound
        _ = ((9*(m:ℝ)*n) / (p:ℝ)^2)^n := by
          simp only [div_pow, mul_pow]
          rw [hpp (p : ℝ) 3, hpp (p : ℝ) 2, show (9:ℝ)^n = ((3:ℝ)^n)^2 by
            rw [show (9:ℝ) = 3^2 by norm_num, hpp 3 2]]
          field_simp <;> ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hn' _
    · have hz : m.choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hd := hD n
      simp [hz] at hd
      simp [hd]
  let Bad := (Finset.range k).biUnion fun i => D (i+1)
  have hbad : (Bad.card : ℝ) / ((p : ℝ)^3)^m < 1 := calc
    _ ≤ (∑ i ∈ Finset.range k, ((D (i+1)).card : ℝ)) / ((p : ℝ)^3)^m := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (Finset.card_biUnion_le : Bad.card ≤ _)
    _ = ∑ i ∈ Finset.range k, ((D (i+1)).card : ℝ) / ((p : ℝ)^3)^m := Finset.sum_div ..
    _ ≤ ∑ i ∈ Finset.range k, (1/2 : ℝ)^(i+1) :=
      Finset.sum_le_sum fun i hi => hnD (i+1) (Finset.mem_range.mp hi)
    _ < 1 := by rw [geom_bound]; exact sub_lt_self _ (by positivity)
  have hcard : Bad.card < (Finset.univ : Finset (Fin m → Fin 3 → Fin p)).card := by
    simp only [Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]
    have hh := (div_lt_iff₀ (by positivity : (0:ℝ) < ((p:ℝ)^3)^m)).mp hbad
    simpa only [one_mul, ← Nat.cast_pow, Nat.cast_lt] using hh
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨f, fun s hs => ?_⟩
  by_contra! hlo
  let t₀ := s.biUnion fun i => Finset.univ.image (f i)
  obtain ⟨t, hsub, -, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t₀) hlo.le
    (show s.card ≤ (Finset.univ : Finset (Fin p)).card by simpa using hs.trans hkp)
  have hs0 : 0 < s.card := by omega
  apply hf
  apply Finset.mem_biUnion.mpr
  refine ⟨s.card - 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [show s.card - 1 + 1 = s.card by omega]
  apply Finset.mem_biUnion.mpr
  refine ⟨(s,t), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩⟩, ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi : i ∈ s
  · simp only [if_pos hi, Fintype.mem_piFinset]
    intro j
    exact hsub (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
  · simp [hi]

lemma match_small {m p k : ℕ} {L : Fin m → Fin 3 → Fin p}
    (hL : ∀ s : Finset (Fin m), s.card ≤ k → s.card ≤ (s.biUnion fun i => Finset.univ.image (L i)).card)
    (s : Finset (Fin m)) (hs : s.card ≤ k) :
    ∃ f : s → Fin p, Function.Injective f ∧ ∀ i, f i ∈ Set.range (L i.val) := by
  have hf := (Finset.all_card_le_biUnion_card_iff_exists_injective (ι := s)
    (fun i => Finset.univ.image (L i.val))).mp (by
    intro t
    let u := t.image Subtype.val
    have hu : u.card = t.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hsu : u ⊆ s := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.2
    have he : u.biUnion (fun i => Finset.univ.image (L i)) =
        t.biUnion (fun i => Finset.univ.image (L i.val)) := by
      ext j
      simp [u, Finset.mem_biUnion]
    simpa only [hu, he] using hL u ((Finset.card_le_card hsu).trans hs))
  simpa using hf

variable {Ω : Type*}

lemma limsup_finite_union {ι : Type*} [Finite ι] (A : ℕ → ι → Set Ω) :
    limsup (fun n => ⋃ i, A n i) atTop = ⋃ i, limsup (fun n => A n i) atTop := by
  simp_rw [limsup_eq_iInf_iSup_of_nat]
  change (⋂ n, ⋃ j, ⋃ (_ : j ≥ n), ⋃ i, A j i) = ⋃ i, ⋂ n, ⋃ j, ⋃ (_ : j ≥ n), A j i
  ext x
  simp only [mem_iInter, mem_iUnion]
  constructor
  · intro h
    by_contra! hn
    choose N hN using hn
    letI := Fintype.ofFinite ι
    obtain ⟨j, hj, i, hx⟩ := h (Finset.univ.sup N)
    exact hN i j ((Finset.le_sup (Finset.mem_univ i)).trans hj) hx
  · rintro ⟨i, hi⟩ m
    obtain ⟨n, hn, hx⟩ := hi m
    exact ⟨n, hn, i, hx⟩

noncomputable def pattern {ι : Type*} [Fintype ι] (A : ι → Set Ω) (x : Ω) : Finset ι :=
  Finset.univ.filter fun i => x ∈ A i

lemma pattern_count {ι : Type*} [Fintype ι] (A : ι → Set Ω) (x : Ω) :
    (pattern A x).card = ∑ i, if x ∈ A i then 1 else 0 := by
  simp [pattern, Finset.sum_boole]

lemma bounded_antichain {I : Set (Set Ω)} (C : Set (Set Ω)) (k : ℕ)
    (hb : ∀ A : Fin (k+1) → Set Ω, (∀ i, A i ∈ C) → ¬Pairwise (fun i j => A i ∩ A j ∈ I))
    {ι : Type*} [Fintype ι] (A : ι → Set Ω) (hd : Pairwise fun i j => A i ∩ A j ∈ I) :
    (Finset.univ.filter fun i => A i ∈ C).card ≤ k := by
  classical
  by_contra! hk
  let s := Finset.univ.filter fun i => A i ∈ C
  have h : Fintype.card (Fin (k+1)) ≤ Fintype.card s := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact Nat.succ_le_of_lt hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact hb (fun j => A (e j).1) (fun j => (Finset.mem_filter.mp (e j).2).2)
    fun i j hij => hd (fun he => hij (e.injective (Subtype.ext he)))

variable [MeasurableSpace Ω]

lemma meas_limsup {A : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (A n)) :
    MeasurableSet (limsup A atTop) := by
  rw [limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hm n

lemma ideal_iUnion {I : Set (Set Ω)} (hI : IsProperSigmaIdeal I) {ι : Type*}
    [Countable ι] (A : ι → Set Ω) (hA : ∀ i, A i ∈ I) : (⋃ i, A i) ∈ I := by
  cases isEmpty_or_nonempty ι with
  | inl h => letI := h; simpa using hI.2.1
  | inr h =>
    letI := h
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    rw [← hf.iUnion_comp A]
    exact hI.2.2.2.2 _ fun n => hA (f n)

lemma ideal_union {I : Set (Set Ω)} (hI : IsProperSigmaIdeal I) {J K : Set Ω}
    (hJ : J ∈ I) (hK : K ∈ I) : J ∪ K ∈ I := by
  let A (i : ℕ) := if i = 0 then J else K
  have hA : (⋃ i, A i) ∈ I := hI.2.2.2.2 _ fun i => by by_cases hi : i = 0 <;> simp [A, hi, hJ, hK]
  apply hI.2.2.2.1 _ _ ((hI.1 _ hJ).union (hI.1 _ hK)) _ hA
  intro x hx
  rcases hx with hx | hx
  · exact mem_iUnion.mpr ⟨0, by simpa [A]⟩
  · exact mem_iUnion.mpr ⟨1, by simpa [A]⟩

lemma grade {I : Set (Set Ω)} (hI : IsProperSigmaIdeal I) (C : ℕ → Set (Set Ω))
    (hd : ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → (∀ n, A n ∉ C n) → limsup A atTop ∈ I)
    (he : ∀ (n : ℕ) (A : ℕ → Set Ω), (∀ k, MeasurableSet (A k)) → limsup A atTop ∈ I →
      ∃ m : ℕ, ∀ k ≥ m, A k ∉ C n)
    (n : ℕ) : ∃ m : ℕ, ∀ A : Fin 3 → Set Ω, (∀ j, MeasurableSet (A j)) →
      (⋃ j, A j) ∈ C n → ∃ j, A j ∈ C m := by
  classical
  by_contra! hn
  choose A hm hCn hCm using hn
  have hlim : limsup (fun n => ⋃ j, A n j) atTop ∈ I := by
    rw [limsup_finite_union]
    exact ideal_iUnion hI _ fun j => hd _ (fun k => hm k j) fun k => hCm k j
  obtain ⟨m, hm'⟩ := he n _ (fun k => MeasurableSet.iUnion (hm k)) hlim
  exact hm' m le_rfl (hCn m)

lemma pattern_meas {ι : Type*} [Fintype ι] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (s : Finset ι) : MeasurableSet {x | pattern A x = s} := by
  classical
  have he : {x | pattern A x = s} = ⋂ i, if i ∈ s then A i else (A i)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff, pattern, Finset.mem_filter,
      Finset.mem_univ, true_and]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ s <;> simp [hi]
  rw [he]
  exact MeasurableSet.iInter fun i => by split; exact hA i; exact (hA i).compl

lemma depth_meas {ι : Type*} [Fintype ι] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (P : ℕ → Prop) : MeasurableSet {x | P (pattern A x).card} := by
  have he : {x | P (pattern A x).card} = ⋃ s : Finset ι, ⋃ (_ : P s.card), {x | pattern A x = s} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact hs
  rw [he]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => pattern_meas hA s

set_option maxHeartbeats 1000000 in
lemma packing {I C D : Set (Set Ω)} (hI : IsProperSigmaIdeal I)
    (hsat : ∀ E F : Set Ω, MeasurableSet E → MeasurableSet F → symmDiff E F ∈ I → (E ∈ C ↔ F ∈ C))
    (hg : ∀ A : Fin 3 → Set Ω, (∀ j, MeasurableSet (A j)) → (⋃ j, A j) ∈ C → ∃ j, A j ∈ D)
    {K : ℕ} (hb : ∀ A : Fin (K+1) → Set Ω, (∀ i, A i ∈ D) → ¬Pairwise (fun i j => A i ∩ A j ∈ I))
    {ι : Type*} [Fintype ι] {p k : ℕ} (hc : p * K < Fintype.card ι)
    (L : ι → Fin 3 → Fin p)
    (hL : ∀ s : Finset ι, s.card ≤ k → ∃ f : s → Fin p, Function.Injective f ∧ ∀ i, f i ∈ Set.range (L i.val))
    (A : ι → Set Ω) (hA : ∀ i, A i ∈ C) (hm : ∀ i, MeasurableSet (A i)) :
    {x | k < (pattern A x).card} ∉ I := by
  classical
  intro hbad
  let Small := {s : Finset ι // s.card ≤ k}
  have hh (s : Small) := hL s.1 s.2
  choose f hfi hfm using hh
  let B (i : ι) (j : Fin p) : Set Ω := ⋃ s : Small, ⋃ hi : i ∈ s.val,
    ⋃ (_ : f s ⟨i, hi⟩ = j), {x | pattern A x = s.val}
  have hBm (i : ι) (j : Fin p) : MeasurableSet (B i j) :=
    MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => pattern_meas hm s.1
  have hd (j : Fin p) : Pairwise fun i i' => B i j ∩ B i' j ∈ I := by
    intro i i' hne
    suffices B i j ∩ B i' j = ∅ by rw [this]; exact hI.2.1
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [B, mem_inter_iff, mem_iUnion, mem_ofPred_eq] at hx
    obtain ⟨⟨s, hi, hj, hs⟩, ⟨t, hi', hj', ht⟩⟩ := hx
    obtain rfl : s = t := Subtype.ext (hs.symm.trans ht)
    exact hne (congrArg Subtype.val (hfi s (hj.trans hj'.symm)))
  let Z : Set Ω := {x | k < (pattern A x).card}
  have hZ : MeasurableSet Z := depth_meas hm (k < ·)
  have he (i : ι) : (⋃ t : Fin 3, B i (L i t)) = A i \ Z := by
    ext x
    simp only [B, mem_iUnion, Set.mem_sdiff, Z, mem_ofPred_eq, not_lt]
    constructor
    · rintro ⟨t, s, hi, _, hs⟩
      refine ⟨?_, hs ▸ s.2⟩
      rw [← hs] at hi
      exact (Finset.mem_filter.mp hi).2
    · rintro ⟨hi, hk⟩
      let s : Small := ⟨pattern A x, hk⟩
      let ii : (s.val : Finset ι) := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      obtain ⟨t, ht⟩ := hfm s ii
      exact ⟨t, s, ii.2, ht.symm, rfl⟩
  have hchoose (i : ι) : ∃ j, B i j ∈ D := by
    have hc' : A i \ Z ∈ C := by
      apply (hsat _ _ (hm i) ((hm i).diff hZ) ?_).mp (hA i)
      exact hI.2.2.2.1 _ _ ((hm i).symmDiff ((hm i).diff hZ)) (by
        intro x hx
        change x ∈ (A i \ (A i \ Z)) ∪ ((A i \ Z) \ A i) at hx
        by_contra hn
        exact hx.elim (fun h => h.2 ⟨h.1, hn⟩) (fun h => h.2 h.1.1)) hbad
    obtain ⟨t, ht⟩ := hg (fun t => B i (L i t)) (fun _ => hBm ..) (he i ▸ hc')
    exact ⟨_, ht⟩
  let T (j : Fin p) : Finset ι := Finset.univ.filter fun i => B i j ∈ D
  have hu : Finset.univ.biUnion T = Finset.univ := by
    ext i
    obtain ⟨j, hj⟩ := hchoose i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hh' : Fintype.card ι ≤ p * K := calc
    _ = (Finset.univ.biUnion T).card := by simp [hu]
    _ ≤ ∑ j, (T j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin p, K := Finset.sum_le_sum fun j _ => bounded_antichain D K hb _ (hd j)
    _ = _ := by simp
  exact hc.not_ge hh'

set_option maxHeartbeats 1000000 in
lemma depth_large {I C D : Set (Set Ω)} (hI : IsProperSigmaIdeal I)
    (hm : ∀ E ∈ C, MeasurableSet E)
    (hsat : ∀ E F : Set Ω, MeasurableSet E → MeasurableSet F → symmDiff E F ∈ I → (E ∈ C ↔ F ∈ C))
    (hg : ∀ A : Fin 3 → Set Ω, (∀ j, MeasurableSet (A j)) → (⋃ j, A j) ∈ C → ∃ j, A j ∈ D)
    {K : ℕ} (hb : ∀ A : Fin (K+1) → Set Ω, (∀ i, A i ∈ D) → ¬Pairwise (fun i j => A i ∩ A j ∈ I))
    {ι : Type} [Fintype ι] [Nonempty ι] (A : ι → Set Ω) (hA : ∀ i, A i ∈ C) :
    {x | Fintype.card ι < (18*(K+1)^2) * (pattern A x).card} ∉ I := by
  classical
  let k := Fintype.card ι
  let d := K+1
  let L := 18*d^2
  let p := 18*d*k
  let m := Fintype.card (ι × Fin L)
  have hk : 0 < k := Fintype.card_pos
  have hp : 0 < p := by dsimp [p,d]; positivity
  have hcard : m = k*L := by simp [m,k]
  have hkp : k ≤ p := by
    simpa [p] using Nat.mul_le_mul_right k (show 1 ≤ 18*d by dsimp [d]; omega)
  have hsize : 18*m*k = p^2 := by rw [hcard]; dsimp [L,p]; ring
  have hlt : p*K < m := by
    have he : p*d = m := by rw [hcard]; dsimp [L,p]; ring
    exact he ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) hp
  obtain ⟨f,hf⟩ := expander hp hkp hsize.le
  let e := Fintype.equivFin (ι × Fin L)
  let A' (i : Fin m) := A (e.symm i).1
  have hh := packing hI hsat hg hb (by simpa using hlt) f (match_small hf) A'
    (fun i => hA (e.symm i).1) (fun i => hm _ (hA (e.symm i).1))
  change {x | k < L * (pattern A x).card} ∉ I
  suffices hs : {x | k < (pattern A' x).card} = {x | k < L * (pattern A x).card} by rwa [← hs]
  ext x
  have hpat : (pattern A' x).card = L * (pattern A x).card := by
    simp only [pattern_count]
    calc
      (∑ i : Fin m, if x ∈ A' i then 1 else 0) = ∑ i : ι × Fin L, if x ∈ A i.1 then 1 else 0 := by
        symm
        apply Fintype.sum_equiv e
        intro i
        simp [A']
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : x ∈ A i <;> simp [hi]
  simp only [mem_ofPred_eq, hpat]

noncomputable def ind (E : Set Ω) (x : Ω) : ℝ := if x ∈ E then 1 else 0

set_option maxHeartbeats 1000000 in
lemma weighted {I C : Set (Set Ω)} (hI : IsProperSigmaIdeal I)
    (hm : ∀ E ∈ C, MeasurableSet E) {L : ℕ} (hL : 0 < L)
    (hdep : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (A : ι → Set Ω), (∀ i, A i ∈ C) →
      {x | Fintype.card ι < L * (pattern A x).card} ∉ I)
    (n : ℕ) (A : Fin n → Set Ω) (w : Fin n → ℝ≥0) (J : Set Ω)
    (hA : ∀ i, A i ∈ C) (hJ : J ∈ I) :
    ∃ x ∉ J, 0 ≤ ∑ i, (w i : ℝ) * (ind (A i) x - (1 : ℝ)/(2*L)) := by
  classical
  let W : ℝ := ∑ i, (w i : ℝ)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => (w i).coe_nonneg
  by_cases hW : W = 0
  · have he : ∃ x, x ∉ J := by
      by_contra! h
      exact hI.2.2.1 (hI.2.2.2.1 _ _ MeasurableSet.univ (fun x _ => h x) hJ)
    obtain ⟨x,hx⟩ := he
    refine ⟨x, hx, ?_⟩
    have hz (i : Fin n) : (w i : ℝ) = 0 := le_antisymm (hW ▸ Finset.single_le_sum
      (f := fun i => (w i : ℝ)) (fun i _ => (w i).coe_nonneg) (Finset.mem_univ i)) (w i).coe_nonneg
    simp [hz]
  have hWp := lt_of_le_of_ne hW0 (Ne.symm hW)
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (2 * n / W)
  have hMn : (2 : ℝ) * n < (M : ℝ) * W := (div_lt_iff₀ hWp).mp hM
  have hMpos : 0 < (M : ℝ) := lt_of_not_ge fun hh => by nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hW0]
  let a (i : Fin n) := ⌊(M : ℝ) * w i⌋₊
  have hal (i : Fin n) : ((a i : ℕ) : ℝ) ≤ M * w i := Nat.floor_le (by positivity)
  have hau (i : Fin n) : (M : ℝ) * w i ≤ (a i : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hsum : (M : ℝ) * W ≤ (∑ i, (a i : ℝ)) + n := by
    simpa [W, Finset.mul_sum, Finset.sum_add_distrib] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hau i)
  let ι := Σ i : Fin n, Fin (a i)
  have hcard : Fintype.card ι = ∑ i, a i := by simp [ι, Fintype.card_sigma]
  have hcard' : (Fintype.card ι : ℝ) = ∑ i, (a i : ℝ) := by exact_mod_cast hcard
  have hmid : (M : ℝ) * W / 2 < (Fintype.card ι : ℝ) := by rw [hcard']; linarith
  have hcpos : 0 < Fintype.card ι := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ) < (M:ℝ)*W/2) hmid)
  letI : Nonempty ι := Fintype.card_pos_iff.mp hcpos
  let A' (i : ι) := A i.1
  have hbig := hdep A' (fun i => hA i.1)
  have hx : ∃ x ∉ J, Fintype.card ι < L * (pattern A' x).card := by
    by_contra! h
    exact hbig (hI.2.2.2.1 _ _ (depth_meas (A := A') (fun i : ι => hm _ (hA i.1)) (fun t => Fintype.card ι < L*t))
      (fun x hx => by by_contra hn; exact (h x hn).not_gt hx) hJ)
  obtain ⟨x,hx,hh⟩ := hx
  refine ⟨x, hx, ?_⟩
  have hh' : (Fintype.card ι : ℝ) < (L : ℝ) * (pattern A' x).card := by exact_mod_cast hh
  have hps : ((pattern A' x).card : ℝ) = ∑ i, (a i : ℝ) * ind (A i) x := by
    rw [pattern_count, Nat.cast_sum, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : x ∈ A i <;> simp [A', ind, hh]
  have hu : ((pattern A' x).card : ℝ) ≤ (M : ℝ) * ∑ i, (w i : ℝ) * ind (A i) x := by
    rw [hps, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hal i) (by by_cases hh : x ∈ A i <;> simp [ind, hh])
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hfinal : W * (1 / (2 * (L : ℝ))) ≤ ∑ i, (w i : ℝ) * ind (A i) x := by
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).2
    apply le_of_lt
    apply lt_of_mul_lt_mul_left _ hMpos.le
    have ht := (hmid.trans hh').trans_le (mul_le_mul_of_nonneg_left hu hLp.le)
    nlinarith only [ht]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  exact sub_nonneg.mpr hfinal

def bdd (Ω : Type*) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | ∃ M : ℝ, ∀ x, |f x| ≤ M}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (ha x) (hb x))⟩
  smul_mem' := by
    rintro a f ⟨b, hb⟩
    refine ⟨|a| * b, fun x => ?_⟩
    change |a * f x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

def bconst (a : ℝ) : bdd Ω := ⟨fun _ => a, ⟨|a|, fun _ => le_rfl⟩⟩

noncomputable def bind (E : Set Ω) : bdd Ω := ⟨ind E, ⟨1, fun x => by by_cases hx : x ∈ E <;> simp [ind, hx]⟩⟩

set_option maxHeartbeats 1000000 in
lemma charge_of_weighted {I C : Set (Set Ω)} (hI : IsProperSigmaIdeal I) (δ : ℝ)
    (hw : ∀ (n : ℕ) (A : Fin n → Set Ω) (w : Fin n → ℝ≥0) (J : Set Ω),
      (∀ i, A i ∈ C) → J ∈ I → ∃ x ∉ J, 0 ≤ ∑ i, (w i : ℝ) * (ind (A i) x - δ)) :
    ∃ m : Set Ω → ℝ,
      m ∅ = 0 ∧ m univ = 1 ∧ (∀ s, 0 ≤ m s) ∧ (∀ s ∈ I, m s = 0) ∧
      (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧ (∀ s ∈ C, δ ≤ m s) := by
  classical
  obtain ⟨a, _⟩ := hw 0 Fin.elim0 Fin.elim0 ∅ (fun i => Fin.elim0 i) hI.2.1
  let P (v : bdd Ω) : Prop := ∃ (n : ℕ) (A : Fin n → Set Ω) (w : Fin n → ℝ≥0) (J : Set Ω),
    (∀ i, A i ∈ C) ∧ J ∈ I ∧ ∀ x ∉ J, (∑ i, (w i : ℝ) * (ind (A i) x - δ)) ≤ v.val x
  have hpos (v : bdd Ω) (J : Set Ω) (hj : J ∈ I) (hv : ∀ x ∉ J, 0 ≤ v.val x) : P v := by
    refine ⟨0, Fin.elim0, Fin.elim0, J, fun i => Fin.elim0 i, hj, fun x hx => ?_⟩
    simpa using hv x hx
  have hcneg (c : ℝ) : P (bconst (Ω := Ω) c) → 0 ≤ c := by
    rintro ⟨n, A, w, J, hA, hJ, h⟩
    obtain ⟨x, hx, hh⟩ := hw n A w J hA hJ
    exact hh.trans (h x hx)
  let cone : PointedCone ℝ (bdd Ω) :=
    { carrier := {v | P v}
      zero_mem' := hpos 0 ∅ hI.2.1 fun _ _ => le_rfl
      add_mem' := by
        rintro v u ⟨n, A, w, J, hA, hJ, hv⟩ ⟨m, B, z, K, hB, hK, hu⟩
        refine ⟨n+m, Fin.append A B, Fin.append w z, J ∪ K, ?_, ideal_union hI hJ hK, ?_⟩
        · intro i
          refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · simpa only [Fin.append_left] using hA i
          · simpa only [Fin.append_right] using hB i
        · intro x hx
          have h := not_or.mp hx
          change (∑ i, ((Fin.append w z i : ℝ≥0) : ℝ) * (ind (Fin.append A B i) x - δ)) ≤ v.val x + u.val x
          simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] using add_le_add (hv x h.1) (hu x h.2)
      smul_mem' := by
        rintro c v ⟨n, A, w, J, hA, hJ, hv⟩
        let t : ℝ≥0 := ⟨c.val,c.property⟩
        refine ⟨n, A, fun i => t * w i, J, hA, hJ, fun x hx => ?_⟩
        change (∑ i, ((t * w i : ℝ≥0) : ℝ) * (ind (A i) x - δ)) ≤ (t : ℝ) * v.val x
        simp only [NNReal.coe_mul, mul_assoc, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hv x hx) t.coe_nonneg }
  let line := Submodule.span ℝ ({bconst (Ω := Ω) 1} : Set (bdd Ω))
  let ev : bdd Ω →ₗ[ℝ] ℝ := (LinearMap.proj a).comp (bdd Ω).subtype
  let e := ev.toPMap line
  have hl (c : ℝ) : bconst (Ω := Ω) c ∈ line := by
    apply Submodule.mem_span_singleton.mpr
    exact ⟨c, Subtype.ext (funext fun _ => mul_one c)⟩
  have hxline (x : bdd Ω) (hx : x ∈ line) : ∃ c : ℝ, x = bconst c := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨c, hc.symm.trans (Subtype.ext (funext fun _ => mul_one c))⟩
  obtain ⟨g, hg, hposg⟩ := riesz_extension cone e (by
    intro x hx
    obtain ⟨c, hc⟩ := hxline x.val x.property
    change 0 ≤ x.val.val a
    rw [hc]
    exact hcneg c (hc ▸ hx)) (by
      intro y
      obtain ⟨M, hM⟩ := y.property
      refine ⟨⟨bconst M, hl M⟩, hpos _ ∅ hI.2.1 fun x _ => ?_⟩
      change 0 ≤ M + y.val x
      linarith [(abs_le.mp (hM x)).1])
  have hgconst (c : ℝ) : g (bconst c) = c := hg ⟨bconst c, hl c⟩
  let m (E : Set Ω) := g (bind E)
  have hzero : bind (∅ : Set Ω) = 0 := by apply Subtype.ext; funext x; simp [bind, ind]
  have hone : bind (univ : Set Ω) = bconst 1 := by apply Subtype.ext; funext x; simp [bind, bconst, ind]
  refine ⟨m, by simp [m, hzero], by simp [m, hone, hgconst], ?_, ?_, ?_, ?_⟩
  · intro s
    apply hposg (bind s)
    apply hpos _ ∅ hI.2.1
    intro x _
    change 0 ≤ ind s x
    by_cases hx : x ∈ s <;> simp [ind, hx]
  · intro s hs
    apply le_antisymm _ (hposg (bind s) (hpos _ s hs fun x hx => by simp [bind, ind, hx]))
    suffices 0 ≤ g (-bind s) by simpa [m] using this
    exact hposg _ (hpos _ s hs fun x hx => by change 0 ≤ - ind s x; simp [ind, hx])
  · intro s t hd
    change g (bind (s ∪ t)) = g (bind s) + g (bind t)
    rw [← map_add]
    congr 1
    apply Subtype.ext
    funext x
    change ind (s ∪ t) x = ind s x + ind t x
    by_cases hs : x ∈ s
    · have ht : x ∉ t := fun ht => Set.disjoint_left.mp hd hs ht
      simp [ind, hs, ht]
    · simp [ind, hs]
  · intro s hs
    have hp : P (bind s - bconst δ) := ⟨1, fun _ => s, fun _ => 1, ∅, fun _ => hs, hI.2.1,
      fun x _ => by change (∑ i : Fin 1, ((1:ℝ≥0):ℝ) * (ind s x - δ)) ≤ ind s x - δ; simp⟩
    have hh := hposg _ hp
    rw [map_sub, hgconst] at hh
    exact sub_nonneg.mp hh

set_option maxHeartbeats 1000000 in
lemma measure_from_charge {I C D : Set (Set Ω)} (hI : IsProperSigmaIdeal I)
    (hC : ∀ E ∈ C, MeasurableSet E) (hd0 : (∅ : Set Ω) ∉ D)
    (hg : ∀ A : Fin 3 → Set Ω, (∀ j, MeasurableSet (A j)) → (⋃ j, A j) ∈ C → ∃ j, A j ∈ D)
    (ht : ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → limsup A atTop ∈ I →
      ∃ m : ℕ, ∀ k ≥ m, A k ∉ D)
    (m : Set Ω → ℝ) (h0 : m ∅ = 0) (h1 : m univ = 1) (hn : ∀ E, 0 ≤ m E)
    (hnull : ∀ E ∈ I, m E = 0) (ha : ∀ E F, Disjoint E F → m (E ∪ F) = m E + m F)
    (δ : ℝ) (hδ : 0 < δ) (hd : ∀ E ∈ D, δ ≤ m E) :
    ∃ ν : Measure Ω, ν univ ≤ 1 ∧ (∀ E ∈ I, ν E = 0) ∧ ∀ E ∈ C, 0 < ν E := by
  classical
  let w (E : Set Ω) : ℝ≥0∞ := if MeasurableSet E then ENNReal.ofReal (m E) else ⊤
  have wz : w ∅ = 0 := by simp [w, h0]
  have wadd (E F : Set Ω) (hE : MeasurableSet E) (hF : MeasurableSet F) (hdis : Disjoint E F) :
      w (E ∪ F) = w E + w F := by
    simp [w, hE, hF, hE.union hF, ha E F hdis, ENNReal.ofReal_add (hn E) (hn F)]
  let o := OuterMeasure.ofFunction w wz
  have hcar : ‹MeasurableSpace Ω› ≤ o.caratheodory := by
    intro E hE
    apply OuterMeasure.ofFunction_caratheodory
    intro F
    by_cases hF : MeasurableSet F
    · rw [← wadd _ _ (hF.inter hE) (hF.diff hE) (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2)]
      have he : (F ∩ E) ∪ (F \ E) = F := by ext x; simp
      rw [he]
    · simp [w, hF]
  let ν := o.toMeasure hcar
  have hle (E : Set Ω) (hE : MeasurableSet E) : ν E ≤ w E := by
    change o.toMeasure hcar E ≤ _
    rw [toMeasure_apply _ _ hE]
    exact OuterMeasure.ofFunction_le _
  refine ⟨ν, (hle univ MeasurableSet.univ).trans_eq (by simp [w, h1]), ?_, ?_⟩
  · intro E hE
    apply le_antisymm _ bot_le
    exact (hle E (hI.1 _ hE)).trans_eq (by simp [w, hI.1 _ hE, hnull E hE])
  · intro E hE
    have hm := hC E hE
    apply (ENNReal.ofReal_pos.mpr hδ).trans_le
    change ENNReal.ofReal δ ≤ o.toMeasure hcar E
    rw [toMeasure_apply _ _ hm]
    change ENNReal.ofReal δ ≤ OuterMeasure.ofFunction w wz E
    rw [OuterMeasure.ofFunction_eq_iInf_mem w wz (P := MeasurableSet) (fun s hs => if_neg hs) E]
    refine le_iInf fun T => le_iInf fun hT => le_iInf fun hcov => ?_
    let S (n : ℕ) := ⋃ i ∈ Finset.range n, T i
    let R (n : ℕ) := E \ S n
    have hS (n : ℕ) : MeasurableSet (S n) := MeasurableSet.biUnion (Finset.finite_toSet _).countable fun i _ => hT i
    have hR (n : ℕ) : MeasurableSet (R n) := hm.diff (hS n)
    have hR0 : limsup R atTop = ∅ := by
      rw [limsup_eq_iInf_iSup_of_nat]
      change (⋂ n, ⋃ i, ⋃ (_ : i ≥ n), R i) = ∅
      ext x
      simp only [mem_iInter, mem_iUnion, mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨i, _, hi⟩ := hx 0
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov hi.1)
      obtain ⟨j, hj, hRj⟩ := hx (k+1)
      exact hRj.2 (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩⟩)
    obtain ⟨n, hn'⟩ := ht R hR (hR0.symm ▸ hI.2.1)
    let A : Fin 3 → Set Ω := ![E ∩ S n, R n, ∅]
    have hAm (j : Fin 3) : MeasurableSet (A j) := by
      fin_cases j
      · exact hm.inter (hS n)
      · exact hR n
      · exact MeasurableSet.empty
    have hAu : (⋃ j, A j) = E := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        fin_cases j
        · exact (show x ∈ E ∩ S n from hj).1
        · exact (show x ∈ R n from hj).1
        · exact False.elim (show x ∈ (∅ : Set Ω) from hj)
      · intro hx
        by_cases hs : x ∈ S n
        · exact mem_iUnion.mpr ⟨0, show x ∈ E ∩ S n from ⟨hx,hs⟩⟩
        · exact mem_iUnion.mpr ⟨1, show x ∈ R n from ⟨hx,hs⟩⟩
    obtain ⟨j, hj⟩ := hg A hAm (hAu.symm ▸ hE)
    have hD : E ∩ S n ∈ D := by
      fin_cases j
      · exact hj
      · exact (hn' n le_rfl hj).elim
      · exact (hd0 hj).elim
    have hdis (U V : Set Ω) : Disjoint U (V \ U) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
    have hwle (U V : Set Ω) (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V) : w U ≤ w V := by
      have he := wadd _ _ hU (hV.diff hU) (hdis U V)
      rw [Set.union_sdiff_cancel hUV] at he
      rw [he]
      exact le_self_add
    have hsub (U V : Set Ω) (hU : MeasurableSet U) (hV : MeasurableSet V) : w (U ∪ V) ≤ w U + w V := by
      have he := wadd _ _ hU (hV.diff hU) (hdis U V)
      rw [Set.union_sdiff_self] at he
      rw [he]
      exact add_le_add le_rfl (hwle _ _ (hV.diff hU) hV Set.sdiff_subset)
    have hsbound (i : ℕ) : w (S i) ≤ ∑ j ∈ Finset.range i, w (T j) := by
      induction i with
      | zero => simp [S, wz]
      | succ i ih =>
        have he : S (i+1) = S i ∪ T i := by
          ext x
          simp only [S, mem_iUnion, Finset.mem_range, mem_union]
          constructor
          · rintro ⟨j,hj,hx⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
            · exact Or.inl ⟨j,h,hx⟩
            · exact Or.inr hx
          · rintro (⟨j,hj,hx⟩ | hx)
            · exact ⟨j, by omega, hx⟩
            · exact ⟨i, Nat.lt_succ_self _, hx⟩
        rw [he, Finset.sum_range_succ]
        exact (hsub _ _ (hS i) (hT i)).trans (add_le_add ih le_rfl)
    calc
      ENNReal.ofReal δ ≤ w (E ∩ S n) := by
        simpa only [w, if_pos (hm.inter (hS n))] using ENNReal.ofReal_le_ofReal (hd _ hD)
      _ ≤ w (S n) := hwle _ _ (hm.inter (hS n)) (hS n) Set.inter_subset_right
      _ ≤ ∑ j ∈ Finset.range n, w (T j) := hsbound n
      _ ≤ ∑' j, w (T j) := ENNReal.sum_le_tsum _

lemma backward {I : Set (Set Ω)} (hI : IsProperSigmaIdeal I) (hJ : JechCondition I) :
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ ∀ E : Set Ω, MeasurableSet E → (μ E = 0 ↔ E ∈ I) := by
  classical
  obtain ⟨C,K,hcov,hsat,hK,hd,he⟩ := hJ
  have hin (n : ℕ) (E : Set Ω) (hE : E ∈ C n) : MeasurableSet E ∧ E ∉ I := by
    change E ∈ {E : Set Ω | MeasurableSet E ∧ E ∉ I}
    rw [← hcov]
    exact mem_iUnion.mpr ⟨n,hE⟩
  have hcover (E : Set Ω) (hE : MeasurableSet E) (hn : E ∉ I) : ∃ n, E ∈ C n := by
    apply mem_iUnion.mp
    rw [hcov]
    exact ⟨hE,hn⟩
  choose t ht using grade hI C hd he
  have hmeas (n : ℕ) : ∃ ν : Measure Ω, ν univ ≤ 1 ∧ (∀ E ∈ I, ν E = 0) ∧ ∀ E ∈ C n, 0 < ν E := by
    let j := t n
    let L : ℕ := 18 * (K (t j)+1)^2
    have hLp : 0 < L := by dsimp [L]; positivity
    let δ : ℝ := 1/(2*(L:ℝ))
    have hδ : 0 < δ := by
      have hl : (0:ℝ) < L := by exact_mod_cast hLp
      dsimp [δ]; positivity
    obtain ⟨m,h0,h1,hm,hn,ha,hl⟩ := charge_of_weighted hI δ
      (weighted hI (fun E hE => (hin j E hE).1) hLp
        (depth_large hI (fun E hE => (hin j E hE).1) (hsat j) (ht j) (hK (t j))))
    exact measure_from_charge hI (fun E hE => (hin n E hE).1) (fun h => (hin j ∅ h).2 hI.2.1)
      (ht n) (he j) m h0 h1 hm hn ha δ hδ hl
  choose ν hν hnull hpos using hmeas
  let r (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ n
  have hr (n : ℕ) : 0 < r n := ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _
  let μ₀ := Measure.sum fun n => r n • ν n
  have hsum (E : Set Ω) (hE : MeasurableSet E) : μ₀ E = ∑' n, r n * ν n E := by
    rw [Measure.sum_apply _ hE]
    simp [Measure.smul_apply]
  have hfin : μ₀ univ ≠ ⊤ := by
    rw [hsum _ MeasurableSet.univ]
    apply ne_top_of_le_ne_top (show (2 : ℝ≥0∞) ≠ ⊤ by simp)
    rw [← ENNReal.tsum_geometric_two]
    apply ENNReal.tsum_le_tsum
    intro n
    calc
      _ ≤ r n * 1 := by gcongr; exact hν n
      _ = _ := mul_one _
  have hpos₀ (E : Set Ω) (hE : MeasurableSet E) (hEI : E ∉ I) : 0 < μ₀ E := by
    obtain ⟨n,hn⟩ := hcover E hE hEI
    rw [hsum E hE]
    exact (ENNReal.mul_pos (hr n).ne' (hpos n E hn).ne').trans_le (ENNReal.le_tsum n)
  have h0pos := hpos₀ univ MeasurableSet.univ hI.2.2.1
  let μ := (μ₀ univ)⁻¹ • μ₀
  refine ⟨μ, ⟨?_⟩, fun E hE => ⟨?_, ?_⟩⟩
  · change μ univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0pos.ne' hfin]
  · intro hz
    by_contra hEI
    have hp : 0 < μ E := by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hfin) (hpos₀ E hE hEI).ne'
    exact hp.ne' hz
  · intro hEI
    rw [Measure.smul_apply, smul_eq_mul, hsum E hE]
    simp [hnull _ _ hEI]

lemma forward (μ : Measure Ω) [IsProbabilityMeasure μ] :
    JechCondition {E : Set Ω | MeasurableSet E ∧ μ E = 0} := by
  let r : ℝ≥0∞ := 2⁻¹
  have hr : r < 1 := by dsimp [r]; norm_num
  have hp (n : ℕ) : 0 < r ^ n := ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _
  let C : ℕ → Set (Set Ω) := fun n => {E | MeasurableSet E ∧ r ^ n ≤ μ E}
  refine ⟨C, fun n => 2 ^ n, ?_, ?_, ?_, ?_, ?_⟩
  · ext E
    simp only [mem_iUnion, C, mem_ofPred_eq, not_and]
    constructor
    · rintro ⟨n, hm, hn⟩
      exact ⟨hm, fun _ => (lt_of_lt_of_le (hp n) hn).ne'⟩
    · rintro ⟨hm, hn⟩
      have hf := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr).eventually_lt
        (tendsto_const_nhds (x := μ E)) (pos_iff_ne_zero.mpr (hn hm))
      obtain ⟨n, hn⟩ := hf.exists
      exact ⟨n, hm, hn.le⟩
  · intro n E F hE hF h
    have hz : μ (symmDiff E F) = 0 := h.2
    have hf (s t : Set Ω) (hs : μ (symmDiff s t) = 0) : μ s ≤ μ t := by
      have hl := le_measure_symmDiff (μ := μ) (s₁ := s) (s₂ := t)
      rw [hs] at hl
      exact tsub_eq_zero_iff_le.mp (le_antisymm hl bot_le)
    have hEF := le_antisymm (hf E F hz) (hf F E (by rwa [symmDiff_comm]))
    simp [C, hE, hF, hEF]
  · intro n A hA hd
    have hu := sum_measure_le_measure_univ (μ := μ) (s := Finset.univ) (t := A)
      (fun i _ => (hA i).1.nullMeasurableSet) (fun i _ j _ hij => (hd hij).2)
    have hl : (∑ _i : Fin (2 ^ n + 1), r ^ n) ≤ ∑ i, μ (A i) :=
      Finset.sum_le_sum fun i _ => (hA i).2
    have h := hl.trans hu
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, measure_univ] at h
    have hrp : (2 : ℝ≥0∞) ^ n * r ^ n = 1 := by
      rw [← mul_pow]
      have he : (2 : ℝ≥0∞) * r = 1 := ENNReal.mul_inv_cancel (by norm_num) (by simp)
      rw [he, one_pow]
    rw [add_mul, hrp, one_mul] at h
    exact (not_le_of_gt (ENNReal.lt_add_right (by simp) (hp n).ne')) h
  · intro A hA havoid
    refine ⟨meas_limsup hA, measure_limsup_atTop_eq_zero ?_⟩
    have hb (n : ℕ) : μ (A n) ≤ r ^ n := by
      by_contra! h
      exact havoid n ⟨hA n, h.le⟩
    exact ne_top_of_le_ne_top (by simp [r]) (ENNReal.tsum_le_tsum hb)
  · intro n A hA h
    let B (m : ℕ) := ⋃ k, ⋃ (_ : k ≥ m), A k
    have hB : Antitone B := by
      intro i j hij x hx
      simp only [B, mem_iUnion] at hx ⊢
      obtain ⟨k, hk, hx⟩ := hx
      exact ⟨k, hij.trans hk, hx⟩
    have hBm (m : ℕ) : MeasurableSet (B m) :=
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hA k
    have hzero : (⨅ m, μ (B m)) = 0 := by
      rw [← hB.measure_iInter (fun m => (hBm m).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
      have hz := h.2
      rwa [limsup_eq_iInf_iSup_of_nat] at hz
    have ht : (⨅ m, μ (B m)) < r ^ n := hzero ▸ hp n
    obtain ⟨m, hm⟩ := iInf_lt_iff.mp ht
    refine ⟨m, fun k hk hn => ?_⟩
    have hs : A k ⊆ B m := fun x hx => mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk, hx⟩⟩
    exact (not_lt_of_ge ((hn.2 : r ^ n ≤ μ (A k)).trans (measure_mono hs))) hm

end OMA.JechAux

open OMA.JechAux

theorem OMA.solution : type_of% @OMA.S_mo_110972.main := by
  intro Ω _ N hN
  constructor
  · rintro ⟨μ, hμ, hat, hn⟩
    letI := hμ
    refine ⟨{E : Set Ω | MeasurableSet E ∧ μ E = 0}, fun E hE => hn E hE.1 hE.2,
      ⟨fun E hE => hE.1, ⟨MeasurableSet.empty, measure_empty⟩, ?_, ?_, ?_⟩, ?_, forward μ⟩
    · intro h
      exact one_ne_zero (measure_univ.symm.trans h.2)
    · intro E F hE hEF hF
      exact ⟨hE, measure_mono_null hEF hF.2⟩
    · intro A hA
      exact ⟨MeasurableSet.iUnion fun n => (hA n).1, measure_iUnion_null fun n => (hA n).2⟩
    · intro E hE hE0
      have he : 0 < μ E := pos_iff_ne_zero.mpr fun h => hE0 ⟨hE,h⟩
      obtain ⟨F, hF, hs, hp, hl⟩ := hat E hE he
      refine ⟨F, hF, hs, fun hf => hp.ne' hf.2, fun hf => hl.ne ?_⟩
      exact measure_eq_measure_of_null_sdiff hs hf.2
  · rintro ⟨I,hIN,hI,hA,hJ⟩
    obtain ⟨μ,hμ,hn⟩ := backward hI hJ
    letI := hμ
    refine ⟨μ,hμ,?_,fun E hE h => hIN ((hn E hE).1 h)⟩
    intro E hE hEp
    obtain ⟨F,hF,hs,hFi,hDi⟩ := hA E hE (fun h => hEp.ne' ((hn E hE).2 h))
    have hf : 0 < μ F := pos_iff_ne_zero.mpr fun h => hFi ((hn F hF).1 h)
    have hd : μ (E \ F) ≠ 0 := fun h => hDi ((hn _ (hE.diff hF)).1 h)
    refine ⟨F,hF,hs,hf,?_⟩
    have hh := measure_add_sdiff (μ := μ) hF.nullMeasurableSet E
    rw [union_eq_self_of_subset_left hs] at hh
    rw [← hh]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hd