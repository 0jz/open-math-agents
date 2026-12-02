import OMAStatements.S_mo_459063
import Mathlib

open OMA.S_mo_459063

private lemma exists_primitiveBase_pow : ∀ d : ℕ, 2 ≤ d →
    ∃ b k : ℕ, IsPrimitiveBase b ∧ 1 ≤ k ∧ b ^ k = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases hprim : IsPrimitiveBase d
    · exact ⟨d, 1, hprim, le_rfl, pow_one d⟩
    · simp only [IsPrimitiveBase, hd, true_and, not_forall, not_ne_iff] at hprim
      rcases hprim with ⟨a, k, ha, hk, hak⟩
      have had : a < d := by
        calc a < a ^ 2 := by nlinarith
          _ ≤ a ^ k := Nat.pow_le_pow_right (by omega) hk
          _ = d := hak
      obtain ⟨b, j, hb, hj, hbj⟩ := ih a had ha
      refine ⟨b, j * k, hb, by nlinarith, ?_⟩
      rw [pow_mul, hbj, hak]

private lemma not_dvd_all_factorization_of_isPrimitiveBase {b g : ℕ}
    (hb : IsPrimitiveBase b) (hg : 2 ≤ g) :
    ¬ (∀ p : ℕ, g ∣ b.factorization p) := by
  intro hdvd
  let a : ℕ := ∏ p ∈ b.factorization.support, p ^ (b.factorization p / g)
  have hag : a ^ g = b := by
    calc a ^ g = ∏ p ∈ b.factorization.support, (p ^ (b.factorization p / g)) ^ g := by
          rw [Finset.prod_pow]
      _ = ∏ p ∈ b.factorization.support, p ^ (b.factorization p) :=
          Finset.prod_congr rfl fun p _ => by rw [← pow_mul, Nat.div_mul_cancel (hdvd p)]
      _ = b.factorization.prod (· ^ ·) := rfl
      _ = b := Nat.prod_factorization_pow_eq_self (by have := hb.1; omega)
  have ha2 : 2 ≤ a := by
    by_contra ha
    have hpow : a ^ g ≤ 1 ^ g := Nat.pow_le_pow_left (by omega) g
    rw [one_pow] at hpow
    have := hb.1; omega
  exact hb.2 a g ha2 hg hag

private lemma primitiveBase_pow_unique {b₁ k₁ b₂ k₂ : ℕ}
    (hb₁ : IsPrimitiveBase b₁) (hk₁ : 1 ≤ k₁)
    (hb₂ : IsPrimitiveBase b₂) (hk₂ : 1 ≤ k₂)
    (heq : b₁ ^ k₁ = b₂ ^ k₂) : b₁ = b₂ ∧ k₁ = k₂ := by
  set g := Nat.gcd k₁ k₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k₂ (by omega)
  set m₁ := k₁ / g
  set m₂ := k₂ / g
  have hm₁_mul : g * m₁ = k₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left k₁ k₂)
  have hm₂_mul : g * m₂ = k₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right k₁ k₂)
  have hcop : Nat.Coprime m₁ m₂ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hfac : ∀ p : ℕ, m₁ * b₁.factorization p = m₂ * b₂.factorization p := by
    intro p
    have h1 := congrArg (fun n => n.factorization p) heq
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
    rw [← hm₁_mul, ← hm₂_mul, mul_assoc, mul_assoc] at h1
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hm₂_le : m₂ ≤ 1 := by
    by_contra h2
    refine not_dvd_all_factorization_of_isPrimitiveBase hb₁ (by omega : 2 ≤ m₂) fun p => ?_
    exact hcop.symm.dvd_of_dvd_mul_left ⟨b₂.factorization p, hfac p⟩
  have hm₁_le : m₁ ≤ 1 := by
    by_contra h2
    refine not_dvd_all_factorization_of_isPrimitiveBase hb₂ (by omega : 2 ≤ m₁) fun p => ?_
    exact hcop.dvd_of_dvd_mul_left ⟨b₁.factorization p, (hfac p).symm⟩
  have hm₁_ne : m₁ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm₁_mul; omega
  have hm₂_ne : m₂ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm₂_mul; omega
  have hm₁_eq : m₁ = 1 := Nat.le_antisymm hm₁_le (Nat.pos_of_ne_zero hm₁_ne)
  have hm₂_eq : m₂ = 1 := Nat.le_antisymm hm₂_le (Nat.pos_of_ne_zero hm₂_ne)
  have hk_eq : k₁ = k₂ := by rw [← hm₁_mul, ← hm₂_mul, hm₁_eq, hm₂_eq]
  refine ⟨?_, hk_eq⟩
  rw [hk_eq] at heq
  exact Nat.pow_left_injective (by omega : k₂ ≠ 0) heq

private noncomputable def primBase₀ (d : ℕ) : ℕ :=
  if h : 2 ≤ d then (exists_primitiveBase_pow d h).choose else 0

private noncomputable def primExp₀ (d : ℕ) : ℕ :=
  if h : 2 ≤ d then (exists_primitiveBase_pow d h).choose_spec.choose else 0

private lemma primBase₀_spec {d : ℕ} (hd : 2 ≤ d) :
    IsPrimitiveBase (primBase₀ d) ∧ 1 ≤ primExp₀ d ∧ (primBase₀ d) ^ (primExp₀ d) = d := by
  unfold primBase₀ primExp₀
  rw [dif_pos hd, dif_pos hd]
  exact (exists_primitiveBase_pow d hd).choose_spec.choose_spec

private lemma primBase₀_pow {b k : ℕ} (hb : IsPrimitiveBase b) (hk : 1 ≤ k) :
    primBase₀ (b ^ k) = b ∧ primExp₀ (b ^ k) = k := by
  have hd : 2 ≤ b ^ k := by
    calc 2 ≤ b := hb.1
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ k := Nat.pow_le_pow_right (by have := hb.1; omega) hk
  have hspec := primBase₀_spec hd
  exact primitiveBase_pow_unique hspec.1 hspec.2.1 hb hk hspec.2.2

private lemma multiset_prod_map_pow (b : ℕ) (t : Multiset ℕ) :
    (t.map (fun k => b ^ k)).prod = b ^ t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

private lemma multiset_prod_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ S, f i).prod = ∏ i ∈ S, (f i).prod := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.prod_add, ih]

private lemma multiset_filter_finset_sum {ι α : Type*} (S : Finset ι) (f : ι → Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ S, f i).filter p = ∑ i ∈ S, (f i).filter p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

private lemma multiset_sum_filter_fibers {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (g : α → ι) (t : Multiset α) :
    (∑ i : ι, t.filter (fun x => g x = i)) = t := by
  classical
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hsplit : ∀ i : ι, (a ::ₘ s).filter (fun x => g x = i) =
        (if g a = i then ({a} : Multiset α) else 0) + s.filter (fun x => g x = i) := by
      intro i
      by_cases h : g a = i
      · simp [Multiset.filter_cons_of_pos, h]
      · simp [Multiset.filter_cons_of_neg, h]
    simp_rw [hsplit, Finset.sum_add_distrib, ih]
    simp [Finset.sum_ite_eq]

private lemma multiset_map_eq_self {α : Type*} (t : Multiset α) (f : α → α)
    (hf : ∀ x ∈ t, f x = x) : t.map f = t := by
  simpa using Multiset.map_congr (s := t) rfl hf

open scoped Classical in
private noncomputable def partsOf (m : ℕ) (s : Multiset ℕ) (b : Base m) : Multiset ℕ :=
  (s.filter (fun d => primBase₀ d = b.val.val)).map primExp₀

open scoped Classical in
private lemma parts_fiber {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) :
    (∑ b : Base m, s.val.filter (fun d => primBase₀ d = b.val.val)) = s.val := by
  have hmem_base : ∀ d ∈ s.val, ∃ b : Base m, b.val.val = primBase₀ d := by
    intro d hd
    have hspec := primBase₀_spec (s.2.1 d hd)
    have hdm : d ≤ m := Nat.le_of_dvd (by omega) (by rw [← s.2.2]; exact Multiset.dvd_prod hd)
    have hbd : primBase₀ d ≤ d := by
      calc primBase₀ d = (primBase₀ d) ^ 1 := (pow_one _).symm
        _ ≤ (primBase₀ d) ^ (primExp₀ d) :=
          Nat.pow_le_pow_right (by have := hspec.1.1; omega) hspec.2.1
        _ = d := hspec.2.2
    exact ⟨⟨⟨primBase₀ d, by omega⟩, hspec.1⟩, rfl⟩
  let sSub : Multiset {d : ℕ // d ∈ s.val} := s.val.attach
  let g : {d : ℕ // d ∈ s.val} → Base m := fun x => (hmem_base x.1 x.2).choose
  have hg : ∀ x : {d : ℕ // d ∈ s.val}, (g x).val.val = primBase₀ x.1 := fun x =>
    (hmem_base x.1 x.2).choose_spec
  have hmap := congrArg (Multiset.map Subtype.val) (multiset_sum_filter_fibers g sSub)
  have hmap_sum : ∀ (S : Finset (Base m)) (f : Base m → Multiset {d : ℕ // d ∈ s.val}),
      (∑ b ∈ S, f b).map Subtype.val = ∑ b ∈ S, (f b).map Subtype.val := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]
  rw [hmap_sum, Multiset.attach_map_val] at hmap
  have hfilt : ∀ b : Base m, (sSub.filter (fun x => g x = b)).map Subtype.val =
      s.val.filter (fun d => primBase₀ d = b.val.val) := by
    intro b
    have h1 : (sSub.filter (fun x => g x = b)).map Subtype.val =
        (sSub.map Subtype.val).filter (fun d => primBase₀ d = b.val.val) := by
      rw [Multiset.filter_map]
      congr 1
      refine Multiset.filter_congr fun x _ => ?_
      dsimp only [Function.comp_apply]
      exact ⟨fun h => by rw [← hg x, h], fun h => Subtype.ext (Fin.ext (by rw [hg x, h]))⟩
    simpa [sSub] using h1
  calc (∑ b : Base m, s.val.filter (fun d => primBase₀ d = b.val.val))
      = ∑ b : Base m, (sSub.filter (fun x => g x = b)).map Subtype.val :=
        Finset.sum_congr rfl fun b _ => (hfilt b).symm
    _ = s.val := hmap

open scoped Classical in
private lemma partsOf_prod_eq {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) :
    (∏ b : Base m, b.val.val ^ (partsOf m s.val b).sum) = m := by
  have heach : ∀ b : Base m,
      b.val.val ^ (partsOf m s.val b).sum =
        (s.val.filter (fun d => primBase₀ d = b.val.val)).prod := by
    intro b
    rw [← multiset_prod_map_pow]
    dsimp only [partsOf]
    rw [Multiset.map_map]
    have hmap_id : (s.val.filter (fun d => primBase₀ d = b.val.val)).map
        (fun d => b.val.val ^ primExp₀ d) =
        s.val.filter (fun d => primBase₀ d = b.val.val) := by
      refine multiset_map_eq_self _ _ fun d hd => ?_
      rw [Multiset.mem_filter] at hd
      rw [← hd.2]
      exact (primBase₀_spec (s.2.1 d hd.1)).2.2
    exact congrArg Multiset.prod hmap_id
  simp_rw [heach]
  rw [← multiset_prod_finset_sum, parts_fiber hm s, s.2.2]

open scoped Classical in
private lemma partsOf_sum_lt {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) (b : Base m) :
    (partsOf m s.val b).sum < m + 1 := by
  have hdvd : b.val.val ^ (partsOf m s.val b).sum ∣
      ∏ b' : Base m, b'.val.val ^ (partsOf m s.val b').sum :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
  rw [partsOf_prod_eq hm s] at hdvd
  have hle : b.val.val ^ (partsOf m s.val b).sum ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hlt : (partsOf m s.val b).sum < b.val.val ^ (partsOf m s.val b).sum := by
    calc (partsOf m s.val b).sum < 2 ^ (partsOf m s.val b).sum := Nat.lt_two_pow_self
      _ ≤ b.val.val ^ (partsOf m s.val b).sum := Nat.pow_le_pow_left b.2.1 _
  omega

open scoped Classical in
private lemma partsOf_reconstruct {m : ℕ} (e : Profiles m)
    (π : ∀ b : Base m, Nat.Partition (e.val b).val) (b₀ : Base m) :
    partsOf m (∑ b : Base m, (π b).parts.map (fun k => b.val.val ^ k)) b₀ = (π b₀).parts := by
  dsimp only [partsOf]
  rw [multiset_filter_finset_sum]
  have hterm : ∀ b : Base m,
      ((π b).parts.map (fun k => b.val.val ^ k)).filter (fun d => primBase₀ d = b₀.val.val) =
        if b = b₀ then (π b).parts.map (fun k => b.val.val ^ k) else 0 := by
    intro b
    by_cases hbb : b = b₀
    · subst hbb
      rw [if_pos rfl, Multiset.filter_eq_self]
      intro d hd
      rw [Multiset.mem_map] at hd
      rcases hd with ⟨k, hk, rfl⟩
      exact (primBase₀_pow b.2 ((π b).parts_pos hk)).1
    · rw [if_neg hbb, Multiset.filter_eq_nil]
      intro d hd hEq
      rw [Multiset.mem_map] at hd
      rcases hd with ⟨k, hk, rfl⟩
      have h1 := (primBase₀_pow b.2 ((π b).parts_pos hk)).1
      rw [h1] at hEq
      exact hbb (Subtype.ext (Fin.ext hEq))
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Multiset.map_map]
  refine multiset_map_eq_self _ _ fun k hk => ?_
  exact (primBase₀_pow b₀.2 ((π b₀).parts_pos hk)).2

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_459063.main := by
  intro m hm
  let RHS := Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val
  have hcard_rhs : Nat.card RHS =
      ∑ e : Profiles m, ∏ b : Base m, Fintype.card (Nat.Partition (e.val b).val) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [Fintype.card_pi]
  rw [← hcard_rhs]
  refine Nat.card_congr
    { toFun := fun s =>
        ⟨⟨fun b => ⟨(partsOf m s.val b).sum, partsOf_sum_lt hm s b⟩, partsOf_prod_eq hm s⟩,
         fun b =>
           { parts := partsOf m s.val b
             parts_pos := by
               intro k hk
               dsimp only [partsOf] at hk
               rw [Multiset.mem_map] at hk
               rcases hk with ⟨d, hd, rfl⟩
               rw [Multiset.mem_filter] at hd
               have := (primBase₀_spec (s.2.1 d hd.1)).2.1
               omega
             parts_sum := rfl }⟩
      invFun := fun ⟨e, π⟩ =>
        ⟨∑ b : Base m, (π b).parts.map (fun k => b.val.val ^ k),
          by
            intro d hd
            rw [Multiset.mem_sum] at hd
            rcases hd with ⟨b, _, hdb⟩
            rw [Multiset.mem_map] at hdb
            rcases hdb with ⟨k, hk, rfl⟩
            calc 2 ≤ b.val.val := b.2.1
              _ = b.val.val ^ 1 := (pow_one _).symm
              _ ≤ b.val.val ^ k := Nat.pow_le_pow_right (by have := b.2.1; omega) ((π b).parts_pos hk),
          by
            rw [multiset_prod_finset_sum]
            simp_rw [multiset_prod_map_pow, (π _).parts_sum]
            exact e.2⟩
      left_inv := fun s => by
        apply Subtype.ext
        change (∑ b : Base m, (partsOf m s.val b).map (fun k => b.val.val ^ k)) = s.val
        have heach : ∀ b : Base m,
            (partsOf m s.val b).map (fun k => b.val.val ^ k) =
              s.val.filter (fun d => primBase₀ d = b.val.val) := by
          intro b
          dsimp only [partsOf]
          rw [Multiset.map_map]
          refine multiset_map_eq_self _ _ fun d hd => ?_
          rw [Multiset.mem_filter] at hd
          rw [← hd.2]
          exact (primBase₀_spec (s.2.1 d hd.1)).2.2
        simp_rw [heach]
        exact parts_fiber hm s
      right_inv := fun ⟨e, π⟩ => by
        dsimp only
        refine Sigma.ext ?_ ?_
        · apply Subtype.ext
          funext b
          apply Fin.ext
          exact (congrArg Multiset.sum (partsOf_reconstruct e π b)).trans (π b).parts_sum
        · refine Function.hfunext rfl fun b₁ b₂ hb => ?_
          cases hb
          have hpart : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (p₁ : Nat.Partition n₁) (p₂ : Nat.Partition n₂),
              p₁.parts = p₂.parts → HEq p₁ p₂ := by
            rintro n₁ _ rfl p₁ p₂ hp
            exact heq_of_eq (Nat.Partition.ext hp)
          exact hpart _ _ ((congrArg Multiset.sum (partsOf_reconstruct e π b₁)).trans (π b₁).parts_sum)
            _ _ (partsOf_reconstruct e π b₁) }
