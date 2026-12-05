import OMAStatements.S_mo_302342

open OMA.S_mo_302342
namespace RunProof

lemma boolRel (a b : Bool) : (a < b ↔ a = false ∧ b = true) := by cases a <;> cases b <;> decide

lemma lexEq (a b : List Bool) : (List.Lex (fun x y : Bool => x = false ∧ y = true) a b ↔ a < b) := by
  change _ ↔ List.lt a b
  rw [List.lt_iff_lex_lt]
  exact ⟨List.Lex.imp (fun a b h => (boolRel a b).2 h) a b, List.Lex.imp (fun a b h => (boolRel a b).1 h) a b⟩

lemma starts_trans {n : ℕ} (x : Fin n → Bool) (i j l : Fin n)
    (h : startsLE x i j) (g : startsLE x j l) : startsLE x i l := by
  simp only [startsLE, lexEq] at h g ⊢
  rcases h with h | ⟨h, h'⟩ <;> rcases g with g | ⟨g, g'⟩
  · exact Or.inl (lt_trans g h)
  · exact Or.inl (g ▸ h)
  · exact Or.inl (h ▸ g)
  · refine Or.inr ⟨h.trans g, ?_⟩
    rcases h' with h' | ⟨h', hi⟩ <;> rcases g' with g' | ⟨g', hj⟩
    · exact Or.inl (lt_trans h' g')
    · exact Or.inl (g' ▸ h')
    · exact Or.inl (h' ▸ g')
    · exact Or.inr ⟨h'.trans g', hi.trans hj⟩

lemma starts_total {n : ℕ} (x : Fin n → Bool) (i j : Fin n) : startsLE x i j ∨ startsLE x j i := by
  simp only [startsLE, lexEq]
  rcases lt_trichotomy (leadingZeros (cyclicWord x i)) (leadingZeros (cyclicWord x j)) with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases lt_trichotomy (cyclicWord x i) (cyclicWord x j) with g | g | g
    · exact Or.inl (Or.inr ⟨h, Or.inl g⟩)
    · rcases le_total i j with k | k
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨g, k⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨g.symm, k⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl g⟩)
  · exact Or.inl (Or.inl h)

lemma ranked_sorted {n : ℕ} (x : Fin n → Bool) : (rankedStarts x).Pairwise
    (fun i j => leadingZeros (cyclicWord x j) ≤ leadingZeros (cyclicWord x i)) := by
  classical
  unfold rankedStarts
  apply List.Pairwise.imp (R := fun i j => decide (startsLE x i j) = true)
  · intro i j h
    rcases of_decide_eq_true h with h | ⟨h, _⟩
    · exact Nat.le_of_lt h
    · exact h.ge
  · apply List.pairwise_mergeSort
    · simpa only [decide_eq_true_eq] using starts_trans x
    · simpa only [Bool.or_eq_true, decide_eq_true_eq] using starts_total x

lemma ranked_perm {n : ℕ} (x : Fin n → Bool) : (rankedStarts x).Perm (List.finRange n) := by
  unfold rankedStarts
  apply List.mergeSort_perm

lemma ranked_len {n : ℕ} (x : Fin n → Bool) : (rankedStarts x).length = n := by
  simpa using (ranked_perm x).length_eq

lemma ranked_nodup {n : ℕ} (x : Fin n → Bool) : (rankedStarts x).Nodup := by
  exact (ranked_perm x).nodup_iff.mpr (List.nodup_finRange n)

lemma rank_mem {n : ℕ} (x : Fin n → Bool) (i : Fin n) : i ∈ rankedStarts x := by
  simp [(ranked_perm x).mem_iff]

def ranks (n m : ℕ) : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < m)

lemma ranks_card {n m : ℕ} (h : m ≤ n) : (ranks n m).card = m := by
  have he : ranks n m = (Finset.univ : Finset (Fin m)).image (Fin.castLE h) := by
    ext i
    simp only [ranks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [he, Finset.card_image_of_injective _ (Fin.castLE_injective h)]
  simp

lemma selected_prefix {n m : ℕ} (x : Fin n → Bool) (i : Fin n) :
    i ∈ selectedStarts (ranks n m) x ↔ i ∈ (rankedStarts x).take m := by
  classical
  let l := rankedStarts x
  have hm (j : ℕ) (hj : j < l.length) : j ∈ (ranks n m).image Fin.val ↔ j < m := by
    simp only [Finset.mem_image, ranks, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro ha
      exact ⟨⟨j, by simpa [l, ranked_len] using hj⟩, ha, rfl⟩
  change i ∈ (l.zipIdx.filter (fun p => decide (p.2 ∈ (ranks n m).image Fin.val))).map Prod.fst ↔ i ∈ l.take m
  simp only [List.mem_map, List.mem_filter, List.mem_iff_getElem (l := l.zipIdx), decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨⟨j, hj, rfl⟩, hp⟩, hi⟩
    rw [List.getElem_zipIdx] at hp hi
    have hj' : j < l.length := by simpa using hj
    have hjm : j < m := (hm j hj').mp (by simpa using hp)
    apply List.mem_iff_getElem.mpr
    refine ⟨j, by simp only [List.length_take, lt_min_iff]; exact ⟨hjm, hj'⟩, ?_⟩
    simpa only [List.getElem_take] using hi
  · intro hi
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hi
    have hj' : j < m ∧ j < l.length := by simpa only [List.length_take, lt_min_iff] using hj
    have hzip : j < l.zipIdx.length := by simpa using hj'.2
    refine ⟨l.zipIdx[j], ⟨⟨j, hzip, rfl⟩, ?_⟩, ?_⟩
    · rw [List.getElem_zipIdx]
      simpa using (hm j hj'.2).mpr hj'.1
    · rw [List.getElem_zipIdx]
      simpa only [List.getElem_take] using he

lemma prefix_card {n m : ℕ} (x : Fin n → Bool) (h : m ≤ n) :
    (selectedStarts (ranks n m) x).toFinset.card = m := by
  have he : (selectedStarts (ranks n m) x).toFinset = ((rankedStarts x).take m).toFinset := by
    ext i
    simpa only [List.mem_toFinset] using selected_prefix (m := m) x i
  rw [he, List.toFinset_card_of_nodup (ranked_nodup x).take]
  simp [ranked_len, h]

lemma prefix_good {n m k : ℕ} (x : Fin n → Bool)
    (h : m ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => k ≤ leadingZeros (cyclicWord x i))).card)
    (i : Fin n) (hi : i ∈ selectedStarts (ranks n m) x) : k ≤ leadingZeros (cyclicWord x i) := by
  classical
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ((selected_prefix x i).mp hi)
  have hj' : j < m ∧ j < (rankedStarts x).length := by simpa only [List.length_take, lt_min_iff] using hj
  by_contra! hbad
  have hs : ((Finset.univ : Finset (Fin n)).filter (fun a => k ≤ leadingZeros (cyclicWord x a))) ⊆ ((rankedStarts x).take j).toFinset := by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    obtain ⟨b, hb, hbe⟩ := List.mem_iff_getElem.mp (rank_mem x a)
    have hbj : b < j := by
      by_contra! hle
      have he' : (rankedStarts x)[j]'hj'.2 = i := by simpa only [List.getElem_take] using he
      rcases hle.eq_or_lt with hh | hh
      · subst b
        have hea : i = a := he'.symm.trans hbe
        exact (not_le_of_gt hbad) (by rw [hea]; exact ha')
      · have hcomp := (ranked_sorted x).rel_get_of_lt (a := ⟨j, hj'.2⟩) (b := ⟨b, hb⟩) hh
        change leadingZeros (cyclicWord x (rankedStarts x)[b]) ≤ leadingZeros (cyclicWord x (rankedStarts x)[j]) at hcomp
        rw [hbe, he'] at hcomp
        omega
    apply List.mem_toFinset.mpr
    refine List.mem_iff_getElem.mpr ⟨b, by simp only [List.length_take, lt_min_iff]; exact ⟨hbj, hb⟩, ?_⟩
    simpa only [List.getElem_take] using hbe
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup (ranked_nodup x).take] at hc
  simp only [List.length_take] at hc
  omega

lemma takeWhile_zeros (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
    k ≤ leadingZeros w ↔ ∀ j (hj : j < k), w[j]'(lt_of_lt_of_le hj hk) = false := by
  induction w generalizing k with
  | nil =>
    have hz : k = 0 := by simpa using hk
    subst k
    simp
  | cons a w ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k ≤ w.length := by simpa using hk
      cases a with
      | false =>
        simp only [leadingZeros, List.takeWhile_cons, Bool.not_false, ite_true,
          List.length_cons, Nat.succ_le_succ_iff]
        change k ≤ leadingZeros w ↔ _
        rw [ih k hk']
        constructor
        · intro h j hj
          cases j with
          | zero => rfl
          | succ j => exact h j (by omega)
        · intro h j hj
          exact h (j+1) (by omega)
      | true =>
        simp only [leadingZeros, List.takeWhile_cons, Bool.not_true, Bool.false_eq_true, ite_false, List.length_nil]
        constructor
        · omega
        · intro h
          have he := h 0 (by omega)
          contradiction

def win {n k : ℕ} (hk : k ≤ n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.image (fun j : Fin k => i + Fin.castLE hk j)

lemma win_mem {n k : ℕ} {hk : k ≤ n} {i a : Fin n} :
    a ∈ win hk i ↔ ∃ j : Fin k, i + Fin.castLE hk j = a := by simp [win]

lemma win_card {n k : ℕ} [NeZero n] (hk : k ≤ n) (i : Fin n) : (win hk i).card = k := by
  unfold win
  rw [Finset.card_image_of_injective _ (fun j l h => Fin.castLE_injective hk (add_left_cancel h))]
  simp

def zOn {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Bool) : Prop := ∀ i ∈ s, x i = false
noncomputable instance zOnDec {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Bool) : Decidable (zOn s x) := Classical.propDecidable _

lemma win_zeros {n k : ℕ} (hk : k ≤ n) (x : Fin n → Bool) (i : Fin n) :
    zOn (win hk i) x ↔ k ≤ leadingZeros (cyclicWord x i) := by
  have hlen : (cyclicWord x i).length = n := by simp [cyclicWord]
  rw [takeWhile_zeros _ k (by omega)]
  have hs (j : Fin k) : (cyclicWord x i)[j.val]'(by have := j.isLt; omega) = x (i + Fin.castLE hk j) := by
    simp [cyclicWord, Nat.add_comm]
    apply congrArg x
    apply Fin.ext
    simp [Fin.val_add]
  constructor
  · intro h j hj
    rw [hs ⟨j, hj⟩]
    exact h _ (win_mem.mpr ⟨⟨j, hj⟩, rfl⟩)
  · intro h a ha
    obtain ⟨j, rfl⟩ := win_mem.mp ha
    rw [← hs j]
    exact h j.val j.isLt

lemma win_nowrap {n k : ℕ} {hk : k ≤ n} {i : Fin n} (h : i.val + k ≤ n) (j : Fin k) :
    (i + Fin.castLE hk j).val = i.val + j.val := by
  rw [Fin.val_add, Fin.val_castLE, Nat.mod_eq_of_lt (by have := j.isLt; omega)]

lemma overlap_card {n k : ℕ} [NeZero n] (hk : k ≤ n) (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter (fun j => ¬ Disjoint (win hk i) (win hk j))).card ≤ k ^ 2 := by
  classical
  let w : Fin k × Fin k → Fin n := fun p => i + Fin.castLE hk p.1 - Fin.castLE hk p.2
  have hs : ((Finset.univ : Finset (Fin n)).filter (fun j => ¬ Disjoint (win hk i) (win hk j))) ⊆ Finset.univ.image w := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left, not_forall, not_not] at hj
    obtain ⟨a, hi, hj⟩ := hj
    obtain ⟨v, hv⟩ := win_mem.mp hi
    obtain ⟨u, hu⟩ := win_mem.mp hj
    refine Finset.mem_image.mpr ⟨(v,u), Finset.mem_univ _, ?_⟩
    change i + Fin.castLE hk v - Fin.castLE hk u = j
    rw [hv, ← hu, add_sub_cancel_right]
  calc
    _ ≤ (Finset.univ.image w).card := Finset.card_le_card hs
    _ ≤ k ^ 2 := by simpa [pow_two] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k × Fin k))) (f := w))

lemma short_le_union {n k L : ℕ} (hk : k ≤ n) (hkL : k + L ≤ n) (hL : 0 < L)
    (s : Finset (Fin n)) (x : Fin n → Bool)
    (hs : ∀ i ∈ s, zOn (win hk i) x) :
    let t := s.filter (fun i => i.val + (k + L) ≤ n ∧ ¬ zOn (win hkL i) x)
    let u := s.biUnion (win hk)
    t.card * k ≤ u.card * L := by
  classical
  let t := s.filter (fun i => i.val + (k + L) ≤ n ∧ ¬ zOn (win hkL i) x)
  let u := s.biUnion (win hk)
  change t.card * k ≤ u.card * L
  have ht (i : t) := (Finset.mem_filter.mp i.property).2
  let f : t × Fin k → u × Fin L := fun ⟨i,j⟩ =>
    ⟨⟨i.val + Fin.castLE hk j, Finset.mem_biUnion.mpr
        ⟨i.val, (Finset.mem_filter.mp i.property).1, win_mem.mpr ⟨j,rfl⟩⟩⟩,
      ⟨i.val.val % L, Nat.mod_lt _ hL⟩⟩
  have hd (i a : t) (j b : Fin k) (h : f (i,j) = f (a,b)) : ¬ i.val.val < a.val.val := by
    intro hlt
    have he1 := congrArg (fun p : u × Fin L => p.1.val.val) h
    change (i.val + Fin.castLE hk j).val = (a.val + Fin.castLE hk b).val at he1
    rw [win_nowrap (h := show i.val.val + k ≤ n by have := (ht i).1; omega),
      win_nowrap (h := show a.val.val + k ≤ n by have := (ht a).1; omega)] at he1
    have he2 := congrArg (fun p : u × Fin L => p.2.val) h
    change i.val.val % L = a.val.val % L at he2
    have hsep : i.val.val + L ≤ a.val.val := by
      have ei := Nat.mod_add_div i.val.val L
      have ea := Nat.mod_add_div a.val.val L
      rw [← he2] at ea
      have hh : i.val.val / L < a.val.val / L := by
        by_contra! hh
        have hhh := Nat.mul_le_mul_left L hh
        omega
      have hhh := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hh)
      rw [Nat.mul_succ] at hhh
      omega
    apply (ht i).2
    intro p hp
    obtain ⟨r, rfl⟩ := win_mem.mp hp
    have hval := win_nowrap (hk := hkL) (ht i).1 r
    have hj := j.isLt
    have hr := r.isLt
    by_cases hcase : r.val < k
    · apply hs i.val (Finset.mem_filter.mp i.property).1
      apply win_mem.mpr
      refine ⟨⟨r.val,hcase⟩, Fin.ext ?_⟩
      rw [win_nowrap (h := show i.val.val + k ≤ n by have := (ht i).1; omega), hval]
    · have hab : i.val.val + r.val - a.val.val < k := by omega
      apply hs a.val (Finset.mem_filter.mp a.property).1
      apply win_mem.mpr
      refine ⟨⟨i.val.val + r.val - a.val.val, hab⟩, Fin.ext ?_⟩
      rw [win_nowrap (h := show a.val.val + k ≤ n by have := (ht a).1; omega), hval]
      change a.val.val + (i.val.val + r.val - a.val.val) = i.val.val + r.val
      omega
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨a,b⟩ h
    have he : i.val.val = a.val.val := le_antisymm (le_of_not_gt (hd a i b j h.symm)) (le_of_not_gt (hd i a j b h))
    have hea : i = a := Subtype.ext (Fin.ext he)
    subst a
    have he := congrArg (fun p : u × Fin L => p.1.val) h
    change i.val + Fin.castLE hk j = i.val + Fin.castLE hk b at he
    rw [Fin.castLE_injective hk (add_left_cancel he)]
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

lemma wrap_card (n l : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => n < i.val + l)).card ≤ l := by
  calc
    _ ≤ (Finset.range l).card := by
      apply Finset.card_le_card_of_injOn (fun i : Fin n => n - i.val - 1)
      · intro i hi
        have h := (Finset.mem_filter.mp hi).2
        apply Finset.mem_range.mpr
        change n - i.val - 1 < l
        have := i.isLt
        omega
      · intro i _ j _ he
        change n - i.val - 1 = n - j.val - 1 at he
        have := i.isLt
        have := j.isLt
        exact Fin.ext (by omega)
    _ = l := Finset.card_range l

lemma zero_count {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ.filter (zOn s)).card = 2 ^ (n - s.card) := by
  classical
  let e : ↥(Finset.univ.filter (zOn s)) ≃ ({ i : Fin n // i ∉ s } → Bool) :=
    { toFun := fun x i => x.val i.val
      invFun := fun g => ⟨fun i => if hi : i ∈ s then false else g ⟨i,hi⟩, by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro i hi
        simp [hi]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ s
        · simpa [hi] using ((Finset.mem_filter.mp x.property).2 i hi).symm
        · simp [hi]
      right_inv := by
        intro g
        funext i
        simp [i.property] }
  have he := Fintype.card_congr e
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl (fun i => i ∈ s), Fintype.card_fin,
    Fintype.card_coe, Fintype.card_coe] at he
  exact he

lemma zero_ratio {n : ℕ} (s : Finset (Fin n)) :
    ((Finset.univ.filter (zOn s)).card : ℝ) / Fintype.card (Fin n → Bool) = (1 / 2 : ℝ)^s.card := by
  rw [zero_count, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
  have htwo : (2 : ℝ)^n = 2^(n-s.card) * 2^s.card := by rw [← pow_add, Nat.sub_add_cancel hc]
  rw [htwo, div_pow, one_pow]
  have hp : (2 : ℝ) ^ (n - s.card) ≠ 0 := by positivity
  field_simp

lemma exp_ratio (k : ℕ) : (1 / 2 : ℝ)^k = Real.exp (-(k : ℝ) * Real.log 2) := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [one_div, inv_pow]

noncomputable def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0
noncomputable def avg {α : Type} [Fintype α] (g : α → ℝ) : ℝ := (∑ x, g x) / Fintype.card α
noncomputable def pr {α : Type} [Fintype α] (P : α → Prop) : ℝ := avg (fun x => ind (P x))
lemma avg_mono {α : Type} [Fintype α] {g h : α → ℝ} (H : ∀ x, g x ≤ h x) : avg g ≤ avg h := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => H x)) (by positivity)
lemma pr_mono {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x → Q x) : pr P ≤ pr Q := by
  classical
  apply avg_mono
  intro x
  by_cases hp : P x
  · simp [ind,hp,h x hp]
  · by_cases hq : Q x <;> simp [ind,hp,hq]
lemma avg_add {α : Type} [Fintype α] (g h : α → ℝ) :
    avg (fun x => g x + h x) = avg g + avg h := by simp [avg, Finset.sum_add_distrib, add_div]
lemma avg_sub {α : Type} [Fintype α] (g h : α → ℝ) :
    avg (fun x => g x - h x) = avg g - avg h := by simp [avg, Finset.sum_sub_distrib, sub_div]
lemma avg_mul {α : Type} [Fintype α] (c : ℝ) (g : α → ℝ) :
    avg (fun x => c * g x) = c * avg g := by rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]
lemma avg_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, mul_div_cancel_left₀ _ h]
lemma avg_sum {α ι : Type} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]
lemma sum_ind {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ s, ind (P x)) = ((s.filter P).card : ℝ) := by
  classical
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [ind,h]
lemma pr_card {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    pr P = ((Finset.univ.filter P).card : ℝ) / Fintype.card α := by
  rw [pr, avg, sum_ind]

lemma pr_total {α β : Type} [Fintype α] (f : α → β) (P : α → Prop) [DecidableEq β] [DecidablePred P] :
    (∑ y ∈ Finset.univ.image f, pr (fun x => P x ∧ f x = y)) = pr P := by
  classical
  simp only [pr_card]
  rw [← Finset.sum_div]
  congr 1
  simp only [← Nat.cast_sum, Nat.cast_inj]
  have he (y : β) : (Finset.univ.filter (fun x => P x ∧ f x = y)).card =
      ((Finset.univ.filter P).filter (fun x => f x = y)).card := by
    congr 1
    ext x
    simp
  simp only [he, Finset.card_eq_sum_ones]
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) (fun _ => 1)

lemma pr_good {α : Type} [Fintype α] [Nonempty α] (A B : α → Prop) :
    1 ≤ pr (fun x => A x ∧ B x) + pr (fun x => ¬ A x) + pr (fun x => ¬ B x) := by
  classical
  unfold pr
  rw [← avg_add, ← avg_add, ← avg_const (α := α) 1]
  apply avg_mono
  intro x
  by_cases h : A x <;> by_cases hh : B x <;> norm_num [ind,h,hh]

lemma entropy_bound {α β : Type} [Fintype α] [Nonempty α] (f : α → β)
    (P : α → Prop) (d : ℝ)
    (h : ∀ y, pr (fun x => P x ∧ f x = y) ≤ Real.exp (-d * Real.log 2)) :
    d * pr P - 1 / Real.log 2 ≤ uniformEntropyBits f := by
  classical
  let s := Finset.univ.image f
  let p (y : β) := pr (fun x => f x = y)
  let q (y : β) := pr (fun x => P x ∧ f x = y)
  change d * pr P - 1 / Real.log 2 ≤ (∑ y ∈ s, Real.negMulLog (((Finset.univ.filter (fun x => f x = y)).card : ℝ) / Fintype.card α)) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog]
  have hp : (∑ y ∈ s, p y) = 1 := by
    have hh := pr_total f (fun _ => True)
    simpa [p,s,pr,ind,avg_const] using hh
  have hq : (∑ y ∈ s, q y) = pr P := pr_total f P
  have hstep (y : β) : q y * (d * Real.log 2) ≤ p y + Real.negMulLog (p y) := by
    have hp0 : 0 ≤ p y := by simp only [p, pr_card]; positivity
    have hp1 : p y ≤ 1 := by
      simp only [p, pr_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := α) : (0:ℝ) < Fintype.card α), one_mul]
      simpa using (show ((Finset.univ.filter (fun x => f x = y)).card : ℝ) ≤ (Finset.univ.card : ℝ) by exact_mod_cast Finset.card_filter_le _ _)
    have hq0 : 0 ≤ q y := by simp only [q, pr_card]; positivity
    have hqp : q y ≤ p y := pr_mono (fun _ hx => hx.2)
    rw [Real.negMulLog]
    rcases hq0.eq_or_lt with hh | hh
    · rw [← hh, zero_mul]
      have := mul_nonneg hp0 (neg_nonneg.mpr (Real.log_nonpos hp0 hp1))
      linarith
    · have hpp : 0 < p y := hh.trans_le hqp
      have hl : Real.log (q y) ≤ -d * Real.log 2 := by
        rw [Real.log_le_iff_le_exp hh]
        exact h y
      have hdiv : Real.log (p y / q y) ≤ p y / q y := (Real.log_le_sub_one_of_pos (div_pos hpp hh)).trans (by linarith)
      rw [Real.log_div hpp.ne' hh.ne'] at hdiv
      have hu := mul_le_mul_of_nonneg_left hdiv hq0
      have hcancel : q y * (p y / q y) = p y := by field_simp
      rw [hcancel] at hu
      have hv := mul_le_mul_of_nonneg_left hl hq0
      have hw := mul_le_mul_of_nonneg_right hqp (neg_nonneg.mpr (Real.log_nonpos hp0 hp1))
      linarith
  have H := Finset.sum_le_sum (s := s) (fun y _ => hstep y)
  rw [← Finset.sum_mul, Finset.sum_add_distrib, hp, hq] at H
  simp only [p, pr_card] at H ⊢
  have he : 1 / Real.log 2 * Real.log 2 = 1 := div_mul_cancel₀ _ hlog.ne'
  rw [sub_mul, he]
  linarith

lemma second {α ι : Type} [Fintype α] [Fintype ι] (e : ι → α → Prop)
    (r : ι → ι → Prop) [DecidableRel r] (p : ℝ) (d : ℕ)
    (hp : 0 ≤ p) (hm : ∀ i, pr (e i) = p)
    (hd : ∀ i, (Finset.univ.filter (r i)).card ≤ d)
    (hi : ∀ i j, ¬r i j → pr (fun x => e i x ∧ e j x) = p*p) :
    let X := fun x => ∑ i, ind (e i x)
    let μ := (Fintype.card ι : ℝ)*p
    avg X = μ ∧ avg (fun x => (X x)^2) ≤ μ^2 + μ*d := by
  classical
  let X := fun x => ∑ i, ind (e i x)
  let μ := (Fintype.card ι : ℝ)*p
  change avg X = μ ∧ avg (fun x => (X x)^2) ≤ μ^2 + μ*d
  refine ⟨?_, ?_⟩
  · rw [show avg X = ∑ i, pr (e i) from avg_sum _ _]
    simp [hm, μ, nsmul_eq_mul]
  · have hb (i j : ι) : avg (fun x => ind (e i x) * ind (e j x)) ≤ p*p + p*ind (r i j) := by
      have he : (fun x => ind (e i x) * ind (e j x)) = fun x => ind (e i x ∧ e j x) := by
        funext x
        by_cases h₁ : e i x <;> by_cases h₂ : e j x <;> simp [ind,h₁,h₂]
      rw [he]
      by_cases h : r i j
      · have hh : pr (fun x => e i x ∧ e j x) ≤ p := (pr_mono (fun x hx => hx.1)).trans_eq (hm i)
        simp only [ind,h,if_true,mul_one]
        exact hh.trans (by nlinarith [mul_nonneg hp hp])
      · change pr (fun x => e i x ∧ e j x) ≤ _
        simp [hi i j h,ind,h]
    have hb' (i : ι) : (∑ j, (p*p + p*ind (r i j))) ≤ (Fintype.card ι : ℝ)*(p*p) + p*d := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, sum_ind]
      gcongr
      exact_mod_cast hd i
    calc
      avg (fun x => (X x)^2) = ∑ i, ∑ j, avg (fun x => ind (e i x) * ind (e j x)) := by
        simp only [X, pow_two, Finset.sum_mul, Finset.mul_sum, avg_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ i : ι, ((Fintype.card ι : ℝ)*(p*p) + p*d) :=
        Finset.sum_le_sum (fun i _ => (Finset.sum_le_sum (fun j _ => hb i j)).trans (hb' i))
      _ = _ := by simp [μ, nsmul_eq_mul]; ring

lemma concentration {α : Type} [Fintype α] [Nonempty α] (X : α → ℝ) (m μ d : ℝ)
    (hμ : 0 < μ) (hm : m ≤ μ/2) (hd : 64*d ≤ μ)
    (hX : avg X = μ) (hX2 : avg (fun x => (X x)^2) ≤ μ^2 + μ*d) :
    pr (fun x => X x < m) ≤ 1/16 := by
  classical
  have hvar : avg (fun x => (X x - μ)^2) ≤ μ*d := by
    have he : (fun x => (X x - μ)^2) = (fun x => X x^2 - (2*μ)*X x + μ^2) := by funext x; ring
    rw [he, avg_add, avg_sub, avg_mul, avg_const, hX]
    linarith only [hX2]
  have hbad : (μ^2/4) * pr (fun x => X x < m) ≤ μ*d := by
    unfold pr
    rw [← avg_mul]
    refine (avg_mono (h := fun x => (X x - μ)^2) (fun x => ?_)).trans hvar
    by_cases hx : X x < m
    · simp only [ind,hx,if_true,mul_one]
      have ha : 0 ≤ μ/2 - X x := by linarith
      have hb : 0 ≤ μ/2 + (μ - X x) := by linarith
      nlinarith only [mul_nonneg ha hb]
    · simp [ind,hx,sq_nonneg]
  by_contra! hh
  have hprod := mul_lt_mul_of_pos_left hh (show 0 < μ^2/4 by positivity)
  have hdm := mul_le_mul_of_nonneg_left hd hμ.le
  nlinarith only [hbad,hprod,hdm]

lemma long_bound {α : Type} [Fintype α] (X : α → ℝ) (m μ : ℝ)
    (hm : 0 < m) (hml : μ/4 ≤ m) (hX : avg X = μ/256) (hX0 : ∀ x, 0 ≤ X x) :
    pr (fun x => m < 4*X x) ≤ 1/16 := by
  have hh : m * pr (fun x => m < 4*X x) ≤ 4*avg X := by
    unfold pr
    rw [← avg_mul, ← avg_mul]
    apply avg_mono
    intro x
    by_cases h : m < 4*X x
    · simpa [ind,h] using h.le
    · simp [ind,h,hX0]
  rw [hX] at hh
  by_contra! hc
  have := mul_lt_mul_of_pos_left hc hm
  linarith only [hh,hml,this]

noncomputable def cnt {n k : ℕ} (hk : k ≤ n) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => zOn (win hk i) x)).card

lemma cnt_cast {n k : ℕ} (hk : k ≤ n) (x : Fin n → Bool) :
    (cnt hk x : ℝ) = ∑ i, ind (zOn (win hk i) x) := by
  classical
  rw [sum_ind, cnt]

lemma win_prob {n k : ℕ} [NeZero n] (hk : k ≤ n) (i : Fin n) :
    pr (zOn (win hk i)) = (1/2:ℝ)^k := by
  rw [pr_card, zero_ratio, win_card]

lemma win_pair {n k : ℕ} [NeZero n] (hk : k ≤ n) {i j : Fin n}
    (h : Disjoint (win hk i) (win hk j)) :
    pr (fun x => zOn (win hk i) x ∧ zOn (win hk j) x) = (1/2:ℝ)^k * (1/2:ℝ)^k := by
  have he : (fun x => zOn (win hk i) x ∧ zOn (win hk j) x) = zOn (win hk i ∪ win hk j) := by
    funext x
    apply propext
    constructor
    · intro hh a ha
      rcases Finset.mem_union.mp ha with h1 | h2
      · exact hh.1 a h1
      · exact hh.2 a h2
    · intro hh
      exact ⟨fun a ha => hh a (Finset.mem_union_left _ ha), fun a ha => hh a (Finset.mem_union_right _ ha)⟩
  rw [he, pr_card, zero_ratio, Finset.card_union_of_disjoint h, win_card, win_card, pow_add]

lemma cnt_avg {n k : ℕ} [NeZero n] (hk : k ≤ n) : avg (fun x => (cnt hk x : ℝ)) = n*(1/2:ℝ)^k := by
  have he : (fun x => (cnt hk x : ℝ)) = fun x => ∑ i, ind (zOn (win hk i) x) := funext (cnt_cast hk)
  rw [he, avg_sum]
  change (∑ i : Fin n, pr (zOn (win hk i))) = _
  simp [win_prob, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
lemma entropy_prefix {n k m : ℕ} (hkL : k + 8 ≤ n) (hmn : m ≤ n) (hmk : 4*(k+8) ≤ m)
    (h64 : 64*(k:ℝ)^2 ≤ (n:ℝ)*(1/2)^k)
    (hm4 : (n:ℝ)*(1/2)^k/4 ≤ (m:ℝ)) (hm2 : (m:ℝ) ≤ (n:ℝ)*(1/2)^k/2) :
    (m:ℝ)*k/32 - 1/Real.log 2 ≤ uniformEntropyBits (selectedStarts (ranks n m)) := by
  classical
  have hn : 0 < n := by omega
  haveI : NeZero n := ⟨hn.ne'⟩
  have hk : k ≤ n := by omega
  let μ : ℝ := n*(1/2)^k
  have hμ : 0 < μ := by
    have hh : (0:ℝ) < n := by exact_mod_cast hn
    exact mul_pos hh (by positivity)
  let A (x : Fin n → Bool) := m ≤ cnt hk x
  let B (x : Fin n → Bool) := 4*cnt hkL x ≤ m
  let P (x : Fin n → Bool) := A x ∧ B x
  have hA : pr (fun x => ¬ A x) ≤ 1/16 := by
    have hh := second (fun i : Fin n => zOn (win hk i)) (fun i j => ¬ Disjoint (win hk i) (win hk j))
      ((1/2:ℝ)^k) (k^2) (by positivity) (win_prob hk) (overlap_card hk)
      (fun i j h => win_pair hk (not_not.mp h))
    dsimp only at hh
    simp only [← cnt_cast hk, Fintype.card_fin, Nat.cast_pow] at hh
    have hh' := concentration (fun x => (cnt hk x : ℝ)) m μ ((k:ℝ)^2) hμ hm2 h64 hh.1 hh.2
    simpa only [A, not_le, Nat.cast_lt] using hh'
  have hB : pr (fun x => ¬ B x) ≤ 1/16 := by
    have he : avg (fun x => (cnt hkL x : ℝ)) = μ / 256 := by
      rw [cnt_avg, pow_add]
      norm_num [μ]
      ring
    have hh := long_bound (fun x => (cnt hkL x : ℝ)) m μ (by exact_mod_cast (show 0 < m by omega)) hm4 he (fun x => by positivity)
    have heq : (fun x => ¬ B x) = fun x => (m:ℝ) < 4*(cnt hkL x : ℝ) := by
      funext x
      apply propext
      change ¬ 4*cnt hkL x ≤ m ↔ _
      rw [not_le]
      exact_mod_cast (Iff.rfl : m < 4*cnt hkL x ↔ m < 4*cnt hkL x)
    rwa [heq]
  have hP : 1/2 ≤ pr P := by
    have hh := pr_good A B
    change 1 ≤ pr P + _ + _ at hh
    linarith
  let f := selectedStarts (ranks n m)
  have hstart (x : Fin n → Bool) (hx : P x) (i : Fin n) (hi : i ∈ f x) : zOn (win hk i) x := by
    have hcnt : cnt hk x = ((Finset.univ : Finset (Fin n)).filter (fun i => k ≤ leadingZeros (cyclicWord x i))).card := by
      unfold cnt
      congr 1
      ext j
      simp [win_zeros]
    apply (win_zeros hk x i).mpr
    apply prefix_good x _ i hi
    rw [← hcnt]
    exact hx.1
  let d : ℝ := (m:ℝ)*k/16
  have hq (y : List (Fin n)) : pr (fun x => P x ∧ f x = y) ≤ Real.exp (-d * Real.log 2) := by
    by_cases hex : ∃ x, P x ∧ f x = y
    · obtain ⟨x, hx, hxy⟩ := hex
      let s := (f x).toFinset
      let u := s.biUnion (win hk)
      let t := s.filter (fun i => i.val + (k+8) ≤ n ∧ ¬ zOn (win hkL i) x)
      let b := (Finset.univ : Finset (Fin n)).filter (fun i => n < i.val + (k+8))
      let l := (Finset.univ : Finset (Fin n)).filter (fun i => zOn (win hkL i) x)
      have hs : s.card = m := prefix_card x hmn
      have ht : t.card*k ≤ u.card*8 := short_le_union hk hkL (by decide) s x (fun i hi => hstart x hx i (List.mem_toFinset.mp hi))
      have hb : b.card ≤ k+8 := wrap_card n (k+8)
      have hl : 4*l.card ≤ m := hx.2
      have hsu : s ⊆ t ∪ (b ∪ l) := by
        intro i hi
        by_cases h1 : n < i.val + (k+8)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩))
        · by_cases h2 : zOn (win hkL i) x
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, le_of_not_gt h1, h2⟩)
      have htc : m ≤ 2*t.card := by
        have hh := (Finset.card_le_card hsu).trans (Finset.card_union_le _ _)
        have hh' := Finset.card_union_le b l
        omega
      have hu : m*k ≤ 16*u.card := calc
        m*k ≤ (2*t.card)*k := Nat.mul_le_mul_right k htc
        _ = 2*(t.card*k) := by ring
        _ ≤ 2*(u.card*8) := Nat.mul_le_mul_left 2 ht
        _ = 16*u.card := by ring
      have hud : d ≤ (u.card:ℝ) := by
        have hh : (m:ℝ)*k ≤ 16*(u.card:ℝ) := by exact_mod_cast hu
        dsimp [d]
        linarith
      have hpro : pr (fun w => P w ∧ f w = y) ≤ pr (zOn u) := by
        apply pr_mono
        intro w hw j hj
        obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp hj
        have hii : i ∈ f w := by
          rw [hw.2, ← hxy]
          exact List.mem_toFinset.mp hi
        exact hstart w hw.1 i hii j hji
      refine hpro.trans ?_
      rw [pr_card, zero_ratio, exp_ratio]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right hud (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      linarith
    · have he : (fun x => P x ∧ f x = y) = (fun _ => False) := by
        funext x
        exact propext ⟨fun hx => hex ⟨x,hx⟩, False.elim⟩
      rw [he]
      simp [pr, ind, avg, (Real.exp_pos _).le]
  have H := entropy_bound f P d hq
  have hh := mul_le_mul_of_nonneg_left hP (show 0 ≤ d by positivity)
  dsimp [d] at H hh
  linarith only [H,hh]

lemma log_threshold (K : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧ K ≤ Nat.log 2 (Nat.log 2 n) := by
  let N : ℕ := 2^(2^K : ℕ)
  refine ⟨N, fun n hn => ⟨(pow_pos (by decide) _).trans_le hn, ?_⟩⟩
  exact Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) hn)

lemma eight_mul_le_pow {k : ℕ} (hk : 6 ≤ k) : 8*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

lemma alg {n : ℕ} (hn : 0 < n) (hk : 256 ≤ Nat.log 2 (Nat.log 2 n)) :
    let k := Nat.log 2 (Nat.log 2 n)
    let m := n / 2^(k+1)
    let p : ℝ := (1/2)^k
    let μ : ℝ := n*p
    let L := Real.logb 2 (n:ℝ)
    k + 8 ≤ n ∧ m ≤ n ∧ 4*(k+8) ≤ m ∧
    64 * (k:ℝ)^2 ≤ μ ∧ μ/4 ≤ (m:ℝ) ∧ (m:ℝ) ≤ μ/2 ∧
    (1/4:ℝ)*((n:ℝ)/L) ≤ (m:ℝ) ∧ (m:ℝ) ≤ (n:ℝ)/L ∧
    Real.logb 2 L ≤ (k:ℝ)+1 := by
  dsimp only
  let l := Nat.log 2 n
  let k := Nat.log 2 l
  let m := n / 2^(k+1)
  let B : ℝ := 2^k
  let L := Real.logb 2 (n:ℝ)
  change 256 ≤ k at hk
  change k + 8 ≤ n ∧ m ≤ n ∧ 4*(k+8) ≤ m ∧
    64 * (k:ℝ)^2 ≤ (n:ℝ)*(1/2)^k ∧ (n:ℝ)*(1/2)^k/4 ≤ (m:ℝ) ∧ (m:ℝ) ≤ (n:ℝ)*(1/2)^k/2 ∧
    (1/4:ℝ)*((n:ℝ)/L) ≤ (m:ℝ) ∧ (m:ℝ) ≤ (n:ℝ)/L ∧ Real.logb 2 L ≤ (k:ℝ)+1
  have hl0 : l ≠ 0 := by
    intro h
    have hk0 : k = 0 := by simp [k,h]
    omega
  have hbl : 2^k ≤ l := Nat.pow_log_le_self _ hl0
  have hbu : l < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hnl : 2^l ≤ n := Nat.pow_log_le_self _ hn.ne'
  have hnu : n < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h8k := eight_mul_le_pow (show 6 ≤ k by omega)
  have h3k : 3*k ≤ l := by omega
  have hbigN : (2 : ℕ)^(3*k) ≤ n := (pow_le_pow_right₀ (by decide) h3k).trans hnl
  have hB : 0 < B := by positivity
  have hb8 : 8*(k:ℝ) ≤ B := by dsimp [B]; exact_mod_cast h8k
  have hbig : B^3 ≤ (n:ℝ) := by
    have he : (2 : ℝ)^(3*k) ≤ (n:ℝ) := by exact_mod_cast hbigN
    rwa [Nat.mul_comm, pow_mul] at he
  have hμ : 64*(k:ℝ)^2 ≤ (n:ℝ)/B := by
    have hh : B^2 ≤ (n:ℝ)/B := (le_div_iff₀ hB).mpr (by nlinarith only [hbig])
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hb8) (show 0 ≤ B + 8*(k:ℝ) by positivity)]
  have hp : (1/2:ℝ)^k = 1 / B := by simp [B]
  have hml : m * 2^(k+1) ≤ n := Nat.div_mul_le_self _ _
  have hmu : n < (m+1) * 2^(k+1) := (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mp (Nat.lt_succ_self m)
  have hml' : (m:ℝ) * (B*2) ≤ n := by dsimp [B]; exact_mod_cast (show m * (2^k*2) ≤ n by simpa [pow_succ] using hml)
  have hmu' : (n:ℝ) < ((m:ℝ)+1) * (B*2) := by dsimp [B]; exact_mod_cast (show n < (m+1) * (2^k*2) by simpa [pow_succ] using hmu)
  have hm2 : (m:ℝ) ≤ (n:ℝ)/B/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), le_div_iff₀ hB]
    nlinarith only [hml']
  have hm4 : (n:ℝ)/B/4 ≤ (m:ℝ) := by
    have hh : (n:ℝ)/B < ((m:ℝ)+1)*2 := (div_lt_iff₀ hB).mpr (by nlinarith only [hmu'])
    have hkr : (256:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hh, hμ, sq_nonneg ((k:ℝ)-256), hkr]
  have hm8 : 4*(k+8) ≤ m := by
    have hkr : (256:ℝ) ≤ k := by exact_mod_cast hk
    have hh : (4:ℝ)*((k:ℝ)+8) ≤ m := by nlinarith only [hm4,hμ,hkr,sq_nonneg ((k:ℝ)-256)]
    exact_mod_cast hh
  have hmn : m ≤ n := Nat.div_le_self _ _
  have hLlo : B ≤ L := by
    have hh : (l:ℝ) ≤ L := Real.natLog_le_logb n 2
    have hh' : B ≤ (l:ℝ) := by dsimp [B]; exact_mod_cast hbl
    exact hh'.trans hh
  have hLhi : L ≤ 2*B := by
    have ht : Real.logb 2 (n:ℝ) < ((l+1:ℕ):ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by exact_mod_cast hn), Real.rpow_natCast]
      exact_mod_cast hnu
    have hh : ((l+1:ℕ):ℝ) ≤ 2*B := by dsimp [B]; exact_mod_cast (show l+1 ≤ 2 * 2^k by simpa [pow_succ, Nat.mul_comm] using hbu)
    exact ht.le.trans hh
  rw [hp, mul_one_div]
  refine ⟨by omega, hmn, hm8, hμ, hm4, hm2, ?_, ?_, ?_⟩
  · have hh : (n:ℝ)/L ≤ (n:ℝ)/B := div_le_div_of_nonneg_left (by positivity) hB hLlo
    linarith
  · rw [le_div_iff₀ (hB.trans_le hLlo)]
    have hh := mul_le_mul_of_nonneg_left hLhi (show 0 ≤ (m:ℝ) by positivity)
    nlinarith only [hml',hh]
  · have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (hB.trans_le hLlo) hLhi
    have he : 2*B = (2:ℝ)^(k+1) := by simp [B, pow_succ, mul_comm]
    rw [he, Real.logb_pow] at hh
    simpa using hh

end RunProof

open RunProof

theorem OMA.solution : type_of% @OMA.S_mo_302342.main := by
  let h (n : ℕ) : ℝ := (1/256) * Real.logb 2 (Real.logb 2 (n:ℝ))
  refine ⟨h, ?_, Or.inr ⟨1/256, by norm_num, 0, fun _ _ => le_rfl⟩⟩
  obtain ⟨N,hN⟩ := log_threshold 256
  refine ⟨1,1/4,1,by norm_num,by norm_num,by norm_num,N,?_⟩
  intro n hnN
  obtain ⟨hn,hk⟩ := hN n hnN
  let k := Nat.log 2 (Nat.log 2 n)
  let m := n / 2^(k+1)
  change 256 ≤ k at hk
  obtain ⟨hkL,hmn,hmk,h64,hm4,hm2,hlo,hhi,hlog⟩ := alg hn hk
  change 4*(k+8) ≤ m at hmk
  refine ⟨ranks n m, ?_⟩
  dsimp only
  have he : (Real.logb 2 (n:ℝ)).rpow (1:ℝ) = Real.logb 2 (n:ℝ) := Real.rpow_one _
  rw [ranks_card hmn, he, one_mul]
  refine ⟨hlo,hhi,?_⟩
  have H := entropy_prefix hkL hmn hmk h64 hm4 hm2
  have hlog2 : (1:ℝ)/2 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hb : 1 / Real.log 2 < (2:ℝ) := (div_lt_iff₀ (by linarith only [hlog2])).mpr (by linarith only [hlog2])
  have hr : (256:ℝ) ≤ k := by exact_mod_cast hk
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (m:ℝ) by positivity)
  have hg := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ (k:ℝ)-256 by linarith only [hr])
  change (m:ℝ) * ((1/256) * Real.logb 2 (Real.logb 2 (n:ℝ))) < _
  nlinarith only [H,hb,hr,hm,hmul,hg]
