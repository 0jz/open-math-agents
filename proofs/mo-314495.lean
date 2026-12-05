import OMAStatements.S_mo_314495

open OMA.S_mo_314495 Filter
open scoped Topology BigOperators
namespace OMA.MO314495

noncomputable def rk {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) : Equiv.Perm (Fin n) := by
  classical
  let s := Finset.univ.image f
  have hs : s.card = n := by simp [s, Finset.card_image_of_injective _ hf]
  exact (Equiv.ofBijective (fun x => (⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩ : s))
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun y => by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.property
      exact ⟨x, Subtype.ext hx⟩⟩).trans (s.orderIsoOfFin hs).symm.toEquiv
lemma rk_le {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) (x y : Fin n) :
    rk f hf x ≤ rk f hf y ↔ f x ≤ f y := by
  unfold rk
  exact OrderIso.le_iff_le _
noncomputable def cut {n k : ℕ} (f : Fin k → Fin n → ℕ) (a : Fin k → Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => ∀ i, f i x ≤ f i (a i)
noncomputable def topTuples {n k : ℕ} (f : Fin k → Fin n → ℕ) : Finset (Fin k → Fin n) := by
  classical
  exact Finset.univ.filter fun a => ∀ i j, f i (a j) ≤ f i (a i)
noncomputable def gs {n k : ℕ} (f : Fin k → Fin n → ℕ) : Finset (Fin k → Fin n) := by
  classical
  exact (topTuples f).filter Function.Injective
@[simp] lemma cut_mem {n k : ℕ} (f : Fin k → Fin n → ℕ) (a : Fin k → Fin n) (x : Fin n) :
    x ∈ cut f a ↔ ∀ i, f i x ≤ f i (a i) := by simp [cut]
@[simp] lemma top_mem {n k : ℕ} (f : Fin k → Fin n → ℕ) (a : Fin k → Fin n) :
    a ∈ topTuples f ↔ ∀ i j, f i (a j) ≤ f i (a i) := by simp [topTuples]
@[simp] lemma gs_mem {n k : ℕ} (f : Fin k → Fin n → ℕ) (a : Fin k → Fin n) :
    a ∈ gs f ↔ Function.Injective a ∧ ∀ i j, f i (a j) ≤ f i (a i) := by simp [gs, and_comm]
lemma gs_perm {n k : ℕ} (p : OrderFamily n k) : (gs (fun i x => (p i x).val)).card = goodCount p := by
  classical
  unfold goodCount
  apply congrArg (fun s : Finset (Fin k → Fin n) => s.card)
  apply Finset.ext
  intro a
  rw [gs_mem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
lemma fe_eq {n k : ℕ} (f : Fin k → Fin n → ℕ) :
    feasibleCount f = (Finset.univ.image (cut f)).card := rfl
lemma counts_rank {n k : ℕ} (f : Fin k → Fin n → ℕ) (hf : ∀ i, Function.Injective (f i)) :
    feasibleCount f = feasibleCount (fun i x => (rk (f i) (hf i) x).val) ∧
    (gs f).card = goodCount (fun i => rk (f i) (hf i)) := by
  have h i x y := rk_le (f i) (hf i) x y
  constructor
  · simp only [fe_eq]
    congr 2
    funext a
    ext x
    simp only [cut_mem, ← Fin.le_def, h]
  · rw [← gs_perm]
    congr 1
    ext a
    simp only [gs_mem, ← Fin.le_def, h]
lemma good_fe {n k : ℕ} (f : Fin k → Fin n → ℕ) (hf : ∀ i, Function.Injective (f i)) :
    (gs f).card ≤ feasibleCount f := by
  classical
  rw [fe_eq]
  have hi : Set.InjOn (cut f) (↑(gs f)) := by
    intro a ha b hb e
    have ha' := (gs_mem f a).mp ha
    have hb' := (gs_mem f b).mp hb
    funext i
    apply hf i
    apply le_antisymm
    · have h : a i ∈ cut f b := e ▸ (cut_mem f a _).mpr (fun j => ha'.2 j i)
      exact (cut_mem f b _).mp h i
    · have h : b i ∈ cut f a := e.symm ▸ (cut_mem f b _).mpr (fun j => hb'.2 j i)
      exact (cut_mem f a _).mp h i
  rw [← Finset.card_image_iff.mpr hi]
  exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
lemma bad_bound {n k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    ((Finset.univ : Finset (Fin k → Fin n)).filter (fun a => a i = a j)).card ≤ n ^ (k - 1) := by
  classical
  let T := {x : Fin k // x ≠ i}
  have h : Fintype.card T = k - 1 := by
    change Fintype.card {x : Fin k // ¬ x = i} = _
    rw [Fintype.card_subtype_compl (fun x : Fin k => x = i), Fintype.card_subtype_eq, Fintype.card_fin]
  have he : (Finset.univ : Finset (T → Fin n)).card = n ^ (k - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, h]
  rw [← he]
  apply Finset.card_le_card_of_injOn (fun (a : Fin k → Fin n) (x : T) => a x)
  · simp
  · intro a ha b hb e
    have ha' := (Finset.mem_filter.mp (show a ∈ _ from ha)).2
    have hb' := (Finset.mem_filter.mp (show b ∈ _ from hb)).2
    have eq (x : Fin k) (hx : x ≠ i) : a x = b x := congrFun e ⟨x, hx⟩
    funext x
    by_cases hx : x = i
    · subst x
      exact ha'.trans ((eq j hij.symm).trans hb'.symm)
    · exact eq x hx
lemma fe_upper {n k : ℕ} (f : Fin k → Fin n → ℕ) :
    feasibleCount f ≤ (gs f).card + (k * k * n ^ (k - 1) + 1) := by
  classical
  let pairs := (Finset.univ : Finset (Fin k × Fin k)).filter fun ij => ij.1 ≠ ij.2
  let coll := fun (ij : Fin k × Fin k) => (Finset.univ : Finset (Fin k → Fin n)).filter fun a => a ij.1 = a ij.2
  have ht : topTuples f ⊆ gs f ∪ pairs.biUnion coll := by
    intro a ha
    by_cases hi : Function.Injective a
    · exact Finset.mem_union_left _ ((gs_mem f a).mpr ⟨hi, (top_mem f a).mp ha⟩)
    · simp only [Function.Injective, not_forall] at hi
      obtain ⟨i,j,he,hn⟩ := hi
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i,j), by simp [pairs, hn], by simp [coll, he]⟩)
  have hc : (pairs.biUnion coll).card ≤ k * k * n ^ (k - 1) := by
    calc
      _ ≤ ∑ ij ∈ pairs, (coll ij).card := Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ pairs, n ^ (k - 1) := Finset.sum_le_sum (fun ij h => bad_bound ij.1 ij.2 (Finset.mem_filter.mp h).2)
      _ ≤ _ := by
        simp only [Finset.sum_const, smul_eq_mul]
        apply Nat.mul_le_mul_right
        have hh := Finset.card_le_card (Finset.subset_univ pairs)
        simpa using hh
  have he : Finset.univ.image (cut f) ⊆ insert ∅ ((topTuples f).image (cut f)) := by
    intro s hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    by_cases h : (cut f a).Nonempty
    · have hm (i : Fin k) : ∃ x ∈ cut f a, ∀ y ∈ cut f a, f i y ≤ f i x := by
        obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image (cut f a) (f i) h
        exact ⟨x,hx,hmax⟩
      choose b hb hbmax using hm
      have hab : cut f a = cut f b := by
        ext x
        constructor
        · intro hx
          exact (cut_mem f b x).mpr (fun i => hbmax i x hx)
        · intro hx
          exact (cut_mem f a x).mpr (fun i => ((cut_mem f b x).mp hx i).trans ((cut_mem f a _).mp (hb i) i))
      rw [hab]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, (top_mem f b).mpr (fun i j => hbmax i _ (hb j)), rfl⟩)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  rw [fe_eq]
  have h1 := Finset.card_le_card he
  have h2 := Finset.card_insert_le (s := (topTuples f).image (cut f)) ∅
  have h3 := Finset.card_image_le (s := topTuples f) (f := cut f)
  have h4 := Finset.card_le_card ht
  have h5 := Finset.card_union_le (gs f) (pairs.biUnion coll)
  omega

lemma digit {b : ℕ} (hb : 0 < b) {l : ℕ} (d : Fin l → ℕ) (hd : ∀ i, d i < b) (j : Fin l) :
    (∑ i, d i * b ^ i.val) / b ^ j.val % b = d j := by
  induction l with
  | zero => exact Fin.elim0 j
  | succ l ih =>
    rw [Fin.sum_univ_succ]
    have ht : (∑ i : Fin l, d i.succ * b ^ i.succ.val) = (∑ i : Fin l, d i.succ * b ^ i.val) * b := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ, pow_succ, mul_assoc]
    rw [ht]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd 0)]
    · rw [Fin.val_succ, pow_succ, mul_comm (b ^ j.val) b, ← Nat.div_div_eq_div_mul]
      simp only [Fin.val_zero, pow_zero, mul_one]
      rw [Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (hd 0), zero_add]
      exact ih (fun i => d i.succ) (fun i => hd i.succ) j
lemma code_digit {m k : ℕ} (p : OrderFamily m k) (i : Fin k) (x : Fin m) :
    familyCode p / (m+1) ^ (i.val * m + x.val) % (m+1) = (p i x).val := by
  let e : Fin k × Fin m ≃ Fin (k*m) := finProdFinEquiv
  let d : Fin (k*m) → ℕ := fun j => (p (e.symm j).1 (e.symm j).2).val
  have he (a : Fin k × Fin m) : (e a).val = a.1.val * m + a.2.val := by
    simp [e, Nat.add_comm, Nat.mul_comm]
  have hh : familyCode p = ∑ j, d j * (m+1)^j.val := by
    let f : Fin k × Fin m → ℕ := fun a => (p a.1 a.2).val * (m+1)^(a.1.val*m+a.2.val)
    calc
      _ = ∑ a, f a := (Fintype.sum_prod_type f).symm
      _ = _ := by
        apply Fintype.sum_equiv e
        intro a
        simp only [f, d, e.symm_apply_apply, he]
  rw [hh]
  have h := digit (Nat.succ_pos m) d (fun j => (p (e.symm j).1 (e.symm j).2).isLt.trans (Nat.lt_succ_self m)) (e (i,x))
  simpa only [he, d, e.symm_apply_apply] using h

def rem {n m : ℕ} (hm : 0 < m) (x : Fin n) : Fin m := ⟨x.val % m, Nat.mod_lt _ hm⟩
def blocks {n m k : ℕ} (hm : 0 < m) (p : OrderFamily m k) (i : Fin k) (x : Fin n) : ℕ :=
  n * (p i (rem hm x)).val + x.val
lemma keyed_inj {n : ℕ} (r : Fin n → ℕ) : Function.Injective (fun x : Fin n => n * r x + x.val) := by
  intro x y h
  apply Fin.ext
  have he := congrArg (fun z : ℕ => z % n) h
  simpa [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using he
lemma block_inj {n m k : ℕ} (hm : 0 < m) (p : OrderFamily m k) (i : Fin k) :
    Function.Injective (blocks (n := n) hm p i) := keyed_inj _
lemma block_eq {n k : ℕ} (p : OrderFamily (Nat.log2 n + 1) k)
    (hp : templateCode (Nat.log2 n + 1) k = familyCode p) :
    blockKeys n k = blocks (Nat.succ_pos _) p := by
  funext i x
  unfold blockKeys blocks
  dsimp only
  rw [hp]
  congr 2
  exact code_digit p i (rem (Nat.succ_pos _) x)
lemma block_lower {n m k : ℕ} (hm : 0 < m) (p : OrderFamily m k) :
    goodCount p * (n / m) ^ k ≤ (gs (blocks (n := n) hm p)).card := by
  classical
  let s := (Finset.univ : Finset (Fin k → Fin m)).filter fun a =>
    Function.Injective a ∧ ∀ i j, p i (a j) ≤ p i (a i)
  let q := n / m
  let b (w : s × (Fin k → Fin q)) (i : Fin k) : Fin n :=
    ⟨(w.2 i).val * m + (w.1.val i).val, by
      have h₁ := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (w.2 i).isLt)
      have h₂ := Nat.div_mul_le_self n m
      rw [Nat.succ_mul] at h₁
      have h₃ := (w.1.val i).isLt
      dsimp [q] at h₁
      omega⟩
  have hr (w : s × (Fin k → Fin q)) (i : Fin k) : rem hm (b w i) = w.1.val i := by
    apply Fin.ext
    simp [rem, b, Nat.add_comm, Nat.mod_eq_of_lt (w.1.val i).isLt]
  have hq (w : s × (Fin k → Fin q)) (i : Fin k) : (b w i).val / m = (w.2 i).val := by
    change ((w.2 i).val * m + (w.1.val i).val) / m = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (w.1.val i).isLt, zero_add]
  have hi : Function.Injective b := by
    intro v w eq
    apply Prod.ext
    · apply Subtype.ext
      funext i
      rw [← hr v i, ← hr w i, congrFun eq i]
    · funext i
      apply Fin.ext
      rw [← hq v i, ← hq w i, congrFun eq i]
  have hh : (Finset.univ.image b).card ≤ (gs (blocks (n := n) hm p)).card := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ht
    have hw : Function.Injective w.1.val ∧ ∀ i j, p i (w.1.val j) ≤ p i (w.1.val i) := (Finset.mem_filter.mp w.1.property).2
    apply (gs_mem _ _).mpr
    refine ⟨fun i j h => hw.1 ((hr w i).symm.trans ((congrArg (rem hm) h).trans (hr w j))), ?_⟩
    intro i j
    by_cases hl : j = i
    · subst j
      rfl
    · have hh : (p i (w.1.val j)).val < (p i (w.1.val i)).val := lt_of_le_of_ne (hw.2 i j) (fun h => hl (hw.1 ((p i).injective (Fin.ext h))))
      unfold blocks
      rw [hr, hr]
      have h₁ := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hh)
      rw [Nat.mul_succ] at h₁
      have h₂ := (b w j).isLt
      omega
  rw [Finset.card_image_of_injective _ hi] at hh
  change s.card * q ^ k ≤ _
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hh

noncomputable def best (m k : ℕ) : ℕ := Finset.univ.sup (goodCount (m := m) (k := k))
lemma le_best {m k : ℕ} (p : OrderFamily m k) : goodCount p ≤ best m k :=
  Finset.le_sup (f := goodCount) (Finset.mem_univ p)
lemma exists_best (m k : ℕ) : ∃ p : OrderFamily m k, goodCount p = best m k := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (goodCount (m := m) (k := k)) Finset.univ_nonempty
  exact ⟨p, le_antisymm (le_best p) (Finset.sup_le hp)⟩
lemma good_le {m k : ℕ} (p : OrderFamily m k) : goodCount p ≤ m ^ k := by
  classical
  unfold goodCount
  have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin k → Fin m))) (fun a => Function.Injective a ∧ ∀ i j, p i (a j) ≤ p i (a i))
  simpa using h
lemma best_bound (m k : ℕ) : best m k ≤ m ^ k := by
  obtain ⟨p,hp⟩ := exists_best m k
  rw [← hp]
  exact good_le p
lemma weight_pos {m k : ℕ} (p : OrderFamily m k) : 0 < weight p := by unfold weight; positivity
lemma weight_le_total {m k : ℕ} (p : OrderFamily m k) : weight p ≤ totalWeight m k := by
  unfold totalWeight
  exact Finset.single_le_sum (fun a _ => Nat.zero_le (weight a)) (Finset.mem_univ p)
lemma total_pos (m k : ℕ) : 0 < totalWeight m k :=
  (weight_pos (fun _ => Equiv.refl _)).trans_le (weight_le_total (fun _ : Fin k => Equiv.refl (Fin m)))
lemma score_le (m k : ℕ) : weightedScore m k ≤ best m k * totalWeight m k := by
  unfold weightedScore totalWeight
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun p _ => mul_comm (best m k) (weight p) ▸ Nat.mul_le_mul_left _ (le_best p))
lemma choose_code (m k : ℕ) : ∃ p : OrderFamily m k,
    templateCode m k = familyCode p ∧ weightedScore m k ≤ goodCount p * totalWeight m k := by
  classical
  let s := (Finset.univ : Finset (OrderFamily m k)).filter fun p => weightedScore m k ≤ goodCount p * totalWeight m k
  obtain ⟨q,hq⟩ := exists_best m k
  have hn : s.Nonempty := ⟨q, by simp [s,hq, score_le]⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image s familyCode hn
  refine ⟨p, ?_, (Finset.mem_filter.mp hp).2⟩
  exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := familyCode) hp)
noncomputable def dens (m k : ℕ) : ℝ := (best m k : ℝ) / (m : ℝ)^k
lemma avg_le (m k : ℕ) : finiteAverage m k ≤ dens m k := by
  by_cases h : m = 0 ∧ k ≠ 0
  · obtain ⟨rfl,hk⟩ := h
    simp [finiteAverage,dens,zero_pow hk]
  · have hd : 0 < (m : ℝ)^k := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have : m ≠ 0 := fun hm => h ⟨hm,hk⟩
        positivity
    have ht : 0 < (totalWeight m k : ℝ) := by exact_mod_cast total_pos m k
    unfold finiteAverage dens
    rw [div_le_div_iff₀ (mul_pos ht hd) hd]
    have hh : (weightedScore m k : ℝ) ≤ (best m k : ℝ) * (totalWeight m k : ℝ) := by exact_mod_cast score_le m k
    nlinarith only [mul_le_mul_of_nonneg_right hh hd.le]
lemma fam_bound (m k : ℕ) : Fintype.card (OrderFamily m k) * 2^(k*m) ≤ 2^(k*m^2) := by
  have hf : Fintype.card (Equiv.Perm (Fin m)) ≤ m^m := by
    calc
      _ ≤ Fintype.card (Fin m → Fin m) := Fintype.card_le_of_injective (fun p : Equiv.Perm (Fin m) => (p : Fin m → Fin m)) (fun _ _ h => Equiv.ext (congrFun h))
      _ = _ := by simp
  have haux (t : ℕ) : 2*t ≤ 2^t := by
    induction t with
    | zero => decide
    | succ t ih =>
      by_cases h : t = 0
      · subst t; decide
      · rw [pow_succ]; omega
  calc
    _ ≤ (m^m)^k * 2^(k*m) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _)
    _ = (2*m)^(k*m) := by rw [← pow_mul, mul_comm m k, mul_pow, mul_comm]
    _ ≤ (2^m)^(k*m) := Nat.pow_le_pow_left (haux m) _
    _ = _ := by rw [← pow_mul]; congr 1; ring
lemma avg_gap {m k : ℕ} (hm : 0 < m) : dens m k ≤ finiteAverage m k + (1/2 : ℝ)^(k*m) := by
  obtain ⟨q,hq⟩ := exists_best m k
  let D := best m k
  let E := k*m^2
  let s : ℕ := ∑ p : OrderFamily m k, weight p * (D - goodCount p)
  have hs : s + weightedScore m k = D * totalWeight m k := by
    unfold s weightedScore totalWeight
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Nat.mul_add, Nat.sub_add_cancel (le_best p), mul_comm]
  have hterm (p : OrderFamily m k) : weight p * (D - goodCount p) ≤ 2^(E*(D-1)) * m^k := by
    rcases eq_or_lt_of_le (le_best p) with h | h
    · simp [D, h]
    · apply Nat.mul_le_mul
      · unfold weight
        apply Nat.pow_le_pow_right (by decide)
        apply Nat.mul_le_mul_left
        change goodCount p ≤ best m k - 1
        omega
      · exact (Nat.sub_le _ _).trans (best_bound m k)
  have hs' : s ≤ Fintype.card (OrderFamily m k) * (2^(E*(D-1)) * m^k) := by
    unfold s
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (OrderFamily m k))) (fun p _ => hterm p))
  have hmul : s * 2^(k*m) ≤ totalWeight m k * m^k := by
    by_cases hD : D = 0
    · have hz (p : OrderFamily m k) : D - goodCount p = 0 := by omega
      simp [s,hz]
    · calc
        _ ≤ (Fintype.card (OrderFamily m k) * 2^(k*m)) * (2^(E*(D-1)) * m^k) := by
          convert Nat.mul_le_mul_right (2^(k*m)) hs' using 1 <;> ring
        _ ≤ 2^E * (2^(E*(D-1)) * m^k) := Nat.mul_le_mul_right _ (fam_bound m k)
        _ = weight q * m^k := by
          rw [← mul_assoc, ← pow_add]
          unfold weight
          rw [hq]
          congr 2
          change E + E*(D-1) = E*D
          calc
            _ = E*(1+(D-1)) := by ring
            _ = _ := by congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (weight_le_total q)
  have hd : 0 < (totalWeight m k : ℝ) * (m : ℝ)^k := by
    have ht := total_pos m k
    positivity
  have hsR : (s : ℝ) / ((totalWeight m k : ℝ) * (m : ℝ)^k) ≤ (1/2 : ℝ)^(k*m) := by
    rw [div_pow, one_pow, div_le_div_iff₀ hd (by positivity)]
    simpa only [one_mul] using (show (s : ℝ) * (2 : ℝ)^(k*m) ≤ (totalWeight m k : ℝ) * (m : ℝ)^k by exact_mod_cast hmul)
  have he : dens m k = finiteAverage m k + (s : ℝ) / ((totalWeight m k : ℝ) * (m : ℝ)^k) := by
    have he' : (s : ℝ) + (weightedScore m k : ℝ) = (best m k : ℝ) * (totalWeight m k : ℝ) := by exact_mod_cast hs
    have hn : (totalWeight m k : ℝ) ≠ 0 := by exact_mod_cast (total_pos m k).ne'
    unfold dens finiteAverage
    rw [← add_div, add_comm (weightedScore m k : ℝ), he']
    field_simp
  rw [he]
  exact add_le_add_right hsR _

lemma inv_nat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
lemma log_top : Tendsto Nat.log2 atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop (2^j : ℕ)] with n hn
  have hp : 0 < (2:ℕ)^j := by positivity
  exact (Nat.le_log2 (hp.trans_le hn).ne').2 hn
lemma log_succ_top : Tendsto (fun n : ℕ => n.log2 + 1) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [tendsto_atTop.1 log_top j] with n hn
  omega
lemma sq_exp (j : ℕ) : (j+1)*(j+2) ≤ 4 * 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    by_cases h : j = 0
    · subst j; decide
    · have h' : j+3 ≤ 2*(j+1) := by omega
      calc
        _ ≤ (j+2)*(2*(j+1)) := Nat.mul_le_mul_left _ h'
        _ = 2*((j+1)*(j+2)) := by ring
        _ ≤ 2*(4*2^j) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring
lemma log_over : Tendsto (fun n : ℕ => ((n.log2+1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (4 : ℝ)*(((n.log2+1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (inv_nat.comp log_succ_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hh : (n.log2+1)*(n.log2+1) ≤ 4*n := calc
      _ ≤ (n.log2+1)*(n.log2+2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 4*2^n.log2 := sq_exp _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
    rw [← div_eq_mul_inv, div_le_div_iff₀ hn' (by positivity)]
    exact_mod_cast hh
noncomputable def frac (n m : ℕ) : ℝ := (m : ℝ) * ((n / m : ℕ) : ℝ) / (n : ℝ)
lemma frac_limit (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (hlt : Tendsto (fun n : ℕ => (m n : ℝ)/(n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => frac n (m n)) atTop (𝓝 1) := by
  have hmod : Tendsto (fun n : ℕ => ((n % m n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlt
    · exact Eventually.of_forall fun _ => by positivity
    · exact Eventually.of_forall (fun n => div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n (hm n)).le) (by positivity))
  have hsub : Tendsto (fun n : ℕ => 1 - ((n % m n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hmod
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h : ((n % m n : ℕ) : ℝ) + (m n : ℝ) * ((n / m n : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.mod_add_div n (m n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold frac
  field_simp
  linarith
lemma fraction_combine {n m k : ℕ} (hm : 0 < m) (a : ℕ) :
    (a : ℝ)/(m : ℝ)^k * frac n m ^ k = ((a * (n/m)^k : ℕ) : ℝ) / (n : ℝ)^k := by
  have hz : (m : ℝ) ≠ 0 := by positivity
  unfold frac
  push_cast
  rw [div_pow, mul_pow]
  by_cases hn : n = 0
  · subst n; cases k <;> simp [zero_pow]
  · have hz' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
lemma dens_nonneg (n k : ℕ) : 0 ≤ dens n k := by unfold dens; positivity
lemma dens_le (n k : ℕ) : dens n k ≤ 1 := by
  unfold dens
  by_cases h : (n : ℝ)^k = 0
  · simp [h]
  · have hp : 0 < (n : ℝ)^k := lt_of_le_of_ne (by positivity) (fun he => h he.symm)
    rw [div_le_iff₀ hp, one_mul]
    exact_mod_cast best_bound n k
lemma infl {m k : ℕ} (hm : 0 < m) (n : ℕ) : dens m k * frac n m ^ k ≤ dens n k := by
  unfold dens
  rw [fraction_combine hm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨p,hp⟩ := exists_best m k
  rw [← hp]
  have hr := (counts_rank (blocks (n := n) hm p) (block_inj hm p)).2
  exact_mod_cast (block_lower hm p).trans (hr.le.trans (le_best _))
noncomputable def coef (k : ℕ) : ℝ := sSup (Set.range (fun n => dens n k))
lemma dens_limit {k : ℕ} (hk : 0 < k) : Tendsto (fun n => dens n k) atTop (𝓝 (coef k)) := by
  have hb : BddAbove (Set.range (fun n => dens n k)) := ⟨1, by rintro _ ⟨i,rfl⟩; exact dens_le i k⟩
  have hu (n) : dens n k ≤ coef k := le_csSup hb ⟨n,rfl⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b,⟨m,rfl⟩,hab⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (fun n => dens n k)) ha
    change a < dens m k at hab
    by_cases hm : m = 0
    · subst m
      have hz : dens 0 k = 0 := by simp [dens, zero_pow hk.ne']
      rw [hz] at hab
      exact Eventually.of_forall fun n => hab.trans_le (dens_nonneg n k)
    · have hc : Tendsto (fun n : ℕ => (m : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (m : ℝ))).mul inv_nat
      have hf := frac_limit (fun _ => m) (fun _ => Nat.pos_of_ne_zero hm) hc
      have hh : Tendsto (fun n => dens m k * frac n m ^ k) atTop (𝓝 (dens m k)) := by
        simpa using (tendsto_const_nhds (x := dens m k)).mul (hf.pow k)
      filter_upwards [(tendsto_order.1 hh).1 a hab] with n hn
      exact hn.trans_le (infl (Nat.pos_of_ne_zero hm) n)
  · intro a ha
    exact Eventually.of_forall fun n => (hu n).trans_lt ha
lemma telescope (a : ℕ → ℝ) (n : ℕ) : (∑ j ∈ Finset.range n, (a (j+1) - a j)) = a n - a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring
lemma series_of_limit (a : ℕ → ℝ) (c : ℝ) (h : Tendsto a atTop (𝓝 c))
    (hs : Summable (fun j => a (j+1) - a j)) :
    a 0 + (∑' j, (a (j+1) - a j)) = c := by
  have ht := hs.tendsto_sum_tsum_nat
  have hh := (h.sub (tendsto_const_nhds (x := a 0))).congr (fun n => (telescope a n).symm)
  rw [tendsto_nhds_unique ht hh]
  ring
lemma pow_half_le {a b : ℕ} (h : a ≤ b) : (1/2 : ℝ)^b ≤ (1/2 : ℝ)^a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
lemma exp_le {k : ℕ} (hk : 0 < k) (m : ℕ) : (1/2 : ℝ)^(k*m) ≤ (1/2 : ℝ)^m := by
  apply pow_half_le
  simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hk)
lemma proxy_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n => finiteAverage n k) atTop (𝓝 (coef k)) := by
  have hd := dens_limit hk
  have he : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Tendsto (fun n => dens n k - (1/2 : ℝ)^n) atTop (𝓝 (coef k)) := by simpa using hd.sub he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hd ?_ (Eventually.of_forall fun n => avg_le n k)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h := (avg_gap (k := k) hn).trans (add_le_add_right (exp_le hk n) _)
  linarith
lemma coef_eq {k : ℕ} (hk : 0 < k) : coefficient k = coef k := by
  let d (j : ℕ) := dens (2^j) k
  let a (j : ℕ) := finiteAverage (2^j) k
  let e (j : ℕ) := d j - a j
  have he₀ (j : ℕ) : 0 ≤ e j := sub_nonneg.mpr (avg_le _ _)
  have he₁ (j : ℕ) : e j ≤ (1/2 : ℝ)^j := by
    have hj : j ≤ 2^j := Nat.le_of_lt (Nat.lt_two_pow_self (n := j))
    have hh := (avg_gap (m := 2^j) (k := k) (by positivity)).trans (add_le_add_right ((exp_le hk (2^j)).trans (pow_half_le hj)) _)
    dsimp [e, d, a]
    linarith
  have he : Summable e :=
    Summable.of_nonneg_of_le he₀ he₁ (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hmono (j : ℕ) : d j ≤ d (j+1) := by
    have hp : 0 < (2:ℕ)^j := by positivity
    have hf : frac (2^(j+1)) (2^j) = 1 := by
      unfold frac
      rw [pow_succ, Nat.mul_div_cancel_left _ hp]
      push_cast
      field_simp
    simpa only [d, hf, one_pow, mul_one] using infl (k := k) hp (2^(j+1))
  have hds : Summable (fun j => d (j+1) - d j) := by
    apply summable_of_sum_range_le (c := 1) (fun j => sub_nonneg.mpr (hmono j))
    intro n
    rw [telescope]
    exact (sub_le_self _ (dens_nonneg _ _)).trans (dens_le _ _)
  have hes : Summable (fun j => e (j+1) - e j) := ((summable_nat_add_iff 1).2 he).sub he
  have has : Summable (fun j => a (j+1) - a j) := by
    apply (hds.sub hes).congr
    intro j
    dsimp only [e]
    ring
  have htop : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  exact series_of_limit a (coef k) ((proxy_limit hk).comp htop) has
lemma negligible (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((k*k*n^(k-1)+1 : ℕ) : ℝ)/(n : ℝ)^k) atTop (𝓝 0) := by
  have ha := (tendsto_const_nhds (x := (k : ℝ) * k)).mul inv_nat
  have hh := ha.add (inv_nat.pow k)
  simp only [mul_zero, zero_pow hk.ne', add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hz : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : k = (k-1)+1 := by omega
  have hf : (n:ℝ)^(k-1)/(n:ℝ)^k = (n:ℝ)⁻¹ := by
    rw [show (n:ℝ)^k = (n:ℝ)^(k-1) * n by conv_lhs => rw [he, pow_succ]]
    field_simp
  push_cast
  rw [add_div, mul_div_assoc, hf, inv_pow, one_div]
lemma max_le {n k : ℕ} (p : OrderFamily n k) :
    feasibleCount (fun i x => (p i x).val) ≤ maxFeasibleCount n k :=
  Finset.le_sup (f := fun p : OrderFamily n k => feasibleCount (fun i x => (p i x).val)) (Finset.mem_univ p)
lemma best_le_max (n k : ℕ) : best n k ≤ maxFeasibleCount n k := by
  obtain ⟨p,hp⟩ := exists_best n k
  rw [← hp, ← gs_perm]
  exact (good_fe _ (fun i _ _ h => (p i).injective (Fin.ext h))).trans (max_le p)
lemma max_upper (n k : ℕ) : maxFeasibleCount n k ≤ best n k + (k*k*n^(k-1)+1) := by
  apply Finset.sup_le
  intro p _
  refine (fe_upper _).trans ?_
  rw [gs_perm]
  exact Nat.add_le_add_right (le_best p) _
lemma max_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => (maxFeasibleCount n k : ℝ)/(n : ℝ)^k) atTop (𝓝 (coef k)) := by
  have hd := dens_limit hk
  have hu : Tendsto (fun n : ℕ => dens n k + ((k*k*n^(k-1)+1 : ℕ) : ℝ)/(n : ℝ)^k) atTop (𝓝 (coef k)) := by
    simpa using hd.add (negligible k hk)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hd hu (fun n => ?_) (fun n => ?_)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (best_le_max n k)) (by positivity)
  · unfold dens
    rw [← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (max_upper n k)) (by positivity)
lemma keys_inj (n k : ℕ) (i : Fin k) : Function.Injective (blockKeys n k i) := by
  unfold blockKeys
  exact keyed_inj _
lemma keys_lower (n k : ℕ) :
    finiteAverage (n.log2+1) k * frac n (n.log2+1) ^ k ≤ (feasibleCount (blockKeys n k) : ℝ)/(n : ℝ)^k := by
  let m := n.log2+1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨p,hc,hs⟩ := choose_code m k
  have h₁ : finiteAverage m k ≤ (goodCount p : ℝ)/(m : ℝ)^k := by
    have hd : 0 < (m : ℝ)^k := by positivity
    have ht : 0 < (totalWeight m k : ℝ) := by exact_mod_cast total_pos m k
    unfold finiteAverage
    rw [div_le_div_iff₀ (mul_pos ht hd) hd]
    have hh : (weightedScore m k : ℝ) ≤ (goodCount p : ℝ) * (totalWeight m k : ℝ) := by exact_mod_cast hs
    nlinarith only [mul_le_mul_of_nonneg_right hh hd.le]
  apply (mul_le_mul_of_nonneg_right h₁ (by unfold frac; positivity)).trans
  rw [fraction_combine hm, block_eq p hc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (block_lower hm p).trans (good_fe _ (block_inj hm p))
lemma keys_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => (feasibleCount (blockKeys n k) : ℝ)/(n : ℝ)^k) atTop (𝓝 (coef k)) := by
  have hf := frac_limit (fun n => n.log2+1) (fun _ => Nat.succ_pos _) log_over
  have hl : Tendsto (fun n : ℕ => finiteAverage (n.log2+1) k * frac n (n.log2+1) ^ k) atTop (𝓝 (coef k)) := by
    simpa only [Function.comp_apply, one_pow, mul_one] using ((proxy_limit hk).comp log_succ_top).mul (hf.pow k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl (max_limit hk) (fun n => keys_lower n k) (fun n => ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := (counts_rank (blockKeys n k) (keys_inj n k)).1
  exact Nat.cast_le.mpr (hh.le.trans (max_le _))

end OMA.MO314495

open OMA.MO314495

theorem OMA.solution : type_of% @OMA.S_mo_314495.main := by
  intro k hk
  rw [coef_eq hk]
  exact ⟨fun n i => keys_inj n k i, max_limit hk, keys_limit hk⟩
