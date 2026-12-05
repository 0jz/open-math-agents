import OMAStatements.S_mo_363032

open OMA.S_mo_363032
open Finset Filter Topology

namespace Duel

noncomputable def W : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m+1, k => if k = 0 ∨ m+1 < k then 0 else if m = 0 then 1 else if k = 1 then W m m else
      (((m+1-k : ℕ) : ℝ) * W m (k-1) + ((k-2 : ℕ) : ℝ) * W m (k-2)) / m

lemma w_step (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m+1) :
    W (m+1) k = if k = 1 then W m m else
      (((m+1-k : ℕ) : ℝ) * W m (k-1) + ((k-2 : ℕ) : ℝ) * W m (k-2)) / m := by
  rw [W, if_neg (by omega), if_neg (by omega)]

lemma w_one : W 1 1 = 1 := by norm_num [W]
lemma w_zero (n : ℕ) : W n 0 = 0 := by cases n <;> simp [W]

lemma w_nonneg (n k : ℕ) (hk : k ≤ n) : 0 ≤ W n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := by omega
    rw [w_zero]
  | succ n ih =>
    by_cases h : k=0
    · rw [h,w_zero]
    cases n with
    | zero =>
      obtain rfl : k=1 := by omega
      rw [w_one]
      norm_num
    | succ m =>
      rw [w_step _ _ (by omega) (by omega) hk]
      split_ifs
      · exact ih _ le_rfl
      · have h₁ := ih (k-1) (by omega)
        have h₂ := ih (k-2) (by omega)
        positivity

lemma w_sum (s : ℕ) : (∑ i ∈ range (s+1), W (s+1) (i+1)) = 1 := by
  induction s with
  | zero => simpa using w_one
  | succ s ih =>
    rw [sum_range_succ']
    rw [show W (s+1+1) (0+1) = W (s+1) (s+1) by rw [w_step] <;> simp]
    have hstep (i : ℕ) (hi : i ∈ range (s+1)) :
        W (s+1+1) (i+1+1) = (((s-i : ℕ) : ℝ)*W (s+1) (i+1) + (i : ℝ)*W (s+1) i) / (s+1 : ℕ) := by
      have := mem_range.mp hi
      rw [w_step (s+1) _ (by omega) (by omega) (by omega), if_neg (by omega)]
      rw [show s+1+1-(i+1+1)=s-i by omega, show i+1+1-2=i by omega, show i+1+1-1=i+1 by omega]
    rw [sum_congr rfl hstep, ← sum_div, sum_add_distrib]
    have hshift : (∑ i ∈ range (s+1), (i : ℝ)*W (s+1) i) =
        ∑ i ∈ range s, (i+1 : ℕ)*W (s+1) (i+1) := by rw [sum_range_succ']; simp
    rw [hshift, sum_range_succ (f := fun i => ((s-i : ℕ) : ℝ)*W (s+1) (i+1)), Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, ← sum_add_distrib]
    have hmerge (i : ℕ) (hi : i ∈ range s) :
        ((s-i : ℕ) : ℝ)*W (s+1) (i+1) + ((i+1 : ℕ) : ℝ)*W (s+1) (i+1) = W (s+1) (i+1) * (s+1 : ℕ) := by
      have hle := (mem_range.mp hi).le
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
      ring
    rw [sum_congr rfl hmerge, ← sum_mul, mul_div_cancel_right₀ _ (by positivity : ((s+1 : ℕ) : ℝ) ≠ 0), ← sum_range_succ]
    exact ih

section MatrixBridge

variable {n : ℕ}

def key (i x : Fin n) : ℕ := if i ≤ x then x.val else n+x.val
def pre (A : Finset (Fin n)) (i k : Fin n) := A.filter (fun x => key i x < key i k)

lemma key_min (i x : Fin n) (h : x ≠ i) : key i i < key i x := by
  have hn : x.val ≠ i.val := fun hh => h (Fin.ext hh)
  unfold key
  simp only [le_refl, if_true]
  split <;> omega

lemma pre_single (i k : Fin n) : pre {k} i k = ∅ := by
  ext x
  simp only [pre, mem_filter, mem_singleton, notMem_empty, iff_false]
  rintro ⟨rfl,h⟩
  exact (lt_irrefl _) h

lemma pre_self (A : Finset (Fin n)) (i : Fin n) : pre A i i = ∅ := by
  ext x
  simp only [pre, mem_filter, notMem_empty, iff_false]
  rintro ⟨_,h⟩
  by_cases hx : x = i
  · subst x; exact (lt_irrefl _) h
  · exact (not_lt_of_ge (key_min _ _ hx).le) h

lemma next_mem (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) : nextShooter A i ∈ A := by
  unfold nextShooter
  split
  · exact (mem_filter.mp (min'_mem _ _)).1
  · rw [dif_pos (show A.Nonempty from ⟨i, hi⟩)]
    exact min'_mem _ _

lemma next_spec (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) (hA : 1 < A.card) :
    let j := nextShooter A i
    j ≠ i ∧ ∀ x ∈ A, x ≠ i → key i j ≤ key i x := by
  dsimp only
  unfold nextShooter
  split
  · rename_i h
    have hj := (mem_filter.mp (min'_mem _ h)).2
    refine ⟨ne_of_gt hj, ?_⟩
    intro x hx hxi
    by_cases hix : i < x
    · have hxj := min'_le _ x (mem_filter.mpr ⟨hx,hix⟩)
      simpa [key, hj.le, hix.le] using hxj
    · have hx' : x < i := lt_of_le_of_ne (le_of_not_gt hix) hxi
      simp only [key, hj.le, if_true, not_le_of_gt hx', if_false]
      omega
  · rename_i h
    have hne : A.Nonempty := ⟨i,hi⟩
    rw [dif_pos hne]
    have hp : 0 < (A.erase i).card := by rw [card_erase_of_mem hi]; omega
    obtain ⟨x,hx⟩ := card_pos.mp hp
    have hix (x : Fin n) (hx : x ∈ A) (hxi : x ≠ i) : x < i := by
      apply lt_of_le_of_ne _ hxi
      exact le_of_not_gt (fun hc => h ⟨x, mem_filter.mpr ⟨hx,hc⟩⟩)
    have hj : A.min' hne < i := lt_of_le_of_lt (min'_le _ _ (mem_erase.mp hx).2)
      (hix x (mem_erase.mp hx).2 (mem_erase.mp hx).1)
    exact ⟨hj.ne, fun y hy hyi => by
      have hle := min'_le A y hy
      simp only [key, not_le_of_gt hj, not_le_of_gt (hix y hy hyi), if_false]
      omega⟩

lemma rotate {i j x : Fin n} (hne : j ≠ i) (hx : key i j ≤ key i x) :
    key j x + (if i ≤ j then 0 else n) = key i x ∧ key j x < key j i := by
  have hn : j.val ≠ i.val := fun hh => hne (Fin.ext hh)
  by_cases h₁ : i ≤ j <;> by_cases h₂ : i ≤ x <;> by_cases h₃ : j ≤ x <;> by_cases h₄ : j ≤ i <;>
    simp only [key, h₁, h₂, h₃, h₄, if_true, if_false] at hx ⊢ <;> omega

lemma reorder (A : Finset (Fin n)) (i k : Fin n) (hi : i ∈ A) (hk : k ∈ A)
    (hA : 1 < A.card) :
    pre A (nextShooter A i) k = if k = i then A.erase i else (pre A i k).erase i := by
  let j := nextShooter A i
  change pre A j k = _
  obtain ⟨hji, hj⟩ := next_spec A i hi hA
  change j ≠ i at hji
  change ∀ x ∈ A, x ≠ i → key i j ≤ key i x at hj
  have rot (x : Fin n) (hx : x ∈ A) (hne : x ≠ i) := rotate hji (hj x hx hne)
  by_cases h : k = i
  · subst k
    ext x
    by_cases hxi : x = i
    · simp [pre, hxi]
    by_cases hx : x ∈ A
    · simp [pre, hx, hxi, (rot x hx hxi).2]
    · simp [pre, hx]
  · rw [if_neg h]
    obtain ⟨hr, hl⟩ := rot k hk h
    ext x
    by_cases hxi : x = i
    · simp [pre, hxi, not_lt_of_ge hl.le]
    by_cases hx : x ∈ A
    · have hh : key j x < key j k ↔ key i x < key i k := by rw [← hr, ← (rot x hx hxi).1]; omega
      simp [pre, hx, hxi, hh]
    · simp [pre, hx]

lemma pre_lt (A : Finset (Fin n)) (i k : Fin n) (hk : k ∈ A) : (pre A i k).card < A.card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
  intro he
  have hh : k ∈ pre A i k := he.symm ▸ hk
  simp [pre] at hh

noncomputable def val (k : Fin n) (x : State n) : ℝ :=
    if k ∈ x.1 then W x.1.card ((pre x.1 x.2 k).card+1) else 0

lemma pre_er (A : Finset (Fin n)) (i k t : Fin n) : pre (A.erase t) i k = (pre A i k).erase t := by
  ext x
  simp only [pre, mem_filter, mem_erase]
  tauto

lemma val_erase (A : Finset (Fin n)) (i k t : Fin n) (hi : i ∈ A) (hk : k ∈ A)
    (ht : t ∈ A.erase i) :
    val k (A.erase t, nextShooter (A.erase t) i) =
      if k = t then 0 else
      if k = i then W (A.card-1) (A.card-1) else
        W (A.card-1) ((pre A i k).card - if t ∈ pre A i k then 1 else 0) := by
  have hf : t ≠ i := (mem_erase.mp ht).1
  have htA := (mem_erase.mp ht).2
  have hia : i ∈ A.erase t := mem_erase.mpr ⟨hf.symm,hi⟩
  have hcard := card_erase_of_mem htA
  by_cases hkt : k = t
  · simp [val,hkt]
  have hka : k ∈ A.erase t := mem_erase.mpr ⟨hkt,hk⟩
  simp only [val, hka, if_true, hkt, if_false, hcard]
  by_cases hA : 1 < (A.erase t).card
  · rw [reorder _ _ _ hia hka hA]
    split
    · rw [card_erase_of_mem hia, hcard]
      congr 1
      omega
    · rename_i hki
      have hpre : i ∈ pre (A.erase t) i k := mem_filter.mpr ⟨hia,key_min _ _ hki⟩
      rw [card_erase_of_mem hpre]
      have hp := card_pos.mpr (show (pre (A.erase t) i k).Nonempty from ⟨i,hpre⟩)
      rw [Nat.sub_add_cancel (by omega), pre_er]
      split
      · rename_i h
        rw [card_erase_of_mem h]
      · rename_i h
        rw [erase_eq_of_notMem h, Nat.sub_zero]
  · have hh : A.erase t = {i} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hia)
      simp; omega
    have hki : k = i := by simpa [hh] using hka
    have hc : A.card-1 = 1 := by rw [← hcard,hh,card_singleton]
    subst k
    simp only [hh, pre_single, card_empty, zero_add, hc, if_true]

lemma mix [DecidableEq α] (S P : Finset α) (k : α) (hP : P ⊆ S) (hk : k ∈ S) (hkn : k ∉ P) (u v : ℝ) :
    (∑ t ∈ S, if k = t then 0 else if t ∈ P then v else u) =
    ((S.card-1-P.card : ℕ) : ℝ)*u + (P.card : ℝ)*v := by
  classical
  have hsub : P ⊆ S.erase k := fun x hx => mem_erase.mpr ⟨fun h => hkn (h ▸ hx), hP hx⟩
  rw [← sum_erase_add _ _ hk]
  simp only [if_true, add_zero]
  rw [← sum_sdiff hsub]
  have h₁ : (∑ t ∈ S.erase k \ P, if k = t then 0 else if t ∈ P then v else u) = ∑ _t ∈ S.erase k \ P, u := by
    apply sum_congr rfl
    intro t ht
    simp [(mem_erase.mp (mem_sdiff.mp ht).1).1.symm, (mem_sdiff.mp ht).2]
  have h₂ : (∑ t ∈ P, if k = t then 0 else if t ∈ P then v else u) = ∑ _t ∈ P, v := by
    apply sum_congr rfl
    intro t ht
    simp [(mem_erase.mp (hsub ht)).1.symm, ht]
  rw [h₁,h₂, sum_const, sum_const, card_sdiff_of_subset hsub, card_erase_of_mem hk]
  simp [nsmul_eq_mul]

lemma val_rec (A : Finset (Fin n)) (i k : Fin n) (hi : i ∈ A) (hA : 1 < A.card) :
    (1 / ((A.card : ℝ)-1)) * (∑ d ∈ A.erase i, val k (A.erase d, nextShooter (A.erase d) i)) = val k (A,i) := by
  by_cases hk : k ∈ A
  · rw [sum_congr rfl (fun t ht => val_erase A i k t hi hk ht)]
    simp only [val, hk, if_true]
    have hm : 1 ≤ A.card-1 := by omega
    have hm' : A.card-1+1 = A.card := by omega
    have hc : ((A.card-1 : ℕ):ℝ) = (A.card : ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    have hlt := pre_lt A i k hk
    conv_rhs => rw [← hm', w_step _ _ hm (by omega) (by omega)]
    by_cases hki : k = i
    · subst k
      have hsum : (∑ t ∈ A.erase i, if i = t then 0 else if i = i then W (A.card-1) (A.card-1) else W (A.card-1) ((pre A i i).card - if t ∈ pre A i i then 1 else 0)) =
          ∑ _t ∈ A.erase i, W (A.card-1) (A.card-1) := by
        apply sum_congr rfl
        intro t ht
        simp [(mem_erase.mp ht).1.symm]
      rw [hsum, sum_const, card_erase_of_mem hi, nsmul_eq_mul, hc]
      simp only [pre_self, card_empty, zero_add, if_true]
      field_simp [show (A.card : ℝ)-1 ≠ 0 by exact sub_ne_zero.mpr (by exact_mod_cast (show A.card ≠ 1 by omega))]
    · let P := (pre A i k).erase i
      have hpi : i ∈ pre A i k := mem_filter.mpr ⟨hi,key_min _ _ hki⟩
      have hpc : P.card = (pre A i k).card-1 := card_erase_of_mem hpi
      have hpos := card_pos.mpr (show (pre A i k).Nonempty from ⟨i,hpi⟩)
      have hP : P ⊆ A.erase i := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_filter.mp (mem_erase.mp hx).2).1⟩
      have hkn : k ∉ P := by simp [P, pre]
      have hh (t : Fin n) (ht : t ∈ A.erase i) :
          (if k = t then 0 else if k = i then W (A.card-1) (A.card-1) else
            W (A.card-1) ((pre A i k).card - if t ∈ pre A i k then 1 else 0)) =
            if k = t then 0 else if t ∈ P then W (A.card-1) ((pre A i k).card-1) else W (A.card-1) (pre A i k).card := by
        have he : t ∈ P ↔ t ∈ pre A i k := by
          change t ∈ (pre A i k).erase i ↔ _
          rw [mem_erase, and_iff_right (mem_erase.mp ht).1]
        by_cases ht' : t ∈ pre A i k <;> simp [hki,he,ht']
      rw [sum_congr rfl hh, mix _ _ _ hP (mem_erase.mpr ⟨hki,hk⟩) hkn, card_erase_of_mem hi, hpc]
      rw [if_neg (by omega), show (pre A i k).card+1-1=(pre A i k).card by omega,
        show (pre A i k).card+1-2=(pre A i k).card-1 by omega,
        show A.card-1-1-((pre A i k).card-1)=A.card-1+1-((pre A i k).card+1) by omega, hc]
      ring
  · simp only [val, hk, if_false]
    have hz (t : Fin n) (_ht : t ∈ A.erase i) : (if k ∈ (A.erase t) then W (A.erase t).card ((pre (A.erase t) (nextShooter (A.erase t) i) k).card+1) else 0) = 0 := by
      rw [if_neg (fun h => hk (mem_erase.mp h).2)]
    rw [sum_congr rfl hz]
    simp

noncomputable def target (k : Fin n) (x : State n) : ℝ := if x.1 = {k} then 1 else 0

lemma val_term (A : Finset (Fin n)) (i k : Fin n) (hi : i ∈ A) (hc : A.card ≤ 1) : target k (A,i) = val k (A,i) := by
  have hA : A = {i} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simpa using hc)).symm
  subst A
  by_cases h : k = i
  · subst k
    simp [target,val,pre_single,w_one]
  · have h' : ({i} : Finset (Fin n)) ≠ {k} := by simpa [eq_comm] using h
    simp [target,val,h,h']

lemma mulVec_step (v : State n → ℝ) (A : Finset (Fin n)) (i : Fin n) :
    (step 1 n).mulVec v (A,i) =
      if A.card ≤ 1 ∨ i ∉ A then v (A,i) else
        (1 / ((A.card : ℝ)-1)) * ∑ t ∈ A.erase i, v (A.erase t, nextShooter (A.erase t) i) := by
  classical
  simp only [Matrix.mulVec, dotProduct, step]
  split_ifs with h
  · simp [ite_mul]
  · simp only [sub_self, zero_mul, zero_add, sum_mul, mul_assoc]
    rw [sum_comm, mul_sum]
    simp [ite_mul]

lemma target_pow (k : Fin n) (x : State n) (t : ℕ) :
    (∑ j : Fin n, (step 1 n ^ t) x ({k},j)) = (step 1 n ^ t).mulVec (target k) x := by
  classical
  simp only [Matrix.mulVec, dotProduct, target, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_bij (fun j _ => ({k},j)) ?_ ?_ ?_ ?_
  · simp
  · intro j _ l _ e
    exact congrArg Prod.snd e
  · rintro ⟨A,j⟩ h
    have : A = {k} := by simpa using h
    subst A
    exact ⟨j,mem_univ _,rfl⟩
  · simp

lemma time_exact (k : Fin n) (t : ℕ) (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) :
    (step 1 n ^ t).mulVec (target k) (A,i) = if A.card ≤ t+1 then val k (A,i) else 0 := by
  induction t generalizing A i with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    by_cases hh : A.card ≤ 1
    · simpa [hh] using val_term A i k hi hh
    · have hh' : A ≠ {k} := by intro e; simp [e] at hh
      simp [hh, target, hh']
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, mulVec_step]
    by_cases hh : A.card ≤ 1
    · rw [if_pos (Or.inl hh), ih A i hi, if_pos (by omega), if_pos (by omega)]
    · rw [if_neg (by simp [hh,hi])]
      have aux (d : Fin n) (hd : d ∈ A.erase i) :
          (step 1 n ^ t).mulVec (target k) (A.erase d, nextShooter (A.erase d) i) =
            if A.card ≤ t+1+1 then val k (A.erase d, nextShooter (A.erase d) i) else 0 := by
        obtain ⟨hdi,hdA⟩ := mem_erase.mp hd
        rw [ih _ _ (next_mem _ _ (mem_erase.mpr ⟨hdi.symm,hi⟩)), card_erase_of_mem hdA]
        by_cases h : A.card ≤ t+1+1
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
      rw [sum_congr rfl aux]
      split_ifs with h
      · exact val_rec A i k hi (by omega)
      · simp

lemma val_start (k : Fin n) : val k (univ, ⟨0,Fin.pos k⟩) = W n (k.val+1) := by
  simp only [val, mem_univ, if_true, card_univ, Fintype.card_fin, pre, key]
  have hzero (x : Fin n) : (⟨0,Fin.pos k⟩ : Fin n) ≤ x := by change 0 ≤ x.val; omega
  simp only [hzero, if_true, Fin.card_filter_val_lt, min_eq_right k.isLt.le]

lemma win_val (k : Fin n) : winProb 1 n k = W n (k.val+1) := by
  have h (t : ℕ) : (∑ j : Fin n, (step 1 n ^ t) (univ, ⟨0, Fin.pos k⟩) ({k},j)) =
      if n ≤ t+1 then val k (univ, ⟨0, Fin.pos k⟩) else 0 := by
    rw [target_pow, time_exact k t _ _ (mem_univ _)]
    simp only [card_univ, Fintype.card_fin]
  have hn : 0 ≤ val k (univ, ⟨0,Fin.pos k⟩) := by
    rw [val_start]
    exact w_nonneg _ _ k.isLt
  have hu (t : ℕ) : (if n ≤ t+1 then val k (univ,⟨0,Fin.pos k⟩) else 0) ≤ val k (univ,⟨0,Fin.pos k⟩) := by
    split_ifs
    · rfl
    · exact hn
  rw [← val_start, winProb]
  rw [show (fun t => ∑ j : Fin n, (step 1 n ^ t) (univ, ⟨0, Fin.pos k⟩) ({k},j)) = _ from funext h]
  apply le_antisymm
  · exact ciSup_le hu
  · have hb : BddAbove (Set.range (fun t : ℕ => if n ≤ t+1 then val k (univ,⟨0,Fin.pos k⟩) else 0)) := by
      refine ⟨val k (univ,⟨0,Fin.pos k⟩), ?_⟩
      rintro _ ⟨t,rfl⟩
      exact hu t
    simpa only [if_pos (Nat.le_succ n)] using le_ciSup hb n

end MatrixBridge

lemma bridge (n k : ℕ) : s 1 n k = W n k := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · rw [s,dif_pos h, win_val]
    congr 1
    change k-1+1=k
    omega
  · rw [s,dif_neg h]
    cases n with
    | zero => rfl
    | succ n => rw [W, if_pos (by omega)]

lemma best_lower (B : ℕ → ℕ) (hb : ∀ n, 1 ≤ n → IsBest 1 n (B n)) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ (n:ℝ)*W n (B n) := by
  have hs := w_sum (n-1)
  rw [show n-1+1=n by omega] at hs
  calc
    1 = ∑ i ∈ range n, W n (i+1) := hs.symm
    _ ≤ ∑ _i ∈ range n, W n (B n) := by
      apply sum_le_sum
      intro i hi
      simpa only [bridge] using (hb n hn).2.2 (i+1) (by omega) (by have := mem_range.mp hi; omega)
    _ = _ := by simp [nsmul_eq_mul]

-- Integer rows for the initial quadratic bound.
def scan : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | x :: xs, prev, a, b => (a*x+b*prev) :: scan xs x (a-1) (b+1)

def rowStep (m : ℕ) (xs : List ℕ) : List ℕ := (m*xs.getLastD 0) :: scan xs 0 (m-1) 0

def row : ℕ → List ℕ
  | 0 => [1]
  | m+1 => rowStep (m+1) (row m)

@[simp] lemma scan_length (xs : List ℕ) (p a b : ℕ) : (scan xs p a b).length = xs.length := by
  induction xs generalizing p a b with
  | nil => rfl
  | cons x xs ih => simp [scan, ih]

@[simp] lemma row_length (s : ℕ) : (row s).length = s+1 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [row, rowStep, ih]

lemma scan_get (xs : List ℕ) (i : ℕ) (hi : i < xs.length) (p a b : ℕ) :
    (scan xs p a b)[i]! = (a-i)*xs[i]! + (b+i)*(if i=0 then p else xs[i-1]!) := by
  induction xs generalizing i p a b with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [scan]
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [scan, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
      rw [← List.getElem!_eq_getElem?_getD, ih _ hi, List.getElem!_eq_getElem?_getD]
      congr 2
      · omega
      · omega
      · cases i <;> simp [List.getElem!_eq_getElem?_getD]

lemma row_get (s i : ℕ) (hi : i < s+1) : W (s+1) (i+1) = (row s)[i]! / (Nat.factorial s : ℝ) := by
  induction s generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    norm_num [row, w_one, List.getElem!_eq_getElem?_getD]
  | succ s ih =>
    rw [w_step (s+1) _ (by omega) (by omega) (by omega)]
    cases i with
    | zero =>
      simp only [zero_add, if_true, row, rowStep, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Nat.factorial_succ, Nat.cast_mul]
      have hne : row s ≠ [] := by intro h; have := row_length s; simp [h] at this
      have hh : (row s).getLastD 0 = (row s)[s]! := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some, List.getLast_eq_getElem hne,
          getElem!_pos (row s) s (by simp)]
        congr 1
        simp
      rw [hh, ih s (by omega)]
      field_simp
    | succ i =>
      rw [if_neg (by omega), show s+1+1-(i+1+1) = s-i by omega, show i+1+1-2=i by omega,
        show i+1+1-1=i+1 by omega]
      have hget : (row (s+1))[i+1]! = (scan (row s) 0 s 0)[i]! := by
        simp only [row, rowStep, Nat.add_sub_cancel, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
      rw [hget, scan_get _ _ (by rw [row_length]; omega), zero_add, Nat.factorial_succ, ih i (by omega)]
      push_cast
      have hp : (i:ℝ)*W (s+1) i = (i:ℝ)*(↑(if i=0 then 0 else (row s)[i-1]!) / ↑s.factorial) := by
        by_cases h : i=0
        · simp [h]
        · have hp' := ih (i-1) (by omega)
          rw [show i-1+1=i by omega] at hp'
          rw [if_neg h, hp']
      rw [hp]
      field_simp
      split_ifs <;> norm_num

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma seed_nat : ∀ j : Fin 128,
    let k := j.val+1
    let d := min k (128-k)
    25*128*(127*128+k)*(row 127)[j.val]! ≤ (18*128^2+300*d^2)*(Nat.factorial 127) := by decide +kernel

lemma seed (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 128) (z : ℤ) :
    (127+(k:ℝ)/128)*W 128 k ≤ 18/25+12*((k:ℝ)/128-z)^2 := by
  let j : Fin 128 := ⟨k-1, by omega⟩
  have hj : j.val+1=k := by dsimp [j]; omega
  have hnat := seed_nat j
  dsimp only at hnat
  rw [hj] at hnat
  have hreal := (show ((25*128*(127*128+k)*(row 127)[j.val]! : ℕ):ℝ) ≤
      ((18*128^2+300*(min k (128-k))^2)*(Nat.factorial 127) : ℕ) by exact_mod_cast hnat)
  push_cast [Nat.cast_sub hk'] at hreal
  have hfac : 0 < (Nat.factorial 127 : ℝ) := by positivity
  have hm : (127+(k:ℝ)/128)*W 128 k ≤ 18/25+12*(min (k:ℝ) (128-k)/128)^2 := by
    have hw := row_get 127 j.val j.isLt
    change W 128 (j.val+1) = _ at hw
    rw [hj] at hw
    rw [hw]
    apply (mul_le_mul_iff_left₀ hfac).mp
    calc
      _ = 25*128*(127*128+(k:ℝ))*(row 127)[j.val]!/(25*128^2) := by field_simp [hfac.ne']
      _ ≤ ((18*128^2+300*(min (k:ℝ) (128-k))^2)*(Nat.factorial 127 : ℝ))/(25*128^2) := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        norm_num at hreal ⊢
        exact hreal
      _ = _ := by ring
  refine hm.trans ?_
  have hx : (k:ℝ) ≤ 128 := by exact_mod_cast hk'
  have hy : 0 ≤ (k:ℝ) := by positivity
  have hd : 0 ≤ min (k:ℝ) (128-k)/128 := div_nonneg (le_min hy (sub_nonneg.mpr hx)) (by norm_num)
  have hle : min (k:ℝ) (128-k)/128 ≤ |(k:ℝ)/128-z| := by
    by_cases h : z ≤ 0
    · have hz : (z:ℝ) ≤ 0 := by exact_mod_cast h
      calc
        _ ≤ (k:ℝ)/128 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        _ ≤ (k:ℝ)/128-z := by linarith
        _ ≤ _ := le_abs_self _
    · have hz : (1:ℝ) ≤ z := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
      calc
        _ ≤ (128-(k:ℝ))/128 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        _ ≤ -((k:ℝ)/128-z) := by linarith
        _ ≤ _ := neg_le_abs _
  rw [← sq_abs ((k:ℝ)/128-z)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hle _) (by norm_num))

lemma poly_error (r a b d e A C q : ℝ)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hlo : -r ≤ a*d+b*e) (hhi : a*d+b*e ≤ r)
    (hd : d^2 ≤ r) (he : e^2 ≤ r) (hC : 0 ≤ C) :
    a*(A+C*(q+d)^2)+b*(A+C*(q+e)^2) ≤ A+C*q^2+C*r*(2+q^2) := by
  let t := a*d+b*e
  have ht : |t| ≤ r := abs_le.mpr ⟨hlo,hhi⟩
  have hst : 2*q*t ≤ r*(1+q^2) := by
    calc
      2*q*t ≤ 2*(|q| * |t|) := by
        rw [← abs_mul]
        nlinarith [le_abs_self (q*t)]
      _ ≤ 2*(|q| * r) := by gcongr
      _ ≤ r*(1+q^2) := by
        have : 2*|q| ≤ 1+q^2 := by
          rcases le_total 0 q with h | h
          · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (q-1)]
          · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (q+1)]
        calc
          _ = r*(2*|q|) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this hr
  have hvar : a*d^2+b*e^2 ≤ r := by
    calc
      _ ≤ a*r+b*r := add_le_add (mul_le_mul_of_nonneg_left hd ha) (mul_le_mul_of_nonneg_left he hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  calc
    _ = (a+b)*(A+C*q^2)+C*(2*q*t+(a*d^2+b*e^2)) := by dsimp [t]; ring
    _ ≤ _ := by
      rw [hab, one_mul]
      have := mul_le_mul_of_nonneg_left (add_le_add hst hvar) hC
      linarith

lemma absorb (r A C q : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/20)
    (hA : A ≤ 1) (hC : 0 ≤ C) (hC' : C ≤ 13) :
    (1+2*r)*(A+C*q^2+C*r*(2+q^2)) ≤ (A+32*r)+(C+48*r)*q^2 := by
  have h₁ : 2*(A+C*q^2) ≤ 2+26*q^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC') (sq_nonneg q)]
  have h₂ : (1+2*r)*C ≤ 143/10 := by
    calc
      _ ≤ (11/10)*13 := mul_le_mul (by linarith) hC' hC (by norm_num)
      _ = _ := by norm_num
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2+q^2 by positivity)
  calc
    _ = A+C*q^2+r*(2*(A+C*q^2)+(1+2*r)*C*(2+q^2)) := by ring
    _ ≤ A+C*q^2+r*(32+48*q^2) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hr
      nlinarith [sq_nonneg q]
    _ = _ := by ring

lemma transport (M K A C q w₁ w₂ : ℝ) (hM : 128 ≤ M) (hK : 2 ≤ K) (hKM : K ≤ M+1)
    (hA' : A ≤ 1) (hC : 0 ≤ C) (hC' : C ≤ 13)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (h₁ : (M-1+(K-1)/M)*w₁ ≤ A+C*(q+(K-1)/(M*(M+1)))^2)
    (h₂ : (M-1+(K-2)/M)*w₂ ≤ A+C*(q+(K-1)/(M*(M+1))-1/M)^2) :
    (M+K/(M+1))*((M+1-K)*w₁+(K-2)*w₂)/M ≤
      (A+32/(M*(M-1)))+(C+48/(M*(M-1)))*q^2 := by
  have hM0 : 0 < M := by linarith
  have hMm : 0 < M-1 := by linarith
  have hMp : 0 < M+1 := by positivity
  let r := 1/(M*(M-1))
  let a := (M+1-K)/(M-1)
  let b := (K-2)/(M-1)
  let d := (K-1)/(M*(M+1))
  let e := d-1/M
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r ≤ 1/20 := by
    apply (div_le_iff₀ (mul_pos hM0 hMm)).2
    nlinarith
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hKM) hMm.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hK) hMm.le
  have hab : a+b=1 := by
    dsimp [a,b]
    rw [← add_div]
    convert div_self hMm.ne' using 1 <;> ring
  have hd0 : 0 ≤ d := div_nonneg (by linarith) (by positivity)
  have hdp : d ≤ 1/M := by
    dsimp [d]
    rw [mul_comm M (M+1), ← div_div]
    apply div_le_div_of_nonneg_right _ hM0.le
    exact (div_le_one hMp).2 (by linarith)
  have ht : (1/M)^2 ≤ r := by
    dsimp [r]
    apply (le_div_iff₀ (mul_pos hM0 hMm)).2
    field_simp
    nlinarith
  have hds : d^2 ≤ r := (pow_le_pow_left₀ hd0 hdp _).trans ht
  have hes : e^2 ≤ r := by
    calc
      _ = (-e)^2 := by ring
      _ ≤ (1/M)^2 := by
        have hne : 0 ≤ -e := by dsimp [e]; linarith
        have hle : -e ≤ 1/M := by dsimp [e]; linarith
        exact pow_le_pow_left₀ hne hle _
      _ ≤ r := ht
  have hmean : a*d+b*e = (M+3-2*K)/(M+1)*r := by
    dsimp [a,b,e,d,r]
    field_simp
    ring
  have hunit : -(1:ℝ) ≤ (M+3-2*K)/(M+1) ∧ (M+3-2*K)/(M+1) ≤ 1 := by
    constructor
    · apply (le_div_iff₀ hMp).2; linarith
    · apply (div_le_iff₀ hMp).2; linarith
  have hlo : -r ≤ a*d+b*e := by rw [hmean]; simpa using mul_le_mul_of_nonneg_right hunit.1 hr
  have hhi : a*d+b*e ≤ r := by rw [hmean]; simpa using mul_le_mul_of_nonneg_right hunit.2 hr
  have hscale (J : ℝ) (hJ : 0 ≤ J) (hJK : K-2 ≤ J) :
      (M+K/(M+1))*(M-1)/M ≤ (1+2*r)*(M-1+J/M) := by
    have hdiff : K/(M+1)-J/M ≤ 2/M := by
      rw [sub_le_iff_le_add, ← add_div]
      have h₁ : K/(M+1) ≤ K/M := by gcongr <;> linarith
      exact h₁.trans (div_le_div_of_nonneg_right (by linarith) hM0.le)
    have hx : 0 ≤ K/(M+1) := by positivity
    have hrM : r*(M-1)=1/M := by dsimp [r]; field_simp
    calc
      _ = M-1+K/(M+1)-(K/(M+1))/M := by field_simp; ring
      _ ≤ M-1+J/M+2/M := by linarith only [hdiff, div_nonneg hx hM0.le]
      _ = M-1+J/M+2*(r*(M-1)) := by rw [hrM]; ring
      _ ≤ _ := by nlinarith only [mul_nonneg hr (div_nonneg hJ hM0.le)]
  have hw₁' := (mul_le_mul_of_nonneg_right (hscale (K-1) (by linarith) (by linarith)) hw₁).trans
    (show (1+2*r)*(M-1+(K-1)/M)*w₁ ≤ (1+2*r)*(A+C*(q+d)^2) by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₁ (by positivity))
  have hw₂' := (mul_le_mul_of_nonneg_right (hscale (K-2) (by linarith) (by linarith)) hw₂).trans
    (show (1+2*r)*(M-1+(K-2)/M)*w₂ ≤ (1+2*r)*(A+C*(q+e)^2) by
      rw [mul_assoc, show q+e=q+d-1/M by dsimp [e]; ring]
      exact mul_le_mul_of_nonneg_left h₂ (by positivity))
  calc
    _ = a*((M+K/(M+1))*(M-1)/M*w₁) + b*((M+K/(M+1))*(M-1)/M*w₂) := by dsimp [a,b]; field_simp
    _ ≤ a*((1+2*r)*(A+C*(q+d)^2))+b*((1+2*r)*(A+C*(q+e)^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hw₁' ha) (mul_le_mul_of_nonneg_left hw₂' hb)
    _ = (1+2*r)*(a*(A+C*(q+d)^2)+b*(A+C*(q+e)^2)) := by ring
    _ ≤ (1+2*r)*(A+C*q^2+C*r*(2+q^2)) :=
      mul_le_mul_of_nonneg_left (poly_error r a b d e A C q hr ha hb hab hlo hhi hds hes hC) (by positivity)
    _ ≤ (A+32*r)+(C+48*r)*q^2 := absorb r A C q hr hr' hA' hC hC'
    _ = _ := by dsimp [r]; ring

noncomputable def phase (n : ℕ) : ℝ := (∑ i ∈ range n, 1/((i:ℝ)+1)) - ∑ i ∈ range 128, 1/((i:ℝ)+1)
noncomputable def tErr (n : ℕ) : ℝ := 1/127-1/((n:ℝ)-1)
noncomputable def A (n : ℕ) : ℝ := 18/25+32*tErr n
noncomputable def C (n : ℕ) : ℝ := 12+48*tErr n

lemma phase_step (m : ℕ) : phase (m+1) = phase m + 1/((m:ℝ)+1) := by
  unfold phase
  rw [sum_range_succ]
  ring

lemma tErr_bounds (n : ℕ) (hn : 128 ≤ n) : 0 ≤ tErr n ∧ tErr n ≤ 1/127 := by
  have hcn : (128:ℝ) ≤ n := by exact_mod_cast hn
  unfold tErr
  constructor
  · apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · have : 0 ≤ 1/((n:ℝ)-1) := div_nonneg (by norm_num) (by linarith)
    linarith

lemma envelope (n k : ℕ) (hn : 128 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ n) (z : ℤ) :
    ((n:ℝ)-1+(k:ℝ)/n)*W n k ≤ A n+C n*((k:ℝ)/n-phase n-z)^2 := by
  induction n, hn using Nat.le_induction generalizing k z with
  | base =>
    have hp : phase 128=0 := sub_self _
    have ht : tErr 128=0 := by norm_num [tErr]
    rw [hp]
    unfold A C
    rw [ht]
    norm_num
    exact seed k hk hk' z
  | succ m hm ih =>
    have hM : (128:ℝ) ≤ m := by exact_mod_cast hm
    have hM0 : 0 < (m:ℝ) := by linarith
    have hMm : 0 < (m:ℝ)-1 := by linarith
    have hMp : 0 < (m:ℝ)+1 := by positivity
    have hA : 0 ≤ A m := by unfold A; linarith [(tErr_bounds m hm).1]
    have hA' : A m ≤ 1 := by unfold A; linarith [(tErr_bounds m hm).2]
    have hC : 0 ≤ C m := by unfold C; linarith [(tErr_bounds m hm).1]
    have hC' : C m ≤ 13 := by unfold C; linarith [(tErr_bounds m hm).2]
    let q := (k:ℝ)/((m:ℝ)+1)-phase (m+1)-z
    let r := 1/((m:ℝ)*((m:ℝ)-1))
    have ht : tErr (m+1)=tErr m+r := by
      unfold tErr
      push_cast
      dsimp [r]
      field_simp [hM0.ne', hMm.ne']
      ring
    have hAs : A (m+1)=A m+32/((m:ℝ)*((m:ℝ)-1)) := by unfold A; rw [ht]; dsimp [r]; ring
    have hCs : C (m+1)=C m+48/((m:ℝ)*((m:ℝ)-1)) := by unfold C; rw [ht]; dsimp [r]; ring
    rw [hAs,hCs,w_step m k (by omega) hk hk']
    push_cast
    change ((m:ℝ)+1-1+(k:ℝ)/((m:ℝ)+1))*_ ≤ _+_*q^2
    rw [add_sub_cancel_right]
    by_cases he : k=1
    · subst k
      simp only [if_true, Nat.cast_one]
      have hq : q = 1-phase m-((z+1 : ℤ):ℝ) := by dsimp [q]; rw [phase_step]; push_cast; ring
      have hprev := ih m (by omega) le_rfl (z+1)
      rw [div_self hM0.ne', sub_add_cancel, ← hq] at hprev
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have hδ : 1/((m:ℝ)+1) ≤ r*(m:ℝ) := by
        have hh : r*(m:ℝ)=1/((m:ℝ)-1) := by dsimp [r]; field_simp
        rw [hh]
        exact one_div_le_one_div_of_le hMm (by linarith)
      have hp : (m:ℝ)+1/((m:ℝ)+1) ≤ (1+r)*(m:ℝ) := by linarith only [hδ]
      calc
        _ ≤ (1+r)*((m:ℝ)*W m m) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hp (w_nonneg _ _ le_rfl)
        _ ≤ (1+r)*(A m+C m*q^2) := mul_le_mul_of_nonneg_left hprev (by positivity)
        _ ≤ (A m+32/((m:ℝ)*((m:ℝ)-1)))+(C m+48/((m:ℝ)*((m:ℝ)-1)))*q^2 := by
          have h₁ : r*A m ≤ r*1 := mul_le_mul_of_nonneg_left hA' hr
          have h₂ : r*C m ≤ r*13 := mul_le_mul_of_nonneg_left hC' hr
          have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg q)
          have h₄ := mul_nonneg hr (sq_nonneg q)
          rw [show 32/((m:ℝ)*((m:ℝ)-1))=32*r by dsimp [r]; ring,
            show 48/((m:ℝ)*((m:ℝ)-1))=48*r by dsimp [r]; ring]
          nlinarith only [h₁,h₃,h₄,hr]
    · rw [if_neg he]
      have hk2 : 2 ≤ k := by omega
      have hk2r : (2:ℝ) ≤ k := by exact_mod_cast hk2
      have hkmr : (k:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hk'
      push_cast [Nat.cast_sub hk', Nat.cast_sub hk2, Nat.cast_sub hk]
      have hq1 : (k:ℝ)-1 = ((k-1 : ℕ):ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]
      have hq2 : (k:ℝ)-2 = ((k-2 : ℕ):ℝ) := by rw [Nat.cast_sub hk2]; norm_num
      have hp₁ : ((k:ℝ)-1)/(m:ℝ)-phase m-z = q+((k:ℝ)-1)/((m:ℝ)*((m:ℝ)+1)) := by
        dsimp [q]
        rw [phase_step]
        field_simp
        ring
      have hp₂ : ((k:ℝ)-2)/(m:ℝ)-phase m-z = q+((k:ℝ)-1)/((m:ℝ)*((m:ℝ)+1))-1/(m:ℝ) := by
        rw [← hp₁]
        ring
      have hv₁ := ih (k-1) (by omega) (by omega) z
      rw [← hq1, hp₁] at hv₁
      have hv₂ : ((m:ℝ)-1+((k:ℝ)-2)/(m:ℝ))*W m (k-2) ≤
          A m+C m*(q+((k:ℝ)-1)/((m:ℝ)*((m:ℝ)+1))-1/(m:ℝ))^2 := by
        by_cases hh : k-2=0
        · rw [hh,w_zero,mul_zero]
          positivity
        · have hv := ih (k-2) (by omega) (by omega) z
          rw [← hq2, hp₂] at hv
          exact hv
      rw [← mul_div_assoc]
      exact transport m k (A m) (C m) q _ _ hM hk2r hkmr hA' hC hC'
        (w_nonneg _ _ (by omega)) (w_nonneg _ _ (by omega)) hv₁ hv₂

lemma phase_close (N : ℕ) (L : ℝ) : ∃ n : ℕ, N ≤ n ∧ 200 ≤ n ∧
    ∃ t : ℤ, L+(t:ℝ) ≤ phase n ∧ phase n ≤ L+t+1/(n:ℝ) := by
  classical
  let M := max N 200
  have hN : N ≤ M := le_max_left _ _
  have h200 : 200 ≤ M := le_max_right _ _
  let t : ℤ := ⌊phase M-L⌋+1
  have ht : phase M < L+(t:ℝ) := by
    have hh : phase M-L < (t:ℝ) := by simp [t, Int.lt_floor_add_one]
    linarith
  have hmono : Monotone phase := monotone_nat_of_le_succ (fun m => by
    rw [phase_step]
    exact le_add_of_nonneg_right (by positivity))
  have hex : ∃ n : ℕ, L+(t:ℝ) ≤ phase n := by
    obtain ⟨n,hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_ge_atTop (L+(t:ℝ)+ ∑ i ∈ range 128, 1/((i:ℝ)+1)))).exists
    exact ⟨n, le_sub_iff_add_le.mpr hn⟩
  let n := Nat.find hex
  have hh : L+(t:ℝ) ≤ phase n := Nat.find_spec hex
  have hMn : M < n := lt_of_not_ge (fun h => (not_lt_of_ge (hh.trans (hmono h))) ht)
  have hp : n-1+1=n := by omega
  have hpc : ((n-1:ℕ):ℝ)+1=n := by exact_mod_cast hp
  have hprev : phase (n-1) < L+(t:ℝ) := lt_of_not_ge (Nat.find_min hex (by omega : n-1<n))
  refine ⟨n,hN.trans hMn.le,h200.trans hMn.le,t,hh,?_⟩
  have he := phase_step (n-1)
  rw [hp,hpc] at he
  linarith

lemma no_limit (B : ℕ → ℕ) (L : ℝ) (hB : ∀ n, 1 ≤ n → IsBest 1 n (B n)) :
    ¬ Tendsto (fun n : ℕ => (B n : ℝ)/(n:ℝ)) atTop (𝓝 L) := by
  intro h
  have hev : ∀ᶠ n : ℕ in atTop, |(B n : ℝ)/(n:ℝ)-L| < 1/200 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using h.eventually (Metric.ball_mem_nhds L (by norm_num : (0:ℝ) < 1/200))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  obtain ⟨n,hnN,hn200,t,ht1,ht2⟩ := phase_close N L
  have hn128 : 128 ≤ n := by omega
  have hn : 1 ≤ n := by omega
  obtain ⟨h1,h2,_⟩ := hB n hn
  have hc : (200:ℝ) ≤ n := by exact_mod_cast hn200
  have hinv : 1/(n:ℝ) ≤ 1/200 := one_div_le_one_div_of_le (by norm_num) hc
  have hp0 : 0 ≤ (B n:ℝ)/(n:ℝ) := by positivity
  have hp1 := abs_lt.mp (hN n hnN)
  have hu := envelope n (B n) hn128 h1 h2 (-t)
  simp only [Int.cast_neg] at hu
  let q := (B n:ℝ)/(n:ℝ)-phase n-(-(t:ℝ))
  have hq : |q| ≤ 1/100 := abs_le.mpr ⟨by dsimp [q]; linarith,by dsimp [q]; linarith⟩
  have hq2 : q^2 ≤ (1/100:ℝ)^2 := by rw [← sq_abs]; gcongr
  have ha : A n ≤ 49/50 := by unfold A; linarith [(tErr_bounds n hn128).2]
  have hC : C n ≤ 13 := by unfold C; linarith [(tErr_bounds n hn128).2]
  have hD : (99/100:ℝ)*(n:ℝ) ≤ (n:ℝ)-1+(B n:ℝ)/(n:ℝ) := by linarith
  have hupper : ((n:ℝ)-1+(B n:ℝ)/(n:ℝ))*W n (B n) ≤ 49/50+13*(1/100:ℝ)^2 := by
    apply hu.trans
    apply add_le_add ha
    exact mul_le_mul hC hq2 (sq_nonneg _) (by norm_num)
  have hlower : (99/100:ℝ) ≤ ((n:ℝ)-1+(B n:ℝ)/(n:ℝ))*W n (B n) := calc
    _ ≤ (99/100:ℝ)*((n:ℝ)*W n (B n)) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (best_lower B hB n hn) (by norm_num : (0:ℝ) ≤ 99/100)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hD (w_nonneg _ _ h2)
  linarith only [hupper,hlower]

end Duel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363032.main) := by
  classical
  intro h
  have aux (n : ℕ) : ∃ b : ℕ, 1 ≤ n → IsBest 1 n b := by
    by_cases hn : 1 ≤ n
    · obtain ⟨b,hb,hmax⟩ := exists_max_image (Icc 1 n) (s 1 n) ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
      exact ⟨b,fun _ => ⟨(mem_Icc.mp hb).1,(mem_Icc.mp hb).2,fun k h₁ h₂ => hmax k (mem_Icc.mpr ⟨h₁,h₂⟩)⟩⟩
    · exact ⟨0,fun hh => (hn hh).elim⟩
  choose B hB using aux
  obtain ⟨L,hL⟩ := h.1 1 zero_lt_one le_rfl B hB
  exact Duel.no_limit B L hB hL
