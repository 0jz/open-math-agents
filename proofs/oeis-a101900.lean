import OMAStatements.S_oeis_a101900
namespace D
open Finset OMA.S_oeis_a101900
abbrev W := ℕ → Bool
def top : W := fun _ => true
def wt (b : W) (r : ℕ) : ℤ := if b r then -1 else 0
def step (b : W) (r : ℕ) : W := fun t => if t ≤ r then b t else decide (t ≠ r+1)
def join (n : ℕ) (b c : W) : W := fun t => if t < n then b t else c (t-n)
def F (n : ℕ) (b : W) : ℕ → ℤ
  | 0 => 1
  | m+1 => ∑ r ∈ range n, wt b r * F (n+1) (step b r) m
def K : ℕ → ℕ → W → ℕ → ℤ
  | 0,n,b,m => F n b m
  | j+1,n,b,m => ∑ t ∈ range (m+1), F n b t * K j (n+t) top (m-t)
lemma join_left {n r : ℕ} (h : r < n) (b c : W) : step (join n b c) r = join (n+1) (step b r) top := by
  funext t; simp [step,join,top]; grind
lemma join_right (n r : ℕ) (b c : W) : step (join n b c) (n+r) = join n b (step c r) := by
  funext t; by_cases ht : t-n=r+1 <;> simp [step,join,ht] <;> grind
lemma Kzero (j n : ℕ) (b : W) : K j n b 0 = 1 := by cases j with
  | zero => rfl
  | succ j => simp [K,F,Kzero j]
lemma Krec (j n : ℕ) (b : W) (m : ℕ) :
  K j n b (m+1) = (∑ r ∈ range n, wt b r * K j (n+1) (step b r) m) + (if j = 0 then 0 else K (j-1) n top (m+1)) := by
  cases j with
  | zero => simp [K,F]
  | succ j =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, K]
    rw [sum_range_succ']
    simp only [F, Nat.add_zero, Nat.sub_zero, one_mul, Nat.add_sub_add_right]
    simp_rw [sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl; intro i hi
    apply sum_congr rfl; intro t ht
    rw [show n + (t+1) = n+1+t by omega]
def E (n : ℕ) (b : W) (m j : ℕ) := if j ≤ m then K j n b (m-j) else 0
lemma Erec (n : ℕ) (b : W) (m j : ℕ) : E n b (m+1) j =
  (∑ r ∈ range n, wt b r * E (n+1) (step b r) m j) + (if j = 0 then 0 else E n top m (j-1)) := by
  by_cases h : j ≤ m
  · rw [E, if_pos (by omega), show m+1-j = (m-j)+1 by omega, Krec]
    by_cases hj : j=0
    · subst j; simp [E]
    · simp [E,h,hj, show j-1 ≤ m by omega, show m-(j-1) = m-j+1 by omega]
  · by_cases hj : j=m+1
    · subst j; simp [E,Kzero]
    · simp [E,h,show ¬ (j ≤ m+1) by omega,show ¬ (j-1 ≤ m) by omega]
lemma decomp (m u v : ℕ) (b c : W) : F (u+v) (join u b c) m =
  ∑ j ∈ range (m+1), F u b j * E v c m j := by
  induction m generalizing u v b c with
  | zero => simp [F,E,K]
  | succ m ih =>
    rw [F, sum_range_add]
    have left : (∑ x ∈ range u, wt (join u b c) x * F (u+v+1) (step (join u b c) x) m) =
      ∑ j ∈ range (m+1), F u b (j+1) * E v top m j := by
      rw [show u+v+1 = (u+1)+v by omega]
      simp_rw [F, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl; intro x hx
      rw [join_left (mem_range.mp hx), ih, mul_sum]
      simp [wt, join, mem_range.mp hx]
    have right : (∑ x ∈ range v, wt (join u b c) (u+x) * F (u+v+1) (step (join u b c) (u+x)) m) =
      ∑ j ∈ range (m+1), F u b j * (∑ x ∈ range v, wt c x * E (v+1) (step c x) m j) := by
      simp_rw [join_right, Nat.add_assoc, ih, mul_sum]
      rw [sum_comm]
      simp [join,wt,mul_left_comm]
    rw [left,right]
    simp_rw [Erec, mul_add, sum_add_distrib]
    nth_rw 3 [sum_range_succ]
    rw [sum_range_succ' (f := fun j => F u b j * (if j=0 then 0 else E v top m (j-1))) (n := m+1)]
    simp [E, add_comm]
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => if j.val ≤ i.val then F (j.val+1) top (i.val-j.val) else 0
def B (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => E 1 top i.val j.val
lemma shorten {n i : ℕ} (hi : i<n) (f : ℕ → ℤ) (hf : ∀ x > i, f x = 0) :
  ∑ x : Fin n, f x.val = ∑ x ∈ range (i+1), f x := by
  rw [Fin.sum_univ_eq_sum_range f]; exact (sum_subset (range_mono hi) (fun x _ hx => hf x (by simpa using hx))).symm
lemma Mp (n h : ℕ) (i j : Fin n) : (M n ^ (h+1)) i j = if j.val ≤ i.val then K h (j.val+1) top (i.val-j.val) else 0 := by
  induction h generalizing i j with
  | zero => simp [M,K]
  | succ h ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, M]
    let f := fun x : ℕ => (if x ≤ i.val then K h (x+1) top (i.val-x) else 0) * (if j.val ≤ x then F (j.val+1) top (x-j.val) else 0)
    change ∑ x : Fin n, f x.val = _
    rw [shorten i.isLt f (by intro x hx; simp [f,not_le.mpr hx])]
    by_cases hji : j.val ≤ i.val
    · rw [if_pos hji, K, show i.val+1 = j.val + (i.val-j.val+1) by omega, sum_range_add]
      have hz : ∑ x ∈ range j.val, f x = 0 := sum_eq_zero fun x hx => by simp [f,show ¬ (j.val ≤ x) by simpa using hx]
      rw [hz,zero_add]; apply sum_congr rfl; intro x hx
      simp [f, show j.val+x ≤ i.val by have := mem_range.mp hx; omega, mul_comm, Nat.add_right_comm, Nat.sub_add_eq]
    · rw [if_neg hji]; apply sum_eq_zero; intro x hx; simp [f,show ¬ (j.val ≤ x) by have := mem_range.mp hx; omega]
lemma Bp (n h : ℕ) (i z : Fin n) (hz : z.val=0) : (B n ^ (h+1)) i z = F (h+1) top i.val := by
  induction h generalizing i with
  | zero => simp [B,E,K,hz]
  | succ h ih =>
    rw [pow_succ',Matrix.mul_apply]; simp_rw [ih]
    have he : join (h+1) top top = top := by ext; simp [join,top]
    rw [← he,decomp]; rw [he]; unfold B
    rw [shorten i.isLt (fun x => E 1 top i.val x * F (h+1) top x) (by intro x hx; simp [E,not_le.mpr hx])]
    simp [mul_comm]
def block (k : ℕ) : W := fun x => decide (x ≠ k)
lemma bottom (k m : ℕ) : F (k+1) top (m+1) = F (k+1) (block k) (m+1) - F (k+2) (block (k+1)) m := by
  simp only [F, sum_range_succ]
  have eqs (r : ℕ) (hr : r < k) : step (block k) r = step top r := by funext x; simp [step, block, top]; grind
  have e : step top k = block (k+1) := by funext x; simp [step,block,top]; grind
  rw [e]; simp [wt,block,top,sub_eq_add_neg,-sum_neg_distrib]
  apply sum_congr rfl; intro r hr
  simp [ne_of_lt (mem_range.mp hr), eqs r (mem_range.mp hr)]
lemma rowsum (m k : ℕ) : ∑ j ∈ range (m+1), F (k+j+1) top (m-j) = F (k+1) (block k) m := by
  induction m generalizing k with
  | zero => simp [F]
  | succ m ih =>
    rw [sum_range_succ']; simp only [Nat.add_zero, Nat.sub_zero,Nat.add_sub_add_right]
    have H : (∑ j ∈ range (m+1), F (k+(j+1)+1) top (m-j)) = F (k+2) (block (k+1)) m := by
      convert ih (k+1) using 2 <;> congr 1 <;> omega
    rw [H,bottom]; ring
lemma tri (n : ℕ) : triangle n = M n ∧ triangle n = B n := by
  induction n with
  | zero => constructor <;> ext i <;> exact i.elim0
  | succ n ih =>
    have tail (k : Fin n) : nextRowTail (triangle n) k = F (k.val+2) top (n-(k.val+1)) ∧ nextRowTail (triangle n) k = K (k.val+1) 1 top (n-(k.val+1)) := by
      unfold nextRowTail; constructor
      · rw [ih.2,Bp n (k.val+1) _ _ rfl]
      · rw [ih.1,Mp n (k.val+1)]; simp
    have first : (if n=0 then 1 else -(∑ k : Fin n, nextRowTail (triangle n) k)) = F 1 top n := by
      cases n with
      | zero => rfl
      | succ n =>
        simp only [Nat.succ_ne_zero, if_false]; simp_rw [(tail _).1]
        have h := rowsum (n+1) 0
        rw [sum_range_succ'] at h
        have z : F 1 (block 0) (n+1) = 0 := by simp [F,wt,block]
        simp only [Nat.zero_add,Nat.sub_zero] at h
        rw [Fin.sum_univ_eq_sum_range (fun x => F (x+2) top (n+1-(x+1)))]
        change (∑ x ∈ range (n+1), F (x+2) top (n+1-(x+1))) + F 1 top (n+1) = F 1 (block 0) (n+1) at h
        rw [z] at h; omega
    suffices H : ∀ i j, triangle (n+1) i j = M (n+1) i j ∧ triangle (n+1) i j = B (n+1) i j from
      ⟨Matrix.ext fun i j => (H i j).1, Matrix.ext fun i j => (H i j).2⟩
    intro i j
    induction i using Fin.lastCases with
    | cast i =>
      induction j using Fin.lastCases with
      | cast j => simpa [triangle, i.isLt, j.isLt,M,B] using And.intro (congrFun (congrFun ih.1 i) j) (congrFun (congrFun ih.2 i) j)
      | last => simp [triangle,i.isLt, M,B,E,not_le_of_gt i.isLt]
    | last =>
      induction j using Fin.cases with
      | zero => simp [triangle,first,M,B,E,K]
      | succ k => simpa [triangle,M,B,E, show k.val+1 ≤ n by omega] using tail k
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def good {n : ℕ} (p : Perm n) :=
  ∀ i j : Fin n, j < i → p i < p j → ∃ k,
    (j < k ∧ k < i ∧ p k < p i) ∨ (i < k ∧ p i < p k ∧ p k < p j)
def site {n : ℕ} (p : Perm n) (s : ℕ) := s ≤ n →
  ∀ i : Fin n, (p i).val < s → ∃ k,
    (k < i ∧ p k < p i) ∨ (i < k ∧ p i < p k ∧ (p k).val < s)
def extend {n : ℕ} (r : Fin (n+1)) (p : Perm n) : Perm (n+1) :=
  ((Equiv.Perm.decomposeFin.symm (0, p)).trans r.cycleRange.symm)
@[simp] lemma ez {n} (r : Fin (n+1)) (p : Perm n) : extend r p 0 = r := by simp [extend]
@[simp] lemma es {n} (r : Fin (n+1)) (p : Perm n) (i : Fin n) : extend r p i.succ = r.succAbove (p i) := by simp [extend]
lemma sb {n} (r : Fin (n+1)) (v : Fin n) : (r.succAbove v).val = if v.val < r.val then v.val else v.val + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by exact h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by exact Nat.le_of_not_gt h)]; rfl
lemma good_ext {n} (r : Fin (n+1)) (p : Perm n) : good (extend r p) ↔ good p ∧ site p r.val := by
  simp only [good, site, Nat.le_of_lt_succ r.isLt, Fin.forall_fin_succ, Fin.exists_fin_succ, es, ez, Fin.not_lt_zero, Fin.succ_pos, Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff, false_and, and_false, false_or, true_and, forall_const, IsEmpty.forall_iff, exists_or]
  grind [Fin.succAbove_lt_iff_castSucc_lt, Fin.lt_def, Fin.val_castSucc]
lemma site_ext {n} (r : Fin (n+1)) (p : Perm n) (hr : site p r.val) (s : ℕ) :
    site (extend r p) s ↔ if s ≤ r then site p s else s ≠ r.val + 1 := by
  by_cases hsn : n+1 < s
  · simp [site, show ¬s ≤ n+1 by omega, show ¬s ≤ r.val by omega, show s ≠ r.val + 1 by omega]
  have hn : r.val ≤ n := by omega
  simp only [site, show s ≤ n+1 by omega, true_implies, Fin.forall_fin_succ, Fin.exists_fin_succ, es, ez, Fin.not_lt_zero, Fin.succ_pos, Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff, false_and, false_or, or_false, true_and]
  simp only [Fin.lt_def, sb]
  split_ifs with hs
  · simp only [show s ≤ n by omega, true_implies]
    grind
  · constructor
    · rintro ⟨h,_⟩ rfl
      specialize h (Nat.lt_succ_self _)
      grind
    · intro h
      constructor
      · intro _
        let x : Fin n := ⟨r.val, by omega⟩
        refine ⟨p.symm x, ?_⟩
        simp [x]; omega
      · intro i hi
        by_cases hy : (p i).val < r.val
        · obtain ⟨k,hk⟩ := hr hn i hy
          simp only [Fin.lt_def] at hk
          grind
        · grind
lemma exbij (n : ℕ) : Function.Bijective (Function.uncurry (extend (n:=n))) := by
  rw [Nat.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨r,p⟩ ⟨s,q⟩ h
    change extend r p = extend s q at h
    obtain rfl : r=s := by simpa using DFunLike.congr_fun h 0
    suffices p=q by simp [this]
    ext i : 1; simpa using DFunLike.congr_fun h i.succ
  · simp [Fintype.card_perm, Nat.factorial_succ]
def flip (n : ℕ) : Perm n ≃ Perm n := Fin.revPerm.permCongr
lemma flgood {n : ℕ} (p : Perm n) : good (flip n p) ↔ AvoidsDotted231 p := by
  simp only [good,flip,Equiv.permCongr_apply, Fin.revPerm_apply, Fin.revPerm_symm,Fin.rev_lt_rev]
  constructor
  · intro h i j hij hp
    obtain ⟨k,hk⟩ := h i.rev j.rev (by simpa) (by simpa using hp)
    use k.rev; simp only [Fin.rev_rev] at hk; simp only [Fin.lt_def,Fin.val_rev] at hk ⊢; omega
  · intro h i j hij hp
    obtain ⟨k,hk⟩ := h i.rev j.rev (by simpa using hij) hp
    use k.rev; simp only [Fin.rev_rev]; simp only [Fin.lt_def,Fin.val_rev] at hk ⊢; omega
instance {n : ℕ} (p : Perm n) : Decidable (good p) := by unfold good; infer_instance
instance {n : ℕ} (p : Perm n) (r : ℕ) : Decidable (site p r) := by unfold site; infer_instance
def active {n} (p : Perm n) : W := fun r => decide (site p r)
def S (n m : ℕ) : ℤ := ∑ p : Perm n, if good p then F (n+1) (active p) m else 0
lemma count (n : ℕ) : (F 1 top n).natAbs = avoidingCount n := by
  classical
  have H (l m : ℕ) : S (l+1) m = - S l (m+1) := by
    let e := Equiv.ofBijective _ (exbij l)
    unfold S
    rw [← e.sum_comp (fun p => if good p then F (l+1+1) (active p) m else 0)]
    rw [Fintype.sum_prod_type, sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl; intro p hp
    change (∑ r : Fin (l+1), if good (extend r p) then F (l+1+1) (active (extend r p)) m else 0) = _
    by_cases hg : good p
    · simp only [good_ext,hg,true_and,if_true,F]
      rw [← Fin.sum_univ_eq_sum_range, ← sum_neg_distrib]
      apply sum_congr rfl; intro r _
      by_cases hr : site p r.val
      · have he : active (extend r p) = step (active p) r.val := by
          funext s; simp only [active,step]; split_ifs with h <;> simp_all [site_ext r p hr s]
        simp [hr,he,wt,active]
      · simp [hr,wt,active]
    · simp [good_ext,hg]
  have G (l m : ℕ) : (S l m).natAbs = (F 1 top (m+l)).natAbs := by
    induction l generalizing m with
    | zero =>
      have ha (p : Perm 0) : active p = top := by funext; simp [active,site,top]
      have hg (p : Perm 0) : good p := by intro i; exact i.elim0
      simp [S,ha,hg]
    | succ l ih => rw [H,Int.natAbs_neg,ih]; congr 2 <;> omega
  have hu := (flip n).sum_comp (fun p => if good p then (1:ℤ) else 0)
  have hg := G n 0
  simp only [S,F,Nat.zero_add] at hg
  rw [← hu] at hg
  simp [flgood,avoidingCount] at hg ⊢
  exact hg.symm
end D

theorem OMA.solution : type_of% @OMA.S_oeis_a101900.main := by
  intro n
  simpa [S_oeis_a101900.a,(D.tri (n+1)).1,D.M] using D.count n