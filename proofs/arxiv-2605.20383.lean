import OMAStatements.S_arxiv_2605_20383

open OMA.S_arxiv_2605_20383
open scoped BigOperators
namespace OMA

def swapTwo (a : ℤ) : ℤ := if a % 2 = 0 then a - 1 else a + 1
lemma swapTwo_invol : Function.Involutive swapTwo := by
  intro a
  unfold swapTwo
  split <;> split <;> omega
def sw : Equiv.Perm ℤ := swapTwo_invol.toPerm swapTwo
lemma sw_per (a : ℤ) : sw (a + (2 : ℕ)) = sw a + (2 : ℕ) := by
  change swapTwo (a + 2) = swapTwo a + 2
  unfold swapTwo
  split <;> split <;> omega

lemma lat_mem (w : Equiv.Perm ℤ) (i : ℤ) (v : Ambient 2) :
    v ∈ coordinateLattice 2 w i ↔ ∀ (r : Fin 2) (a : ℤ),
      i < w.symm ((r.val : ℤ) + 1 - 2 * a) → (v r).coeff a = 0 := by
  constructor
  · intro hv
    refine Submodule.span_induction (p := fun x _ => ∀ (r : Fin 2) (a : ℤ),
      i < w.symm ((r.val : ℤ) + 1 - 2 * a) → (x r).coeff a = 0) ?_ ?_ ?_ ?_ hv
    · intro x hx
      exact hx
    · simp
    · intro x y _ _ hx hy r a ha
      simp [hx r a ha, hy r a ha]
    · intro c x _ hx r a ha
      change (c • x r).coeff a = 0
      simp [hx r a ha]
  · intro hv
    apply Submodule.subset_span (R := ℂ)
    exact hv

abbrev FA : FlagChain 2 := coordinateLattice 2 (Equiv.refl ℤ)
abbrev GA : FlagChain 2 := coordinateLattice 2 sw
abbrev CL := CommonLowering FA GA
lemma posn : InRelativePosition sw FA GA := ⟨LinearEquiv.refl _ _, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩

lemma mem_FA (i : ℤ) (v : Ambient 2) : v ∈ FA i ↔
    (∀ a : ℤ, i < 1 - 2*a → (v 0).coeff a = 0) ∧
    (∀ a : ℤ, i < 2 - 2*a → (v 1).coeff a = 0) := by
  rw [lat_mem]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0,h1⟩ r
    fin_cases r
    exacts [h0, h1]
lemma mem_GA (i : ℤ) (v : Ambient 2) : v ∈ GA i ↔
    (∀ a : ℤ, i < 2 - 2*a → (v 0).coeff a = 0) ∧
    (∀ a : ℤ, i < 1 - 2*a → (v 1).coeff a = 0) := by
  rw [lat_mem]
  have q0 (a : ℤ) : swapTwo (1 - 2*a) = 2-2*a := by
    unfold swapTwo
    split <;> omega
  have q1 (a : ℤ) : swapTwo (2 - 2*a) = 1-2*a := by
    unfold swapTwo
    split <;> omega
  constructor
  · intro h
    refine ⟨fun a ha => h 0 a ?_, fun a ha => h 1 a ?_⟩
    · change i < swapTwo (1 - 2*a)
      rwa [q0]
    · change i < swapTwo (2 - 2*a)
      rwa [q1]
  · rintro ⟨h0,h1⟩ r a ha
    fin_cases r
    · apply h0 a
      change i < swapTwo (1-2*a) at ha
      rwa [q0] at ha
    · apply h1 a
      change i < swapTwo (2-2*a) at ha
      rwa [q1] at ha

abbrev MT := Matrix (Fin 2) (Fin 2) ℂ
abbrev LT := Matrix (Fin 2) (Fin 2) LaurentField
abbrev EN := Module.End LaurentField (Ambient 2)
noncomputable abbrev em : EN ≃ₐ[LaurentField] LT := LinearMap.toMatrixAlgEquiv'
abbrev lowMat (M : LT) (l : ℤ) := ∀ r s a, a < l → (M r s).coeff a = 0
abbrev mc (M : LT) (l : ℤ) : MT := fun r s => (M r s).coeff l

lemma entry_bound (T : CL) : lowMat (em T.val) 1 := by
  intro r s a ha
  have bF (r : Fin 2) : Pi.single r (1 : LaurentField) ∈ FA ((r.val : ℤ)+1) := by
    rw [mem_FA]
    fin_cases r <;> constructor <;> intro b hb <;>
      simp [HahnSeries.coeff_one] <;>
      first | (change (1:ℤ) < 1-2*b at hb; omega) | (change (2:ℤ) < 2-2*b at hb; omega)
  have bG (r : Fin 2) : Pi.single r (1 : LaurentField) ∈ GA (2-(r.val : ℤ)) := by
    rw [mem_GA]
    fin_cases r <;> constructor <;> intro b hb <;>
      simp [HahnSeries.coeff_one] <;>
      first | (change (2:ℤ) < 2-2*b at hb; omega) | (change (1:ℤ) < 1-2*b at hb; omega)
  have f := (mem_FA _ _).mp ((T.property _ _).1 (bF s))
  have g := (mem_GA _ _).mp ((T.property _ _).2 (bG s))
  simp only [LinearMap.toMatrixAlgEquiv'_apply]
  fin_cases s <;> fin_cases r
  · exact f.1 a (by change (0:ℤ) < 1-2*a; omega)
  · exact f.2 a (by change (0:ℤ) < 2-2*a; omega)
  · exact g.1 a (by change (0:ℤ) < 2-2*a; omega)
  · exact g.2 a (by change (0:ℤ) < 1-2*a; omega)

lemma mul_low {x y : LaurentField} {l m a : ℤ}
    (hx : ∀ b < l, x.coeff b = 0) (hy : ∀ b < m, y.coeff b = 0)
    (ha : a < l+m) : (x*y).coeff a = 0 := by
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hab := (Finset.mem_antidiagonal.mp hij).2.2
  by_cases h : ij.1 < l
  · simp [hx _ h]
  · rw [hy ij.2 (by omega), mul_zero]

lemma mul_at {x y : LaurentField} {l m : ℤ}
    (hx : ∀ b < l, x.coeff b = 0) (hy : ∀ b < m, y.coeff b = 0) :
    (x*y).coeff (l+m) = x.coeff l * y.coeff m := by
  classical
  rw [HahnSeries.coeff_mul]
  by_cases hh : (l,m) ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (l+m)
  · rw [Finset.sum_eq_single_of_mem (l,m) hh]
    intro ij hij hne
    have hab := (Finset.mem_antidiagonal.mp hij).2.2
    by_cases h : ij.1 < l
    · simp [hx _ h]
    · rw [hy ij.2 (by by_contra! hm; apply hne; apply Prod.ext <;> dsimp <;> omega), mul_zero]
  · have hz : x.coeff l * y.coeff m = 0 := by
      rw [Finset.mem_antidiagonal] at hh
      simp only [HahnSeries.mem_support, and_true, not_and_or, not_not] at hh
      rcases hh with hh|hh <;> simp [hh]
    rw [hz]
    apply Finset.sum_eq_zero
    intro ij hij
    have hab := (Finset.mem_antidiagonal.mp hij).2.2
    by_cases h : ij.1 < l
    · simp [hx _ h]
    · have hlt : ij.2 < m := by
        by_contra! hm
        have he : ij = (l,m) := by apply Prod.ext <;> dsimp <;> omega
        exact hh (he ▸ hij)
      rw [hy _ hlt, mul_zero]

lemma matrix_power (M : LT) (hM : lowMat M 1) (k : ℕ) :
    lowMat (M^k) k ∧ mc (M^k) k = (mc M 1)^k := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero]
    constructor
    · intro r s a ha
      rw [Matrix.one_apply]
      split <;> simp [HahnSeries.coeff_one] <;> omega
    · ext r s
      rw [Matrix.one_apply, mc, Matrix.one_apply]
      split <;> simp [HahnSeries.coeff_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    constructor
    · intro r s a ha
      rw [Matrix.mul_apply, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun t _ => mul_low (ih.1 r t) (hM t s) ha
    · ext r s
      change ((M^k * M) r s).coeff ((k:ℤ)+1) = _
      rw [Matrix.mul_apply, HahnSeries.coeff_sum, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro t _
      rw [mul_at (ih.1 r t) (hM t s), ← ih.2]

lemma vec_low (M : LT) (v : Ambient 2) (l m a : ℤ) (hM : lowMat M l)
    (hv : ∀ s b, b < m → (v s).coeff b = 0) (ha : a < l+m) (r : Fin 2) :
    ((M.mulVec v) r).coeff a = 0 := by
  change (∑ t, M r t * v t).coeff a = 0
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun t _ => mul_low (hM r t) (hv t) ha

lemma vec_at (M : LT) (v : Ambient 2) (l m : ℤ) (hM : lowMat M l)
    (hv : ∀ s b, b < m → (v s).coeff b = 0) (r : Fin 2) :
    ((M.mulVec v) r).coeff (l+m) = ∑ t, (M r t).coeff l * (v t).coeff m := by
  change (∑ t, M r t * v t).coeff (l+m) = _
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun t _ => mul_at (hM r t) (hv t)

lemma zero_rank (T : EN) (hT : lowMat (em T) 1) (k : ℕ) (hk : ((mc (em T) 1)^k) 0 0 = 0) :
    quotientPowerRank T (FA (2*(k:ℤ)+1)) (GA 1) k = 0 := by
  have hmap (v : Ambient 2) (hv : v ∈ FA (2*(k:ℤ)+1)) : (T^k) v ∈ GA 1 := by
    have heq : (T^k) v = ((em T)^k).mulVec v := by
      conv_lhs => rw [← em.symm_apply_apply (T^k)]
      rw [map_pow, LinearMap.toMatrixAlgEquiv'_symm, Matrix.toLinAlgEquiv'_apply]
    rw [heq, mem_GA]
    obtain ⟨h0,h1⟩ := (mem_FA _ _).mp hv
    have hlow (r : Fin 2) (b : ℤ) (hb : b < -(k:ℤ)) : (v r).coeff b = 0 := by
      fin_cases r
      · exact h0 b (by omega)
      · exact h1 b (by omega)
    have h1' : (v 1).coeff (-(k:ℤ)) = 0 := h1 _ (by omega)
    obtain ⟨hP,hpc⟩ := matrix_power (em T) hT k
    have hneg (r : Fin 2) (a : ℤ) (ha : a < 0) : ((((em T)^k).mulVec v) r).coeff a = 0 :=
      vec_low _ _ (k:ℤ) (-(k:ℤ)) a hP hlow (by omega) r
    refine ⟨fun a ha => ?_, fun a ha => hneg 1 a (by omega)⟩
    by_cases hn : a < 0
    · exact hneg 0 a hn
    · have hz : a = 0 := by omega
      subst a
      have hh := vec_at _ v (k:ℤ) (-(k:ℤ)) hP hlow 0
      rw [add_neg_cancel, Fin.sum_univ_two, h1', mul_zero, add_zero] at hh
      have hs : (((em T)^k) 0 0).coeff k = 0 :=
        (congrArg (fun M : MT => M 0 0) hpc).trans hk
      rw [hh,hs,zero_mul]
  unfold quotientPowerRank
  dsimp only
  have hb : Submodule.span ℂ ((fun v : Ambient 2 => (GA 1).mkQ ((T^k) v)) '' (FA (2*(k:ℤ)+1) : Set (Ambient 2))) = ⊥ := by
    apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro _ ⟨v,hv,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    exact (Submodule.Quotient.mk_eq_zero (GA 1)).mpr (hmap v hv)
  rw [hb, finrank_bot]

noncomputable def fromMat (M : LT) (hM : lowMat M 1) : CL := by
  refine ⟨em.symm M, ?_⟩
  intro i v
  rw [LinearMap.toMatrixAlgEquiv'_symm, Matrix.toLinAlgEquiv'_apply]
  have step (hv : ∀ r : Fin 2, ∀ b : ℤ, i < 1-2*b → (v r).coeff b = 0)
      (r : Fin 2) (a : ℤ) (ha : i-1 < 2-2*a) : ((M.mulVec v) r).coeff a = 0 :=
    vec_low M v 1 a a hM (fun s b hb => hv s b (by omega)) (by omega) r
  constructor
  · rw [mem_FA, mem_FA]
    rintro ⟨h0,h1⟩
    have hv (r : Fin 2) (b : ℤ) (hb : i < 1-2*b) : (v r).coeff b = 0 := by
      fin_cases r
      · exact h0 b hb
      · exact h1 b (by omega)
    exact ⟨fun a ha => step hv 0 a (by omega), fun a ha => step hv 1 a ha⟩
  · rw [mem_GA, mem_GA]
    rintro ⟨h0,h1⟩
    have hv (r : Fin 2) (b : ℤ) (hb : i < 1-2*b) : (v r).coeff b = 0 := by
      fin_cases r
      · exact h0 b (by omega)
      · exact h1 b hb
    exact ⟨fun a ha => step hv 0 a ha, fun a ha => step hv 1 a (by omega)⟩

lemma op_entry (T : EN) (a : Fin 2 × Fin 2 × ℤ) :
    operatorCoeff T a = (em T a.1 a.2.1).coeff a.2.2 := by
  rw [LinearMap.toMatrixAlgEquiv'_apply]
  unfold operatorCoeff
  have hx : (fun r : Fin 2 => if r = a.2.1 then (1:LaurentField) else 0) = Pi.single a.2.1 1 := by
    funext r
    simp [Pi.single_apply]
  rw [hx]

noncomputable def liftMat (M : MT) : LT := fun r s => HahnSeries.single (1:ℤ) (M r s)
lemma lift_low (M : MT) : lowMat (liftMat M) 1 := by
  intro r s a ha
  exact HahnSeries.coeff_single_of_ne (ne_of_lt ha)

noncomputable def vary (T : CL) (M : MT) : CL :=
  fromMat (em T.val + liftMat (M - mc (em T.val) 1)) (by
    intro r s a ha
    change ((em T.val r s) + (liftMat (M - mc (em T.val) 1) r s)).coeff a = 0
    rw [HahnSeries.coeff_add, entry_bound T r s a ha, lift_low _ r s a ha, add_zero])

lemma vary_entry (T : CL) (M : MT) (a : Fin 2 × Fin 2 × ℤ) :
    operatorCoeff (vary T M).val a = if a.2.2 = 1 then M a.1 a.2.1 else operatorCoeff T.val a := by
  simp only [op_entry, vary, fromMat, AlgEquiv.apply_symm_apply]
  change (((em T.val) a.1 a.2.1) + HahnSeries.single (1:ℤ) ((M - mc (em T.val) 1) a.1 a.2.1)).coeff a.2.2 = _
  by_cases h : a.2.2 = 1
  · simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, h, if_pos, Matrix.sub_apply, mc]
    abel
  · simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, if_neg h, add_zero]

lemma vary_lead (T : CL) (M : MT) : mc (em (vary T M).val) 1 = M := by
  ext r s
  simpa only [op_entry, Prod.fst, Prod.snd, if_true] using vary_entry T M (r,s,1)

lemma vary_base (T : CL) : vary T (mc (em T.val) 1) = T := by
  apply Subtype.ext
  apply em.injective
  simp only [vary, fromMat, AlgEquiv.apply_symm_apply, sub_self]
  have h : liftMat 0 = 0 := by
    ext r s
    simp [liftMat]
  rw [h, add_zero]

abbrev raw (k : ℕ) : List ℤ := (List.range (2*k+1)).map (fun r : ℕ => sw (2 + (r : ℤ)))
lemma raw_succ (k : ℕ) : raw (k+1) = raw k ++ [2*(k : ℤ)+4, 2*(k : ℤ)+3] := by
  have hk : 2*(k+1)+1 = (2*k+1)+1+1 := by omega
  unfold raw
  rw [hk, List.range_succ, List.range_succ (n := 2*k+1), List.map_append, List.map_append, List.map_singleton, List.map_singleton, List.append_assoc]
  congr 1
  change [swapTwo (2 + (((2*k+1) : ℕ) : ℤ)), swapTwo (2 + (((2*k+1+1) : ℕ) : ℤ))] = _
  have h1 : (2 + (↑(2*k+1) : ℤ)) % 2 ≠ 0 := by omega
  have h2 : (2 + (↑(2*k+1+1) : ℤ)) % 2 = 0 := by omega
  simp only [swapTwo, if_neg h1, if_pos h2, List.cons.injEq, and_true]
  constructor <;> omega
lemma raw_bound (k : ℕ) (x : ℤ) (hx : x ∈ raw k) : x ≤ 2*(k : ℤ)+2 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at ha
  change swapTwo (2 + (a : ℤ)) ≤ _
  unfold swapTwo
  split <;> omega
lemma ins_append (row tail : List ℤ) (x : ℤ) (hx : ∀ y ∈ row, y < x) :
    insertRow x (row ++ tail) = ((row ++ (insertRow x tail).1), (insertRow x tail).2) := by
  induction row with
  | nil => simp
  | cons y row ih =>
    have hy : ¬ x < y := by have := hx y (by simp); omega
    simp [insertRow, hy, ih (fun y hy => hx y (by simp [hy]))]
lemma raw_fold (k : ℕ) : ∃ row rows,
    (raw k).foldl (fun rows x => insertTableau x rows) [] = row :: rows ∧
    row.length = k+1 ∧ ∀ y ∈ row, y ≤ 2*(k : ℤ)+1 := by
  induction k with
  | zero => exact ⟨[1], [], rfl, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨row,rows,he,hl,hb⟩ := ih
    let x : ℤ := 2*(k : ℤ)+4
    let y : ℤ := 2*(k : ℤ)+3
    have hx : ∀ z ∈ row, z < x := fun z hz => by have := hb z hz; dsimp [x]; omega
    have hy : ∀ z ∈ row, z < y := fun z hz => by have := hb z hz; dsimp [y]; omega
    have hxy : y < x := by dsimp [y,x]; omega
    refine ⟨row ++ [y], insertTableau x rows, ?_, by simp [hl], ?_⟩
    · rw [raw_succ, List.foldl_append, he]
      change insertTableau y (insertTableau x (row :: rows)) = _
      have h₁ := ins_append row [] x hx
      rw [List.append_nil] at h₁
      have h₂ := ins_append row [x] y hy
      simp only [insertRow, if_pos hxy] at h₂
      simp [insertTableau, h₁, h₂, insertRow]
    · intro z hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz|rfl
      · have := hb z hz
        omega
      · dsimp [y]
        omega
abbrev cols (n : ℕ) : List ℤ := (List.range n).map (fun r : ℕ => 2+(r : ℤ))
lemma word_calc (m : ℕ) : ((cols (2*(m+1)+1+1)).filter (fun c => decide (sw c ≤ 2 * (↑(m+1) : ℤ) + 1))).map (fun c => sw c) = raw m ++ [2*(m : ℤ)+3] := by
  have h := @List.filter_map ℤ ℤ (fun x => sw x) (fun x => decide (x ≤ 2*(↑(m+1) : ℤ)+1)) (cols (2*(m+1)+1+1))
  change _ = ((cols (2*(m+1)+1+1)).filter (fun c => decide (sw c ≤ 2 * (↑(m+1) : ℤ) + 1))).map (fun c => sw c) at h
  rw [← h]
  unfold cols
  rw [List.map_map, List.range_succ, List.map_append, List.filter_append]
  have hh : ¬ sw (2 + (↑(2*(m+1)+1) : ℤ)) ≤ 2*(↑(m+1) : ℤ)+1 := by
    change ¬ swapTwo (2 + (↑(2*(m+1)+1) : ℤ)) ≤ _
    unfold swapTwo
    split <;> omega
  simp only [List.map_singleton, Function.comp_apply, List.filter_cons, List.filter_nil, decide_eq_true_eq, if_neg hh, List.append_nil]
  change (raw (m+1)).filter (fun x => decide (x ≤ 2*(↑(m+1) : ℤ)+1)) = _
  rw [raw_succ, List.filter_append, List.filter_eq_self.mpr]
  · simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
    rw [if_neg (by omega), if_pos (by omega)]
  · intro x hx
    have := raw_bound m x hx
    exact decide_eq_true (by omega)

lemma growth_unfold (k : ℕ) : growthLabel 2 sw (2*(k : ℤ)+1) 1 =
    ((((cols (2*k+2)).filter (fun c => decide (sw c ≤ 2*(k:ℤ)+1))).map (fun c => sw c)).foldl (fun rows x => insertTableau x rows) []).map List.length := by
  have hb : ((List.range 2).map (fun r => (sw ((r : ℤ)+1) - ((r : ℤ)+1)).natAbs)).sum = 2 := by decide
  unfold growthLabel
  dsimp only
  rw [hb]
  have hlen : (2*(k:ℤ)+1 + ↑(2:ℕ) - 1).toNat = 2*k+2 := by omega
  rw [hlen]
  have hc (l : List ℕ) : (do let a ← l; pure (a:ℤ)) = l.map (fun a : ℕ => (a:ℤ)) := by
    rw [List.bind_eq_flatMap]
    exact List.flatMap_pure_eq_map (fun a : ℕ => (a:ℤ)) l
  rw [hc, List.map_map]
  rfl

set_option maxHeartbeats 1000000 in
lemma growth_pos (k : ℕ) (hk : 0 < k) :
    0 < ((growthLabel 2 sw (2*(k : ℤ)+1) 1).map (fun b => b-k)).sum := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [growth_unfold (m+1), show 2*(m+1)+2 = 2*(m+1)+1+1 by omega, word_calc]
  obtain ⟨row,rows,he,hl,hb'⟩ := raw_fold m
  rw [List.foldl_append, he]
  have h₁ := ins_append row [] (2*(m : ℤ)+3) (fun z hz => by have := hb' z hz; omega)
  rw [List.append_nil] at h₁
  simp [insertTableau, h₁, insertRow, hl]

lemma pgood {α σ : Type} (f : α → σ → ℂ) {U : Set α}
    (h : @IsOpen α (TopologicalSpace.generateFrom (Set.range (fun p : MvPolynomial σ ℂ => {T : α | MvPolynomial.eval (f T) p ≠ 0}))) U) :
    ∀ x ∈ U, ∃ p : MvPolynomial σ ℂ, MvPolynomial.eval (f x) p ≠ 0 ∧
      ∀ y, MvPolynomial.eval (f y) p ≠ 0 → y ∈ U := by
  change TopologicalSpace.GenerateOpen _ U at h
  induction h with
  | basic V hV =>
    obtain ⟨p,rfl⟩ := hV
    intro x hx
    exact ⟨p,hx,fun y hy => hy⟩
  | univ => exact fun x _ => ⟨1, by simp, fun y _ => Set.mem_univ y⟩
  | inter s t hs ht ihs iht =>
    rintro x ⟨hx,hy⟩
    obtain ⟨p,hp,hp'⟩ := ihs x hx
    obtain ⟨q,hq,hq'⟩ := iht x hy
    refine ⟨p*q, by simpa using mul_ne_zero hp hq, fun y hy => ?_⟩
    rw [map_mul] at hy
    exact ⟨hp' y (left_ne_zero_of_mul hy), hq' y (right_ne_zero_of_mul hy)⟩
  | sUnion S hS ih =>
    intro x hx
    obtain ⟨s,hs,hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨p,hp,hp'⟩ := ih s hs x hx
    exact ⟨p,hp,fun y hy => Set.mem_sUnion.mpr ⟨s,hs,hp' y hy⟩⟩

lemma poly_interp {σ : Type} (f : ℂ → σ → ℂ) (a b : σ → ℂ)
    (hf : ∀ x v, f x v = a v + x * b v) (p : MvPolynomial σ ℂ) :
    ∃ q : Polynomial ℂ, ∀ x, q.eval x = MvPolynomial.eval (f x) p := by
  refine ⟨MvPolynomial.eval₂ Polynomial.C (fun v => Polynomial.C (a v) + Polynomial.X * Polynomial.C (b v)) p, ?_⟩
  intro x
  rw [MvPolynomial.polynomial_eval_eval₂]
  have h : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℂ := by ext y; simp
  have h' : (fun v => Polynomial.eval x (Polynomial.C (a v) + Polynomial.X * Polynomial.C (b v))) = f x := by
    funext v
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, hf]
  rw [h]
  change MvPolynomial.eval₂ (RingHom.id ℂ) (fun v => Polynomial.eval x (Polynomial.C (a v) + Polynomial.X * Polynomial.C (b v))) p = _
  rw [h', MvPolynomial.eval₂_id]

lemma many_roots (p : Polynomial ℂ) (hp : p ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ x : ℂ, x^k = c ∧ p.eval x ≠ 0 := by
  classical
  let k := p.natDegree + 1
  let q : Polynomial ℂ := Polynomial.X^k - Polynomial.C c
  have hk : 0 < k := by simp [k]
  have hdeg : q.natDegree = k := Polynomial.natDegree_X_pow_sub_C
  have hq : q ≠ 0 := by
    intro he
    simp [he] at hdeg
  have hsep : q.Separable := Polynomial.separable_X_pow_sub_C (n := k) c (by exact_mod_cast (Nat.ne_of_gt hk)) hc
  have hd : q.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : q.roots.card = k := (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits q)).symm.trans hdeg
  refine ⟨k,hk,?_⟩
  by_contra! h
  have hle : q.roots.toFinset.card ≤ p.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    have hxq : x ∈ q.roots := by simpa using hx
    have hex : x^k = c := by simpa [Polynomial.IsRoot,q, sub_eq_zero] using (Polynomial.mem_roots hq).mp hxq
    exact (Polynomial.mem_roots hp).mpr (h x hex)
  rw [Multiset.toFinset_card_of_nodup hd, hcard] at hle
  omega

abbrev σI := Fin 2 × Fin 2 × ℤ
abbrev mtr (M : MT) : ℂ := M 0 0 + M 1 1
abbrev mdet (M : MT) : ℂ := M 0 0 * M 1 1 - M 0 1 * M 1 0
abbrev disc (M : MT) : ℂ := mtr M ^ 2 - 4 * mdet M

lemma line_eval (T : CL) (A B : MT) (p : MvPolynomial σI ℂ) :
    ∃ q : Polynomial ℂ, ∀ x, q.eval x = MvPolynomial.eval (operatorCoeff (vary T (A+x • B)).val) p := by
  refine poly_interp _ (operatorCoeff (vary T A).val) (fun a => if a.2.2=1 then B a.1 a.2.1 else 0) ?_ p
  intro x a
  simp only [vary_entry]
  split <;> simp

set_option maxHeartbeats 1000000 in
lemma good_eval (T : CL) (A : MT) (p : MvPolynomial σI ℂ)
    (hA : MvPolynomial.eval (operatorCoeff (vary T A).val) p ≠ 0) :
    ∃ M : MT, MvPolynomial.eval (operatorCoeff (vary T M).val) p ≠ 0 ∧ M 0 1 * M 1 0 ≠ 0 ∧ disc M ≠ 0 ∧ mdet M ≠ 0 := by
  let K : MT := !![0,1;1,0]
  let B := K - A
  obtain ⟨q,hq⟩ := line_eval T A B p
  have hq0 : q ≠ 0 := by
    intro h
    have hh := hq 0
    simp [h] at hh
    exact hA hh.symm
  let L (i j : Fin 2) : Polynomial ℂ := Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)
  let D := L 0 0 * L 1 1 - L 0 1 * L 1 0
  let C := (L 0 0 + L 1 1)^2 - Polynomial.C 4 * D
  let R := L 0 1 * L 1 0 * C * D
  have hR (x : ℂ) : R.eval x = (A+x • B) 0 1 * (A+x • B) 1 0 * disc (A+x • B) * mdet (A+x • B) := by
    simp only [R,C,D,L,mtr,mdet,disc,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have h1 : A + (1:ℂ) • B = K := by simp [B]
  have hr0 : R ≠ 0 := by
    intro h
    have he := hR 1
    rw [h1,h,Polynomial.eval_zero] at he
    change (0:ℂ) = 1 * 1 * ((0+0)^2 - 4*(0*0-1*1)) * (0*0-1*1) at he
    norm_num at he
  obtain ⟨x,hx⟩ : ∃ x : ℂ, (q*R).eval x ≠ 0 := by
    by_contra! he
    exact mul_ne_zero hq0 hr0 (Polynomial.zero_of_eval_zero _ he)
  rw [Polynomial.eval_mul, hq, hR] at hx
  have hR' := right_ne_zero_of_mul hx
  exact ⟨A+x • B,left_ne_zero_of_mul hx,left_ne_zero_of_mul (left_ne_zero_of_mul hR'),right_ne_zero_of_mul (left_ne_zero_of_mul hR'),right_ne_zero_of_mul hR'⟩

lemma pow_projs (E F : MT) (he : E*E=E) (hf : F*F=F) (hef : E*F=0) (hfe : F*E=0)
    (hs : E+F=1) (x y : ℂ) (k : ℕ) :
    (x • E + y • F)^k = x^k • E + y^k • F := by
  induction k with
  | zero => simpa using hs.symm
  | succ k ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add]
    simp [he, hf, hef, hfe, smul_smul, pow_succ, mul_comm]

lemma projections (M : MT) (hbc : M 0 1 * M 1 0 ≠ 0) (hd : disc M ≠ 0) (hn : mdet M ≠ 0) :
    ∃ E F : MT, ∃ u v : ℂ, E*E=E ∧ F*F=F ∧ E*F=0 ∧ F*E=0 ∧ E+F=1 ∧
      E 0 0 ≠ 0 ∧ F 0 0 ≠ 0 ∧ v ≠ 0 ∧ M = u • E + v • F := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (disc M) (show 0 < (2:ℕ) by decide)
  let u := (mtr M + s) / 2
  let v := (mtr M - s) / 2
  have huv : u+v = mtr M := by dsimp [u,v]; ring
  have hp : u*v = mdet M := by dsimp [u,v]; linear_combination -hs / 4
  have hu : u-v ≠ 0 := by
    intro h
    have h' : s = 0 := by dsimp [u,v] at h; linear_combination h
    exact hd (by rw [← hs,h',zero_pow (by decide : (2:ℕ) ≠ 0)])
  let E : MT := (u-v)⁻¹ • (M - v • 1)
  let F : MT := 1-E
  have hprod : (M - v • (1 : MT)) * (M - u • (1 : MT)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hp - M 0 0 * huv | linear_combination hp - M 1 1 * huv | linear_combination - M 0 1 * huv | linear_combination - M 1 0 * huv
  have hdecomp : M = u • E + v • F := by
    dsimp only [F]
    rw [smul_sub, ← add_sub_assoc, add_comm (u • E), add_sub_assoc, ← sub_smul]
    dsimp only [E]
    rw [smul_smul, mul_inv_cancel₀ hu, one_smul]
    abel
  have hef : E*F=0 := by
    have hf' : F = -(u-v)⁻¹ • (M-u • 1) := by
      apply (smul_right_injective MT hu)
      dsimp only [F,E]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hu, one_smul, smul_smul, mul_neg, mul_inv_cancel₀ hu, neg_one_smul, sub_smul]
      abel
    rw [hf']
    dsimp only [E]
    rw [smul_mul_assoc, mul_smul_comm, hprod, smul_zero, smul_zero]
  have he : E*E=E := by
    dsimp only [F] at hef
    rw [mul_sub, mul_one, sub_eq_zero] at hef
    exact hef.symm
  have hfe : F*E=0 := by simp [F, sub_mul, he]
  have hf : F*F=F := by simp [F, mul_sub, sub_mul, he]
  have ha : (M 0 0-u)*(M 0 0-v) = -(M 0 1*M 1 0) := by
    linear_combination hp - M 0 0 * huv
  have hea : E 0 0 ≠ 0 := by
    simp [E, inv_ne_zero hu]
    intro h
    have hn' := ha
    rw [h,mul_zero,eq_comm,neg_eq_zero] at hn'
    exact hbc hn'
  have hfa : F 0 0 ≠ 0 := by
    intro h
    have hh := congrArg (fun X : MT => X 0 0) hdecomp
    have hE : E 0 0 = 1 := by
      have he' : 1 - E 0 0 = 0 := by simpa [F] using h
      exact (sub_eq_zero.mp he').symm
    have hM : M 0 0 = u := by simpa [h,hE] using hh
    rw [hM,sub_self,zero_mul,eq_comm,neg_eq_zero] at ha
    exact hbc ha
  exact ⟨E,F,u,v,he,hf,hef,hfe,by dsimp only [F]; abel,hea,hfa, right_ne_zero_of_mul (hp ▸ hn),hdecomp⟩

set_option maxHeartbeats 1000000 in
lemma bad_in_open (U : Set CL) (ho : @IsOpen CL (coefficientTopology FA GA) U) (hU : U.Nonempty) :
    ∃ L ∈ U, ∃ k : ℕ, 0 < k ∧ ((mc (em L.val) 1)^k) 0 0 = 0 := by
  obtain ⟨T,hT⟩ := hU
  obtain ⟨p,hp,hpU⟩ := pgood (fun T : CL => operatorCoeff T.val) ho T hT
  obtain ⟨M,hM,hbc,hd,hn⟩ := good_eval T (mc (em T.val) 1) p (by rwa [vary_base])
  obtain ⟨E,F,u,v,he,hf,hef,hfe,hs,hea,hfa,hv,hdecomp⟩ := projections M hbc hd hn
  obtain ⟨q,hq⟩ := line_eval T (v • F) (v • E) p
  have hval : q.eval (u/v) = MvPolynomial.eval (operatorCoeff (vary T M).val) p := by
    rw [hq, hdecomp, smul_smul, div_mul_cancel₀ _ hv, add_comm (v • F)]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h,Polynomial.eval_zero] at hval
    exact hM hval.symm
  let c := -(F 0 0 / E 0 0)
  have hc : c ≠ 0 := neg_ne_zero.mpr (div_ne_zero hfa hea)
  obtain ⟨k,hk,x,hx,hqx⟩ := many_roots q hq0 c hc
  let L := vary T (v • F + x • (v • E))
  have hL : L ∈ U := hpU L (by exact (hq x) ▸ hqx)
  refine ⟨L,hL,k,hk,?_⟩
  dsimp only [L]
  rw [vary_lead, smul_smul, add_comm (v • F), pow_projs E F he hf hef hfe hs]
  change (x*v)^k * E 0 0 + v^k * F 0 0 = 0
  rw [mul_pow,hx]
  dsimp only [c]
  field_simp <;> ring

end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_20383.main) := by
  intro h
  obtain ⟨U,hU,ho,hr⟩ := h 2 (by decide) OMA.sw OMA.sw_per OMA.FA OMA.GA OMA.posn
  obtain ⟨L,hL,k,hk,hbad⟩ := OMA.bad_in_open U ho hU
  have hh := hr L hL (2*(k:ℤ)+1) 1 k
  rw [OMA.zero_rank L.val (OMA.entry_bound L) k hbad] at hh
  exact (Nat.ne_of_gt (OMA.growth_pos k hk)) hh.symm
