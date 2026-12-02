import OMAStatements.S_mo_477465

namespace OMA.S_mo_477465

open scoped BigOperators

private noncomputable def P (c : Polynomial ℤ) : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 1
  | m + 1, r => P c m (r + 1) + c * ∑ s ∈ Finset.range (r + 1), Polynomial.X ^ s * P c m s

private lemma getD_set_eq {α : Type*} (l : List α) (i : ℕ) (x d : α) (hi : i < l.length) :
    (l.set i x).getD i d = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

private lemma getD_set_ne {α : Type*} (l : List α) (i j : ℕ) (x d : α) (hij : i ≠ j) :
    (l.set i x).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

private lemma innerLoop_prefix (c : Polynomial ℤ) (n i : ℕ) (v : List (Polynomial ℤ))
    (hlen : v.length = n) (hv : ∀ r, i + r < n → v.getD (i + r) 0 = P c i r) :
    ∀ k, i + 1 + k ≤ n →
      let w := (List.range' (i + 1) k).foldl (fun acc j => stepPair c acc i j) v
      w.length = n ∧
      w.getD i 0 = ∑ s ∈ Finset.range (k + 1), Polynomial.X ^ s * P c i s ∧
      (∀ r, r < k → w.getD (i + 1 + r) 0 = P c (i + 1) r) ∧
      (∀ r, k ≤ r → i + 1 + r < n → w.getD (i + 1 + r) 0 = P c i (r + 1)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨hlen, ?_, ?_, ?_⟩
    · simp only [List.range'_zero, List.foldl_nil]
      simpa using hv 0 (by omega)
    · intro r hr; omega
    · intro r _ hr
      simp only [List.range'_zero, List.foldl_nil]
      simpa [Nat.add_assoc, Nat.add_comm 1 r] using hv (r + 1) (by omega)
  | succ k ih =>
    intro hk
    obtain ⟨hw_len, hw_i, hw_lt, hw_ge⟩ := ih (by omega)
    set w := (List.range' (i + 1) k).foldl (fun acc j => stepPair c acc i j) v with hw_def
    have hrange : List.range' (i + 1) (k + 1) = List.range' (i + 1) k ++ [i + 1 + k] := by
      rw [List.range'_concat]
      simp [Nat.add_assoc]
    have hstep :
        (List.range' (i + 1) (k + 1)).foldl (fun acc j => stepPair c acc i j) v =
          stepPair c w i (i + 1 + k) := by
      rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hw_def]
    rw [hstep]
    unfold stepPair
    dsimp only
    have hi_lt : i < w.length := by omega
    have hj_lt : i + 1 + k < (w.set i (w.getD i 0 + Polynomial.X ^ (i + 1 + k - i) * w.getD (i + 1 + k) 0)).length := by
      rw [List.length_set]; omega
    have hne : i ≠ i + 1 + k := by omega
    have hb : w.getD (i + 1 + k) 0 = P c i (k + 1) := hw_ge k (le_refl k) (by omega)
    have hsub : i + 1 + k - i = k + 1 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hw_len]
    · rw [getD_set_ne _ (i + 1 + k) i _ _ hne.symm, getD_set_eq _ i _ _ hi_lt,
        hw_i, hb, hsub]
      rw [Finset.sum_range_succ (n := k + 1)]
    · intro r hr
      by_cases hrk : r = k
      · subst hrk
        rw [getD_set_eq _ (i + 1 + r) _ _ hj_lt, hw_i, hb]
        simp only [P, add_comm]
      · have hne1 : i + 1 + k ≠ i + 1 + r := by omega
        have hne2 : i ≠ i + 1 + r := by omega
        rw [getD_set_ne _ (i + 1 + k) (i + 1 + r) _ _ hne1,
          getD_set_ne _ i (i + 1 + r) _ _ hne2]
        exact hw_lt r (by omega)
    · intro r hr1 hr2
      have hne1 : i + 1 + k ≠ i + 1 + r := by omega
      have hne2 : i ≠ i + 1 + r := by omega
      rw [getD_set_ne _ (i + 1 + k) (i + 1 + r) _ _ hne1,
        getD_set_ne _ i (i + 1 + r) _ _ hne2]
      exact hw_ge r (by omega) hr2

private lemma runAlgo_getD (c : Polynomial ℤ) (n idx : ℕ) (hidx : idx < n) :
    (runAlgo c n).getD idx 0 = P c idx 0 := by
  let init := List.replicate n (1 : Polynomial ℤ)
  let step : List (Polynomial ℤ) × List (Polynomial ℤ) → ℕ →
      List (Polynomial ℤ) × List (Polynomial ℤ) := fun st i =>
    let v' := innerLoop c n i st.1
    let t' := st.2.set (i + 1) (v'.getD (i + 1) 0)
    (v', t')
  have hinv : ∀ m, m ≤ n - 1 →
      let st := (List.range m).foldl step (init, init)
      st.1.length = n ∧
      (∀ r, m + r < n → st.1.getD (m + r) 0 = P c m r) ∧
      st.2.length = n ∧
      (∀ j, j ≤ m → st.2.getD j 0 = P c j 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨by simp [init], ?_, by simp [init], ?_⟩
      · intro r hr
        have hr' : r < n := by omega
        simp [init, List.getD_eq_getElem?_getD, hr', P]
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        have h0 : 0 < n := by omega
        simp [init, List.getD_eq_getElem?_getD, h0, P]
    | succ m ih =>
      intro hm
      obtain ⟨hv_len, hv_eq, ht_len, ht_eq⟩ := ih (by omega)
      set st := (List.range m).foldl step (init, init) with hst_def
      have hfold : (List.range (m + 1)).foldl step (init, init) = step st m := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hst_def]
      rw [hfold]
      dsimp only [step]
      have hinner := innerLoop_prefix c n m st.1 hv_len hv_eq (n - (m + 1)) (by omega)
      obtain ⟨hv'_len, _, hv'_lt, _⟩ := hinner
      have hv'_eq : ∀ r, m + 1 + r < n → (innerLoop c n m st.1).getD (m + 1 + r) 0 = P c (m + 1) r := by
        intro r hr
        exact hv'_lt r (by omega)
      refine ⟨hv'_len, hv'_eq, by simp [ht_len], ?_⟩
      intro j hj
      by_cases hjm : j = m + 1
      · subst hjm
        rw [getD_set_eq _ (m + 1) _ _ (by omega)]
        simpa using hv'_eq 0 (by omega)
      · rw [getD_set_ne _ (m + 1) j _ _ (by omega)]
        exact ht_eq j (by omega)
  have hfinal := hinv (n - 1) (le_refl _)
  exact hfinal.2.2.2 idx (by omega)

private def peakWt : ℕ → List DyckStep → ℕ
  | _, [] => 0
  | h, DyckStep.U :: DyckStep.D :: rest => peakWt h rest + h
  | h, DyckStep.U :: rest => peakWt (h + 1) rest
  | h, DyckStep.D :: rest => peakWt (h - 1) rest

private lemma peakStatsAux_sub (h : ℕ) (l : List DyckStep) :
    (peakStatsAux h l).2 ≤ (peakStatsAux h l).1 ∧
    (peakStatsAux h l).1 - (peakStatsAux h l).2 = peakWt h l := by
  match h, l with
  | _, [] => simp [peakStatsAux, peakWt]
  | h, DyckStep.U :: DyckStep.D :: rest =>
    have ih := peakStatsAux_sub h rest
    simp only [peakStatsAux, peakWt]
    omega
  | h, DyckStep.U :: [] =>
    simp [peakStatsAux, peakWt]
  | h, DyckStep.U :: DyckStep.U :: rest =>
    have ih := peakStatsAux_sub (h + 1) (DyckStep.U :: rest)
    simpa [peakStatsAux, peakWt] using ih
  | h, DyckStep.D :: rest =>
    have ih := peakStatsAux_sub (h - 1) rest
    simpa [peakStatsAux, peakWt] using ih

private lemma peakWt_zero_cons_U (l : List DyckStep) :
    peakWt 0 (DyckStep.U :: l) = peakWt 1 l := by
  cases l with
  | nil => rfl
  | cons s rest =>
    cases s with
    | U => rfl
    | D => simp [peakWt]

private def suffSet : ℕ → ℕ → Finset (List DyckStep)
  | 0, 0 => {[]}
  | h + 1, 0 => (suffSet h 0).image (DyckStep.D :: ·)
  | 0, m + 1 => (suffSet 1 m).image (DyckStep.U :: ·)
  | h + 1, m + 1 =>
      (suffSet (h + 2) m).image (DyckStep.U :: ·) ∪
      (suffSet h (m + 1)).image (DyckStep.D :: ·)
termination_by h m => 2 * m + h

private lemma suffSet_zero (h : ℕ) :
    suffSet h 0 = {List.replicate h DyckStep.D} := by
  induction h with
  | zero => simp [suffSet]
  | succ h ih =>
    rw [suffSet, ih, Finset.image_singleton, List.replicate_succ]

private lemma peakWt_replicate_D (h : ℕ) :
    peakWt h (List.replicate h DyckStep.D) = 0 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simpa [List.replicate_succ, peakWt] using ih

private lemma disjoint_image_U_D (A B : Finset (List DyckStep)) :
    Disjoint (A.image (DyckStep.U :: ·)) (B.image (DyckStep.D :: ·)) := by
  rw [Finset.disjoint_left]
  intro l hU hD
  rcases Finset.mem_image.mp hU with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hD with ⟨b, _, h⟩
  cases h

private lemma cons_inj (s : DyckStep) : Function.Injective (fun l : List DyckStep => s :: l) := by
  intro a b h
  exact List.cons.inj h |>.2

private noncomputable def Fpoly (h m : ℕ) : Polynomial ℤ :=
  ∑ l ∈ suffSet h m, Polynomial.X ^ (peakWt h l)

private noncomputable def Upoly (h m : ℕ) : Polynomial ℤ :=
  ∑ l ∈ suffSet (h + 1) m, Polynomial.X ^ (peakWt h (DyckStep.U :: l))

private lemma Fpoly_zero (h : ℕ) : Fpoly h 0 = 1 := by
  simp [Fpoly, suffSet_zero, peakWt_replicate_D]

private lemma Fpoly_zero_succ (m : ℕ) : Fpoly 0 (m + 1) = Fpoly 1 m := by
  unfold Fpoly
  rw [suffSet, Finset.sum_image (fun _ _ _ _ h => cons_inj DyckStep.U h)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [peakWt_zero_cons_U]

private lemma Fpoly_succ_succ (h m : ℕ) :
    Fpoly (h + 1) (m + 1) = Upoly (h + 1) m + Fpoly h (m + 1) := by
  unfold Fpoly Upoly
  rw [suffSet, Finset.sum_union (disjoint_image_U_D _ _),
    Finset.sum_image (fun _ _ _ _ heq => cons_inj DyckStep.U heq),
    Finset.sum_image (fun _ _ _ _ heq => cons_inj DyckStep.D heq)]
  congr 1

private lemma Upoly_zero (h : ℕ) : Upoly h 0 = Polynomial.X ^ h := by
  unfold Upoly
  rw [suffSet_zero, Finset.sum_singleton, List.replicate_succ, peakWt, peakWt_replicate_D, zero_add]

private lemma Upoly_succ (h m : ℕ) :
    Upoly h (m + 1) = Upoly (h + 1) m + Polynomial.X ^ h * Fpoly h (m + 1) := by
  unfold Upoly Fpoly
  rw [suffSet, Finset.sum_union (disjoint_image_U_D _ _),
    Finset.sum_image (fun _ _ _ _ heq => cons_inj DyckStep.U heq),
    Finset.sum_image (fun _ _ _ _ heq => cons_inj DyckStep.D heq),
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [peakWt, pow_add, mul_comm]

private lemma Upoly_eq_diff (r m : ℕ) :
    Upoly (r + 1) m =
      (Fpoly (r + 2) m - Fpoly (r + 1) m) + Polynomial.X ^ (r + 1) * Fpoly (r + 1) m := by
  cases m with
  | zero =>
    rw [Upoly_zero, Fpoly_zero, Fpoly_zero, sub_self, zero_add, mul_one]
  | succ m =>
    rw [Upoly_succ]
    have hF := Fpoly_succ_succ (r + 1) m
    have hU : Upoly (r + 2) m = Fpoly (r + 2) (m + 1) - Fpoly (r + 1) (m + 1) := by
      rw [hF, add_sub_cancel_right]
    rw [hU]

private lemma Fpoly_step (m r : ℕ) :
    Fpoly (r + 1) (m + 1) =
      Fpoly (r + 2) m + Polynomial.X * ∑ s ∈ Finset.range (r + 1), Polynomial.X ^ s * Fpoly (s + 1) m := by
  induction r with
  | zero =>
    rw [Fpoly_succ_succ, Upoly_eq_diff, Fpoly_zero_succ]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
    rw [add_assoc, add_comm (Polynomial.X * Fpoly 1 m), ← add_assoc, sub_add_cancel]
  | succ r ih =>
    rw [Fpoly_succ_succ, Upoly_eq_diff, ih]
    conv_rhs => rw [Finset.sum_range_succ, mul_add, ← mul_assoc, ← pow_succ']
    have hcancel :
        (Fpoly (r + 3) m - Fpoly (r + 2) m + Polynomial.X ^ (r + 2) * Fpoly (r + 2) m) +
          (Fpoly (r + 2) m + Polynomial.X * ∑ s ∈ Finset.range (r + 1), Polynomial.X ^ s * Fpoly (s + 1) m) =
        Fpoly (r + 3) m +
          (Polynomial.X * ∑ s ∈ Finset.range (r + 1), Polynomial.X ^ s * Fpoly (s + 1) m +
            Polynomial.X ^ (r + 2) * Fpoly (r + 2) m) := by
      rw [← add_assoc, add_assoc (Fpoly (r + 3) m - Fpoly (r + 2) m),
        add_comm (Polynomial.X ^ (r + 2) * Fpoly (r + 2) m) (Fpoly (r + 2) m),
        ← add_assoc (Fpoly (r + 3) m - Fpoly (r + 2) m), sub_add_cancel,
        add_assoc, add_comm (Polynomial.X ^ (r + 2) * Fpoly (r + 2) m)]
    exact hcancel

private lemma Fpoly_eq_P_X (m r : ℕ) : Fpoly (r + 1) m = P Polynomial.X m r := by
  induction m generalizing r with
  | zero => rw [Fpoly_zero, P]
  | succ m ih =>
    rw [Fpoly_step, P, ih (r + 1)]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ih s]

private lemma mem_suffSet_iff (l : List DyckStep) :
    ∀ h m, l ∈ suffSet h m ↔
      l.count DyckStep.U = m ∧ l.count DyckStep.D = m + h ∧
      ∀ i, (l.take i).count DyckStep.D ≤ (l.take i).count DyckStep.U + h := by
  induction l with
  | nil =>
    intro h m
    cases h with
    | zero =>
      cases m with
      | zero => simp [suffSet]
      | succ m => simp [suffSet]
    | succ h =>
      cases m with
      | zero => simp [suffSet]
      | succ m => simp [suffSet]
  | cons s rest ih =>
    intro h m
    cases s with
    | U =>
      constructor
      · intro hmem
        cases m with
        | zero =>
          rw [suffSet_zero, Finset.mem_singleton] at hmem
          cases h with
          | zero => cases hmem
          | succ h => simp [List.replicate_succ] at hmem
        | succ m =>
          have hrest : rest ∈ suffSet (h + 1) m := by
            cases h with
            | zero =>
              rw [suffSet, Finset.mem_image] at hmem
              rcases hmem with ⟨l', hl', heq⟩
              exact (cons_inj DyckStep.U heq) ▸ hl'
            | succ h =>
              rw [suffSet, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
              rcases hmem with ⟨l', hl', heq⟩ | ⟨l', _, heq⟩
              · exact (cons_inj DyckStep.U heq) ▸ hl'
              · cases heq
          obtain ⟨hU, hD, hpre⟩ := (ih (h + 1) m).mp hrest
          refine ⟨by simp [hU], by simp [hD]; omega, ?_⟩
          intro i
          cases i with
          | zero => simp
          | succ i =>
            simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ite_true]
            have hne : (DyckStep.U == DyckStep.D) = false := rfl
            rw [hne]
            have := hpre i
            simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
            omega
      · rintro ⟨hU, hD, hpre⟩
        have hne : (DyckStep.U == DyckStep.D) = false := rfl
        simp only [List.count_cons, beq_self_eq_true, ite_true, hne, Bool.false_eq_true,
          ite_false, Nat.add_zero] at hU hD
        cases m with
        | zero => omega
        | succ m =>
          have hrest : rest ∈ suffSet (h + 1) m := by
            rw [ih]
            refine ⟨by omega, by omega, ?_⟩
            intro i
            have hi := hpre (i + 1)
            simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ite_true,
              hne, Bool.false_eq_true, ite_false, Nat.add_zero] at hi
            omega
          cases h with
          | zero =>
            rw [suffSet, Finset.mem_image]
            exact ⟨rest, hrest, rfl⟩
          | succ h =>
            rw [suffSet, Finset.mem_union]
            left
            rw [Finset.mem_image]
            exact ⟨rest, hrest, rfl⟩
    | D =>
      constructor
      · intro hmem
        cases h with
        | zero =>
          cases m with
          | zero =>
            rw [suffSet, Finset.mem_singleton] at hmem
            cases hmem
          | succ m =>
            rw [suffSet, Finset.mem_image] at hmem
            rcases hmem with ⟨_, _, heq⟩
            cases heq
        | succ h =>
          have hrest : rest ∈ suffSet h m := by
            cases m with
            | zero =>
              rw [suffSet, Finset.mem_image] at hmem
              rcases hmem with ⟨l', hl', heq⟩
              exact (cons_inj DyckStep.D heq) ▸ hl'
            | succ m =>
              rw [suffSet, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
              rcases hmem with ⟨_, _, heq⟩ | ⟨l', hl', heq⟩
              · cases heq
              · exact (cons_inj DyckStep.D heq) ▸ hl'
          obtain ⟨hU, hD, hpre⟩ := (ih h m).mp hrest
          refine ⟨by simp [hU], by simp [hD]; omega, ?_⟩
          intro i
          cases i with
          | zero => simp
          | succ i =>
            have hne : (DyckStep.D == DyckStep.U) = false := rfl
            simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ite_true,
              hne, Bool.false_eq_true, ite_false, Nat.add_zero]
            have := hpre i
            omega
      · rintro ⟨hU, hD, hpre⟩
        have hne : (DyckStep.D == DyckStep.U) = false := rfl
        have h1 := hpre 1
        simp only [List.take_succ_cons, List.take_zero, List.count_cons, List.count_nil,
          beq_self_eq_true, ite_true, hne, Bool.false_eq_true, ite_false, Nat.add_zero] at h1
        cases h with
        | zero => omega
        | succ h =>
          simp only [List.count_cons, beq_self_eq_true, ite_true, hne, Bool.false_eq_true,
            ite_false, Nat.add_zero] at hU hD
          have hrest : rest ∈ suffSet h m := by
            rw [ih]
            refine ⟨hU, by omega, ?_⟩
            intro i
            have hi := hpre (i + 1)
            simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ite_true,
              hne, Bool.false_eq_true, ite_false, Nat.add_zero] at hi
            omega
          cases m with
          | zero =>
            rw [suffSet, Finset.mem_image]
            exact ⟨rest, hrest, rfl⟩
          | succ m =>
            rw [suffSet, Finset.mem_union]
            right
            rw [Finset.mem_image]
            exact ⟨rest, hrest, rfl⟩

private lemma peakWt_bound (l : List DyckStep) (h m : ℕ) (hl : l ∈ suffSet h m) :
    (peakStatsAux h l).2 ≤ m ∧
    peakWt h l ≤ (peakStatsAux h l).2 * (h + m - (peakStatsAux h l).2) := by
  have hneUD : (DyckStep.U == DyckStep.D) = false := rfl
  have hneDU : (DyckStep.D == DyckStep.U) = false := rfl
  match l with
  | [] =>
    simp [peakStatsAux, peakWt]
  | DyckStep.D :: rest =>
    obtain ⟨hU, hD, hpre⟩ := (mem_suffSet_iff _ h m).mp hl
    have h1 := hpre 1
    simp only [List.take_succ_cons, List.take_zero, List.count_cons, List.count_nil,
      beq_self_eq_true, ite_true, hneDU, Bool.false_eq_true, ite_false, Nat.add_zero] at h1
    cases h with
    | zero => omega
    | succ h =>
      have hrest : rest ∈ suffSet h m := by
        rw [mem_suffSet_iff]
        simp only [List.count_cons, beq_self_eq_true, ite_true, hneDU, Bool.false_eq_true,
          ite_false, Nat.add_zero] at hU hD
        refine ⟨hU, by omega, fun i => ?_⟩
        have hi := hpre (i + 1)
        simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ite_true,
          hneDU, Bool.false_eq_true, ite_false, Nat.add_zero] at hi
        omega
      obtain ⟨hp, hwt⟩ := peakWt_bound rest h m hrest
      simp only [peakStatsAux, peakWt, Nat.add_sub_cancel]
      refine ⟨hp, le_trans hwt ?_⟩
      exact Nat.mul_le_mul_left _ (by omega)
  | DyckStep.U :: DyckStep.D :: rest =>
    obtain ⟨hU, hD, hpre⟩ := (mem_suffSet_iff _ h m).mp hl
    simp only [List.count_cons, beq_self_eq_true, ite_true, hneUD, hneDU, Bool.false_eq_true,
      ite_false, Nat.add_zero] at hU hD
    cases m with
    | zero => omega
    | succ m =>
      have hrest : rest ∈ suffSet h m := by
        rw [mem_suffSet_iff]
        refine ⟨by omega, by omega, fun i => ?_⟩
        have hi := hpre (i + 2)
        simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ite_true,
          hneUD, hneDU, Bool.false_eq_true, ite_false, Nat.add_zero] at hi
        omega
      obtain ⟨hp, hwt⟩ := peakWt_bound rest h m hrest
      simp only [peakStatsAux, peakWt]
      set p := (peakStatsAux h rest).2
      refine ⟨by omega, ?_⟩
      have hsub : h + (m + 1) - (p + 1) = h + m - p := by omega
      rw [hsub, Nat.add_mul, one_mul]
      omega
  | DyckStep.U :: [] =>
    obtain ⟨hU, hD, _⟩ := (mem_suffSet_iff _ h m).mp hl
    simp only [List.count_cons, List.count_nil, beq_self_eq_true, ite_true, hneUD,
      Bool.false_eq_true, ite_false, Nat.add_zero] at hU hD
    omega
  | DyckStep.U :: DyckStep.U :: rest =>
    obtain ⟨hU, hD, hpre⟩ := (mem_suffSet_iff _ h m).mp hl
    simp only [List.count_cons, beq_self_eq_true, ite_true, hneUD, Bool.false_eq_true,
      ite_false, Nat.add_zero] at hU hD
    cases m with
    | zero => omega
    | succ m =>
      have hrest : DyckStep.U :: rest ∈ suffSet (h + 1) m := by
        rw [mem_suffSet_iff]
        simp only [List.count_cons, beq_self_eq_true, ite_true, hneUD, Bool.false_eq_true,
          ite_false, Nat.add_zero]
        refine ⟨by omega, by omega, fun i => ?_⟩
        have hi := hpre (i + 1)
        simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ite_true,
          hneUD, Bool.false_eq_true, ite_false, Nat.add_zero] at hi
        omega
      obtain ⟨hp, hwt⟩ := peakWt_bound (DyckStep.U :: rest) (h + 1) m hrest
      simp only [peakStatsAux, peakWt]
      refine ⟨by omega, ?_⟩
      have hadd : h + 1 + m = h + (m + 1) := by omega
      rwa [hadd] at hwt
termination_by l.length

private lemma peakWt_le_sq_div_four (n : ℕ) (l : List DyckStep) (hl : l ∈ suffSet 0 n) :
    peakWt 0 l ≤ n ^ 2 / 4 := by
  obtain ⟨hp, hwt⟩ := peakWt_bound l 0 n hl
  simp only [Nat.zero_add] at hwt
  set p := (peakStatsAux 0 l).2
  set q := n - p
  have hsum : p + q = n := by omega
  have h2 : 2 * (p * q) ≤ p * p + q * q := by
    by_cases hle : p ≤ q
    · set d := q - p
      have hq : q = p + d := by omega
      have hmul : (p + d) * (p + d) = p * p + 2 * (p * d) + d * d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d p]
        omega
      rw [hq, hmul, Nat.mul_add]
      omega
    · set d := p - q
      have hp' : p = q + d := by omega
      have hmul : (q + d) * (q + d) = q * q + 2 * (q * d) + d * d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d q]
        omega
      rw [hp', hmul, Nat.add_mul, Nat.mul_comm d q]
      omega
  have h1 : 4 * (p * q) ≤ n ^ 2 := by
    rw [sq, ← hsum, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm q p]
    omega
  omega

private lemma R_eq_Fpoly_zero (n : ℕ) : R n = Fpoly 0 n := by
  unfold R Fpoly
  have hcard : ∀ k, T n k = (suffSet 0 n |>.filter (fun l => peakWt 0 l = k)).card := by
    intro k
    unfold T
    refine Finset.card_bij (fun d _ => d.1.toList) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      refine ⟨?_, ?_⟩
      · rw [mem_suffSet_iff]
        have hsemi : d.1.toList.count DyckStep.U = n := d.2
        have hD : d.1.toList.count DyckStep.D = n := by
          rw [← d.1.count_U_eq_count_D, hsemi]
        exact ⟨hsemi, by omega, fun i => by simpa using d.1.count_D_le_count_U i⟩
      · rw [← (peakStatsAux_sub 0 d.1.toList).2]
        exact hd
    · intro d1 _ d2 _ heq
      exact Subtype.ext (DyckWord.ext heq)
    · intro l hl
      simp only [Finset.mem_filter] at hl
      obtain ⟨hU, hD, hpre⟩ := (mem_suffSet_iff l 0 n).mp hl.1
      let dw : DyckWord :=
        { toList := l
          count_U_eq_count_D := by omega
          count_D_le_count_U := fun i => by simpa using hpre i }
      refine ⟨⟨dw, hU⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (peakStatsAux 0 l).1 - (peakStatsAux 0 l).2 = k
      rw [(peakStatsAux_sub 0 l).2]
      exact hl.2
  simp_rw [hcard]
  have hfiber :
      ∑ l ∈ suffSet 0 n, (Polynomial.X : Polynomial ℤ) ^ peakWt 0 l =
        ∑ k ∈ Finset.range (n ^ 2 / 4 + 1),
          ∑ l ∈ (suffSet 0 n).filter (fun l => peakWt 0 l = k), (Polynomial.X : Polynomial ℤ) ^ peakWt 0 l := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (g := fun l => peakWt 0 l) ?_ _
    intro l hl
    rw [Finset.mem_range]
    have := peakWt_le_sq_div_four n l hl
    omega
  rw [hfiber]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsum :
      ∑ l ∈ (suffSet 0 n).filter (fun l => peakWt 0 l = k), (Polynomial.X : Polynomial ℤ) ^ peakWt 0 l =
        ∑ _l ∈ (suffSet 0 n).filter (fun l => peakWt 0 l = k), (Polynomial.X : Polynomial ℤ) ^ k := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.mp hl).2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, zsmul_eq_mul]
  norm_cast

private lemma R_zero : R 0 = 1 := by
  rw [R_eq_Fpoly_zero, Fpoly_zero]

private lemma P_X_eq_R (m : ℕ) : P Polynomial.X m 0 = R (m + 1) := by
  rw [← Fpoly_eq_P_X, ← Fpoly_zero_succ, ← R_eq_Fpoly_zero]

private lemma S_succ_eq (n : ℕ) :
    S (n + 1) = ∑ m ∈ Finset.range (n + 1), R m * S (n - m) := by
  rw [S]

private lemma P_one_eq (m : ℕ) :
    P 1 m 0 = S (m + 1) ∧
    ∀ r, P 1 m (r + 1) = ∑ j ∈ Finset.range (m + 1), P Polynomial.X j r * S (m - j) := by
  induction m with
  | zero =>
    constructor
    · rw [P, S_succ_eq, Finset.range_one, Finset.sum_singleton, R_zero, Nat.sub_zero, S, mul_one]
    · intro r
      rw [P, Finset.range_one, Finset.sum_singleton, P, Nat.sub_zero, S, mul_one]
  | succ m ih =>
    obtain ⟨ih0, ihs⟩ := ih
    constructor
    · rw [P, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, one_mul, ihs 0, ih0]
      conv_rhs => rw [S_succ_eq (m + 1), Finset.sum_range_succ', R_zero, one_mul, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [P_X_eq_R, Nat.succ_sub_succ]
    · intro r
      rw [P, one_mul, Finset.sum_range_succ', pow_zero, one_mul, ihs (r + 1), ih0]
      have hterm :
          ∑ s ∈ Finset.range (r + 1), Polynomial.X ^ (s + 1) * P 1 m (s + 1) =
            ∑ j ∈ Finset.range (m + 1),
              (Polynomial.X * ∑ s ∈ Finset.range (r + 1), Polynomial.X ^ s * P Polynomial.X j s) * S (m - j) := by
        calc
          ∑ s ∈ Finset.range (r + 1), Polynomial.X ^ (s + 1) * P 1 m (s + 1)
              = ∑ s ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (m + 1),
                  (Polynomial.X * (Polynomial.X ^ s * P Polynomial.X j s)) * S (m - j) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [ihs s, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [pow_succ', mul_assoc, mul_assoc, mul_assoc]
          _ = ∑ j ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (r + 1),
                  (Polynomial.X * (Polynomial.X ^ s * P Polynomial.X j s)) * S (m - j) :=
                Finset.sum_comm
          _ = ∑ j ∈ Finset.range (m + 1),
                  (Polynomial.X * ∑ s ∈ Finset.range (r + 1), Polynomial.X ^ s * P Polynomial.X j s) * S (m - j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hterm]
      conv_rhs => rw [Finset.sum_range_succ', P, one_mul, Nat.sub_zero]
      rw [← add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, P, Nat.succ_sub_succ]

private lemma w_main :
    ∀ (n idx : ℕ), idx < n →
      (algoOrig n).getD idx 0 = S (idx + 1) ∧
      (algoUpd1 n).getD idx 0 = R (idx + 1) := by
  intro n idx hidx
  constructor
  · rw [algoOrig, runAlgo_getD 1 n idx hidx, (P_one_eq idx).1]
  · rw [algoUpd1, runAlgo_getD Polynomial.X n idx hidx, P_X_eq_R]

end OMA.S_mo_477465

theorem OMA.solution : type_of% @OMA.S_mo_477465.main := OMA.S_mo_477465.w_main
