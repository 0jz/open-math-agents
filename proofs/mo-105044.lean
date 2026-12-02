import OMAStatements.S_mo_105044

open OMA.S_mo_105044
open MeasureTheory
open scoped BigOperators

namespace OMA

abbrev prepend {V : Type*} {n : ℕ} (u : V) (v : Fin n → V) : Fin (n+1) → V :=
  @Fin.cons n (fun _ => V) u v

lemma cons_cons_swap {V : Type*} {n : ℕ} (u w : V) (v : Fin n → V) :
    prepend u (prepend w v) ∘ Equiv.swap (0 : Fin (n+2)) 1 = prepend w (prepend u v) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · rw [Function.comp_apply, Equiv.swap_apply_left]
    change prepend u (prepend w v) ((0 : Fin (n+1)).succ) = _
    simp only [prepend, Fin.cons_succ, Fin.cons_zero]
  · have h : Equiv.swap (0 : Fin (n+2)) 1 ((0 : Fin (n+1)).succ) = 0 := Equiv.swap_apply_right _ _
    simp only [Function.comp_apply, h, prepend, Fin.cons_succ, Fin.cons_zero]
  · have h₀ : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h₁ : k.succ.succ ≠ (1 : Fin (n+2)) := by intro h; have := congrArg Fin.val h; simp at this
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h₀ h₁, prepend, Fin.cons_succ]

lemma pair_cons {V : Type*} {n : ℕ} (u : V) (v : Fin n → V) :
    (fun i => (prepend u v i, (0 : ℝ))) = prepend (u, (0 : ℝ)) (fun i => (v i, (0 : ℝ))) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [prepend, Fin.cons_zero, Fin.cons_succ]

lemma contraction_eval_swap {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (a : Alt (V := V × ℝ) (n+2)) (u : V × ℝ) (v : Fin n → V) :
    a (prepend u (prepend (0, 1) (fun i => (v i, 0)))) =
      -a (prepend (0, 1) (prepend (u.1, 0) (fun i => (v i, 0)))) := by
  have h := a.map_swap (prepend (0, 1) (prepend u (fun i => (v i, 0))))
    (i := 0) (j := 1) (by simp)
  rw [cons_cons_swap] at h
  rw [h]
  change -((a.curryLeft (0, 1)).curryLeft u) (fun i => (v i, 0)) = _
  have hu : u = (u.1, 0) + u.2 • ((0, 1) : V × ℝ) := by ext <;> simp
  conv_lhs => rw [hu]
  simp only [map_add, map_smul, AlternatingMap.curryLeft_same, smul_zero, add_zero]
  rfl

noncomputable def signR {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℝ :=
  ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

lemma signR_smul {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (z : ℝ) :
    Equiv.Perm.sign σ • z = signR σ * z := by
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

lemma signR_mul {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    signR (σ * τ) = signR σ * signR τ := by simp [signR]

lemma signR_cycle {n : ℕ} (i : Fin n) : signR i.cycleRange = (-1 : ℝ)^i.val := by
  simp [signR, Fin.sign_cycleRange]

lemma sign_square (n : ℕ) : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by
  rw [← mul_pow]
  norm_num

noncomputable def permSum {V : Type*} {n : ℕ} (f : (Fin n → V) → ℝ) (v : Fin n → V) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), signR σ * f (v ∘ σ)

noncomputable def wedgeFn {V : Type*} [AddCommGroup V] [Module ℝ V] {p q : ℕ}
    (a : Alt (V := V) p) (b : Alt (V := V) q) (v : Fin (p+q) → V) : ℝ :=
  a (fun i => v (Fin.castAdd q i)) * b (fun i => v (Fin.natAdd p i))

lemma wedge_norm {V : Type*} [AddCommGroup V] [Module ℝ V] {p q r : ℕ}
    (a : Alt (V := V) p) (b : Alt (V := V) q) (v : Fin r → V) (h : p+q = r) :
    permSum (fun w => wedgeFn a b (fun i => w (Fin.cast h i))) v =
      ((p.factorial * q.factorial : ℕ) : ℝ) * wedgeEval a b v := by
  subst r
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  let w : Fin p ⊕ Fin q → V := v ∘ e
  let l := TensorProduct.lid ℝ ℝ
  have he : wedgeEval a b v = l ((a.domCoprod b) w) := by simp [wedgeEval, l, w, e, Function.comp_def]
  rw [he, ← nsmul_eq_mul, ← map_nsmul]
  change permSum (wedgeFn a b) v = _
  have hh := congrArg (fun m : AlternatingMap ℝ V (TensorProduct ℝ ℝ ℝ) (Fin p ⊕ Fin q) => l (m w))
    (MultilinearMap.domCoprod_alternization_eq a b)
  simp only [Fintype.card_fin, AlternatingMap.smul_apply, MultilinearMap.alternatization_apply] at hh
  rw [← hh]
  unfold permSum
  rw [map_sum]
  refine Fintype.sum_equiv e.permCongr.symm _ _ ?_
  intro σ
  rw [Units.smul_def, map_zsmul, ← Units.smul_def, signR_smul]
  simp [l, w, Equiv.permCongr_symm, signR, wedgeFn, e, Function.comp_def, smul_eq_mul]

abbrev liftPerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.Perm.decomposeFin.symm (0, ρ)

noncomputable def insertPerm {n : ℕ} : Fin (n+1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n+1)) where
  toFun z := liftPerm z.2 * z.1.cycleRange
  invFun σ := let i := σ.symm 0; (i, (Equiv.Perm.decomposeFin (σ * i.cycleRange⁻¹)).2)
  left_inv := by
    rintro ⟨i, ρ⟩
    have hi : (liftPerm ρ * i.cycleRange).symm 0 = i := by
      apply (liftPerm ρ * i.cycleRange).injective
      simp [Fin.cycleRange_self, liftPerm]
    simp [hi, mul_assoc, liftPerm]
  right_inv := by
    intro σ
    let i := σ.symm 0
    have h₀ : (σ * i.cycleRange⁻¹) 0 = 0 := by
      change σ (i.cycleRange.symm 0) = _
      simp [i, Fin.cycleRange_symm_zero]
    have h : Equiv.Perm.decomposeFin (σ * i.cycleRange⁻¹) =
        (0, (Equiv.Perm.decomposeFin (σ * i.cycleRange⁻¹)).2) := by
      apply Prod.ext
      · have he := Equiv.Perm.decomposeFin_symm_apply_zero
          (Equiv.Perm.decomposeFin (σ * i.cycleRange⁻¹)).1
          (Equiv.Perm.decomposeFin (σ * i.cycleRange⁻¹)).2
        rwa [Prod.eta, Equiv.symm_apply_apply, h₀, eq_comm] at he
      · rfl
    change liftPerm (Equiv.Perm.decomposeFin (σ * i.cycleRange⁻¹)).2 * i.cycleRange = σ
    rw [show liftPerm (Equiv.Perm.decomposeFin (σ * i.cycleRange⁻¹)).2 = σ * i.cycleRange⁻¹ from by
      simpa only [liftPerm, Equiv.symm_apply_apply] using congrArg Equiv.Perm.decomposeFin.symm h.symm]
    simp [mul_assoc]

abbrev insertAt {V : Type*} {n : ℕ} (i : Fin (n+1)) (u : V) (v : Fin n → V) : Fin (n+1) → V :=
  @Fin.insertNth n (fun _ => V) i u v

lemma permSum_cons {V : Type*} {n : ℕ} (f : (Fin (n+1) → V) → ℝ) (u : V) (v : Fin n → V) :
    permSum f (Fin.cons u v) =
      ∑ i : Fin (n+1), ∑ ρ : Equiv.Perm (Fin n),
        ((-1 : ℝ)^i.val * signR ρ) * f (insertAt i u (v ∘ ρ)) := by
  unfold permSum
  rw [← Fintype.sum_prod_type (fun z : Fin (n+1) × Equiv.Perm (Fin n) =>
    ((-1 : ℝ)^z.1.val * signR z.2) * f (insertAt z.1 u (v ∘ z.2)))]
  refine Fintype.sum_equiv insertPerm.symm _ _ ?_
  intro σ
  obtain ⟨⟨i, ρ⟩, rfl⟩ := insertPerm.surjective σ
  simp only [Equiv.symm_apply_apply]
  change signR (liftPerm ρ * i.cycleRange) * f (Fin.cons u v ∘ ⇑(liftPerm ρ * i.cycleRange)) = _
  rw [signR_mul, signR_cycle, mul_comm (signR (liftPerm ρ))]
  have h : Fin.cons u v ∘ liftPerm ρ = Fin.cons u (v ∘ ρ) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [Function.comp_def, liftPerm]
  rw [show Fin.cons u v ∘ ⇑(liftPerm ρ * i.cycleRange) = (Fin.cons u v ∘ liftPerm ρ) ∘ i.cycleRange from rfl,
    h, Fin.cons_comp_cycleRange]
  simp [signR, liftPerm]

lemma alt_insert {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (a : Alt (V := V) (n+1)) (i : Fin (n+1)) (u : V) (v : Fin n → V) :
    a (insertAt i u v) = (-1 : ℝ)^i.val * a.curryLeft u v := by
  unfold insertAt
  rw [← Fin.cons_comp_cycleRange, a.map_perm, signR_smul, signR_cycle]
  rfl

lemma wedge_left_term {V : Type*} [AddCommGroup V] [Module ℝ V] {p q : ℕ}
    (a : Alt (V := V) (p+1)) (b : Alt (V := V) q) (i : Fin (p+1)) (u : V)
    (v : Fin (p+q) → V) (s : ℝ) :
    ((-1 : ℝ) ^ (Fin.castAdd q i).val * s) *
      wedgeFn a b (fun j => insertAt (Fin.cast (Nat.succ_add p q) (Fin.castAdd q i)) u v
        (Fin.cast (Nat.succ_add p q) j)) = s * wedgeFn (a.curryLeft u) b v := by
  let I := Fin.cast (Nat.succ_add p q) (Fin.castAdd q i)
  have ha : (fun j : Fin (p+1) => insertAt I u v
      (Fin.cast (Nat.succ_add p q) (Fin.castAdd q j))) =
      insertAt i u (fun k => v (Fin.castAdd q k)) := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp [I, insertAt]
    · have h : Fin.cast (Nat.succ_add p q) (Fin.castAdd q (i.succAbove k)) =
          I.succAbove (Fin.castAdd q k) := by
        apply Fin.ext
        simp only [I, Fin.succAbove, Fin.lt_def, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc]
        split <;> simp_all
      simp only [h, insertAt, Fin.insertNth_apply_succAbove]
  have hb : (fun j : Fin q => insertAt I u v
      (Fin.cast (Nat.succ_add p q) (Fin.natAdd (p+1) j))) =
      fun j => v (Fin.natAdd p j) := by
    funext j
    have h : Fin.cast (Nat.succ_add p q) (Fin.natAdd (p+1) j) = I.succAbove (Fin.natAdd p j) := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by
        change i.val ≤ p + j.val
        omega)]
      apply Fin.ext
      simp
      omega
    simp only [h, insertAt, Fin.insertNth_apply_succAbove]
  change ((-1 : ℝ)^i.val * s) * (a _ * b _) = s * (_ * _)
  rw [ha, hb, alt_insert]
  have hs := sign_square i.val
  generalize (-1 : ℝ)^i.val = z at hs ⊢
  linear_combination (s * a.curryLeft u (fun k => v (Fin.castAdd q k)) * b (fun j => v (Fin.natAdd p j))) * hs

lemma wedge_right_term {V : Type*} [AddCommGroup V] [Module ℝ V] {p q : ℕ}
    (a : Alt (V := V) p) (b : Alt (V := V) (q+1)) (i : Fin (q+1)) (u : V)
    (v : Fin (p+q) → V) (s : ℝ) :
    ((-1 : ℝ) ^ (Fin.natAdd p i).val * s) * wedgeFn a b (insertAt (Fin.natAdd p i) u v) =
      (-1 : ℝ)^p * (s * wedgeFn a (b.curryLeft u) v) := by
  let I := Fin.natAdd p i
  have ha : (fun j : Fin p => insertAt I u v (Fin.castAdd (q+1) j)) =
      fun j => v (Fin.castAdd q j) := by
    funext j
    have h : Fin.castAdd (q+1) j = I.succAbove (Fin.castAdd q j) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by
        change j.val < p + i.val
        omega)]
      rfl
    simp only [h, insertAt, Fin.insertNth_apply_succAbove]
  have hb : (fun j : Fin (q+1) => insertAt I u v (Fin.natAdd p j)) =
      insertAt i u (fun k => v (Fin.natAdd p k)) := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp [I, insertAt]
    · have h : Fin.natAdd p (i.succAbove k) = I.succAbove (Fin.natAdd p k) := by
        apply Fin.ext
        simp only [I, Fin.succAbove, Fin.lt_def, Fin.val_natAdd, Fin.val_castSucc]
        split <;> split <;> simp_all <;> omega
      simp only [h, insertAt, Fin.insertNth_apply_succAbove]
  change ((-1 : ℝ)^(p+i.val) * s) * (a _ * b _) = (-1 : ℝ)^p * (s * (_ * _))
  rw [ha, hb, alt_insert, pow_add]
  have hs := sign_square i.val
  generalize (-1 : ℝ)^i.val = z at hs ⊢
  linear_combination ((-1 : ℝ)^p * s * a (fun j => v (Fin.castAdd q j)) * b.curryLeft u (fun k => v (Fin.natAdd p k))) * hs

lemma factorial_cast_ne_zero (p q : ℕ) : ((p.factorial * q.factorial : ℕ) : ℝ) ≠ 0 := by
  exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q)

lemma wedge_cons {V : Type*} [AddCommGroup V] [Module ℝ V] {p q n : ℕ}
    (a : Alt (V := V) p) (b : Alt (V := V) q) (h : p+q = n+1) (u : V) (v : Fin n → V) :
    wedgeEval a b (Fin.cons u v) =
      (if p = 0 then 0 else wedgeEval (contract p u a) b v) +
        (-1 : ℝ)^p * (if q = 0 then 0 else wedgeEval a (contract q u b) v) := by
  apply mul_left_cancel₀ (factorial_cast_ne_zero p q)
  rw [← wedge_norm _ _ _ h, permSum_cons, mul_add]
  let F := fun i : Fin (n+1) => ∑ ρ : Equiv.Perm (Fin n),
    ((-1 : ℝ)^i.val * signR ρ) * wedgeFn a b (fun j => insertAt i u (v ∘ ρ) (Fin.cast h j))
  change (∑ i, F i) = _
  rw [← Fintype.sum_equiv (finCongr h) (fun i => F (Fin.cast h i)) F (fun _ => rfl), Fin.sum_univ_add]
  congr 1
  · cases p with
    | zero => simp
    | succ p =>
      have hn : n = p+q := by omega
      subst n
      simp only [Nat.succ_ne_zero, if_false]
      dsimp only [F]
      change (∑ i : Fin (p+1), ∑ ρ : Equiv.Perm (Fin (p+q)),
        ((-1 : ℝ)^(Fin.castAdd q i).val * signR ρ) * _ ) = _
      simp_rw [wedge_left_term]
      change (∑ _ : Fin (p+1), permSum (wedgeFn (a.curryLeft u) b) v) = _
      have hw := wedge_norm (a.curryLeft u) b v rfl
      change permSum (wedgeFn (a.curryLeft u) b) v = _ at hw
      rw [hw]
      simp [nsmul_eq_mul, Nat.factorial_succ, contract]
      ring
  · cases q with
    | zero => simp
    | succ q =>
      have hn : n = p+q := by omega
      subst n
      simp only [Nat.succ_ne_zero, if_false]
      dsimp only [F]
      change (∑ i : Fin (q+1), ∑ ρ : Equiv.Perm (Fin (p+q)),
        ((-1 : ℝ)^(Fin.natAdd p i).val * signR ρ) * wedgeFn a b (insertAt (Fin.natAdd p i) u (v ∘ ρ))) = _
      simp_rw [wedge_right_term, ← Finset.mul_sum]
      change (-1 : ℝ)^p * (∑ _ : Fin (q+1), permSum (wedgeFn a (b.curryLeft u)) v) = _
      have hw := wedge_norm a (b.curryLeft u) v rfl
      change permSum (wedgeFn a (b.curryLeft u)) v = _ at hw
      rw [hw]
      simp [nsmul_eq_mul, Nat.factorial_succ, contract]
      ring

lemma wedge_comp {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {p q r : ℕ} (a : Alt (V := W) p) (b : Alt (V := W) q) (L : V →ₗ[ℝ] W)
    (v : Fin r → V) : wedgeEval a b (L ∘ v) = wedgeEval (a.compLinearMap L) (b.compLinearMap L) v := by
  by_cases h : p+q = r
  · apply mul_left_cancel₀ (factorial_cast_ne_zero p q)
    rw [← wedge_norm a b (L ∘ v) h, ← wedge_norm (a.compLinearMap L) (b.compLinearMap L) v h]
    rfl
  · simp [wedgeEval, h]

lemma wedge_point {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p q : ℕ} (a : Alt (V := V × ℝ) p) (b : Alt (V := V × ℝ) q) (v : Fin (p+q).pred → V) :
    contractEval (p+q) (0, 1) (fun w => wedgeEval a b w) (fun i => (v i, 0)) =
      (if p = 0 then 0 else wedgeEval (vertical a) (horizontal b) v) +
        (-1 : ℝ)^p * (if q = 0 then 0 else wedgeEval (horizontal a) (vertical b) v) := by
  generalize h : p+q = m at v ⊢
  cases m with
  | zero => have hp : p = 0 := by omega
            have hq : q = 0 := by omega
            simp [hp, hq, contractEval]
  | succ n =>
    simp only [contractEval, Nat.pred_succ]
    rw [wedge_cons a b h]
    change (if p = 0 then 0 else wedgeEval (contract p (0, 1) a) b ((LinearMap.inl ℝ V ℝ) ∘ v)) +
      (-1 : ℝ)^p * (if q = 0 then 0 else wedgeEval a (contract q (0, 1) b) ((LinearMap.inl ℝ V ℝ) ∘ v)) = _
    simp only [wedge_comp, vertical, horizontal]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_105044.main := by
  intro E M _ _ _ _ _ _ _ _
  dsimp only
  constructor
  · intro k a X x v
    cases k with
    | zero => simp [homotopyEval, contractEval, contract]
    | succ k =>
      cases k with
      | zero => simp [homotopyEval, contractEval, contract]
      | succ k =>
        simp only [homotopyEval, contractEval, contract, vertical, horizontal, Nat.pred_succ]
        rw [← intervalIntegral.integral_neg]
        congr 1
        funext t
        change _ = -(a.val (x,t)).toAlternatingMap
          (prepend (0, 1) (fun i => (prepend (X.val (x,t)).1 v i, (0 : ℝ))))
        rw [pair_cons]
        exact contraction_eval_swap (a.val (x,t)).toAlternatingMap (X.val (x,t)) v
  · constructor
    · intro k a Y x v
      cases k with
      | zero => simp [homotopyEval, contractEval]
      | succ k =>
        cases k with
        | zero => simp [homotopyEval, contractEval]
        | succ k =>
          simp only [homotopyEval, contractEval, Nat.pred_succ]
          rw [← intervalIntegral.integral_neg]
          congr 1
          funext t
          change _ = -(a.val (x,t)).toAlternatingMap
            (prepend (0, 1) (fun i => (prepend (Y.val x) v i, (0 : ℝ))))
          rw [pair_cons]
          exact contraction_eval_swap (a.val (x,t)).toAlternatingMap (Y.val x, 0) v
    · intro p q a b x v
      unfold homotopyEval
      congr 1
      funext t
      exact wedge_point (a.val (x,t)).toAlternatingMap (b.val (x,t)).toAlternatingMap v
