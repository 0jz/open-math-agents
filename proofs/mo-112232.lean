import OMAStatements.S_mo_112232

open OMA.S_mo_112232 MvPolynomial Finset

namespace OMA
lemma t_exp {n d : ℕ} {a : Fin n →₀ ℕ} : a ∈ (univ : Finset (Fin n)).finsuppAntidiag d ↔ a.degree = d := by
  rw [mem_finsuppAntidiag']
  change a.degree = d ∧ _ ↔ _
  simp

lemma t_hom {n d : ℕ} (c : Exp n d → ℂ) : (ofCoeffs n d c).IsHomogeneous d := by
  change (∑ a : Exp n d, monomial a.val (c a)).IsHomogeneous d
  apply IsHomogeneous.sum
  intro a ha
  exact isHomogeneous_monomial _ (t_exp.mp a.property)

lemma t_repr {n d : ℕ} (p : Poly n) (h : p.IsHomogeneous d) :
    ofCoeffs n d (fun a => coeff a.val p) = p := by
  classical
  change (∑ a : Exp n d, monomial a.val (coeff a.val p)) = p
  calc
    _ = ∑ a ∈ (univ : Finset (Fin n)).finsuppAntidiag d, monomial a (coeff a p) :=
      Finset.sum_coe_sort _ (fun a => monomial a (coeff a p))
    _ = ∑ a ∈ p.support, monomial a (coeff a p) := by
      symm
      apply Finset.sum_subset
      · intro a ha
        exact t_exp.mpr (by rw [Finsupp.degree_eq_weight_one]; exact h (mem_support_iff.mp ha))
      · intro i hi hni
        simp [notMem_support_iff.mp hni]
    _ = p := support_sum_monomial_coeff p

lemma t_inj {n d : ℕ} : Function.Injective (ofCoeffs n d) := by
  classical
  have hc (x : Exp n d → ℂ) (a : Exp n d) : coeff a.val (ofCoeffs n d x) = x a := by
    change coeff a.val (∑ b : Exp n d, monomial b.val (x b)) = _
    simp only [coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      exact if_neg (fun h => hb (Subtype.ext h))
    · simp
  intro x y h
  funext a
  simpa only [hc] using congrArg (coeff a.val) h

lemma t_pd {n m : ℕ} {p : Poly n} (h : p.IsHomogeneous (m + 1))
    (i : Fin n) : (pderiv i p).IsHomogeneous m := by
  intro a ha
  rw [coeff_pderiv] at ha
  have hh := h (left_ne_zero_of_mul ha)
  rw [map_add, Finsupp.weight_single] at hh
  simp at hh
  omega

lemma t_diff {n d : ℕ} (w : List (Fin n)) {p : Poly n} (h : p.IsHomogeneous d) :
    (diffWord w p).IsHomogeneous (d-w.length) := by
  induction w generalizing d p with
  | nil => simpa [diffWord] using h
  | cons i w ih =>
    change (diffWord w (pderiv i p)).IsHomogeneous (d-(w.length+1))
    cases d with
    | zero =>
      have hz : pderiv i p = 0 := by
        ext a
        rw [coeff_pderiv]
        apply mul_eq_zero_of_left
        by_contra hn
        have hh := h hn
        rw [map_add, Finsupp.weight_single] at hh
        simp at hh
      rw [hz, map_zero]
      intro a ha
      simp at ha
    | succ d =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (t_pd h i)

lemma t_shift {n d k l : ℕ} (c : Column n k l) {p : Poly n} (h : p.IsHomogeneous d) :
    (shifted c p).IsHomogeneous (d-k+l) := by
  have hh := t_diff (List.ofFn c.1) h
  rw [List.length_ofFn] at hh
  have hm : (monomial c.2.val (1 : ℂ)).IsHomogeneous l :=
    isHomogeneous_monomial _ (t_exp.mp c.2.property)
  exact Nat.add_comm l (d-k) ▸ hm.mul hh

lemma t_rank {n d k l : ℕ} (x : Exp n d → ℂ) :
    (matrix n d k l x).rank = Module.finrank ℂ (shiftedSpan k l (ofCoeffs n d x)) := by
  classical
  let M := matrix n d k l x
  let S := Submodule.span ℂ (Set.range M.col)
  have he : ofCoeffs n (d-k+l) ∘ M.col = fun j => shifted j (ofCoeffs n d x) :=
    funext (fun j => t_repr _ (t_shift j (t_hom x)))
  have hS : S.map (ofCoeffs n (d-k+l)) = shiftedSpan k l (ofCoeffs n d x) := by
    dsimp only [S]
    rw [Submodule.map_span, ← Set.range_comp, he, shiftedSpan]
  rw [← hS, Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.equivMapOfInjective _ t_inj S).finrank_eq

lemma t_select {K I V : Type*} [DivisionRing K] [Fintype I]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (v : I → V) :
    ∃ e : Fin (Module.finrank K (Submodule.span K (Set.range v))) ↪ I,
      LinearIndependent K (v ∘ e) ∧
        Submodule.span K (Set.range (v ∘ e)) = Submodule.span K (Set.range v) := by
  classical
  obtain ⟨f, hf, hs, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose e he using hf
  have hfe : v ∘ e = f := funext he
  have hinj : Function.Injective e := fun i j h => hi.injective (by rw [← he i, ← he j, h])
  refine ⟨⟨e, hinj⟩, ?_⟩
  change LinearIndependent K (v ∘ e) ∧ _
  simpa only [Function.Embedding.coeFn_mk, hfe] using And.intro hi hs

lemma t_minor {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (A : Matrix I J K) : ∃ (i : Fin A.rank ↪ I) (j : Fin A.rank ↪ J),
      (A.submatrix i j).det ≠ 0 := by
  classical
  have ex := t_select (K := K) A.col
  rw [← Matrix.rank_eq_finrank_span_cols] at ex
  obtain ⟨j, _, hjs⟩ := ex
  let B := A.submatrix id j
  have hB : B.rank = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    change Module.finrank K (Submodule.span K (Set.range (A.col ∘ j))) = _
    rw [hjs, ← Matrix.rank_eq_finrank_span_cols]
  have ey := t_select (K := K) B.row
  rw [← Matrix.rank_eq_finrank_span_row, hB] at ey
  obtain ⟨i, hi, _⟩ := ey
  have hli : LinearIndependent K (A.submatrix i j).row := hi
  exact ⟨i, j, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hli))⟩

noncomputable def t_univ {I J V : Type*} [Fintype V] [DecidableEq V]
    (L : I → J → (V → ℂ) →ₗ[ℂ] ℂ) : Matrix I J (MvPolynomial V ℂ) :=
  fun i j => ∑ v, C (L i j (Pi.single v 1)) * X v

lemma t_eval {I J V : Type*} [Fintype V] [DecidableEq V]
    (L : I → J → (V → ℂ) →ₗ[ℂ] ℂ) (x : V → ℂ) :
    (t_univ L).map (eval x) = (fun i j => L i j x : Matrix I J ℂ) := by
  ext i j
  change eval x (∑ v, C (L i j (Pi.single v 1)) * X v) = _
  simp only [map_sum, map_mul, eval_C, eval_X]
  have h : (∑ v : V, x v • Pi.single v (1 : ℂ)) = x := by
    ext v
    simp [Pi.single_apply, Finset.sum_apply]
  conv_rhs => rw [← h]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

lemma t_degree {I J V : Type*} [Fintype V] [DecidableEq V]
    (L : I → J → (V → ℂ) →ₗ[ℂ] ℂ) {r : ℕ} (i : Fin r → I) (j : Fin r → J) :
    ((t_univ L).submatrix i j).det.totalDegree ≤ r := by
  classical
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro p hp
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _s : Fin r, 1 := by
      apply Finset.sum_le_sum
      intro s hs
      change (∑ v, C (L (i (p s)) (j s) (Pi.single v 1)) * X v).totalDegree ≤ 1
      apply totalDegree_finsetSum_le
      intro v hv
      exact (totalDegree_mul _ _).trans (by simp)
    _ = r := by simp

lemma t_grid {V : Type*} [Finite V] {b : ℕ} {p : MvPolynomial V ℂ}
    (h : p.totalDegree ≤ b) (hn : p ≠ 0) : ∃ x : V → Fin (b+1), eval (fun i => ((x i).val : ℂ)) p ≠ 0 := by
  classical
  by_contra! hh
  let e : Fin (b+1) ↪ ℂ := ⟨fun i => i.val, fun i j hij => Fin.ext (Nat.cast_injective hij)⟩
  let s := (univ : Finset (Fin (b+1))).map e
  apply hn (eq_zero_of_eval_zero_at_prod_finset p (fun _ => s) ?_ ?_)
  · intro i
    have hi := (degreeOf_le_totalDegree p i).trans h
    simpa [s] using Nat.lt_succ_of_le hi
  · intro c hc
    have he (i : V) : ∃ j : Fin (b+1), e j = c i := by
      simpa [s] using hc i
    choose x hx using he
    have heq : (fun i : V => ((x i).val : ℂ)) = c := funext hx
    simpa only [heq] using hh x

lemma t_eval_det {n d k l r : ℕ} (c : Exp n d → ℂ) (i : Fin r → Exp n (d-k+l))
    (j : Fin r → Column n k l) :
    eval c ((t_univ (entry n d k l)).submatrix i j).det = ((matrix n d k l c).submatrix i j).det := by
  rw [RingHom.map_det]
  change (((t_univ (entry n d k l)).map (eval c)).submatrix i j).det = _
  rw [t_eval]
  rfl

lemma t_det_lower {r : ℕ} {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℂ)
    {i : Fin r → I} {j : Fin r → J} (h : (A.submatrix i j).det ≠ 0) : r ≤ A.rank := by
  classical
  have hh := Matrix.rank_submatrix_le A i j
  rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hh

lemma t_bound (n d k l : ℕ) (c : Exp n d → ℂ) : (matrix n d k l c).rank ≤ answer n d k l := by
  classical
  let A := matrix n d k l c
  obtain ⟨i,j,hij⟩ := t_minor A
  let p := ((t_univ (entry n d k l)).submatrix i j).det
  have he : eval c p ≠ 0 := by
    rw [show eval c p = (A.submatrix i j).det from t_eval_det c i j]
    exact hij
  have hp : p ≠ 0 := by intro hh; exact he (by simp [hh])
  have hb : A.rank ≤ bound n d k l :=
    le_min (Matrix.rank_le_card_height _) (Matrix.rank_le_card_width _)
  obtain ⟨x, hx⟩ := t_grid ((t_degree (entry n d k l) i j).trans hb) hp
  let y : Exp n d → ℂ := fun v => (x v).val
  have hx' : ((matrix n d k l y).submatrix i j).det ≠ 0 := by
    rw [← t_eval_det y i j]
    exact hx
  exact (t_det_lower _ hx').trans (Finset.le_sup (f := fun z : Exp n d → Fin (bound n d k l + 1) =>
    (matrix n d k l (fun v => ((z v).val : ℂ))).rank) (mem_univ x))

lemma t_generic (n d k l : ℕ) : ∃ p : MvPolynomial (Exp n d) ℂ,
    p ≠ 0 ∧ p.totalDegree ≤ answer n d k l ∧ ∀ c : Exp n d → ℂ,
      eval c p ≠ 0 → (matrix n d k l c).rank = answer n d k l := by
  classical
  let G := Exp n d → Fin (bound n d k l + 1)
  let f : G → ℕ := fun x => (matrix n d k l (fun v => ((x v).val : ℂ))).rank
  have he : (univ : Finset G).Nonempty := ⟨fun _ => 0, mem_univ _⟩
  obtain ⟨x, hx, hr⟩ := Finset.exists_mem_eq_sup univ he f
  let y : Exp n d → ℂ := fun v => (x v).val
  have hy : (matrix n d k l y).rank = answer n d k l := hr.symm
  obtain ⟨i,j,hij⟩ := t_minor (matrix n d k l y)
  let p := ((t_univ (entry n d k l)).submatrix i j).det
  have heval : eval y p ≠ 0 := (t_eval_det y i j).symm ▸ hij
  refine ⟨p, fun h => heval (by simp [h]), (t_degree _ i j).trans hy.le, ?_⟩
  intro c hc
  apply le_antisymm (t_bound n d k l c)
  rw [← hy]
  exact t_det_lower _ (t_eval_det c i j ▸ hc)

lemma t_card (n m : ℕ) : Fintype.card (Exp n m) = (n+m-1).choose m := by
  rw [Fintype.card_coe, Finset.finsuppAntidiag, Finset.card_map, Finset.card_attach,
    ← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ]
  rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]

lemma t_big {n m l : ℕ} (hn : 0 < n) (hl : (n-1)*(m-1) ≤ l)
    (a : Exp n (m+l)) : ∃ i : Fin n, m ≤ a.val i := by
  classical
  by_cases hm : m = 0
  · exact ⟨⟨0, hn⟩, by simp [hm]⟩
  by_contra! hh
  have hsum := (Finset.mem_finsuppAntidiag.mp a.property).1
  have hb : (∑ i : Fin n, a.val i) ≤ n * (m-1) := by
    calc
      _ ≤ ∑ _i : Fin n, (m-1) := Finset.sum_le_sum (fun i _ => by have := hh i; omega)
      _ = _ := by simp
  rw [hsum] at hb
  have he : n * (m-1) = (n-1)*(m-1)+(m-1) := by
    conv_lhs => rw [show n = (n-1)+1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  omega

lemma t_split {n m l : ℕ} (a : Exp n (m+l)) (i : Fin n) (hi : m ≤ a.val i) :
    ∃ b : Exp n l, b.val + Finsupp.single i m = a.val := by
  let s := Finsupp.single i m
  have hs : s ≤ a.val := by
    intro j
    by_cases h : j = i
    · subst j; simpa [s] using hi
    · simp [s, Finsupp.single_eq_of_ne h]
  have he : a.val - s + s = a.val := tsub_add_cancel_of_le hs
  have hh := congrArg Finsupp.degree he
  rw [map_add, Finsupp.degree_single, t_exp.mp a.property] at hh
  refine ⟨⟨a.val-s, t_exp.mpr ?_⟩, he⟩
  omega

noncomputable def t_fermat (n d : ℕ) : Poly n := ∑ i : Fin n, monomial (Finsupp.single i d) 1

lemma t_fermat_hom (n d : ℕ) : (t_fermat n d).IsHomogeneous d := by
  unfold t_fermat
  apply IsHomogeneous.sum
  intro i hi
  exact isHomogeneous_monomial _ (Finsupp.degree_single i d)

lemma t_word_same {n : ℕ} (i : Fin n) (k m : ℕ) (r : ℂ) (hr : r ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ diffWord (List.replicate k i)
      (monomial (Finsupp.single i (m+k)) r) = monomial (Finsupp.single i m) a := by
  induction k generalizing r with
  | zero => exact ⟨r, hr, rfl⟩
  | succ k ih =>
    change ∃ a : ℂ, a ≠ 0 ∧ diffWord (List.replicate k i)
      (pderiv i (monomial (Finsupp.single i (m+(k+1))) r)) = monomial (Finsupp.single i m) a
    rw [pderiv_monomial_single, Nat.add_succ, Nat.add_one_sub_one]
    exact ih _ (mul_ne_zero hr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m+k))))

lemma t_word_fermat {n d k : ℕ} (hk : 0 < k) (hkd : k ≤ d) (i : Fin n) :
    ∃ r : ℂ, r ≠ 0 ∧ diffWord (List.ofFn (fun _ : Fin k => i)) (t_fermat n d) =
      monomial (Finsupp.single i (d-k)) r := by
  classical
  rw [show List.ofFn (fun _ : Fin k => i) = List.replicate k i by simp]
  rw [t_fermat, map_sum, Finset.sum_eq_single i]
  · have hd : d-k+k = d := Nat.sub_add_cancel hkd
    simpa only [hd] using t_word_same i k (d-k) 1 one_ne_zero
  · intro j hj hji
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [List.replicate_succ, diffWord, pderiv_monomial, Finsupp.single_eq_of_ne hji.symm]
  · simp

lemma t_full {n d k l : ℕ} (hn : 0 < n) (hk : 0 < k) (hkd : k ≤ d)
    (hl : (n-1)*(d-k-1) ≤ l) : ∃ y : Exp n d → ℂ,
    (matrix n d k l y).rank = Fintype.card (Exp n (d-k+l)) := by
  classical
  let y : Exp n d → ℂ := fun a => coeff a.val (t_fermat n d)
  have hy : ofCoeffs n d y = t_fermat n d := t_repr _ (t_fermat_hom n d)
  refine ⟨y, ?_⟩
  let A := matrix n d k l y
  let S := Submodule.span ℂ (Set.range A.col)
  have hh (a : Exp n (d-k+l)) : Pi.single a (1 : ℂ) ∈ S := by
    obtain ⟨i, hi⟩ := t_big hn hl a
    obtain ⟨b, hb⟩ := t_split a i hi
    obtain ⟨r, hr, hw⟩ := t_word_fermat hk hkd i
    let c : Column n k l := (fun _ => i, b)
    have hc : shifted c (ofCoeffs n d y) = monomial a.val r := by
      rw [hy]
      change monomial b.val 1 * diffWord (List.ofFn (fun _ : Fin k => i)) (t_fermat n d) = _
      rw [hw, monomial_mul, hb, one_mul]
    have he : A.col c = r • Pi.single a (1 : ℂ) := by
      funext e
      change coeff e.val (shifted c (ofCoeffs n d y)) = _
      rw [hc, coeff_monomial]
      by_cases h : a = e
      · subst e; simp
      · have hv : a.val ≠ e.val := fun h' => h (Subtype.ext h')
        simp [h, hv]
    have hs : A.col c ∈ S := Submodule.subset_span ⟨c, rfl⟩
    rw [he] at hs
    simpa [smul_smul, inv_mul_cancel₀ hr] using S.smul_mem r⁻¹ hs
  have ht : S = ⊤ := by
    apply top_unique
    intro z hz
    have he : (∑ a : Exp n (d-k+l), z a • Pi.single a (1 : ℂ)) = z := by
      ext a
      simp [Pi.single_apply, Finset.sum_apply]
    rw [← he]
    exact S.sum_mem (fun a _ => S.smul_mem (z a) (hh a))
  rw [Matrix.rank_eq_finrank_span_cols]
  change Module.finrank ℂ S = _
  rw [ht, finrank_top, Module.finrank_fintype_fun_eq_card]
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_112232.main := by
  classical
  intro n d k l
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    rw [← OMA.t_rank]
    exact OMA.t_bound n d k l c
  · obtain ⟨p, hp, hd, hr⟩ := OMA.t_generic n d k l
    refine ⟨p, hp, hd, fun c hc => ?_⟩
    rw [← OMA.t_rank]
    exact hr c hc
  · intro f hf
    exact ⟨_, OMA.t_repr f hf⟩
  · intro hn hk hkd hl
    rw [← OMA.t_card n (d-k+l)]
    apply le_antisymm
    · unfold answer
      exact Finset.sup_le (fun x _ => Matrix.rank_le_card_height _)
    · obtain ⟨y, hy⟩ := OMA.t_full hn hk hkd hl
      rw [← hy]
      exact OMA.t_bound n d k l y
