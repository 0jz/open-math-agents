import OMAStatements.S_mo_266734

open scoped BigOperators
open MvPolynomial
namespace OMA.S_mo_266734

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ
abbrev BPoly (d D : ℕ) := ↥(restrictTotalDegree (Fin d) ℂ D)

noncomputable def jet {d : ℕ} (a : Fin d → ℕ) (P : Poly d) : Poly d :=
  Fin.foldl d (fun R j => (pderiv j)^[a j] R) P

noncomputable def energy {d : ℕ} (D : ℕ) (P : Poly d) (x : Fin d → ℝ) : ℝ :=
  ∑ a : Fin d → Fin (D + 1), Complex.normSq (symbolValue (jet (fun i => (a i).val) P) x)

lemma fold_transport {A B : Type*} {k : ℕ} (F : A → Fin k → A) (G : B → Fin k → B)
    (H : A → B) (h : ∀ x j, H (F x j) = G (H x) j) (p : A) :
    H (Fin.foldl k F p) = Fin.foldl k G (H p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Fin.foldl_succ_last, Fin.foldl_succ_last, h, ih]; exact fun x j => h x j.castSucc

lemma iter_transport {A B : Type*} (F : A → A) (G : B → B) (H : A → B)
    (h : ∀ x, H (F x) = G (H x)) (k : ℕ) (p : A) : H (F^[k] p) = G^[k] (H p) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', h, ih]

lemma coeff_iter {d} (i : Fin d) (k : ℕ) (b : Fin d →₀ ℕ) (P : Poly d) :
    coeff b ((pderiv i)^[k] P) = 0 ↔ coeff (b + Finsupp.single i k) P = 0 := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, mul_eq_zero,
      ih, add_assoc, ← Finsupp.single_add, Nat.add_comm 1 k]
    have hn : (↑(b i) : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (b i))
    simp [hn]

lemma coeff_fold {d k} (f : Fin k → Fin d) (a : Fin d → ℕ) (b : Fin d →₀ ℕ) (P : Poly d) :
    coeff b (Fin.foldl k (fun R j => (pderiv (f j))^[a (f j)] R) P) = 0 ↔
      coeff (b + ∑ j, Finsupp.single (f j) (a (f j))) P = 0 := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, coeff_iter, ih, Fin.sum_univ_castSucc, add_assoc,
      add_comm (Finsupp.single (f (Fin.last k)) (a (f (Fin.last k))))]

lemma coeff_jet {d} (a : Fin d → ℕ) (b : Fin d →₀ ℕ) (P : Poly d) :
    coeff b (jet a P) = 0 ↔ coeff (b + Finsupp.equivFunOnFinite.symm a) P = 0 := by
  have h : (∑ j, Finsupp.single j (a j)) = Finsupp.equivFunOnFinite.symm a := by
    ext i
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  simpa [jet, h] using coeff_fold id a b P

lemma jet_zero_of_large {d} (a : Fin d → ℕ) (P : Poly d) (i : Fin d)
    (h : P.totalDegree < a i) : jet a P = 0 := by
  ext b
  rw [coeff_zero, coeff_jet]
  apply coeff_eq_zero_of_totalDegree_lt
  change P.totalDegree < (b + Finsupp.equivFunOnFinite.symm a).sum (fun _ z => z)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simpa using h.trans_le ((Nat.le_add_left (a i) (b i)).trans
    (Finset.single_le_sum (f := fun j => b j + a j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)))

lemma energy_eq {d D} (P : Poly d) (h : P.totalDegree ≤ D) (x : Fin d → ℝ) :
    energy D P x = strengthSq P x := by
  classical
  let e : (Fin d → Fin (P.totalDegree + 1)) ↪ (Fin d → Fin (D + 1)) :=
    ⟨fun a i => Fin.castLE (by omega) (a i), fun a b hab => by
      funext i
      exact Fin.ext (congrArg (fun f => (f i).val) hab)⟩
  let F (a : Fin d → Fin (D + 1)) := Complex.normSq (symbolValue (jet (fun i => (a i).val) P) x)
  change ∑ a, F a = strengthSq P x
  calc
    ∑ a, F a = ∑ a ∈ Finset.univ.map e, F a := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro a _ ha
      have hex : ∃ i, P.totalDegree < (a i).val := by
        by_contra! hn
        apply ha
        exact Finset.mem_map.mpr ⟨fun i => ⟨(a i).val, by have := hn i; omega⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨i, hi⟩ := hex
      dsimp [F]
      rw [jet_zero_of_large _ _ i hi]
      simp [symbolValue]
    _ = strengthSq P x := by rw [Finset.sum_map]; rfl

lemma eval_separate {d} {P : Poly d} (h : ∀ x, symbolValue P x = 0) : P = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
  · intro i
    exact Set.infinite_range_of_injective Complex.ofReal_injective
  · intro x hx
    have h' : ∀ i, ∃ t : ℝ, Complex.ofReal t = x i := fun i => hx i (Set.mem_univ i)
    choose y hy using h'
    have he : (fun i => Complex.ofReal (y i)) = x := funext hy
    simpa [symbolValue, he] using h y

noncomputable def evaluate {d D} (x : Fin d → ℝ) : BPoly d D →ₗ[ℂ] ℂ :=
  (aeval fun i => (x i : ℂ)).toLinearMap.comp (restrictTotalDegree (Fin d) ℂ D).subtype

lemma evaluate_apply {d D} (x : Fin d → ℝ) (P : BPoly d D) :
    evaluate x P = symbolValue P.val x := by simp [evaluate, symbolValue, aeval_eq_eval]

noncomputable def jetMap {d} (a : Fin d → ℕ) : Poly d →ₗ[ℂ] Poly d :=
  Fin.foldl d (fun R j => ((pderiv j).toLinearMap ^ a j).comp R) LinearMap.id

lemma jetMap_apply {d} (a : Fin d → ℕ) (P : Poly d) : jetMap a P = jet a P := by
  unfold jetMap jet
  have h (k : ℕ) (f : Fin k → Fin d) (L : Poly d →ₗ[ℂ] Poly d) :
      (Fin.foldl k (fun R j => ((pderiv (f j)).toLinearMap ^ a (f j)).comp R) L) P =
        Fin.foldl k (fun R j => (pderiv (f j))^[a (f j)] R) (L P) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Fin.foldl_succ_last, LinearMap.comp_apply, Module.End.pow_apply, ih]
      rfl
  exact h d id LinearMap.id

noncomputable def jetEval {d D} (a : Fin d → Fin (D + 1)) (x : Fin d → ℝ) : BPoly d D →ₗ[ℂ] ℂ :=
  (aeval fun i => (x i : ℂ)).toLinearMap.comp ((jetMap (fun i => (a i).val)).comp (restrictTotalDegree (Fin d) ℂ D).subtype)

lemma jetEval_apply {d D} (a : Fin d → Fin (D + 1)) (x : Fin d → ℝ) (P : BPoly d D) :
    jetEval a x P = symbolValue (jet (fun i => (a i).val) P.val) x := by
  simp [jetEval, jetMap_apply, symbolValue, aeval_eq_eval]

lemma eval_span {d D} : Submodule.span ℂ (Set.range (evaluate (d := d) (D := D))) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro P hP
  by_contra! h
  apply hP
  apply Subtype.ext
  apply eval_separate
  intro x
  simpa only [evaluate_apply] using h (evaluate x) (Set.mem_range_self x)

lemma jet_span {d D} : Submodule.span ℂ (Set.range (fun a => jetEval (d := d) (D := D) a 0)) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro P hP
  by_contra! h
  apply hP
  apply Subtype.ext
  change P.val = 0
  ext b
  rw [coeff_zero]
  by_cases hb : b ∈ P.val.support
  · have hd := (mem_restrictDegree _ _ _).mp (restrictTotalDegree_le_restrictDegree _ _ _ P.property) b hb
    let a : Fin d → Fin (D+1) := fun i => ⟨b i, by have := hd i; omega⟩
    have hh := h (jetEval a 0) (Set.mem_range_self a)
    rw [jetEval_apply] at hh
    have hc : coeff 0 (jet (fun i => (a i).val) P.val) = 0 := by
      simpa [symbolValue, constantCoeff] using hh
    rw [coeff_jet, zero_add] at hc
    rwa [show Finsupp.equivFunOnFinite.symm (fun i => (a i).val) = b from Finsupp.equivFunOnFinite.symm_apply_apply b] at hc
  · exact notMem_support_iff.mp hb

noncomputable def shift {d} (x : Fin d → ℝ) : Poly d →ₐ[ℂ] Poly d :=
  aeval fun i => X i + C (x i : ℂ)

lemma eval_shift {d} (x y : Fin d → ℝ) (P : Poly d) :
    symbolValue (shift x P) y = symbolValue P (x + y) := by
  simp only [symbolValue, ← aeval_eq_eval, shift, comp_aeval_apply]
  congr 2
  funext i
  simp [add_comm]

lemma pderiv_shift {d} (i : Fin d) (x : Fin d → ℝ) (P : Poly d) :
    pderiv i (shift x P) = shift x (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have h : pderiv i (shift x (X j)) = shift x (pderiv i (X j)) := by
      by_cases e : j = i
      · subst j; simp [shift]
      · simp [shift, pderiv_X_of_ne e]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, h]
    rw [map_add, map_mul, map_mul]

lemma shift_degree {d} (x : Fin d → ℝ) (P : Poly d) : (shift x P).totalDegree ≤ P.totalDegree := by
  have hx (i : Fin d) : (shift x (X i)).totalDegree ≤ 1 := by
    simpa [shift] using (totalDegree_add (X i : Poly d) (C (x i : ℂ)))
  induction P using MvPolynomial.monomial_add_induction_on with
  | C a => simp [shift]
  | monomial_add a b p ha hb hp =>
    have hm : (shift x (monomial a b)).totalDegree ≤ a.sum (fun _ e => e) := by
      rw [shift, aeval_monomial]
      refine (totalDegree_mul _ _).trans ?_
      simp only [algebraMap_eq, totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ?_
      exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by simpa [shift] using Nat.mul_le_mul_left (a i) (hx i))
    have hs : (monomial a b + p).support = insert a p.support := by
      ext z
      by_cases hz : z = a
      · subst z
        have ha' : coeff a p = 0 := Finsupp.notMem_support_iff.mp ha
        simp [mem_support_iff, coeff_add, coeff_monomial, hb, ha']
      · simp [mem_support_iff, coeff_add, coeff_monomial, hz, Ne.symm hz]
    rw [map_add]
    apply (totalDegree_add _ _).trans
    conv_rhs => rw [totalDegree, hs, Finset.sup_insert]
    exact max_le_max hm hp

lemma jet_shift {d} (x : Fin d → ℝ) (a : Fin d → ℕ) (P : Poly d) :
    jet a (shift x P) = shift x (jet a P) := by
  symm
  exact fold_transport _ _ (shift x) (fun R i => iter_transport _ _ (shift x) (fun S => (pderiv_shift i x S).symm) _ R) P

noncomputable def translated {d} (P : Poly d) (x : Fin d → ℝ) : BPoly d P.totalDegree :=
  ⟨shift x P, (mem_restrictTotalDegree _ _ _).mpr (shift_degree x P)⟩

lemma translated_jet {d} (P : Poly d) (x y : Fin d → ℝ) (a : Fin d → Fin (P.totalDegree+1)) :
    jetEval a y (translated P x) = symbolValue (jet (fun i => (a i).val) P) (x+y) := by
  simp only [jetEval_apply, translated, jet_shift, eval_shift]

lemma normSq_add_upper (z w : ℂ) : Complex.normSq (z + w) ≤ 2 * (Complex.normSq z + Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]

lemma bound_span {E I T : Type*} [AddCommGroup E] [Module ℂ E]
    (L : I → E →ₗ[ℂ] ℂ) (hL : Submodule.span ℂ (Set.range L) = ⊤)
    (v : T → E) (s : T → ℝ)
    (h : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, Complex.normSq (L i (v x)) ≤ K * s x)
    (f : E →ₗ[ℂ] ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, Complex.normSq (f (v x)) ≤ K * s x := by
  have hf : f ∈ Submodule.span ℂ (Set.range L) := by rw [hL]; trivial
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨i, rfl⟩ := hf; exact h i
  | zero => exact ⟨0, le_rfl, by simp⟩
  | add f g hf hg hF hG =>
    obtain ⟨K, hK, hF⟩ := hF
    obtain ⟨J, hJ, hG⟩ := hG
    refine ⟨2 * (K + J), by positivity, fun x => ?_⟩
    rw [LinearMap.add_apply]
    have hh := normSq_add_upper (f (v x)) (g (v x))
    linarith [hF x, hG x]
  | smul c f hf hF =>
    obtain ⟨K, hK, hF⟩ := hF
    refine ⟨Complex.normSq c * K, mul_nonneg (Complex.normSq_nonneg _) hK, fun x => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, Complex.normSq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF x) (Complex.normSq_nonneg _)

lemma bound_sum {I T : Type*} [Fintype I] (f : I → T → ℝ) (s : T → ℝ)
    (h : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, f i x ≤ K * s x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, (∑ i, f i x) ≤ K * s x := by
  choose K hK h using h
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK i, fun x => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h i x

lemma summand_le_strength {d} (P : Poly d) (x : Fin d → ℝ) (a : Fin d → Fin (P.totalDegree+1)) :
    Complex.normSq (symbolValue (jet (fun i => (a i).val) P) x) ≤ strengthSq P x := by
  let f (b : Fin d → Fin (P.totalDegree+1)) := Complex.normSq (symbolValue (jet (fun i => (b i).val) P) x)
  change f a ≤ ∑ b, f b
  have hf (b : Fin d → Fin (P.totalDegree+1)) : 0 ≤ f b := Complex.normSq_nonneg _
  exact Finset.single_le_sum (f := f) (s := Finset.univ) (a := a) (fun b _ => hf b) (Finset.mem_univ a)

lemma strength_translate {d} (P : Poly d) (y : Fin d → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, strengthSq P (x+y) ≤ K * strengthSq P x := by
  change ∃ K : ℝ, 0 ≤ K ∧ ∀ x, energy P.totalDegree P (x+y) ≤ K * strengthSq P x
  apply bound_sum
  intro a
  obtain ⟨K,hK,h⟩ := bound_span (fun b => jetEval b 0) jet_span (translated P) (strengthSq P)
    (fun b => ⟨1, zero_le_one, fun x => by
      simpa only [translated_jet, add_zero, one_mul] using summand_le_strength P x b⟩) (jetEval a y)
  exact ⟨K,hK,fun x => by simpa only [translated_jet] using h x⟩

lemma strength_of_value_bound {d} (P Q : Poly d) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, Complex.normSq (symbolValue P x) ≤ C * strengthSq Q x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, strengthSq P x ≤ K * strengthSq Q x := by
  change ∃ K : ℝ, 0 ≤ K ∧ ∀ x, energy P.totalDegree P x ≤ K * strengthSq Q x
  apply bound_sum
  intro a
  have h' (y : Fin d → ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      Complex.normSq (evaluate y (translated P x)) ≤ K * strengthSq Q x := by
    obtain ⟨K,hK,hQ⟩ := strength_translate Q y
    refine ⟨C*K, mul_nonneg hC hK, fun x => ?_⟩
    simp only [evaluate_apply, translated, eval_shift, mul_assoc]
    exact (h (x+y)).trans (mul_le_mul_of_nonneg_left (hQ x) hC)
  obtain ⟨K,hK,hK'⟩ := bound_span evaluate eval_span (translated P) (strengthSq Q) h' (jetEval a 0)
  exact ⟨K,hK,fun x => by simpa only [translated_jet, add_zero] using hK' x⟩

lemma fold_kill {A : Type*} [Zero A] {k : ℕ} (a : Fin k → ℕ) (p : A) :
    Fin.foldl k (fun R j => if a j = 0 then R else 0) p = if a = 0 then p else 0 := by
  classical
  induction k with
  | zero => have : a = 0 := Subsingleton.elim _ _; simp [this]
  | succ k ih =>
    rw [Fin.foldl_succ_last, ih (fun j => a j.castSucc)]
    have h : a = 0 ↔ (fun j : Fin k => a j.castSucc) = 0 ∧ a (Fin.last k) = 0 := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨h₁,h₂⟩; funext j; refine Fin.lastCases h₂ (fun i => congrFun h₁ i) j
    by_cases h₁ : (fun j : Fin k => a j.castSucc) = 0 <;> by_cases h₂ : a (Fin.last k) = 0 <;> simp [h,h₁,h₂]

lemma pderiv_rename_out {d e} (f : Fin d → Fin e) (j : Fin e) (h : ∀ i, f i ≠ j) (P : Poly d) :
    pderiv j (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [Derivation.leibniz, hp, pderiv_X_of_ne (h i)]

lemma iter_rename_out {d e} (f : Fin d → Fin e) (j : Fin e) (h : ∀ i, f i ≠ j) (P : Poly d) (k : ℕ) :
    (pderiv j)^[k] (rename f P) = if k = 0 then rename f P else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply, pderiv_rename_out f j h]
    have hz : (pderiv j : Poly e → Poly e) 0 = 0 := map_zero _
    simp [Function.iterate_fixed hz]

lemma iter_add {d} (i : Fin d) (k : ℕ) (P Q : Poly d) :
    (pderiv i)^[k] (P + Q) = (pderiv i)^[k] P + (pderiv i)^[k] Q := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

lemma jet_zero {d} (P : Poly d) : jet 0 P = P := by
  unfold jet
  simp only [Pi.zero_apply, Function.iterate_zero, id_eq]
  have h (k : ℕ) : Fin.foldl k (fun (R : Poly d) _ => R) P = P := by
    induction k with
    | zero => rfl
    | succ k hk => rw [Fin.foldl_succ_last]; exact hk
  exact h _

lemma jet_at_zero {d} (a : Fin d → ℕ) : jet a 0 = 0 := by
  rw [← jetMap_apply, map_zero]

lemma fold_block {d e t} (f : Fin d → Fin t) (g : Fin e → Fin t)
    (hf : Function.Injective f) (hd : ∀ i j, g j ≠ f i) (a : Fin d → ℕ) (P : Poly d) (Q : Poly e) :
    Fin.foldl d (fun R i => (pderiv (f i))^[a i] R) (rename f P + rename g Q) =
      rename f (jet a P) + (if a = 0 then rename g Q else 0) := by
  classical
  let H : Poly d × Poly e → Poly t := fun R => rename f R.1 + rename g R.2
  let F : Poly d × Poly e → Fin d → Poly d × Poly e := fun R i =>
    ((pderiv i)^[a i] R.1, if a i = 0 then R.2 else 0)
  have h := fold_transport F (fun R i => (pderiv (f i))^[a i] R) H (by
    intro R i
    dsimp [F, H]
    rw [iter_add, ← iter_transport (pderiv i) (pderiv (f i)) (rename f) (fun x => (pderiv_rename hf i x).symm),
      iter_rename_out _ _ (hd i)]
    split <;> simp_all) (P,Q)
  have h₁ := fold_transport F (fun R i => (pderiv i)^[a i] R) Prod.fst (fun _ _ => rfl) (P,Q)
  have h₂ := fold_transport F (fun R i => if a i = 0 then R else 0) Prod.snd (fun _ _ => rfl) (P,Q)
  rw [fold_kill] at h₂
  change (Fin.foldl d F (P,Q)).1 = jet a P at h₁
  change (Fin.foldl d F (P,Q)).2 = (if a = 0 then Q else 0) at h₂
  simpa [H, h₁, h₂, apply_ite] using h.symm

lemma jet_split {m n} (a : Fin m → ℕ) (b : Fin n → ℕ) (P : Poly m) (Q : Poly n) :
    jet (Fin.append a b) (blockSum P Q) =
      (if b = 0 then rename (Fin.castAdd n) (jet a P) else 0) +
      (if a = 0 then rename (Fin.natAdd m) (jet b Q) else 0) := by
  classical
  conv_lhs => rw [jet, blockSum, Fin.foldl_add]
  change Fin.foldl n (fun R j => (pderiv (Fin.natAdd m j))^[Fin.append a b (Fin.natAdd m j)] R)
      (Fin.foldl m (fun R i => (pderiv (Fin.castAdd n i))^[Fin.append a b (Fin.castAdd n i)] R) _) = _
  simp only [Fin.append_left, Fin.append_right]
  have hd (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
    omega
  have hL := fold_block (Fin.castAdd n) (Fin.natAdd m) (fun _ _ h => Fin.ext (congrArg (fun j : Fin (m+n) => j.val) h)) (fun i j => (hd i j).symm) a P Q
  have hR (B : Poly n) := fold_block (Fin.natAdd m) (Fin.castAdd n) (fun _ _ h => by
    apply Fin.ext
    have h' := congrArg Fin.val h
    simp at h'
    omega) (fun j i => hd i j) b B (jet a P)
  rw [hL]
  by_cases ha : a = 0
  · simpa [ha, add_comm] using hR Q
  · simpa [ha, jet_at_zero] using hR 0

lemma sum_split {m n D} (P : Poly m) (Q : Poly n) (x : Fin (m+n) → ℝ) :
    energy D (blockSum P Q) x =
      Complex.normSq (symbolValue P (x ∘ Fin.castAdd n) + symbolValue Q (x ∘ Fin.natAdd m)) +
      (energy D P (x ∘ Fin.castAdd n) - Complex.normSq (symbolValue P (x ∘ Fin.castAdd n))) +
      (energy D Q (x ∘ Fin.natAdd m) - Complex.normSq (symbolValue Q (x ∘ Fin.natAdd m))) := by
  classical
  let f (a : Fin m → Fin (D+1)) := Complex.normSq (symbolValue (jet (fun i => (a i).val) P) (x ∘ Fin.castAdd n))
  let g (b : Fin n → Fin (D+1)) := Complex.normSq (symbolValue (jet (fun i => (b i).val) Q) (x ∘ Fin.natAdd m))
  let w := Complex.normSq (symbolValue P (x ∘ Fin.castAdd n) + symbolValue Q (x ∘ Fin.natAdd m))
  let F (r : (Fin m → Fin (D+1)) × (Fin n → Fin (D+1))) :=
    (if r.2 = 0 then f r.1 else 0) + (if r.1 = 0 then g r.2 else 0) +
      (if r.1 = 0 then if r.2 = 0 then w - f 0 - g 0 else 0 else 0)
  have he {k} (a : Fin k → Fin (D+1)) : (fun i => (a i).val) = 0 ↔ a = 0 := by
    constructor
    · intro h; funext i; exact Fin.ext (congrFun h i)
    · rintro rfl; rfl
  have hcall (a : Fin m → Fin (D+1)) (b : Fin n → Fin (D+1)) :
      (fun i => ((Fin.append a b) i).val) = Fin.append (fun i => (a i).val) (fun i => (b i).val) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
  have hz {k} (R : Poly k) : jet (fun _ => 0) R = R := jet_zero R
  have hf : f 0 = Complex.normSq (symbolValue P (x ∘ Fin.castAdd n)) := by
    change Complex.normSq (symbolValue (jet 0 P) _) = _
    rw [jet_zero]
  have hg : g 0 = Complex.normSq (symbolValue Q (x ∘ Fin.natAdd m)) := by
    change Complex.normSq (symbolValue (jet 0 Q) _) = _
    rw [jet_zero]
  unfold energy
  rw [Fintype.sum_equiv (Fin.appendEquiv m n).symm _ F (by
    intro z
    obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv m n).surjective z
    rw [Equiv.symm_apply_apply]
    change Complex.normSq (symbolValue (jet (fun i => ((Fin.append a b) i).val) (blockSum P Q)) x) = F (a,b)
    rw [hcall, jet_split]
    simp only [he]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    all_goals simp_all [F, f, g, w, symbolValue, eval_rename, Function.comp_def])]
  rw [Fintype.sum_prod_type]
  change (∑ a, ∑ b, F (a,b)) = w + ((∑ a, f a) - _) + ((∑ b, g b) - _)
  simp only [F, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [Finset.sum_ite_eq', hf, hg]
  ring

lemma block_eval {m n} (P : Poly m) (Q : Poly n) (x : Fin (m+n) → ℝ) :
    symbolValue (blockSum P Q) x = symbolValue P (x ∘ Fin.castAdd n) + symbolValue Q (x ∘ Fin.natAdd m) := by
  simp [symbolValue, blockSum, eval_rename, Function.comp_def]

lemma block_degree {m n D} (P : Poly m) (Q : Poly n) (hp : P.totalDegree ≤ D) (hq : Q.totalDegree ≤ D) :
    (blockSum P Q).totalDegree ≤ D := by
  apply (totalDegree_add _ _).trans
  exact max_le ((totalDegree_rename_le _ _).trans hp) ((totalDegree_rename_le _ _).trans hq)

lemma block_energy {m n} (P : Poly m) (Q : Poly n) (x : Fin (m+n) → ℝ) :
    strengthSq (blockSum P Q) x = blockWeight P Q (x ∘ Fin.castAdd n) (x ∘ Fin.natAdd m) := by
  let D := max P.totalDegree Q.totalDegree
  have hp : P.totalDegree ≤ D := le_max_left _ _
  have hq : Q.totalDegree ≤ D := le_max_right _ _
  rw [← energy_eq _ (block_degree P Q hp hq), sum_split, energy_eq P hp, energy_eq Q hq]
  rfl

lemma strength_nonneg {d} (P : Poly d) (x : Fin d → ℝ) : 0 ≤ strengthSq P x := by
  unfold strengthSq
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma eval_append {m n} (P : Poly m) (Q : Poly n) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    symbolValue (blockSum P Q) (Fin.append x y) = symbolValue P x + symbolValue Q y := by
  rw [block_eval]
  simp [Function.comp_def, Fin.append_left, Fin.append_right]

lemma strength_append {m n} (P : Poly m) (Q : Poly n) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    strengthSq (blockSum P Q) (Fin.append x y) = blockWeight P Q x y := by
  rw [block_energy]
  simp [Function.comp_def, Fin.append_left, Fin.append_right]

lemma block_nonzero {m n} (P : Poly m) (Q : Poly n) :
    blockSum P Q ≠ 0 ↔ ∃ (x : Fin m → ℝ) (y : Fin n → ℝ), symbolValue P x + symbolValue Q y ≠ 0 := by
  constructor
  · intro h
    by_contra! hh
    apply h
    apply eval_separate
    intro z
    rw [block_eval]
    exact hh _ _
  · rintro ⟨x,y,h⟩ h'
    apply h
    rw [← eval_append, h']
    simp [symbolValue]

lemma value_le_strength {d} (P : Poly d) (x : Fin d → ℝ) :
    Complex.normSq (symbolValue P x) ≤ strengthSq P x := by
  have h := summand_le_strength P x 0
  change Complex.normSq (symbolValue (jet 0 P) x) ≤ _ at h
  rwa [jet_zero] at h

lemma equal_criterion {m n} (P P' : Poly m) (Q Q' : Poly n) :
    EqualStrength (blockSum P Q) (blockSum P' Q') ↔
      (∃ (x : Fin m → ℝ) (y : Fin n → ℝ), symbolValue P x + symbolValue Q y ≠ 0) ∧
      (∃ (x : Fin m → ℝ) (y : Fin n → ℝ), symbolValue P' x + symbolValue Q' y ≠ 0) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
        Complex.normSq (symbolValue P x + symbolValue Q y) ≤ C * blockWeight P' Q' x y ∧
        Complex.normSq (symbolValue P' x + symbolValue Q' y) ≤ C * blockWeight P Q x y) := by
  unfold EqualStrength
  rw [block_nonzero P Q, block_nonzero P' Q']
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,fun x y => ?_⟩
    rw [← eval_append, ← eval_append, ← strength_append, ← strength_append]
    exact ⟨(value_le_strength _ _).trans (h _).1, (value_le_strength _ _).trans (h _).2⟩
  · rintro ⟨C,hC,h⟩
    have h₀ (z : Fin (m+n) → ℝ) :
        Complex.normSq (symbolValue (blockSum P Q) z) ≤ C * strengthSq (blockSum P' Q') z ∧
        Complex.normSq (symbolValue (blockSum P' Q') z) ≤ C * strengthSq (blockSum P Q) z := by
      simpa only [block_eval, block_energy] using h (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m)
    obtain ⟨K,_,hK⟩ := strength_of_value_bound (blockSum P Q) (blockSum P' Q') C (by linarith) (fun z => (h₀ z).1)
    obtain ⟨J,_,hJ⟩ := strength_of_value_bound (blockSum P' Q') (blockSum P Q) C (by linarith) (fun z => (h₀ z).2)
    exact ⟨max 1 (max K J), le_max_left _ _, fun z => ⟨
      (hK z).trans (mul_le_mul_of_nonneg_right ((le_max_left K J).trans (le_max_right _ _)) (strength_nonneg _ _)),
      (hJ z).trans (mul_le_mul_of_nonneg_right ((le_max_right K J).trans (le_max_right _ _)) (strength_nonneg _ _))⟩⟩

lemma strength_lin (x : Fin 1 → ℝ) : strengthSq (X 0 : Poly 1) x = x 0 ^ 2 + 1 := by
  rw [← energy_eq (D := 1) _ (by simp)]
  let f (a : Fin 2) := Complex.normSq (symbolValue ((pderiv (0 : Fin 1))^[a.val] (X 0 : Poly 1)) x)
  calc
    energy 1 (X 0 : Poly 1) x = ∑ a, f a := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ f (fun _ => rfl)
    _ = x 0 ^ 2 + 1 := by
      rw [Fin.sum_univ_two]
      change Complex.normSq (symbolValue (X 0 : Poly 1) x) + Complex.normSq (symbolValue (pderiv 0 (X 0 : Poly 1)) x) = _
      simp [symbolValue, pow_two]

lemma strength_neg {d} (P : Poly d) (x : Fin d → ℝ) : strengthSq (-P) x = strengthSq P x := by
  rw [← energy_eq (D := P.totalDegree) (-P) (by simp), ← energy_eq (D := P.totalDegree) P le_rfl]
  simp [energy, ← jetMap_apply, symbolValue]

lemma not_preserves : ¬ PreservesEqualStrength := by
  intro h
  let P : Poly 1 := X 0
  have hn : P ≠ 0 := X_ne_zero 0
  have he : EqualStrength P P := ⟨hn,hn,1,le_rfl,fun _ => by simp⟩
  have he' : EqualStrength P (-P) := ⟨hn,neg_ne_zero.mpr hn,1,le_rfl,fun x => by simp [strength_neg]⟩
  obtain ⟨_,_,K,hK,hb⟩ := h 1 1 Set.univ Set.univ isOpen_univ isOpen_univ P P P (-P) he he'
  let x : Fin 1 → ℝ := fun _ => K
  have h' := (hb (Fin.append x x)).1
  rw [strength_append, strength_append] at h'
  have hP : symbolValue P x = (K : ℂ) := by simp [P, x, symbolValue]
  have hN : symbolValue (-P) x = -(K : ℂ) := by simp [P, x, symbolValue]
  have hS : strengthSq P x = K ^ 2 + 1 := strength_lin x
  rw [blockWeight, blockWeight, hP, hN, strength_neg, hS] at h'
  have hh : Complex.normSq ((K : ℂ) + (K : ℂ)) = (K+K)^2 := by
    rw [← Complex.ofReal_add, Complex.normSq_ofReal]
    ring
  rw [hh, add_neg_cancel, Complex.normSq_zero] at h'
  simp only [Complex.normSq_neg, Complex.normSq_ofReal, ← pow_two] at h'
  nlinarith [sq_nonneg (K-1)]

end OMA.S_mo_266734

open OMA.S_mo_266734

theorem OMA.solution : type_of% @OMA.S_mo_266734.main := by
  refine ⟨not_preserves, ?_⟩
  intro m n U V hU hV P P' Q Q' hP hQ
  exact equal_criterion P P' Q Q'