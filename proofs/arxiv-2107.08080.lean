import OMAStatements.S_arxiv_2107_08080

namespace OMA.KP
open MvPolynomial Module Submodule
variable {K : Type*} [Field K] {σ ι : Type*}

noncomputable def affinePoly [Fintype ι] (p : MvPolynomial σ K) (x : σ → K)
    (v : ι → σ → K) : MvPolynomial ι K :=
  eval₂ C (fun j => C (x j) + ∑ i, C (v i j) * X i) p

lemma affineEval [Fintype ι] (p : MvPolynomial σ K) (x : σ → K) (v : ι → σ → K)
    (t : ι → K) : eval t (affinePoly p x v) = eval (x + ∑ i, t i • v i) p := by
  unfold affinePoly
  change eval₂Hom (RingHom.id K) t (eval₂ C _ p) = _
  rw [eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext j
    simp [Finset.sum_apply, mul_comm]

lemma degreeSubst (p : MvPolynomial σ K) (g : σ → MvPolynomial ι K)
    (hg : ∀ j, (g j).totalDegree ≤ 1) : (eval₂ C g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  change ((eval₂Hom C g) (∑ m ∈ p.support, monomial m (p.coeff m))).totalDegree ≤ _
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [eval₂Hom_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  refine le_trans (Finset.sum_le_sum (fun j _ => (totalDegree_pow _ _).trans ?_)) (le_totalDegree hm)
  simpa using Nat.mul_le_mul_left (m j) (hg j)

lemma affineDegree [Fintype ι] (p : MvPolynomial σ K) (x : σ → K) (v : ι → σ → K) :
    (affinePoly p x v).totalDegree ≤ p.totalDegree := by
  apply degreeSubst
  intro j
  apply (totalDegree_add _ _).trans
  simp only [totalDegree_C, zero_le, max_eq_right]
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_mul _ _).trans (by simp)

lemma sparseZero [Infinite K] (p : MvPolynomial ι K) {d : ℕ}
    (hd : p.totalDegree ≤ d)
    (h : ∀ (s : Finset ι), s.card ≤ d → ∀ t : ι → K, (∀ i ∉ s, t i = 0) → eval t p = 0) :
    p = 0 := by
  classical
  ext m
  by_cases hm : m ∈ p.support
  · let e : m.support ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
    have hc : m.support.card ≤ d := calc
      m.support.card = ∑ _i ∈ m.support, 1 := by simp
      _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      _ ≤ d := (le_totalDegree hm).trans hd
    have hz : killCompl e.injective p = 0 := by
      apply MvPolynomial.funext
      intro t
      let u : ι → K := fun i => if hi : i ∈ m.support then t ⟨i, hi⟩ else 0
      have hu : ∀ i ∉ m.support, u i = 0 := by
        intro i hi
        dsimp only [u]
        rw [dif_neg hi]
      have he : (aeval t : MvPolynomial m.support K →ₐ[K] K).comp (killCompl e.injective) = aeval u := by
        ext i
        simp only [AlgHom.comp_apply, aeval_X]
        by_cases hi : i ∈ m.support
        · let j : m.support := ⟨i, hi⟩
          change aeval t (killCompl e.injective (X (e j))) = u i
          rw [show u i = t j by exact dif_pos hi]
          rw [← rename_X e, killCompl_rename_app, aeval_X]
        · have hn : i ∉ Set.range e := by
            rintro ⟨j, rfl⟩
            exact hi j.property
          rw [hu i hi]
          simp only [killCompl, aeval_X, dif_neg hn, map_zero]
      have heval := DFunLike.congr_fun he p
      change eval t (killCompl e.injective p) = eval u p at heval
      simpa only [map_zero] using heval.trans (h m.support hc u hu)
    let m' := Finsupp.comapDomain e m e.injective.injOn
    have hm' : Finsupp.mapDomain e m' = m := by
      rw [← Finsupp.embDomain_eq_mapDomain]
      exact Finsupp.embDomain_comapDomain (fun i hi => ⟨⟨i, hi⟩, rfl⟩)
    simpa only [coeff_killCompl, hm', coeff_zero] using congrArg (coeff m') hz
  · simp [notMem_support_iff.mp hm]

noncomputable def boundedMonomials (K : Type*) [Field K] (ι : Type*) [Fintype ι] (d : ℕ) :
    Submodule K (MvPolynomial ι K) :=
  span K (Set.range fun e : ι → Fin (d + 1) =>
    monomial (Finsupp.equivFunOnFinite.symm (fun i => (e i).val)) (1 : K))

instance [Fintype ι] (d : ℕ) : Module.Finite K (boundedMonomials K ι d) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

lemma boundedMonomialsDim [Fintype ι] (d : ℕ) :
    finrank K (boundedMonomials K ι d) ≤ (d + 1) ^ Fintype.card ι := by
  classical
  unfold boundedMonomials
  exact (finrank_range_le_card _).trans (by simp)

lemma memBoundedMonomials [Fintype ι] (p : MvPolynomial ι K) (d : ℕ)
    (hp : p.totalDegree ≤ d) : p ∈ boundedMonomials K ι d := by
  classical
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro m hm
  have hmd : ∀ i, m i ≤ d := by
    intro i
    by_cases hi : i ∈ m.support
    · exact (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hi).trans ((le_totalDegree hm).trans hp)
    · simp [Finsupp.notMem_support_iff.mp hi]
  let a : ι → Fin (d + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmd i)⟩
  suffices h : monomial m (1 : K) ∈ boundedMonomials K ι d by
    simpa [Algebra.smul_def, C_mul_monomial] using (boundedMonomials K ι d).smul_mem (p.coeff m) h
  exact subset_span ⟨a, congrArg (fun m => monomial m (1 : K)) (Finsupp.equivFunOnFinite.symm_apply_apply m)⟩

section Linear
variable {V : Type*} [AddCommGroup V] [Module K V]

lemma relSplit {L U : Submodule K V} (h : L ≤ U) :
    ∃ Q ≤ U, Disjoint L Q ∧ L ⊔ Q = U := by
  obtain ⟨C, hc⟩ := Submodule.exists_isCompl L
  refine ⟨C ⊓ U, inf_le_right, hc.disjoint.mono_right inf_le_left, ?_⟩
  rw [← sup_inf_assoc_of_le _ h, hc.sup_eq_top, top_inf_eq]

lemma complInside {L U : Submodule K V} (h : L ⊔ U = ⊤) :
    ∃ A ≤ U, IsCompl L A := by
  obtain ⟨A, hA, hdis, heq⟩ := relSplit (inf_le_right : L ⊓ U ≤ U)
  have hd : Disjoint L A := by
    rw [disjoint_iff_inf_le] at hdis ⊢
    exact (le_inf (le_inf inf_le_left (inf_le_right.trans hA)) inf_le_right).trans hdis
  refine ⟨A, hA, hd, ?_⟩
  apply codisjoint_iff.mpr
  rw [← h, ← heq, ← sup_assoc, sup_inf_self]

lemma joinDisjoint {A B C : Submodule K V} (h : Disjoint A B)
    (h' : Disjoint C (A ⊔ B)) : Disjoint A (B ⊔ C) := by
  rw [Submodule.disjoint_def] at *
  intro x hx hx'
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hx'
  have hm : c ∈ A ⊔ B := by
    have := (A ⊔ B).sub_mem ((le_sup_left : A ≤ A ⊔ B) hx) ((le_sup_right : B ≤ A ⊔ B) hb)
    simpa using this
  rw [h' c hc hm, add_zero] at hx ⊢
  exact h b hx hb

lemma codimDual (L : Submodule K V) :
    Module.finrank K (V ⧸ L) = finrank K L.dualAnnihilator := by
  rw [← (L.dualQuotEquivDualAnnihilator).finrank_eq, Subspace.dual_finrank_eq]

variable [Module.Finite K V]

lemma coannInf (P Q : Submodule K (Dual K V)) :
    (P ⊓ Q).dualCoannihilator = P.dualCoannihilator ⊔ Q.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]

lemma dimCoann (W : Submodule K (Dual K V)) :
    finrank K (V ⧸ W.dualCoannihilator) = finrank K W := by
  rw [codimDual, Subspace.dualCoannihilator_dualAnnihilator_eq]

lemma dimCompl (W : Submodule K (Dual K V)) {A : Submodule K V}
    (h : IsCompl W.dualCoannihilator A) : finrank K A = finrank K W := by
  have h1 := W.dualCoannihilator.finrank_quotient_add_finrank
  rw [dimCoann] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq W.dualCoannihilator A
  rw [h.sup_eq_top, h.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h2
  omega

lemma corrections [Fintype ι] (W : Submodule K (Dual K V))
    (Q : ι → Submodule K (Dual K V))
    (hQ : ∀ i, Disjoint (Q i) (W ⊔ ⨆ j, ⨆ (_ : j ≠ i), Q j))
    (y : V) (hy : y ∈ W.dualCoannihilator) :
    ∃ y₀ ∈ (W ⊔ ⨆ i, Q i).dualCoannihilator, ∃ v : ι → V,
      (∀ i, v i ∈ (W ⊔ ⨆ j, ⨆ (_ : j ≠ i), Q j).dualCoannihilator) ∧
      y₀ + ∑ i, v i = y := by
  classical
  have h (i : ι) : ∃ vi ∈ (W ⊔ ⨆ j, ⨆ (_ : j ≠ i), Q j).dualCoannihilator,
      ∃ zi ∈ (Q i).dualCoannihilator, vi + zi = y := by
    apply Submodule.mem_sup.mp
    rw [← coannInf, (hQ i).symm.eq_bot, dualCoannihilator_bot]
    exact Submodule.mem_top
  choose v hv z hz heq using h
  refine ⟨y - ∑ i, v i, ?_, v, hv, by abel⟩
  rw [dualCoannihilator_sup_eq, dualCoannihilator_iSup_eq, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨W.dualCoannihilator.sub_mem hy (Submodule.sum_mem _ fun i _ => ?_), fun i => ?_⟩
  · exact dualCoannihilator_anti le_sup_left (hv i)
  · have hsum : (∑ j ∈ Finset.univ.erase i, v j) ∈ (Q i).dualCoannihilator := by
      apply Submodule.sum_mem
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hle := le_iSup (fun _ : i ≠ j => Q i) hij
      exact dualCoannihilator_anti ((le_iSup_of_le i hle).trans le_sup_right) (hv j)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← heq i]
    convert (Q i).dualCoannihilator.sub_mem (hz i) hsum using 1
    abel

lemma supDim (s : Finset (Submodule K V)) (Q : Submodule K V → Submodule K V) {r : ℕ}
    (h : ∀ P ∈ s, finrank K (Q P) ≤ r) : finrank K ↥(s.sup Q) ≤ r * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert P t hPt ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hPt, Nat.mul_succ]
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (Q P) (t.sup Q)
    have hp := h P (Finset.mem_insert_self _ _)
    have ht := ih (fun R hR => h R (Finset.mem_insert_of_mem hR))
    omega

end Linear

section Greedy
variable {V : Type*} [AddCommGroup V] [Module K V]

lemma greedy (S : Set (Submodule K V)) (W : Submodule K V)
    (Q : Submodule K V → Submodule K V) (m : ℕ)
    (hQ : ∀ P, Q P ≤ P ∧ Disjoint (P ⊓ W) (Q P) ∧ (P ⊓ W) ⊔ Q P = P)
    (hlimit : ∀ s : Finset (Submodule K V), (∀ P ∈ s, P ∈ S ∧ ¬ P ≤ W) →
      s.SupIndep Q → Disjoint W (s.sup Q) → s.card ≤ m) :
    ∃ s : Finset (Submodule K V), (∀ P ∈ s, P ∈ S ∧ ¬ P ≤ W) ∧ s.card ≤ m ∧
      ∀ P ∈ S, P ≤ W ⊔ s.sup Q ∨ P ⊓ W < P ⊓ (W ⊔ s.sup Q) := by
  classical
  let Good := fun s : Finset (Submodule K V) =>
    (∀ P ∈ s, P ∈ S ∧ ¬ P ≤ W) ∧ s.SupIndep Q ∧ Disjoint W (s.sup Q)
  let Sizes := (Finset.range (m + 1)).filter (fun n => ∃ s, Good s ∧ s.card = n)
  have he : 0 ∈ Sizes := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), ⟨∅, by simp [Good], rfl⟩⟩
  obtain ⟨s, hs, hsCard⟩ := (Finset.mem_filter.mp (Finset.max'_mem Sizes ⟨0, he⟩)).2
  refine ⟨s, hs.1, hlimit s hs.1 hs.2.1 hs.2.2, fun P hP => ?_⟩
  by_cases hle : P ≤ W ⊔ s.sup Q
  · exact Or.inl hle
  right
  apply lt_of_le_of_ne (inf_le_inf_left P le_sup_left)
  intro heq
  have hPw : ¬ P ≤ W := fun hp => hle (hp.trans le_sup_left)
  have hPs : P ∉ s := by
    intro hPs
    apply hle
    rw [← (hQ P).2.2]
    exact sup_le (inf_le_right.trans le_sup_left) ((Finset.le_sup hPs).trans le_sup_right)
  have hDisj : Disjoint (Q P) (W ⊔ s.sup Q) := by
    rw [disjoint_iff_inf_le]
    have hqq := disjoint_iff_inf_le.mp ((hQ P).2.1.symm)
    apply le_trans _ hqq
    refine le_inf inf_le_left ?_
    rw [heq]
    exact inf_le_inf (hQ P).1 le_rfl
  have hi : Good (insert P s) := by
    refine ⟨?_, hs.2.1.insert (hDisj.mono_right le_sup_right), ?_⟩
    · intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact ⟨hP, hPw⟩
      · exact hs.1 R hR
    · rw [Finset.sup_insert, sup_comm]
      exact joinDisjoint hs.2.2 hDisj
  have hbound := hlimit _ hi.1 hi.2.1 hi.2.2
  have hin : (insert P s).card ∈ Sizes := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hbound), ⟨_, hi, rfl⟩⟩
  have hmax : (insert P s).card ≤ Sizes.max' ⟨0, he⟩ := Finset.le_max' Sizes _ hin
  rw [Finset.card_insert_of_notMem hPs, ← hsCard] at hmax
  omega

lemma greedyIndep (s : Finset (Submodule K V)) (Q : Submodule K V → Submodule K V)
    (W : Submodule K V) (hs : s.SupIndep Q) (hw : Disjoint W (s.sup Q)) :
    Disjoint W (⨆ i : s, Q i.val) ∧
    ∀ i : s, Disjoint (Q i.val) (W ⊔ ⨆ j : s, ⨆ (_ : j ≠ i), Q j.val) := by
  classical
  have he : (⨆ i : s, Q i.val) = s.sup Q := by
    apply le_antisymm
    · exact iSup_le fun i => Finset.le_sup i.property
    · exact Finset.sup_le fun i hi => le_iSup_of_le ⟨i, hi⟩ le_rfl
  refine ⟨he ▸ hw, fun i => ?_⟩
  let U := ⨆ j : s, ⨆ (_ : j ≠ i), Q j.val
  have hU : U ≤ (s.erase i.val).sup Q := by
    refine iSup_le fun j => iSup_le fun hj => Finset.le_sup (Finset.mem_erase.mpr ⟨?_, j.property⟩)
    exact fun e => hj (Subtype.ext e)
  have h1 : Disjoint (Q i.val) U :=
    ((Finset.supIndep_iff_disjoint_erase.mp hs) _ i.property).mono_right hU
  have h2 : Disjoint W (Q i.val ⊔ U) := hw.mono_right (sup_le (Finset.le_sup i.property)
    (hU.trans (Finset.sup_mono (Finset.erase_subset _ _))))
  rw [sup_comm]
  exact joinDisjoint h1 h2

end Greedy

abbrev Forms (K : Type*) [Field K] (σ : Type*) := Submodule K (Dual K (σ → K))

set_option maxHeartbeats 1000000 in
lemma coreTest [Fintype ι] [Finite σ] [Infinite K]
    (W : Forms K σ) (P Q : ι → Forms K σ) (d : ℕ)
    (p : MvPolynomial σ K) (hp : p.totalDegree ≤ d)
    (hdec : ∀ i, (P i ⊓ W) ⊔ Q i = P i)
    (hsize : d * (d + 1) ^ finrank K W < Fintype.card ι)
    (hzero : ∀ i x, x ∈ (P i).dualCoannihilator → eval x p = 0)
    (hW : Disjoint W (⨆ i, Q i))
    (hQ : ∀ i, Disjoint (Q i) (W ⊔ ⨆ j, ⨆ (_ : j ≠ i), Q j)) :
    ∃ i, ∀ x ∈ (P i ⊓ W).dualCoannihilator, eval x p = 0 := by
  classical
  obtain ⟨A, hA, hc⟩ := complInside (show W.dualCoannihilator ⊔ (⨆ i, Q i).dualCoannihilator = ⊤ by
    rw [← coannInf, hW.eq_bot, dualCoannihilator_bot])
  have hdim := dimCompl W hc
  let b := Module.finBasis K A
  let B : Fin (finrank K A) → σ → K := fun j => (b j : σ → K)
  let g := fun y => affinePoly p y B
  let Sparse := fun y : σ → K => ∃ s : Finset ι,
    s.card ≤ d ∧ y ∈ W.dualCoannihilator ∧ ∀ j ∉ s, y ∈ (Q j).dualCoannihilator
  let T := g '' {y | Sparse y}
  have hTle : span K T ≤ boundedMonomials K _ d := by
    apply span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact memBoundedMonomials _ _ ((affineDegree p y B).trans hp)
  have : Module.Finite K (span K T) := Submodule.finiteDimensional_of_le hTle
  obtain ⟨t, htT, htcard, htspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn K T
  have hw (q : t) : ∃ (y : σ → K) (s : Finset ι), g y = q.val ∧ s.card ≤ d ∧ y ∈ W.dualCoannihilator ∧
      ∀ j ∉ s, y ∈ (Q j).dualCoannihilator := by
    obtain ⟨y, ⟨s, hs, hy, hj⟩, hq⟩ := htT q.property
    exact ⟨y, s, hq, hs, hy, hj⟩
  choose y s hq hs hy hj using hw
  let u := t.attach.biUnion s
  have huc : u.card ≤ d * (d + 1) ^ finrank K W := calc
    u.card ≤ ∑ q ∈ t.attach, (s q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ t.attach, d := Finset.sum_le_sum fun q _ => hs q
    _ = d * t.card := by simp [Nat.mul_comm]
    _ ≤ d * (d + 1) ^ finrank K W := by
      rw [htcard, ← hdim]
      exact Nat.mul_le_mul_left _ ((Submodule.finrank_mono hTle).trans (by
        simpa using boundedMonomialsDim (K := K) (ι := Fin (finrank K A)) d))
  have hex : ∃ i, i ∉ u := by
    by_contra! hn
    have : u = Finset.univ := Finset.eq_univ_of_forall hn
    rw [this, Finset.card_univ] at huc
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, fun x hx => ?_⟩
  have hxt : x ∈ W.dualCoannihilator ⊔ A := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨z, hz, a, ha, heq⟩ := Submodule.mem_sup.mp hxt
  have haCore : a ∈ (P i ⊓ W).dualCoannihilator := by
    have := (P i ⊓ W).dualCoannihilator.sub_mem hx (dualCoannihilator_anti inf_le_right hz)
    rwa [← heq, add_comm, add_sub_cancel_right] at this
  have haP : a ∈ (P i).dualCoannihilator := by
    rw [← hdec i, dualCoannihilator_sup_eq]
    exact ⟨haCore, dualCoannihilator_anti (le_iSup Q i) (hA ha)⟩
  let c := b.repr ⟨a, ha⟩
  have hsum : (∑ j, c j • B j) = a := by
    have hh := congrArg A.subtype (b.sum_repr ⟨a, ha⟩)
    change A.subtype (∑ j, c j • b j) = a at hh
    simpa only [map_sum, map_smul, B, Submodule.subtype_apply] using hh
  let ev : MvPolynomial (Fin (finrank K A)) K →ₗ[K] K := (aeval c).toLinearMap
  have hgEv (w : σ → K) : ev (g w) = eval (w + a) p := by
    change eval c (affinePoly p w B) = _
    rw [affineEval, hsum]
  have hSpan : span K T ≤ LinearMap.ker ev := by
    rw [← htspan, span_le]
    intro q hqt
    let q' : t := ⟨q, hqt⟩
    change ev q = 0
    rw [show q = g (y q') from (hq q').symm, hgEv]
    apply hzero i
    apply (P i).dualCoannihilator.add_mem _ haP
    rw [← hdec i, dualCoannihilator_sup_eq]
    refine ⟨dualCoannihilator_anti inf_le_right (hy q'), hj q' i ?_⟩
    exact fun his => hi (Finset.mem_biUnion.mpr ⟨q', Finset.mem_attach _ _, his⟩)
  have hzz (w : σ → K) (hw : Sparse w) : eval (w + a) p = 0 := by
    rw [← hgEv]
    exact hSpan (subset_span ⟨w, hw, rfl⟩)
  obtain ⟨z₀, hz₀, v, hv, hvsum⟩ := corrections W Q hQ z hz
  let p' := affinePoly p (z₀ + a) v
  have hp' : p' = 0 := by
    apply sparseZero _ ((affineDegree _ _ _).trans hp)
    intro S hS t ht
    change eval t (affinePoly p (z₀ + a) v) = 0
    rw [affineEval, add_right_comm]
    apply hzz
    refine ⟨S, hS, W.dualCoannihilator.add_mem (dualCoannihilator_anti le_sup_left hz₀) ?_, ?_⟩
    · exact Submodule.sum_mem _ fun j _ => W.dualCoannihilator.smul_mem _ (dualCoannihilator_anti le_sup_left (hv j))
    · intro j hjS
      apply (Q j).dualCoannihilator.add_mem (dualCoannihilator_anti ((le_iSup Q j).trans le_sup_right) hz₀)
      apply Submodule.sum_mem
      intro l hl
      by_cases he : l = j
      · subst l
        simp [ht j hjS]
      · have hle := le_iSup (fun _ : j ≠ l => Q j) (Ne.symm he)
        exact (Q j).dualCoannihilator.smul_mem _ (dualCoannihilator_anti ((le_iSup_of_le j hle).trans le_sup_right) (hv l))
  have hfinal := affineEval p (z₀ + a) v (fun _ => 1)
  change eval (fun _ : ι => 1) p' = _ at hfinal
  rw [hp', map_zero] at hfinal
  simpa [add_right_comm z₀ a, hvsum, heq] using hfinal.symm

def budget (r d : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => budget r d l + r * (d * (d + 1) ^ budget r d l)

set_option maxHeartbeats 1000000 in
lemma bounded [Finite σ] [Infinite K] (p : MvPolynomial σ K) (d r : ℕ)
    (hp : p.totalDegree ≤ d) (S : Set (Forms K σ))
    (hdim : ∀ P ∈ S, finrank K P = r)
    (hzero : ∀ P ∈ S, ∀ x ∈ P.dualCoannihilator, eval x p = 0)
    (hmin : ∀ C : Forms K σ, finrank K C < r →
      (∀ x ∈ C.dualCoannihilator, eval x p = 0) → False) :
    ∃ W : Forms K σ, finrank K W ≤ budget r d r ∧ ∀ P ∈ S, P ≤ W := by
  classical
  have hr (l : ℕ) : ∃ W : Forms K σ, finrank K W ≤ budget r d l ∧
      ∀ P ∈ S, min l r ≤ finrank K ↥(P ⊓ W) := by
    induction l with
    | zero => exact ⟨⊥, by simp [budget], fun _ _ => by simp⟩
    | succ l ih =>
      obtain ⟨W, hW, hsmall⟩ := ih
      have hchoose (P : Forms K σ) := relSplit (inf_le_left : P ⊓ W ≤ P)
      choose Q hle hdis hdec using hchoose
      have hlimit (s : Finset (Forms K σ)) (hs : ∀ P ∈ s, P ∈ S ∧ ¬ P ≤ W)
          (hind : s.SupIndep Q) (hdisj : Disjoint W (s.sup Q)) :
          s.card ≤ d * (d + 1) ^ finrank K W := by
        by_contra! hbig
        obtain ⟨hw, hq⟩ := greedyIndep s Q W hind hdisj
        obtain ⟨i, hi⟩ := coreTest W (fun i : s => i.val) (fun i : s => Q i.val) d p hp
          (fun i => hdec i.val) (by simpa using hbig)
          (fun i => hzero i.val (hs i.val i.property).1) hw hq
        refine hmin _ ?_ hi
        rw [← hdim i.val (hs i.val i.property).1]
        exact Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne inf_le_left (fun e => (hs i.val i.property).2 (e ▸ inf_le_right)))
      obtain ⟨s, hs, hcard, hinc⟩ := greedy S W Q _ (fun P => ⟨hle P, hdis P, hdec P⟩) hlimit
      refine ⟨W ⊔ s.sup Q, ?_, fun P hP => ?_⟩
      · have hd : finrank K ↥(s.sup Q) ≤ r * s.card :=
          supDim s Q fun P hP => (Submodule.finrank_mono (hle P)).trans_eq (hdim P (hs P hP).1)
        have hj := Submodule.finrank_sup_add_finrank_inf_eq W (s.sup Q)
        have hm : s.card ≤ d * (d + 1) ^ budget r d l :=
          hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hW))
        have hn := Nat.mul_le_mul_left r hm
        rw [budget]
        omega
      · rcases hinc P hP with hh | hh
        · rw [inf_eq_left.mpr hh, hdim P hP]
          exact min_le_right _ _
        · have hh' := Submodule.finrank_lt_finrank_of_lt hh
          have hs' := hsmall P hP
          omega
  obtain ⟨W, hW, hsmall⟩ := hr r
  refine ⟨W, hW, fun P hP => ?_⟩
  have hh := hsmall P hP
  rw [min_self, ← hdim P hP] at hh
  have he := Submodule.eq_of_le_of_finrank_le (inf_le_left : P ⊓ W ≤ P) hh
  exact he ▸ inf_le_right

end OMA.KP

open MvPolynomial Module Submodule OMA.S_arxiv_2107_08080 OMA.KP

lemma omaQuotCodim {k : Type} [Field k] {N : ℕ}
    (L : Submodule (K k) (Fin (N + 1) → K k)) :
    pcodim L = finrank (K k) ((Fin (N + 1) → K k) ⧸ L) := by
  have h := L.finrank_quotient_add_finrank
  have hn : finrank (K k) (Fin (N + 1) → K k) = N + 1 := by simp
  rw [hn] at h
  unfold pcodim
  omega

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08080.main := by
  classical
  refine ⟨fun r d => budget r d r, ?_⟩
  intro k _ _ N d r f _ hf _ hmin
  let p := MvPolynomial.map (algebraMap k (K k)) f
  have hp : p.totalDegree ≤ d := (hf.map (algebraMap k (K k))).totalDegree_le
  obtain ⟨L₀, hn, hz, hcod⟩ := hmin.1
  have hdim : r < finrank (K k) (Fin (N + 1) → K k) := by
    have hsum := L₀.finrank_quotient_add_finrank
    rw [← omaQuotCodim, hcod] at hsum
    have hpos : 0 < finrank (K k) L₀ := by
      simpa only [finrank_bot] using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hn)
    omega
  have hminimal (C : Forms (K k) (Fin (N + 1))) (hC : finrank (K k) C < r)
      (hz : ∀ x ∈ C.dualCoannihilator, eval x p = 0) : False := by
    have he : pcodim C.dualCoannihilator = finrank (K k) C := (omaQuotCodim _).trans (dimCoann C)
    have hne : C.dualCoannihilator ≠ ⊥ := by
      intro hb
      have hsum := C.dualCoannihilator.finrank_quotient_add_finrank
      rw [← omaQuotCodim, he, hb, finrank_bot, add_zero] at hsum
      omega
    have h := hmin.2 (show pcodim C.dualCoannihilator ∈ {c | (Subspaces f c).Nonempty} from
      ⟨_, hne, hz, rfl⟩)
    change r ≤ pcodim C.dualCoannihilator at h
    omega
  let U := (fun L : Submodule (K k) (Fin (N + 1) → K k) => L.dualAnnihilator) '' Subspaces f r
  obtain ⟨W, hW, hcontains⟩ := bounded p d r hp U
    (by
      rintro P ⟨L, hL, rfl⟩
      exact ((omaQuotCodim L).trans (codimDual L)).symm.trans hL.2.2)
    (by
      rintro P ⟨L, hL, rfl⟩
      rw [Subspace.dualAnnihilator_dualCoannihilator_eq]
      exact hL.2.1)
    hminimal
  have hle : W.dualCoannihilator ≤ sInf (Subspaces f r) := by
    apply le_sInf
    intro L hL
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := L)]
    exact dualCoannihilator_anti (hcontains _ ⟨L, hL, rfl⟩)
  calc
    pcodim (sInf (Subspaces f r)) = finrank (K k) (sInf (Subspaces f r)).dualAnnihilator :=
      (omaQuotCodim _).trans (codimDual _)
    _ ≤ finrank (K k) W := by
      apply Submodule.finrank_mono
      simpa only [Subspace.dualCoannihilator_dualAnnihilator_eq] using dualAnnihilator_anti hle
    _ ≤ budget r d r := hW
