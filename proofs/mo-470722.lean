import OMAStatements.S_mo_470722
import Mathlib

namespace OMA.S_mo_470722

private def annihilator {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (V : Submodule 𝕜 X) : Submodule 𝕜 (WeakDual 𝕜 X) where
  carrier := {f : WeakDual 𝕜 X | ∀ x ∈ V, f x = 0}
  add_mem' {f g} hf hg x hx := by
    change f x + g x = 0
    rw [hf x hx, hg x hx, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf x hx := by
    change c * f x = 0
    rw [hf x hx, mul_zero]

private lemma isClosed_annihilator {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (V : Submodule 𝕜 X) : IsClosed (annihilator V : Set (WeakDual 𝕜 X)) := by
  have heq : (annihilator V : Set (WeakDual 𝕜 X)) =
      ⋂ x ∈ (V : Set X), (fun f : WeakDual 𝕜 X => f x) ⁻¹' {0} := by
    ext f
    change (∀ x ∈ V, f x = 0) ↔ _
    simp
  rw [heq]
  exact isClosed_biInter fun x _ => isClosed_singleton.preimage (WeakDual.eval_continuous x)

private lemma exists_annihilator_ne_zero {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (V : Submodule 𝕜 X) (hV : IsClosed (V : Set X))
    {x : X} (hx : x ∉ V) :
    ∃ f : WeakDual 𝕜 X, f ∈ annihilator V ∧ f x ≠ 0 := by
  have : IsClosed (V : Set X) := hV
  let q : X ⧸ V := Submodule.Quotient.mk x
  have hq_ne : q ≠ 0 := by
    intro h0
    exact hx ((Submodule.Quotient.mk_eq_zero V).1 h0)
  obtain ⟨g, _, hgx⟩ := exists_dual_vector 𝕜 q (norm_ne_zero_iff.2 hq_ne)
  let mkCLM : X →L[𝕜] X ⧸ V :=
    V.mkQ.mkContinuous 1 fun y => by
      simpa [one_mul] using Submodule.Quotient.norm_mk_le V y
  let f : WeakDual 𝕜 X := g.comp mkCLM
  refine ⟨f, ?_, ?_⟩
  · intro v hv
    change g (Submodule.Quotient.mk v) = 0
    rw [(Submodule.Quotient.mk_eq_zero V).2 hv, map_zero]
  · change g q ≠ 0
    rw [hgx]
    exact_mod_cast norm_ne_zero_iff.2 hq_ne

private lemma aleph0_le_dens {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hinf : ¬ FiniteDimensional 𝕜 X) : Cardinal.aleph0 ≤ dens X := by
  have hne : {κ | ∃ S : Set X, Dense S ∧ Cardinal.mk S = κ}.Nonempty :=
    ⟨Cardinal.mk (Set.univ : Set X), Set.univ, dense_univ, rfl⟩
  rw [dens, le_csInf_iff'' hne]
  rintro κ ⟨S, hSd, rfl⟩
  by_contra hlt
  have hfin : S.Finite := Cardinal.lt_aleph0_iff_set_finite.1 (not_le.1 hlt)
  have hcl : closure S = S := hfin.isClosed.closure_eq
  have huniv : S = Set.univ := by rw [← hcl, hSd.closure_eq]
  have hXfin : Finite X := by
    have : (Set.univ : Set X).Finite := by rwa [← huniv]
    exact Set.finite_univ_iff.1 this
  exact hinf (Module.Finite.of_finite)

private lemma exists_dense_of_dens {X : Type} [TopologicalSpace X] :
    ∃ S : Set X, Dense S ∧ Cardinal.mk S = dens X := by
  have hne : {κ | ∃ S : Set X, Dense S ∧ Cardinal.mk S = κ}.Nonempty :=
    ⟨Cardinal.mk (Set.univ : Set X), Set.univ, dense_univ, rfl⟩
  exact csInf_mem hne

private lemma exists_linIndep_seq {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hinf : ¬ FiniteDimensional 𝕜 X) :
    ∃ seq : ℕ → X, ∀ n : ℕ, seq n ∉ Submodule.span 𝕜 (Set.range fun i : Fin n => seq i.val) := by
  have hstep : ∀ (n : ℕ) (v : Fin n → X), ∃ x : X, x ∉ Submodule.span 𝕜 (Set.range v) := by
    intro n v
    by_contra hall
    push Not at hall
    have htop : Submodule.span 𝕜 (Set.range v) = ⊤ := eq_top_iff.2 fun x _ => hall x
    have hfin : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range v)) :=
      Module.Finite.span_of_finite 𝕜 (Set.finite_range v)
    rw [htop] at hfin
    exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := X)))
  let pref : ∀ n : ℕ, Fin n → X :=
    Nat.rec (fun i => i.elim0) (fun n prev =>
      Fin.snoc (α := fun _ => X) prev (Classical.choose (hstep n prev)))
  let seq : ℕ → X := fun n => Classical.choose (hstep n (pref n))
  have hpref : ∀ (n : ℕ) (i : Fin n), pref n i = seq i.val := by
    intro n
    induction n with
    | zero => intro i; exact i.elim0
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ ?_ i
      · change Fin.snoc (α := fun _ => X) (pref n) (seq n) (Fin.last n) = seq n
        exact Fin.snoc_last _ _
      · intro j
        change Fin.snoc (α := fun _ => X) (pref n) (seq n) j.castSucc = seq j.val
        rw [Fin.snoc_castSucc]
        exact ih j
  refine ⟨seq, fun n => ?_⟩
  have hrange : (Set.range fun i : Fin n => seq i.val) = Set.range (pref n) := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, hpref n i⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, (hpref n i).symm⟩
  rw [hrange]
  exact Classical.choose_spec (hstep n (pref n))

private lemma chain_separable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hdens : dens X = Cardinal.aleph0) :
    ∃ L : Set (Submodule 𝕜 (WeakDual 𝕜 X)), IsChain (· ≤ ·) L ∧
      (∀ S ∈ L, IsClosed (S : Set (WeakDual 𝕜 X))) ∧ Cardinal.mk L = dens X := by
  obtain ⟨seq, hseq⟩ := exists_linIndep_seq (𝕜 := 𝕜) hinf
  let V : ℕ → Submodule 𝕜 X := fun n => Submodule.span 𝕜 (Set.range fun i : Fin n => seq i.val)
  have hV_mono : Monotone V := by
    intro m n hmn
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, rfl⟩
  let A : ℕ → Submodule 𝕜 (WeakDual 𝕜 X) := fun n => annihilator (V n)
  have hA_anti : Antitone A := fun m n hmn f hf x hx => hf x (hV_mono hmn hx)
  have hA_inj : Function.Injective A := by
    intro m n hEq
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exfalso
      have : FiniteDimensional 𝕜 (V m) := Module.Finite.span_of_finite 𝕜 (Set.finite_range _)
      have hcl : IsClosed (V m : Set X) := Submodule.closed_of_finiteDimensional (V m)
      obtain ⟨f, hfA, hfx⟩ := exists_annihilator_ne_zero (V m) hcl (hseq m)
      have hfAn : f ∈ A n := by rw [← hEq]; exact hfA
      have hmem : seq m ∈ V n := Submodule.subset_span ⟨⟨m, hlt⟩, rfl⟩
      exact hfx (hfAn (seq m) hmem)
    · rfl
    · exfalso
      have : FiniteDimensional 𝕜 (V n) := Module.Finite.span_of_finite 𝕜 (Set.finite_range _)
      have hcl : IsClosed (V n : Set X) := Submodule.closed_of_finiteDimensional (V n)
      obtain ⟨f, hfA, hfx⟩ := exists_annihilator_ne_zero (V n) hcl (hseq n)
      have hfAm : f ∈ A m := by rw [hEq]; exact hfA
      have hmem : seq n ∈ V m := Submodule.subset_span ⟨⟨n, hgt⟩, rfl⟩
      exact hfx (hfAm (seq n) hmem)
  refine ⟨Set.range A, ?_, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hmn | hnm
    · exact Or.inr (hA_anti hmn)
    · exact Or.inl (hA_anti hnm)
  · rintro _ ⟨n, rfl⟩
    exact isClosed_annihilator (V n)
  · rw [Cardinal.mk_range_eq A hA_inj, Cardinal.mk_nat, hdens]

private theorem main_proof : ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X], ¬ FiniteDimensional 𝕜 X →
    ∃ L : Set (Submodule 𝕜 (WeakDual 𝕜 X)), IsChain (· ≤ ·) L ∧
      (∀ S ∈ L, IsClosed (S : Set (WeakDual 𝕜 X))) ∧ Cardinal.mk L = dens X := by
  intro 𝕜 _ X _ _ _ hinf
  have hge : Cardinal.aleph0 ≤ dens X := aleph0_le_dens hinf
  rcases eq_or_lt_of_le hge with hsep | hgt
  · exact chain_separable hinf hsep.symm
  · set α := dens X
    obtain ⟨S, hSd, hSmk⟩ := exists_dense_of_dens (X := X)
    classical
    let _ : LinearOrder S := linearOrderOfSTO WellOrderingRel
    have hwf : WellFounded ((· < ·) : S → S → Prop) :=
      IsWellFounded.wf (r := (WellOrderingRel : S → S → Prop))
    let s : S → X := Subtype.val
    let V : S → Submodule 𝕜 X := fun β =>
      (Submodule.span 𝕜 {x | ∃ γ : S, γ < β ∧ s γ = x}).topologicalClosure
    have hV_mono : Monotone V := by
      intro β1 β2 hle
      apply Submodule.topologicalClosure_mono
      apply Submodule.span_mono
      rintro x ⟨γ, hγ, rfl⟩
      exact ⟨γ, lt_of_lt_of_le hγ hle, rfl⟩
    let B : Set S := {β | s β ∉ V β}
    let A : S → Submodule 𝕜 (WeakDual 𝕜 X) := fun β => annihilator (V β)
    have hA_anti : Antitone A := fun β1 β2 hle f hf x hx => hf x (hV_mono hle hx)
    have hA_injOn : Set.InjOn A B := by
      intro β1 hβ1 β2 hβ2 hEq
      rcases lt_trichotomy β1 β2 with hlt | heq | hgt'
      · exfalso
        obtain ⟨f, hfA, hfx⟩ :=
          exists_annihilator_ne_zero (V β1) (Submodule.isClosed_topologicalClosure _) hβ1
        have hfA2 : f ∈ A β2 := by rw [← hEq]; exact hfA
        have hmem : s β1 ∈ V β2 :=
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨β1, hlt, rfl⟩)
        exact hfx (hfA2 (s β1) hmem)
      · exact heq
      · exfalso
        obtain ⟨f, hfA, hfx⟩ :=
          exists_annihilator_ne_zero (V β2) (Submodule.isClosed_topologicalClosure _) hβ2
        have hfA1 : f ∈ A β1 := by rw [hEq]; exact hfA
        have hmem : s β2 ∈ V β1 :=
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨β2, hgt', rfl⟩)
        exact hfx (hfA1 (s β2) hmem)
    have hB_span_dense : Dense (Submodule.span 𝕜 (s '' B) : Set X) := by
      let W : Submodule 𝕜 X := (Submodule.span 𝕜 (s '' B)).topologicalClosure
      have hW_cl : IsClosed (W : Set X) := Submodule.isClosed_topologicalClosure _
      have hS_sub : ∀ β : S, s β ∈ W := fun β =>
        hwf.induction β fun β ih => by
          by_cases hmem : β ∈ B
          · exact Submodule.le_topologicalClosure (Submodule.span 𝕜 (s '' B))
              (Submodule.subset_span (Set.mem_image_of_mem s hmem))
          · have hsV : s β ∈ V β := not_not.1 hmem
            have hVle : V β ≤ W := by
              apply Submodule.topologicalClosure_minimal
              · rw [Submodule.span_le]
                rintro x ⟨γ, hlt, rfl⟩
                exact ih γ hlt
              · exact hW_cl
            exact hVle hsV
      have hSub : S ⊆ (W : Set X) := fun x hx => hS_sub (⟨x, hx⟩ : S)
      have hWtop : (W : Set X) = Set.univ := by
        rw [Set.eq_univ_iff_forall]
        intro x
        have hcl := closure_mono hSub
        rw [hSd.closure_eq, hW_cl.closure_eq] at hcl
        exact hcl trivial
      rw [dense_iff_closure_eq]
      exact hWtop
    obtain ⟨Q, hQ_cnt, hQ_dense⟩ := TopologicalSpace.exists_countable_dense 𝕜
    let evalList : List (Q × B) → X := fun l => (l.map fun p => (p.1.val : 𝕜) • s p.2.val).sum
    let D : Set X := Set.range evalList
    have hD_dense : Dense D := by
      have hspan_sub : (Submodule.span 𝕜 (s '' B) : Set X) ⊆ closure D := by
        intro y hy
        change y ∈ Submodule.span 𝕜 (s '' B) at hy
        rw [Finsupp.mem_span_image_iff_linearCombination] at hy
        rcases hy with ⟨c, hcB, rfl⟩
        rw [Metric.mem_closure_iff]
        intro ε hε
        let n : ℕ := c.support.card
        have hstep_approx : ∀ b : S, b ∈ c.support →
            ∃ q : Q, ‖(c b - q.val) • s b‖ < ε / (n + 1 : ℝ) := by
          intro b _
          have hccl : c b ∈ closure Q := by rw [hQ_dense.closure_eq]; trivial
          rw [Metric.mem_closure_iff] at hccl
          let δ : ℝ := (ε / (n + 1 : ℝ)) / (‖s b‖ + 1)
          have hδ : 0 < δ := by positivity
          obtain ⟨q, hqQ, hqd⟩ := hccl δ hδ
          refine ⟨⟨q, hqQ⟩, ?_⟩
          rw [norm_smul]
          have hq1 : ‖c b - q‖ < δ := by simpa [dist_eq_norm] using hqd
          calc ‖c b - q‖ * ‖s b‖ ≤ δ * ‖s b‖ := mul_le_mul_of_nonneg_right hq1.le (norm_nonneg _)
            _ < δ * (‖s b‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
            _ = ε / (n + 1 : ℝ) := div_mul_cancel₀ _ (by positivity)
        classical
        let qFun : S → Q := fun b =>
          if hb : b ∈ c.support then Classical.choose (hstep_approx b hb)
          else Classical.choice (hQ_dense.nonempty.to_subtype)
        let l0 : List S := c.support.toList
        have hl0_mem : ∀ b ∈ l0, b ∈ B := fun b hb =>
          hcB (Finset.mem_toList.1 hb)
        let l : List (Q × B) := l0.attach.map fun ⟨b, hb⟩ => (qFun b, ⟨b, hl0_mem b hb⟩)
        refine ⟨evalList l, ⟨l, rfl⟩, ?_⟩
        have heval_l : evalList l = ∑ b ∈ c.support, (qFun b).val • s b := by
          dsimp only [evalList, l]
          rw [List.map_map]
          have h1 : (l0.attach.map ((fun p : Q × B => (p.1.val : 𝕜) • s p.2.val) ∘
              fun x : {b // b ∈ l0} => (qFun x.1, ⟨x.1, hl0_mem x.1 x.2⟩))).sum =
              (l0.map fun b => (qFun b).val • s b).sum := by
            congr 1
            exact List.attach_map_val (f := fun b => (qFun b).val • s b)
          rw [h1]
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [heval_l, Finsupp.linearCombination_apply, Finsupp.sum, dist_eq_norm,
          ← Finset.sum_sub_distrib]
        calc ‖∑ b ∈ c.support, (c b • s b - (qFun b).val • s b)‖
            ≤ ∑ b ∈ c.support, ‖c b • s b - (qFun b).val • s b‖ := norm_sum_le _ _
          _ ≤ ∑ _b ∈ c.support, (ε / (n + 1 : ℝ)) := by
              refine Finset.sum_le_sum fun b hb => ?_
              rw [← sub_smul]
              have hspec := Classical.choose_spec (hstep_approx b hb)
              have hqeq : qFun b = Classical.choose (hstep_approx b hb) := dif_pos hb
              rw [hqeq]
              exact hspec.le
          _ = (n : ℝ) * (ε / (n + 1 : ℝ)) := by simp [n]
          _ < (n + 1 : ℝ) * (ε / (n + 1 : ℝ)) := by
              have hdiv_pos : 0 < ε / (n + 1 : ℝ) := by positivity
              nlinarith
          _ = ε := mul_div_cancel₀ ε (by positivity)
      rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
      intro x
      have hcl := closure_mono hspan_sub
      rw [hB_span_dense.closure_eq, closure_closure] at hcl
      exact hcl trivial
    have hB_mk : Cardinal.mk B = α := by
      apply le_antisymm
      · calc Cardinal.mk B ≤ Cardinal.mk S := Cardinal.mk_subtype_le B
          _ = α := hSmk
      · have hD_ge : α ≤ Cardinal.mk D := csInf_le (OrderBot.bddBelow _) ⟨D, hD_dense, rfl⟩
        have hQ_le : Cardinal.mk Q ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.2 hQ_cnt
        have hD_le : Cardinal.mk D ≤ max Cardinal.aleph0 (Cardinal.mk B) := by
          calc Cardinal.mk D ≤ Cardinal.mk (List (Q × B)) := Cardinal.mk_range_le
            _ ≤ max Cardinal.aleph0 (Cardinal.mk (Q × B)) := Cardinal.mk_list_le_max _
            _ ≤ max Cardinal.aleph0 (max Cardinal.aleph0 (Cardinal.mk B)) := by
                refine max_le_max_left _ ?_
                rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
                have h1 : Cardinal.mk Q * Cardinal.mk B ≤ Cardinal.aleph0 * Cardinal.mk B :=
                  mul_le_mul' hQ_le le_rfl
                have h2 : Cardinal.aleph0 * Cardinal.mk B ≤ max Cardinal.aleph0 (Cardinal.mk B) := by
                  by_cases hB0 : Cardinal.mk B = 0
                  · simp [hB0]
                  · exact Cardinal.mul_le_max_of_aleph0_le_left le_rfl
                exact le_trans h1 h2
            _ = max Cardinal.aleph0 (Cardinal.mk B) := by rw [← max_assoc, max_self]
        have hle_max : α ≤ max Cardinal.aleph0 (Cardinal.mk B) := le_trans hD_ge hD_le
        rcases le_max_iff.1 hle_max with h1 | h2
        · exact absurd h1 (not_le.2 hgt)
        · exact h2
    refine ⟨A '' B, ?_, ?_, ?_⟩
    · rintro _ ⟨β1, _, rfl⟩ _ ⟨β2, _, rfl⟩ _
      rcases le_total β1 β2 with hle | hle
      · exact Or.inr (hA_anti hle)
      · exact Or.inl (hA_anti hle)
    · rintro _ ⟨β, _, rfl⟩
      exact isClosed_annihilator (V β)
    · rw [Cardinal.mk_image_eq_of_injOn A B hA_injOn, hB_mk]

end OMA.S_mo_470722

theorem OMA.solution : type_of% @OMA.S_mo_470722.main := OMA.S_mo_470722.main_proof
