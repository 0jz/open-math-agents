import OMAStatements.S_mo_442553
import Mathlib

namespace OMA.S_mo_442553

open Set Filter Topology

universe u

private lemma canonical_continuous (X : Type u) [TopologicalSpace X] :
    Continuous (canonical (X := X)) := by
  refine continuous_quot_lift _ ?_
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun Q => Q.proj_continuous

private def clopenQuotient {X : Type u} [TopologicalSpace X] {U : Set X} (hU : IsClopen U) :
    DiscreteQuotient X where
  r x y := x ∈ U ↔ y ∈ U
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  isOpen_setOfPred_rel x := by
    by_cases hx : x ∈ U
    · convert hU.isOpen using 1
      ext y; simp [hx]
    · convert hU.isClosed.isOpen_compl using 1
      ext y; simp [hx]

private lemma canonical_injective (X : Type u) [TopologicalSpace X] :
    Function.Injective (canonical (X := X)) := by
  intro q1 q2 hEq
  induction q1 using Quotient.ind with
  | _ x =>
    induction q2 using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      intro U hU
      let Q : DiscreteQuotient X := clopenQuotient hU
      have hQ : Q.proj x = Q.proj y := congrFun (congrArg Subtype.val hEq) Q
      exact Quotient.exact hQ

private lemma canonical_surjective_of_compact (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    Function.Surjective (canonical (X := X)) := by
  intro a
  let F : DiscreteQuotient X → Set X := fun Q => Q.proj ⁻¹' {a.1 Q}
  have hF_closed : ∀ Q : DiscreteQuotient X, IsClosed (F Q) := fun Q =>
    (Q.isClopen_preimage {a.1 Q}).isClosed
  have hF_fin : ∀ s : Finset (DiscreteQuotient X), (⋂ Q ∈ s, F Q).Nonempty := by
    intro s
    let R : DiscreteQuotient X := s.inf id
    obtain ⟨x, hx⟩ := R.proj_surjective (a.1 R)
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter, F, Set.mem_preimage, Set.mem_singleton_iff]
    intro Q hQs
    have hRQ : R ≤ Q := Finset.inf_le hQs
    have hcomp := a.2 R Q hRQ
    rw [← hx, DiscreteQuotient.ofLE_proj] at hcomp
    exact hcomp
  have hInter : (⋂ Q : DiscreteQuotient X, F Q).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcov : Set.univ ⊆ ⋃ Q : DiscreteQuotient X, (F Q)ᶜ := by
      intro x _
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hnot
      have hx : x ∈ ⋂ Q : DiscreteQuotient X, F Q := Set.mem_iInter.2 hnot
      rw [hemp] at hx
      exact hx
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun Q => (F Q)ᶜ)
      (fun Q => (hF_closed Q).isOpen_compl) hcov
    obtain ⟨x, hx⟩ := hF_fin s
    have hxU : x ∈ ⋃ Q ∈ s, (F Q)ᶜ := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion, Set.mem_compl_iff] at hxU
    obtain ⟨Q, hQs, hnx⟩ := hxU
    have hxQ : x ∈ F Q := by
      have := Set.mem_iInter.1 hx Q
      exact Set.mem_iInter.1 this hQs
    exact hnx hxQ
  obtain ⟨x, hx⟩ := hInter
  refine ⟨Quotient.mk (quasicomponentSetoid X) x, ?_⟩
  apply Subtype.ext
  funext Q
  exact Set.mem_iInter.1 hx Q

private lemma part1 (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    ∃ e : Quotient (quasicomponentSetoid X) ≃ₜ ProDiscrete X,
      (e : Quotient (quasicomponentSetoid X) → ProDiscrete X) = canonical := by
  have hbij : Function.Bijective (canonical (X := X)) :=
    ⟨canonical_injective X, canonical_surjective_of_compact X⟩
  let eqv : Quotient (quasicomponentSetoid X) ≃ ProDiscrete X := Equiv.ofBijective canonical hbij
  have hcont : Continuous eqv := canonical_continuous X
  exact ⟨hcont.homeoOfEquivCompactToT2, rfl⟩

private abbrev SigmaSpace : Type := { f : ℝ → Bool // { r : ℝ | f r = true }.Countable }

private lemma sigmaSpace_discreteQuotient_finite (Q : DiscreteQuotient SigmaSpace) :
    Finite Q := by
  classical
  by_contra hinf
  have _ : Infinite Q := not_finite_iff_infinite.1 hinf
  let seqQ : ℕ ↪ Q := Infinite.natEmbedding Q
  have hpick : ∀ n : ℕ, ∃ x : SigmaSpace, Q.proj x = seqQ n := fun n => Q.proj_surjective (seqQ n)
  choose y hy using hpick
  let S : Set ℝ := ⋃ n : ℕ, { r : ℝ | (y n).1 r = true }
  have hS_count : S.Countable := Set.countable_iUnion fun n => (y n).2
  let embed : (S → Bool) → SigmaSpace := fun g =>
    ⟨fun r => if hr : r ∈ S then g ⟨r, hr⟩ else false,
      hS_count.mono fun r hr => by
        by_contra hnot
        simp [hnot] at hr⟩
  have hembed_cont : Continuous embed := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => ?_
    by_cases hr : r ∈ S
    · simp only [dif_pos hr]
      exact continuous_apply (⟨r, hr⟩ : S)
    · simp only [dif_neg hr]
      exact continuous_const
  have hcompact : IsCompact (Set.range embed) := isCompact_range hembed_cont
  let z : ℕ → S → Bool := fun n s => (y n).1 s.1
  have hz_eq : ∀ n : ℕ, embed (z n) = y n := by
    intro n
    apply Subtype.ext
    funext r
    dsimp only [embed, z]
    by_cases hr : r ∈ S
    · simp [hr]
    · simp only [dif_neg hr]
      by_contra hne
      have htrue : (y n).1 r = true := by cases h : (y n).1 r <;> simp_all
      exact hr (Set.mem_iUnion.2 ⟨n, htrue⟩)
  obtain ⟨w, _, hw_cl⟩ := hcompact (f := Filter.map y atTop)
    (Filter.le_principal_iff.2 (Filter.eventually_map.2 (Filter.Eventually.of_forall fun n => ⟨z n, hz_eq n⟩)))
  have hopen : IsOpen (Q.proj ⁻¹' {Q.proj w}) := (Q.isClopen_preimage {Q.proj w}).isOpen
  have hmem : w ∈ Q.proj ⁻¹' {Q.proj w} := rfl
  have hfreq : ∃ᶠ n in atTop, y n ∈ Q.proj ⁻¹' {Q.proj w} := by
    rw [clusterPt_iff_frequently] at hw_cl
    have := hw_cl (Q.proj ⁻¹' {Q.proj w}) (hopen.mem_nhds hmem)
    simpa [Filter.frequently_map] using this
  obtain ⟨n1, hn1⟩ := hfreq.exists
  obtain ⟨n2, hn2, hn2gt⟩ := (hfreq.and_eventually (Filter.eventually_gt_atTop n1)).exists
  have heq1 : seqQ n1 = Q.proj w := by rw [← hy n1]; exact hn1
  have heq2 : seqQ n2 = Q.proj w := by rw [← hy n2]; exact hn2
  have hn12 : n1 = n2 := seqQ.injective (heq1.trans heq2.symm)
  omega

private lemma sigmaSpace_clopen_disjoint_closure (F1 F2 : Set SigmaSpace)
    (hF1 : IsClopen F1) (hF2 : IsClopen F2) (hdisj : Disjoint F1 F2) :
    ¬ ((fun _ : ℝ => true) ∈ closure (Subtype.val '' F1) ∧
       (fun _ : ℝ => true) ∈ closure (Subtype.val '' F2)) := by
  classical
  rintro ⟨h1, h2⟩
  let x1 : ℝ → Bool := fun _ => true
  have hex : ∀ (F : Set SigmaSpace), x1 ∈ closure (Subtype.val '' F) →
      ∀ (T : Finset ℝ), ∃ y ∈ F, ∀ r ∈ T, y.1 r = true := by
    intro F hF T
    let U : Set (ℝ → Bool) := { g | ∀ r ∈ T, g r = true }
    have hUopen : IsOpen U := by
      have hUeq : U = ⋂ r ∈ T, (fun g : ℝ → Bool => g r) ⁻¹' {true} := by ext g; simp [U]
      rw [hUeq]
      exact isOpen_biInter_finset fun r _ => (isOpen_discrete {true}).preimage (continuous_apply r)
    have hx1U : x1 ∈ U := fun _ _ => rfl
    obtain ⟨g, hgU, ⟨y, hyF, rfl⟩⟩ := mem_closure_iff.1 hF U hUopen hx1U
    exact ⟨y, hyF, hgU⟩
  have henum : ∀ x : SigmaSpace, ∃ f : ℕ → Option ℝ,
      ∀ r : ℝ, x.1 r = true → ∃ m : ℕ, f m = some r := by
    intro x
    by_cases hne : { r : ℝ | x.1 r = true }.Nonempty
    · obtain ⟨g, hg⟩ := x.2.exists_eq_range hne
      refine ⟨fun m => some (g m), fun r hr => ?_⟩
      have hmem : r ∈ Set.range g := by rw [← hg]; exact hr
      rcases hmem with ⟨m, rfl⟩
      exact ⟨m, rfl⟩
    · refine ⟨fun _ => none, fun r hr => (hne ⟨r, hr⟩).elim⟩
  let enumFn : SigmaSpace → ℕ → Option ℝ := fun x => Classical.choose (henum x)
  let pick1 : Finset ℝ → SigmaSpace := fun T => Classical.choose (hex F1 h1 T)
  let pick2 : Finset ℝ → SigmaSpace := fun T => Classical.choose (hex F2 h2 T)
  let step : ℕ → List (SigmaSpace × SigmaSpace) → List (SigmaSpace × SigmaSpace) := fun n prev =>
    let suppFin : Finset ℝ :=
      prev.toFinset.biUnion fun p =>
        (Finset.range (n + 1)).biUnion fun m =>
          (enumFn p.1 m).toFinset ∪ (enumFn p.2 m).toFinset
    (pick1 suppFin, pick2 suppFin) :: prev
  let hist : ℕ → List (SigmaSpace × SigmaSpace) := Nat.rec [(pick1 ∅, pick2 ∅)] step
  let y : ℕ → SigmaSpace := fun n => ((hist n).head (by cases n <;> simp [hist, step])).1
  let z : ℕ → SigmaSpace := fun n => ((hist n).head (by cases n <;> simp [hist, step])).2
  have hmem_hist : ∀ k n : ℕ, k ≤ n → (y k, z k) ∈ hist n := by
    intro k n hkn
    induction n with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp [hist, y, z]
    | succ n ih =>
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · simp [hist, step, y, z]
      · exact List.mem_cons_of_mem _ (ih (by omega))
  have hyF : ∀ n, y n ∈ F1 := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hex F1 h1 ∅)).1
    | succ n => exact (Classical.choose_spec (hex F1 h1 _)).1
  have hzF : ∀ n, z n ∈ F2 := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hex F2 h2 ∅)).1
    | succ n => exact (Classical.choose_spec (hex F2 h2 _)).1
  have hyz_agree : ∀ (k m n : ℕ), k < n → m < n →
      ∀ r : ℝ, (enumFn (y k) m = some r ∨ enumFn (z k) m = some r) →
      (y n).1 r = true ∧ (z n).1 r = true := by
    intro k m n hkn hmn r hr
    cases n with
    | zero => omega
    | succ n =>
      have hp_mem : (y k, z k) ∈ (hist n).toFinset :=
        List.mem_toFinset.2 (hmem_hist k n (by omega))
      have hr_mem : r ∈ (hist n).toFinset.biUnion fun p =>
          (Finset.range (n + 1)).biUnion fun m' =>
            (enumFn p.1 m').toFinset ∪ (enumFn p.2 m').toFinset := by
        refine Finset.mem_biUnion.2 ⟨(y k, z k), hp_mem, ?_⟩
        refine Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 hmn, ?_⟩
        rcases hr with hr | hr
        · exact Finset.mem_union_left _ (by simp [hr])
        · exact Finset.mem_union_right _ (by simp [hr])
      exact ⟨(Classical.choose_spec (hex F1 h1 _)).2 r hr_mem,
             (Classical.choose_spec (hex F2 h2 _)).2 r hr_mem⟩
  let S : Set ℝ := ⋃ k : ℕ, ({ r : ℝ | (y k).1 r = true } ∪ { r : ℝ | (z k).1 r = true })
  have hS_count : S.Countable := Set.countable_iUnion fun k => (y k).2.union (z k).2
  let w : SigmaSpace :=
    ⟨fun r => by classical exact if r ∈ S then true else false,
      hS_count.mono fun r hr => by
        by_contra hnot
        simp [hnot] at hr⟩
  have hy_tend : Tendsto y atTop (𝓝 w) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro r
    by_cases hr : r ∈ S
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hr
      have hm : ∃ m : ℕ, enumFn (y k) m = some r ∨ enumFn (z k) m = some r := by
        rcases hk with hky | hkz
        · obtain ⟨m, hm⟩ := Classical.choose_spec (henum (y k)) r hky
          exact ⟨m, Or.inl hm⟩
        · obtain ⟨m, hm⟩ := Classical.choose_spec (henum (z k)) r hkz
          exact ⟨m, Or.inr hm⟩
      obtain ⟨m, hm⟩ := hm
      refine tendsto_atTop_of_eventually_const (i₀ := max k m + 1) fun n hn => ?_
      have h1 := (hyz_agree k m n (by omega) (by omega) r hm).1
      simp [w, hr, h1]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
      have hny : (y n).1 r = false := by
        cases h : (y n).1 r
        · rfl
        · exact (hr (Set.mem_iUnion.2 ⟨n, Or.inl h⟩)).elim
      simp [w, hr, hny]
  have hz_tend : Tendsto z atTop (𝓝 w) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro r
    by_cases hr : r ∈ S
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hr
      have hm : ∃ m : ℕ, enumFn (y k) m = some r ∨ enumFn (z k) m = some r := by
        rcases hk with hky | hkz
        · obtain ⟨m, hm⟩ := Classical.choose_spec (henum (y k)) r hky
          exact ⟨m, Or.inl hm⟩
        · obtain ⟨m, hm⟩ := Classical.choose_spec (henum (z k)) r hkz
          exact ⟨m, Or.inr hm⟩
      obtain ⟨m, hm⟩ := hm
      refine tendsto_atTop_of_eventually_const (i₀ := max k m + 1) fun n hn => ?_
      have h2 := (hyz_agree k m n (by omega) (by omega) r hm).2
      simp [w, hr, h2]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
      have hnz : (z n).1 r = false := by
        cases h : (z n).1 r
        · rfl
        · exact (hr (Set.mem_iUnion.2 ⟨n, Or.inr h⟩)).elim
      simp [w, hr, hnz]
  have hw1 : w ∈ F1 := hF1.isClosed.mem_of_tendsto hy_tend (Filter.Eventually.of_forall hyF)
  have hw2 : w ∈ F2 := hF2.isClosed.mem_of_tendsto hz_tend (Filter.Eventually.of_forall hzF)
  exact Set.disjoint_left.1 hdisj hw1 hw2

private lemma part2 :
    ∃ (X : Type) (_ : TopologicalSpace X), ¬ Function.Surjective (canonical (X := X)) := by
  refine ⟨SigmaSpace, inferInstance, ?_⟩
  let x1 : ℝ → Bool := fun _ => true
  have hx1_dense : x1 ∈ closure (Set.range (Subtype.val : SigmaSpace → (ℝ → Bool))) := by
    rw [mem_closure_iff]
    intro U hU hx1U
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, u, hu_open, hsub⟩ := hU x1 hx1U
    let g : SigmaSpace :=
      ⟨fun r => if r ∈ I then true else false,
        I.countable_toSet.mono fun r hr => by
          by_contra hnot
          simp [hnot] at hr⟩
    refine ⟨g.1, hsub ?_, ⟨g, rfl⟩⟩
    intro r hrI
    have hrI' : r ∈ I := Finset.mem_coe.1 hrI
    have hgr : g.1 r = x1 r := by simp [g, x1, hrI']
    rw [hgr]
    exact (hu_open r hrI').2
  have hex_uniq : ∀ Q : DiscreteQuotient SigmaSpace,
      ∃! q : Q, x1 ∈ closure (Subtype.val '' (Q.proj ⁻¹' {q})) := by
    intro Q
    have _ : Finite Q := sigmaSpace_discreteQuotient_finite Q
    have _ : Fintype Q := Fintype.ofFinite Q
    have hunion : Set.range (Subtype.val : SigmaSpace → (ℝ → Bool)) =
        ⋃ q : Q, Subtype.val '' (Q.proj ⁻¹' {q}) := by
      ext g
      simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨Q.proj x, x, rfl, rfl⟩
      · rintro ⟨_, x, _, rfl⟩
        exact ⟨x, rfl⟩
    rw [hunion, closure_iUnion_of_finite] at hx1_dense
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hx1_dense
    refine ⟨q, hq, fun q' hq' => ?_⟩
    by_contra hne
    have hdisj : Disjoint (Q.proj ⁻¹' {q'}) (Q.proj ⁻¹' {q}) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hne (hx1.symm.trans hx2)
    exact sigmaSpace_clopen_disjoint_closure _ _
      (Q.isClopen_preimage {q'}) (Q.isClopen_preimage {q}) hdisj ⟨hq', hq⟩
  let a : ProDiscrete SigmaSpace :=
    ⟨fun Q => Classical.choose (hex_uniq Q), fun A B hAB => by
      have hA : x1 ∈ closure (Subtype.val '' (A.proj ⁻¹' {Classical.choose (hex_uniq A)})) :=
        (Classical.choose_spec (hex_uniq A)).1
      have hsub : Subtype.val '' (A.proj ⁻¹' {Classical.choose (hex_uniq A)}) ⊆
          Subtype.val '' (B.proj ⁻¹' {DiscreteQuotient.ofLE hAB (Classical.choose (hex_uniq A))}) := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨x, ?_, rfl⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
        rw [← hx, DiscreteQuotient.ofLE_proj]
      have hB : x1 ∈ closure (Subtype.val ''
          (B.proj ⁻¹' {DiscreteQuotient.ofLE hAB (Classical.choose (hex_uniq A))})) :=
        closure_mono hsub hA
      exact (Classical.choose_spec (hex_uniq B)).2 _ hB⟩
  intro hsurj
  obtain ⟨q, hq⟩ := hsurj a
  induction q using Quotient.ind with
  | _ x =>
    have hnot_univ : { r : ℝ | x.1 r = true } ≠ Set.univ := by
      intro hEq
      have hcount : (Set.univ : Set ℝ).Countable := hEq ▸ x.2
      exact Cardinal.not_countable_real hcount
    obtain ⟨r0, hr0⟩ : ∃ r0 : ℝ, x.1 r0 = false := by
      by_contra hno
      push Not at hno
      apply hnot_univ
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      cases h : x.1 r
      · exact (hno r h).elim
      · rfl
    let U : Set SigmaSpace := { y | y.1 r0 = false }
    have hUclopen : IsClopen U := by
      have hcont : Continuous (fun y : SigmaSpace => y.1 r0) :=
        (continuous_apply r0).comp continuous_subtype_val
      have hUeq : U = (fun y : SigmaSpace => y.1 r0) ⁻¹' {false} := rfl
      rw [hUeq]
      exact ⟨(isClosed_discrete {false}).preimage hcont, (isOpen_discrete {false}).preimage hcont⟩
    let Q0 : DiscreteQuotient SigmaSpace := clopenQuotient hUclopen
    have haQ0 : Q0.proj x = a.1 Q0 := congrFun (congrArg Subtype.val hq) Q0
    have hx1_cl : x1 ∈ closure (Subtype.val '' (Q0.proj ⁻¹' {Q0.proj x})) := by
      rw [haQ0]
      exact (Classical.choose_spec (hex_uniq Q0)).1
    let W : Set (ℝ → Bool) := (fun g : ℝ → Bool => g r0) ⁻¹' {true}
    have hWopen : IsOpen W := (isOpen_discrete {true}).preimage (continuous_apply r0)
    have hx1W : x1 ∈ W := rfl
    obtain ⟨g, hgW, ⟨y, hy, rfl⟩⟩ := mem_closure_iff.1 hx1_cl W hWopen hx1W
    have hrel : y ∈ U ↔ x ∈ U := Quotient.exact hy
    have hyU : y ∈ U := hrel.2 hr0
    have hy_false : y.1 r0 = false := hyU
    have hy_true : y.1 r0 = true := hgW
    rw [hy_false] at hy_true
    exact Bool.false_ne_true hy_true

end OMA.S_mo_442553

theorem OMA.solution : type_of% @OMA.S_mo_442553.main :=
  ⟨OMA.S_mo_442553.part1, OMA.S_mo_442553.part2⟩
