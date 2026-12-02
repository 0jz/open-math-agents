import OMAStatements.S_mo_184400
import Mathlib

namespace OMA.S_mo_184400

open MeasureTheory MeasureTheory.Measure ContinuousMap

section Proof

private lemma star_mem_orbitOdd {G X : Type} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure G) {f : C(X, ℂ)} (hf : f ∈ OrbitOdd (X := X) μ) :
    star f ∈ OrbitOdd (X := X) μ := by
  intro x
  have h1 : (fun g : G => (star f) (g • x)) = fun g => starRingEnd ℂ (f (g • x)) := rfl
  rw [h1, integral_conj, hf x, map_zero]

private lemma diff_mem_orbitOdd {G X : Type} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure G) [IsFiniteMeasure μ] [IsMulRightInvariant μ]
    (h : C(X, ℂ)) (g0 : G) :
    (⟨fun x => h x - h (g0 • x),
      h.continuous.sub (h.continuous.comp (continuous_const.smul continuous_id))⟩ : C(X, ℂ)) ∈
      OrbitOdd (X := X) μ := by
  intro x
  have hint1 : Integrable (fun g : G => h (g • x)) μ :=
    (h.continuous.comp (continuous_id.smul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun g : G => h (g0 • (g • x))) μ :=
    (h.continuous.comp (continuous_const.smul (continuous_id.smul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ∫ g, (h (g • x) - h (g0 • (g • x))) ∂μ = 0
  rw [integral_sub hint1 hint2]
  have hinv : ∫ g, h (g0 • (g • x)) ∂μ = ∫ g, h (g • x) ∂μ := by
    have hcomm : (fun g : G => h (g0 • (g • x))) = fun g => h ((g * g0) • x) := by
      funext g; rw [smul_smul, mul_comm]
    rw [hcomm, integral_mul_right_eq_self (fun g : G => h (g • x)) g0]
  rw [hinv, sub_self]

private lemma exists_orbitOdd_sep {G X : Type} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure G) [IsFiniteMeasure μ] [IsMulRightInvariant μ]
    {x y : X} (hxy : x ≠ y) (hx_nfix : ¬ ∀ g : G, g • x = x) :
    ∃ f ∈ OrbitOdd (X := X) μ, f x ≠ f y := by
  push Not at hx_nfix
  obtain ⟨g0, hg0⟩ := hx_nfix
  by_cases hgy : g0 • y = x
  · -- {x} and {y, g0 • x} are disjoint closed sets in compact Hausdorff X
    have hdisj : Disjoint ({x} : Set X) {y, g0 • x} := by
      rw [Set.disjoint_singleton_left]
      simp [hxy, hg0.symm]
    have hc1 : IsClosed ({x} : Set X) := isClosed_singleton
    have hc2 : IsClosed ({y, g0 • x} : Set X) := isClosed_singleton.union isClosed_singleton
    obtain ⟨u, hu0, hu1, _⟩ := exists_continuous_zero_one_of_isClosed hc2 hc1 hdisj.symm
    let h : C(X, ℂ) := ⟨fun z => (u z : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
    let f : C(X, ℂ) := ⟨fun z => h z - h (g0 • z),
      h.continuous.sub (h.continuous.comp (continuous_const.smul continuous_id))⟩
    refine ⟨f, diff_mem_orbitOdd μ h g0, ?_⟩
    have hux : u x = 1 := hu1 (Set.mem_singleton x)
    have huy : u y = 0 := hu0 (Or.inl rfl)
    have hugx : u (g0 • x) = 0 := hu0 (Or.inr rfl)
    change (u x : ℂ) - (u (g0 • x) : ℂ) ≠ (u y : ℂ) - (u (g0 • y) : ℂ)
    rw [hgy, hux, huy, hugx]
    norm_num
  · -- {x} and {y, g0 • x, g0 • y} are disjoint closed sets
    have hdisj : Disjoint ({x} : Set X) ({y, g0 • x, g0 • y} : Set X) := by
      rw [Set.disjoint_singleton_left]
      simp [hxy, hg0.symm, Ne.symm hgy]
    have hc1 : IsClosed ({x} : Set X) := isClosed_singleton
    have hc2 : IsClosed ({y, g0 • x, g0 • y} : Set X) :=
      isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)
    obtain ⟨u, hu0, hu1, _⟩ := exists_continuous_zero_one_of_isClosed hc2 hc1 hdisj.symm
    let h : C(X, ℂ) := ⟨fun z => (u z : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
    let f : C(X, ℂ) := ⟨fun z => h z - h (g0 • z),
      h.continuous.sub (h.continuous.comp (continuous_const.smul continuous_id))⟩
    refine ⟨f, diff_mem_orbitOdd μ h g0, ?_⟩
    have hux : u x = 1 := hu1 (Set.mem_singleton x)
    have huy : u y = 0 := hu0 (Or.inl rfl)
    have hugx : u (g0 • x) = 0 := hu0 (Or.inr (Or.inl rfl))
    have hugy : u (g0 • y) = 0 := hu0 (Or.inr (Or.inr rfl))
    change (u x : ℂ) - (u (g0 • x) : ℂ) ≠ (u y : ℂ) - (u (g0 • y) : ℂ)
    rw [hux, huy, hugx, hugy]
    norm_num

private lemma exists_orbitOdd_ne_zero {G X : Type} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure G) [IsFiniteMeasure μ] [IsMulRightInvariant μ]
    {x : X} (hx_nfix : ¬ ∀ g : G, g • x = x) :
    ∃ f ∈ OrbitOdd (X := X) μ, f x ≠ 0 := by
  push Not at hx_nfix
  obtain ⟨g0, hg0⟩ := hx_nfix
  have hdisj : Disjoint ({g0 • x} : Set X) {x} := by
    rw [Set.disjoint_singleton]
    exact hg0
  obtain ⟨u, hu0, hu1, _⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdisj
  let h : C(X, ℂ) := ⟨fun z => (u z : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  let f : C(X, ℂ) := ⟨fun z => h z - h (g0 • z),
    h.continuous.sub (h.continuous.comp (continuous_const.smul continuous_id))⟩
  refine ⟨f, diff_mem_orbitOdd μ h g0, ?_⟩
  have hux : u x = 1 := hu1 rfl
  have hugx : u (g0 • x) = 0 := hu0 rfl
  change (u x : ℂ) - (u (g0 • x) : ℂ) ≠ 0
  rw [hux, hugx]
  norm_num

private lemma solution_aux :
    ∀ (G X : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MulAction G X] [ContinuousSMul G X] (μ : Measure G) [IsProbabilityMeasure μ]
      [IsMulRightInvariant μ],
      closure (NonUnitalAlgebra.adjoin ℂ (OrbitOdd (X := X) μ) : Set C(X, ℂ)) =
        {f : C(X, ℂ) | ∀ x, (∀ g : G, g • x = x) → f x = 0} := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ μ _ _
  let A : NonUnitalSubalgebra ℂ C(X, ℂ) := NonUnitalAlgebra.adjoin ℂ (OrbitOdd (X := X) μ)
  let Fix : Set X := {x : X | ∀ g : G, g • x = x}
  let I : Set C(X, ℂ) := {f : C(X, ℂ) | ∀ x ∈ Fix, f x = 0}
  -- First show closure A ⊆ I
  have hsub : closure (A : Set C(X, ℂ)) ⊆ I := by
    have hI_closed : IsClosed I := by
      have heq : I = ⋂ x ∈ Fix, {f : C(X, ℂ) | f x = 0} := by
        ext f; simp [I]
      rw [heq]
      exact isClosed_biInter fun x _ =>
        isClosed_eq ((ContinuousMap.evalCLM ℂ x).continuous) continuous_const
    let hI_subalg : NonUnitalSubalgebra ℂ C(X, ℂ) :=
      { carrier := I
        mul_mem' := fun {f g} hf hg x hx => by simp [hf x hx, hg x hx]
        add_mem' := fun {f g} hf hg x hx => by simp [hf x hx, hg x hx]
        zero_mem' := fun x _ => rfl
        smul_mem' := fun c {f} hf x hx => by simp [hf x hx] }
    have hA_le : A ≤ hI_subalg := by
      rw [NonUnitalAlgebra.adjoin_le_iff]
      intro f hf
      have hmem : ∀ x ∈ Fix, f x = 0 := by
        intro x hx
        have h0 := hf x
        have hconst : (fun g : G => f (g • x)) = fun _ => f x := funext fun g => by rw [hx g]
        rw [hconst, integral_const] at h0
        simpa using h0
      exact hmem
    exact closure_minimal (fun f hf => hA_le hf) hI_closed
  -- Show A is closed under star
  have hA_star : ∀ f ∈ A, star f ∈ A := by
    intro f hf
    let Astar : NonUnitalSubalgebra ℂ C(X, ℂ) :=
      { carrier := {g : C(X, ℂ) | star g ∈ A}
        mul_mem' := fun {g h} hg hh => by
          change star (g * h) ∈ A
          rw [star_mul]
          exact A.mul_mem hh hg
        add_mem' := fun {g h} hg hh => by
          change star (g + h) ∈ A
          rw [star_add]
          exact A.add_mem hg hh
        zero_mem' := by change star (0 : C(X, ℂ)) ∈ A; rw [star_zero]; exact A.zero_mem
        smul_mem' := fun c {g} hg => by
          change star (c • g) ∈ A
          rw [star_smul]
          exact A.smul_mem (star c) hg }
    have hle : A ≤ Astar := by
      rw [NonUnitalAlgebra.adjoin_le_iff]
      intro g hg
      exact NonUnitalAlgebra.subset_adjoin ℂ (star_mem_orbitOdd μ hg)
    exact hle hf
  -- Build unital StarSubalgebra B = ℂ • 1 + A
  let B : StarSubalgebra ℂ C(X, ℂ) :=
    { carrier := {f : C(X, ℂ) | ∃ (c : ℂ) (a : C(X, ℂ)), a ∈ A ∧ f = c • 1 + a}
      mul_mem' := by
        rintro _ _ ⟨c1, a1, ha1, rfl⟩ ⟨c2, a2, ha2, rfl⟩
        refine ⟨c1 * c2, c1 • a2 + c2 • a1 + a1 * a2,
          A.add_mem (A.add_mem (A.smul_mem c1 ha2) (A.smul_mem c2 ha1)) (A.mul_mem ha1 ha2), ?_⟩
        ext x; simp; ring
      add_mem' := by
        rintro _ _ ⟨c1, a1, ha1, rfl⟩ ⟨c2, a2, ha2, rfl⟩
        refine ⟨c1 + c2, a1 + a2, A.add_mem ha1 ha2, ?_⟩
        ext x; simp; ring
      algebraMap_mem' := fun c => ⟨c, 0, A.zero_mem, by ext x; simp⟩
      star_mem' := by
        rintro _ ⟨c, a, ha, rfl⟩
        refine ⟨star c, star a, hA_star a ha, ?_⟩
        ext x; simp }
  -- Use ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints OR quotient X/Fix!
  -- Actually: Stone-Weierstrass on C(X, ℂ) gives exact characterization of closure B:
  -- f ∈ closure B ↔ ∀ x y, (∀ b ∈ B, b x = b y) → f x = f y!
  -- Wait: let's prove f ∈ I → f ∈ closure B using StarSubalgebra.mem_closure or quotient!
  have hI_in_closureB : ∀ f ∈ I, f ∈ closure (B : Set C(X, ℂ)) := by
    intro f hf
    -- Define the equivalence relation collapsing Fix to a point
    let r : X → X → Prop := fun x y => x = y ∨ (x ∈ Fix ∧ y ∈ Fix)
    have hr : Equivalence r :=
      { refl := fun _ => Or.inl rfl
        symm := by rintro x y (rfl | ⟨hx, hy⟩); exact Or.inl rfl; exact Or.inr ⟨hy, hx⟩
        trans := by
          rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hy', hz⟩
          · exact Or.inr ⟨hx, hy⟩
          · exact Or.inr ⟨hx, hz⟩ }
    let s : Setoid X := ⟨r, hr⟩
    let Q := Quotient s
    have hFix_closed : IsClosed Fix := by
      have heq : Fix = ⋂ g : G, {x : X | g • x = x} := by ext x; simp [Fix]
      rw [heq]
      exact isClosed_iInter fun g => isClosed_eq (continuous_const.smul continuous_id) continuous_id
    -- Q is CompactSpace and T2Space!
    have : CompactSpace Q := Quotient.compactSpace
    have hQ_t2 : T2Space Q := by
      rw [t2Space_iff_disjoint_nhds]
      intro q1 q2 hqne
      obtain ⟨x1, rfl⟩ := Quotient.exists_rep q1
      obtain ⟨x2, rfl⟩ := Quotient.exists_rep q2
      have hxne : x1 ≠ x2 := fun h => hqne (by rw [h])
      have hnot_both : ¬ (x1 ∈ Fix ∧ x2 ∈ Fix) := fun h => hqne (Quotient.sound (Or.inr h))
      have hex_u : ∃ u : C(X, ℝ), (∀ a ∈ Fix, ∀ b ∈ Fix, u a = u b) ∧ u x1 ≠ u x2 := by
        by_cases hx1 : x1 ∈ Fix
        · have hx2 : x2 ∉ Fix := fun h => hnot_both ⟨hx1, h⟩
          have hdisj : Disjoint Fix {x2} := Set.disjoint_singleton_right.mpr hx2
          obtain ⟨u, hu0, hu1, _⟩ :=
            exists_continuous_zero_one_of_isClosed hFix_closed isClosed_singleton hdisj
          refine ⟨u, fun a ha b hb => by rw [hu0 ha, hu0 hb]; rfl, ?_⟩
          rw [hu0 hx1, hu1 rfl]; norm_num
        · by_cases hx2 : x2 ∈ Fix
          · have hdisj : Disjoint Fix {x1} := Set.disjoint_singleton_right.mpr hx1
            obtain ⟨u, hu0, hu1, _⟩ :=
              exists_continuous_zero_one_of_isClosed hFix_closed isClosed_singleton hdisj
            refine ⟨u, fun a ha b hb => by rw [hu0 ha, hu0 hb]; rfl, ?_⟩
            rw [hu0 hx2, hu1 rfl]; norm_num
          · have hdisj : Disjoint (Fix ∪ {x1}) {x2} := by
              rw [Set.disjoint_singleton_right]; simp [hx2, hxne.symm]
            obtain ⟨u, hu0, hu1, _⟩ :=
              exists_continuous_zero_one_of_isClosed (hFix_closed.union isClosed_singleton)
                isClosed_singleton hdisj
            refine ⟨u, fun a ha b hb => by rw [hu0 (Or.inl ha), hu0 (Or.inl hb)]; rfl, ?_⟩
            rw [hu0 (Or.inr rfl), hu1 rfl]; norm_num
      obtain ⟨u, hu_fix, hu_ne⟩ := hex_u
      let uQ : Q → ℝ := Quotient.lift u (by
        rintro a b (rfl | ⟨ha, hb⟩)
        · rfl
        · exact hu_fix a ha b hb)
      have huQ_cont : Continuous uQ := continuous_quot_lift _ u.continuous
      obtain ⟨U, V, hUo, hVo, h1U, h2V, hdisj⟩ := t2_separation hu_ne
      exact Filter.disjoint_iff.mpr
        ⟨uQ ⁻¹' U, (hUo.preimage huQ_cont).mem_nhds h1U,
         uQ ⁻¹' V, (hVo.preimage huQ_cont).mem_nhds h2V,
         Set.disjoint_left.mpr fun q hqU hqV => Set.disjoint_left.mp hdisj hqU hqV⟩
    -- Lift B and f to C(Q, ℂ)
    let liftMap : {g : C(X, ℂ) // ∀ a ∈ Fix, ∀ b ∈ Fix, g a = g b} → C(Q, ℂ) :=
      fun g => ⟨Quotient.lift g.1 (by rintro a b (rfl | ⟨ha, hb⟩); rfl; exact g.2 a ha b hb),
        continuous_quot_lift _ g.1.continuous⟩
    let pull : C(Q, ℂ) →⋆ₐ[ℂ] C(X, ℂ) :=
      ContinuousMap.compStarAlgHom' ℂ ℂ ⟨Quotient.mk s, continuous_quot_mk⟩
    let BQ : StarSubalgebra ℂ C(Q, ℂ) := B.comap pull
    have hBQ_sep : BQ.SeparatesPoints := by
      intro q1 q2 hqne
      obtain ⟨x1, rfl⟩ := Quotient.exists_rep q1
      obtain ⟨x2, rfl⟩ := Quotient.exists_rep q2
      have hxne : x1 ≠ x2 := fun h => hqne (by rw [h])
      have hnot_both : ¬ (x1 ∈ Fix ∧ x2 ∈ Fix) := fun h => hqne (Quotient.sound (Or.inr h))
      have hex : ∃ g ∈ OrbitOdd (X := X) μ, g x1 ≠ g x2 := by
        by_cases hx1 : x1 ∈ Fix
        · have hx2 : x2 ∉ Fix := fun h => hnot_both ⟨hx1, h⟩
          obtain ⟨g, hg, hne⟩ := exists_orbitOdd_sep μ hxne.symm hx2
          exact ⟨g, hg, hne.symm⟩
        · exact exists_orbitOdd_sep μ hxne hx1
      obtain ⟨g, hg, hne⟩ := hex
      have hg_fix : ∀ a ∈ Fix, g a = 0 := fun a ha =>
        hsub (subset_closure (NonUnitalAlgebra.subset_adjoin ℂ hg)) a ha
      let gQ : C(Q, ℂ) := liftMap ⟨g, fun a ha b hb => by rw [hg_fix a ha, hg_fix b hb]⟩
      have hgQ_mem : gQ ∈ BQ := by
        change pull gQ ∈ B
        have hpeq : pull gQ = g := by ext x; rfl
        rw [hpeq]
        exact ⟨0, g, NonUnitalAlgebra.subset_adjoin ℂ hg, by ext x; simp⟩
      exact ⟨gQ, ⟨gQ, hgQ_mem, rfl⟩, hne⟩
    have hdense : BQ.topologicalClosure = ⊤ :=
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints BQ hBQ_sep
    let fQ : C(Q, ℂ) := liftMap ⟨f, fun a ha b hb => by rw [hf a ha, hf b hb]⟩
    have hfQ_mem : fQ ∈ closure (BQ : Set C(Q, ℂ)) := by
      have : fQ ∈ (BQ.topologicalClosure : Set C(Q, ℂ)) := by rw [hdense]; trivial
      exact this
    rw [Metric.mem_closure_iff] at hfQ_mem ⊢
    intro ε hε
    obtain ⟨gQ, hgQ_mem, hdist⟩ := hfQ_mem ε hε
    refine ⟨pull gQ, hgQ_mem, ?_⟩
    have hnorm : dist f (pull gQ) ≤ dist fQ gQ := by
      rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro x
      change ‖fQ (Quotient.mk s x) - gQ (Quotient.mk s x)‖ ≤ ‖fQ - gQ‖
      exact ContinuousMap.norm_coe_le_norm (fQ - gQ) (Quotient.mk s x)
    linarith
  -- Now finish closure A = I
  apply Set.Subset.antisymm hsub
  intro f hf
  by_cases hFix_ne : Fix.Nonempty
  · obtain ⟨x0, hx0⟩ := hFix_ne
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hfB := hI_in_closureB f hf
    rw [Metric.mem_closure_iff] at hfB
    obtain ⟨_, ⟨c, a, ha, rfl⟩, hdist⟩ := hfB (ε / 2) (by positivity)
    have ha0 : a x0 = 0 := hsub (subset_closure ha) x0 hx0
    have hf0 : f x0 = 0 := hf x0 hx0
    have hc_lt : ‖c‖ < ε / 2 := by
      have h1 : ‖(f - (c • 1 + a)) x0‖ ≤ ‖f - (c • 1 + a)‖ :=
        ContinuousMap.norm_coe_le_norm _ x0
      have h2 : (f - (c • 1 + a)) x0 = -c := by simp [hf0, ha0]
      rw [h2, norm_neg] at h1
      rw [dist_eq_norm] at hdist
      linarith
    refine ⟨a, ha, ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have htri : ‖f - a‖ ≤ ‖f - (c • 1 + a)‖ + ‖c • (1 : C(X, ℂ))‖ := by
      have : f - a = (f - (c • 1 + a)) + c • (1 : C(X, ℂ)) := by ext x; simp; ring
      rw [this]
      exact norm_add_le _ _
    have hc1 : ‖c • (1 : C(X, ℂ))‖ ≤ ‖c‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg c)]
      intro x; simp
    linarith
  · -- Fix is empty: show 1 ∈ closure A, hence closure B ⊆ closure A!
    have h1_in_cl : (1 : C(X, ℂ)) ∈ closure (A : Set C(X, ℂ)) := by
      have hcov : ∀ x : X, ∃ g ∈ A, (0 : ℝ) < ((g x).re) ∧ ∀ y, (g y).im = 0 ∧ 0 ≤ (g y).re := by
        intro x
        have hx_nfix : ¬ ∀ g : G, g • x = x := fun h => hFix_ne ⟨x, h⟩
        obtain ⟨u, hu, hux⟩ := exists_orbitOdd_ne_zero μ hx_nfix
        let g : C(X, ℂ) := star u * u
        have hgA : g ∈ A := A.mul_mem (NonUnitalAlgebra.subset_adjoin ℂ (star_mem_orbitOdd μ hu))
          (NonUnitalAlgebra.subset_adjoin ℂ hu)
        refine ⟨g, hgA, ?_, fun y => ?_⟩
        · change 0 < (star (u x) * u x).re
          rw [Complex.star_def, Complex.conj_mul']
          exact_mod_cast sq_pos_of_pos (norm_pos_iff.mpr hux)
        · change (star (u y) * u y).im = 0 ∧ 0 ≤ (star (u y) * u y).re
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im,
            Complex.ofReal_re]
          exact ⟨rfl, sq_nonneg _⟩
      choose gx hgxA hgx_pos hgx_real using hcov
      let U : X → Set X := fun x => {y : X | 0 < (gx x y).re}
      have hU_open : ∀ x, IsOpen (U x) := fun x =>
        isOpen_lt continuous_const (Complex.continuous_re.comp (gx x).continuous)
      have hU_cov : Set.univ ⊆ ⋃ x : X, U x := fun x _ => Set.mem_iUnion.mpr ⟨x, hgx_pos x⟩
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
      let g : C(X, ℂ) := ∑ x ∈ s, gx x
      have hgA : g ∈ A := A.sum_mem fun x _ => hgxA x
      have hg_real : ∀ y : X, (g y).im = 0 ∧ 0 < (g y).re := by
        intro y
        have hmem : y ∈ ⋃ x ∈ s, U x := hs (Set.mem_univ y)
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨x0, hx0s, hx0y⟩ := hmem
        have him : (g y).im = 0 := by
          simp only [g, ContinuousMap.coe_sum, Finset.sum_apply, Complex.im_sum]
          exact Finset.sum_eq_zero fun x _ => (hgx_real x y).1
        have hre : 0 < (g y).re := by
          simp only [g, ContinuousMap.coe_sum, Finset.sum_apply, Complex.re_sum]
          exact Finset.sum_pos' (fun x _ => (hgx_real x y).2) ⟨x0, hx0s, hx0y⟩
        exact ⟨him, hre⟩
      -- Since X is compact and g.re > 0, m ≤ g.re ≤ M for some 0 < m ≤ M
      by_cases hX_empty : IsEmpty X
      · have h01 : (1 : C(X, ℂ)) = 0 := by ext x; exact hX_empty.elim x
        rw [h01]; exact subset_closure A.zero_mem
      · rw [not_isEmpty_iff] at hX_empty
        have hre_cont : Continuous (fun y : X => (g y).re) :=
          Complex.continuous_re.comp g.continuous
        obtain ⟨ymin, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hre_cont.continuousOn
        obtain ⟨ymax, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hre_cont.continuousOn
        set m : ℝ := (g ymin).re
        set M : ℝ := (g ymax).re
        have hm_pos : 0 < m := (hg_real ymin).2
        have hm_le : ∀ y : X, m ≤ (g y).re := fun y => hmin (Set.mem_univ y)
        have hM_ge : ∀ y : X, (g y).re ≤ M := fun y => hmax (Set.mem_univ y)
        have hM_pos : 0 < M := lt_of_lt_of_le hm_pos (hm_le ymax)
        -- Use geometric series! Let c = 1 / M, so 0 < c * g(y) ≤ 1, hence 0 ≤ 1 - c * g(y) ≤ 1 - m/M < 1!
        -- Then 1 - (1 - c * g)^n = c * g * (1 + (1 - c * g) + ... + (1 - c * g)^(n-1)) ∈ A!!
        -- AND ‖1 - (1 - (1 - c * g)^n)‖ = ‖(1 - c * g)^n‖ ≤ (1 - m / M)^n → 0!!
        let r : ℝ := 1 - m / M
        have hr_nonneg : 0 ≤ r := by
          have : m / M ≤ 1 := (div_le_one hM_pos).mpr (hm_le ymax)
          linarith
        have hr_lt : r < 1 := by
          have : 0 < m / M := div_pos hm_pos hM_pos
          linarith
        let h : C(X, ℂ) := ((M⁻¹ : ℝ) : ℂ) • g
        have hhA : h ∈ A := A.smul_mem _ hgA
        -- Define recursively a_0 = 0, a_{n+1} = h + a_n - h * a_n ∈ A; then 1 - a_n = (1 - h)^n!
        let a : ℕ → C(X, ℂ) := Nat.rec 0 (fun _ prev => h + prev - h * prev)
        have haA : ∀ n, a n ∈ A := by
          intro n; induction n with
          | zero => exact A.zero_mem
          | succ k ih => exact A.sub_mem (A.add_mem hhA ih) (A.mul_mem hhA ih)
        have ha_eq : ∀ n, 1 - a n = (1 - h) ^ n := by
          intro n; induction n with
          | zero => simp [a]
          | succ k ih =>
            change 1 - (h + a k - h * a k) = (1 - h) ^ (k + 1)
            rw [pow_succ, ← ih]
            ext x; simp; ring
        rw [Metric.mem_closure_iff]
        intro ε hε
        have htend : Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
        refine ⟨a N, haA N, ?_⟩
        rw [dist_eq_norm, ha_eq N]
        have hnorm_le : ‖(1 - h) ^ N‖ ≤ r ^ N := by
          rw [ContinuousMap.norm_le _ (pow_nonneg hr_nonneg N)]
          intro y
          have h1 : ((1 - h) ^ N) y = (1 - h y) ^ N := by simp
          rw [h1, norm_pow]
          have hhy : h y = (((M⁻¹ * (g y).re : ℝ) : ℂ)) := by
            apply Complex.ext
            · simp [h]
            · simp [h, (hg_real y).1]
          have hsub_y : 1 - h y = (((1 - M⁻¹ * (g y).re : ℝ) : ℂ)) := by
            rw [hhy]; push_cast; ring
          rw [hsub_y, Complex.norm_real, Real.norm_eq_abs]
          have hnonneg : 0 ≤ 1 - M⁻¹ * (g y).re := by
            have : M⁻¹ * (g y).re ≤ 1 := by
              rw [inv_mul_le_iff₀ hM_pos, mul_one]; exact hM_ge y
            linarith
          have hle_r : 1 - M⁻¹ * (g y).re ≤ r := by
            have : m / M ≤ M⁻¹ * (g y).re := by
              rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (hm_le y) (inv_nonneg.mpr hM_pos.le)
            linarith
          rw [abs_of_nonneg hnonneg]
          exact pow_le_pow_left₀ hnonneg hle_r N
        have hN_lt : r ^ N < ε := by
          have := hN N le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nonneg N)] at this
          exact this
        linarith
    -- Since 1 ∈ closure A and A is a subalgebra, B ⊆ closure A, so closure B ⊆ closure A!
    have hB_sub : (B : Set C(X, ℂ)) ⊆ closure (A : Set C(X, ℂ)) := by
      rintro _ ⟨c, a, ha, rfl⟩
      have h1 : c • (1 : C(X, ℂ)) ∈ closure (A : Set C(X, ℂ)) := by
        have hmem := image_closure_subset_closure_image (continuous_const_smul c)
          (Set.mem_image_of_mem _ h1_in_cl)
        have him : (fun x : C(X, ℂ) => c • x) '' (A : Set C(X, ℂ)) ⊆ (A : Set C(X, ℂ)) := by
          rintro _ ⟨y, hy, rfl⟩; exact A.smul_mem c hy
        exact closure_mono him hmem
      have hadd : (fun p : C(X, ℂ) × C(X, ℂ) => p.1 + p.2) ''
          (closure (A : Set C(X, ℂ)) ×ˢ closure (A : Set C(X, ℂ))) ⊆ closure (A : Set C(X, ℂ)) := by
        rw [← closure_prod_eq]
        refine (image_closure_subset_closure_image continuous_add).trans (closure_mono ?_)
        rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        exact A.add_mem hu hv
      exact hadd ⟨(c • 1, a), ⟨h1, subset_closure ha⟩, rfl⟩
    exact (closure_minimal hB_sub isClosed_closure) (hI_in_closureB f hf)

end Proof

end OMA.S_mo_184400

theorem OMA.solution : type_of% @OMA.S_mo_184400.main := OMA.S_mo_184400.solution_aux
