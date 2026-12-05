import OMAStatements.S_mo_462388
import Mathlib

namespace OMA.H462388

open TopologicalSpace Filter Topology

/-- Finitely many binary sequences are told apart by a common finite prefix. -/
theorem exists_sep (F : Finset (ℕ → Bool)) :
    ∃ n : ℕ, ∀ x ∈ F, ∀ y ∈ F, (∀ k < n, x k = y k) → x = y := by
  classical
  have key : ∀ x y : ℕ → Bool, ∃ k, x ≠ y → x k ≠ y k := fun x y => by
    by_cases h : x = y
    · exact ⟨0, fun h' => (h' h).elim⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
      exact ⟨k, fun _ => hk⟩
  choose k hk using key
  refine ⟨(F ×ˢ F).sup (fun q : (ℕ → Bool) × (ℕ → Bool) => k q.1 q.2) + 1,
    fun x hx y hy h => ?_⟩
  by_contra hne
  exact hk x y hne (h _ (Nat.lt_succ_of_le
    (Finset.le_sup (f := fun q : (ℕ → Bool) × (ℕ → Bool) => k q.1 q.2)
      (Finset.mk_mem_product hx hy))))

/-- The functions on the Cantor set depending on finitely many coordinates form a countable
dense subset of the product. -/
theorem separable_aux (X : Type) [TopologicalSpace X] [Finite X] [Inhabited X] :
    SeparableSpace ((ℕ → Bool) → X) := by
  classical
  let f : (Σ n : ℕ, (Fin n → Bool) → X) → ((ℕ → Bool) → X) :=
    fun q x => q.2 (fun k => x k)
  refine ⟨⟨Set.range f, Set.countable_range f,
    dense_iff_inter_open.2 fun U hU ⟨g, hg⟩ => ?_⟩⟩
  obtain ⟨F, u, huo, huU⟩ := isOpen_pi_iff.1 hU g hg
  obtain ⟨n, hn⟩ := exists_sep F
  let h : (Fin n → Bool) → X := fun r =>
    if hr : ∃ x ∈ F, (fun k : Fin n => x k) = r then g hr.choose else default
  refine ⟨f ⟨n, h⟩, huU fun x hx => ?_, Set.mem_range_self _⟩
  have hr : ∃ y ∈ F, (fun k : Fin n => y k) = (fun k : Fin n => x k) := ⟨x, hx, rfl⟩
  have hx' : hr.choose = x := by
    refine hn _ hr.choose_spec.1 _ hx fun k hk => ?_
    exact congrFun hr.choose_spec.2 ⟨k, hk⟩
  have hfx : f ⟨n, h⟩ x = g x := by
    simp only [f, h]
    rw [dif_pos hr, hx']
  rw [hfx]
  exact (huo x hx).2

theorem uncountable_cantor : Uncountable (ℕ → Bool) := by
  rw [← not_countable_iff]
  intro h
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he (fun k => !(e k k))
  have := congrFun hn n
  simp at this

/-- An uncountable power of a discrete space with two points is not first countable. -/
theorem not_metrizable_aux (X : Type) [TopologicalSpace X] [DiscreteTopology X] (a b : X)
    (hab : a ≠ b) : ¬ MetrizableSpace ((ℕ → Bool) → X) := by
  classical
  intro hM
  haveI := uncountable_cantor
  have hcg : (𝓝 (fun _ : ℕ → Bool => a)).IsCountablyGenerated := inferInstance
  obtain ⟨s, hs⟩ := (𝓝 (fun _ : ℕ → Bool => a)).exists_antitone_basis
  have hmem : ∀ n, ∃ J : Set (ℕ → Bool), J.Finite ∧
      ∃ t : (ℕ → Bool) → Set X, (∀ i, t i ∈ 𝓝 a) ∧ J.pi t ⊆ s n := by
    intro n
    have h1 : s n ∈ 𝓝 (fun _ : ℕ → Bool => a) := hs.1.mem_of_mem (i := n) trivial
    rw [nhds_pi, Filter.mem_pi] at h1
    exact h1
  choose J hJf t ht hJt using hmem
  have hJc : (⋃ n, J n).Countable := Set.countable_iUnion fun n => (hJf n).countable
  obtain ⟨i, hi⟩ : ∃ i, i ∉ ⋃ n, J n := by
    by_contra hall
    push_neg at hall
    have hu : (Set.univ : Set (ℕ → Bool)).Countable := hJc.mono fun x _ => hall x
    exact Set.not_countable_univ hu
  have hV : {f : (ℕ → Bool) → X | f i = a} ∈ 𝓝 (fun _ : ℕ → Bool => a) := by
    have hc : Continuous (fun f : (ℕ → Bool) → X => f i) := continuous_apply i
    exact hc.continuousAt.preimage_mem_nhds ((isOpen_discrete ({a} : Set X)).mem_nhds rfl)
  obtain ⟨n, -, hn⟩ := hs.1.mem_iff.1 hV
  have he : Function.update (fun _ : ℕ → Bool => a) i b ∈ (J n).pi (t n) := by
    intro j hj
    have hji : j ≠ i := fun h => hi (Set.mem_iUnion.2 ⟨n, h ▸ hj⟩)
    rw [Function.update_of_ne hji]
    exact mem_of_mem_nhds (ht n j)
  have hfin := hn (hJt n he)
  simp only [Set.mem_setOf_eq, Function.update_self] at hfin
  exact hab hfin.symm

end OMA.H462388

theorem OMA.solution : type_of% @OMA.S_mo_462388.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  letI : TopologicalSpace (ZMod p) := ⊥
  haveI : DiscreteTopology (ZMod p) := ⟨rfl⟩
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact OMA.H462388.separable_aux (ZMod p)
  · exact OMA.H462388.not_metrizable_aux (ZMod p) 0 1 zero_ne_one
