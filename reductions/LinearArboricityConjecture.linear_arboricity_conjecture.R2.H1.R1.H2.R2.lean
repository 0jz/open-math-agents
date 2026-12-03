import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1

/-! A rainbow linear forest cuts one edge in each spanning cycle. -/
-- Credit: @gearashi

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2

open SimpleGraph LinearArboricityConjecture Finset
open OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2
open scoped Classical

private theorem low_successor {V : Type} [Fintype V] (d : V → ℕ) (next : Equiv.Perm V)
    (small : ∑ x, d x < Fintype.card V) : ∃ x, d x = 0 ∧ d (next x) ≤ 1 := by
  classical
  by_contra! bad
  let z : V → ℕ := fun x => if d x = 0 then 1 else 0
  have localBound (x : V) : 1 + z (next.symm x) ≤ d x + z x := by
    by_cases hp : d (next.symm x) = 0
    · have h := bad (next.symm x) hp
      simp only [Equiv.apply_symm_apply] at h
      simp [z, hp, show d x ≠ 0 by omega]
      omega
    · by_cases h : d x = 0
      · simp [z, hp, h]
      · simp [z, hp, h]
        omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => localBound x)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at total
  have same : ∑ x, z (next.symm x) = ∑ x, z x := next.symm.sum_comp z
  omega

private theorem add_at_leaf {V : Type} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    {x y : V} (ne : x ≠ y) (hx : F.degree x = 0) (hy : F.degree y ≤ 1)
    (forest : IsLinearForest F) : IsLinearForest (F ⊔ edge x y) := by
  classical
  have empty : F.neighborSet x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv => by
    have pos := F.degree_pos_iff_exists_adj x |>.mpr ⟨v, hv⟩
    omega
  refine ⟨forest.1.sup_edge_of_not_reachable (not_reachable_of_neighborSet_left_eq_empty ne empty), ?_⟩
  intro v
  by_cases xv : v = x
  · subst v
    have h : (F ⊔ edge x y).neighborSet x ⊆ {y} := by
      intro w hw
      rcases hw with hf | he
      · exact (show False by have : w ∈ F.neighborSet x := hf; rw [empty] at this; exact this).elim
      · rcases ((edge_adj _ _ _ _).mp he).1 with h | h <;> grind
    exact (Set.ncard_le_ncard h).trans (by simp)
  by_cases yv : v = y
  · subst v
    have h : (F ⊔ edge x y).neighborSet y ⊆ insert x (F.neighborSet y) := by
      intro w hw
      rcases hw with hf | he
      · exact Or.inr hf
      · rcases ((edge_adj _ _ _ _).mp he).1 with h | h <;> grind
    refine (Set.ncard_le_ncard h).trans ((Set.ncard_insert_le _ _).trans ?_)
    rw [ncard_eq_degree]
    omega
  · have h : (F ⊔ edge x y).neighborSet v ⊆ F.neighborSet v := by
      intro w hw
      rcases hw with hf | he
      · exact hf
      · rcases ((edge_adj _ _ _ _).mp he).1 with h | h <;> grind
    exact (Set.ncard_le_ncard h).trans (forest.2 v)

-- From each of m spanning permutations choose one edge, keeping their union linear.
private theorem rainbow {V : Type} [Fintype V] (m : ℕ) (hcard : 2*m ≤ Fintype.card V)
    (sig : Fin m → Equiv.Perm V) (free : ∀ i x, sig i x ≠ x) :
    ∃ (pick : Fin m → V) (F : SimpleGraph V),
      IsLinearForest F ∧ F.edgeSet.ncard = m ∧
      ∀ u v, F.Adj u v ↔ ∃ i, (edge (pick i) (sig i (pick i))).Adj u v := by
  classical
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ⊥, isLinearForest_bot, by simp, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨pick, F, hF, size, cover⟩ := ih (by omega) (fun i => sig i.succ) (fun i => free i.succ)
    let : DecidableRel F.Adj := Classical.decRel _
    have card : F.edgeFinset.card = m := by simpa only [← Set.ncard_coe_finset, coe_edgeFinset] using size
    have sumSmall : ∑ x, F.degree x < Fintype.card V := by rw [F.sum_degrees_eq_twice_card_edges, card]; omega
    obtain ⟨x, hx, hy⟩ := low_successor (fun v => F.degree v) (sig 0) sumSmall
    let y := sig 0 x
    have ne : x ≠ y := (free 0 x).symm
    have na : ¬ F.Adj x y := by
      intro adj
      have := (F.degree_pos_iff_exists_adj x).mpr ⟨y,adj⟩
      omega
    refine ⟨Fin.cons x pick, F ⊔ edge x y, add_at_leaf F ne hx hy hF, ?_, ?_⟩
    · rw [← coe_edgeFinset, Set.ncard_coe_finset, F.card_edgeFinset_sup_edge na ne, card]
    · intro u v
      simp only [sup_adj, cover, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact or_comm

private theorem assemble {V : Type} [Fintype V] {k : ℕ} (G F : SimpleGraph V)
    (C cut : Fin k → SimpleGraph V) (hF : IsLinearForest F)
    (sub : ∀ i, C i ≤ G) (parts : ∀ u v, G.Adj u v ↔ ∃! i, (C i).Adj u v)
    (cutSub : ∀ i, cut i ≤ C i) (cover : ∀ u v, F.Adj u v ↔ ∃ i, (cut i).Adj u v)
    (paths : ∀ i, IsLinearForest (C i \ cut i)) : HasLinearForestDecomposition G (k+1) := by
  classical
  have subF : F ≤ G := by
    intro u v h
    obtain ⟨i,e⟩ := (cover u v).mp h
    exact sub i (cutSub i e)
  let D : Fin (k+1) → SimpleGraph V := Fin.cons F (fun i => C i \ F)
  refine ⟨D, ?_, ?_⟩
  · refine Fin.cases ⟨hF,subF⟩ ?_
    intro i
    change IsLinearForest (C i \ F) ∧ C i \ F ≤ G
    have hle : C i \ F ≤ C i \ cut i := by
      intro u v h
      exact ⟨h.1, fun e => h.2 ((cover u v).mpr ⟨i,e⟩)⟩
    exact ⟨⟨(paths i).1.anti hle, fun v =>
      (Set.ncard_le_ncard (show (C i \ F).neighborSet v ⊆ (C i \ cut i).neighborSet v from fun _ h => hle h)).trans
        ((paths i).2 v)⟩, fun _ _ h => sub i h.1⟩
  · intro u v
    constructor
    · intro h
      by_cases e : F.Adj u v
      · refine ⟨0,e,?_⟩
        refine Fin.cases (fun _ => rfl) ?_
        exact fun i hi => ((show (C i \ F).Adj u v from hi).2 e).elim
      · obtain ⟨i,hi,uniq⟩ := (parts u v).mp h
        refine ⟨i.succ, show (C i \ F).Adj u v from ⟨hi,e⟩, ?_⟩
        refine Fin.cases (fun h0 => (e h0).elim) ?_
        exact fun j hj => congrArg Fin.succ (uniq j (show (C j \ F).Adj u v from hj).1)
    · rintro ⟨i,hi,-⟩
      revert hi
      refine Fin.cases (fun e => subF e) ?_ i
      exact fun j hj => sub j (show (C j \ F).Adj u v from hj).1

/-- The even regular graphs that admit no edge partition into spanning cycles. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), k ≠ 1 →
    (∀ v, G.degree v = 2*k) →
    (¬ ∃ (n : ℕ) (loc : Fin k → V ≃ Fin (n+3)),
      let C := fun i => (cycleGraph (n+3)).comap (loc i)
      (∀ i, C i ≤ G) ∧ ∀ u v, G.Adj u v ↔ ∃! i, (C i).Adj u v) →
    HasLinearForestDecomposition G (k+1)

/-- Cutting a spanning cycle at any specified edge leaves a linear forest. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (n : ℕ) (loc : V ≃ Fin (n+3)) (x : V),
    IsLinearForest ((cycleGraph (n+3)).comap loc \ edge x (loc.symm (loc x+1)))

theorem main : H1 → H2 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1.H2 := by
  classical
  intro rem cut V _ G _ k hk reg
  by_cases decomp : ∃ (n : ℕ) (loc : Fin k → V ≃ Fin (n+3)),
      let C := fun i => (cycleGraph (n+3)).comap (loc i)
      (∀ i, C i ≤ G) ∧ ∀ u v, G.Adj u v ↔ ∃! i, (C i).Adj u v
  · obtain ⟨n,loc,sub,parts⟩ := decomp
    let sig (i : Fin k) := (loc i).trans ((Equiv.addRight (1 : Fin (n+3))).trans (loc i).symm)
    have next (i : Fin k) (v : V) : loc i (sig i v) = loc i v + 1 := by simp [sig]
    have free (i : Fin k) (v : V) : sig i v ≠ v := by
      intro h
      have eq := next i v
      rw [h] at eq
      have : (1 : Fin (n+3)) = 0 := by simpa using (add_left_cancel (a := loc i v) (show loc i v + 1 = loc i v + 0 by simpa using eq.symm))
      exact one_ne_zero this
    have card : 2*k ≤ Fintype.card V := by
      by_cases hV : Nonempty V
      · obtain ⟨v⟩ := hV
        simpa [reg v] using (G.degree_lt_card_verts v).le
      · by_cases h : k = 0
        · simp [h]
        · have i : Fin k := ⟨0,by omega⟩
          exact (hV ⟨(loc i).symm 0⟩).elim
    obtain ⟨pick,F,hF,_,cover⟩ := rainbow k card sig free
    refine assemble G F (fun i => (cycleGraph (n+3)).comap (loc i))
      (fun i => edge (pick i) (sig i (pick i))) hF sub parts ?_ cover ?_
    · intro i
      apply (edge_le_iff _).mpr
      right
      change (cycleGraph (n+3)).Adj (loc i (pick i)) (loc i (sig i (pick i)))
      rw [next,cycleGraph_adj]
      exact Or.inr (by simp)
    · intro i
      exact cut V n (loc i) (pick i)
  · exact rem V G k hk reg decomp

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2
