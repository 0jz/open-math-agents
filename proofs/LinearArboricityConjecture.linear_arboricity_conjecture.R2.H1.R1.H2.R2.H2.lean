import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2

/-! Cutting a Hamilton cycle opens its cyclic ordering into a path. -/
-- Credit: @gearashi. The consecutive-rank lemmas are by @ordinarybob in the project's sibling reduction
-- LinearArboricityConjecture.linear_arboricity_conjecture.R2.H1.R1.H2.R1.
open SimpleGraph LinearArboricityConjecture

private theorem walk_preserves {Vertex : Type} {graph : SimpleGraph Vertex} (side : Vertex → Prop)
    (stable : ∀ left right, graph.Adj left right → side left → side right) {start finish : Vertex}
    (walk : graph.Walk start finish) : side start → side finish := by
  induction walk with
  | nil => exact id
  | cons adjacent rest induction => exact fun included => induction (stable _ _ adjacent included)

private theorem increasing_bridge {Vertex : Type} (graph : SimpleGraph Vertex) (rank : Vertex → ℕ)
    (injective : Function.Injective rank)
    (step : ∀ left right, graph.Adj left right → rank left + 1 = rank right ∨ rank right + 1 = rank left)
    {low high : Vertex} (next : rank low + 1 = rank high) : graph.IsBridge s(low, high) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨walk⟩
  have stable (left right : Vertex) (adjacent : (graph.deleteEdges {s(low, high)}).Adj left right)
      (inside : rank left ≤ rank low) : rank right ≤ rank low := by
    obtain ⟨original, retained⟩ := SimpleGraph.deleteEdges_adj.mp adjacent
    have close := step left right original
    by_contra outside
    have sameLeft : left = low := injective (by omega)
    have sameRight : right = high := injective (by omega)
    exact retained (by simp [sameLeft, sameRight])
  have impossible := walk_preserves (fun vertex => rank vertex ≤ rank low) stable walk le_rfl
  omega

private theorem linear_of_consecutive {Vertex : Type} (graph : SimpleGraph Vertex) (rank : Vertex → ℕ)
    (injective : Function.Injective rank)
    (step : ∀ left right, graph.Adj left right → rank left + 1 = rank right ∨ rank right + 1 = rank left) :
    IsLinearForest graph := by
  constructor
  · apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
    intro left right adjacent
    rcases step left right adjacent with forward | backward
    · exact increasing_bridge graph rank injective step forward
    · rw [Sym2.eq_swap]
      exact increasing_bridge graph rank injective step backward
  · intro vertex
    refine (Set.ncard_le_ncard_of_injOn (t := {rank vertex - 1, rank vertex + 1}) rank ?_ injective.injOn).trans ?_
    · intro other adjacent
      have order := step vertex other adjacent
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · simp

private theorem after_cut {n : ℕ} (a c : Fin (n+3)) (hne : a ≠ c) :
    (a-(c+1)).val + 1 = ((a+1)-(c+1)).val := by
  have shift : a+1-(c+1) = a-(c+1)+1 := by abel
  have nz : a-(c+1)+1 ≠ 0 := by rwa [show a-(c+1)+1 = a-c by abel, sub_ne_zero]
  have one : (1 : Fin (n+3)).val = 1 := by simp
  have bound := (a-(c+1)).isLt
  have nowrap : (a-(c+1)).val+1 < n+3 := by
    by_contra! large
    have eq : (a-(c+1)).val+1 = n+3 := by omega
    apply nz
    apply Fin.ext
    simp [Fin.val_add,eq]
  rw [shift,Fin.val_add,one,Nat.mod_eq_of_lt nowrap]

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2.H2 := by
  intro V _ n loc x
  let rank (v : V) := (loc v - (loc x+1)).val
  apply linear_of_consecutive _ rank
  · intro u v h
    exact loc.injective (sub_left_inj.mp (Fin.val_injective h))
  · intro u v h
    have adj := (cycleGraph_adj.mp h.1)
    have forward (p q : V) (ne : p ≠ q) (step : loc q = loc p + 1)
        (retain : ¬ (edge x (loc.symm (loc x+1))).Adj p q) : rank p + 1 = rank q := by
      have distinct : loc p ≠ loc x := by
        intro eq
        have px : p = x := loc.injective eq
        have qx : q = loc.symm (loc x+1) := loc.injective (by simpa [px] using step)
        exact retain ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨px,qx⟩,ne⟩)
      change (loc p - (loc x+1)).val+1 = (loc q - (loc x+1)).val
      rw [step]
      exact after_cut _ _ distinct
    rcases adj with back | front
    · exact Or.inr (forward v u h.ne.symm (sub_eq_iff_eq_add'.mp back) (fun e => h.2 e.symm))
    · exact Or.inl (forward u v h.ne (sub_eq_iff_eq_add'.mp front) h.2)
