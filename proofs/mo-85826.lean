import OMAStatements.S_mo_85826
import Mathlib

namespace OMA.H85826

/-- The circulant bipartite graph: left vertex `i` is adjacent to right vertex `j`
iff `(j - i).val < k`. -/
def circ (n k : ℕ) : SimpleGraph (Sum (ZMod n) (ZMod n)) where
  Adj a b :=
    match a, b with
    | Sum.inl i, Sum.inr j => (j - i).val < k
    | Sum.inr j, Sum.inl i => (j - i).val < k
    | _, _ => False
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> simpa using h⟩
  loopless := ⟨by
    intro a h
    cases a <;> simp at h⟩

lemma card_lt (n : ℕ) [NeZero n] (k : ℕ) (hk : k ≤ n) :
    Nat.card {x : ZMod n | x.val < k} = k := by
  have h : {x : ZMod n | x.val < k}
      = (fun m : ℕ => (m : ZMod n)) '' (Finset.range k : Set ℕ) := by
    ext x
    constructor
    · intro hx
      refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
      simpa using hx
    · rintro ⟨m, hm, rfl⟩
      have hm' : m < k := by simpa using hm
      show (m : ZMod n).val < k
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hm' hk)]
      exact hm'
  rw [h, Nat.card_image_of_injOn, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_range]
  intro a ha b hb hab
  have ha' : a < k := by simpa using ha
  have hb' : b < k := by simpa using hb
  have := congrArg ZMod.val hab
  simp only at this
  rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le ha' hk),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le hb' hk)] at this

lemma degree_circ (n : ℕ) [NeZero n] (k : ℕ) (hk : k ≤ n) (v : Sum (ZMod n) (ZMod n)) :
    OMA.S_mo_85826.degreeOf (circ n k) v = k := by
  unfold OMA.S_mo_85826.degreeOf
  cases v with
  | inl i =>
    have h : (circ n k).neighborSet (Sum.inl i)
        = (fun x : ZMod n => (Sum.inr (i + x) : Sum (ZMod n) (ZMod n))) ''
          {x : ZMod n | x.val < k} := by
      ext b
      cases b with
      | inl j =>
        simp [SimpleGraph.neighborSet, circ]
      | inr j =>
        simp only [SimpleGraph.mem_neighborSet, circ, Set.mem_image, Set.mem_ofPred_eq,
          Sum.inr.injEq]
        constructor
        · intro hj
          exact ⟨j - i, hj, by ring⟩
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
    rw [h, Nat.card_image_of_injective, card_lt n k hk]
    intro x y hxy
    simpa using hxy
  | inr j =>
    have h : (circ n k).neighborSet (Sum.inr j)
        = (fun x : ZMod n => (Sum.inl (j - x) : Sum (ZMod n) (ZMod n))) ''
          {x : ZMod n | x.val < k} := by
      ext b
      cases b with
      | inr i =>
        simp [SimpleGraph.neighborSet, circ]
      | inl i =>
        simp only [SimpleGraph.mem_neighborSet, circ, Set.mem_image, Set.mem_ofPred_eq,
          Sum.inl.injEq]
        constructor
        · intro hj
          exact ⟨j - i, hj, by ring⟩
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
    rw [h, Nat.card_image_of_injective, card_lt n k hk]
    intro x y hxy
    simpa using hxy

end OMA.H85826

theorem OMA.solution : type_of% @OMA.S_mo_85826.main := by
  intro n _ p
  refine ⟨p.map (fun k : Fin (n + 1) => OMA.H85826.circ n k.val), ?_⟩
  intro v
  rw [PMF.map_comp]
  congr 1
  funext k
  exact OMA.H85826.degree_circ n k.val (Nat.lt_succ_iff.mp k.isLt) v
