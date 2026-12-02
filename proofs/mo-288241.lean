import OMAStatements.S_mo_288241
import Mathlib

namespace OMA.D288241

/-- The path 0-1-2-3. -/
def GX : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b : Fin 4 => a.val + 1 = b.val)

/-- The 5-cycle. -/
def GY : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun a b : Fin 5 => (a.val + 1) % 5 = b.val)

instance : DecidableRel GX.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)))

instance : DecidableRel GY.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val)))

def t1 : Fin 4 ≃ Fin 4 where
  toFun := ![2, 0, 3, 1]
  invFun := ![1, 3, 0, 2]
  left_inv := by decide
  right_inv := by decide

def t2 : Fin 5 ≃ Fin 5 where
  toFun := ![0, 2, 4, 1, 3]
  invFun := ![0, 3, 1, 4, 2]
  left_inv := by decide
  right_inv := by decide

lemma mp_adj (p q : Fin 4 × Fin 5) :
    (OMA.S_mo_288241.modularProduct GX GY).Adj p q ↔
      p ≠ q ∧ (((GX.Adj p.1 q.1 ∧ GY.Adj p.2 q.2) ∨ (GXᶜ.Adj p.1 q.1 ∧ GYᶜ.Adj p.2 q.2)) ∨
        ((GX.Adj q.1 p.1 ∧ GY.Adj q.2 p.2) ∨ (GXᶜ.Adj q.1 p.1 ∧ GYᶜ.Adj q.2 p.2))) := by
  simp only [OMA.S_mo_288241.modularProduct, SimpleGraph.fromRel_adj]

def phi : OMA.S_mo_288241.modularProduct GX GY ≃g OMA.S_mo_288241.modularProduct GX GY where
  toEquiv := Equiv.prodCongr t1 t2
  map_rel_iff' := by
    intro p q
    rw [mp_adj, mp_adj]
    revert p q
    decide

lemma conn_of {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (h : ∀ w : Fin (n + 1), G.Reachable 0 w) : G.Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable G).2 ⟨0, h⟩

end OMA.D288241

open OMA.D288241 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288241.main) := by
  intro H
  have aX : ∀ a b : Fin 4, GX.Adj a b → GX.Reachable a b := fun _ _ h => h.reachable
  have aY : ∀ a b : Fin 5, GY.Adj a b → GY.Reachable a b := fun _ _ h => h.reachable
  have aXc : ∀ a b : Fin 4, GXᶜ.Adj a b → GXᶜ.Reachable a b := fun _ _ h => h.reachable
  have aYc : ∀ a b : Fin 5, GYᶜ.Adj a b → GYᶜ.Reachable a b := fun _ _ h => h.reachable
  have cX : GX.Connected := conn_of (n := 3) GX (by
    have r1 := aX 0 1 (by decide)
    have r2 := r1.trans (aX 1 2 (by decide))
    have r3 := r2.trans (aX 2 3 (by decide))
    intro w; fin_cases w
    exacts [SimpleGraph.Reachable.refl _, r1, r2, r3])
  have cXc : GXᶜ.Connected := conn_of (n := 3) GXᶜ (by
    -- 0 - 2, 0 - 3, 3 - 1
    have r2 := aXc 0 2 (by decide)
    have r3 := aXc 0 3 (by decide)
    have r1 := r3.trans (aXc 3 1 (by decide))
    intro w; fin_cases w
    exacts [SimpleGraph.Reachable.refl _, r1, r2, r3])
  have cY : GY.Connected := conn_of (n := 4) GY (by
    have r1 := aY 0 1 (by decide)
    have r2 := r1.trans (aY 1 2 (by decide))
    have r3 := r2.trans (aY 2 3 (by decide))
    have r4 := r3.trans (aY 3 4 (by decide))
    intro w; fin_cases w
    exacts [SimpleGraph.Reachable.refl _, r1, r2, r3, r4])
  have cYc : GYᶜ.Connected := conn_of (n := 4) GYᶜ (by
    -- 0 - 2 - 4 - 1 - 3
    have r2 := aYc 0 2 (by decide)
    have r4 := r2.trans (aYc 2 4 (by decide))
    have r1 := r4.trans (aYc 4 1 (by decide))
    have r3 := r1.trans (aYc 1 3 (by decide))
    intro w; fin_cases w
    exacts [SimpleGraph.Reachable.refl _, r1, r2, r3, r4])
  have e1 : IsEmpty (GX ≃g GY) := ⟨fun e => by
    have := Fintype.card_congr e.toEquiv
    simp at this⟩
  have e2 : IsEmpty (GX ≃g GYᶜ) := ⟨fun e => by
    have := Fintype.card_congr e.toEquiv
    simp at this⟩
  obtain ⟨s1, s2, hs⟩ := H 4 5 GX GY cX cY cXc cYc e1 e2 phi
  have h0 : s1 0 = 2 := (congrArg Prod.fst (hs 0 0)).symm
  have h1 : s1 1 = 0 := (congrArg Prod.fst (hs 1 0)).symm
  have hadj : GX.Adj 0 1 := by decide
  rw [← s1.map_adj_iff, h0, h1] at hadj
  exact absurd hadj (by decide)
