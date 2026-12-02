import OMAStatements.S_mo_381631
import Mathlib

namespace OMA.S_mo_381631.Aux

def Ga0 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun u v : Fin 5 => (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 3))

def Gb0 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun u v : Fin 5 =>
    (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 0 ∧ v = 1))

def Gc0 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun u v : Fin 5 =>
    (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨
    (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 1))

instance : DecidableRel Ga0.Adj := by unfold Ga0; infer_instance
instance : DecidableRel Gb0.Adj := by unfold Gb0; infer_instance
instance : DecidableRel Gc0.Adj := by unfold Gc0; infer_instance

def a0 : Fin 5 → ℕ := ![0, 0, 1, 1, 2]
def b0 : Fin 5 → ℕ := ![2, 2, 0, 3, 1]

theorem ga : OMA.S_mo_381631.Graphical a0 := by
  refine ⟨Ga0, fun v => ⟨Finset.univ.filter (fun w => Ga0.Adj v w), by simp, ?_⟩⟩
  revert v; decide

theorem gb : OMA.S_mo_381631.Graphical b0 := by
  refine ⟨Gb0, fun v => ⟨Finset.univ.filter (fun w => Gb0.Adj v w), by simp, ?_⟩⟩
  revert v; decide

theorem gc : OMA.S_mo_381631.Graphical (a0 + b0) := by
  refine ⟨Gc0, fun v => ⟨Finset.univ.filter (fun w => Gc0.Adj v w), by simp, ?_⟩⟩
  revert v; decide

theorem no_pack (Ga Gb : SimpleGraph (Fin 5)) (hd : Disjoint Ga Gb)
    (ha : OMA.S_mo_381631.HasDegrees Ga a0) (hb : OMA.S_mo_381631.HasDegrees Gb b0) : False := by
  -- vertices 0 and 1 are isolated in Ga
  have iso : ∀ (G : SimpleGraph (Fin 5)) (d : Fin 5 → ℕ), OMA.S_mo_381631.HasDegrees G d →
      ∀ v, d v = 0 → ∀ w, ¬ G.Adj v w := by
    intro G d h v hv w hw
    obtain ⟨s, hs, hc⟩ := h v
    rw [hv, Finset.card_eq_zero] at hc
    have := (hs w).2 hw
    rw [hc] at this
    exact absurd this (Finset.notMem_empty _)
  have a0' := iso Ga a0 ha 0 (by decide)
  have a1' := iso Ga a0 ha 1 (by decide)
  have b2' := iso Gb b0 hb 2 (by decide)
  have h43 : Ga.Adj 4 3 := by
    obtain ⟨s, hs, hc⟩ := ha 4
    by_contra hn
    have hsub : s ⊆ {2} := by
      intro w hw
      have hadj := (hs w).1 hw
      fin_cases w
      · exact absurd hadj.symm (a0' _)
      · exact absurd hadj.symm (a1' _)
      · simp
      · exact absurd hadj hn
      · exact absurd hadj Ga.irrefl
    have := Finset.card_le_card hsub
    rw [hc] at this
    revert this; decide
  have h34 : Gb.Adj 3 4 := by
    obtain ⟨s, hs, hc⟩ := hb 3
    by_contra hn
    have hsub : s ⊆ {0, 1} := by
      intro w hw
      have hadj := (hs w).1 hw
      fin_cases w
      · simp
      · simp
      · exact absurd hadj.symm (b2' _)
      · exact absurd hadj Gb.irrefl
      · exact absurd hadj hn
    have := Finset.card_le_card hsub
    rw [hc] at this
    revert this; decide
  have h : (Ga ⊓ Gb).Adj 4 3 := ⟨h43, h34.symm⟩
  rw [disjoint_iff.mp hd] at h
  exact h

end OMA.S_mo_381631.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381631.main) := by
  intro h
  obtain ⟨Ga, Gb, hd, ha, hb⟩ := h 5 OMA.S_mo_381631.Aux.a0 OMA.S_mo_381631.Aux.b0
    OMA.S_mo_381631.Aux.ga OMA.S_mo_381631.Aux.gb OMA.S_mo_381631.Aux.gc
  exact OMA.S_mo_381631.Aux.no_pack Ga Gb hd ha hb
