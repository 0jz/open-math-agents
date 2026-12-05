import OMAStatements.S_mo_77617
import Mathlib

open FirstOrder FirstOrder.Language

namespace Aux77617

def phi : OMA.S_mo_77617.L.Sentence :=
  BoundedFormula.ex (BoundedFormula.all (BoundedFormula.ex
    (Relations.boundedFormula₂ (L := OMA.S_mo_77617.L) (α := Empty) (n := 3)
      OMA.S_mo_77617.Rel.mem (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2)))))

lemma holds_iff (a : Ordinal) (R : Set Ordinal) :
    OMA.S_mo_77617.Holds phi a R ↔
      ∃ x : Set.Iio a, ∀ y : Set.Iio a, ∃ z : Set.Iio a, y < z := by
  unfold OMA.S_mo_77617.Holds phi
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_rel₂]
  exact Iff.rfl

end Aux77617

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77617.main) := by
  intro h
  have hw : OMA.S_mo_77617.Weak Cardinal.aleph0 :=
    (h Cardinal.aleph0).mpr Cardinal.isRegular_aleph0
  have hw' := hw Aux77617.phi ∅ (Set.empty_subset _)
  rw [Cardinal.ord_aleph0] at hw'
  have h1 : OMA.S_mo_77617.Holds Aux77617.phi Ordinal.omega0 ∅ := by
    rw [Aux77617.holds_iff]
    refine ⟨⟨0, Ordinal.omega0_pos⟩, fun y => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp y.2
    refine ⟨⟨((n + 1 : ℕ) : Ordinal), Ordinal.natCast_lt_omega0 _⟩, ?_⟩
    show y.1 < ((n + 1 : ℕ) : Ordinal)
    rw [hn]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨a, ha, h2⟩ := hw' h1
  rw [Aux77617.holds_iff] at h2
  obtain ⟨x, hx⟩ := h2
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
  cases n with
  | zero =>
    have hx0 : x.1 < ((0 : ℕ) : Ordinal) := x.2
    simp at hx0
  | succ m =>
    obtain ⟨z, hz⟩ := hx ⟨(m : Ordinal), Set.mem_Iio.mpr (by exact_mod_cast Nat.lt_succ_self m)⟩
    have hz1 : (m : Ordinal) < z.1 := hz
    have hz2 : z.1 < ((m + 1 : ℕ) : Ordinal) := z.2
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (hz2.trans (Ordinal.natCast_lt_omega0 _))
    rw [hk] at hz1 hz2
    have h3 : m < k := by exact_mod_cast hz1
    have h4 : k < m + 1 := by exact_mod_cast hz2
    omega
