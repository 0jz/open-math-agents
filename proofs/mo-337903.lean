import OMAStatements.S_mo_337903
import Mathlib

namespace OMA.W240

open CartanMatrix CartanMatrix.Relations

abbrev MM := Matrix (Fin 16) (Fin 16) (ZMod 2)

def mk (c : ℕ → ℕ → Bool) : MM := Matrix.of fun p q => if c p.val q.val then 1 else 0

def em : Fin 3 → MM := ![
  mk (fun p q => p % 4 == 2 && q + 1 == p),
  mk (fun p q => (q / 2) % 2 == 1 && p == q + 2),
  mk (fun p q => q % 4 == 0 && p == q + 3)]

def fm : Fin 3 → MM := ![
  mk (fun p q => q % 4 == 2 && q == p + 1),
  mk (fun p q => (q / 2) % 2 == 0 && (q / 4) % 2 == 1 && p + 2 == q),
  mk (fun p q => q % 4 == 3 && p + 3 == q)]

def hm : Fin 3 → MM := ![
  mk (fun p q => p == q && (p % 4 == 1 || p % 4 == 2)),
  mk (fun p q => p == q && (((p / 4) % 2 == 1 && (p / 2) % 2 == 0)
      || ((p / 4) % 2 == 0 && (p / 2) % 2 == 1))),
  mk (fun p q => p == q && (p % 4 == 0 || p % 4 == 3))]

instance instLR : LieRing MM := LieRing.ofAssociativeRing

def br (a b : MM) : MM := a * b - b * a

theorem br_eq (a b : MM) : ⁅a, b⁆ = br a b := Ring.lie_def a b

theorem R_HH : ∀ i j, br (hm i) (hm j) = 0 := by decide +kernel

theorem R_EF : ∀ i j, br (em i) (fm j) = if i = j then hm i else 0 := by decide +kernel

theorem R_HE : ∀ i j, br (hm i) (em j) = OMA.S_mo_337903.A3 i j • em j := by decide +kernel

theorem R_HF : ∀ i j, br (hm i) (fm j) = - (OMA.S_mo_337903.A3 i j • fm j) := by decide +kernel

theorem R_E0 : br (em 0) (em 2) = 0 ∧ br (em 2) (em 0) = 0 ∧
    br (fm 0) (fm 2) = 0 ∧ br (fm 2) (fm 0) = 0 := by decide +kernel

theorem R_E1 : ∀ i j, br (em i) (br (em i) (em j)) = 0 := by decide +kernel

theorem R_F1 : ∀ i j, br (fm i) (br (fm i) (fm j)) = 0 := by decide +kernel

theorem R_X : br (em 1) (br (em 0) (br (em 1) (em 2))) ≠ 0 := by decide +kernel

def gen : Generators (Fin 3) → MM
  | .H i => hm i
  | .E i => em i
  | .F i => fm i

noncomputable def Psi := FreeLieAlgebra.lift ℤ gen

theorem Psi_H (i : Fin 3) : Psi (FreeLieAlgebra.of ℤ (Generators.H i)) = hm i :=
  FreeLieAlgebra.lift_of_apply (R := ℤ) gen _
theorem Psi_E (i : Fin 3) : Psi (FreeLieAlgebra.of ℤ (Generators.E i)) = em i :=
  FreeLieAlgebra.lift_of_apply (R := ℤ) gen _
theorem Psi_F (i : Fin 3) : Psi (FreeLieAlgebra.of ℤ (Generators.F i)) = fm i :=
  FreeLieAlgebra.lift_of_apply (R := ℤ) gen _

theorem ker_le : toIdeal ℤ OMA.S_mo_337903.A3 ≤ Psi.ker := by
  unfold toIdeal
  rw [LieSubmodule.lieSpan_le]
  intro w hw
  simp only [toSet, Set.mem_union, Set.mem_range, Prod.exists] at hw
  show w ∈ Psi.ker
  rw [LieHom.mem_ker]
  rcases hw with (((((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) |
    ⟨i, j, rfl⟩)
  · simp only [HH, Function.uncurry, Function.comp, LieHom.map_lie, Psi_H, br_eq]
    exact R_HH i j
  · simp only [EF, Function.uncurry, Function.comp]
    split_ifs with hij
    · rw [map_sub, LieHom.map_lie, Psi_E, Psi_F, Psi_H, br_eq, R_EF, if_pos rfl, sub_self]
    · rw [LieHom.map_lie, Psi_E, Psi_F, br_eq, R_EF, if_neg hij]
  · simp only [HE, Function.uncurry, Function.comp]
    rw [map_sub, LieHom.map_lie, map_zsmul, Psi_E, Psi_H, br_eq, R_HE, sub_self]
  · simp only [HF, Function.uncurry, Function.comp]
    rw [map_add, LieHom.map_lie, map_zsmul, Psi_F, Psi_H, br_eq, R_HF, neg_add_cancel]
  · have h0 := R_E0
    have h1 := R_E1
    fin_cases i <;> fin_cases j <;>
      simp [adE, OMA.S_mo_337903.A3, Psi_E, br_eq, h0.1, h0.2.1] <;>
      exact h1 _ _
  · have h0 := R_E0
    have h1 := R_F1
    fin_cases i <;> fin_cases j <;>
      simp [adF, OMA.S_mo_337903.A3, Psi_F, br_eq, h0.2.2.1, h0.2.2.2] <;>
      exact h1 _ _

theorem two_tors {L : Type*} [LieRing L] (a b c : L) (h1 : ⁅b, ⁅b, a⁆⁆ = 0)
    (h2 : ⁅b, ⁅b, c⁆⁆ = 0) (h3 : ⁅a, c⁆ = 0) : ⁅b, ⁅a, ⁅b, c⁆⁆⁆ + ⁅b, ⁅a, ⁅b, c⁆⁆⁆ = 0 := by
  have e1 : ⁅b, ⁅a, ⁅b, c⁆⁆⁆ = ⁅⁅b, a⁆, ⁅b, c⁆⁆ := by
    rw [leibniz_lie b a ⁅b, c⁆, h2, lie_zero, add_zero]
  have e2 : ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ := by
    rw [leibniz_lie a b c, h3, lie_zero, add_zero]
  have e3 : ⁅b, ⁅a, b⁆⁆ = 0 := by
    rw [← lie_skew a b, lie_neg, h1, neg_zero]
  have e4 : ⁅b, ⁅a, ⁅b, c⁆⁆⁆ = ⁅⁅a, b⁆, ⁅b, c⁆⁆ := by
    rw [e2, leibniz_lie b ⁅a, b⁆ c, e3, zero_lie, zero_add]
  have e5 : ⁅⁅a, b⁆, ⁅b, c⁆⁆ = -⁅⁅b, a⁆, ⁅b, c⁆⁆ := by
    rw [← lie_skew a b, neg_lie]
  rw [e5, ← e1] at e4
  exact eq_neg_iff_add_eq_zero.mp e4

noncomputable def q (x : FreeLieAlgebra ℤ (Generators (Fin 3))) :
    Matrix.ToLieAlgebra ℤ OMA.S_mo_337903.A3 :=
  LieSubmodule.Quotient.mk x

theorem q_lie (x y : FreeLieAlgebra ℤ (Generators (Fin 3))) : q ⁅x, y⁆ = ⁅q x, q y⁆ :=
  LieSubmodule.Quotient.mk_bracket (toIdeal ℤ OMA.S_mo_337903.A3) x y

theorem q_zero (x : FreeLieAlgebra ℤ (Generators (Fin 3))) :
    q x = 0 ↔ x ∈ toIdeal ℤ OMA.S_mo_337903.A3 :=
  LieSubmodule.Quotient.mk_eq_zero'

theorem q_rel (x : FreeLieAlgebra ℤ (Generators (Fin 3)))
    (hx : x ∈ toSet ℤ OMA.S_mo_337903.A3) : q x = 0 :=
  (q_zero x).mpr (LieSubmodule.subset_lieSpan hx)

end OMA.W240

open CartanMatrix CartanMatrix.Relations in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337903.main) := by
  rintro ⟨φ⟩
  let E : Fin 3 → FreeLieAlgebra ℤ (Generators (Fin 3)) :=
    fun i => FreeLieAlgebra.of ℤ (Generators.E i)
  have r1 : OMA.W240.q ⁅E 1, ⁅E 1, E 0⁆⁆ = 0 := by
    apply OMA.W240.q_rel
    refine Or.inl (Or.inr ⟨(1, 0), ?_⟩)
    simp [adE, OMA.S_mo_337903.A3, E]
  have r2 : OMA.W240.q ⁅E 1, ⁅E 1, E 2⁆⁆ = 0 := by
    apply OMA.W240.q_rel
    refine Or.inl (Or.inr ⟨(1, 2), ?_⟩)
    simp [adE, OMA.S_mo_337903.A3, E]
  have r3 : OMA.W240.q ⁅E 0, E 2⁆ = 0 := by
    apply OMA.W240.q_rel
    refine Or.inl (Or.inr ⟨(0, 2), ?_⟩)
    simp [adE, OMA.S_mo_337903.A3, E]
  simp only [OMA.W240.q_lie] at r1 r2 r3
  have h2 := OMA.W240.two_tors _ _ _ r1 r2 r3
  simp only [← OMA.W240.q_lie] at h2
  have h3 : φ (OMA.W240.q ⁅E 1, ⁅E 0, ⁅E 1, E 2⁆⁆⁆) = 0 := by
    have h4 := congrArg φ h2
    rw [map_add, map_zero] at h4
    apply Subtype.ext
    ext i j
    have h5 := congrArg (fun m : LieAlgebra.SpecialLinear.sl (Fin 4) ℤ =>
      (m : Matrix (Fin 4) (Fin 4) ℤ) i j) h4
    simp at h5
    simpa using h5
  have h6 : OMA.W240.q ⁅E 1, ⁅E 0, ⁅E 1, E 2⁆⁆⁆ = 0 := by
    exact φ.injective (h3.trans (map_zero φ).symm)
  have h7 := OMA.W240.ker_le ((OMA.W240.q_zero _).mp h6)
  rw [LieHom.mem_ker] at h7
  simp only [LieHom.map_lie, E, OMA.W240.Psi_E, OMA.W240.br_eq] at h7
  exact OMA.W240.R_X h7
