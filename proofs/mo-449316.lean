import OMAStatements.S_mo_449316
import Mathlib

theorem OMA.W280.aux.{u} : ∀ {G : Type u} [Group G] (H : Subgroup G) (f : G → G),
    OMA.S_mo_449316.RightEquivariant H f ↔
      ∃ F : G → G, (∀ g h : G, h ∈ H → F (g * h) = F g) ∧ ∀ g : G, f g = F g * g := by
  intro G _ H f
  constructor
  · intro hf
    refine ⟨fun g => f g * g⁻¹, ?_, ?_⟩
    · intro g h hh
      simp only [hf g h hh, mul_inv_rev]
      group
    · intro g
      simp
  · rintro ⟨F, hF, hf⟩ g h hh
    rw [hf, hf, hF g h hh, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_449316.main := OMA.W280.aux
