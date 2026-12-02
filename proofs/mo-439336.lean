import OMAStatements.S_mo_439336
import Mathlib

namespace OMA.W297_439336

theorem finHom {W V : Type} [Finite W] [Finite V] (F : SimpleGraph W) (G : SimpleGraph V) :
    Finite (F →g G) :=
  Finite.of_injective (fun φ : F →g G => (φ : W → V)) (fun _ _ h => RelHom.ext (congrFun h))

end OMA.W297_439336

theorem OMA.solution : type_of% @OMA.S_mo_439336.main := by
  intro V V' _ _ G H
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩ W _ F
    have := OMA.W297_439336.finHom F H
    apply Nat.card_le_card_of_injective (fun φ : F →g G => f.comp φ)
    intro φ ψ h
    apply RelHom.ext
    intro x
    apply hf
    have := congrArg (fun χ : F →g H => χ x) h
    simpa using this
  · intro h
    have h1 := h V G
    have := OMA.W297_439336.finHom G G
    have : Nonempty (G →g G) := ⟨SimpleGraph.Hom.id⟩
    have hpos : 0 < Nat.card (G →g G) := Nat.card_pos
    exact (Nat.card_pos_iff.mp (lt_of_lt_of_le hpos h1)).1
  · refine ⟨⊥, ⊥, ⟨⟨fun _ => 0, by simp⟩⟩, ?_⟩
    intro h
    have h1 := h (Fin 1) (⊥ : SimpleGraph (Fin 1))
    have := OMA.W297_439336.finHom (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 1))
    have := OMA.W297_439336.finHom (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 2))
    have h2 : 2 ≤ Nat.card ((⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 2))) := by
      have := Nat.card_le_card_of_injective
        (fun i : Fin 2 => (⟨fun _ => i, by simp⟩ : (⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 2))))
        (by
          intro i j hij
          have := congrArg (fun χ : (⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 2)) => χ 0) hij
          simpa using this)
      simpa using this
    have h3 : Nat.card ((⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 1))) ≤ 1 := by
      apply Finite.card_le_one_iff_subsingleton.mpr
      constructor
      intro a b
      apply RelHom.ext
      intro x
      exact Subsingleton.elim _ _
    omega
