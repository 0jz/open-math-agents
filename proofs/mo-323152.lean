import OMAStatements.S_mo_323152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323152.main := by
  intro X hX
  rintro ⟨f, E, hf, hadd, hdel, hE⟩
  obtain ⟨g, hg⟩ := hX 1
  have hcl : ∀ u v : OMA.S_mo_323152.C5, OMA.S_mo_323152.closed u →
      OMA.S_mo_323152.closed v → OMA.S_mo_323152.closed (u + v) := by
    intro u v hu hv x a b c d e
    have h1 := hu x a b c d e
    have h2 := hv x a b c d e
    simp only [Pi.add_apply]
    linear_combination h1 + h2
  have hf2 := hcl f f hf hf
  have hf4 := hcl _ _ hf2 hf2
  have key : (f + f) + (f + f) + ((f + f) + (f + f)) =
      OMA.S_mo_323152.delta (fun a b c d => ∑ x : OMA.S_mo_323152.G, f x a b c d) := by
    funext a b c d e
    have hs : ∑ x : OMA.S_mo_323152.G, (f a b c d e - f (x+a) b c d e + f x (a+b) c d e
        - f x a (b+c) d e + f x a b (c+d) e - f x a b c (d+e) + f x a b c d) = 0 :=
      Finset.sum_eq_zero (fun x _ => hf x a b c d e)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ] at hs
    have hshift : ∑ x : OMA.S_mo_323152.G, f (x + a) b c d e =
        ∑ x : OMA.S_mo_323152.G, f x b c d e :=
      Equiv.sum_comp (Equiv.addRight a) (fun x => f x b c d e)
    rw [hshift] at hs
    have hcard : Fintype.card OMA.S_mo_323152.G = 8 := ZMod.card 8
    rw [hcard] at hs
    simp only [nsmul_eq_mul] at hs
    push_cast at hs
    simp only [OMA.S_mo_323152.delta, Pi.add_apply]
    linear_combination hs
  have h8 : E g ((f + f) + (f + f) + ((f + f) + (f + f))) = 0 := by
    rw [key]; exact hdel g _
  rw [hadd g _ _ hf4 hf4, hadd g _ _ hf2 hf2, hadd g _ _ hf hf, hE g, hg] at h8
  revert h8
  decide
