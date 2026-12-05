import OMAStatements.S_arxiv_2307_00416
import Mathlib

lemma OMA.thick_spec {S : Type*} [CommRing S] [IsNoetherianRing S] (J : Ideal S) :
    J.radical ^ OMA.S_arxiv_2307_00416.thickness J ≤ J := by
  classical
  unfold OMA.S_arxiv_2307_00416.thickness
  exact Nat.find_spec (J.exists_radical_pow_le_of_fg J.radical.fg_of_isNoetherianRing)

lemma OMA.thick_min {S : Type*} [CommRing S] [IsNoetherianRing S] (J : Ideal S) (k : ℕ)
    (h : J.radical ^ k ≤ J) : OMA.S_arxiv_2307_00416.thickness J ≤ k := by
  classical
  unfold OMA.S_arxiv_2307_00416.thickness
  exact Nat.find_min' _ h

open OMA.S_arxiv_2307_00416 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416.main := by
  intro R _ _ I
  have hle : ∀ P : {P : Ideal R // P.IsMaximal}, localThickness I P ≤ thickness I := by
    intro P
    letI : P.val.IsPrime := P.property.isPrime
    unfold localThickness
    apply OMA.thick_min
    rw [← IsLocalization.map_radical P.val.primeCompl (Localization.AtPrime P.val) I,
      ← Ideal.map_pow]
    exact Ideal.map_mono (OMA.thick_spec I)
  apply le_antisymm
  · apply OMA.thick_min
    apply Ideal.le_of_localization_maximal
    intro P hP
    have h1 := le_ciSup (f := fun P => localThickness I P)
      ⟨thickness I, by rintro _ ⟨P, rfl⟩; exact hle P⟩ ⟨P, hP⟩
    have h2 := OMA.thick_spec (I.map (algebraMap R (Localization.AtPrime P)))
    rw [Ideal.map_pow, IsLocalization.map_radical P.primeCompl (Localization.AtPrime P) I]
    exact (Ideal.pow_le_pow_right h1).trans h2
  · exact ciSup_le' hle
