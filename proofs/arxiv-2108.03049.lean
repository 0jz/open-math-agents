import OMAStatements.S_arxiv_2108_03049
import Mathlib

namespace OMA.S_arxiv_2108_03049

open Module

lemma solution_aux : ∀ {F : Type*} [AddCommGroup F]
    (m : ℕ) (G : Submodule ℤ F) (_ : G ≠ ⊥) (_ : Basis (Fin m) ℤ F),
    ∃ (k : ℕ) (hkm : k ≤ m) (e : Basis (Fin m) ℤ F)
      (g : Basis (Fin k) ℤ G) (d : Fin k → ℕ),
      (∀ i, 0 < d i) ∧ ∀ i, (g i : F) = (d i : ℤ) • e (Fin.castLE hkm i) := by
  intro F _ m G _ b
  obtain ⟨k, o, hko, bTop, bG, a, hsnf⟩ :=
    Submodule.exists_smith_normal_form_of_le b G ⊤ le_top
  let eTop : Basis (Fin o) ℤ F := bTop.map Submodule.topEquiv
  have hom : o = m := by
    have hcard := Fintype.card_eq.mpr ⟨b.indexEquiv eTop⟩
    simpa [Fintype.card_fin] using hcard.symm
  have hkm : k ≤ m := hom ▸ hko
  let e : Basis (Fin m) ℤ F := eTop.reindex (finCongr hom)
  let sgn : Fin k → ℤˣ := fun i => if 0 ≤ a i then 1 else -1
  let g : Basis (Fin k) ℤ G := bG.unitsSMul sgn
  let d : Fin k → ℕ := fun i => (a i).natAbs
  refine ⟨k, hkm, e, g, d, ?_, ?_⟩
  · intro i
    have hne : a i ≠ 0 := by
      intro h0
      have hgi : (bG i : F) = 0 := by rw [hsnf i, h0, zero_smul]
      have hgi0 : bG i = 0 := Subtype.ext hgi
      exact bG.ne_zero i hgi0
    exact Int.natAbs_pos.mpr hne
  · intro i
    have hcast : e (Fin.castLE hkm i) = (bTop (Fin.castLE hko i) : F) := by
      simp only [e, eTop, Basis.reindex_apply, Basis.map_apply, Submodule.topEquiv_apply]
      congr 2
    rw [hcast]
    have hgi : (g i : F) = (sgn i : ℤ) • (bG i : F) := by
      dsimp only [g]
      rw [Basis.unitsSMul_apply, Units.smul_def, SetLike.val_smul]
    rw [hgi, hsnf i, smul_smul]
    congr 1
    simp only [d, sgn]
    split_ifs with hpos
    · simp only [Units.val_one, one_mul]
      exact (Int.natAbs_of_nonneg hpos).symm
    · simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
      have hneg : a i < 0 := not_le.mp hpos
      have : ((a i).natAbs : ℤ) = -a i := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      exact this.symm

end OMA.S_arxiv_2108_03049

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03049.main := OMA.S_arxiv_2108_03049.solution_aux
