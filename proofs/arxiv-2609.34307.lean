import OMAStatements.S_arxiv_2609_34307
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34307.main := by
  intro G V _ _ _ _ _ H χ hfin hper
  obtain ⟨s, h0, h1⟩ := isFiniteLength_iff_exists_compositionSeries.1 hfin
  obtain ⟨f, hf0, hfeq⟩ := hper
  refine ⟨s, h0, h1, ?_⟩
  have hex : ∃ i : Fin s.length, (∀ v ∈ s i.castSucc, f v = 0) ∧
      ¬ (∀ v ∈ s i.succ, f v = 0) := by
    by_contra hcon
    push_neg at hcon
    have hall : ∀ j : Fin (s.length + 1), ∀ v ∈ s j, f v = 0 := by
      intro j
      induction j using Fin.induction with
      | zero =>
        intro v hv
        have hbot : s 0 = ⊥ := h0
        rw [hbot, Submodule.mem_bot] at hv
        rw [hv, map_zero]
      | succ i ih => exact hcon i ih
    apply hf0
    refine LinearMap.ext fun v => ?_
    have htop : s (Fin.last _) = ⊤ := h1
    exact hall (Fin.last _) v (htop ▸ Submodule.mem_top)
  obtain ⟨i, hi0, hi1⟩ := hex
  refine ⟨i, ?_⟩
  push_neg at hi1
  obtain ⟨v, hv, hfv⟩ := hi1
  let K : Submodule (MonoidAlgebra ℂ G) ↥(s i.succ) :=
    (s i.castSucc).comap (s i.succ).subtype
  let fN : ↥(s i.succ) →ₗ[ℂ] ℂ := f.comp ((s i.succ).subtype.restrictScalars ℂ)
  have hK : K.restrictScalars ℂ ≤ LinearMap.ker fN := by
    intro w hw
    exact LinearMap.mem_ker.2 (hi0 w.1 hw)
  let f' : (↥(s i.succ) ⧸ K) →ₗ[ℂ] ℂ :=
    ((K.restrictScalars ℂ).liftQ fN hK).comp
      (Submodule.Quotient.restrictScalarsEquiv ℂ K).symm.toLinearMap
  have hf' : ∀ w : ↥(s i.succ), f' (Submodule.Quotient.mk w) = f w := by
    intro w
    rfl
  refine ⟨f', ?_, ?_⟩
  · intro h
    apply hfv
    have h2 := hf' ⟨v, hv⟩
    rw [h] at h2
    exact h2.symm
  · intro g q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective K q
    change f' (Submodule.Quotient.mk (MonoidAlgebra.single (g : G) (1 : ℂ) • w)) = _
    rw [hf', hf']
    exact hfeq g w
