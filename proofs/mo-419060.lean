import OMAStatements.S_mo_419060
import Mathlib
open Matrix Polynomial Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_419060.main := by
  constructor
  · intro K _ _ n U hU h1
    let d (t : K) (i : Fin n) := 1 + t * (i.val : K)
    have hc : Continuous (fun t => diagonal (d t)) := by
      apply continuous_matrix
      intro i j
      classical
      simp only [diagonal_apply, d]
      split <;> fun_prop
    have hu : ∀ᶠ t in 𝓝 (0 : K), diagonal (d t) ∈ U := hc.continuousAt (hU.mem_nhds (by simpa [d, diagonal_one] using h1))
    have hn : ∀ᶠ t in 𝓝 (0 : K), ∀ i, d t i ≠ 0 := by
      rw [Filter.eventually_all]
      intro i
      apply ContinuousAt.eventually_ne
      · unfold d
        fun_prop
      · simp [d]
    obtain ⟨t, ⟨htU, htN⟩, ht⟩ := ((hu.and hn).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : K), (_ ∧ _) ∧ t ∈ ({0}ᶜ : Set K)).exists
    refine ⟨d t, htU, ?_, ?_⟩
    · simpa [det_diagonal] using Finset.prod_ne_zero_iff.mpr (fun i _ => htN i)
    · rw [charpoly_diagonal]
      apply Polynomial.separable_prod_X_sub_C_iff.mpr
      intro i j hij
      apply Fin.ext
      exact_mod_cast mul_left_cancel₀ ht (add_left_cancel hij : t * (i.val : K) = t * (j.val : K))
  · intro K _ n hn A hs
    rw [charpoly_fromBlocks_zero₂₁] at hs
    have hh := hs.isCoprime
    have hu : IsUnit A.charpoly := isCoprime_self.mp hh
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    omega
