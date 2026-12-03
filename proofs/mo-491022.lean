import OMAStatements.S_mo_491022
import Mathlib

namespace OMA.W278

open Cardinal Polynomial

abbrev K : Type := PadicAlgCl 2

theorem card_padic_le : Cardinal.mk ℚ_[2] ≤ 𝔠 := by
  have h : Function.Surjective (Padic.mk : PadicSeq 2 → ℚ_[2]) := Quotient.mk_surjective
  calc Cardinal.mk ℚ_[2] ≤ Cardinal.mk (PadicSeq 2) := mk_le_of_surjective h
    _ ≤ Cardinal.mk (ℕ → ℚ) := mk_subtype_le _
    _ = 𝔠 := by rw [← power_def]; simp

theorem card_K : Cardinal.mk K = 𝔠 := by
  apply le_antisymm
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] K).trans
      (max_le card_padic_le aleph0_le_continuum)
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (mk_le_of_injective (algebraMap ℚ_[2] K).injective)

theorem exists_iso : Nonempty (ℂ ≃+* K) := by
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [mk_complex]; exact aleph0_lt_continuum
  · exact Cardinal.eq.1 (by rw [mk_complex, card_K])

theorem dense_alg (α : K) {η : ℝ} (hη : 0 < η) : ∃ β : K, IsAlgebraic ℚ β ∧ ‖α - β‖ < η := by
  have hint : IsIntegral ℚ_[2] α := (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  have hfm : (minpoly ℚ_[2] α).Monic := minpoly.monic hint
  have hn : 0 < (minpoly ℚ_[2] α).natDegree := minpoly.natDegree_pos hint
  set n := (minpoly ℚ_[2] α).natDegree with hndef
  have hM : 0 < max ‖α‖ 1 := lt_max_of_lt_right one_pos
  set M := max ‖α‖ 1 with hMdef
  have hε : 0 < (η / M) ^ n / ((n : ℝ) + 1) := by positivity
  have hd : DenseRange (algebraMap ℚ ℚ_[2]) := by
    have := Padic.denseRange_ratCast 2
    have e : (algebraMap ℚ ℚ_[2] : ℚ → ℚ_[2]) = ((↑) : ℚ → ℚ_[2]) := by
      funext x; simp
    rw [e]; exact this
  obtain ⟨g, hgm, hdeg, hco⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hfm hε
  obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt (L := K) hε
    (a := α) (minpoly.aeval _ α) hfm (hgm.map _)
    (by rw [hgm.natDegree_map]; exact hdeg.symm) hco (IsAlgClosed.splits _)
  refine ⟨b, ?_, ?_⟩
  · have h0 := (mem_aroots.1 hb).2
    rw [aeval_map_algebraMap] at h0
    exact ⟨g, hgm.ne_zero, h0⟩
  · have e : (((n : ℝ) + 1) * ((η / M) ^ n / ((n : ℝ) + 1))) ^ ((n : ℝ)⁻¹) * M = η := by
      have h1 : ((n : ℝ) + 1) * ((η / M) ^ n / ((n : ℝ) + 1)) = (η / M) ^ n := by
        field_simp
      rw [h1, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
      field_simp
    rw [← hndef] at hab
    rw [e] at hab
    exact hab

theorem norm_eq_of_close {a b : K} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have na := PadicAlgCl.isNonarchimedean 2
  apply le_antisymm
  · have := na a (b - a)
    rw [add_sub_cancel] at this
    refine this.trans (max_le le_rfl ?_)
    rw [norm_sub_rev]; exact h.le
  · have := na b (a - b)
    rw [add_sub_cancel] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.2 h)

theorem ball_eq {u v : K} {r : ℝ} (h : ‖u - v‖ ≤ r) (w : K) : ‖w - u‖ ≤ r ↔ ‖w - v‖ ≤ r := by
  have na := PadicAlgCl.isNonarchimedean 2
  constructor
  · intro h1
    have := na (w - u) (u - v)
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le h1 h)
  · intro h1
    have := na (w - v) (v - u)
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le h1 (by rw [norm_sub_rev]; exact h))

theorem norm_half : ‖((2 : K))⁻¹‖ = 2 := by
  have h : (2 : K) = algebraMap ℚ_[2] K ((2 : ℕ) : ℚ_[2]) := by
    rw [Nat.cast_ofNat, map_ofNat]
  rw [norm_inv, h, PadicAlgCl.norm_extends, Padic.norm_p]
  simp

end OMA.W278

theorem OMA.solution : type_of% @OMA.S_mo_491022.main := by
  obtain ⟨e0⟩ := OMA.W278.exists_iso
  let e : ℝ →+* OMA.W278.K := (e0 : ℂ →+* OMA.W278.K).comp Complex.ofRealHom
  refine ⟨{t : ℝ | ‖e t‖ ≤ 1}, ⟨0, by simp⟩, ?_, ?_⟩
  · intro h
    have h1 : ((2 : ℝ)⁻¹) ∈ {t : ℝ | ‖e t‖ ≤ 1} := by rw [h]; trivial
    have h2 : e ((2 : ℝ)⁻¹) = (2 : OMA.W278.K)⁻¹ := by
      rw [map_inv₀, map_ofNat]
    have h3 : ‖e ((2 : ℝ)⁻¹)‖ ≤ 1 := h1
    rw [h2, OMA.W278.norm_half] at h3
    norm_num at h3
  · have hc : ({β : OMA.W278.K | IsAlgebraic ℚ β} ×ˢ {β : OMA.W278.K | IsAlgebraic ℚ β}).Countable :=
      (Algebraic.countable ℚ OMA.W278.K).prod (Algebraic.countable ℚ OMA.W278.K)
    refine (hc.image (fun gb : OMA.W278.K × OMA.W278.K => {t : ℝ | ‖e t - gb.1‖ ≤ ‖gb.2‖})).mono ?_
    rintro S ⟨x, y, hy, rfl⟩
    have hey : e y ≠ 0 := by
      intro h0
      exact hy ((map_eq_zero e).1 h0)
    have hpos : 0 < ‖e y‖ := norm_pos_iff.2 hey
    obtain ⟨β, hβ, hβ'⟩ := OMA.W278.dense_alg (e y) hpos
    obtain ⟨γ, hγ, hγ'⟩ := OMA.W278.dense_alg (e x) hpos
    have hnb : ‖β‖ = ‖e y‖ := OMA.W278.norm_eq_of_close hβ'
    refine ⟨(γ, β), ⟨hγ, hβ⟩, ?_⟩
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    rw [hnb, ← OMA.W278.ball_eq hγ'.le (e t)]
    constructor
    · intro ht
      refine ⟨(t - x) / y, ?_, by field_simp; ring⟩
      rw [map_div₀, map_sub, norm_div]
      exact div_le_one_of_le₀ ht (norm_nonneg _)
    · rintro ⟨a, ha, rfl⟩
      rw [map_add, map_mul, add_sub_cancel_left, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ha
