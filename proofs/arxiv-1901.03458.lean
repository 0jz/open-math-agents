import OMAStatements.S_arxiv_1901_03458

namespace OMA.S_arxiv_1901_03458

open Filter
open scoped Topology

private lemma hasDerivAt_quad (p q r x : ℝ) :
    HasDerivAt (fun y : ℝ => p * y ^ 2 + q * y + r) (2 * p * x + q) x := by
  have h1 : HasDerivAt (fun y : ℝ => p * y ^ 2) (p * (2 * x ^ 1)) x :=
    (hasDerivAt_pow 2 x).const_mul p
  have h2 : HasDerivAt (fun y : ℝ => q * y) (q * 1) x :=
    (hasDerivAt_id x).const_mul q
  have h3 : HasDerivAt (fun _ : ℝ => r) 0 x := hasDerivAt_const x r
  exact ((h1.add h2).add h3).congr_deriv (by ring)

private lemma hasDerivAt_lin (p q x : ℝ) :
    HasDerivAt (fun y : ℝ => p * y + q) p x := by
  have h1 : HasDerivAt (fun y : ℝ => p * y) (p * 1) x :=
    (hasDerivAt_id x).const_mul p
  exact (h1.add (hasDerivAt_const x q)).congr_deriv (by ring)

private lemma hasDerivAt_critForm (a b c d e g x : ℝ) :
    HasDerivAt (fun y : ℝ => critForm a b c d e g y 1)
      (2 * (a * e - b * d) * x + 2 * (a * g - c * d)) x := by
  have h := hasDerivAt_quad (a * e - b * d) (2 * (a * g - c * d)) (b * g - c * e) x
  have hfun : (fun y : ℝ => (a * e - b * d) * y ^ 2 + 2 * (a * g - c * d) * y + (b * g - c * e)) =
      (fun y : ℝ => critForm a b c d e g y 1) := by
    ext y; unfold critForm; ring
  rw [hfun] at h
  exact h

private lemma hasDerivAt_ratMap (a b c d e g x : ℝ) (hD : d * x ^ 2 + e * x + g ≠ 0) :
    HasDerivAt (ratMap a b c d e g)
      (critForm a b c d e g x 1 / (d * x ^ 2 + e * x + g) ^ 2) x := by
  have hN := hasDerivAt_quad a b c x
  have hDen := hasDerivAt_quad d e g x
  have hdiv := hN.div hDen hD
  refine hdiv.congr_deriv ?_
  unfold critForm
  ring

private lemma deriv_ratMap_eventually (a b c d e g x : ℝ) (hD : d * x ^ 2 + e * x + g ≠ 0) :
    deriv (ratMap a b c d e g) =ᶠ[𝓝 x]
      (fun y => critForm a b c d e g y 1 / (d * y ^ 2 + e * y + g) ^ 2) := by
  have hcont : Continuous (fun y : ℝ => d * y ^ 2 + e * y + g) := by fun_prop
  have hopen : IsOpen {y : ℝ | d * y ^ 2 + e * y + g ≠ 0} :=
    isOpen_ne.preimage hcont
  filter_upwards [hopen.mem_nhds hD] with y hy
  exact (hasDerivAt_ratMap a b c d e g y hy).deriv

private lemma hasDerivAt_g1 (a b c d e g x : ℝ) (hD : d * x ^ 2 + e * x + g ≠ 0) :
    HasDerivAt (fun y => critForm a b c d e g y 1 / (d * y ^ 2 + e * y + g) ^ 2)
      (((2 * (a * e - b * d) * x + 2 * (a * g - c * d)) * (d * x ^ 2 + e * x + g) -
          2 * critForm a b c d e g x 1 * (2 * d * x + e)) /
        (d * x ^ 2 + e * x + g) ^ 3) x := by
  have hW := hasDerivAt_critForm a b c d e g x
  have hDen := hasDerivAt_quad d e g x
  have hDen2 : HasDerivAt (fun y : ℝ => (d * y ^ 2 + e * y + g) ^ 2)
      (2 * (d * x ^ 2 + e * x + g) * (2 * d * x + e)) x :=
    (hDen.pow 2).congr_deriv (by ring)
  refine (hW.div hDen2 (pow_ne_zero 2 hD)).congr_deriv ?_
  set D := d * x ^ 2 + e * x + g
  field_simp [hD]

private lemma deriv2_ratMap_eventually (a b c d e g x : ℝ) (hD : d * x ^ 2 + e * x + g ≠ 0) :
    deriv (deriv (ratMap a b c d e g)) =ᶠ[𝓝 x]
      (fun y =>
        ((2 * (a * e - b * d) * y + 2 * (a * g - c * d)) * (d * y ^ 2 + e * y + g) -
            2 * critForm a b c d e g y 1 * (2 * d * y + e)) /
          (d * y ^ 2 + e * y + g) ^ 3) := by
  have hcont : Continuous (fun y : ℝ => d * y ^ 2 + e * y + g) := by fun_prop
  have hopen : IsOpen {y : ℝ | d * y ^ 2 + e * y + g ≠ 0} :=
    isOpen_ne.preimage hcont
  filter_upwards [hopen.mem_nhds hD] with y hy
  have heq := deriv_ratMap_eventually a b c d e g y hy
  rw [heq.deriv_eq]
  exact (hasDerivAt_g1 a b c d e g y hy).deriv

private lemma hasDerivAt_g2 (a b c d e g x : ℝ) (hD : d * x ^ 2 + e * x + g ≠ 0) :
    HasDerivAt
      (fun y =>
        ((2 * (a * e - b * d) * y + 2 * (a * g - c * d)) * (d * y ^ 2 + e * y + g) -
            2 * critForm a b c d e g y 1 * (2 * d * y + e)) /
          (d * y ^ 2 + e * y + g) ^ 3)
      (((2 * (a * e - b * d) * (d * x ^ 2 + e * x + g) -
            (2 * (a * e - b * d) * x + 2 * (a * g - c * d)) * (2 * d * x + e) -
            4 * d * critForm a b c d e g x 1) * (d * x ^ 2 + e * x + g) -
          3 * ((2 * (a * e - b * d) * x + 2 * (a * g - c * d)) * (d * x ^ 2 + e * x + g) -
            2 * critForm a b c d e g x 1 * (2 * d * x + e)) * (2 * d * x + e)) /
        (d * x ^ 2 + e * x + g) ^ 4) x := by
  have hW := hasDerivAt_critForm a b c d e g x
  have hW' := hasDerivAt_lin (2 * (a * e - b * d)) (2 * (a * g - c * d)) x
  have hDen := hasDerivAt_quad d e g x
  have hDen' := hasDerivAt_lin (2 * d) e x
  have hNum : HasDerivAt
      (fun y : ℝ =>
        (2 * (a * e - b * d) * y + 2 * (a * g - c * d)) * (d * y ^ 2 + e * y + g) -
          2 * critForm a b c d e g y 1 * (2 * d * y + e))
      (2 * (a * e - b * d) * (d * x ^ 2 + e * x + g) -
        (2 * (a * e - b * d) * x + 2 * (a * g - c * d)) * (2 * d * x + e) -
        4 * d * critForm a b c d e g x 1) x :=
    ((hW'.mul hDen).sub ((hW.const_mul 2).mul hDen')).congr_deriv (by ring)
  have hDen3 : HasDerivAt (fun y : ℝ => (d * y ^ 2 + e * y + g) ^ 3)
      (3 * (d * x ^ 2 + e * x + g) ^ 2 * (2 * d * x + e)) x :=
    (hDen.pow 3).congr_deriv (by ring)
  refine (hNum.div hDen3 (pow_ne_zero 3 hD)).congr_deriv ?_
  set D := d * x ^ 2 + e * x + g
  field_simp [hD]

private lemma w_main : ∀ a b c d e g : ℝ,
    (a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e) ≠ 0 →
    (∃ p q r s : ℝ, p * s - q * r ≠ 0 ∧
      critForm a b c d e g p q = 0 ∧ critForm a b c d e g r s = 0) →
    ∀ x : ℝ, d * x ^ 2 + e * x + g ≠ 0 → deriv (ratMap a b c d e g) x ≠ 0 →
      schwarzian (ratMap a b c d e g) x < 0 := by
  intro a b c d e g hres ⟨p, q, r, s, hdet, hpq, hrs⟩ x hD hfx
  have hdisc_pos : 0 < (a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e) := by
    set A := a * e - b * d
    set B := a * g - c * d
    set C := b * g - c * e
    have hid :
        (B ^ 2 - A * C) * (p * s - q * r) ^ 2 =
          (A * p * r + B * (p * s + q * r) + C * q * s) ^ 2 -
            critForm a b c d e g p q * critForm a b c d e g r s := by
      unfold critForm
      ring
    rw [hpq, hrs, mul_zero, sub_zero] at hid
    have hnonneg : 0 ≤ (B ^ 2 - A * C) * (p * s - q * r) ^ 2 := by
      rw [hid]
      exact sq_nonneg _
    have hsq_pos : 0 < (p * s - q * r) ^ 2 := sq_pos_of_ne_zero hdet
    have hge : 0 ≤ B ^ 2 - A * C := nonneg_of_mul_nonneg_left hnonneg hsq_pos
    exact lt_of_le_of_ne hge hres.symm
  have hf1 : deriv (ratMap a b c d e g) x =
      critForm a b c d e g x 1 / (d * x ^ 2 + e * x + g) ^ 2 :=
    (hasDerivAt_ratMap a b c d e g x hD).deriv
  have hWne : critForm a b c d e g x 1 ≠ 0 := by
    intro hW0
    apply hfx
    rw [hf1, hW0, zero_div]
  have hf2 : deriv (deriv (ratMap a b c d e g)) x =
      ((2 * (a * e - b * d) * x + 2 * (a * g - c * d)) * (d * x ^ 2 + e * x + g) -
          2 * critForm a b c d e g x 1 * (2 * d * x + e)) /
        (d * x ^ 2 + e * x + g) ^ 3 := by
    rw [(deriv_ratMap_eventually a b c d e g x hD).deriv_eq]
    exact (hasDerivAt_g1 a b c d e g x hD).deriv
  have hf3 : deriv (deriv (deriv (ratMap a b c d e g))) x =
      ((2 * (a * e - b * d) * (d * x ^ 2 + e * x + g) -
            (2 * (a * e - b * d) * x + 2 * (a * g - c * d)) * (2 * d * x + e) -
            4 * d * critForm a b c d e g x 1) * (d * x ^ 2 + e * x + g) -
          3 * ((2 * (a * e - b * d) * x + 2 * (a * g - c * d)) * (d * x ^ 2 + e * x + g) -
            2 * critForm a b c d e g x 1 * (2 * d * x + e)) * (2 * d * x + e)) /
        (d * x ^ 2 + e * x + g) ^ 4 := by
    rw [(deriv2_ratMap_eventually a b c d e g x hD).deriv_eq]
    exact (hasDerivAt_g2 a b c d e g x hD).deriv
  have hschw : schwarzian (ratMap a b c d e g) x =
      -6 * ((a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e)) /
        (critForm a b c d e g x 1) ^ 2 := by
    unfold schwarzian
    rw [hf1, hf2, hf3]
    set D := d * x ^ 2 + e * x + g with hDdef
    set W := critForm a b c d e g x 1 with hWdef
    have hstep :
        (((2 * (a * e - b * d) * D -
              (2 * (a * e - b * d) * x + 2 * (a * g - c * d)) * (2 * d * x + e) -
              4 * d * W) * D -
            3 * ((2 * (a * e - b * d) * x + 2 * (a * g - c * d)) * D -
              2 * W * (2 * d * x + e)) * (2 * d * x + e)) / D ^ 4) / (W / D ^ 2) -
          3 / 2 * ((((2 * (a * e - b * d) * x + 2 * (a * g - c * d)) * D -
              2 * W * (2 * d * x + e)) / D ^ 3) / (W / D ^ 2)) ^ 2 =
        -6 * ((a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e)) / W ^ 2 := by
      field_simp [hD, hWne]
      rw [hDdef, hWdef]
      unfold critForm
      ring
    exact hstep
  rw [hschw]
  have hWsq : 0 < (critForm a b c d e g x 1) ^ 2 := sq_pos_of_ne_zero hWne
  exact div_neg_of_neg_of_pos (by linarith) hWsq

end OMA.S_arxiv_1901_03458

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03458.main := OMA.S_arxiv_1901_03458.w_main
