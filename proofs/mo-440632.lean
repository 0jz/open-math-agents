import OMAStatements.S_mo_440632
import Mathlib

namespace OMA.W205_440632

open Complex

noncomputable def W (z : ℂ) : ℂ := (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * I

lemma W_re (z : ℂ) : (W z).re = z.re := by simp [W]

lemma W_im (z : ℂ) : (W z).im = |z.im| := by simp [W]

lemma W_norm (z : ℂ) : ‖W z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply, W_re, W_im,
    abs_mul_abs_self]

lemma W_cont : Continuous W := by
  unfold W; fun_prop

lemma W_of_nonneg (z : ℂ) (h : 0 ≤ z.im) : W z = z := by
  apply Complex.ext <;> simp [W_re, W_im, abs_of_nonneg h]

lemma W_cases (z : ℂ) : z = W z ∨ z = (starRingEnd ℂ) (W z) := by
  rcases le_or_gt 0 z.im with h | h
  · left; rw [W_of_nonneg z h]
  · right; apply Complex.ext <;> simp [W_re, W_im, abs_of_neg h]

abbrev X := Metric.sphere (0 : ℂ) 1

noncomputable def f (z : X) : X :=
  ⟨(W z) ^ 2, by
    rw [mem_sphere_zero_iff_norm, norm_pow, W_norm]
    have := z.2; rw [mem_sphere_zero_iff_norm] at this; rw [this]; norm_num⟩

lemma f_cont : Continuous f := by
  apply Continuous.subtype_mk
  exact (W_cont.comp continuous_subtype_val).pow 2

lemma f_surj : Function.Surjective f := by
  intro q
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (q : ℂ) (by norm_num : 0 < 2)
  have hq : ‖(q : ℂ)‖ = 1 := by have := q.2; rwa [mem_sphere_zero_iff_norm] at this
  have hrn : ‖r‖ = 1 := by
    have h1 : ‖r‖ ^ 2 = 1 := by rw [← norm_pow, hr, hq]
    have h0 : 0 ≤ ‖r‖ := norm_nonneg _
    nlinarith
  set r' := if 0 ≤ r.im then r else -r with hr'
  have him : 0 ≤ r'.im := by
    rw [hr']; split_ifs with h
    · exact h
    · simp; linarith
  have hsq : r' ^ 2 = q := by
    rw [hr']; split_ifs <;> simp [hr]
  have hn : ‖r'‖ = 1 := by rw [hr']; split_ifs <;> simp [hrn]
  refine ⟨⟨r', by rw [mem_sphere_zero_iff_norm]; exact hn⟩, ?_⟩
  apply Subtype.ext
  simp only [f]
  rw [W_of_nonneg _ him, hsq]

lemma f_fin (s : X) : (f ⁻¹' {s}).Finite := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (s : ℂ) (by norm_num : 0 < 2)
  have hfin : (((↑) : X → ℂ) ⁻¹' ({a, (starRingEnd ℂ) a, -a, -(starRingEnd ℂ) a} : Set ℂ)).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn (by simp)
  apply hfin.subset
  intro z hz
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
  have h2 : (W z) ^ 2 = a ^ 2 := by
    rw [ha]; have := congrArg Subtype.val hz; simpa [f] using this
  have h3 : W z = a ∨ W z = -a := sq_eq_sq_iff_eq_or_eq_neg.mp h2
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases W_cases (z : ℂ) with h | h <;> rcases h3 with h' | h' <;> rw [h, h'] <;> simp

lemma f_not_open : ¬ IsOpenMap f := by
  intro hf
  set U : Set X := {z | 0 < (z : ℂ).re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_re.comp continuous_subtype_val)
  have hV := hf U hUo
  have hpos : ∀ y ∈ f '' U, 0 ≤ (y : ℂ).im := by
    rintro y ⟨z, hz, rfl⟩
    simp only [f]
    rw [sq, Complex.mul_im, W_re, W_im]
    have : 0 < (z : ℂ).re := hz
    nlinarith [abs_nonneg (z : ℂ).im]
  let γ : ℝ → X := fun t => ⟨Complex.exp (((-t : ℝ) : ℂ) * I), by
    rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_ofReal_mul_I _⟩
  have hγ : Continuous γ := by
    apply Continuous.subtype_mk; fun_prop
  have h1 : γ 0 ∈ f '' U := by
    refine ⟨⟨1, by simp⟩, ?_, ?_⟩
    · show (0 : ℝ) < (1 : ℂ).re; simp
    · apply Subtype.ext
      simp only [f, γ]
      rw [W_of_nonneg _ (by simp)]; simp
  have hO := (hV.preimage hγ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO 0 h1
  set t := min (ε / 2) 1 with ht
  have ht0 : 0 < t := lt_min (by linarith) one_pos
  have ht1 : t < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_gt_three])
  have htb : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmem := hpos _ (hball htb)
  have : ((γ t : X) : ℂ).im = Real.sin (-t) := Complex.exp_ofReal_mul_I_im _
  rw [this, Real.sin_neg] at hmem
  have := Real.sin_pos_of_pos_of_lt_pi ht0 ht1
  linarith

end OMA.W205_440632

theorem OMA.solution : type_of% @OMA.S_mo_440632.main := by
  intro H
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  obtain ⟨m, Y, _, _, _, _, g, e, _, hgo, _, he, hcomp⟩ :=
    H 1 1 OMA.W205_440632.X OMA.W205_440632.X OMA.W205_440632.f OMA.W205_440632.f_cont
      OMA.W205_440632.f_surj (OMA.W205_440632.f_cont.isClosedMap) OMA.W205_440632.f_fin
  apply OMA.W205_440632.f_not_open
  rw [← hcomp]
  exact hgo.comp he.isOpenMap
