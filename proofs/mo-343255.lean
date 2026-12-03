import OMAStatements.S_mo_343255
import Mathlib

namespace Counter343255

abbrev D := stdSimplex ℝ (Fin 3)

private def w (x : D) : ℝ := ∑ i, x.val i * (1 - x.val i)

private lemma term_nonneg (x : D) (i : Fin 3) : 0 ≤ x.val i * (1 - x.val i) := by
  have h : x.val i ≤ ∑ j, x.val j := Finset.single_le_sum (fun j _ => x.property.1 j) (Finset.mem_univ i)
  rw [x.property.2] at h
  exact mul_nonneg (x.property.1 i) (sub_nonneg.mpr h)

private lemma wn (x : D) : 0 ≤ w x := Finset.sum_nonneg (fun i _ => term_nonneg x i)

private noncomputable def g (x : D) : D :=
  ⟨fun i => (x.val i + w x) / (1 + 3 * w x), by
    have hw := wn x
    constructor
    · intro i
      exact div_nonneg (add_nonneg (x.property.1 i) hw) (by linarith)
    · rw [← Finset.sum_div, Finset.sum_add_distrib, x.property.2]
      simp [nsmul_eq_mul, ne_of_gt (show 0 < 1 + 3 * w x by linarith)]⟩

private lemma gc : Continuous g := by
  have hc (i : Fin 3) : Continuous (fun x : D => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hw : Continuous w := by
    unfold w
    exact continuous_finset_sum _ (fun i _ => (hc i).mul (continuous_const.sub (hc i)))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((hc i).add hw).div
    (continuous_const.add (continuous_const.mul hw))
    (fun x => ne_of_gt (by linarith [wn x]))

private lemma gv (i : Fin 3) (x : D) (hx : x.val = Pi.single i 1) : g x = x := by
  have hw : w x = 0 := by
    unfold w
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j = i <;> simp [hx, h] at *
  apply Subtype.ext
  funext j
  simp [g, hw]

private noncomputable def pt : D := ⟨![0, 1/2, 1/2], by
  constructor
  · intro i
    fin_cases i <;> norm_num
  · rw [Fin.sum_univ_three]
    change (0 : ℝ) + 1/2 + 1/2 = 1
    norm_num⟩

private lemma gn : ¬ Function.Surjective g := by
  intro h
  obtain ⟨x, hx⟩ := h pt
  have h0 := congrArg (fun p : D => p.val 0) hx
  have h1 := congrArg (fun p : D => p.val 1) hx
  change (x.val 0 + w x) / (1 + 3 * w x) = 0 at h0
  have hn : 1 + 3 * w x ≠ 0 := ne_of_gt (by linarith [wn x])
  have hz := (div_eq_zero_iff.mp h0).resolve_right hn
  have hw : w x = 0 := by linarith [wn x, x.property.1 0, hz]
  change (x.val 1 + w x) / (1 + 3 * w x) = 1/2 at h1
  simp [hw] at h1
  have ht : x.val 1 * (1 - x.val 1) ≤ w x :=
    Finset.single_le_sum (fun j _ => term_nonneg x j) (Finset.mem_univ 1)
  rw [hw, h1] at ht
  norm_num at ht

end Counter343255

open Counter343255 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343255.main) := by
  intro h
  apply h 3
  refine ⟨g, gc, gv, gn, ?_⟩
  intro i j x y _ he
  have hw : w y = w x := by
    unfold w
    rw [he]
    exact Equiv.sum_comp (Equiv.swap i j) (fun k => x.val k * (1 - x.val k))
  funext k
  simp [g, he, hw]
