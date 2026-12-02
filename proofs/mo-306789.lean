import OMAStatements.S_mo_306789
import Mathlib

namespace OMA.W239

open MeasureTheory ProbabilityTheory

theorem coord {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 0 < n) (Y : Fin n → Ω → ℝ) (hind : iIndepFun Y P) (L : ℝ) (hL : 0 < L)
    (hsub : ∀ i, HasSubgaussianMGF (Y i) ((‖L‖₊ / 2) ^ 2) P) (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | n * ε / d ≤ ∑ i, Y i ω} ≤ Real.exp (-(2 / ((d : ℝ) ^ 2 * L ^ 2) * n * ε ^ 2)) := by
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => (‖L‖₊ / 2) ^ 2)
    (s := Finset.univ) (fun i _ => hsub i) (ε := n * ε / d) (by positivity)
  refine h.trans (le_of_eq ?_)
  congr 1
  have hnn : ((‖L‖₊ : NNReal) : ℝ) = L := by simp [abs_of_pos hL]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, hnn, NNReal.coe_ofNat]
  field_simp

end OMA.W239

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_306789.main := by
  intro d a b
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨0, 1, one_pos, ?_⟩
    intro Ω _ P _ X hX n hn x hind hid ε hε
    have : {ω | ε ≤ OMA.S_mo_306789.l1norm
        (fun j : Fin 0 => (1 / (n : ℝ)) * ∑ i, x i ω j - ∫ ω', X ω' j ∂P)} = ∅ := by
      ext ω
      simp [OMA.S_mo_306789.l1norm, hε]
    rw [this]
    simp
  have hLpos : 0 < max b a + 1 - a := by
    have := le_max_right b a
    linarith
  refine ⟨2 * d, 2 / ((d : ℝ) ^ 2 * (max b a + 1 - a) ^ 2), by positivity, ?_⟩
  intro Ω _ P _ X hX n hn x hind hid ε hε
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set m : Fin d → ℝ := fun j => ∫ ω', X ω' j ∂P with hm
  set E : ℝ := Real.exp (-(2 / ((d : ℝ) ^ 2 * (max b a + 1 - a) ^ 2) * n * ε ^ 2)) with hE
  -- per-coordinate facts
  have hid' : ∀ i j, IdentDistrib (fun ω => x i ω j) (fun ω => X ω j) P P := fun i j =>
    (hid i).comp (measurable_pi_apply j)
  have hsub : ∀ j i, HasSubgaussianMGF (fun ω => x i ω j - m j)
      ((‖max b a + 1 - a‖₊ / 2) ^ 2) P := by
    intro j i
    have hb : ∀ᵐ ω ∂P, x i ω j ∈ Set.Icc a (max b a + 1) := by
      refine (hid' i j).symm.ae_snd (p := fun r => r ∈ Set.Icc a (max b a + 1)) measurableSet_Icc ?_
      filter_upwards [hX] with ω hω
      have := le_max_left b a
      exact ⟨(hω j).1, by linarith [(hω j).2]⟩
    have h1 := hasSubgaussianMGF_of_mem_Icc (hid' i j).aemeasurable_fst hb
    have h2 : (∫ ω, x i ω j ∂P) = m j := (hid' i j).integral_eq
    rw [h2] at h1
    exact h1
  have hA : ∀ j, P.real {ω | n * ε / d ≤ ∑ i, (x i ω j - m j)} ≤ E := by
    intro j
    have hind' : iIndepFun (fun i ω => x i ω j - m j) P :=
      hind.comp (fun _ v => v j - m j) (fun _ => (measurable_pi_apply j).sub_const _)
    exact OMA.W239.coord P n hn _ hind' _ hLpos (hsub j) d hd ε hε
  have hB : ∀ j, P.real {ω | n * ε / d ≤ ∑ i, (-(x i ω j - m j))} ≤ E := by
    intro j
    have hind' : iIndepFun (fun i ω => -(x i ω j - m j)) P :=
      hind.comp (fun _ v => -(v j - m j)) (fun _ => ((measurable_pi_apply j).sub_const _).neg)
    exact OMA.W239.coord P n hn _ hind' _ hLpos (fun i => (hsub j i).neg) d hd ε hε
  have hsubset : {ω | ε ≤ OMA.S_mo_306789.l1norm
        (fun j => (1 / (n : ℝ)) * ∑ i, x i ω j - ∫ ω', X ω' j ∂P)} ⊆
      ⋃ j : Fin d, ({ω | n * ε / d ≤ ∑ i, (x i ω j - m j)} ∪
        {ω | n * ε / d ≤ ∑ i, (-(x i ω j - m j))}) := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_le] at hcon
    have hlt : ∀ j : Fin d, |(1 / (n : ℝ)) * ∑ i, x i ω j - m j| < ε / d := by
      intro j
      obtain ⟨h1, h2⟩ := hcon j
      have e1 : ∑ i, (x i ω j - m j) = (∑ i, x i ω j) - n * m j := by
        simp [Finset.sum_sub_distrib]
      have e2 : ∑ i, (-(x i ω j - m j)) = -((∑ i, x i ω j) - n * m j) := by
        rw [Finset.sum_neg_distrib, e1]
      rw [e1] at h1
      rw [e2] at h2
      have e3 : (1 / (n : ℝ)) * ∑ i, x i ω j - m j = ((∑ i, x i ω j) - n * m j) / n := by
        field_simp
      rw [e3, abs_lt]
      have e4 : ε / d = (n * ε / d) / n := by field_simp
      rw [e4]
      constructor
      · rw [← neg_div, div_lt_div_iff_of_pos_right hn']; linarith
      · rw [div_lt_div_iff_of_pos_right hn']; exact h1
    have hsum : OMA.S_mo_306789.l1norm
        (fun j => (1 / (n : ℝ)) * ∑ i, x i ω j - ∫ ω', X ω' j ∂P) < ε := by
      unfold OMA.S_mo_306789.l1norm
      have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩
      calc ∑ j, |(1 / (n : ℝ)) * ∑ i, x i ω j - ∫ ω', X ω' j ∂P|
          < ∑ j : Fin d, ε / d := Finset.sum_lt_sum_of_nonempty hne (fun j _ => hlt j)
        _ = ε := by simp; field_simp
    exact absurd hω (not_le.2 hsum)
  calc P.real _ ≤ P.real (⋃ j : Fin d, ({ω | n * ε / d ≤ ∑ i, (x i ω j - m j)} ∪
        {ω | n * ε / d ≤ ∑ i, (-(x i ω j - m j))})) := measureReal_mono hsubset
    _ ≤ ∑ j : Fin d, P.real ({ω | n * ε / d ≤ ∑ i, (x i ω j - m j)} ∪
        {ω | n * ε / d ≤ ∑ i, (-(x i ω j - m j))}) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ j : Fin d, (E + E) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (measureReal_union_le _ _).trans (add_le_add (hA j) (hB j))
    _ = 2 * d * E := by simp; ring
