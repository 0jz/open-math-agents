import OMAStatements.S_mo_343394
import Mathlib

open OMA.S_mo_343394 in
noncomputable def OMA.pp : Seminorm ℝ (Tuple 2) :=
  Seminorm.of (fun v => ∑ i, ∑ j, ∑ k, |v i j k|)
    (fun u v => by
      simp only [Pi.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => abs_add_le _ _)
    (fun a v => by
      simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum,
        Real.norm_eq_abs])

open OMA.S_mo_343394 in
lemma OMA.pp_def (v : Tuple 2) (h : OMA.pp v = 0) : v = 0 := by
  have h' : ∑ i, ∑ j, ∑ k, |v i j k| = 0 := h
  funext i
  ext j k
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => abs_nonneg (v i j k))).1 h' i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    Finset.sum_nonneg fun k _ => abs_nonneg (v i j k))).1 h1 j (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (v i j k))).1 h2 k
    (Finset.mem_univ _)
  simpa using h3

open OMA.S_mo_343394 in
def OMA.Ec (c : ℝ) : Tuple 2 := ![!![0, c; 0, 0], 0]

open OMA.S_mo_343394 in
lemma OMA.pp_Ec (c : ℝ) : OMA.pp (OMA.Ec c) = |c| := by
  show ∑ i, ∑ j, ∑ k, |OMA.Ec c i j k| = |c|
  simp [Fin.sum_univ_two, OMA.Ec]

lemma OMA.key (S : Type*) [CommRing S] [IsSemisimpleRing S] (x : S) (h : x ^ 2 = 0) : x = 0 :=
  IsNilpotent.eq_zero ⟨2, h⟩

open OMA.S_mo_343394 in
lemma OMA.adm (c : ℝ) (hc : c ≠ 0) : admissible (0 : Tuple 2) (OMA.Ec c) := by
  show ¬ IsSemisimpleRing (Algebra.adjoin ℝ (Set.range ((0 : Tuple 2) + OMA.Ec c)))
  rw [zero_add]
  intro hss
  have hcomm : ∀ a ∈ Set.range (OMA.Ec c), ∀ b ∈ Set.range (OMA.Ec c), a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [OMA.Ec]
  have hmem : (!![0, c; 0, 0] : Mat 2) ∈ Algebra.adjoin ℝ (Set.range (OMA.Ec c)) :=
    Algebra.subset_adjoin ⟨0, by simp [OMA.Ec]⟩
  have hsq : (⟨_, hmem⟩ : Algebra.adjoin ℝ (Set.range (OMA.Ec c))) ^ 2 = 0 := by
    apply Subtype.ext
    simp [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h0 := @OMA.key _ (Algebra.adjoinCommRingOfComm ℝ hcomm) hss _ hsq
  have h1 := congrArg Subtype.val h0
  have h2 := congrFun (congrFun h1 0) 1
  simp at h2
  exact hc h2

open OMA.S_mo_343394 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343394.main) := by
  intro h
  have hbot : generated (0 : Tuple 2) = ⊥ := by
    unfold generated
    rw [eq_bot_iff]
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact Subalgebra.zero_mem _
  have hA : IsSemisimpleRing (generated (0 : Tuple 2)) := by
    rw [hbot]
    exact (Algebra.botEquiv ℝ (Mat 2)).symm.toRingEquiv.isSemisimpleRing
  obtain ⟨E, hE, hmin⟩ := h 2 0 (fun i j => Commute.zero_left _) hA OMA.pp OMA.pp_def
    ⟨OMA.Ec 1, OMA.adm 1 one_ne_zero⟩
  have hE0 : E ≠ 0 := by
    rintro rfl
    apply hE
    rw [add_zero]
    exact hA
  have hpos : 0 < OMA.pp E :=
    lt_of_le_of_ne (apply_nonneg _ _) (fun h0 => hE0 (OMA.pp_def E h0.symm))
  have h2 := hmin (OMA.Ec (OMA.pp E / 2)) (OMA.adm _ (by positivity))
  rw [OMA.pp_Ec, abs_of_pos (by positivity)] at h2
  linarith
