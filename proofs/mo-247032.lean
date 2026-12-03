import OMAStatements.S_mo_247032

namespace OMA.S_mo_247032_Proof
open MeasureTheory intervalIntegral
open scoped ENNReal NNReal

noncomputable def clamp (x : ℝ) : ℝ := max (min x 1) (-1)

lemma clamp_lip : LipschitzWith 1 clamp :=
  (LipschitzWith.id.min_const 1).max_const (-1)

lemma clamp_cont : Continuous clamp := clamp_lip.continuous

lemma clamp_bdd : BddAbove (Set.range fun x => |clamp x|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  simp only [clamp, abs_le]
  constructor
  · exact le_max_right _ _
  · exact max_le (min_le_right _ _) (by norm_num)

lemma clamp_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp x = x := by
  simp only [clamp]
  rw [min_eq_left h1, max_eq_left (by linarith)]

lemma bmo_one : OMA.S_mo_247032.bmo (fun _ => (1:ℝ)) = 0 := by
  unfold OMA.S_mo_247032.bmo
  refine ENNReal.iSup_eq_zero.mpr fun I => ?_
  have hI : I.1.2 - I.1.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt I.2)
  have h1 : OMA.S_mo_247032.intervalMean (fun _ => (1:ℝ)) I.1.1 I.1.2 = 1 := by
    simp only [OMA.S_mo_247032.intervalMean, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    exact inv_mul_cancel₀ hI
  rw [h1]
  simp [OMA.S_mo_247032.intervalMean]

lemma osc_pos : ENNReal.ofReal (1/4) ≤ OMA.S_mo_247032.bmo (fun x => 1 * clamp x) := by
  unfold OMA.S_mo_247032.bmo
  refine le_trans (le_of_eq ?_) (le_iSup _ ⟨((0:ℝ), (1:ℝ)), zero_lt_one⟩)
  congr 1
  have hm : OMA.S_mo_247032.intervalMean (fun x => 1 * clamp x) 0 1 = 1 / 2 := by
    simp only [OMA.S_mo_247032.intervalMean, sub_zero, inv_one, one_mul]
    rw [intervalIntegral.integral_congr (g := fun x => x)]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact clamp_eq hx.1 hx.2
  simp only
  rw [hm]
  simp only [OMA.S_mo_247032.intervalMean, sub_zero, inv_one, one_mul]
  have hc : Continuous fun x => |clamp x - 1 / 2| := by
    have := clamp_cont
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1/2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_congr (g := fun x => 1/2 - x) (a := 0) (b := 1/2),
    intervalIntegral.integral_congr (g := fun x => x - 1/2) (a := 1/2) (b := 1)]
  · rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] <;> try simp
    norm_num
  · intro x hx
    beta_reduce
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [clamp_eq (by linarith [hx.1, hx.2]) (by linarith [hx.1, hx.2]),
      abs_of_nonneg (by linarith [hx.1])]
  · intro x hx
    beta_reduce
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [clamp_eq (by linarith [hx.1, hx.2]) (by linarith [hx.1, hx.2]),
      abs_of_nonpos (by linarith [hx.2])]
    ring

lemma key (C : ℝ≥0) (hC : ∀ g : ℝ → ℝ, LocallyIntegrable g volume →
    OMA.S_mo_247032.bmo g ≠ ⊤ →
    OMA.S_mo_247032.bmo (fun x => g x * clamp x) ≤ (C : ℝ≥0∞) * OMA.S_mo_247032.bmo g) :
    False := by
  have h := hC (fun _ => 1) (locallyIntegrable_const 1) (by rw [bmo_one]; simp)
  rw [bmo_one, mul_zero] at h
  have := le_trans osc_pos h
  simp at this

theorem aux : ¬ (type_of% @OMA.S_mo_247032.main) := by
  rintro (h | h)
  · obtain ⟨C, hC⟩ := h clamp clamp_cont clamp_bdd
    exact key C hC
  · obtain ⟨C, hC⟩ := h clamp clamp_lip clamp_bdd
    exact key C hC

end OMA.S_mo_247032_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247032.main) :=
  OMA.S_mo_247032_Proof.aux
