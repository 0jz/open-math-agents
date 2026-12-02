import OMAStatements.S_mo_453855
import Mathlib

namespace OMA.W228

open OMA.S_mo_453855

theorem rec_sum (f g : ℕ → ℝ) (c G : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hg : ∀ t, 0 ≤ g t)
    (hG : HasSum g G) (h0 : f 0 = 1) (hrec : ∀ t, f (t + 1) = c * (f t + g t)) :
    HasSum f ((1 + c * G) / (1 - c)) := by
  have hf : ∀ t, 0 ≤ f t := by
    intro t
    induction t with
    | zero => rw [h0]; norm_num
    | succ t ih => rw [hrec]; exact mul_nonneg hc0.le (add_nonneg ih (hg t))
  have hGn : 0 ≤ G := hG.nonneg hg
  have h1c : 0 < 1 - c := by linarith
  have hB : (1 + c * G) / (1 - c) * (1 - c) = 1 + c * G := by field_simp
  have hbound : ∀ T, ∑ t ∈ Finset.range T, f t ≤ (1 + c * G) / (1 - c) := by
    intro T
    induction T with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have : 0 ≤ c * G := mul_nonneg hc0.le hGn
      positivity
    | succ T ih =>
      rw [Finset.sum_range_succ', h0]
      have h2 : ∑ t ∈ Finset.range T, f (t + 1)
          = c * (∑ t ∈ Finset.range T, f t) + c * ∑ t ∈ Finset.range T, g t := by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun t _ => hrec t)
      have h3 : ∑ t ∈ Finset.range T, g t ≤ G := sum_le_hasSum _ (fun i _ => hg i) hG
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left ih hc0.le, mul_le_mul_of_nonneg_left h3 hc0.le]
  have hs : Summable f := summable_of_sum_range_le hf hbound
  have hs1 : Summable (fun t => f (t + 1)) := (summable_nat_add_iff 1).mpr hs
  have e1 : ∑' t, f t = f 0 + ∑' t, f (t + 1) := hs.tsum_eq_zero_add
  have e2 : ∑' t, f (t + 1) = c * (∑' t, f t) + c * G := by
    have : (fun t => f (t + 1)) = fun t => c * f t + c * g t := by
      funext t
      rw [hrec]
      ring
    rw [this, Summable.tsum_add (hs.mul_left c) (hG.summable.mul_left c), tsum_mul_left,
      tsum_mul_left, hG.tsum_eq]
  have e3 : ∑' t, f t = (1 + c * G) / (1 - c) := by
    rw [eq_div_iff h1c.ne']
    rw [h0] at e1
    linarith
  rw [← e3]
  exact hs.hasSum

theorem alg (M G : ℝ) (hM : 0 < M) :
    (M + 1 + G) / M = (1 + (M + 1)⁻¹ * G) / (1 - (M + 1)⁻¹) := by
  have h1 : M + 1 ≠ 0 := by linarith
  have h2 : 1 - (M + 1)⁻¹ = M / (M + 1) := by
    field_simp
    ring
  rw [h2]
  field_simp

theorem surv_nonneg {n : ℕ} : ∀ (t : ℕ) (s : Tasks n), 0 ≤ survival t s := by
  intro t
  induction t with
  | zero =>
    intro s
    unfold survival
    split_ifs <;> norm_num
  | succ t ih =>
    intro s
    unfold survival
    split_ifs
    · exact le_rfl
    · apply div_nonneg
      · exact add_nonneg (ih s) (Finset.sum_nonneg (fun u _ => ih _))
      · positivity

theorem surv_empty {n : ℕ} (t : ℕ) : survival t (∅ : Tasks n) = 0 := by
  cases t <;> simp [survival]

theorem ready_nonempty {n : ℕ} (s : Tasks n) (hs : s ≠ ∅) : (ready s).Nonempty := by
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  obtain ⟨a, ha⟩ := exists_minimal_of_wellFoundedLT (fun x => x ∈ s) ⟨b, hb⟩
  refine ⟨a, ?_⟩
  unfold ready
  rw [Finset.mem_filter]
  exact ⟨ha.1, fun y hy hya => ha.2 hy hya⟩

theorem moves_card {n : ℕ} (s : Tasks n) :
    (((moves s).card : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (ready s).card := by
  unfold moves
  rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
  have : 1 ≤ 2 ^ (ready s).card := Nat.one_le_two_pow
  rw [Nat.cast_sub this]
  push_cast
  ring

theorem key {n : ℕ} : ∀ (k : ℕ) (s : Tasks n), s.card ≤ k →
    HasSum (fun t => survival t s) ((meanSteps k s : ℚ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    subst this
    simp only [surv_empty, meanSteps, Rat.cast_zero]
    exact hasSum_zero
  | succ k ih =>
    intro s hs
    by_cases hse : s = ∅
    · subst hse
      simp only [surv_empty, meanSteps, if_true, Rat.cast_zero]
      exact hasSum_zero
    · have hr := ready_nonempty s hse
      have hrc : 1 ≤ (ready s).card := Finset.card_pos.mpr hr
      have hM := moves_card s
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (ready s).card := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (ready s).card := pow_le_pow_right₀ (by norm_num) hrc
      have hMpos : (0 : ℝ) < ((moves s).card : ℝ) := by linarith
      have hsub : ∀ u ∈ moves s, (s \ u).card ≤ k := by
        intro u hu
        unfold moves at hu
        rw [Finset.mem_erase, Finset.mem_powerset] at hu
        have hus : u ⊆ s := hu.2.trans (Finset.filter_subset _ _)
        have hun : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hu.1
        have := Finset.card_sdiff_add_card_eq_card hus
        have := Finset.card_pos.mpr hun
        omega
      have hG : HasSum (fun t => ∑ u ∈ moves s, survival t (s \ u))
          (∑ u ∈ moves s, ((meanSteps k (s \ u) : ℚ) : ℝ)) :=
        hasSum_sum (fun u hu => ih (s \ u) (hsub u hu))
      have hc0 : (0 : ℝ) < ((2 : ℝ) ^ (ready s).card)⁻¹ := by positivity
      have hc1 : ((2 : ℝ) ^ (ready s).card)⁻¹ < 1 := by
        apply inv_lt_one_of_one_lt₀
        linarith
      have h0 : survival 0 s = 1 := by simp [survival, hse]
      have hrec : ∀ t, survival (t + 1) s = ((2 : ℝ) ^ (ready s).card)⁻¹ *
          (survival t s + ∑ u ∈ moves s, survival t (s \ u)) := by
        intro t
        rw [survival, if_neg hse, div_eq_inv_mul]
      have hres := rec_sum (fun t => survival t s) (fun t => ∑ u ∈ moves s, survival t (s \ u))
        _ _ hc0 hc1 (fun t => Finset.sum_nonneg (fun u _ => surv_nonneg t _)) hG h0 hrec
      have hval : ((meanSteps (k + 1) s : ℚ) : ℝ) =
          (1 + ((2 : ℝ) ^ (ready s).card)⁻¹ * ∑ u ∈ moves s, ((meanSteps k (s \ u) : ℚ) : ℝ)) /
            (1 - ((2 : ℝ) ^ (ready s).card)⁻¹) := by
        rw [meanSteps, if_neg hse, ← hM]
        push_cast
        exact alg _ _ hMpos
      rw [hval]
      exact hres

end OMA.W228

theorem OMA.solution : type_of% @OMA.S_mo_453855.main := by
  intro n
  apply OMA.W228.key
  simp
