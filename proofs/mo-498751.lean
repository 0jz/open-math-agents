import OMAStatements.S_mo_498751

open OMA.S_mo_498751

namespace Approx498751

def rawGap (b : ℕ) : ℕ := min (827*b%991) (991-827*b%991)

def clipped (b : ℕ) : ℕ := max (rawGap b) (991-164*b)

lemma noClip (b : ℕ) (hb : 7 ≤ b) : clipped b = rawGap b := by
  simp [clipped, Nat.sub_eq_zero_of_le (by omega : 991 ≤ 164*b)]

lemma gap_eq {b : ℕ} (hb : 2 ≤ b) : gap b = clipped b := by
  by_cases hs : b ≤ 6
  · interval_cases b <;> decide
  have hq : 1 ≤ 827*b/991 := by omega
  have hq' : 827*b/991+1 < b := by omega
  have hr := Nat.mod_lt (827*b) (by decide : 0 < 991)
  rw [noClip b (by omega), gap, dif_pos (by omega)]
  apply le_antisymm
  · by_cases h : 827*b%991 ≤ 495
    · apply Finset.inf'_le_of_le (b := 827*b/991)
      · exact Finset.mem_Ico.mpr ⟨hq, by omega⟩
      · unfold rawGap
        omega
    · apply Finset.inf'_le_of_le (b := 827*b/991+1)
      · exact Finset.mem_Ico.mpr ⟨by omega, hq'⟩
      · unfold rawGap
        omega
  · apply Finset.le_inf'
    intro a _
    unfold rawGap
    by_cases h : a ≤ 827*b/991 <;> omega

lemma branch_cont (r : Fin 6) : ContinuousOn (branch r) (Set.Ioi 0) := by
  unfold branch
  refine ContinuousOn.div (Continuous.continuousOn ?_) continuousOn_id (fun x hx => ne_of_gt hx)
  fun_prop

lemma branch_eq {b : ℕ} (hb : 2 ≤ b) :
    err b = branch ⟨b%6,Nat.mod_lt _ (by decide)⟩ b := by
  have hdecomp : ((b%6:ℕ):ℝ)+6*((b/6:ℕ):ℝ) = (b:ℝ) := by
    exact_mod_cast Nat.mod_add_div b 6
  have phase : 5*((b%6:ℕ):ℝ)/6 + 7*(b:ℝ)/(6*991) =
      ((827*b:ℕ):ℝ)/((991:ℕ):ℝ) - ((5*(b/6):ℕ):ℝ) := by
    push_cast
    linarith
  have hc : ‖((5*((b%6:ℕ):ℝ)/6 + 7*(b:ℝ)/(6*991):ℝ):UnitAddCircle)‖ =
      (rawGap b:ℝ)/991 := by
    rw [phase, UnitAddCircle.norm_eq, round_sub_natCast]
    rw [Int.cast_sub, Int.cast_natCast, sub_sub_sub_cancel_right]
    simpa [rawGap] using (abs_sub_round_div_natCast_eq (α:=ℝ) (m:=827*b) (n:=991))
  unfold err branch
  rw [gap_eq hb, hc]
  unfold clipped
  push_cast
  by_cases h : 164*b ≤ 991
  · rw [Nat.cast_sub h]
    push_cast
    rw [show (1-164*(b:ℝ)/991)=(991-164*(b:ℝ))/991 by ring,
      max_div_div_right (by norm_num : (0:ℝ) ≤ 991)]
    ring
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, max_eq_left (by positivity)]
    have hb' : (991:ℝ) ≤ 164*(b:ℝ) := by exact_mod_cast (show 991 ≤ 164*b by omega)
    have hg : (0:ℝ) ≤ rawGap b := by positivity
    rw [max_eq_left (show 1-164*(b:ℝ)/991 ≤ (rawGap b:ℝ)/991 by linarith)]
    ring

def listed (r : ℕ) : Prop := r ∈ ([0,139,284,423,568,707,852] : List ℕ)

instance (r : ℕ) : Decidable (listed r) := inferInstanceAs (Decidable (_ ∈ (_ : List ℕ)))

def test (b : ℕ) : Prop :=
  (b-6) * clipped b < b * clipped (b-6) ∧ (b+6) * clipped b < b * clipped (b+6)

instance (b : ℕ) : Decidable (test b) := by unfold test; infer_instance

lemma compare {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) :
    err b < err c ↔ c * clipped b < b * clipped c := by
  unfold err
  rw [gap_eq hb, gap_eq hc, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h (v w : ℝ) : v * (991*w) = 991*(w*v) := by ring
  rw [h, h, mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 991)]
  norm_cast

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma small : ∀ b : Fin 500, 8 ≤ b.val → (test b ↔ listed b.val) := by decide +kernel

lemma listed_iff (b : ℕ) : listed (b%991) ↔ 827*b%991 ≤ 3 ∨ 988 ≤ 827*b%991 := by
  have h : b % 991 = (284 * (827*b%991)) % 991 := by
    rw [Nat.mul_mod 284 ((827*b)%991), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod (284 * 827)]
    norm_num
  have hr : 827*b%991 < 991 := Nat.mod_lt _ (by decide)
  have hg : 827*b%991 = (827 * (b%991)) % 991 := by
    rw [Nat.mul_mod 827 (b%991), Nat.mod_mod, ← Nat.mul_mod]
  unfold listed
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (hh | hh | hh | hh | hh | hh | hh) <;> rw [hh] at hg <;> omega
  · rintro (hh | hh) <;> interval_cases hs : 827*b%991 <;> omega

lemma tail (b : ℕ) (hb : 500 ≤ b) : test b ↔ listed (b%991) := by
  have hp : 827*(b+6)%991 = ((827*b)%991 + 7)%991 := by rw [Nat.mul_add, Nat.add_mod]
  have hm : 827*(b-6)%991 = ((827*b)%991 + 984)%991 := by omega
  rw [test, listed_iff, noClip b (by omega), noClip (b-6) (by omega), noClip (b+6) (by omega)]
  unfold rawGap
  rw [hp, hm]
  have hr : 827*b%991 < 991 := Nat.mod_lt _ (by decide)
  generalize 827*b%991 = r at hr ⊢
  set n := min r (991-r)
  set u := min ((r+984)%991) (991-(r+984)%991)
  set v := min ((r+7)%991) (991-(r+7)%991)
  have ht : b-6+6 = b := by omega
  have he := congrArg (fun x : ℕ => x*n) ht
  simp only [Nat.add_mul] at he ⊢
  constructor
  · rintro ⟨hl, hr'⟩
    by_contra! hn
    have hg : v ≤ n ∨ u+7 ≤ n ∨ u+1 ≤ n ∧ n ≤ 6 := by
      dsimp [n,u,v]
      omega
    have hn' : n ≤ 495 := by dsimp [n]; omega
    rcases hg with hv | hu | ⟨hu, hn6⟩
    · have h := Nat.mul_le_mul_left b hv
      omega
    · have h := Nat.mul_le_mul_left b hu
      rw [Nat.mul_add] at h
      omega
    · have h := Nat.mul_le_mul_left b hu
      rw [Nat.mul_add, Nat.mul_one] at h
      omega
  · intro hg
    have hh : n ≤ 3 ∧ n+1 ≤ u ∧ n+1 ≤ v := by
      dsimp [n,u,v]
      omega
    obtain ⟨hn, hu, hv⟩ := hh
    have hl := Nat.mul_le_mul_left b hu
    have hr' := Nat.mul_le_mul_left b hv
    rw [Nat.mul_add, Nat.mul_one] at hl hr'
    omega

lemma minima_eq {b : ℕ} (hb : 8 ≤ b) : localMinimum b ↔ listed (b%991) := by
  unfold localMinimum
  rw [compare (by omega) (by omega), compare (by omega) (by omega)]
  change test b ↔ listed (b%991)
  by_cases h : b < 500
  · simpa only [Nat.mod_eq_of_lt (show b < 991 by omega)] using small ⟨b,h⟩ hb
  · exact tail b (by omega)

end Approx498751

theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  exact ⟨Approx498751.branch_cont, fun _ hb => Approx498751.branch_eq hb,
    fun _ hb => Approx498751.minima_eq hb⟩
