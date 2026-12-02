import OMAStatements.S_mo_156106
import Mathlib

namespace OMA.P231

open Finset

theorem lemA (w n k : ℕ) : OMA.S_mo_156106.p w n (k + 1) ≤ (n + 1) ^ k := by
  unfold OMA.S_mo_156106.p
  calc _ ≤ (Fintype.piFinset fun _ : Fin k => range (n + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun f i => f (Fin.castSucc i))
        · intro f hf
          simp only [Finset.coe_filter, Finset.mem_coe, Fintype.mem_piFinset, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq, mem_range, coe_range, Set.mem_Iio, mem_filter] at hf ⊢
          intro i
          exact hf.1 _
        · intro f hf f' hf' h
          simp only [Finset.coe_filter, Finset.mem_coe, Fintype.mem_piFinset, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq, mem_range, coe_range, Set.mem_Iio, mem_filter] at hf hf'
          have hc : ∀ i : Fin k, f (Fin.castSucc i) = f' (Fin.castSucc i) := fun i => congrFun h i
          have s1 := hf.2.2
          have s2 := hf'.2.2
          rw [Fin.sum_univ_castSucc] at s1 s2
          have hs : ∑ i : Fin k, f (Fin.castSucc i) = ∑ i : Fin k, f' (Fin.castSucc i) :=
            Finset.sum_congr rfl (fun i _ => hc i)
          funext i
          refine Fin.lastCases ?_ (fun j => hc j) i
          omega
    _ = _ := by simp

theorem lemSum (n r : ℕ) : ∑ w ∈ range (r * n + 1), OMA.S_mo_156106.p w n r =
    ((Fintype.piFinset fun _ : Fin r => range (n + 1)).filter
      (fun f => ∀ i j : Fin r, i ≤ j → f i ≤ f j)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => ∑ i, f i) (t := range (r * n + 1))]
  · apply Finset.sum_congr rfl
    intro w _
    unfold OMA.S_mo_156106.p
    rw [Finset.filter_filter]
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_coe, Fintype.mem_piFinset, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq, mem_range, coe_range, Set.mem_Iio, mem_filter] at hf ⊢
    have : ∑ i, f i ≤ ∑ _i : Fin r, n := Finset.sum_le_sum (fun i _ => by
      have := hf.1 i; simp at this; omega)
    simp at this
    nlinarith

theorem lemLow (n r M : ℕ) (hM : r * M ≤ n + 1) : M ^ r ≤
    ((Fintype.piFinset fun _ : Fin r => range (n + 1)).filter
      (fun f => ∀ i j : Fin r, i ≤ j → f i ≤ f j)).card := by
  calc M ^ r = (Fintype.piFinset fun _ : Fin r => range M).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun g i => i.val * M + g i)
      · intro g hg
        simp only [Finset.coe_filter, Finset.mem_coe, Fintype.mem_piFinset, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq, mem_range, coe_range, Set.mem_Iio, mem_filter] at hg ⊢
        constructor
        · intro i
          have h1 := hg i
          have h2 := i.isLt
          have : (i.val + 1) * M ≤ r * M := Nat.mul_le_mul_right _ h2
          nlinarith
        · intro i j hij
          rcases lt_or_eq_of_le hij with h | h
          · have h1 := hg i
            have : i.val + 1 ≤ j.val := h
            have : (i.val + 1) * M ≤ j.val * M := Nat.mul_le_mul_right _ this
            nlinarith
          · rw [h]
      · intro g _ g' _ h
        funext i
        have := congrFun h i
        simp only at this
        omega

theorem lemPos (n s : ℕ) : 0 < OMA.S_mo_156106.p (n * s) n (2 * s) := by
  unfold OMA.S_mo_156106.p
  apply Finset.card_pos.mpr
  refine ⟨fun i => if i.val < s then 0 else n, ?_⟩
  simp only [mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨fun i => by split_ifs <;> omega, fun i j hij => ?_, ?_⟩
  · have : i.val ≤ j.val := hij
    split_ifs <;> omega
  · rw [Fin.sum_univ_eq_sum_range (fun i => if i < s then 0 else n) (2 * s)]
    rw [show 2 * s = s + s by ring, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun i hi => by simp at hi; simp [hi])]
    simp [mul_comm]

end OMA.P231

theorem OMA.solution : type_of% @OMA.S_mo_156106.main := by
  intro s hs
  set r := 2 * s with hrdef
  have hr1 : 1 ≤ r := by omega
  have hr : r - 1 + 1 = r := by omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hlim : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 * (r : ℝ)) ^ r)
      Filter.atTop Filter.atTop := by
    apply Filter.Tendsto.atTop_div_const (by positivity)
    exact Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop (2 * r)] with n hn
  have hnum := OMA.P231.lemSum n r
  rw [show 2 * n * s = r * n by rw [hrdef]; ring]
  set M := (n + 1) / r with hMdef
  have hM : r * M ≤ n + 1 := Nat.mul_div_le (n + 1) r
  have hM2 : n + 1 < r * (M + 1) := by
    have := Nat.lt_mul_div_succ (n + 1) (show 0 < r by omega)
    rw [hMdef]; linarith
  have hlow := OMA.P231.lemLow n r M hM
  have hden := OMA.P231.lemA (n * s) n (r - 1)
  rw [hr] at hden
  have hpos := OMA.P231.lemPos n s
  -- real versions
  have hnumR : ((M : ℝ)) ^ r ≤ ∑ w ∈ Finset.range (r * n + 1), (OMA.S_mo_156106.p w n r : ℝ) := by
    rw [← Nat.cast_sum, hnum]; exact_mod_cast hlow
  have hdenR : (OMA.S_mo_156106.p (n * s) n r : ℝ) ≤ ((n : ℝ) + 1) ^ (r - 1) := by
    exact_mod_cast hden
  have hposR : (0 : ℝ) < OMA.S_mo_156106.p (n * s) n r := by exact_mod_cast hpos
  have hMR : ((n : ℝ) + 1) / (2 * r) ≤ M := by
    have h1 : ((n : ℝ) + 1) < r * ((M : ℝ) + 1) := by exact_mod_cast hM2
    have h2 : (2 * r : ℝ) ≤ n + 1 := by
      have : 2 * r ≤ n + 1 := by omega
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [le_div_iff₀ hposR]
  have hpw : ((n : ℝ) + 1) ^ r = ((n : ℝ) + 1) ^ (r - 1) * ((n : ℝ) + 1) := by
    rw [← pow_succ, hr]
  calc ((n : ℝ) + 1) / (2 * r) ^ r * (OMA.S_mo_156106.p (n * s) n r : ℝ)
      ≤ ((n : ℝ) + 1) / (2 * r) ^ r * ((n : ℝ) + 1) ^ (r - 1) :=
        mul_le_mul_of_nonneg_left hdenR (by positivity)
    _ = (((n : ℝ) + 1) / (2 * r)) ^ r := by
        rw [div_pow, hpw]; field_simp
    _ ≤ (M : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hMR r
    _ ≤ _ := hnumR

