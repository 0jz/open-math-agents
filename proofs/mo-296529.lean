import OMAStatements.S_mo_296529
import Mathlib

namespace OMA.S_mo_296529

section Proof

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

open Classical

private lemma sq_coeff (A : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (A ^ 2) = if 2 ∣ n then PowerSeries.coeff (n / 2) A else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let ad := Finset.HasAntidiagonal.antidiagonal n
  let lt := ad.filter fun p => p.1 < p.2
  let gt := ad.filter fun p => p.2 < p.1
  let eq := ad.filter fun p => p.1 = p.2
  have hmem_ad : ∀ p : ℕ × ℕ, p ∈ ad ↔ p.1 + p.2 = n := fun p =>
    Finset.HasAntidiagonal.mem_antidiagonal
  have hpart : ad = lt ∪ gt ∪ eq := by
    ext p
    simp only [lt, gt, eq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint lt gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hd2 : Disjoint (lt ∪ gt) eq := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h1 h2⟩
  have hlt_gt : (∑ p ∈ lt, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A) =
      ∑ p ∈ gt, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨(hmem_ad p.swap).mpr (by have := (hmem_ad p).mp hp.1; dsimp; omega), hp.2⟩
    · intro p _ q _ h; exact Prod.swap_injective h
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨(hmem_ad q.swap).mpr (by have := (hmem_ad q).mp hq.1; dsimp; omega), hq.2⟩
    · intro p _; exact mul_comm _ _
  have hsplit : (∑ p ∈ ad, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A) =
      ∑ p ∈ eq, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, hlt_gt, zmod2_add_self, zero_add]
  rw [hsplit]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    have heq : eq = {(n / 2, n / 2)} := by
      ext p
      rw [Finset.mem_filter, hmem_ad, Finset.mem_singleton, Prod.ext_iff]
      omega
    rw [heq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have heq : eq = ∅ := by
      ext p
      rw [Finset.mem_filter, hmem_ad]
      simp only [Finset.notMem_empty, iff_false]
      omega
    rw [heq, Finset.sum_empty]

private lemma pow4_coeff (A : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (A ^ 4) = if 4 ∣ n then PowerSeries.coeff (n / 4) A else 0 := by
  have h4 : A ^ 4 = (A ^ 2) ^ 2 := by ring
  rw [h4, sq_coeff, sq_coeff]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    by_cases h4n : 4 ∣ n
    · have h2' : 2 ∣ n / 2 := by omega
      rw [if_pos h2', if_pos h4n, Nat.div_div_eq_div_mul]
    · have h2' : ¬ 2 ∣ n / 2 := by omega
      rw [if_neg h2', if_neg h4n]
  · have h4n : ¬ 4 ∣ n := by omega
    rw [if_neg h2, if_neg h4n]

private lemma coeff_X_mul_eq (A : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * A) =
      if 1 ≤ n then PowerSeries.coeff (n - 1) A else 0 := by
  rw [PowerSeries.coeff_mul]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_X]
  | succ m =>
    rw [if_pos (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
    rw [Finset.sum_eq_single (1, m)]
    · simp [PowerSeries.coeff_X]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ 1 := by
        intro h1
        apply hne
        exact Prod.ext h1 (by omega)
      simp [PowerSeries.coeff_X, hp1]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega

private lemma zero_mem_B : 0 ∈ B := by
  intro d hd
  simp at hd

private lemma mem_B_iff_pos {b : ℕ} (hb : 0 < b) :
    b ∈ B ↔ b % 4 ≤ 1 ∧ b / 4 ∈ B := by
  simp only [B, Set.mem_ofPred_eq]
  rw [Nat.digits_def' (by norm_num : 2 ≤ 4) hb]
  simp only [List.mem_cons, forall_eq_or_imp]

private lemma two_mul_mem_S_iff {k : ℕ} (hk : 0 < k) : 2 * k ∈ S ↔ k ∈ S := by
  constructor
  · rintro (h0 | ⟨a, b, hb, hEq⟩)
    · omega
    · cases a with
      | zero => omega
      | succ a' =>
        right
        refine ⟨a', b, hb, ?_⟩
        rw [pow_succ', mul_assoc] at hEq
        exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hEq
  · rintro (h0 | ⟨a, b, hb, hEq⟩)
    · omega
    · right
      refine ⟨a + 1, b, hb, ?_⟩
      rw [pow_succ', hEq]
      ring

private lemma odd_mem_S_iff {n : ℕ} (hodd : ¬ 2 ∣ n) :
    n ∈ S ↔ 4 ∣ (n - 1) ∧ (n - 1) / 4 ∈ B := by
  constructor
  · rintro (rfl | ⟨a, b, hb, hEq⟩)
    · exact absurd ⟨0, rfl⟩ hodd
    · cases a with
      | zero =>
        simp only [pow_zero, one_mul] at hEq
        have hsub : n - 1 = 4 * b := by omega
        rw [hsub]
        exact ⟨⟨b, rfl⟩, by simpa using hb⟩
      | succ a' =>
        exfalso
        apply hodd
        rw [hEq, pow_succ']
        exact ⟨2 ^ a' * (1 + 4 * b), by ring⟩
  · rintro ⟨hdvd, hb⟩
    right
    refine ⟨0, (n - 1) / 4, hb, ?_⟩
    simp only [pow_zero, one_mul]
    omega

private noncomputable def F4 : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if 4 ∣ n ∧ n / 4 ∈ B then 1 else 0

private lemma J_add_J_sq : J + J ^ 2 = PowerSeries.X * F4 := by
  ext n
  rw [map_add, sq_coeff, coeff_X_mul_eq]
  cases n with
  | zero =>
    have h0S : (0 : ℕ) ∈ S := Or.inl rfl
    simp [J, h0S, zmod2_add_self]
  | succ m =>
    rw [if_pos (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
    by_cases h2 : 2 ∣ m + 1
    · rw [if_pos h2]
      have hk : 0 < (m + 1) / 2 := by omega
      have hiff : m + 1 ∈ S ↔ (m + 1) / 2 ∈ S := by
        have hmul : 2 * ((m + 1) / 2) = m + 1 := by omega
        conv_lhs => rw [← hmul]
        exact two_mul_mem_S_iff hk
      have hn4 : ¬ 4 ∣ m := by omega
      simp only [J, F4, PowerSeries.coeff_mk, hiff, hn4, false_and, ↓reduceIte]
      exact zmod2_add_self _
    · rw [if_neg h2, add_zero]
      have hiff : m + 1 ∈ S ↔ 4 ∣ m ∧ m / 4 ∈ B := by
        simpa [Nat.add_sub_cancel] using odd_mem_S_iff h2
      simp only [J, F4, PowerSeries.coeff_mk, hiff]

private lemma coeff_X4_mul (A : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ 4 * A) =
      if 4 ≤ n then PowerSeries.coeff (n - 4) A else 0 := by
  have h1 : PowerSeries.X ^ 4 * A = PowerSeries.X * (PowerSeries.X * (PowerSeries.X *
      (PowerSeries.X * A))) := by ring
  rw [h1]
  rcases n with _ | _ | _ | _ | k
  · simp [coeff_X_mul_eq]
  · simp [coeff_X_mul_eq]
  · simp [coeff_X_mul_eq]
  · simp [coeff_X_mul_eq]
  · simp only [coeff_X_mul_eq]
    have h1 : 1 ≤ k + 4 := by omega
    have h2 : 1 ≤ k + 3 := by omega
    have h3 : 1 ≤ k + 2 := by omega
    have h4 : 1 ≤ k + 1 := by omega
    have h5 : 4 ≤ k + 4 := by omega
    simp [h1, h2, h3, h4, h5]

private lemma F4_eq : F4 = (1 + PowerSeries.X ^ 4) * F4 ^ 4 := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_X4_mul, pow4_coeff]
  by_cases h4 : 4 ∣ n
  · obtain ⟨b, rfl⟩ := h4
    cases b with
    | zero =>
      simp [F4, zero_mem_B]
    | succ b' =>
      set b := b' + 1
      have hb : 0 < b := Nat.succ_pos _
      have hge4 : 4 ≤ 4 * b := by omega
      rw [if_pos hge4, pow4_coeff]
      have hB : b ∈ B ↔ b % 4 ≤ 1 ∧ b / 4 ∈ B := mem_B_iff_pos hb
      have hmod : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · have h16 : 4 ∣ 4 * b ∧ 4 ∣ b := ⟨⟨b, rfl⟩, by omega⟩
        have h16_1 : 4 ∣ 4 * b - 4 := ⟨b - 1, by omega⟩
        have hn16 : ¬ 4 ∣ (4 * b - 4) / 4 := by omega
        have hdiv : (4 * b) / 4 = b := by omega
        simp only [F4, PowerSeries.coeff_mk, h16.1, h16_1, true_and, hdiv, h16.2, hn16,
          false_and, ↓reduceIte, add_zero, hB, hm]
        simp
      · have h16 : 4 ∣ 4 * b := ⟨b, rfl⟩
        have hn4b : ¬ 4 ∣ b := by omega
        have h4s : 4 ∣ 4 * b - 4 := ⟨b - 1, by omega⟩
        have h4s2 : 4 ∣ (4 * b - 4) / 4 := by omega
        have hdiv : (4 * b) / 4 = b := by omega
        have hdiv2 : (4 * b - 4) / 4 / 4 = b / 4 := by omega
        simp only [F4, PowerSeries.coeff_mk, h16, h4s, true_and, hdiv, hn4b, h4s2, hdiv2,
          false_and, ↓reduceIte, zero_add, hB, hm]
        simp
      · have h16 : 4 ∣ 4 * b := ⟨b, rfl⟩
        have hn4b : ¬ 4 ∣ b := by omega
        have h4s : 4 ∣ 4 * b - 4 := ⟨b - 1, by omega⟩
        have hn4s2 : ¬ 4 ∣ (4 * b - 4) / 4 := by omega
        have hdiv : (4 * b) / 4 = b := by omega
        simp only [F4, PowerSeries.coeff_mk, h16, h4s, true_and, hdiv, hn4b, hn4s2,
          false_and, ↓reduceIte, add_zero, hB, hm]
        simp
      · have h16 : 4 ∣ 4 * b := ⟨b, rfl⟩
        have hn4b : ¬ 4 ∣ b := by omega
        have h4s : 4 ∣ 4 * b - 4 := ⟨b - 1, by omega⟩
        have hn4s2 : ¬ 4 ∣ (4 * b - 4) / 4 := by omega
        have hdiv : (4 * b) / 4 = b := by omega
        simp only [F4, PowerSeries.coeff_mk, h16, h4s, true_and, hdiv, hn4b, hn4s2,
          false_and, ↓reduceIte, add_zero, hB, hm]
        simp
  · by_cases hge4 : 4 ≤ n
    · have hns : ¬ 4 ∣ n - 4 := by omega
      rw [if_pos hge4, pow4_coeff]
      simp [F4, h4, hns]
    · simp [F4, h4, hge4]

private theorem solution_aux :
    (J + J ^ 2) ^ 3 * (1 + PowerSeries.X ^ 4) = PowerSeries.X ^ 3 := by
  have hunit : IsUnit F4 := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc : PowerSeries.constantCoeff F4 = 1 := by
      simp [F4, zero_mem_B]
    rw [hc]
    exact isUnit_one
  have hF4_3 : F4 ^ 3 * (1 + PowerSeries.X ^ 4) = 1 := by
    have hmul : F4 * (F4 ^ 3 * (1 + PowerSeries.X ^ 4)) = F4 * 1 := by
      calc F4 * (F4 ^ 3 * (1 + PowerSeries.X ^ 4))
          = (1 + PowerSeries.X ^ 4) * F4 ^ 4 := by ring
        _ = F4 := F4_eq.symm
        _ = F4 * 1 := (mul_one F4).symm
    exact hunit.mul_left_cancel hmul
  calc (J + J ^ 2) ^ 3 * (1 + PowerSeries.X ^ 4)
      = (PowerSeries.X * F4) ^ 3 * (1 + PowerSeries.X ^ 4) := by rw [J_add_J_sq]
    _ = PowerSeries.X ^ 3 * (F4 ^ 3 * (1 + PowerSeries.X ^ 4)) := by ring
    _ = PowerSeries.X ^ 3 * 1 := by rw [hF4_3]
    _ = PowerSeries.X ^ 3 := mul_one _

end Proof

end OMA.S_mo_296529

theorem OMA.solution : type_of% @OMA.S_mo_296529.main := OMA.S_mo_296529.solution_aux
