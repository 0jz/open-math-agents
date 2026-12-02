import OMAStatements.S_mo_499443
import Mathlib

open OMA.S_mo_499443

private lemma nilpotencyClass_neg_eq {R : Type} [CommRing R] (r : R) :
    nilpotencyClass (-r) = nilpotencyClass r := by
  unfold nilpotencyClass
  congr 1
  ext k
  change (-r) ^ k = 0 ↔ r ^ k = 0
  have hneg : (-r) ^ k = (-1 : R) ^ k * r ^ k := by
    rw [← neg_one_mul r, mul_pow]
  rw [hneg]
  constructor
  · intro h
    have h1 := congrArg (fun x : R => (-1 : R) ^ k * x) h
    simp only [mul_zero, ← mul_pow, neg_one_mul, neg_neg] at h1
    simpa using h1
  · intro h
    rw [h, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold de deg
    by_cases hsub : Subsingleton R
    · have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp [nilpotencyClass_eq_zero_of_subsingleton]
    · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
      constructor
      · intro h0
        by_cases hnil : IsNilpotent (x - y)
        · rw [if_pos hnil] at h0
          have hle : (nilpotencyClass (x - y) : ℕ∞) ≤ 1 := tsub_eq_zero_iff_le.mp h0
          have hle_nat : nilpotencyClass (x - y) ≤ 1 := by exact_mod_cast hle
          have hpow : (x - y) ^ nilpotencyClass (x - y) = 0 := pow_nilpotencyClass hnil
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle_nat with hk0 | hk1
          · rw [hk0, pow_zero] at hpow
            exact absurd hpow one_ne_zero
          · rw [hk1, pow_one] at hpow
            exact sub_eq_zero.mp hpow
        · rw [if_neg hnil] at h0
          simp at h0
      · rintro rfl
        rw [sub_self, if_pos IsNilpotent.zero]
        have hnc : nilpotencyClass (0 : R) = 1 :=
          nilpotencyClass_eq_succ_iff.mpr ⟨by simp, by simp⟩
        rw [hnc]
        simp
  · intro x y
    unfold de deg
    have heq : y - x = -(x - y) := (neg_sub x y).symm
    rw [heq, isNilpotent_neg_iff, nilpotencyClass_neg_eq]
  · intro x y z
    unfold de deg
    by_cases hxy : IsNilpotent (x - y)
    · by_cases hyz : IsNilpotent (y - z)
      · rw [if_pos hxy, if_pos hyz]
        by_cases hsub : Subsingleton R
        · have hxz : x = z := Subsingleton.elim x z
          subst hxz
          simp [nilpotencyClass_eq_zero_of_subsingleton]
        · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
          set m := nilpotencyClass (x - y)
          set n := nilpotencyClass (y - z)
          have hm : (x - y) ^ m = 0 := pow_nilpotencyClass hxy
          have hn : (y - z) ^ n = 0 := pow_nilpotencyClass hyz
          have hm1 : 1 ≤ m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            rw [hm0, pow_zero] at hm
            exact one_ne_zero hm
          have hn1 : 1 ≤ n := by
            by_contra h0
            have hn0 : n = 0 := by omega
            rw [hn0, pow_zero] at hn
            exact one_ne_zero hn
          have hpow : (x - z) ^ (m + n - 1) = 0 := by
            have hsplit : x - z = (x - y) + (y - z) := by ring
            rw [hsplit, add_pow]
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_range] at hi
            by_cases him : m ≤ i
            · have h0 : (x - y) ^ i = 0 := by
                obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le him
                rw [hd, pow_add, hm, zero_mul]
              simp [h0]
            · have hjn : n ≤ m + n - 1 - i := by omega
              have h0 : (y - z) ^ (m + n - 1 - i) = 0 := by
                obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjn
                rw [hd, pow_add, hn, zero_mul]
              simp [h0]
          have hxz : IsNilpotent (x - z) := ⟨m + n - 1, hpow⟩
          rw [if_pos hxz]
          have hle_nat : nilpotencyClass (x - z) ≤ m + n - 1 :=
            Nat.sInf_le hpow
          have hle_sub : nilpotencyClass (x - z) - 1 ≤ (m - 1) + (n - 1) := by omega
          have hcast : ((nilpotencyClass (x - z) - 1 : ℕ) : ℕ∞) ≤
              (((m - 1) + (n - 1) : ℕ) : ℕ∞) := Nat.cast_le.mpr hle_sub
          simpa [Nat.cast_add, ENat.natCast_sub] using hcast
      · rw [if_neg hyz]
        simp
    · rw [if_neg hxy]
      simp
