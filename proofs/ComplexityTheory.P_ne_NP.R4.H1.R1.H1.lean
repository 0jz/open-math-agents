import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R1.H1
-- Credit: @meat-daemon-404

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.H1 := by
  intro f invert n m q h
  have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have h2nm_pos : (0 : ℚ) < (2 : ℚ) ^ (n + m) := by positivity
  rw [div_lt_iff₀ h2nm_pos]
  have hcard_sum :
      (Finset.univ.filter fun sample : (Fin n → Bool) × (Fin m → Bool) =>
        let y := f (List.ofFn sample.1)
        f (invert (n, y, List.ofFn sample.2)) = y).card =
      ∑ r : Fin m → Bool,
        (Finset.univ.filter fun x : Fin n → Bool =>
          let y := f (List.ofFn x)
          f (invert (n, y, List.ofFn r)) = y).card := by
    rw [Finset.card_filter]
    have hprod :
        ∑ sample : (Fin n → Bool) × (Fin m → Bool),
          (if f (invert (n, f (List.ofFn sample.1), List.ofFn sample.2)) = f (List.ofFn sample.1)
            then 1 else 0) =
        ∑ r : Fin m → Bool, ∑ x : Fin n → Bool,
          (if f (invert (n, f (List.ofFn x), List.ofFn r)) = f (List.ofFn x) then 1 else 0) := by
      rw [Fintype.sum_prod_type_right]
    rw [hprod]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_filter]
  have hcast :
      ((Finset.univ.filter fun sample : (Fin n → Bool) × (Fin m → Bool) =>
        let y := f (List.ofFn sample.1)
        f (invert (n, y, List.ofFn sample.2)) = y).card : ℚ) =
      ∑ r : Fin m → Bool,
        ((Finset.univ.filter fun x : Fin n → Bool =>
          let y := f (List.ofFn x)
          f (invert (n, y, List.ofFn r)) = y).card : ℚ) := by
    rw [hcard_sum, Nat.cast_sum]
  rw [hcast]
  have hlt :
      ∑ r : Fin m → Bool,
        ((Finset.univ.filter fun x : Fin n → Bool =>
          let y := f (List.ofFn x)
          f (invert (n, y, List.ofFn r)) = y).card : ℚ) <
      ∑ _r : Fin m → Bool, q * (2 : ℚ) ^ n := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => ?_
    exact (div_lt_iff₀ h2n_pos).mp (h r)
  have hconst : ∑ _r : Fin m → Bool, q * (2 : ℚ) ^ n = q * (2 : ℚ) ^ (n + m) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    ring
  linarith
