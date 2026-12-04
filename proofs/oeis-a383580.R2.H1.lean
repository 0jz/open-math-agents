import OMAReductions.R_oeis_a383580_R2

-- Step oeis-a383580.R2.H1: hypothesis H1 of reduction oeis-a383580.R2
-- Credit: @Whiteoak789
-- H1 := ∀ n t : ℕ, 3 < n →   (n-n/2)*(n-n/2+1)+(2*((n-n/2)*(n-n/2+1))+1)*((n/2)*(n/2+1)) < t →   t ≤ (P n (n/2 : ℕ)).toNat → t ∈ S n

-- Method: the reduction file itself already proves this hypothesis as `lower_half_proved`.

theorem OMA.solution : OMA.R_oeis_a383580_R2.H1 :=
  OMA.R_oeis_a383580_R2.lower_half_proved

