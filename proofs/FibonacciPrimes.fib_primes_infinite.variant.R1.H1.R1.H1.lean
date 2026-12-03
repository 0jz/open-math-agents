import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hNp, hp5, -, hfp⟩ := h N
  exact ⟨p.fib, ⟨⟨p, rfl⟩, hfp⟩, lt_of_lt_of_le hNp (Nat.le_fib_self hp5)⟩
