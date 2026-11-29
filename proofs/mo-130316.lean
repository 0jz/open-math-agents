import OMAStatements.S_mo_130316

-- Problem: A sequence based on Catalan–Mihăilescu problem
-- Upstream: formal-conjectures statements/mo-130316.lean:0 (declaration OMA.S_mo_130316.main)
-- Credit: @0jz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_130316.main := by
  intro a b n ha hb h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [pow_succ, pow_succ] at h
  have hodd : 3 ^ a % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have h3 : 2 ^ b % 3 ≠ 0 := by
    intro h0
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (Nat.dvd_of_mod_eq_zero h0)
    omega
  omega
