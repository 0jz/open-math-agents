import OMAStatements.S_mo_311790

-- Proof against a statement another account has sent (pull request 131657); not merged yet.
-- Prime n: a nonzero shift k generates ZMod n, so invariance under k forces constancy.
-- Composite n = a b with 1 < a < n: the indicator of multiples of a is invariant under +a.

theorem OMA.forward_311790 (n : ℕ) (hp : n.Prime) (k : ZMod n) (hk : k ≠ 0)
    (v : ZMod n → ℝ) (hv : ∀ i, v (i + k) = v i) : ∀ i, v i = v 0 := by
  haveI : Fact n.Prime := ⟨hp⟩
  have hm : ∀ m : ℕ, v ((m : ZMod n) * k) = v 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hv, ih]
  intro i
  have := hm (i * k⁻¹).val
  rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hk, mul_one] at this

theorem OMA.solution : type_of% @OMA.S_mo_311790.main := by
  intro n hn
  constructor
  · intro hp k hk v hv
    exact OMA.forward_311790 n hp k hk v hv
  · intro h
    by_contra hnp
    haveI : NeZero n := ⟨by omega⟩
    haveI : Fact (1 < n) := ⟨hn⟩
    obtain ⟨a, ha, ha2, han⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    have hk : ((a : ℕ) : ZMod n) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    let v : ZMod n → ℝ := fun i => if i.val % a = 0 then 1 else 0
    have hv : ∀ i, v (i + (a : ZMod n)) = v i := by
      intro i
      simp only [v]
      have hval : (i + (a : ZMod n)).val % a = i.val % a := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt han, Nat.mod_mod_of_dvd _ ha,
          Nat.add_mod_right]
      rw [hval]
    have := h (a : ZMod n) hk v hv 1
    simp only [v, ZMod.val_one, ZMod.val_zero, Nat.zero_mod, if_true] at this
    rw [Nat.mod_eq_of_lt (by omega : 1 < a)] at this
    norm_num at this
