import OMAStatements.S_mo_309781

namespace OMA.Sol309781

theorem aut_sq (f : MulAut (Multiplicative ℤ)) : f * f = 1 := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, f (Multiplicative.ofAdd 1) = Multiplicative.ofAdd c :=
    ⟨Multiplicative.toAdd (f (Multiplicative.ofAdd 1)), rfl⟩
  have hf : ∀ n : ℤ, f (Multiplicative.ofAdd n) = Multiplicative.ofAdd (n * c) := by
    intro n
    have e : Multiplicative.ofAdd n = Multiplicative.ofAdd (1 : ℤ) ^ n := by
      rw [← ofAdd_zsmul]
      exact congrArg Multiplicative.ofAdd (Int.mul_one n).symm
    rw [e, map_zpow, hc, ← ofAdd_zsmul]
    rfl
  have hd : f (Multiplicative.ofAdd (Multiplicative.toAdd (f.symm (Multiplicative.ofAdd 1)))) =
      Multiplicative.ofAdd 1 := by
    show f (f.symm (Multiplicative.ofAdd 1)) = _
    exact f.apply_symm_apply _
  rw [hf] at hd
  have hdc : Multiplicative.toAdd (f.symm (Multiplicative.ofAdd 1)) * c = 1 :=
    Multiplicative.ofAdd.injective hd
  have h1 : (Multiplicative.toAdd (f.symm (Multiplicative.ofAdd 1))).natAbs * c.natAbs = 1 := by
    rw [← Int.natAbs_mul, hdc]; rfl
  have hc' : c.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left h1
  have hc1 : c * c = 1 := by
    rw [← Int.natAbs_mul_self, hc']; rfl
  apply MulEquiv.ext
  intro x
  show f (f x) = x
  rw [← ofAdd_toAdd x, hf, hf, Int.mul_assoc, hc1, Int.mul_one]

end OMA.Sol309781

open OMA.Sol309781 in
theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  obtain ⟨k, hk⟩ := hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set u := φ (Multiplicative.ofAdd 1) with hudef
  have hu2 : u * u = 1 := aut_sq u
  have hpow : ∀ m : ℕ, φ (Multiplicative.ofAdd ((m : ℕ) : ZMod (n + 1))) = u ^ m := by
    intro m
    rw [← nsmul_one, ofAdd_nsmul, map_pow]
  have hzero : ((n + 1 : ℕ) : ZMod (n + 1)) = 0 := by
    apply Fin.ext
    show (n + 1) % (n + 1) = 0
    exact Nat.mod_self _
  have huN : u ^ (n + 1) = 1 := by
    rw [← hpow, hzero]
    exact map_one φ
  have hu1 : u = 1 := by
    have e : u ^ (n + 1) = u := by
      rw [hk, pow_succ, pow_mul, pow_two, hu2, one_pow, one_mul]
    rw [← e, huN]
  apply MonoidHom.ext
  intro x
  rw [← ofAdd_toAdd x]
  have hy : ((((Multiplicative.toAdd x : ZMod (n + 1)) : Fin (n + 1)).val : ℕ) : ZMod (n + 1)) =
      Multiplicative.toAdd x := by
    apply Fin.ext
    show ((Multiplicative.toAdd x : ZMod (n + 1)) : Fin (n + 1)).val % (n + 1) =
      ((Multiplicative.toAdd x : ZMod (n + 1)) : Fin (n + 1)).val
    exact Nat.mod_eq_of_lt ((Multiplicative.toAdd x : ZMod (n + 1)) : Fin (n + 1)).isLt
  rw [← hy, hpow, hu1, one_pow]
  rfl
