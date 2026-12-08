import OMAStatements.S_oeis_a232802

namespace OMA.R_oeis_a232802_R1

open OMA.S_oeis_a232802

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem small_cases :
    ∀ n : Fin 65,
      (Nat.sqrt (n.val.factorial + 1)) ^ 2 = n.val.factorial + 1 →
        (n.val, Nat.sqrt (n.val.factorial + 1)) = (4, 5) ∨
        (n.val, Nat.sqrt (n.val.factorial + 1)) = (5, 11) ∨
        (n.val, Nat.sqrt (n.val.factorial + 1)) = (7, 71) := by
  decide

private theorem odd_multiplier {m a k : ℕ} (hm : m ≠ 0)
    (hv : 2 ≤ m.factorization 2)
    (ha : a = 2 ^ (m.factorization 2 - 2) * k)
    (hdiv : 4 * a ∣ m) : Odd k := by
  by_contra h
  have hmod : k % 2 = 0 := by
    have hnot : k % 2 ≠ 1 := fun h₁ => h (Nat.odd_iff.mpr h₁)
    omega
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hextra : 2 ^ (m.factorization 2 + 1) ∣ 4 * a := by
    refine ⟨j, ?_⟩
    calc
      4 * a = 4 * (2 ^ (m.factorization 2 - 2) * (2 * j)) := by rw [ha, hj]
      _ = 2 ^ (m.factorization 2 - 2) * 2 ^ 3 * j := by ring
      _ = 2 ^ (m.factorization 2 + 1) * j := by
        rw [← pow_add, show m.factorization 2 - 2 + 3 = m.factorization 2 + 1 by omega]
  have htoo := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp (hextra.trans hdiv)
  omega

private theorem large_factor_forms {n y : ℕ} (hn : 65 ≤ n)
    (hy : n.factorial + 1 = y ^ 2) :
    (∃ k : ℕ, Odd k ∧
      let a := 2 ^ (n.factorial.factorization 2 - 2) * k
      n.factorial = 4 * a * (a + 1)) ∨
    (∃ k : ℕ, Odd k ∧
      let a := 2 ^ (n.factorial.factorization 2 - 2) * k
      n.factorial = 4 * (a - 1) * a) := by
  let v := n.factorial.factorization 2
  have h8 : (2 : ℕ) ^ 3 ∣ n.factorial :=
    (by decide : (2 : ℕ) ^ 3 ∣ Nat.factorial 4).trans
      (Nat.factorial_dvd_factorial (by omega : 4 ≤ n))
  have hv : 3 ≤ v :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp h8
  have heven : 2 ∣ n.factorial := (by decide : (2 : ℕ) ∣ 2 ^ 3).trans h8
  have hyMod : y % 2 = 1 := by
    by_contra h
    have hzero : y % 2 = 0 := by omega
    have hmod := congrArg (fun z : ℕ => z % 2) hy
    rw [pow_two, Nat.add_mod, Nat.mod_eq_zero_of_dvd heven, Nat.mul_mod, hzero] at hmod
    norm_num at hmod
  let t := y / 2
  have hyForm : y = 2 * t + 1 := by
    dsimp [t]
    omega
  have hf : n.factorial = 4 * (t * (t + 1)) := by
    rw [hyForm] at hy
    nlinarith only [hy]
  have hpow : (2 : ℕ) ^ v ∣ n.factorial :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mpr le_rfl
  have hpowForm : (2 : ℕ) ^ v = 4 * 2 ^ (v - 2) := by
    calc
      (2 : ℕ) ^ v = 2 ^ ((v - 2) + 2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ v)]
      _ = 4 * 2 ^ (v - 2) := by rw [pow_add]; ring
  have hsplit : 2 ^ (v - 2) ∣ t * (t + 1) := by
    obtain ⟨j, hj⟩ := hpow
    have hc : 4 * (t * (t + 1)) = 4 * (2 ^ (v - 2) * j) := by
      calc
        4 * (t * (t + 1)) = n.factorial := hf.symm
        _ = 2 ^ v * j := hj
        _ = 4 * (2 ^ (v - 2) * j) := by rw [hpowForm, mul_assoc]
    exact ⟨j, by omega⟩
  have hcop : t.Coprime (t + 1) := by simp
  have hprimePow : IsPrimePow ((2 : ℕ) ^ (v - 2)) :=
    (isPrimePow_nat_iff _).mpr ⟨2, v - 2, Nat.prime_two, by omega, rfl⟩
  rcases (hcop.isPrimePow_dvd_mul hprimePow).mp hsplit with hleft | hright
  · obtain ⟨k, hk⟩ := hleft
    have hd : 4 * t ∣ n.factorial := ⟨t + 1, by rw [hf, mul_assoc]⟩
    have hkOdd := odd_multiplier (Nat.factorial_ne_zero n) (by omega : 2 ≤ v) hk hd
    refine Or.inl ⟨k, hkOdd, ?_⟩
    change n.factorial = 4 * (2 ^ (v - 2) * k) * (2 ^ (v - 2) * k + 1)
    rw [← hk]
    exact hf.trans (mul_assoc 4 t (t + 1)).symm
  · obtain ⟨k, hk⟩ := hright
    have hd : 4 * (t + 1) ∣ n.factorial := ⟨t, by rw [hf]; ring⟩
    have hkOdd := odd_multiplier (Nat.factorial_ne_zero n) (by omega : 2 ≤ v) hk hd
    refine Or.inr ⟨k, hkOdd, ?_⟩
    change n.factorial = 4 * (2 ^ (v - 2) * k - 1) * (2 ^ (v - 2) * k)
    rw [← hk]
    simpa [mul_assoc] using hf

/-- The full power of two in one factor lies on the smaller side of the consecutive pair. -/
def H1 : Prop :=
  ∀ n k : ℕ, 65 ≤ n → Odd k →
    let a := 2 ^ (n.factorial.factorization 2 - 2) * k
    n.factorial ≠ 4 * a * (a + 1)

/-- The full power of two in one factor lies on the larger side of the consecutive pair. -/
def H2 : Prop :=
  ∀ n k : ℕ, 65 ≤ n → Odd k →
    let a := 2 ^ (n.factorial.factorization 2 - 2) * k
    n.factorial ≠ 4 * (a - 1) * a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232802.main := by
  intro h₁ h₂
  ext p
  rcases p with ⟨n, y⟩
  constructor
  · intro hp
    change 0 < n ∧ 0 < y ∧ n.factorial + 1 = y ^ 2 at hp
    by_cases hn : n < 65
    · have hroot : Nat.sqrt (n.factorial + 1) = y := by
        rw [hp.2.2, Nat.sqrt_eq']
      have hcert := small_cases ⟨n, hn⟩ (by
        change (Nat.sqrt (n.factorial + 1)) ^ 2 = n.factorial + 1
        rw [hroot]
        exact hp.2.2.symm)
      simpa only [hroot, Set.mem_insert_iff, Set.mem_singleton_iff] using hcert
    · have hge : 65 ≤ n := by omega
      rcases large_factor_forms hge hp.2.2 with ⟨k, hk, hform⟩ | ⟨k, hk, hform⟩
      · exact (h₁ n k hge hk hform).elim
      · exact (h₂ n k hge hk hform).elim
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h)
    all_goals
      change 0 < n ∧ 0 < y ∧ n.factorial + 1 = y ^ 2
      cases h
      decide

end OMA.R_oeis_a232802_R1
