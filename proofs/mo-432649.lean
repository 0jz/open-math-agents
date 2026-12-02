import OMAStatements.S_mo_432649
import Mathlib

namespace W267_432649

lemma pc_succ (k : ℕ) : Nat.primeCounting (k + 1) =
    Nat.primeCounting k + if Nat.Prime (k + 1) then 1 else 0 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]

lemma L_div (m p : ℕ) (hm : m ≠ 0) (hp : p.Prime) (hpm : p ∣ m) :
    (-1 : ℤ) ^ (ArithmeticFunction.cardFactors (m / p)) =
      - (-1 : ℤ) ^ (ArithmeticFunction.cardFactors m) := by
  have hq : m / p ≠ 0 := by
    intro h
    rcases Nat.div_eq_zero_iff.mp h with h | h
    · exact hp.ne_zero h
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm) (by omega)
  have : m = p * (m / p) := (Nat.mul_div_cancel' hpm).symm
  conv_rhs => rw [this, ArithmeticFunction.cardFactors_mul hp.ne_zero hq,
    ArithmeticFunction.cardFactors_apply_prime hp]
  rw [add_comm, pow_succ]
  ring

lemma sumdiv (m : ℕ) (hm : 2 ≤ m) :
    ∑ v ∈ Finset.Icc 1 (m - 1),
      (if v ∣ m ∧ Nat.Prime (m / v) then (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) else 0)
      = - (m.primeFactors.card : ℤ) * (-1 : ℤ) ^ (ArithmeticFunction.cardFactors m) := by
  rw [← Finset.sum_filter]
  have hm0 : m ≠ 0 := by omega
  have hfil : (Finset.Icc 1 (m - 1)).filter (fun v => v ∣ m ∧ Nat.Prime (m / v)) =
      m.primeFactors.image (fun p => m / p) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hv, hpr⟩
      refine ⟨m / v, ⟨hpr, Nat.div_dvd_of_dvd hv, hm0⟩, Nat.div_div_self hv hm0⟩
    · rintro ⟨p, ⟨hp, hpm, -⟩, rfl⟩
      have hle : p ≤ m := Nat.le_of_dvd (by omega) hpm
      refine ⟨⟨Nat.div_pos hle hp.pos, ?_⟩, Nat.div_dvd_of_dvd hpm, ?_⟩
      · have := Nat.div_lt_self (n := m) (k := p) (by omega) hp.one_lt
        omega
      · rw [Nat.div_div_self hpm hm0]; exact hp
  rw [hfil, Finset.sum_image]
  · rw [Finset.sum_congr rfl (fun p hp => L_div m p hm0 (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))]
    simp
  · intro p hp q hq hpq
    have h1 := Nat.dvd_of_mem_primeFactors hp
    have h2 := Nat.dvd_of_mem_primeFactors hq
    have := congrArg (fun x => m / x) hpq
    simp only at this
    rwa [Nat.div_div_self h1 hm0, Nat.div_div_self h2 hm0] at this

lemma key (n : ℕ) : ∑ v ∈ Finset.Icc 1 n,
    ((Nat.primeCounting (n / v) : ℤ) + (v.primeFactors.card : ℤ)) *
      (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.div_self (by omega)]
    have hstep : ∀ v ∈ Finset.Icc 1 n,
        ((Nat.primeCounting ((n + 1) / v) : ℤ) + (v.primeFactors.card : ℤ)) *
          (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) =
        ((Nat.primeCounting (n / v) : ℤ) + (v.primeFactors.card : ℤ)) *
          (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) +
        (if v ∣ n + 1 ∧ Nat.Prime ((n + 1) / v) then
          (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) else 0) := by
      intro v hv
      rw [Nat.succ_div]
      by_cases hd : v ∣ n + 1
      · have hq : (n + 1) / v = n / v + 1 := by rw [Nat.succ_div, if_pos hd]
        rw [if_pos hd, pc_succ, ← hq]
        by_cases hp : Nat.Prime ((n + 1) / v)
        · rw [if_pos hp, if_pos ⟨hd, hp⟩]; push_cast; ring
        · rw [if_neg hp, if_neg (fun h => hp h.2)]; simp
      · rw [if_neg hd, if_neg (fun h => hd h.1)]; simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih]
    rcases Nat.lt_or_ge n 1 with h0 | h1
    · have : n = 0 := by omega
      subst this
      simp
    · have := sumdiv (n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [this]
      simp [Nat.primeCounting_one]

end W267_432649

theorem OMA.solution : type_of% @OMA.S_mo_432649.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hk := W267_432649.key n
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ n), Finset.sum_insert (by simp)] at hk
    simp only [Nat.div_one, Nat.primeFactors_one, Finset.card_empty, Nat.cast_zero, add_zero,
      ArithmeticFunction.cardFactors_one, pow_zero, mul_one, Nat.reduceAdd] at hk
    linarith
