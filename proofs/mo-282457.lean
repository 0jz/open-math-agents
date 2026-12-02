import OMAStatements.S_mo_282457
import Mathlib

namespace OMA.S_mo_282457

theorem solution_aux : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp _ hndvd6a hdisc
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd2 : ¬ (p : ℤ) ∣ 2 := fun h => hndvd6a (dvd_trans h ⟨3 * a, by ring⟩)
  have hndvda : ¬ (p : ℤ) ∣ a := fun h => hndvd6a (dvd_trans h ⟨6, by ring⟩)
  have hndvd2a : ¬ (p : ℤ) ∣ 2 * a := fun h =>
    (hpZ.dvd_or_dvd h).elim hndvd2 hndvda
  have hndvd4a : ¬ (p : ℤ) ∣ 4 * a := fun h => by
    have h4 : 4 * a = 2 * (2 * a) := by ring
    rw [h4] at h
    exact (hpZ.dvd_or_dvd h).elim hndvd2 hndvd2a
  have hcop : IsCoprime (p : ℤ) (2 * a) := by
    have hgcd : Int.gcd (p : ℤ) (2 * a) = 1 := by
      have hd : Int.gcd (p : ℤ) (2 * a) ∣ p := by
        have := Int.gcd_dvd_left (p : ℤ) (2 * a)
        exact Int.ofNat_dvd.mp this
      rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hpeq
      · exact h1
      · exfalso
        have hd2 : (Int.gcd (p : ℤ) (2 * a) : ℤ) ∣ 2 * a := Int.gcd_dvd_right (p : ℤ) (2 * a)
        rw [hpeq] at hd2
        exact hndvd2a hd2
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hgcd
  obtain ⟨u, v, huv⟩ := hcop
  let n : ℤ := -v * (b + a * r)
  have hlin : (p : ℤ) ∣ 2 * a * n + (b + a * r) := by
    refine ⟨u * (b + a * r), ?_⟩
    have h1 : (p : ℤ) * u + (2 * a) * v = 1 := by
      calc (p : ℤ) * u + 2 * a * v = u * (p : ℤ) + v * (2 * a) := by ring
        _ = 1 := huv
    have h2 : 2 * a * n + (b + a * r) = (1 - 2 * a * v) * (b + a * r) := by
      dsimp only [n]; ring
    rw [h2]
    have h3 : 1 - 2 * a * v = (p : ℤ) * u := by linarith
    rw [h3]; ring
  refine ⟨n, ?_, ?_⟩
  · have h4 : (p : ℤ) ∣ 4 * a * (a * n ^ 2 + b * n + c) := by
      have hid : 4 * a * (a * n ^ 2 + b * n + c) =
          (2 * a * n + (b + a * r)) * (2 * a * n + b - a * r) +
            (a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c)) := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hlin _) hdisc
    exact (hpZ.dvd_or_dvd h4).resolve_left hndvd4a
  · have h4 : (p : ℤ) ∣ 4 * a * (a * (n + r) ^ 2 + b * (n + r) + c) := by
      have hid : 4 * a * (a * (n + r) ^ 2 + b * (n + r) + c) =
          (2 * a * n + (b + a * r)) * (2 * a * n + b + 3 * a * r) +
            (a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c)) := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hlin _) hdisc
    exact (hpZ.dvd_or_dvd h4).resolve_left hndvd4a

end OMA.S_mo_282457

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := OMA.S_mo_282457.solution_aux
