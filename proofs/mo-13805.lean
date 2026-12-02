import OMAStatements.S_mo_13805
import Mathlib

namespace OMA.S_mo_13805

private lemma hecke_mobius :
    ∀ (R : Type) [CommRing R] (T : ℕ → R),
      (∀ m n : ℕ, 0 < m → 0 < n →
        T m * T n = ∑ d ∈ (Nat.gcd m n).divisors, T (m * n / d ^ 2)) →
      ∀ m n : ℕ, 0 < m → 0 < n →
        T (m * n) = ∑ d ∈ (Nat.gcd m n).divisors,
          (ArithmeticFunction.moebius d : R) * (T (m / d) * T (n / d)) := by
  intro R _ T hmul m n hm hn
  set g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hrhs : ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : R) * (T (m / d) * T (n / d)) =
      ∑ d ∈ g.divisors, ∑ e ∈ (g / d).divisors,
        (ArithmeticFunction.moebius d : R) * T (m * n / (d * e) ^ 2) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hdm : d ∣ m := dvd_trans hdg (Nat.gcd_dvd_left m n)
    have hdn : d ∣ n := dvd_trans hdg (Nat.gcd_dvd_right m n)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdg hg_pos
    have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdm) hd_pos
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd_pos
    rw [hmul (m / d) (n / d) hmd_pos hnd_pos, Finset.mul_sum]
    have hgcd_div : Nat.gcd (m / d) (n / d) = g / d := by
      rcases hdm with ⟨a, rfl⟩
      rcases hdn with ⟨b, rfl⟩
      rw [Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos]
      change Nat.gcd a b = Nat.gcd (d * a) (d * b) / d
      rw [Nat.gcd_mul_left, Nat.mul_div_cancel_left _ hd_pos]
    rw [hgcd_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 2
    rcases hdm with ⟨a, rfl⟩
    rcases hdn with ⟨b, rfl⟩
    rw [Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos]
    have hnum : d * a * (d * b) = d ^ 2 * (a * b) := by ring
    have hden : (d * e) ^ 2 = d ^ 2 * e ^ 2 := by ring
    rw [hnum, hden, Nat.mul_div_mul_left _ _ (pow_pos hd_pos 2)]
  rw [hrhs]
  have hswap : ∑ d ∈ g.divisors, ∑ e ∈ (g / d).divisors,
        (ArithmeticFunction.moebius d : R) * T (m * n / (d * e) ^ 2) =
      ∑ k ∈ g.divisors, (∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : R)) *
        T (m * n / k ^ 2) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, e⟩ h
      simp only [Finset.mem_sigma, Nat.mem_divisors] at h ⊢
      rcases h with ⟨⟨hdg, hg0⟩, ⟨he, hgd0⟩⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdg hg_pos
      have hde_g : d * e ∣ g := by
        rcases he with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have h1 := Nat.mul_div_cancel' hdg
        calc g = d * (g / d) := h1.symm
          _ = d * (e * c) := by rw [hc]
          _ = d * e * c := by ring
      have hde0 : d * e ≠ 0 := by
        intro h0; rw [h0, zero_dvd_iff] at hde_g; exact hg0 hde_g
      exact ⟨⟨hde_g, hg0⟩, ⟨dvd_mul_right d e, hde0⟩⟩
    · rintro ⟨d1, e1⟩ h1 ⟨d2, e2⟩ h2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hmul_eq, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at h1
      have hd_pos : 0 < d1 := Nat.pos_of_dvd_of_pos h1.1.1 hg_pos
      have he_eq : e1 = e2 := Nat.eq_of_mul_eq_mul_left hd_pos hmul_eq
      subst he_eq; rfl
    · rintro ⟨k, d⟩ h
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at h
      rcases h with ⟨⟨hkg, hg0⟩, ⟨hdk, hk0⟩⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (dvd_trans hdk hkg) hg_pos
      refine ⟨⟨d, k / d⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors]
        have hdg : d ∣ g := dvd_trans hdk hkg
        have hgd0 : g / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hg_pos hdg) hd_pos)
        have hkd_gd : k / d ∣ g / d := by
          rcases hdk with ⟨e, rfl⟩
          rcases hkg with ⟨c, hc⟩
          rw [Nat.mul_div_cancel_left _ hd_pos]
          refine ⟨c, ?_⟩
          have : g = d * (e * c) := by rw [hc]; ring
          rw [this, Nat.mul_div_cancel_left _ hd_pos]
        exact ⟨⟨hdg, hg0⟩, ⟨hkd_gd, hgd0⟩⟩
      · simp only [Nat.mul_div_cancel' hdk]
    · intro p _; rfl
  rw [hswap]
  have h1mem : 1 ∈ g.divisors := Nat.one_mem_divisors.mpr (Nat.ne_of_gt hg_pos)
  rw [Finset.sum_eq_single 1]
  · simp
  · intro k hk hk1
    have hsum0 : ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : R) = 0 := by
      have hz : ∑ d ∈ k.divisors, ArithmeticFunction.moebius d = 0 := by
        have h : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) k =
            ∑ d ∈ k.divisors, ArithmeticFunction.moebius d :=
          ArithmeticFunction.coe_mul_zeta_apply
        rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
        simpa [ArithmeticFunction.one_apply, hk1] using h.symm
      rw [← Int.cast_sum, hz, Int.cast_zero]
    rw [hsum0, zero_mul]
  · intro h; exact absurd h1mem h

end OMA.S_mo_13805

theorem OMA.solution : type_of% @OMA.S_mo_13805.main :=
  OMA.S_mo_13805.hecke_mobius
