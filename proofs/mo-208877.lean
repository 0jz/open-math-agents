import OMAStatements.S_mo_208877
import Mathlib

namespace OMA.W228

open OMA.S_mo_208877

theorem prim (n : ℕ) (hn : 0 < n) : IsPrimitiveRoot (ω n) n := by
  have h := (Complex.isPrimitiveRoot_exp n (Nat.pos_iff_ne_zero.mp hn)).inv
  have e : ω n = (Complex.exp (2 * Real.pi * Complex.I / n))⁻¹ := by
    unfold ω
    rw [← Complex.exp_neg]
    congr 1
    ring
  rw [e]
  exact h

theorem conjw (n : ℕ) (hn : 0 < n) : (starRingEnd ℂ) (ω n) = (ω n)⁻¹ := by
  have h1 : ‖ω n‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (prim n hn).pow_eq_one (Nat.pos_iff_ne_zero.mp hn)
  exact (Complex.inv_eq_conj h1).symm

theorem orth (n : ℕ) (hn : 0 < n) (t t' : Fin n) :
    ∑ s : Fin n, ω n ^ ((t : ℕ) * (s : ℕ)) * (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * (s : ℕ)))
      = if t = t' then (n : ℂ) else 0 := by
  have hp := prim n hn
  have hw0 : ω n ≠ 0 := hp.ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have hterm : ∀ s : ℕ, ω n ^ ((t : ℕ) * s) * (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * s))
      = (ω n ^ (t : ℕ) * ((ω n)⁻¹) ^ (t' : ℕ)) ^ s := by
    intro s
    rw [map_pow, conjw n hn, pow_mul, pow_mul, ← mul_pow]
  have hsum : ∑ s : Fin n, ω n ^ ((t : ℕ) * (s : ℕ)) * (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * (s : ℕ)))
      = ∑ s ∈ Finset.range n, (ω n ^ (t : ℕ) * ((ω n)⁻¹) ^ (t' : ℕ)) ^ s := by
    rw [← Fin.sum_univ_eq_sum_range (fun s => (ω n ^ (t : ℕ) * ((ω n)⁻¹) ^ (t' : ℕ)) ^ s) n]
    exact Finset.sum_congr rfl (fun s _ => hterm s)
  rw [hsum]
  by_cases htt : t = t'
  · subst htt
    have : ω n ^ (t : ℕ) * ((ω n)⁻¹) ^ (t : ℕ) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
    rw [this]
    simp
  · rw [if_neg htt]
    have hz1 : ω n ^ (t : ℕ) * ((ω n)⁻¹) ^ (t' : ℕ) ≠ 1 := by
      intro h
      apply htt
      have h2 : ω n ^ (t : ℕ) = ω n ^ (t' : ℕ) := by
        have h3 : (ω n) ^ (t' : ℕ) ≠ 0 := pow_ne_zero _ hw0
        rw [inv_pow] at h
        field_simp at h
        exact h
      exact Fin.ext (hp.pow_inj t.2 t'.2 h2)
    have hzn : (ω n ^ (t : ℕ) * ((ω n)⁻¹) ^ (t' : ℕ)) ^ n = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (t : ℕ) n, mul_comm (t' : ℕ) n, pow_mul, pow_mul,
        inv_pow, hp.pow_eq_one]
      simp
    rw [geom_sum_eq hz1, hzn]
    simp

theorem parseval (n : ℕ) (hn : 0 < n) (x : Fin n → ℂ) :
    ∑ s : Fin n, ‖dft n x s‖ ^ 2 = n * ∑ t : Fin n, ‖x t‖ ^ 2 := by
  have hC : (∑ s : Fin n, ((‖dft n x s‖ ^ 2 : ℝ) : ℂ)) = ((n * ∑ t : Fin n, ‖x t‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ s : Fin n, ((‖dft n x s‖ ^ 2 : ℝ) : ℂ) =
        ∑ t : Fin n, ∑ t' : Fin n, (x t * (starRingEnd ℂ) (x t')) *
          (ω n ^ ((t : ℕ) * (s : ℕ)) * (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * (s : ℕ)))) := by
      intro s
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold dft
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun t' _ => ?_))
      rw [map_mul, mul_comm (s : ℕ) (t : ℕ), mul_comm (s : ℕ) (t' : ℕ)]
      ring
    rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_comm]
    have h2 : ∀ t : Fin n, ∑ s : Fin n, ∑ t' : Fin n, (x t * (starRingEnd ℂ) (x t')) *
          (ω n ^ ((t : ℕ) * (s : ℕ)) * (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * (s : ℕ))))
        = (n : ℂ) * ((‖x t‖ ^ 2 : ℝ) : ℂ) := by
      intro t
      rw [Finset.sum_comm]
      have h3 : ∀ t' : Fin n, ∑ s : Fin n, (x t * (starRingEnd ℂ) (x t')) *
          (ω n ^ ((t : ℕ) * (s : ℕ)) * (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * (s : ℕ))))
          = (x t * (starRingEnd ℂ) (x t')) * (if t = t' then (n : ℂ) else 0) := by
        intro t'
        rw [← Finset.mul_sum, orth n hn t t']
      rw [Finset.sum_congr rfl (fun t' _ => h3 t')]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
    rw [Finset.sum_congr rfl (fun t _ => h2 t), ← Finset.mul_sum]
    push_cast
    rfl
  have hC' : ((∑ s : Fin n, ‖dft n x s‖ ^ 2 : ℝ) : ℂ) = ((n * ∑ t : Fin n, ‖x t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hC]
    push_cast
    rfl
  exact_mod_cast hC'

theorem part2 (n : ℕ) (hn : 0 < n) (x : Fin n → ℂ) :
    ∃ s : Fin n, Real.sqrt (∑ t, ‖x t‖ ^ 2) ≤ ‖dft n x s‖ := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hA : 0 ≤ ∑ t : Fin n, ‖x t‖ ^ 2 := Finset.sum_nonneg (fun t _ => by positivity)
  have h1 : ∀ s : Fin n, ‖dft n x s‖ ^ 2 < ∑ t : Fin n, ‖x t‖ ^ 2 := by
    intro s
    have h := hcon s
    have h2 : ‖dft n x s‖ ^ 2 < (Real.sqrt (∑ t : Fin n, ‖x t‖ ^ 2)) ^ 2 :=
      pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
    rwa [Real.sq_sqrt hA] at h2
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h3 := Finset.sum_lt_sum_of_nonempty hne (fun s _ => h1 s)
  rw [parseval n hn x] at h3
  simp at h3

end OMA.W228

theorem OMA.solution : type_of% @OMA.S_mo_208877.main := by
  intro n hn
  refine ⟨OMA.W228.orth n hn, OMA.W228.part2 n hn, ?_⟩
  intro x hx
  obtain ⟨s, hs⟩ := OMA.W228.part2 n hn x
  refine ⟨s, ?_⟩
  have h1 : ∑ t : Fin n, ‖x t‖ ^ 2 = (n : ℝ) := by
    have : ∀ t : Fin n, ‖x t‖ ^ 2 = 1 := by
      intro t
      rcases hx t with h | h <;> simp [h]
    simp [this]
  rwa [h1] at hs
