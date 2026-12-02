import OMAStatements.S_mo_297397
import Mathlib

open Finset ArithmeticFunction OMA.S_mo_297397

private lemma block (N : ℕ) :
    (∑ n ∈ Ioc 0 N, M (N / n)) = ∑ m ∈ Ioc 0 N, ∑ p ∈ m.divisorsAntidiagonal, moebius p.2 := by
  classical
  unfold M
  rw [sum_sigma', sum_sigma']
  apply sum_bij' (fun (a : Σ _ : ℕ, ℕ) _ => (⟨a.1*a.2,(a.1,a.2)⟩ : Σ _ : ℕ, ℕ × ℕ)) (fun (b : Σ _ : ℕ, ℕ × ℕ) _ => (⟨b.2.1,b.2.2⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨n,k⟩ h
    simp only [mem_sigma, mem_Ioc] at h ⊢
    have hk := (Nat.le_div_iff_mul_le h.1.1).mp h.2.2
    simp only [Nat.mem_divisorsAntidiagonal]
    rw [Nat.mul_comm] at hk
    aesop
  · rintro ⟨m,n,k⟩ h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hm,hN⟩, he,_⟩ := h
    change n*k = m at he
    subst m
    have hn : 0 < n := by by_contra! hh; simp_all
    have hk : 0 < k := by by_contra! hh; simp_all
    exact ⟨⟨hn, by nlinarith⟩, hk, (Nat.le_div_iff_mul_le hn).mpr (by simpa [Nat.mul_comm] using hN)⟩
  · intros; rfl
  · rintro ⟨m,n,k⟩ h
    have he := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1
    change n*k = m at he
    subst m
    rfl
  · intros; rfl

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  rw [block]
  have hh (m : ℕ) : (∑ p ∈ m.divisorsAntidiagonal, moebius p.2) = (1 : ArithmeticFunction ℤ) m := by
    rw [← ArithmeticFunction.coe_zeta_mul_moebius, ArithmeticFunction.mul_apply]
    apply sum_congr rfl
    intro p hp
    cases N
    · trivial
    · aesop
  simp_rw [hh, ArithmeticFunction.one_apply]
  simp [hN]
