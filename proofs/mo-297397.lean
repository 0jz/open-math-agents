import OMAStatements.S_mo_297397

namespace OMA.S_mo_297397

private lemma w_main : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Ioc 0 N, M (N / n) = 1 := by
  intro N hN
  have h1 : ∑ n ∈ Finset.Ioc 0 N, M (N / n) =
      ∑ m ∈ Finset.Ioc 0 N, ∑ k ∈ m.divisors, ArithmeticFunction.moebius k := by
    simp only [M]
    rw [← Finset.sum_sigma (Finset.Ioc 0 N) (fun n => Finset.Ioc 0 (N / n))
          (fun p : (_ : ℕ) × ℕ => ArithmeticFunction.moebius p.2),
        ← Finset.sum_sigma (Finset.Ioc 0 N) (fun m => m.divisors)
          (fun p : (_ : ℕ) × ℕ => ArithmeticFunction.moebius p.2)]
    refine Finset.sum_bij (fun p _ => (⟨p.1 * p.2, p.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
    · intro ⟨n, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hp ⊢
      have hnk : n * k ≤ N := by
        have := Nat.mul_le_mul_left n hp.2.2
        exact le_trans this (Nat.mul_div_le N n)
      refine ⟨⟨Nat.mul_pos hp.1.1 hp.2.1, hnk⟩, dvd_mul_left k n, (Nat.mul_pos hp.1.1 hp.2.1).ne'⟩
    · intro ⟨n₁, k₁⟩ hp₁ ⟨n₂, k₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp₁ hp₂
      have hk : k₁ = k₂ := congrArg Sigma.snd heq
      subst hk
      have hn : n₁ * k₁ = n₂ * k₁ := congrArg Sigma.fst heq
      have hne : n₁ = n₂ := Nat.eq_of_mul_eq_mul_right hp₁.2.1 hn
      subst hne; rfl
    · intro ⟨m, k⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hq
      obtain ⟨n, hn⟩ := hq.2.1
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hq.2.1 hq.1.1
      have hn_pos : 0 < n := by
        by_contra h0
        have : n = 0 := by omega
        rw [this, mul_zero] at hn; omega
      have hn_le : n ≤ N := by
        have : n ≤ k * n := Nat.le_mul_of_pos_left n hk_pos
        omega
      have hk_le : k ≤ N / n := by
        rw [Nat.le_div_iff_mul_le hn_pos]
        linarith
      refine ⟨⟨n, k⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ioc]
        exact ⟨⟨hn_pos, hn_le⟩, ⟨hk_pos, hk_le⟩⟩
      · exact Sigma.ext (by dsimp only; linarith) (heq_of_eq rfl)
    · intro ⟨n, k⟩ _; rfl
  rw [h1]
  have hmob : ∀ m ∈ Finset.Ioc 0 N,
      ∑ k ∈ m.divisors, ArithmeticFunction.moebius k = if m = 1 then 1 else 0 := by
    intro m hm
    have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    have hsum : ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 *
        ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
        ∑ k ∈ m.divisors, ArithmeticFunction.moebius k := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun d e =>
        ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hm0 : m ≠ 0 := (Finset.mem_Ioc.mp hm).1.ne'
      have hdiv_ne : m / k ≠ 0 := by
        have hle : k ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hk)
        have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
        exact (Nat.div_pos hle hk0).ne'
      simp [ArithmeticFunction.zeta_apply, hdiv_ne]
    rw [← hsum]
    exact h
  rw [Finset.sum_congr rfl hmob, Finset.sum_ite_eq']
  simp [hN]

end OMA.S_mo_297397

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := OMA.S_mo_297397.w_main
