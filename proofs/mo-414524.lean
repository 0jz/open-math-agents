import OMAStatements.S_mo_414524
import Mathlib

namespace OMA.P_mo_414524

open Filter Topology OMA.S_mo_414524

private lemma finite_ball (R : ℝ) :
    {m : Fin 2 → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ R}.Finite := by
  set B : ℕ := Nat.ceil (max R 0) + 1
  have hsub : {m : Fin 2 → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ R} ⊆
      Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-(B : ℤ)) (B : ℤ) := by
    intro m hm i _
    have hsq : (m i : ℝ) ^ 2 ≤ ∑ j : Fin 2, (m j : ℝ) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (m j : ℝ)) (Finset.mem_univ i)
    have habs : |(m i : ℝ)| ≤ Real.sqrt (∑ j : Fin 2, (m j : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hR : |(m i : ℝ)| ≤ (B : ℝ) := by
      have h1 : R ≤ max R 0 := le_max_left _ _
      have h2 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max R 0) : ℝ) ≤ (B : ℝ) := by
        dsimp [B]; push_cast; linarith
      linarith [hm.2]
    rw [abs_le] at hR
    exact ⟨by exact_mod_cast hR.1, by exact_mod_cast hR.2⟩
  exact ((Set.Finite.pi fun _ : Fin 2 => Set.finite_Icc _ _)).subset hsub

private lemma harmonic_lower (N : ℕ) :
    ((N : ℝ) / 2) ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ N), (1 : ℝ) / (k : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpow : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
    have hsplit : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (N + 1)), (1 : ℝ) / (k : ℝ) =
        (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ N), (1 : ℝ) / (k : ℝ)) +
        (∑ k ∈ Finset.Icc (2 ^ N + 1 : ℕ) (2 ^ (N + 1)), (1 : ℝ) / (k : ℝ)) := by
      have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by norm_num)
      have hunion : Finset.Icc (1 : ℕ) (2 ^ (N + 1)) =
          Finset.Icc (1 : ℕ) (2 ^ N) ∪ Finset.Icc (2 ^ N + 1 : ℕ) (2 ^ (N + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ N))
          (Finset.Icc (2 ^ N + 1 : ℕ) (2 ^ (N + 1))) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      rw [hunion, Finset.sum_union hdisj]
    have htail : (1 / 2 : ℝ) ≤
        ∑ k ∈ Finset.Icc (2 ^ N + 1 : ℕ) (2 ^ (N + 1)), (1 : ℝ) / (k : ℝ) := by
      have hlb : ∑ _k ∈ Finset.Icc (2 ^ N + 1 : ℕ) (2 ^ (N + 1)), (1 : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.Icc (2 ^ N + 1 : ℕ) (2 ^ (N + 1)), (1 : ℝ) / (k : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : (0 : ℝ) < (k : ℝ) := by
          have := (Finset.mem_Icc.mp hk).1
          exact_mod_cast (show 0 < k by omega)
        have hk2 : (k : ℝ) ≤ ((2 ^ (N + 1) : ℕ) : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hk).2
        exact one_div_le_one_div_of_le hk1 hk2
      have hcard : (Finset.Icc (2 ^ N + 1) (2 ^ (N + 1))).card = 2 ^ N := by
        rw [Nat.card_Icc]
        have : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ, mul_comm]
        omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hlb
      have heq : ((2 ^ N : ℕ) : ℝ) * (1 / ((2 ^ (N + 1) : ℕ) : ℝ)) = 1 / 2 := by
        push_cast
        rw [pow_succ]
        have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
        field_simp
      linarith
    push_cast
    linarith

private lemma re_S_lower (N : ℕ) :
    ((N : ℝ) / 2) ≤ (S 2 (fun _ => 0) 1 (2 ^ N : ℕ)).re := by
  set A : Set (Fin 2 → ℤ) :=
    {m : Fin 2 → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ (2 ^ N : ℕ)}
  have hfin : A.Finite := finite_ball _
  have hS : S 2 (fun _ => 0) 1 (2 ^ N : ℕ) =
      ∑ m ∈ hfin.toFinset, ((1 / Real.sqrt (∑ i, (m i : ℝ) ^ 2) : ℝ) : ℂ) := by
    unfold S
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Real.rpow_one]
  rw [hS, Complex.re_sum]
  simp only [Complex.ofReal_re]
  set f : ℕ → (Fin 2 → ℤ) := fun k => ![(k : ℤ), 0]
  have hf_inj : Set.InjOn f (Finset.Icc 1 (2 ^ N)) := by
    intro a _ b _ hab
    have h0 := congrFun hab 0
    simp [f] at h0
    exact h0
  have hf_mem : ∀ k ∈ Finset.Icc 1 (2 ^ N), f k ∈ hfin.toFinset := by
    intro k hk
    rw [Set.Finite.mem_toFinset]
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2 : k ≤ 2 ^ N := (Finset.mem_Icc.mp hk).2
    refine ⟨?_, ?_⟩
    · intro h0
      have h00 := congrFun h0 0
      simp [f] at h00
      omega
    · have hsq : (∑ i : Fin 2, (f k i : ℝ) ^ 2) = (k : ℝ) ^ 2 := by
        simp [f, Fin.sum_univ_two]
      rw [hsq, Real.sqrt_sq (Nat.cast_nonneg k)]
      exact_mod_cast hk2
  have hsub : (Finset.Icc 1 (2 ^ N)).image f ⊆ hfin.toFinset := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    exact hf_mem k hk
  have hle1 : (∑ m ∈ (Finset.Icc 1 (2 ^ N)).image f, 1 / Real.sqrt (∑ i, (m i : ℝ) ^ 2)) ≤
      ∑ m ∈ hfin.toFinset, 1 / Real.sqrt (∑ i, (m i : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity
  rw [Finset.sum_image hf_inj] at hle1
  have hcongr : (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ N), 1 / Real.sqrt (∑ i, (f k i : ℝ) ^ 2)) =
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ N), (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : (∑ i : Fin 2, (f k i : ℝ) ^ 2) = (k : ℝ) ^ 2 := by
      simp [f, Fin.sum_univ_two]
    rw [hsq, Real.sqrt_sq (Nat.cast_nonneg k)]
  rw [hcongr] at hle1
  exact le_trans (harmonic_lower N) hle1

end OMA.P_mo_414524

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := by
  intro hmain
  obtain ⟨L, hL⟩ := (hmain 2 (le_refl 2) (fun _ => 0) 1 zero_lt_one).1 (by norm_num)
  have hre : Tendsto (fun R : ℝ => (OMA.S_mo_414524.S 2 (fun _ => 0) 1 R).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp hL
  have hbdd : ∀ᶠ R : ℝ in atTop, (OMA.S_mo_414524.S 2 (fun _ => 0) 1 R).re < L.re + 1 :=
    hre.eventually (gt_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hbdd
  obtain ⟨R0, hR0⟩ := hbdd
  set N : ℕ := max (Nat.ceil (max R0 0)) (Nat.ceil (2 * (L.re + 1))) + 1
  have hRge : R0 ≤ ((2 ^ N : ℕ) : ℝ) := by
    have h1 : R0 ≤ max R0 0 := le_max_left _ _
    have h2 : max R0 0 ≤ (Nat.ceil (max R0 0) : ℝ) := Nat.le_ceil _
    have h3 : Nat.ceil (max R0 0) ≤ N := by dsimp [N]; omega
    have h4 : N ≤ 2 ^ N := le_of_lt Nat.lt_two_pow_self
    have h5 : (Nat.ceil (max R0 0) : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by
      exact_mod_cast le_trans h3 h4
    linarith
  have hlt := hR0 ((2 ^ N : ℕ) : ℝ) hRge
  have hlb := OMA.P_mo_414524.re_S_lower N
  have hNbig : L.re + 1 ≤ (N : ℝ) / 2 := by
    have h1 : 2 * (L.re + 1) ≤ (Nat.ceil (2 * (L.re + 1)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (2 * (L.re + 1)) ≤ N := by dsimp [N]; omega
    have h3 : (Nat.ceil (2 * (L.re + 1)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    linarith
  linarith
