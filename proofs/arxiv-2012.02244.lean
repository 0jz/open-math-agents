import OMAStatements.S_arxiv_2012_02244

open OMA.S_arxiv_2012_02244

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02244.main := by
  intro N _ hN c hc q p hq hp
  have hH_deriv : ∀ t : ℝ, HasDerivAt (fun s => H N c (q s) (p s)) 0 t := by
    intro t
    have h1 : HasDerivAt (fun s => (1 / 2 : ℝ) * ∑ i : Fin N, p s i ^ 2)
        (∑ i : Fin N, p t i * force N c (q t) i) t := by
      have hsq : ∀ i : Fin N, HasDerivAt (fun s => p s i ^ 2) (2 * p t i * force N c (q t) i) t := by
        intro i
        have h := (hp t i).pow 2
        have hval : ((2 : ℕ) : ℝ) * p t i ^ (2 - 1) * force N c (q t) i =
            2 * p t i * force N c (q t) i := by norm_num
        rwa [hval] at h
      have hsum : HasDerivAt (fun s => ∑ i : Fin N, p s i ^ 2)
          (∑ i : Fin N, 2 * p t i * force N c (q t) i) t :=
        HasDerivAt.fun_sum fun i _ => hsq i
      have hmul := hsum.const_mul (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * ∑ i : Fin N, 2 * p t i * force N c (q t) i =
          ∑ i : Fin N, p t i * force N c (q t) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rwa [hval] at hmul
    have h2 : HasDerivAt
        (fun s => ∑ i : Fin N, if h : i.val + 1 < N then Real.exp (q s i - q s ⟨i.val + 1, h⟩) else 0)
        (∑ i : Fin N, if h : i.val + 1 < N then
          Real.exp (q t i - q t ⟨i.val + 1, h⟩) * (p t i - p t ⟨i.val + 1, h⟩) else 0) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      by_cases h : i.val + 1 < N
      · simp only [dif_pos h]
        have hsub : HasDerivAt (fun s => q s i - q s ⟨i.val + 1, h⟩)
            (p t i - p t ⟨i.val + 1, h⟩) t := (hq t i).fun_sub (hq t ⟨i.val + 1, h⟩)
        exact hsub.exp
      · simp only [dif_neg h]
        exact hasDerivAt_const t (0 : ℝ)
    have h3 : HasDerivAt (fun s => c * (q s 0 - q s (lastIdx N)))
        (c * (p t 0 - p t (lastIdx N))) t :=
      ((hq t 0).fun_sub (hq t (lastIdx N))).const_mul c
    have htot := (h1.fun_add h2).fun_add h3
    have hzero : (∑ i : Fin N, p t i * force N c (q t) i) +
        (∑ i : Fin N, if h : i.val + 1 < N then
          Real.exp (q t i - q t ⟨i.val + 1, h⟩) * (p t i - p t ⟨i.val + 1, h⟩) else 0) +
        c * (p t 0 - p t (lastIdx N)) = 0 := by
      have hforce_split : ∑ i : Fin N, p t i * force N c (q t) i =
          (∑ i : Fin N, if h : i.val + 1 < N then
            -(p t i * Real.exp (q t i - q t ⟨i.val + 1, h⟩)) else 0) +
          (∑ i : Fin N, if h : 0 < i.val then
            p t i * Real.exp (q t ⟨i.val - 1, by omega⟩ - q t i) else 0) +
          (∑ i : Fin N, if i.val = 0 then -(p t i * c) else 0) +
          (∑ i : Fin N, if i.val + 1 = N then p t i * c else 0) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold force
        split_ifs <;> ring
      have hshift : (∑ i : Fin N, if h : 0 < i.val then
          p t i * Real.exp (q t ⟨i.val - 1, by omega⟩ - q t i) else 0) =
          ∑ i : Fin N, if h : i.val + 1 < N then
            p t ⟨i.val + 1, h⟩ * Real.exp (q t i - q t ⟨i.val + 1, h⟩) else 0 := by
        refine Finset.sum_nbij'
          (fun i : Fin N => if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else lastIdx N)
          (fun j : Fin N => if h : j.val + 1 < N then ⟨j.val + 1, h⟩ else 0)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun i _ => ?_) (fun j _ => ?_) (fun i _ => ?_)
        · ext
          by_cases h : 0 < i.val
          · simp only [dif_pos h]
            have h1 : i.val - 1 + 1 < N := by omega
            simp only [dif_pos h1]; omega
          · simp only [dif_neg h, lastIdx]
            have h1 : ¬ (N - 1 + 1 < N) := by omega
            simp only [dif_neg h1]; simp; omega
        · ext
          by_cases h : j.val + 1 < N
          · simp only [dif_pos h]
            have h1 : 0 < j.val + 1 := by omega
            simp only [dif_pos h1]; omega
          · simp only [dif_neg h]
            have h1 : ¬ (0 < (0 : Fin N).val) := by simp
            simp only [dif_neg h1, lastIdx]; omega
        · by_cases h : 0 < i.val
          · simp only [dif_pos h]
            have h1 : i.val - 1 + 1 < N := by omega
            simp only [dif_pos h1]
            have hi : (⟨i.val - 1 + 1, h1⟩ : Fin N) = i := by ext; dsimp; omega
            rw [hi]
          · simp only [dif_neg h, lastIdx]
            have h1 : ¬ (N - 1 + 1 < N) := by omega
            simp only [dif_neg h1]
      have h0sum : (∑ i : Fin N, if i.val = 0 then -(p t i * c) else 0) = -(p t 0 * c) := by
        rw [Finset.sum_eq_single (0 : Fin N)]
        · simp
        · intro b _ hb
          have hne : b.val ≠ 0 := fun h => hb (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hNsum : (∑ i : Fin N, if i.val + 1 = N then p t i * c else 0) = p t (lastIdx N) * c := by
        rw [Finset.sum_eq_single (lastIdx N)]
        · have hN1 : (lastIdx N).val + 1 = N := by dsimp [lastIdx]; omega
          simp [hN1]
        · intro b _ hb
          have hne : b.val + 1 ≠ N := fun h => hb (Fin.ext (by dsimp [lastIdx]; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hforce_split, hshift, h0sum, hNsum]
      have hcancel : (∑ i : Fin N, if h : i.val + 1 < N then
            -(p t i * Real.exp (q t i - q t ⟨i.val + 1, h⟩)) else 0) +
          (∑ i : Fin N, if h : i.val + 1 < N then
            p t ⟨i.val + 1, h⟩ * Real.exp (q t i - q t ⟨i.val + 1, h⟩) else 0) +
          (∑ i : Fin N, if h : i.val + 1 < N then
            Real.exp (q t i - q t ⟨i.val + 1, h⟩) * (p t i - p t ⟨i.val + 1, h⟩) else 0) = 0 := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases h : i.val + 1 < N <;> simp [h] <;> ring
      linarith
    have htot0 : HasDerivAt
        (fun s => (1 / 2 : ℝ) * (∑ i : Fin N, p s i ^ 2) +
          (∑ i : Fin N, if h : i.val + 1 < N then Real.exp (q s i - q s ⟨i.val + 1, h⟩) else 0) +
          c * (q s 0 - q s (lastIdx N))) 0 t := by
      rwa [hzero] at htot
    exact htot0
  have hconst : ∀ t : ℝ, H N c (q t) (p t) = H N c (q 0) (p 0) := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hH_deriv s).differentiableAt)
      (fun s => (hH_deriv s).deriv) t 0
  refine ⟨hconst, fun t => ?_⟩
  have hderiv_diff : deriv (fun s => q s 0 - q s (lastIdx N)) t = p t 0 - p t (lastIdx N) :=
    ((hq t 0).sub (hq t (lastIdx N))).deriv
  rw [hderiv_diff, ← hconst t]
  unfold H
  have hne : (0 : Fin N) ≠ lastIdx N := by
    intro heq
    have hv := congrArg Fin.val heq
    simp [lastIdx] at hv
    omega
  have hsum_ge : p t 0 ^ 2 + p t (lastIdx N) ^ 2 ≤ ∑ i : Fin N, p t i ^ 2 := by
    have hsub : ({(0 : Fin N), lastIdx N} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg (p t i)
    rwa [Finset.sum_pair hne] at hle
  have hexp_nonneg : 0 ≤ ∑ i : Fin N,
      if h : i.val + 1 < N then Real.exp (q t i - q t ⟨i.val + 1, h⟩) else 0 := by
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases h : i.val + 1 < N
    · simp only [dif_pos h]; exact (Real.exp_pos _).le
    · simp only [dif_neg h]; exact le_rfl
  have hsq_le : (p t 0 - p t (lastIdx N)) ^ 2 ≤ 2 * (p t 0 ^ 2 + p t (lastIdx N) ^ 2) := by
    nlinarith [sq_nonneg (p t 0 + p t (lastIdx N))]
  linarith
