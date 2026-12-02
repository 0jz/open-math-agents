import OMAStatements.S_mo_244449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_244449.main := by
  refine ⟨fun p => (-p.2.1, p.1, -p.2.2.1, 0), fun p => p.2.2.1 ^ 2,
    fun t => (Real.cos t, Real.sin t, Real.exp (-t), 0),
    fun t => (Real.cos t, Real.sin t, 0, 0), fun a => (0, 0, 0, a), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp
  · intro a ε hε
    refine ⟨a + ε / 2, by linarith, ?_⟩
    simp only [Prod.dist_eq, dist_self, Real.dist_eq]
    simp
    rw [abs_of_pos (by linarith)]
    linarith
  · intro p
    positivity
  · intro p h h0 h1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : p.2.2.1 + h * -p.2.2.1 = (1 - h) * p.2.2.1 := by ring
    rw [this, mul_pow]
    have h2 : (1 - h) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg p.2.2.1]
  · intro t
    refine HasDerivAt.prodMk (Real.hasDerivAt_cos t) (HasDerivAt.prodMk (Real.hasDerivAt_sin t)
      (HasDerivAt.prodMk ?_ (hasDerivAt_const t 0)))
    have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have e : (Real.exp ∘ Neg.neg) = fun t : ℝ => Real.exp (-t) := rfl
    rw [e] at this
    have e2 : Real.exp (-t) * -1 = -Real.exp (-t) := by ring
    rw [e2] at this
    exact this
  · intro t
    have h0 : (0 : ℝ) = -0 := by simp
    refine HasDerivAt.prodMk (Real.hasDerivAt_cos t) (HasDerivAt.prodMk (Real.hasDerivAt_sin t)
      (HasDerivAt.prodMk ?_ (hasDerivAt_const t 0)))
    simpa using hasDerivAt_const t (0 : ℝ)
  · intro t
    simp
  · intro t
    positivity
  · have : (fun t : ℝ => dist ((Real.cos t, Real.sin t, Real.exp (-t), (0 : ℝ)) : ℝ × ℝ × ℝ × ℝ)
        (Real.cos t, Real.sin t, 0, 0)) = fun t => Real.exp (-t) := by
      funext t
      simp [Prod.dist_eq, (Real.exp_pos _).le]
    rw [this]
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  · rintro ⟨p, hp⟩
    have hc : Filter.Tendsto Real.cos Filter.atTop (nhds p.1) :=
      (continuous_fst.tendsto p).comp hp
    have hn : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    have hn2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi) + Real.pi) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ hn
    have e1 := hc.comp hn
    have e2 := hc.comp hn2
    have f1 : (Real.cos ∘ fun n : ℕ => (n : ℝ) * (2 * Real.pi)) = fun _ => 1 := by
      funext n; simp
    have f2 : (Real.cos ∘ fun n : ℕ => (n : ℝ) * (2 * Real.pi) + Real.pi) = fun _ => -1 := by
      funext n; simp
    rw [f1] at e1
    rw [f2] at e2
    have g1 := tendsto_nhds_unique e1 tendsto_const_nhds
    have g2 := tendsto_nhds_unique e2 tendsto_const_nhds
    linarith
  · refine ⟨0, Real.pi, ?_⟩
    simp
    norm_num
