import OMAStatements.S_arxiv_2103_00469

open MeasureTheory OMA.S_arxiv_2103_00469

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00469.main := by
  intro M _ _ _ μ _ m κ hκ0 hκ1 hint hmin
  have hform : ∀ p : M, frechet (mixAt μ m κ) p =
      κ * dist p m ^ 2 + (1 - κ) * frechet μ p := by
    intro p
    unfold frechet mixAt
    have h1 : Integrable (fun x : M => dist x p ^ 2) (ENNReal.ofReal κ • Measure.dirac m) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (fun x : M => dist x p ^ 2) (ENNReal.ofReal (1 - κ) • μ) :=
      (hint p).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal hκ0.le, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul, smul_eq_mul, dist_comm m p]
  have hval_m : frechet (mixAt μ m κ) m = (1 - κ) * frechet μ m := by
    rw [hform m, dist_self]
    ring
  refine ⟨hform, ?_, hval_m⟩
  intro p hp
  rw [hform p, hval_m]
  have hdist_pos : 0 < dist p m ^ 2 := sq_pos_of_pos (dist_pos.mpr hp)
  have hf_lt : frechet μ m < frechet μ p := hmin p hp
  nlinarith
