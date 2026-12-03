import OMAStatements.S_mo_272355

/-!
The domain has the orthonormal coframe `dx, dy, dz + x dy`. Projecting to
the first two coordinates gives constant pulled-back area `dx ∧ dy`.
Its metric codifferential is vertical. The vertical direction lies in the
kernel of the projection, so contraction in the Euler–Lagrange equation
vanishes everywhere.
-/

open OMA.S_mo_272355 Matrix Set

namespace ExteriorSquareExample

private def K (x : V 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1,0,0], ![0,1,-x 0], ![0,-x 0,1+(x 0)^2]]

private def F (x : V 3) : V 3 := ![x 0, x 1, 0]

private def J : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1,0,0], ![0,1,0], ![0,0,0]]

private def area : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0,1,0], ![-1,0,0], ![0,0,0]]

private def omega (x : V 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0,1,-x 0], ![-1,0,0], ![x 0,0,0]]

private lemma squares {a b c : ℝ} (h : a^2 + b^2 + c^2 ≤ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : a^2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have h2 : b^2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have h3 : c^2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  simpa using And.intro h1 (And.intro h2 h3)

private lemma metricK (U : Set (V 3)) : smoothMetric U K := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [K] <;> fun_prop
  intro x hx
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v hv
  by_contra! h
  have hs : (v 0)^2 + (v 1 - x 0 * v 2)^2 + (v 2)^2 ≤ 0 := by
    simp [Fin.sum_univ_three, K] at h
    linear_combination h
  obtain ⟨h0,h1,h2⟩ := squares hs
  have h1' : v 1 = 0 := by simpa [h2] using h1
  exact hv (funext (fun i => by fin_cases i <;> assumption))

private lemma metricId (T : Set (V 3)) :
    smoothMetric T (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  constructor
  · intro i j
    fun_prop
  intro x hx
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v hv
  by_contra! h
  have hs : (v 0)^2 + (v 1)^2 + (v 2)^2 ≤ 0 := by
    simpa [Fin.sum_univ_three, Matrix.one_apply, pow_two] using h
  obtain ⟨h0,h1,h2⟩ := squares hs
  exact hv (funext (fun i => by fin_cases i <;> assumption))

private lemma jacF (x : V 3) (i a : Fin 3) : jac F x i a = J i a := by
  fin_cases i <;> fin_cases a <;>
    simp [jac, F, J, partialD]

private lemma gammaId (y : V 3) (a b c : Fin 3) :
    christoffel (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) y a b c = 0 := by
  simp [christoffel, partialD]

private lemma fluxF (x : V 3) (i j a b : Fin 3) :
    flux K (fun _ => 1) F x i j a b = omega x i j * area a b := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [flux,raised,jacF,J,K,omega,area,Fin.sum_univ_three]

private lemma divF (x : V 3) (j a b : Fin 3) :
    divArea K (fun _ => 1) (fun _ => 1) F x j a b =
      if j = 2 then -area a b else 0 := by
  simp only [divArea, gammaId, zero_mul, add_zero, mul_zero,
    Finset.sum_const_zero, fluxF, Fin.sum_univ_three]
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [omega,area,partialD]

private lemma critical (x : V 3) (a : Fin 3) :
    tension K (fun _ => 1) (fun _ => 1) F x a = 0 := by
  simp [tension, jacF, divF, Fin.sum_univ_three, J]

end ExteriorSquareExample

open ExteriorSquareExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272355.main) := by
  intro claim
  let U : Set (V 3) := Metric.ball 0 1
  have bad := claim 3 U univ Metric.isOpen_ball isOpen_univ K (fun _ => 1)
    (fun _ => 1) F (metricK U) (fun x _ => by
      constructor
      · norm_num
      · rw [Matrix.det_fin_three (K x)]
        simp [K]
        ring) (metricId univ)
    (fun _ _ => mem_univ _) (by
      apply contDiffOn_pi.mpr
      intro i
      fin_cases i <;> simp [F] <;> fun_prop)
    (fun x _ a => critical x a) 0 (by simp [U]) 2 0 1
  simp [divF,area] at bad
