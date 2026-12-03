import OMAStatements.S_arxiv_2108_03188
import Mathlib

open PowerSeries Finset.HasAntidiagonal

private lemma universal {R : Type} [CommRing R] [Algebra ℚ R] :
    (PowerSeries.exp R).subst ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1) =
    (PowerSeries.exp R).subst (MvPowerSeries.X (0 : Fin 2)) * (PowerSeries.exp R).subst (MvPowerSeries.X (1 : Fin 2)) := by
  ext e
  rw [coeff_subst_X_zero_add_X_one, coeff_subst_X_zero_subst_mul_X_one]
  simp [PowerSeries.exp]
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
  congr 1
  field_simp
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e 0) (e 1))
  simp at h
  exact_mod_cast (by nlinarith [h] : (e 0 + e 1).choose (e 0) * (e 0).factorial * (e 1).factorial = (e 0 + e 1).factorial)

private lemma exp_add_subst {R : Type} [CommRing R] [Algebra ℚ R]
    (a b : PowerSeries R) (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    (PowerSeries.exp R).subst (a + b) =
      (PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b := by
  let v : Fin 2 → PowerSeries R := ![a,b]
  have hv : MvPowerSeries.HasSubst v := MvPowerSeries.hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> assumption)
  have h := congrArg (MvPowerSeries.subst v) (universal (R := R))
  have hx (i : Fin 2) : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) := .of_constantCoeff_zero (by simp)
  have hc (x : MvPowerSeries (Fin 2) R) (hh : PowerSeries.HasSubst x) : MvPowerSeries.subst v ((exp R).subst x) = (exp R).subst (MvPowerSeries.subst v x) := by
    exact congrFun (MvPowerSeries.subst_comp_subst (R := R) (PowerSeries.hasSubst_iff.mp hh) hv) (exp R)
  simpa only [MvPowerSeries.subst_mul hv, hc _ ((hx 0).add (hx 1)), hc _ (hx 0), hc _ (hx 1), MvPowerSeries.subst_add hv, MvPowerSeries.subst_X hv, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03188.main := by
  intro R _ _ p q n
  have hlog (elementary : Bool) :
      OMA.S_arxiv_2108_03188.powerSumLog (p + q) elementary =
        OMA.S_arxiv_2108_03188.powerSumLog p elementary +
          OMA.S_arxiv_2108_03188.powerSumLog q elementary := by
    ext k
    cases k <;> cases elementary <;> simp [OMA.S_arxiv_2108_03188.powerSumLog, mul_add]
  have hz (r : ℕ → R) (e : Bool) :
      (OMA.S_arxiv_2108_03188.powerSumLog r e).constantCoeff = 0 := by
    rfl
  constructor <;> rw [OMA.S_arxiv_2108_03188.symmetricSeries, hlog, exp_add_subst _ _ (hz _ _) (hz _ _)] <;> exact PowerSeries.coeff_mul n _ _
