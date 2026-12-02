import OMAStatements.S_mo_382643
import Mathlib

namespace W225Z

theorem inner (m : ℕ) :
    HasSum (fun n : ℕ => 1 / ((m : ℝ) + 2) ^ (n + 2)) (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
  have h0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
  have h1 : 1 / ((m : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left ((1 / ((m : ℝ) + 2)) ^ 2)
  have e1 : (fun n : ℕ => 1 / ((m : ℝ) + 2) ^ (n + 2)) =
      fun i : ℕ => (1 / ((m : ℝ) + 2)) ^ 2 * (1 / ((m : ℝ) + 2)) ^ i := by
    funext n
    rw [← pow_add, one_div_pow, add_comm 2 n]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have e3 : 1 - 1 / ((m : ℝ) + 2) = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
    field_simp; ring
  have e2 : 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) =
      (1 / ((m : ℝ) + 2)) ^ 2 * (1 - 1 / ((m : ℝ) + 2))⁻¹ := by
    rw [e3, inv_div]
    field_simp
  rw [e1, e2]
  exact hg

theorem outer : HasSum (fun m : ℕ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  have hs : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have hm : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      field_simp
      ring
  simp_rw [hs]
  have : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this

theorem realsum : HasSum (fun n : ℕ => ∑' m : ℕ, 1 / ((m : ℝ) + 2) ^ (n + 2)) 1 := by
  set F : ℕ × ℕ → ℝ := fun p => 1 / ((p.1 : ℝ) + 2) ^ (p.2 + 2) with hF
  have hF0 : 0 ≤ F := fun p => by simp only [hF]; positivity
  have hsum : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    refine ⟨fun m => (inner m).summable, ?_⟩
    have : (fun m : ℕ => ∑' n : ℕ, F (m, n)) =
        fun m : ℕ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      funext m; exact (inner m).tsum_eq
    rw [this]; exact outer.summable
  have htot : ∑' p, F p = 1 := by
    rw [hsum.tsum_prod' (fun m => (inner m).summable)]
    have : (fun m : ℕ => ∑' n : ℕ, F (m, n)) =
        fun m : ℕ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      funext m; exact (inner m).tsum_eq
    rw [this]; exact outer.tsum_eq
  have hsw := hsum.prod_symm.hasSum
  have key := hsw.prod_fiberwise (f := F ∘ Prod.swap)
    (fun n => ((summable_prod_of_nonneg (fun p => hF0 (Prod.swap p))).1 hsum.prod_symm).1 n |>.hasSum)
  rw [show (∑' b : ℕ × ℕ, F b.swap) = ∑' p, F p from (Equiv.prodComm ℕ ℕ).tsum_eq F, htot] at key
  exact key

theorem zeta_eq (n : ℕ) :
    riemannZeta ((n : ℂ) + 2) - 1 = ((∑' m : ℕ, 1 / ((m : ℝ) + 2) ^ (n + 2) : ℝ) : ℂ) := by
  have hk : 1 < n + 2 := by omega
  have hz := zeta_nat_eq_tsum_of_gt_one hk
  push_cast at hz
  rw [hz]
  have hsR : Summable (fun m : ℕ => 1 / ((m : ℝ)) ^ (n + 2)) :=
    Real.summable_one_div_nat_pow.2 (by omega)
  have hsC : Summable (fun m : ℕ => 1 / ((m : ℂ)) ^ (n + 2)) := by
    have := Complex.summable_ofReal.2 hsR
    convert this using 2 with m
    push_cast; rfl
  rw [hsC.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hsC).tsum_eq_zero_add]
  rw [Complex.ofReal_tsum]
  push_cast
  have e : ∀ b : ℕ, ((b : ℂ) + 1 + 1) = (b : ℂ) + 2 := fun b => by ring
  simp only [e, one_pow, div_one, zero_pow (by omega : n + 2 ≠ 0), div_zero, zero_add]
  ring

end W225Z

theorem OMA.solution : type_of% @OMA.S_mo_382643.main := by
  have h := (Complex.hasSum_ofReal (α := ℕ)).2 W225Z.realsum
  simp only [Complex.ofReal_one] at h
  convert h using 1
  funext n
  exact W225Z.zeta_eq n
