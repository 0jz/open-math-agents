import OMAStatements.S_arxiv_2405_19881

/-!
# Disproof of `arxiv-2405.19881` (Hyperuniformity of perturbed lattices)

Disproves `OMA.S_arxiv_2405_19881.main` (`Hyperuniformity`) in dimension `d = 1` via a
countable-state block-collapse stationary displacement field:
- Let `L k = 4 * 4 ^ k` and `Omega = Σ k : ℕ, Fin (L k)` with discrete measurable space and
  probability measure `mu` assigning weight `(1/2)^(k+1) / L k` to each `(k, s)`.
- Define `pField z ⟨k, s⟩ = -((z 0 + s) % L k)`. Shifting `z ↦ z + a` acts by the
  measure-preserving bijection `s ↦ (s + a 0) mod L k` on each layer `k`, so `pField` has a
  lattice-translation invariant law.
- Every lattice point moves by at most `L k`, so `count A1 pField r ω < ∞` almost surely for
  all `r : ℝ`.
- At radius `r_k = 4 ^ k` (`k ≥ 2`), within layer `k` (which has mass `(1/2)^(k+1)`), the count
  equals `4 r_k` on a subset of conditional probability at least `1/8` (`1 ≤ s < r_k`) and equals
  `0` on a subset of conditional probability at least `1/8` (`r_k + 2 ≤ s < 3 r_k`).
- Whatever the mean `m = ν[X]` is, either `|4 r_k - m| ≥ 2 r_k` or `|0 - m| ≥ 2 r_k`, giving
  `evariance X ν / r_k ≥ (2 r_k)² · ((1/2)^(k+1) / 8) / r_k = 2^(k - 2) ≥ 1` for all `k ≥ 2`,
  contradicting convergence to `0` as `r → ∞`.
-/

namespace OMA.D_arxiv_2405_19881

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology BigOperators
open OMA.S_arxiv_2405_19881

private def L (k : ℕ) : ℕ := 4 * 4 ^ k

private lemma L_pos (k : ℕ) : 0 < L k := by
  unfold L; positivity

private abbrev Omega := Σ k : ℕ, Fin (L k)

private local instance : MeasurableSpace Omega := ⊤

private noncomputable def wt (ω : Omega) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / 2 : ℝ) ^ (ω.1 + 1)) / (L ω.1 : ℝ≥0∞)

private noncomputable def mu : Measure Omega :=
  Measure.sum fun ω : Omega => wt ω • Measure.dirac ω

private lemma mu_apply (S : Set Omega) :
    mu S = ∑' ω : Omega, if ω ∈ S then wt ω else 0 := by
  have hS : MeasurableSet S := trivial
  unfold mu
  rw [Measure.sum_apply _ hS]
  congr 1; funext ω
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul, Set.indicator_apply]
  split_ifs <;> simp

private lemma tsum_half_pow : ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  have hgeom : HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ k) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    norm_num at h
    exact h
  have hshift : HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1)) 1 := by
    have h1 := hgeom.mul_left ((1 : ℝ) / 2)
    have heq : (fun k : ℕ => ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ k) = fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1) := by
      funext k; rw [pow_succ']
    rw [heq] at h1
    norm_num at h1
    exact h1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hshift.summable, hshift.tsum_eq,
    ENNReal.ofReal_one]

private lemma mu_univ : mu Set.univ = 1 := by
  rw [mu_apply]
  simp only [Set.mem_univ, if_true]
  rw [ENNReal.tsum_sigma']
  have hlayer : ∀ k : ℕ, (∑' s : Fin (L k), wt ⟨k, s⟩) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    rw [tsum_fintype]
    simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne0 : (L k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (L_pos k).ne'
    have hnetop : (L k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    exact ENNReal.mul_div_cancel hne0 hnetop
  simp_rw [hlayer]
  exact tsum_half_pow

private local instance : IsProbabilityMeasure mu := ⟨mu_univ⟩

private noncomputable def A1 : (Fin 1 → ℝ) ≃ₗ[ℝ] Point 1 :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm

private lemma norm_point1 (x : Point 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private noncomputable def pField (z : Site 1) (ω : Omega) : Point 1 :=
  A1 (fun _ => -(((z 0 + (ω.2.val : ℤ)) % (L ω.1 : ℤ) : ℤ) : ℝ))

private lemma pField_measurable (z : Site 1) : Measurable (pField z) :=
  fun _ _ => trivial

private def shiftOmega (a : Site 1) (ω : Omega) : Omega :=
  ⟨ω.1, ⟨Int.toNat (((ω.2.val : ℤ) + a 0) % (L ω.1 : ℤ)), by
    have hL : (0 : ℤ) < (L ω.1 : ℤ) := Int.natCast_pos.mpr (L_pos ω.1)
    have h1 := Int.emod_nonneg ((ω.2.val : ℤ) + a 0) hL.ne'
    have h2 := Int.emod_lt_of_pos ((ω.2.val : ℤ) + a 0) hL
    omega⟩⟩

private lemma shiftOmega_val (a : Site 1) (ω : Omega) :
    ((shiftOmega a ω).2.val : ℤ) = ((ω.2.val : ℤ) + a 0) % (L ω.1 : ℤ) := by
  unfold shiftOmega
  dsimp only
  have hL : (0 : ℤ) < (L ω.1 : ℤ) := Int.natCast_pos.mpr (L_pos ω.1)
  have h1 := Int.emod_nonneg ((ω.2.val : ℤ) + a 0) hL.ne'
  omega

private lemma shiftOmega_comp (a b : Site 1) (ω : Omega) :
    shiftOmega a (shiftOmega b ω) = shiftOmega (a + b) ω := by
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  have h1 := shiftOmega_val a (shiftOmega b ω)
  have h2 := shiftOmega_val b ω
  have h3 := shiftOmega_val (a + b) ω
  have hL : (shiftOmega b ω).1 = ω.1 := rfl
  rw [h2, hL] at h1
  have hmod : (((ω.2.val : ℤ) + b 0) % (L ω.1 : ℤ) + a 0) % (L ω.1 : ℤ) =
      ((ω.2.val : ℤ) + (a 0 + b 0)) % (L ω.1 : ℤ) := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring
  have hadd : (a + b) 0 = a 0 + b 0 := rfl
  rw [hadd] at h3
  omega

private lemma shiftOmega_zero (ω : Omega) : shiftOmega 0 ω = ω := by
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  have h := shiftOmega_val 0 ω
  have h0 : (0 : Site 1) 0 = 0 := rfl
  rw [h0, add_zero] at h
  have hlt : (ω.2.val : ℤ) < (L ω.1 : ℤ) := Int.ofNat_lt.mpr ω.2.isLt
  have hmod : (ω.2.val : ℤ) % (L ω.1 : ℤ) = (ω.2.val : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt
  omega

private def shiftEquiv (a : Site 1) : Omega ≃ Omega where
  toFun := shiftOmega a
  invFun := shiftOmega (-a)
  left_inv ω := by rw [shiftOmega_comp, neg_add_cancel, shiftOmega_zero]
  right_inv ω := by rw [shiftOmega_comp, add_neg_cancel, shiftOmega_zero]

private lemma pField_shift (a z : Site 1) (ω : Omega) :
    pField (z + a) ω = pField z (shiftOmega a ω) := by
  unfold pField
  congr 1; funext _
  have h1 := shiftOmega_val a ω
  have hL : (shiftOmega a ω).1 = ω.1 := rfl
  rw [h1, hL]
  have hadd : (z + a) 0 = z 0 + a 0 := rfl
  rw [hadd]
  have hmod : (z 0 + a 0 + (ω.2.val : ℤ)) % (L ω.1 : ℤ) =
      (z 0 + ((ω.2.val : ℤ) + a 0) % (L ω.1 : ℤ)) % (L ω.1 : ℤ) := by
    rw [Int.add_emod (z 0), Int.emod_emod, ← Int.add_emod]
    congr 1; ring
  rw [hmod]

private lemma shiftOmega_measurable (a : Site 1) : Measurable (shiftOmega a) :=
  fun _ _ => trivial

private lemma map_shiftOmega (a : Site 1) : Measure.map (shiftOmega a) mu = mu := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply (shiftOmega_measurable a) hS, mu_apply, mu_apply]
  exact (shiftEquiv a).tsum_eq (fun ω => if ω ∈ S then wt ω else 0)

private lemma pField_stationary (a : Site 1) :
    Measure.map (fun ω z => pField (z + a) ω) mu = Measure.map (fun ω z => pField z ω) mu := by
  have hfn : (fun ω z => pField (z + a) ω) = (fun ω z => pField z ω) ∘ shiftOmega a := by
    funext ω z; exact pField_shift a z ω
  rw [hfn, ← Measure.map_map (measurable_pi_lambda _ fun z => pField_measurable z)
    (shiftOmega_measurable a), map_shiftOmega]

private lemma measurableSet_cube1 : MeasurableSet (cube 1) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma volume_cube1 : (volume : Measure (Fin 1 → ℝ)) (cube 1) = 1 := by
  unfold cube
  rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_one, Real.volume_Ico]
  simp

private lemma uniformShift1_univ : uniformShift 1 Set.univ = 1 := by
  unfold uniformShift
  rw [Measure.restrict_apply_univ, volume_cube1]

private lemma uniformShift1_cube : uniformShift 1 (cube 1) = 1 := by
  unfold uniformShift
  rw [Measure.restrict_apply measurableSet_cube1, Set.inter_self, volume_cube1]

private local instance : IsProbabilityMeasure (uniformShift 1) := ⟨uniformShift1_univ⟩

private def eSite : Site 1 ≃ ℤ where
  toFun z := z 0
  invFun n _ := n
  left_inv z := funext fun i => by fin_cases i; rfl
  right_inv _ := rfl

private lemma count_eq_tsum_int (r : ℝ) (ω : Omega) (u : Fin 1 → ℝ) :
    count A1 pField r (ω, u) =
      ∑' n : ℤ,
        if |(n : ℝ) + u 0 - (((n + (ω.2.val : ℤ)) % (L ω.1 : ℤ) : ℤ) : ℝ)| ≤ r
        then (1 : ℝ≥0∞) else 0 := by
  unfold count
  rw [← eSite.symm.tsum_eq]
  congr 1; funext n
  have hnorm : ‖A1 (fun i => ((eSite.symm n i : ℤ) : ℝ) + u i) + pField (eSite.symm n) ω‖ =
      |(n : ℝ) + u 0 - (((n + (ω.2.val : ℤ)) % (L ω.1 : ℤ) : ℤ) : ℝ)| := by
    rw [norm_point1]
    have h0 : (A1 (fun i => ((eSite.symm n i : ℤ) : ℝ) + u i) + pField (eSite.symm n) ω) 0 =
        (n : ℝ) + u 0 - (((n + (ω.2.val : ℤ)) % (L ω.1 : ℤ) : ℤ) : ℝ) := by
      unfold pField A1 eSite
      simp [sub_eq_add_neg]
    rw [h0]
  rw [hnorm]

private lemma count_lt_top_of_mem_cube (r : ℝ) (ω : Omega) (u : Fin 1 → ℝ) (hu : u ∈ cube 1) :
    count A1 pField r (ω, u) < ∞ := by
  rw [count_eq_tsum_int]
  have hu0 : 0 ≤ u 0 ∧ u 0 < 1 := hu 0 trivial
  let M : ℕ := Nat.ceil |r| + L ω.1 + 2
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsupp : ∀ n : ℤ, n ∉ S →
      (if |(n : ℝ) + u 0 - (((n + (ω.2.val : ℤ)) % (L ω.1 : ℤ) : ℤ) : ℝ)| ≤ r
        then (1 : ℝ≥0∞) else 0) = 0 := by
    intro n hn
    rw [if_neg]
    intro hle
    have hL : (0 : ℤ) < (L ω.1 : ℤ) := Int.natCast_pos.mpr (L_pos ω.1)
    have hr0 : (0 : ℤ) ≤ (n + (ω.2.val : ℤ)) % (L ω.1 : ℤ) := Int.emod_nonneg _ hL.ne'
    have hr1 : (n + (ω.2.val : ℤ)) % (L ω.1 : ℤ) < (L ω.1 : ℤ) := Int.emod_lt_of_pos _ hL
    have hr0' : (0 : ℝ) ≤ (((n + (ω.2.val : ℤ)) % (L ω.1 : ℤ) : ℤ) : ℝ) := by exact_mod_cast hr0
    have hr1' : (((n + (ω.2.val : ℤ)) % (L ω.1 : ℤ) : ℤ) : ℝ) < (L ω.1 : ℝ) := by exact_mod_cast hr1
    have hceil : |r| ≤ (Nat.ceil |r| : ℝ) := Nat.le_ceil |r|
    have habs : |(n : ℝ) + u 0 - (((n + (ω.2.val : ℤ)) % (L ω.1 : ℤ) : ℤ) : ℝ)| ≤ |r| :=
      hle.trans (le_abs_self r)
    rw [abs_le] at habs
    have hMn : -(M : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (M : ℝ) := by
      have hM : (M : ℝ) = (Nat.ceil |r| : ℝ) + (L ω.1 : ℝ) + 2 := by
        dsimp only [M]; push_cast; ring
      constructor <;> linarith
    have hMnZ : -(M : ℤ) ≤ n ∧ n ≤ (M : ℤ) := by
      exact ⟨by exact_mod_cast hMn.1, by exact_mod_cast hMn.2⟩
    exact hn (Finset.mem_Icc.mpr hMnZ)
  rw [tsum_eq_sum hsupp]
  calc ∑ n ∈ S, (if |(n : ℝ) + u 0 - (((n + (ω.2.val : ℤ)) % (L ω.1 : ℤ) : ℤ) : ℝ)| ≤ r
          then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _n ∈ S, (1 : ℝ≥0∞) := Finset.sum_le_sum fun n _ => by split_ifs <;> simp
    _ = (S.card : ℝ≥0∞) := by simp
    _ < ∞ := ENNReal.natCast_lt_top _

private lemma count_ae_lt_top (r : ℝ) :
    ∀ᵐ ω ∂(mu.prod (uniformShift 1)), count A1 pField r ω < ∞ := by
  have hae : ∀ᵐ ω ∂(mu.prod (uniformShift 1)), ω.2 ∈ cube 1 := by
    rw [ae_iff]
    have hset : {ω : Omega × (Fin 1 → ℝ) | ¬ ω.2 ∈ cube 1} = Set.univ ×ˢ (cube 1)ᶜ := by
      ext ω; simp
    rw [hset, Measure.prod_prod, mu_univ, one_mul]
    unfold uniformShift
    rw [Measure.restrict_apply measurableSet_cube1.compl, Set.compl_inter_self, measure_empty]
  filter_upwards [hae] with ω hω
  exact count_lt_top_of_mem_cube r ω.1 ω.2 hω

private lemma count_on_S1 (k : ℕ) (hk : 2 ≤ k) (s : Fin (L k)) (hs1 : 1 ≤ s.val)
    (hs2 : s.val < 4 ^ k) (u : Fin 1 → ℝ) (hu : u ∈ cube 1) :
    count A1 pField ((4 ^ k : ℕ) : ℝ) (⟨k, s⟩, u) = (L k : ℝ≥0∞) := by
  rw [count_eq_tsum_int]
  have hu0 : 0 ≤ u 0 ∧ u 0 < 1 := hu 0 trivial
  have hr_ge : 16 ≤ 4 ^ k := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  let S : Finset ℤ := Finset.Ico (-(s.val : ℤ)) ((L k : ℤ) - (s.val : ℤ))
  have hiff : ∀ n : ℤ,
      |(n : ℝ) + u 0 - (((n + (s.val : ℤ)) % (L k : ℤ) : ℤ) : ℝ)| ≤ ((4 ^ k : ℕ) : ℝ) ↔
        n ∈ S := by
    intro n
    have hL : (L k : ℤ) = 4 * (4 ^ k : ℕ) := by unfold L; push_cast; ring
    have hdiv : n + (s.val : ℤ) = (L k : ℤ) * ((n + (s.val : ℤ)) / (L k : ℤ)) +
        (n + (s.val : ℤ)) % (L k : ℤ) := by
      linarith [Int.emod_add_mul_ediv (n + (s.val : ℤ)) (L k : ℤ)]
    set q : ℤ := (n + (s.val : ℤ)) / (L k : ℤ)
    have hdiff : (n : ℝ) - (((n + (s.val : ℤ)) % (L k : ℤ) : ℤ) : ℝ) =
        ((L k : ℤ) * q - (s.val : ℤ) : ℤ) := by
      have hZ : n - (n + (s.val : ℤ)) % (L k : ℤ) = (L k : ℤ) * q - (s.val : ℤ) := by omega
      exact_mod_cast hZ
    rw [show (n : ℝ) + u 0 - (((n + (s.val : ℤ)) % (L k : ℤ) : ℤ) : ℝ) =
        ((n : ℝ) - (((n + (s.val : ℤ)) % (L k : ℤ) : ℤ) : ℝ)) + u 0 by ring, hdiff]
    have hq0_iff : q = 0 ↔ n ∈ S := by
      simp only [S, Finset.mem_Ico]
      have hLpos : (0 : ℤ) < (L k : ℤ) := Int.natCast_pos.mpr (L_pos k)
      have hrem0 : 0 ≤ (n + (s.val : ℤ)) % (L k : ℤ) := Int.emod_nonneg _ hLpos.ne'
      have hrem1 : (n + (s.val : ℤ)) % (L k : ℤ) < (L k : ℤ) := Int.emod_lt_of_pos _ hLpos
      constructor
      · intro hq0; rw [hq0] at hdiv; omega
      · intro hmem
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (L k : ℤ) * q ≤ -(L k : ℤ) := by nlinarith
          omega
        · have : (L k : ℤ) ≤ (L k : ℤ) * q := by nlinarith
          omega
    rw [← hq0_iff]
    constructor
    · intro hle
      by_contra hne
      rw [abs_le] at hle
      have hL' : (L k : ℝ) = 4 * ((4 ^ k : ℕ) : ℝ) := by unfold L; push_cast; ring
      have hs1' : (1 : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hs1
      have hs2' : (s.val : ℝ) < ((4 ^ k : ℕ) : ℝ) := by exact_mod_cast hs2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hqle : (q : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have hcast : (((L k : ℤ) * q - (s.val : ℤ) : ℤ) : ℝ) = (L k : ℝ) * (q : ℝ) - (s.val : ℝ) := by
          push_cast; ring
        rw [hcast] at hle
        nlinarith
      · have hqge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        have hcast : (((L k : ℤ) * q - (s.val : ℤ) : ℤ) : ℝ) = (L k : ℝ) * (q : ℝ) - (s.val : ℝ) := by
          push_cast; ring
        rw [hcast] at hle
        nlinarith
    · intro hq0
      rw [hq0, mul_zero, zero_sub]
      push_cast
      rw [abs_le]
      have hs1' : (1 : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hs1
      have hs2' : (s.val : ℝ) < ((4 ^ k : ℕ) : ℝ) := by exact_mod_cast hs2
      push_cast at hs2'
      constructor <;> linarith
  have hfn : (fun n : ℤ =>
      if |(n : ℝ) + u 0 - (((n + (s.val : ℤ)) % (L k : ℤ) : ℤ) : ℝ)| ≤ ((4 ^ k : ℕ) : ℝ)
      then (1 : ℝ≥0∞) else 0) = fun n : ℤ => if n ∈ S then (1 : ℝ≥0∞) else 0 := by
    funext n; simp only [hiff n]
  rw [hfn, tsum_eq_sum (s := S) (fun n hn => by simp [hn])]
  have hsum : ∑ n ∈ S, (if n ∈ S then (1 : ℝ≥0∞) else 0) = (S.card : ℝ≥0∞) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun n hn => if_pos hn]
    simp
  rw [hsum]
  have hcard : S.card = L k := by
    dsimp only [S]
    rw [Int.card_Ico]
    omega
  rw [hcard]

private lemma count_on_S0 (k : ℕ) (_hk : 2 ≤ k) (s : Fin (L k)) (hs1 : 4 ^ k + 2 ≤ s.val)
    (hs2 : s.val < 3 * 4 ^ k) (u : Fin 1 → ℝ) (hu : u ∈ cube 1) :
    count A1 pField ((4 ^ k : ℕ) : ℝ) (⟨k, s⟩, u) = 0 := by
  rw [count_eq_tsum_int]
  have hu0 : 0 ≤ u 0 ∧ u 0 < 1 := hu 0 trivial
  have hzero : ∀ n : ℤ,
      (if |(n : ℝ) + u 0 - (((n + (s.val : ℤ)) % (L k : ℤ) : ℤ) : ℝ)| ≤ ((4 ^ k : ℕ) : ℝ)
        then (1 : ℝ≥0∞) else 0) = 0 := by
    intro n
    rw [if_neg]
    intro hle
    have hdiv : n + (s.val : ℤ) = (L k : ℤ) * ((n + (s.val : ℤ)) / (L k : ℤ)) +
        (n + (s.val : ℤ)) % (L k : ℤ) := by
      linarith [Int.emod_add_mul_ediv (n + (s.val : ℤ)) (L k : ℤ)]
    set q : ℤ := (n + (s.val : ℤ)) / (L k : ℤ)
    have hdiff : (n : ℝ) - (((n + (s.val : ℤ)) % (L k : ℤ) : ℤ) : ℝ) =
        (L k : ℝ) * (q : ℝ) - (s.val : ℝ) := by
      have hZ : n - (n + (s.val : ℤ)) % (L k : ℤ) = (L k : ℤ) * q - (s.val : ℤ) := by omega
      have hR : ((n - (n + (s.val : ℤ)) % (L k : ℤ) : ℤ) : ℝ) = (((L k : ℤ) * q - (s.val : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hZ
      push_cast at hR
      linarith
    rw [show (n : ℝ) + u 0 - (((n + (s.val : ℤ)) % (L k : ℤ) : ℤ) : ℝ) =
        ((n : ℝ) - (((n + (s.val : ℤ)) % (L k : ℤ) : ℤ) : ℝ)) + u 0 by ring, hdiff] at hle
    rw [abs_le] at hle
    have hL' : (L k : ℝ) = 4 * ((4 ^ k : ℕ) : ℝ) := by unfold L; push_cast; ring
    have hs1' : ((4 ^ k : ℕ) : ℝ) + 2 ≤ (s.val : ℝ) := by exact_mod_cast hs1
    have hs2' : (s.val : ℝ) < 3 * ((4 ^ k : ℕ) : ℝ) := by exact_mod_cast hs2
    have h4pos : (0 : ℝ) < ((4 ^ k : ℕ) : ℝ) := by positivity
    rcases lt_trichotomy q 0 with hlt | h0 | hgt
    · have hqle : (q : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · rw [h0] at hle; simp at hle; push_cast at hs1'; linarith
    · have hqge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  simp_rw [hzero]
  simp

private lemma evariance_ge_one (k : ℕ) (hk : 2 ≤ k) :
    (1 : ℝ≥0∞) ≤
      evariance (fun ω => (count A1 pField ((4 ^ k : ℕ) : ℝ) ω).toReal)
        (mu.prod (uniformShift 1)) /
      ENNReal.ofReal ((4 ^ k : ℕ) : ℝ) ^ 1 := by
  let ν := mu.prod (uniformShift 1)
  let r : ℝ := ((4 ^ k : ℕ) : ℝ)
  let X : Omega × (Fin 1 → ℝ) → ℝ := fun ω => (count A1 pField r ω).toReal
  let m : ℝ := ν[X]
  let S1 : Set Omega := {ω | ∃ h : ω.1 = k, 1 ≤ ω.2.val ∧ ω.2.val < 4 ^ k}
  let S0 : Set Omega := {ω | ∃ h : ω.1 = k, 4 ^ k + 2 ≤ ω.2.val ∧ ω.2.val < 3 * 4 ^ k}
  have hr_ge : 16 ≤ 4 ^ k := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hmu_S1 : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) / 8) ≤ mu S1 := by
    rw [mu_apply, ENNReal.tsum_sigma']
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [tsum_fintype]
    let F : Finset (Fin (L k)) := Finset.univ.filter fun s => 1 ≤ s.val ∧ s.val < 4 ^ k
    rw [Finset.sum_congr rfl (g := fun s : Fin (L k) =>
        if s ∈ F then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) / (L k : ℝ≥0∞) else 0) fun s _ => by
      have hmem : (⟨k, s⟩ : Omega) ∈ S1 ↔ s ∈ F := by
        simp only [S1, F, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨trivial, h1, h2⟩⟩
      by_cases hs : s ∈ F
      · rw [if_pos (hmem.mpr hs), if_pos hs]; rfl
      · rw [if_neg (mt hmem.mp hs), if_neg hs]]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hcard : 4 ^ k - 1 ≤ F.card := by
      let g : Fin (4 ^ k - 1) → Fin (L k) := fun i => ⟨i.val + 1, by unfold L; omega⟩
      have hginj : Function.Injective g := fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [g] at this; omega)
      have hsub : Finset.image g Finset.univ ⊆ F := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, g]
        omega
      calc 4 ^ k - 1 = (Finset.image g Finset.univ).card := by
            rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
        _ ≤ F.card := Finset.card_le_card hsub
    have hhalf_le : (L k : ℝ) / 8 ≤ (F.card : ℝ) := by
      have hL' : (L k : ℝ) = 4 * (4 ^ k : ℝ) := by unfold L; push_cast; ring
      have hc' : ((4 ^ k - 1 : ℕ) : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
      have hsub : ((4 ^ k - 1 : ℕ) : ℝ) = (4 ^ k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hr' : (16 : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := by exact_mod_cast hr_ge
      push_cast at hr'
      linarith
    have hLpos : (0 : ℝ) < (L k : ℝ) := by exact_mod_cast L_pos k
    have hdiv_eq : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) / (L k : ℝ≥0∞) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) / (L k : ℝ)) := by
      rw [← ENNReal.ofReal_natCast (L k), ENNReal.ofReal_div_of_pos hLpos]
    rw [hdiv_eq, ← ENNReal.ofReal_natCast F.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) hLpos]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    nlinarith
  have hmu_S0 : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) / 8) ≤ mu S0 := by
    rw [mu_apply, ENNReal.tsum_sigma']
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [tsum_fintype]
    let F : Finset (Fin (L k)) := Finset.univ.filter fun s => 4 ^ k + 2 ≤ s.val ∧ s.val < 3 * 4 ^ k
    rw [Finset.sum_congr rfl (g := fun s : Fin (L k) =>
        if s ∈ F then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) / (L k : ℝ≥0∞) else 0) fun s _ => by
      have hmem : (⟨k, s⟩ : Omega) ∈ S0 ↔ s ∈ F := by
        simp only [S0, F, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨trivial, h1, h2⟩⟩
      by_cases hs : s ∈ F
      · rw [if_pos (hmem.mpr hs), if_pos hs]; rfl
      · rw [if_neg (mt hmem.mp hs), if_neg hs]]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hcard : 4 ^ k ≤ F.card := by
      let g : Fin (4 ^ k) → Fin (L k) := fun i => ⟨i.val + (4 ^ k + 2), by unfold L; omega⟩
      have hginj : Function.Injective g := fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [g] at this; omega)
      have hsub : Finset.image g Finset.univ ⊆ F := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, g]
        omega
      calc 4 ^ k = (Finset.image g Finset.univ).card := by
            rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
        _ ≤ F.card := Finset.card_le_card hsub
    have hhalf_le : (L k : ℝ) / 8 ≤ (F.card : ℝ) := by
      have hL' : (L k : ℝ) = 4 * (4 ^ k : ℝ) := by unfold L; push_cast; ring
      have hc' : ((4 ^ k : ℕ) : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
      push_cast at hc'
      linarith
    have hLpos : (0 : ℝ) < (L k : ℝ) := by exact_mod_cast L_pos k
    have hdiv_eq : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) / (L k : ℝ≥0∞) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) / (L k : ℝ)) := by
      rw [← ENNReal.ofReal_natCast (L k), ENNReal.ofReal_div_of_pos hLpos]
    rw [hdiv_eq, ← ENNReal.ofReal_natCast F.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) hLpos]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    nlinarith
  have hdev : 2 * r ≤ |4 * r - m| ∨ 2 * r ≤ |0 - m| := by
    by_cases hm : m ≤ 2 * r
    · left; rw [abs_of_nonneg (by linarith)]; linarith
    · right; rw [abs_of_nonpos (by linarith)]; linarith
  have hev_lb : ENNReal.ofReal ((2 * r) ^ 2) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) / 8) ≤
      evariance X ν := by
    unfold evariance
    rcases hdev with h1 | h0
    · let E := S1 ×ˢ cube 1
      have hEm : MeasurableSet E := MeasurableSet.prod trivial measurableSet_cube1
      have hE_meas : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) / 8) ≤ ν E := by
        dsimp only [ν, E]
        rw [Measure.prod_prod, uniformShift1_cube, mul_one]
        exact hmu_S1
      calc ENNReal.ofReal ((2 * r) ^ 2) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) / 8)
          ≤ ENNReal.ofReal ((2 * r) ^ 2) * ν E := by gcongr
        _ = ∫⁻ _ in E, ENNReal.ofReal ((2 * r) ^ 2) ∂ν := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω in E, ‖X ω - m‖ₑ ^ 2 ∂ν := by
            refine setLIntegral_mono' hEm fun ω hω => ?_
            rcases hω with ⟨⟨hk_eq, hs1, hs2⟩, hu⟩
            rcases ω with ⟨⟨j, s⟩, u⟩
            dsimp only at hk_eq hs1 hs2 hu
            subst j
            have hX : X (⟨k, s⟩, u) = 4 * r := by
              dsimp only [X, r]
              rw [count_on_S1 k hk s hs1 hs2 u hu, ENNReal.toReal_natCast]
              unfold L; push_cast; ring
            rw [hX, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h1 2)
        _ ≤ ∫⁻ ω, ‖X ω - m‖ₑ ^ 2 ∂ν := setLIntegral_le_lintegral _ _
    · let E := S0 ×ˢ cube 1
      have hEm : MeasurableSet E := MeasurableSet.prod trivial measurableSet_cube1
      have hE_meas : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) / 8) ≤ ν E := by
        dsimp only [ν, E]
        rw [Measure.prod_prod, uniformShift1_cube, mul_one]
        exact hmu_S0
      calc ENNReal.ofReal ((2 * r) ^ 2) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) / 8)
          ≤ ENNReal.ofReal ((2 * r) ^ 2) * ν E := by gcongr
        _ = ∫⁻ _ in E, ENNReal.ofReal ((2 * r) ^ 2) ∂ν := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω in E, ‖X ω - m‖ₑ ^ 2 ∂ν := by
            refine setLIntegral_mono' hEm fun ω hω => ?_
            rcases hω with ⟨⟨hk_eq, hs1, hs2⟩, hu⟩
            rcases ω with ⟨⟨j, s⟩, u⟩
            dsimp only at hk_eq hs1 hs2 hu
            subst j
            have hX : X (⟨k, s⟩, u) = 0 := by
              dsimp only [X, r]
              rw [count_on_S0 k hk s hs1 hs2 u hu, ENNReal.toReal_zero]
            rw [hX, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h0 2)
        _ ≤ ∫⁻ ω, ‖X ω - m‖ₑ ^ 2 ∂ν := setLIntegral_le_lintegral _ _
  rw [pow_one]
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl hr_ne0) (Or.inl hr_top), one_mul]
  refine le_trans ?_ hev_lb
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hr_eq : r = (4 : ℝ) ^ k := by dsimp only [r]; push_cast; rfl
  have hprod : (2 * r) ^ 2 * ((1 / 2 : ℝ) ^ (k + 1) / 8) = r * (2 : ℝ) ^ k / 4 := by
    rw [hr_eq]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have hpow : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) = 1 := by
      rw [← mul_pow]; norm_num
    rw [mul_pow, pow_succ (1 / 2 : ℝ) k]
    calc (2 : ℝ) ^ 2 * ((4 : ℝ) ^ k) ^ 2 * (((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) / 8)
        = (4 : ℝ) ^ k * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k)) / 4 := by
            rw [h4]; ring
      _ = (4 : ℝ) ^ k * (2 : ℝ) ^ k / 4 := by rw [hpow, mul_one]
  rw [hprod]
  have h2ge : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  nlinarith

private theorem disproof_main : ¬ (type_of% @OMA.S_arxiv_2405_19881.main) := by
  intro hhyp
  have htend := hhyp 1 (by decide) A1 Omega mu pField
    pField_measurable pField_stationary count_ae_lt_top
  have hev : ∀ᶠ r : ℝ in atTop,
      evariance (fun ω => (count A1 pField r ω).toReal) (mu.prod (uniformShift 1)) /
        ENNReal.ofReal r ^ 1 < 1 :=
    htend.eventually (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  let k : ℕ := max 2 (Nat.ceil (max R 0))
  have hk2 : 2 ≤ k := le_max_left _ _
  have hRk : R ≤ ((4 ^ k : ℕ) : ℝ) := by
    have h1 : R ≤ max R 0 := le_max_left _ _
    have h2 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max R 0) : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 2 _
    have h4 : k ≤ 4 ^ k := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
    have h5 : (k : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := by exact_mod_cast h4
    linarith
  have hlt := hR ((4 ^ k : ℕ) : ℝ) hRk
  have hge := evariance_ge_one k hk2
  exact not_lt_of_ge hge hlt

end OMA.D_arxiv_2405_19881

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_19881.main) :=
  OMA.D_arxiv_2405_19881.disproof_main
