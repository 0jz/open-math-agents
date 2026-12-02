import OMAStatements.S_mo_423475

/-!
# Nowhere-vanishing smooth map to `ℝ²` on every positive-dimensional manifold (`mo-423475`)

Proves `OMA.S_mo_423475.main`: every second-countable Hausdorff smooth manifold `M` of dimension
`n ≥ 1` admits a `C^∞` map `f : M → ℝ²` whose manifold differential `mfderiv (𝓡 n) (𝓡 2) f x` is
nonzero at every point `x : M`.

## Proof Outline
1. **Finite-grid pigeonhole avoidance (no Sard's theorem):** For `n ≥ 1`, an open set `U ⊆ ℝⁿ`, a
   compact subset `B ⊆ U`, a `C¹` map `Φ : U → (ℝⁿ →L[ℝ] ℝ²)`, and `ε > 0`, there exists a linear
   map `L : ℝⁿ →L[ℝ] ℝ²` with `‖L‖ < ε` avoiding `Φ '' B`. Covering `B` by finitely many closed
   balls in `U` on which `Φ` is Lipschitz (via the Mean Value Theorem), subdividing each into `Qⁿ`
   coordinate subcubes produces `O(Mⁿ)` subcubes of diameter small enough to capture at most one
   point of an explicit `M^(2n)`-point separated grid inside `Metric.ball 0 ε`, yielding a
   pigeonhole contradiction for large `M`.
2. **Countable locally finite smooth bump covering:** Since `M` is Hausdorff, second-countable, and
   locally compact, `SmoothBumpCovering.exists_isSubordinate` yields a locally finite covering `fs`
   indexed by a countable type `ι`, with compact sets `K i = {x | fs i x = 1}` covering `M`.
   At every `x ∈ K i`, the bump `fs i` attains its global maximum `1`, so in the chart `φ i` its
   derivative vanishes and the map `ψ i x = (fs i x) • φ i x` has chart derivative `id` on `φ i '' K i`.
3. **Inductive linear perturbation:** Enumerating `ι` injectively into `ℕ`, choose linear maps
   `L_k : ℝⁿ →L[ℝ] ℝ²` inductively so that at step `k` (for `i` with `encode i = k`):
   - `‖L_k‖` is small enough to perturb the chart derivative of the partial sum `F_k` on every
     previously cleared compact set `φ j '' K j` by at most `δ_j / 2^(k + 2)`, and
   - `L_k` avoids `-(fderiv ℝ (F_k ∘ (φ i).symm))` on `φ i '' K i`, making `F_{k+1}` have
     nowhere-vanishing chart derivative bounded below by some `δ_k > 0` on `φ i '' K i`.
4. **Locally finite sum:** The global map `F x = ∑ᶠ i, L (encode i) (ψ i x)` is `C^∞` by
   `contMDiff_finsum`, agrees with a finite partial sum `F_N` on a neighborhood of every `x ∈ K j`,
   hence has `‖fderiv ℝ (F ∘ (φ j).symm) (φ j x)‖ ≥ δ_j / 2 > 0`, and therefore
   `mfderiv (𝓡 n) (𝓡 2) F x ≠ 0` by the chain rule `mfderiv_comp`.
-/

open Set Filter Metric Topology Manifold
open scoped BigOperators ContDiff Manifold

namespace OMA.P_mo_423475

/-! ### 1. Elementary finite-grid avoidance for `C¹` maps `ℝⁿ → (ℝⁿ →L[ℝ] ℝ²)` -/

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev F2 := EuclideanSpace ℝ (Fin 2)
private abbrev Lin (n : ℕ) := E n →L[ℝ] F2

private lemma norm_le_sum_abs {n : ℕ} (v : E n) :
    ‖v‖ ≤ ∑ j : Fin n, |v j| := by
  have hnonneg : 0 ≤ ∑ j : Fin n, |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_iff.mpr ⟨hnonneg, ?_⟩)
  have h1 : ∑ j : Fin n, ‖v j‖ ^ 2 ≤ (∑ j : Fin n, |v j|) ^ 2 := by
    have hsq : ∑ j : Fin n, ‖v j‖ ^ 2 = ∑ j : Fin n, |v j| * |v j| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq]
    rw [hsq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.single_le_sum (f := fun k => |v j| * |v k|)
      (fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
  exact h1

private lemma abs_coord_le_norm {n : ℕ} (v : E n) (j : Fin n) : |v j| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j

private noncomputable def mkLin {n : ℕ} (r0 r1 : Fin n → ℝ) : Lin n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![∑ j : Fin n, r0 j * v j, ∑ j : Fin n, r1 j * v j]
      map_add' := fun u v => by
        ext k
        fin_cases k <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext k
        fin_cases k <;> simp [mul_left_comm, Finset.mul_sum] }

private lemma mkLin_apply_zero {n : ℕ} (r0 r1 : Fin n → ℝ) (v : E n) :
    mkLin r0 r1 v 0 = ∑ j : Fin n, r0 j * v j := rfl

private lemma mkLin_apply_one {n : ℕ} (r0 r1 : Fin n → ℝ) (v : E n) :
    mkLin r0 r1 v 1 = ∑ j : Fin n, r1 j * v j := rfl

private lemma mkLin_opNorm_le {n : ℕ} {r0 r1 : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h0 : ∀ j, |r0 j| ≤ B) (h1 : ∀ j, |r1 j| ≤ B) :
    ‖mkLin r0 r1‖ ≤ 2 * (n : ℝ) * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hc0 : |mkLin r0 r1 v 0| ≤ (n : ℝ) * B * ‖v‖ := by
    rw [mkLin_apply_zero]
    calc |∑ j : Fin n, r0 j * v j|
        ≤ ∑ j : Fin n, |r0 j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |r0 j| * |v j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ _j : Fin n, B * ‖v‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul (h0 j) (abs_coord_le_norm v j) (abs_nonneg _) hB
      _ = (n : ℝ) * B * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hc1 : |mkLin r0 r1 v 1| ≤ (n : ℝ) * B * ‖v‖ := by
    rw [mkLin_apply_one]
    calc |∑ j : Fin n, r1 j * v j|
        ≤ ∑ j : Fin n, |r1 j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |r1 j| * |v j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ _j : Fin n, B * ‖v‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul (h1 j) (abs_coord_le_norm v j) (abs_nonneg _) hB
      _ = (n : ℝ) * B * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum : ‖mkLin r0 r1 v‖ ≤ |mkLin r0 r1 v 0| + |mkLin r0 r1 v 1| := by
    simpa [Fin.sum_univ_two] using norm_le_sum_abs (mkLin r0 r1 v)
  linarith

private lemma mkLin_sub_opNorm_ge_zero {n : ℕ} (r0 r1 r0' r1' : Fin n → ℝ) (j : Fin n) :
    |r0 j - r0' j| ≤ ‖mkLin r0 r1 - mkLin r0' r1'‖ := by
  let ej : E n := EuclideanSpace.single j (1 : ℝ)
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have h1 := abs_coord_le_norm ((mkLin r0 r1 - mkLin r0' r1') ej) 0
  have h2 := ContinuousLinearMap.le_opNorm (mkLin r0 r1 - mkLin r0' r1') ej
  rw [hej_norm, mul_one] at h2
  have heval : ((mkLin r0 r1 - mkLin r0' r1') ej) 0 = r0 j - r0' j := by
    simp only [ContinuousLinearMap.sub_apply, PiLp.sub_apply, mkLin_apply_zero, ej,
      EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [heval] at h1
  exact h1.trans h2

private lemma mkLin_sub_opNorm_ge_one {n : ℕ} (r0 r1 r0' r1' : Fin n → ℝ) (j : Fin n) :
    |r1 j - r1' j| ≤ ‖mkLin r0 r1 - mkLin r0' r1'‖ := by
  let ej : E n := EuclideanSpace.single j (1 : ℝ)
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have h1 := abs_coord_le_norm ((mkLin r0 r1 - mkLin r0' r1') ej) 1
  have h2 := ContinuousLinearMap.le_opNorm (mkLin r0 r1 - mkLin r0' r1') ej
  rw [hej_norm, mul_one] at h2
  have heval : ((mkLin r0 r1 - mkLin r0' r1') ej) 1 = r1 j - r1' j := by
    simp only [ContinuousLinearMap.sub_apply, PiLp.sub_apply, mkLin_apply_one, ej,
      EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [heval] at h1
  exact h1.trans h2

private lemma exists_avoid_lipschitz_finite_balls {n : ℕ} (hn : 1 ≤ n)
    {Φ : E n → Lin n} {t : ℕ} (c : Fin t → E n) (R C : ℝ)
    (hR : 0 < R) (hC : 0 < C)
    (hlip : ∀ a : Fin t, ∀ x ∈ Metric.closedBall (c a) R, ∀ y ∈ Metric.closedBall (c a) R,
      ‖Φ x - Φ y‖ ≤ C * ‖x - y‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Lin n, ‖L‖ < ε ∧ ∀ a : Fin t, ∀ y ∈ Metric.closedBall (c a) R, L ≠ Φ y := by
  by_contra hall
  have hcov : ∀ L : Lin n, ‖L‖ < ε → ∃ a : Fin t, ∃ y ∈ Metric.closedBall (c a) R, L = Φ y := by
    intro L hL
    by_contra hnone
    exact hall ⟨L, hL, fun a y hy heq => hnone ⟨a, y, hy, heq⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let K0 : ℕ := Nat.ceil (16 * C * R * (n : ℝ) ^ 2 / ε) + 2
  let M : ℕ := t * K0 ^ n + 1
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let step : ℝ := ε / (4 * (n : ℝ) * (M : ℝ))
  have hstep_pos : 0 < step := by positivity
  let gridMap : (Fin n → Fin M) × (Fin n → Fin M) → Lin n := fun ab =>
    mkLin (fun j => step * (ab.1 j : ℝ)) (fun j => step * (ab.2 j : ℝ))
  have hgrid_norm : ∀ ab, ‖gridMap ab‖ < ε := by
    intro ab
    have hB : ∀ k : Fin n → Fin M, ∀ j : Fin n, |step * (k j : ℝ)| ≤ step * (M : ℝ) := by
      intro k j
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (k j).isLt.le) hstep_pos.le
    have hle := mkLin_opNorm_le (n := n) (B := step * (M : ℝ)) (by positivity) (hB ab.1) (hB ab.2)
    have heq : 2 * (n : ℝ) * (step * (M : ℝ)) = ε / 2 := by
      dsimp only [step]
      field_simp [hn_pos.ne', hM_r.ne']
      ring
    linarith
  have hgrid_sep : ∀ ab ab', ab ≠ ab' → step ≤ ‖gridMap ab - gridMap ab'‖ := by
    intro ab ab' hne
    have hdiff : (∃ j, ab.1 j ≠ ab'.1 j) ∨ (∃ j, ab.2 j ≠ ab'.2 j) := by
      by_contra hno
      apply hne
      apply Prod.ext <;> funext j <;> by_contra hj
      · exact hno (Or.inl ⟨j, hj⟩)
      · exact hno (Or.inr ⟨j, hj⟩)
    rcases hdiff with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hge := mkLin_sub_opNorm_ge_zero
        (fun i => step * (ab.1 i : ℝ)) (fun i => step * (ab.2 i : ℝ))
        (fun i => step * (ab'.1 i : ℝ)) (fun i => step * (ab'.2 i : ℝ)) j
      have hne_nat : (ab.1 j).val ≠ (ab'.1 j).val := fun h => hj (Fin.ext h)
      have habs_ge : (1 : ℝ) ≤ |((ab.1 j : ℕ) : ℝ) - ((ab'.1 j : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have : ((ab.1 j).val : ℝ) + 1 ≤ ((ab'.1 j).val : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((ab'.1 j).val : ℝ) + 1 ≤ ((ab.1 j).val : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hfac : |step * (ab.1 j : ℝ) - step * (ab'.1 j : ℝ)| =
          step * |((ab.1 j : ℕ) : ℝ) - ((ab'.1 j : ℕ) : ℝ)| := by
        rw [← mul_sub, abs_mul, abs_of_pos hstep_pos]
      have hstep_le : step ≤ step * |((ab.1 j : ℕ) : ℝ) - ((ab'.1 j : ℕ) : ℝ)| := by
        nlinarith
      exact hstep_le.trans (hfac ▸ hge)
    · have hge := mkLin_sub_opNorm_ge_one
        (fun i => step * (ab.1 i : ℝ)) (fun i => step * (ab.2 i : ℝ))
        (fun i => step * (ab'.1 i : ℝ)) (fun i => step * (ab'.2 i : ℝ)) j
      have hne_nat : (ab.2 j).val ≠ (ab'.2 j).val := fun h => hj (Fin.ext h)
      have habs_ge : (1 : ℝ) ≤ |((ab.2 j : ℕ) : ℝ) - ((ab'.2 j : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have : ((ab.2 j).val : ℝ) + 1 ≤ ((ab'.2 j).val : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((ab'.2 j).val : ℝ) + 1 ≤ ((ab.2 j).val : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hfac : |step * (ab.2 j : ℝ) - step * (ab'.2 j : ℝ)| =
          step * |((ab.2 j : ℕ) : ℝ) - ((ab'.2 j : ℕ) : ℝ)| := by
        rw [← mul_sub, abs_mul, abs_of_pos hstep_pos]
      have hstep_le : step ≤ step * |((ab.2 j : ℕ) : ℝ) - ((ab'.2 j : ℕ) : ℝ)| := by
        nlinarith
      exact hstep_le.trans (hfac ▸ hge)
  choose aOf yOf hyOf hΦOf using fun ab => hcov (gridMap ab) (hgrid_norm ab)
  let Q : ℕ := Nat.ceil (4 * C * R * (n : ℝ) / step) + 1
  have hQ_pos : 0 < Q := by dsimp only [Q]; omega
  have hQ_r : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hQ_gt : 4 * C * R * (n : ℝ) / step < (Q : ℝ) := by
    have hc : 4 * C * R * (n : ℝ) / step ≤ (Nat.ceil (4 * C * R * (n : ℝ) / step) : ℝ) :=
      Nat.le_ceil _
    dsimp only [Q]; push_cast; linarith
  have hQ_le : Q ≤ K0 * M := by
    have hrew : 4 * C * R * (n : ℝ) / step = (16 * C * R * (n : ℝ) ^ 2 / ε) * (M : ℝ) := by
      dsimp only [step]
      field_simp [hn_pos.ne', hM_r.ne', hε.ne']
      ring
    have hc1 : 16 * C * R * (n : ℝ) ^ 2 / ε ≤ (Nat.ceil (16 * C * R * (n : ℝ) ^ 2 / ε) : ℝ) :=
      Nat.le_ceil _
    have hmul : 4 * C * R * (n : ℝ) / step ≤
        ((Nat.ceil (16 * C * R * (n : ℝ) ^ 2 / ε) * M : ℕ) : ℝ) := by
      rw [hrew, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hc1 hM_r.le
    have hceil_le : Nat.ceil (4 * C * R * (n : ℝ) / step) ≤
        Nat.ceil (16 * C * R * (n : ℝ) ^ 2 / ε) * M :=
      Nat.ceil_le.mpr hmul
    dsimp only [Q, K0]
    nlinarith
  let bucket : (Fin n → Fin M) × (Fin n → Fin M) → Fin t × (Fin n → Fin Q) := fun ab =>
    (aOf ab, fun j =>
      let idx := min (Q - 1) ⌊((yOf ab j - c (aOf ab) j + R) / (2 * R)) * (Q : ℝ)⌋₊
      ⟨idx, by omega⟩)
  have hbucket_inj : Function.Injective bucket := by
    intro ab ab' heq
    by_contra hne
    have ha_eq : aOf ab = aOf ab' := congrArg Prod.fst heq
    have hj_eq : ∀ j : Fin n,
        min (Q - 1) ⌊((yOf ab j - c (aOf ab) j + R) / (2 * R)) * (Q : ℝ)⌋₊ =
        min (Q - 1) ⌊((yOf ab' j - c (aOf ab') j + R) / (2 * R)) * (Q : ℝ)⌋₊ := fun j =>
      congrArg Fin.val (congrFun (congrArg Prod.snd heq) j)
    have hcoord_close : ∀ j : Fin n, |yOf ab j - yOf ab' j| ≤ 2 * R / (Q : ℝ) := by
      intro j
      have hab_r : |yOf ab j - c (aOf ab) j| ≤ R := by
        have h1 := abs_coord_le_norm (yOf ab - c (aOf ab)) j
        have h2 : ‖yOf ab - c (aOf ab)‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hyOf ab
        exact h1.trans h2
      have hab'_r : |yOf ab' j - c (aOf ab) j| ≤ R := by
        have h1 := abs_coord_le_norm (yOf ab' - c (aOf ab)) j
        have h2 : ‖yOf ab' - c (aOf ab)‖ ≤ R := by
          rw [ha_eq]
          simpa [Metric.mem_closedBall, dist_eq_norm] using hyOf ab'
        exact h1.trans h2
      let u := ((yOf ab j - c (aOf ab) j + R) / (2 * R)) * (Q : ℝ)
      let v := ((yOf ab' j - c (aOf ab) j + R) / (2 * R)) * (Q : ℝ)
      have hu0 : 0 ≤ u := by
        have h1 : 0 ≤ yOf ab j - c (aOf ab) j + R := by linarith [(abs_le.mp hab_r).1]
        dsimp only [u]; positivity
      have hv0 : 0 ≤ v := by
        have h1 : 0 ≤ yOf ab' j - c (aOf ab) j + R := by linarith [(abs_le.mp hab'_r).1]
        dsimp only [v]; positivity
      have huQ : u ≤ (Q : ℝ) := by
        have : yOf ab j - c (aOf ab) j ≤ R := (abs_le.mp hab_r).2
        dsimp only [u]
        have hdiv : (yOf ab j - c (aOf ab) j + R) / (2 * R) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith
      have hvQ : v ≤ (Q : ℝ) := by
        have : yOf ab' j - c (aOf ab) j ≤ R := (abs_le.mp hab'_r).2
        dsimp only [v]
        have hdiv : (yOf ab' j - c (aOf ab) j + R) / (2 * R) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith
      have hfloor_eq : min (Q - 1) ⌊u⌋₊ = min (Q - 1) ⌊v⌋₊ := by
        simpa [u, v, ha_eq] using hj_eq j
      have huv_close : |u - v| ≤ 1 := by
        have hle_u : ((min (Q - 1) ⌊u⌋₊ : ℕ) : ℝ) ≤ u := by
          exact le_trans (by exact_mod_cast min_le_right (Q - 1) ⌊u⌋₊) (Nat.floor_le hu0)
        have hle_v : ((min (Q - 1) ⌊v⌋₊ : ℕ) : ℝ) ≤ v := by
          exact le_trans (by exact_mod_cast min_le_right (Q - 1) ⌊v⌋₊) (Nat.floor_le hv0)
        have hu_le : u ≤ ((min (Q - 1) ⌊u⌋₊ : ℕ) : ℝ) + 1 := by
          by_cases hlt : ⌊u⌋₊ < Q - 1
          · rw [min_eq_right hlt.le]; exact (Nat.lt_floor_add_one u).le
          · have hge : Q - 1 ≤ ⌊u⌋₊ := Nat.le_of_not_lt hlt
            rw [min_eq_left hge]
            have hQ1 : ((Q - 1 : ℕ) : ℝ) + 1 = (Q : ℝ) := by
              rw [Nat.cast_sub hQ_pos, Nat.cast_one]; ring
            linarith
        have hv_le : v ≤ ((min (Q - 1) ⌊v⌋₊ : ℕ) : ℝ) + 1 := by
          by_cases hlt : ⌊v⌋₊ < Q - 1
          · rw [min_eq_right hlt.le]; exact (Nat.lt_floor_add_one v).le
          · have hge : Q - 1 ≤ ⌊v⌋₊ := Nat.le_of_not_lt hlt
            rw [min_eq_left hge]
            have hQ1 : ((Q - 1 : ℕ) : ℝ) + 1 = (Q : ℝ) := by
              rw [Nat.cast_sub hQ_pos, Nat.cast_one]; ring
            linarith
        rw [hfloor_eq] at hle_u hu_le
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdiff_eq : u - v = (yOf ab j - yOf ab' j) * ((Q : ℝ) / (2 * R)) := by
        dsimp only [u, v]; field_simp [hR.ne']; ring
      rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Q : ℝ) / (2 * R))] at huv_close
      have hdiv_le := (le_div_iff₀ (by positivity : (0 : ℝ) < (Q : ℝ) / (2 * R))).mpr huv_close
      have hrew : 1 / ((Q : ℝ) / (2 * R)) = 2 * R / (Q : ℝ) := by
        field_simp [hQ_r.ne', hR.ne']
      rwa [hrew] at hdiv_le
    have hnorm_y : ‖yOf ab - yOf ab'‖ ≤ (n : ℝ) * (2 * R / (Q : ℝ)) := by
      calc ‖yOf ab - yOf ab'‖
          ≤ ∑ j : Fin n, |(yOf ab - yOf ab') j| := norm_le_sum_abs _
        _ ≤ ∑ _j : Fin n, (2 * R / (Q : ℝ)) := Finset.sum_le_sum fun j _ => hcoord_close j
        _ = (n : ℝ) * (2 * R / (Q : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hΦ_close : ‖gridMap ab - gridMap ab'‖ ≤ C * ((n : ℝ) * (2 * R / (Q : ℝ))) := by
      rw [hΦOf ab, hΦOf ab']
      have hy'_in : yOf ab' ∈ Metric.closedBall (c (aOf ab)) R := by
        rw [ha_eq]; exact hyOf ab'
      exact (hlip (aOf ab) (yOf ab) (hyOf ab) (yOf ab') hy'_in).trans
        (mul_le_mul_of_nonneg_left hnorm_y hC.le)
    have hsep := hgrid_sep ab ab' hne
    have hlt_step : C * ((n : ℝ) * (2 * R / (Q : ℝ))) < step / 2 := by
      have h1 : 4 * C * R * (n : ℝ) < (Q : ℝ) * step := (div_lt_iff₀ hstep_pos).mp hQ_gt
      have h2 : C * ((n : ℝ) * (2 * R / (Q : ℝ))) = (2 * C * R * (n : ℝ)) / (Q : ℝ) := by ring
      rw [h2, div_lt_iff₀ hQ_r]
      linarith
    linarith
  have hcard_le := Fintype.card_le_of_injective bucket hbucket_inj
  simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hcard_le
  have hQ_pow : Q ^ n ≤ K0 ^ n * M ^ n := by
    calc Q ^ n ≤ (K0 * M) ^ n := Nat.pow_le_pow_left hQ_le n
      _ = K0 ^ n * M ^ n := Nat.mul_pow K0 M n
  have hbound : M ^ n * M ^ n ≤ (t * K0 ^ n) * M ^ n := by
    calc M ^ n * M ^ n ≤ t * Q ^ n := hcard_le
      _ ≤ t * (K0 ^ n * M ^ n) := Nat.mul_le_mul_left t hQ_pow
      _ = (t * K0 ^ n) * M ^ n := by ring
  have hMn_pos : 0 < M ^ n := Nat.pow_pos hM_pos
  have hMn_le : M ^ n ≤ t * K0 ^ n := Nat.le_of_mul_le_mul_right hbound hMn_pos
  have hM_le_Mn : M ≤ M ^ n := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ n := Nat.pow_le_pow_right hM_pos hn
  have : M ≤ t * K0 ^ n := hM_le_Mn.trans hMn_le
  dsimp only [M] at this
  omega

private lemma exists_avoid_c1_compact {n : ℕ} (hn : 1 ≤ n)
    {U B : Set (E n)} (hU : IsOpen U) (hB : IsCompact B) (hBU : B ⊆ U)
    {Φ : E n → Lin n} (hΦ : ContDiffOn ℝ 1 Φ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Lin n, ‖L‖ < ε ∧ ∀ y ∈ B, L ≠ Φ y := by
  have hex_unif : ∃ R > 0, ∀ y ∈ B, Metric.closedBall y R ⊆ U := by
    by_cases hB_emp : B = ∅
    · exact ⟨1, by norm_num, fun y hy => by simp [hB_emp] at hy⟩
    have hB_ne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hB_emp
    by_cases hUc : Uᶜ = ∅
    · have hU_univ : U = Set.univ := Set.compl_empty_iff.mp hUc
      exact ⟨1, by norm_num, fun _ _ _ _ => by rw [hU_univ]; trivial⟩
    have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
    have hcont_d : ContinuousOn (fun y => Metric.infDist y Uᶜ) B :=
      (Metric.continuous_infDist_pt Uᶜ).continuousOn
    obtain ⟨y0, hy0B, hy0_min⟩ := hB.exists_isMinOn hB_ne hcont_d
    have hpos_y0 : 0 < Metric.infDist y0 Uᶜ :=
      (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (fun h => h (hBU hy0B))
    refine ⟨Metric.infDist y0 Uᶜ / 2, half_pos hpos_y0, fun y hy z hz => ?_⟩
    by_contra hzU
    have hzUc : z ∈ Uᶜ := hzU
    have h1 : Metric.infDist y Uᶜ ≤ dist y z := Metric.infDist_le_dist_of_mem hzUc
    have h2 : dist y z ≤ Metric.infDist y0 Uᶜ / 2 := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp hz
    have h3 : Metric.infDist y0 Uᶜ ≤ Metric.infDist y Uᶜ := hy0_min hy
    linarith
  obtain ⟨R, hR, hR_sub⟩ := hex_unif
  -- Cover B by finitely many balls of radius R
  obtain ⟨S'set, hS'_sub, hS'_fin, hS'_cov⟩ := hB.elim_finite_subcover_image
    (fun y (_ : y ∈ B) => Metric.isOpen_ball)
    (fun y hy => Set.mem_biUnion hy (Metric.mem_ball_self hR))
  let S' : Finset (E n) := hS'_fin.toFinset
  have hS'_sub' : ∀ y ∈ S', y ∈ B := fun y hy => hS'_sub (hS'_fin.mem_toFinset.mp hy)
  let t := S'.card
  let eS : Fin t ≃ S' := (Fintype.equivFinOfCardEq (by simp [t])).symm
  let c : Fin t → E n := fun a => (eS a).val
  -- Uniform Lipschitz constant C across all a : Fin t on closedBall (c a) R
  have hC_each : ∀ a : Fin t, ∃ C > 0, ∀ z ∈ Metric.closedBall (c a) R, ‖fderiv ℝ Φ z‖ ≤ C := by
    intro a
    have hcb : Metric.closedBall (c a) R ⊆ U := hR_sub (c a) (hS'_sub' (c a) (eS a).property)
    have hcont_fd : ContinuousOn (fun z => ‖fderiv ℝ Φ z‖) (Metric.closedBall (c a) R) :=
      continuous_norm.comp_continuousOn ((hΦ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hcb)
    obtain ⟨z0, -, hz0⟩ := (isCompact_closedBall (c a) R).exists_isMaxOn
      ⟨c a, Metric.mem_closedBall_self hR.le⟩ hcont_fd
    exact ⟨‖fderiv ℝ Φ z0‖ + 1, by positivity, fun z hz => by linarith [show ‖fderiv ℝ Φ z‖ ≤ ‖fderiv ℝ Φ z0‖ from hz0 hz]⟩
  choose C_a hC_a_pos hC_a_bd using hC_each
  let C : ℝ := (∑ a : Fin t, C_a a) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ a : Fin t, C_a a := Finset.sum_nonneg fun a _ => (hC_a_pos a).le
    dsimp only [C]; linarith
  have hlip : ∀ a : Fin t, ∀ x ∈ Metric.closedBall (c a) R, ∀ y ∈ Metric.closedBall (c a) R,
      ‖Φ x - Φ y‖ ≤ C * ‖x - y‖ := by
    intro a x hx y hy
    have hcb : Metric.closedBall (c a) R ⊆ U := hR_sub (c a) (hS'_sub' (c a) (eS a).property)
    have hdiff : ∀ z ∈ Metric.closedBall (c a) R, DifferentiableAt ℝ Φ z := fun z hz =>
      (hΦ.contDiffAt (hU.mem_nhds (hcb hz))).differentiableAt (by simp)
    have hbd : ∀ z ∈ Metric.closedBall (c a) R, ‖fderiv ℝ Φ z‖ ≤ C := fun z hz => by
      have h1 := hC_a_bd a z hz
      have h2 : C_a a ≤ ∑ b : Fin t, C_a b :=
        Finset.single_le_sum (fun b _ => (hC_a_pos b).le) (Finset.mem_univ a)
      dsimp only [C]; linarith
    have hmv := (convex_closedBall (c a) R).norm_image_sub_le_of_norm_fderiv_le hdiff hbd hy hx
    simpa [norm_sub_rev] using hmv
  obtain ⟨L, hL_norm, hL_avoid⟩ := exists_avoid_lipschitz_finite_balls hn c R C hR hC_pos hlip hε
  refine ⟨L, hL_norm, fun y hy => ?_⟩
  obtain ⟨z, hzS, hyz⟩ := Set.mem_iUnion₂.mp (hS'_cov hy)
  exact hL_avoid (eS.symm ⟨z, hS'_fin.mem_toFinset.mpr hzS⟩) y (by
    simpa [c] using Metric.ball_subset_closedBall hyz)

/-! ### 2. Manifold helpers -/

private lemma mfderiv_ne_zero_of_fderiv_chart_symm {n : ℕ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    {f : M → F2} (hf : ContMDiff (𝓡 n) (𝓡 2) ∞ f)
    (c x : M) (hx : x ∈ (chartAt (E n) c).source)
    (hne : fderiv ℝ (f ∘ (chartAt (E n) c).symm) (chartAt (E n) c x) ≠ 0) :
    mfderiv (𝓡 n) (𝓡 2) f x ≠ 0 := by
  intro hzero
  apply hne
  let φ := chartAt (E n) c
  let y := φ x
  have hy : y ∈ φ.target := φ.map_source hx
  have hφ_md : MDifferentiableAt (𝓡 n) (𝓡 n) φ.symm y :=
    ((contMDiffOn_chart_symm (I := 𝓡 n) (n := (∞ : WithTop ℕ∞))).contMDiffAt
      (φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hf_md : MDifferentiableAt (𝓡 n) (𝓡 2) f (φ.symm y) :=
    hf.mdifferentiable (by simp) _
  have hcomp := mfderiv_comp y hf_md hφ_md
  rw [mfderiv_eq_fderiv] at hcomp
  have hinv : φ.symm y = x := φ.left_inv hx
  have hzero' : mfderiv (𝓡 n) (𝓡 2) f (φ.symm y) = 0 := by rw [hinv]; exact hzero
  change fderiv ℝ (f ∘ φ.symm) y = 0
  rw [hcomp, hzero', ContinuousLinearMap.zero_comp]
  rfl

private lemma countable_of_smoothBumpCovering {n : ℕ}
    {M : Type} [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace (E n) M] {ι : Type*}
    (fs : SmoothBumpCovering ι (𝓡 n) M Set.univ) :
    Countable ι := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense M
  have hcov : (Set.univ : Set ι) ⊆ ⋃ d ∈ D, {i : ι | d ∈ Function.support (fs i)} := by
    intro i _
    obtain ⟨d, hd_supp, hdD⟩ := hD_dense.inter_open_nonempty
      (Function.support (fs i)) (fs i).isOpen_support (fs i).nonempty_support
    exact Set.mem_biUnion hdD hd_supp
  have hcnt_u : (⋃ d ∈ D, {i : ι | d ∈ Function.support (fs i)}).Countable :=
    hD_cnt.biUnion fun d _ => (fs.point_finite d).countable
  exact Set.countable_univ_iff.mp (hcnt_u.mono hcov)

/-! ### 3. Main theorem -/

private theorem main_proof :
    ∀ (n : ℕ), 1 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
      ∃ f : M → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡 n) (𝓡 2) ∞ f ∧
        ∀ x : M, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0 := by
  intro n hn M _ _ _ _ _
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E n) M
  -- Extract a locally finite smooth bump covering of M
  obtain ⟨ι, fs, _⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 n) (M := M)
    isClosed_univ (U := fun _ => Set.univ) (fun _ _ => Filter.univ_mem)
  have : Countable ι := countable_of_smoothBumpCovering fs
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat ι
  let ofNat : ℕ → Option ι := fun k =>
    if h : ∃ i : ι, enc i = k then some h.choose else none
  have hofNat_enc : ∀ i : ι, ofNat (enc i) = some i := by
    intro i
    have hex : ∃ j : ι, enc j = enc i := ⟨i, rfl⟩
    dsimp only [ofNat]
    rw [dif_pos hex]
    congr 1
    exact henc hex.choose_spec
  have hofNat_some : ∀ k i, ofNat k = some i → enc i = k := by
    intro k i h
    dsimp only [ofNat] at h
    split_ifs at h with hex
    have hi : hex.choose = i := Option.some.inj h
    rw [← hi]; exact hex.choose_spec
  -- For each bump i, define chart φ i, compact set K i = {fs i = 1}, image B i, and bump-coordinate map ψ i
  let φ : ι → OpenPartialHomeomorph M (E n) := fun i => chartAt (E n) (fs.c i)
  let K : ι → Set M := fun i => {x : M | fs i x = 1}
  let B : ι → Set (E n) := fun i => (φ i) '' (K i)
  let ψ : ι → M → E n := fun i x => (fs i x) • (φ i x)
  have hK_sub : ∀ i, K i ⊆ (φ i).source := fun i x hx =>
    (fs i).support_subset_source (by simp [show fs i x = 1 from hx])
  have hK_compact : ∀ i, IsCompact (K i) := fun i =>
    (fs i).hasCompactSupport.of_isClosed_subset
      (isClosed_eq (fs i).continuous continuous_const)
      (fun x hx => subset_closure (by simp [show fs i x = 1 from hx]))
  have hB_compact : ∀ i, IsCompact (B i) := fun i =>
    (hK_compact i).image_of_continuousOn ((φ i).continuousOn.mono (hK_sub i))
  have hB_sub : ∀ i, B i ⊆ (φ i).target := by
    intro i y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (φ i).map_source (hK_sub i hx)
  have hψ_smooth : ∀ i, ContMDiff (𝓡 n) (𝓡 n) ∞ (ψ i) := fun i =>
    (fs i).contMDiff_smul contMDiffOn_chart
  have hψ_chart_smooth : ∀ i j, ContDiffOn ℝ ∞ (ψ i ∘ (φ j).symm) (φ j).target := by
    intro i j
    exact contMDiffOn_iff_contDiffOn.mp ((hψ_smooth i).comp_contMDiffOn contMDiffOn_chart_symm)
  -- Key property: on B i, fderiv ℝ (ψ i ∘ (φ i).symm) y = ContinuousLinearMap.id ℝ (E n)
  have hψ_fderiv_self : ∀ i, ∀ y ∈ B i,
      HasFDerivAt (ψ i ∘ (φ i).symm) (ContinuousLinearMap.id ℝ (E n)) y := by
    intro i y hy
    obtain ⟨x, hxK, rfl⟩ := hy
    have hxs : x ∈ (φ i).source := hK_sub i hxK
    have hyt : φ i x ∈ (φ i).target := (φ i).map_source hxs
    have hfs_diff : DifferentiableAt ℝ (fs i ∘ (φ i).symm) (φ i x) := by
      have hcm : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fs i ∘ (φ i).symm) (φ i).target :=
        (fs i).contMDiff.comp_contMDiffOn contMDiffOn_chart_symm
      have hcd : ContDiffOn ℝ ∞ (fs i ∘ (φ i).symm) (φ i).target :=
        contMDiffOn_iff_contDiffOn.mp hcm
      exact (hcd.contDiffAt ((φ i).open_target.mem_nhds hyt)).differentiableAt (by simp)
    have hfs_max : IsLocalMax (fs i ∘ (φ i).symm) (φ i x) := by
      refine Filter.Eventually.of_forall fun z => ?_
      change fs i ((φ i).symm z) ≤ fs i ((φ i).symm (φ i x))
      rw [(φ i).left_inv hxs, show fs i x = 1 from hxK]
      exact (fs i).le_one
    have hfs_hfd : HasFDerivAt (fs i ∘ (φ i).symm) (0 : E n →L[ℝ] ℝ) (φ i x) := by
      rw [← hfs_max.fderiv_eq_zero]
      exact hfs_diff.hasFDerivAt
    have hprod := hfs_hfd.smul (hasFDerivAt_id (φ i x))
    have hval1 : (fs i ∘ (φ i).symm) (φ i x) = 1 := by
      change fs i ((φ i).symm (φ i x)) = 1
      rw [(φ i).left_inv hxs]; exact hxK
    rw [hval1, ContinuousLinearMap.zero_smulRight, add_zero, one_smul] at hprod
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [(φ i).open_target.mem_nhds hyt] with z hz
    change (fs i ((φ i).symm z)) • φ i ((φ i).symm z) = (fs i ((φ i).symm z)) • z
    rw [(φ i).right_inv hz]
  -- Define finite partial sum operator
  let Fpart : (ℕ → Lin n) → ℕ → M → F2 := fun L k x =>
    ∑ m ∈ Finset.range k, match ofNat m with
      | none => (0 : F2)
      | some i => L m (ψ i x)
  have hFpart_smooth : ∀ L k, ContMDiff (𝓡 n) (𝓡 2) ∞ (Fpart L k) := by
    intro L k
    refine ContMDiff.sum fun m _ => ?_
    cases h : ofNat m with
    | none => exact contMDiff_const
    | some i => exact (L m).contMDiff.comp (hψ_smooth i)
  have hFpart_chart_smooth : ∀ L k j, ContDiffOn ℝ ∞ (Fpart L k ∘ (φ j).symm) (φ j).target := by
    intro L k j
    exact contMDiffOn_iff_contDiffOn.mp ((hFpart_smooth L k).comp_contMDiffOn contMDiffOn_chart_symm)
  -- Inductive step: construct prefix (L, δ) of length k satisfying the lower-bound invariant
  let Invariant (k : ℕ) (L : ℕ → Lin n) (δ : ℕ → ℝ) : Prop :=
    ∀ m < k, ∀ i : ι, ofNat m = some i →
      0 < δ m ∧
      ∀ y ∈ B i, δ m * (1 / 2 + 1 / (2 : ℝ) ^ (k + 1)) ≤
        ‖fderiv ℝ (Fpart L k ∘ (φ i).symm) y‖
  have hstep : ∀ (k : ℕ) (st : {p : (ℕ → Lin n) × (ℕ → ℝ) // Invariant k p.1 p.2}),
      ∃ (Lk : Lin n) (δk : ℝ),
        Invariant (k + 1) (Function.update st.val.1 k Lk) (Function.update st.val.2 k δk) := by
    intro k ⟨⟨L, δ⟩, hinv⟩
    cases hok : ofNat k with
    | none =>
      refine ⟨0, 1, fun m hm i hmi => ?_⟩
      have hmk : m < k := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hlt
        · rw [hok] at hmi; cases hmi
      have hF_eq : Fpart (Function.update L k 0) (k + 1) = Fpart L k := by
        funext x
        dsimp only [Fpart]
        rw [Finset.sum_range_succ, hok, add_zero]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrk : r ≠ k := (Finset.mem_range.mp hr).ne
        cases ofNat r <;> simp [Function.update, hrk]
      obtain ⟨hδm, hbd⟩ := hinv m hmk i hmi
      refine ⟨by simpa [Function.update, hmk.ne] using hδm, fun y hy => ?_⟩
      rw [Function.update_of_ne hmk.ne, hF_eq]
      have hpow : (1 : ℝ) / (2 : ℝ) ^ (k + 1 + 1) ≤ 1 / (2 : ℝ) ^ (k + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * 2 := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (k + 1) by positivity]
        rw [pow_succ]; exact this
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hδm.le) (hbd y hy)
    | some i =>
      -- Bound ‖fderiv ℝ (ψ i ∘ (φ j).symm) y‖ on each previous compact set B j (m < k)
      have hC_prev : ∀ m < k, ∃ C ≥ (0 : ℝ), ∀ j : ι, ofNat m = some j →
          ∀ y ∈ B j, ‖fderiv ℝ (ψ i ∘ (φ j).symm) y‖ ≤ C := by
        intro m hm
        cases hmj : ofNat m with
        | none => exact ⟨0, le_rfl, fun _ h => by cases h⟩
        | some j =>
          by_cases hBne : (B j).Nonempty
          · have hcont : ContinuousOn (fun y => ‖fderiv ℝ (ψ i ∘ (φ j).symm) y‖) (B j) := by
              have h1 : ContinuousOn (fderiv ℝ (ψ i ∘ (φ j).symm)) (φ j).target :=
                (hψ_chart_smooth i j).continuousOn_fderiv_of_isOpen (φ j).open_target (by simp)
              exact (h1.mono (hB_sub j)).norm
            obtain ⟨z0, -, hz0⟩ := (hB_compact j).exists_isMaxOn hBne hcont
            refine ⟨‖fderiv ℝ (ψ i ∘ (φ j).symm) z0‖, norm_nonneg _, fun j' hj' y hy => ?_⟩
            have hjeq : j = j' := Option.some.inj hj'
            subst hjeq
            exact hz0 hy
          · refine ⟨0, le_rfl, fun j' hj' y hy => ?_⟩
            have hjeq : j = j' := Option.some.inj hj'
            subst hjeq
            exact (hBne ⟨y, hy⟩).elim
      choose Cprev hCprev_nn hCprev_bd using hC_prev
      -- Choose ε > 0 small enough for all m < k
      have hex_ε : ∃ ε > (0 : ℝ), ∀ m (hm : m < k), ∀ j : ι, ofNat m = some j →
          ε * Cprev m hm ≤ δ m / (2 : ℝ) ^ (k + 2) := by
        let vals : Finset ℝ := insert 1 ((Finset.range k).attach.image fun ⟨m, hm⟩ =>
          let hm' := Finset.mem_range.mp hm
          match hmj : ofNat m with
          | none => 1
          | some _ => δ m / ((2 : ℝ) ^ (k + 2) * (Cprev m hm' + 1)))
        have hvals_ne : vals.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
        have hvals_pos : ∀ r ∈ vals, 0 < r := by
          intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr_img
          · norm_num
          · obtain ⟨⟨m, hm⟩, -, rfl⟩ := Finset.mem_image.mp hr_img
            have hm' := Finset.mem_range.mp hm
            dsimp only
            split
            · norm_num
            · rename_i j hmj
              have hδm := (hinv m hm' j hmj).1
              have hCnn := hCprev_nn m hm'
              positivity
        refine ⟨vals.min' hvals_ne, hvals_pos _ (Finset.min'_mem _ _), fun m hm j hmj => ?_⟩
        have hmem : δ m / ((2 : ℝ) ^ (k + 2) * (Cprev m hm + 1)) ∈ vals := by
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
          refine ⟨⟨m, Finset.mem_range.mpr hm⟩, Finset.mem_attach _ _, ?_⟩
          dsimp only
          split
          · rename_i hnone; rw [hmj] at hnone; cases hnone
          · rfl
        have hmin_le : vals.min' hvals_ne ≤ δ m / ((2 : ℝ) ^ (k + 2) * (Cprev m hm + 1)) :=
          Finset.min'_le _ _ hmem
        have hδm := (hinv m hm j hmj).1
        have hCnn := hCprev_nn m hm
        calc vals.min' hvals_ne * Cprev m hm
            ≤ (δ m / ((2 : ℝ) ^ (k + 2) * (Cprev m hm + 1))) * Cprev m hm :=
              mul_le_mul_of_nonneg_right hmin_le hCnn
          _ ≤ (δ m / ((2 : ℝ) ^ (k + 2) * (Cprev m hm + 1))) * (Cprev m hm + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = δ m / (2 : ℝ) ^ (k + 2) := by
              have hne1 : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
              have hne2 : Cprev m hm + 1 ≠ 0 := by linarith
              field_simp [hne1, hne2]
      obtain ⟨ε, hε_pos, hε_bd⟩ := hex_ε
      -- Use exists_avoid_c1_compact to choose Lk with ‖Lk‖ < ε avoiding -(fderiv (Fpart L k ∘ (φ i).symm)) on B i
      let Φ : E n → Lin n := fun y => -(fderiv ℝ (Fpart L k ∘ (φ i).symm) y)
      have hΦ_c1 : ContDiffOn ℝ 1 Φ (φ i).target := by
        have h12 : (1 : WithTop ℕ∞) + 1 ≤ ∞ :=
          le_trans (show (1 : WithTop ℕ∞) + 1 = ((2 : ℕ) : WithTop ℕ∞) by norm_num).le
            (WithTop.coe_le_coe.mpr le_top)
        have hfd : ContDiffOn ℝ 1 (fderiv ℝ (Fpart L k ∘ (φ i).symm)) (φ i).target :=
          (hFpart_chart_smooth L k i).fderiv_of_isOpen (φ i).open_target h12
        exact hfd.neg
      obtain ⟨Lk, hLk_norm, hLk_avoid⟩ := exists_avoid_c1_compact hn (φ i).open_target
        (hB_compact i) (hB_sub i) hΦ_c1 hε_pos
      let L' := Function.update L k Lk
      -- Compute Fpart L' (k + 1) x = Fpart L k x + Lk (ψ i x)
      have hF'_eq : ∀ x, Fpart L' (k + 1) x = Fpart L k x + Lk (ψ i x) := by
        intro x
        dsimp only [Fpart]
        rw [Finset.sum_range_succ, hok]
        congr 1
        · refine Finset.sum_congr rfl fun r hr => ?_
          have hrk : r ≠ k := (Finset.mem_range.mp hr).ne
          cases ofNat r <;> simp [L', Function.update, hrk]
        · simp [L']
      -- Check fderiv of Fpart L' (k + 1) ∘ (φ j).symm at any y ∈ (φ j).target
      have hF'_fderiv : ∀ j, ∀ y ∈ (φ j).target,
          fderiv ℝ (Fpart L' (k + 1) ∘ (φ j).symm) y =
            fderiv ℝ (Fpart L k ∘ (φ j).symm) y +
              Lk.comp (fderiv ℝ (ψ i ∘ (φ j).symm) y) := by
        intro j y hy
        have hfn : Fpart L' (k + 1) ∘ (φ j).symm =
            (Fpart L k ∘ (φ j).symm) + (fun z => Lk ((ψ i ∘ (φ j).symm) z)) := by
          funext z; exact hF'_eq ((φ j).symm z)
        rw [hfn]
        have hd1 : DifferentiableAt ℝ (Fpart L k ∘ (φ j).symm) y :=
          ((hFpart_chart_smooth L k j).contDiffAt ((φ j).open_target.mem_nhds hy)).differentiableAt (by simp)
        have hdψ : DifferentiableAt ℝ (ψ i ∘ (φ j).symm) y :=
          ((hψ_chart_smooth i j).contDiffAt ((φ j).open_target.mem_nhds hy)).differentiableAt (by simp)
        have hd2 : HasFDerivAt (fun z => Lk ((ψ i ∘ (φ j).symm) z))
            (Lk.comp (fderiv ℝ (ψ i ∘ (φ j).symm) y)) y :=
          Lk.hasFDerivAt.comp y hdψ.hasFDerivAt
        exact (hd1.hasFDerivAt.add hd2).fderiv
      -- On B i, fderiv of Fpart L' (k + 1) ∘ (φ i).symm is nowhere zero, hence bounded below by some δk > 0
      have hF'_nz_i : ∀ y ∈ B i, fderiv ℝ (Fpart L' (k + 1) ∘ (φ i).symm) y ≠ 0 := by
        intro y hy
        rw [hF'_fderiv i y (hB_sub i hy), (hψ_fderiv_self i y hy).fderiv,
          ContinuousLinearMap.comp_id]
        intro h0
        apply hLk_avoid y hy
        exact eq_neg_of_add_eq_zero_right h0
      have hex_δk : ∃ δk > (0 : ℝ), ∀ y ∈ B i,
          δk ≤ ‖fderiv ℝ (Fpart L' (k + 1) ∘ (φ i).symm) y‖ := by
        by_cases hBne : (B i).Nonempty
        · have hcont : ContinuousOn (fun y => ‖fderiv ℝ (Fpart L' (k + 1) ∘ (φ i).symm) y‖) (B i) := by
            have h1 : ContinuousOn (fderiv ℝ (Fpart L' (k + 1) ∘ (φ i).symm)) (φ i).target :=
              (hFpart_chart_smooth L' (k + 1) i).continuousOn_fderiv_of_isOpen (φ i).open_target (by simp)
            exact (h1.mono (hB_sub i)).norm
          obtain ⟨z0, hz0B, hz0_min⟩ := (hB_compact i).exists_isMinOn hBne hcont
          exact ⟨‖fderiv ℝ (Fpart L' (k + 1) ∘ (φ i).symm) z0‖,
            norm_pos_iff.mpr (hF'_nz_i z0 hz0B), fun y hy => hz0_min hy⟩
        · exact ⟨1, by norm_num, fun y hy => (hBne ⟨y, hy⟩).elim⟩
      obtain ⟨δk, hδk_pos, hδk_bd⟩ := hex_δk
      refine ⟨Lk, δk, fun m hm j hmj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmk | rfl
      · obtain ⟨hδm, hbdm⟩ := hinv m hmk j hmj
        refine ⟨by simpa [Function.update, hmk.ne] using hδm, fun y hy => ?_⟩
        rw [Function.update_of_ne hmk.ne, hF'_fderiv j y (hB_sub j hy)]
        have htri : ‖fderiv ℝ (Fpart L k ∘ (φ j).symm) y‖ -
            ‖Lk.comp (fderiv ℝ (ψ i ∘ (φ j).symm) y)‖ ≤
            ‖fderiv ℝ (Fpart L k ∘ (φ j).symm) y + Lk.comp (fderiv ℝ (ψ i ∘ (φ j).symm) y)‖ := by
          have := norm_sub_le (fderiv ℝ (Fpart L k ∘ (φ j).symm) y +
            Lk.comp (fderiv ℝ (ψ i ∘ (φ j).symm) y)) (Lk.comp (fderiv ℝ (ψ i ∘ (φ j).symm) y))
          simpa using this
        have hpert : ‖Lk.comp (fderiv ℝ (ψ i ∘ (φ j).symm) y)‖ ≤ δ m / (2 : ℝ) ^ (k + 2) := by
          calc ‖Lk.comp (fderiv ℝ (ψ i ∘ (φ j).symm) y)‖
              ≤ ‖Lk‖ * ‖fderiv ℝ (ψ i ∘ (φ j).symm) y‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ε * Cprev m hmk :=
                mul_le_mul hLk_norm.le (hCprev_bd m hmk j hmj y hy) (norm_nonneg _) hε_pos.le
            _ ≤ δ m / (2 : ℝ) ^ (k + 2) := hε_bd m hmk j hmj
        have hold := hbdm y hy
        have halg : δ m * (1 / 2 + 1 / (2 : ℝ) ^ (k + 1 + 1)) =
            δ m * (1 / 2 + 1 / (2 : ℝ) ^ (k + 1)) - δ m / (2 : ℝ) ^ (k + 2) := by
          have hne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
          rw [show k + 1 + 1 = (k + 1) + 1 by omega, show k + 2 = (k + 1) + 1 by omega, pow_succ]
          field_simp [hne]; ring
        linarith
      · have hjeq : i = j := Option.some.inj (hok.symm.trans hmj)
        subst hjeq
        refine ⟨by simpa [Function.update] using hδk_pos, fun y hy => ?_⟩
        rw [Function.update_self]
        have hle1 : 1 / 2 + 1 / (2 : ℝ) ^ (m + 1 + 1) ≤ 1 := by
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1 + 1) := by
            have : 2 ^ 1 ≤ 2 ^ (m + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast this
          have : 1 / (2 : ℝ) ^ (m + 1 + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
          linarith
        exact le_trans (by nlinarith) (hδk_bd y hy)
  -- Run the recursion using Classical.choose to build the sequence of states
  choose stepL stepδ hstepInv using hstep
  let state : (k : ℕ) → {p : (ℕ → Lin n) × (ℕ → ℝ) // Invariant k p.1 p.2} :=
    Nat.rec ⟨(fun _ => 0, fun _ => 1), fun m hm => (Nat.not_lt_zero m hm).elim⟩
      (fun k st => ⟨(Function.update st.val.1 k (stepL k st),
        Function.update st.val.2 k (stepδ k st)), hstepInv k st⟩)
  -- Prefix agreement: for m < k, (state k).val.1 m = (state (m + 1)).val.1 m
  have hstate_stable : ∀ m k, m < k →
      (state k).val.1 m = (state (m + 1)).val.1 m ∧ (state k).val.2 m = (state (m + 1)).val.2 m := by
    intro m k hmk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with hlt | rfl
      · obtain ⟨h1, h2⟩ := ih hlt
        exact ⟨by simpa [state, Function.update, hlt.ne] using h1,
               by simpa [state, Function.update, hlt.ne] using h2⟩
      · exact ⟨rfl, rfl⟩
  let Lfin : ℕ → Lin n := fun m => (state (m + 1)).val.1 m
  let δfin : ℕ → ℝ := fun m => (state (m + 1)).val.2 m
  have hFpart_stable : ∀ k, Fpart Lfin k = Fpart (state k).val.1 k := by
    intro k
    funext x
    dsimp only [Fpart]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk := Finset.mem_range.mp hm
    cases ofNat m with
    | none => rfl
    | some i => simp [Lfin, (hstate_stable m k hmk).1]
  have hInv_fin : ∀ k, Invariant k Lfin δfin := by
    intro k m hmk i hmi
    obtain ⟨h1, h2⟩ := (state k).property m hmk i hmi
    have hst := hstate_stable m k hmk
    refine ⟨by simpa [δfin, hst.2] using h1, fun y hy => ?_⟩
    rw [hFpart_stable k]
    simpa [δfin, hst.2] using h2 y hy
  -- Define global map F as the locally finite sum ∑ᶠ i : ι, Lfin (enc i) (ψ i x)
  let F : M → F2 := fun x => ∑ᶠ i : ι, Lfin (enc i) (ψ i x)
  have hsupp_sub : ∀ i : ι, Function.support (fun x => Lfin (enc i) (ψ i x)) ⊆ Function.support (fs i) := by
    intro i x hx
    intro h0
    apply hx
    simp [ψ, h0]
  have hlf : LocallyFinite fun i : ι => Function.support (fun x => Lfin (enc i) (ψ i x)) :=
    fs.locallyFinite.subset hsupp_sub
  have hF_smooth : ContMDiff (𝓡 n) (𝓡 2) ∞ F :=
    contMDiff_finsum (fun i => (Lfin (enc i)).contMDiff.comp (hψ_smooth i)) hlf
  refine ⟨F, hF_smooth, fun x => ?_⟩
  let j := fs.ind x trivial
  have hxjK : x ∈ K j := fs.apply_ind x trivial
  have hxjs : x ∈ (φ j).source := hK_sub j hxjK
  have hφxjB : φ j x ∈ B j := ⟨x, hxjK, rfl⟩
  -- Pick neighborhood W ∈ 𝓝 x meeting only finitely many supports of fs
  obtain ⟨W, hWx, hWfin⟩ := fs.locallyFinite x
  let Sfin : Finset ι := hWfin.toFinset
  let N : ℕ := max (enc j) (Sfin.sup enc) + 1
  have hjN : enc j < N := by dsimp only [N]; omega
  -- On W, F coincides with Fpart Lfin N
  have hF_eq_on_W : ∀ z ∈ W, F z = Fpart Lfin N z := by
    intro z hz
    have hsupp_in : Function.support (fun i : ι => Lfin (enc i) (ψ i z)) ⊆ (Sfin : Set ι) := by
      intro i hi
      by_contra hnotin
      have hnot_inter : ¬ (Function.support (fs i) ∩ W).Nonempty := by
        simpa [Sfin] using hnotin
      have hfs0 : fs i z = 0 := by
        by_contra hne
        exact hnot_inter ⟨z, hne, hz⟩
      exact hi (by simp [ψ, hfs0])
    dsimp only [F, Fpart]
    rw [finsum_eq_sum_of_support_subset _ hsupp_in]
    -- Rewrite ∑ m ∈ range N, match ofNat m ... as ∑ i ∈ Sfin, ...
    have hsum_img : ∑ m ∈ Finset.range N, (match ofNat m with
        | none => (0 : F2)
        | some i => Lfin m (ψ i z)) =
        ∑ m ∈ Sfin.image enc, (match ofNat m with
        | none => (0 : F2)
        | some i => Lfin m (ψ i z)) := by
      symm
      apply Finset.sum_subset
      · intro m hm
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
        have hle : enc i ≤ Sfin.sup enc := Finset.le_sup (f := enc) hi
        exact Finset.mem_range.mpr (by dsimp only [N]; omega)
      · intro m _ hmnot
        cases hmi : ofNat m with
        | none => rfl
        | some i =>
          have hnotS : i ∉ Sfin := fun hi => hmnot (Finset.mem_image.mpr ⟨i, hi, hofNat_some m i hmi⟩)
          have hnot_inter : ¬ (Function.support (fs i) ∩ W).Nonempty := by
            simpa [Sfin] using hnotS
          have hfs0 : fs i z = 0 := by
            by_contra hne
            exact hnot_inter ⟨z, hne, hz⟩
          simp [ψ, hfs0]
    rw [hsum_img, Finset.sum_image (fun a _ b _ h => henc h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hofNat_enc i]
  -- Hence F ∘ (φ j).symm agrees with Fpart Lfin N ∘ (φ j).symm near φ j x
  have hev_eq : F ∘ (φ j).symm =ᶠ[𝓝 (φ j x)] Fpart Lfin N ∘ (φ j).symm := by
    have hcont_symm : ContinuousAt (φ j).symm (φ j x) :=
      ((φ j).continuousOn_symm.continuousAt ((φ j).open_target.mem_nhds ((φ j).map_source hxjs)))
    have hpre : (φ j).symm ⁻¹' W ∈ 𝓝 (φ j x) := by
      apply hcont_symm.preimage_mem_nhds
      rwa [(φ j).left_inv hxjs]
    filter_upwards [hpre] with z hz
    exact hF_eq_on_W ((φ j).symm z) hz
  have hfd_eq : fderiv ℝ (F ∘ (φ j).symm) (φ j x) =
      fderiv ℝ (Fpart Lfin N ∘ (φ j).symm) (φ j x) := hev_eq.fderiv_eq
  obtain ⟨hδj_pos, hbdj⟩ := hInv_fin N (enc j) hjN j (hofNat_enc j)
  have hnorm_pos : 0 < ‖fderiv ℝ (F ∘ (φ j).symm) (φ j x)‖ := by
    rw [hfd_eq]
    have h1 := hbdj (φ j x) hφxjB
    have h2 : 0 < δfin (enc j) * (1 / 2 + 1 / (2 : ℝ) ^ (N + 1)) := by positivity
    linarith
  exact mfderiv_ne_zero_of_fderiv_chart_symm hF_smooth (fs.c j) x hxjs (norm_pos_iff.mp hnorm_pos)

end OMA.P_mo_423475

theorem OMA.solution : type_of% @OMA.S_mo_423475.main :=
  OMA.P_mo_423475.main_proof
