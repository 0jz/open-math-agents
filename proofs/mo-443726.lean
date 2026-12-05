import OMAStatements.S_mo_443726
open Filter
open scoped Topology BigOperators
universe u
namespace OMA
abbrev GammaAmbient := BoundedContinuousFunction (ULift.{u} ℕ) ℝ × ℝ
abbrev gc (p : GammaAmbient.{u}) (i : ℕ) : ℝ := p.1 (ULift.up i)
noncomputable def gammaSub (s : ℝ) : Submodule ℝ GammaAmbient.{u} where
  carrier := {p | Tendsto (gc p) atTop (𝓝 (s * p.2))}
  zero_mem' := by
    change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (s * 0))
    rw [mul_zero]
    exact tendsto_const_nhds
  add_mem' := by
    intro p q hp hq
    change Tendsto (gc p) _ _ at hp
    change Tendsto (gc q) _ _ at hq
    change Tendsto (fun i => gc p i + gc q i) _ (𝓝 (s * (p.2 + q.2)))
    rw [mul_add]
    exact hp.add hq
  smul_mem' := by
    intro a p hp
    change Tendsto (gc p) _ _ at hp
    change Tendsto (fun i => a * gc p i) _ (𝓝 (s * (a * p.2)))
    rw [mul_left_comm]
    exact tendsto_const_nhds.mul hp
abbrev GammaSpace (s : ℝ) := ↥(gammaSub.{u} s)
noncomputable instance gammaNorm (s : ℝ) : NormedAddCommGroup (GammaSpace.{u} s) := inferInstance
noncomputable instance gammaModule (s : ℝ) : NormedSpace ℝ (GammaSpace.{u} s) := inferInstance
lemma gc_le (p : GammaAmbient.{u}) (i : ℕ) : ‖gc p i‖ ≤ ‖p‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm p.1 _).trans (le_max_left _ _)
lemma gc_norm {p : GammaAmbient.{u}} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖gc p i‖ ≤ C) (h' : ‖p.2‖ ≤ C) : ‖p‖ ≤ C :=
  max_le ((BoundedContinuousFunction.norm_le hC).2 (fun i => h i.down)) h'
lemma gammaSub_closed (s : ℝ) : IsClosed (gammaSub.{u} s : Set GammaAmbient.{u}) := by
  apply IsSeqClosed.isClosed
  intro p q hp hq
  change Tendsto (gc q) atTop (𝓝 (s * q.2))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (3 * (‖s‖ + 1)) := by positivity
  obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.mp hq) _ hδ
  have hd : ‖p j - q‖ < ε / (3 * (‖s‖ + 1)) := by
    simpa only [dist_eq_norm] using hj j le_rfl
  have h₁ : ‖p j - q‖ < ε / 3 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 3 * (‖s‖ + 1))).mp hd
    nlinarith [norm_nonneg (p j - q), norm_nonneg s, mul_nonneg (norm_nonneg (p j - q)) (norm_nonneg s)]
  have h₂ : ‖s‖ * ‖p j - q‖ < ε / 3 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 3 * (‖s‖ + 1))).mp hd
    nlinarith [norm_nonneg (p j - q)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hp j) (ε / 3) (by positivity)
  refine ⟨N, fun i hi => ?_⟩
  rw [dist_eq_norm]
  calc
    ‖gc q i - s * q.2‖ = ‖(gc q i - gc (p j) i) + (gc (p j) i - s * (p j).2) + s * ((p j).2 - q.2)‖ := by ring_nf
    _ ≤ ‖gc q i - gc (p j) i‖ + ‖gc (p j) i - s * (p j).2‖ + ‖s * ((p j).2 - q.2)‖ := by
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by
      have hh₁ : ‖gc q i - gc (p j) i‖ < ε / 3 := by
        rw [norm_sub_rev]
        exact (gc_le (p j - q) i).trans_lt h₁
      have hh₂ : ‖s * ((p j).2 - q.2)‖ < ε / 3 := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (le_max_right ‖(p j - q).1‖ ‖(p j - q).2‖) (norm_nonneg s)).trans_lt h₂
      have hh₃ := hN i hi
      rw [dist_eq_norm] at hh₃
      linarith
instance gammaSpaceComplete (s : ℝ) : CompleteSpace (GammaSpace.{u} s) :=
  (gammaSub_closed s).completeSpace_coe
noncomputable def gmake (s : ℝ) (k : ℕ) (v : ℕ → ℝ) (c : ℝ) : GammaSpace.{u} s := by
  let C := ‖s * c‖ + ∑ i ∈ Finset.range k, ‖v i‖
  have h (i : ULift.{u} ℕ) : ‖if i.down < k then v i.down else s * c‖ ≤ C := by
    split_ifs with hi
    · exact (Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_range.mpr hi)).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg (v i))
  refine ⟨(BoundedContinuousFunction.ofNormedAddCommGroupDiscrete _ C h, c), ?_⟩
  change Tendsto (fun i : ℕ => if i < k then v i else s * c) atTop (𝓝 (s * c))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with i hi using (if_neg (not_lt.mpr hi)).symm
@[simp] lemma gc_make (s : ℝ) (k : ℕ) (v : ℕ → ℝ) (c : ℝ) (i : ℕ) :
    gc (gmake.{u} s k v c).val i = if i < k then v i else s * c := rfl
@[simp] lemma gc_make_snd (s : ℝ) (k : ℕ) (v : ℕ → ℝ) (c : ℝ) :
    (gmake.{u} s k v c).val.2 = c := rfl
noncomputable def geval (s : ℝ) (i : Option ℕ) : StrongDual ℝ (GammaSpace.{u} s) :=
  LinearMap.mkContinuous
    { toFun := fun (x : GammaSpace.{u} s) => match i with | none => x.val.2 | some j => gc x.val j
      map_add' := by intro x y; cases i <;> rfl
      map_smul' := by intro a x; cases i <;> rfl } 1
    (by intro x; rw [one_mul]; cases i; exact le_max_right _ _; exact gc_le _ _)
lemma geval_le (s : ℝ) (i : Option ℕ) : ‖geval.{u} s i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
lemma geval_none {s : ℝ} (x : GammaSpace.{u} s) : geval s none x = x.val.2 := rfl
lemma geval_some {s : ℝ} (x : GammaSpace.{u} s) (i : ℕ) : geval s (some i) x = gc x.val i := rfl
lemma geval_ext {s : ℝ} {x y : GammaSpace.{u} s} (h : ∀ i, geval s i x = geval s i y) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · ext i
    simpa only [geval_some] using h (some i.down)
  · exact h none
noncomputable def gbasis (s : ℝ) (i : ℕ) : GammaSpace.{u} s :=
  gmake s (i+1) (fun j => if j = i then 1 else 0) 0
noncomputable def gmarker (s : ℝ) : GammaSpace.{u} s := gmake s 0 (fun _ => 0) 1
@[simp] lemma geval_basis (s : ℝ) (i j : ℕ) : geval.{u} s (some j) (gbasis s i) = if j = i then 1 else 0 := by
  simp only [gbasis, geval_some, gc_make, mul_zero]
  by_cases h : j = i
  · subst j; simp
  · simp [h]
@[simp] lemma geval_basis_none (s : ℝ) (i : ℕ) : geval.{u} s none (gbasis s i) = 0 := rfl
@[simp] lemma geval_marker (s : ℝ) (j : ℕ) : geval.{u} s (some j) (gmarker s) = s := by
  simp [gmarker, geval_some]
@[simp] lemma geval_marker_none (s : ℝ) : geval.{u} s none (gmarker s) = 1 := rfl
lemma gmake_eq (s : ℝ) (k : ℕ) (v : ℕ → ℝ) (c : ℝ) :
    gmake.{u} s k v c = c • gmarker s + ∑ i ∈ Finset.range k, (v i - s*c) • gbasis s i := by
  apply geval_ext
  intro j
  cases j with
  | none =>
    simp only [map_add, map_sum, map_smul, smul_eq_mul, geval_marker_none, geval_basis_none,
      mul_one, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  | some j =>
    simp only [map_add, map_sum, map_smul, smul_eq_mul, geval_marker, geval_basis, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [geval_some, gc_make, Finset.mem_range]
    split_ifs <;> ring
lemma gapply_make {s : ℝ} (f : StrongDual ℝ (GammaSpace.{u} s)) (k : ℕ) (v : ℕ → ℝ) (c : ℝ) :
    f (gmake s k v c) = c * f (gmarker s) + ∑ i ∈ Finset.range k, (v i - s*c) * f (gbasis s i) := by
  rw [gmake_eq]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
lemma gle_sum {s : ℝ} (f : StrongDual ℝ (GammaSpace.{u} s)) (k : ℕ) :
    ∑ i ∈ Finset.range k, ‖f (gbasis s i)‖ ≤ ‖f‖ := by
  let v (i : ℕ) : ℝ := if 0 ≤ f (gbasis s i) then 1 else -1
  let x : GammaSpace.{u} s := gmake s k v 0
  have hx : ‖x‖ ≤ 1 := by
    change ‖x.val‖ ≤ 1
    apply gc_norm zero_le_one
    · intro i
      simp only [x, gc_make, mul_zero, v]
      by_cases h₁ : i < k <;> by_cases h₂ : 0 ≤ f (gbasis s i) <;> simp [h₁, h₂]
    · simp [x]
  have he : f x = ∑ i ∈ Finset.range k, ‖f (gbasis s i)‖ := by
    rw [show x = gmake s k v 0 from rfl, gapply_make]
    simp only [mul_zero, zero_mul, sub_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    simp only [v, Real.norm_eq_abs]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  calc
    _ = f x := he.symm
    _ ≤ ‖f x‖ := le_abs_self _
    _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    _ ≤ ‖f‖ := mul_le_of_le_one_right (norm_nonneg _) hx
noncomputable def gcut {s : ℝ} (x : GammaSpace.{u} s) (k : ℕ) : GammaSpace.{u} s :=
  gmake s k (gc x.val) x.val.2
lemma gcut_conv {s : ℝ} (x : GammaSpace.{u} s) : Tendsto (gcut x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht : Tendsto (gc x.val) atTop (𝓝 (s*x.val.2)) := x.property
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε/2) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm]
  suffices hh : ‖(gcut x k - x).val‖ ≤ ε/2 by exact hh.trans_lt (by linarith)
  apply gc_norm (by positivity)
  · intro i
    change ‖gc (gcut x k).val i - gc x.val i‖ ≤ ε/2
    simp only [gcut, gc_make]
    split_ifs with hi
    · rw [sub_self, norm_zero]; positivity
    · rw [norm_sub_rev, ← dist_eq_norm]
      exact (hN i (hk.trans (Nat.le_of_not_gt hi))).le
  · change ‖(gcut x k).val.2 - x.val.2‖ ≤ ε/2
    simp only [gcut, gc_make_snd, sub_self, norm_zero]
    positivity
noncomputable abbrev gpartial {s : ℝ} (f : StrongDual ℝ (GammaSpace.{u} s)) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, ‖f (gbasis s i)‖
lemma gcut_error {s : ℝ} (hs : 0 ≤ s) (f : StrongDual ℝ (GammaSpace.{u} s)) :
    ∃ L : ℝ, Tendsto (gpartial f) atTop (𝓝 L) ∧
      ∀ x : GammaSpace.{u} s, ‖x‖ ≤ 1 → ∀ k,
        ‖f x - f (gcut x k)‖ ≤ (1+s)*(L - gpartial f k) := by
  have hsum := summable_of_sum_range_le (fun i => norm_nonneg (f (gbasis s i))) (gle_sum f)
  let L := ∑' i, ‖f (gbasis s i)‖
  have hlim : Tendsto (gpartial f) atTop (𝓝 L) := hsum.hasSum.tendsto_sum_nat
  refine ⟨L, hlim, fun x hx k => ?_⟩
  have hcv : Tendsto (fun j => f (gcut x j)) atTop (𝓝 (f x)) :=
    f.continuous.continuousAt.tendsto.comp (gcut_conv x)
  apply le_of_tendsto_of_tendsto ((hcv.sub tendsto_const_nhds).norm)
    ((hlim.sub tendsto_const_nhds).const_mul (1+s))
  filter_upwards [eventually_ge_atTop k] with j hj
  change ‖f (gcut x j) - f (gcut x k)‖ ≤ (1+s)*(gpartial f j - gpartial f k)
  simp only [gcut, gapply_make]
  let w (i : ℕ) := (gc x.val i - s*x.val.2) * f (gbasis s i)
  have hId : (x.val.2 * f (gmarker s) + ∑ i ∈ Finset.range j, w i) -
      (x.val.2 * f (gmarker s) + ∑ i ∈ Finset.range k, w i) = ∑ i ∈ Finset.Ico k j, w i := by
    rw [← Finset.sum_range_add_sum_Ico w hj]
    ring
  rw [hId]
  calc
    ‖∑ i ∈ Finset.Ico k j, w i‖ ≤ ∑ i ∈ Finset.Ico k j, ‖w i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.Ico k j, (1+s)*‖f (gbasis s i)‖ := by
      apply Finset.sum_le_sum
      intro i _
      change ‖(gc x.val i - s*x.val.2) * f (gbasis s i)‖ ≤ (1+s)*‖f (gbasis s i)‖
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        ‖gc x.val i - s*x.val.2‖ ≤ ‖gc x.val i‖ + s*‖x.val.2‖ := by
          simpa only [norm_mul, Real.norm_eq_abs s, abs_of_nonneg hs] using norm_sub_le (gc x.val i) (s*x.val.2)
        _ ≤ 1+s := add_le_add ((gc_le _ _).trans hx)
          (by simpa using mul_le_mul_of_nonneg_left ((le_max_right ‖x.val.1‖ ‖x.val.2‖).trans hx) hs)
    _ = (1+s)*(gpartial f j - gpartial f k) := by
      rw [← Finset.mul_sum]
      congr 1
      change _ = (∑ i ∈ Finset.range j, ‖f (gbasis s i)‖) - _
      rw [← Finset.sum_range_add_sum_Ico (fun i => ‖f (gbasis s i)‖) hj]
      ring
lemma gweak {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Ultrafilter ℕ) (a : ℕ → StrongDual ℝ E)
    (ha : ∀ n, a n ∈ Metric.closedBall 0 1) :
    ∃ f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ ∀ x, Tendsto (fun n => a n x) F (𝓝 (f x)) := by
  let b (n : ℕ) : WeakDual ℝ E := StrongDual.toWeakDual (a n)
  have hmem : ∀ᶠ w in (F.map b : Filter (WeakDual ℝ E)),
      w ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1 := by
    change ∀ᶠ n in (F : Filter ℕ), WeakDual.toStrongDual (b n) ∈ Metric.closedBall 0 1
    exact Eventually.of_forall fun n => by simpa [b] using ha n
  obtain ⟨w, hw, ht⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 1).ultrafilter_le_nhds'
    (F.map b) hmem
  refine ⟨WeakDual.toStrongDual w, mem_closedBall_zero_iff.mp hw, ?_⟩
  intro x
  exact (WeakDual.eval_continuous x).continuousAt.tendsto.comp (show Tendsto b F (𝓝 w) from ht)
lemma gbidual {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (hx : ∀ n, x n ∈ Metric.closedBall 0 1) :
    ∃ z : StrongDual ℝ (StrongDual ℝ E), ‖z‖ ≤ 1 ∧
      ∀ f, Tendsto (fun n => f (x n)) (hyperfilter ℕ) (𝓝 (z f)) := by
  let v := NormedSpace.inclusionInDoubleDual ℝ E
  exact gweak (hyperfilter ℕ) (fun n => v (x n)) (fun n =>
    mem_closedBall_zero_iff.mpr ((NormedSpace.double_dual_bound ℝ E (x n)).trans (mem_closedBall_zero_iff.mp (hx n))))
lemma gupper {s : ℝ} (hs : 0 ≤ s)
    (x : ℕ → GammaSpace.{u} s) (f : ℕ → StrongDual ℝ (GammaSpace.{u} s))
    (a b : ℕ → ℝ) (A B : ℝ)
    (hx : ∀ n, x n ∈ Metric.closedBall 0 1) (hf : ∀ m, f m ∈ Metric.closedBall 0 1)
    (ha : ∀ n, Tendsto (fun m => f m (x n)) atTop (𝓝 (a n)))
    (hb : ∀ m, Tendsto (fun n => f m (x n)) atTop (𝓝 (b m)))
    (hA : Tendsto a atTop (𝓝 A)) (hB : Tendsto b atTop (𝓝 B)) : ‖A-B‖ ≤ 1+s := by
  obtain ⟨g, _, hgt⟩ := gweak (hyperfilter ℕ) f hf
  obtain ⟨z, hz, hzt⟩ := gbidual x hx
  have ha' (n : ℕ) : a n = g (x n) := tendsto_nhds_unique
    ((ha n).mono_left Nat.hyperfilter_le_atTop) (hgt (x n))
  have hAt : Tendsto (fun n => g (x n)) (hyperfilter ℕ) (𝓝 A) :=
    (hA.mono_left Nat.hyperfilter_le_atTop).congr ha'
  let c := z (geval s none)
  let v (i : ℕ) := z (geval s (some i))
  let y (k : ℕ) := gmake s k v c
  have hyt (k : ℕ) (l : StrongDual ℝ (GammaSpace.{u} s)) :
      Tendsto (fun n => l (gcut (x n) k)) (hyperfilter ℕ) (𝓝 (l (y k))) := by
    have hc : Tendsto (fun n => (x n).val.2) (hyperfilter ℕ) (𝓝 c) := hzt (geval s none)
    have hv (i : ℕ) : Tendsto (fun n => gc (x n).val i) (hyperfilter ℕ) (𝓝 (v i)) := hzt (geval s (some i))
    simp only [gcut, y, gapply_make]
    exact (hc.mul_const _).add (tendsto_finsetSum _ (fun i _ => ((hv i).sub (hc.const_mul s)).mul_const _))
  have hn (k : ℕ) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ‖x n - y k‖ ≤ 1+s := by
    have hsmall (i : Option ℕ) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        ‖geval s i (x n) - z (geval s i)‖ < 1 := by
      simpa only [dist_eq_norm] using (hzt (geval s i)).eventually (Metric.ball_mem_nhds _ zero_lt_one)
    have hh : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i ∈ Finset.range k,
        ‖geval s (some i) (x n) - v i‖ < 1 :=
      (eventually_all_finset _).2 (fun i _ => hsmall (some i))
    have hc : ‖c‖ ≤ 1 := (z.le_opNorm (geval s none)).trans
      (mul_le_one₀ hz (norm_nonneg _) (geval_le s none))
    filter_upwards [hh, hsmall none] with n hn hcn
    change ‖(x n - y k).val‖ ≤ 1+s
    apply gc_norm (by positivity)
    · intro i
      change ‖gc (x n).val i - gc (y k).val i‖ ≤ 1+s
      simp only [y, gc_make]
      split_ifs with hi
      · exact (hn i (Finset.mem_range.mpr hi)).le.trans (by linarith)
      · calc
          ‖gc (x n).val i - s*c‖ ≤ ‖gc (x n).val i‖ + ‖s*c‖ := norm_sub_le _ _
          _ ≤ 1+s := add_le_add ((gc_le _ _).trans (mem_closedBall_zero_iff.mp (hx n)))
            (by rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hs]; simpa using mul_le_mul_of_nonneg_left hc hs)
    · change ‖(x n).val.2 - (y k).val.2‖ ≤ 1+s
      exact hcn.le.trans (by linarith)
  have hBk (k : ℕ) : ‖B - g (y k)‖ ≤ 1+s := by
    have hbm (m : ℕ) : ‖b m - f m (y k)‖ ≤ 1+s := by
      apply le_of_tendsto (((hb m).mono_left Nat.hyperfilter_le_atTop).sub tendsto_const_nhds).norm
      filter_upwards [hn k] with n hn'
      rw [← map_sub]
      exact ((f m).le_opNorm _).trans (by
        simpa only [one_mul] using mul_le_mul (mem_closedBall_zero_iff.mp (hf m)) hn' (norm_nonneg _) zero_le_one)
    exact le_of_tendsto (((hB.mono_left Nat.hyperfilter_le_atTop).sub (hgt (y k))).norm)
      (Eventually.of_forall hbm)
  obtain ⟨L, hL, herr⟩ := gcut_error hs g
  have hAk (k : ℕ) : ‖A - g (y k)‖ ≤ (1+s)*(L - gpartial g k) :=
    le_of_tendsto ((hAt.sub (hyt k g)).norm)
      (Eventually.of_forall fun n => herr (x n) (mem_closedBall_zero_iff.mp (hx n)) k)
  have hfinal (k : ℕ) : ‖A-B‖ ≤ (1+s)*(L - gpartial g k) + (1+s) := by
    calc
      ‖A-B‖ = ‖(A - g (y k)) + (g (y k) - B)‖ := by ring_nf
      _ ≤ ‖A - g (y k)‖ + ‖B - g (y k)‖ := by
        rw [norm_sub_rev B (g (y k))]
        exact norm_add_le _ _
      _ ≤ _ := add_le_add (hAk k) (hBk k)
  have ht := (((tendsto_const_nhds (x := L)).sub hL).const_mul (1+s)).add_const (1+s)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using ht) (Eventually.of_forall hfinal)
noncomputable def gexample (s : ℝ) (n : ℕ) : GammaSpace.{u} s := gmake s n (fun _ => 1) (-1)
lemma gexample_ball {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) :
    gexample.{u} s n ∈ Metric.closedBall 0 1 := by
  apply mem_closedBall_zero_iff.mpr
  change ‖(gexample s n).val‖ ≤ 1
  apply gc_norm zero_le_one
  · intro i
    simp only [gexample, gc_make, mul_neg, mul_one]
    by_cases h : i < n <;> simp [h, Real.norm_eq_abs, abs_of_nonneg hs, hs']
  · simp [gexample]
lemma gexample_inner (s : ℝ) (n : ℕ) :
    Tendsto (fun m => geval.{u} s (some m) (gexample s n)) atTop (𝓝 (-s)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  simp [geval_some, gexample, not_lt.mpr hm]
lemma gexample_outer (s : ℝ) (m : ℕ) :
    Tendsto (fun n => geval.{u} s (some m) (gexample s n)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop m] with n hn
  simp [geval_some, gexample, hn]
noncomputable def gGaps (s : ℝ) : Set ℝ := {d : ℝ |
    ∃ (x : ℕ → GammaSpace.{u} s) (f : ℕ → StrongDual ℝ (GammaSpace.{u} s))
      (a b : ℕ → ℝ) (A B : ℝ),
      (∀ n, x n ∈ Metric.closedBall 0 1) ∧
      (∀ m, f m ∈ Metric.closedBall 0 1) ∧
      (∀ n, Tendsto (fun m => f m (x n)) atTop (𝓝 (a n))) ∧
      (∀ m, Tendsto (fun n => f m (x n)) atTop (𝓝 (b m))) ∧
      Tendsto a atTop (𝓝 A) ∧ Tendsto b atTop (𝓝 B) ∧ d = ‖A - B‖}
lemma gammaSpace_value {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    S_mo_443726.gamma ℝ (GammaSpace.{u} s) = 1+s := by
  change sSup (gGaps.{u} s) = 1+s
  have hbd : ∀ d ∈ gGaps.{u} s, d ≤ 1+s := by
    intro d hd
    obtain ⟨x, f, a, b, A, B, hx, hf, ha, hb, hA, hB, he⟩ := hd
    rw [he]
    exact gupper hs x f a b A B hx hf ha hb hA hB
  have he : 1+s = ‖-s - 1‖ := by
    rw [Real.norm_eq_abs, abs_of_nonpos (show -s - 1 ≤ 0 by linarith)]
    ring
  have hw : 1+s ∈ gGaps.{u} s :=
    ⟨gexample.{u} s, fun m => geval.{u} s (some m), fun _ => -s, fun _ => 1, -s, 1,
      gexample_ball.{u} hs hs', fun m => mem_closedBall_zero_iff.mpr (geval_le.{u} s (some m)),
      gexample_inner.{u} s, gexample_outer.{u} s, tendsto_const_nhds, tendsto_const_nhds, he⟩
  exact le_antisymm (csSup_le ⟨_, hw⟩ hbd) (le_csSup ⟨_, hbd⟩ hw)
lemma gammaSpace_nonreflexive {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ¬ Function.Surjective (fun x : GammaSpace.{u} s => NormedSpace.inclusionInDoubleDual ℝ (GammaSpace.{u} s) x) := by
  intro h
  obtain ⟨z, _, hz⟩ := gbidual (gexample.{u} s) (gexample_ball hs hs')
  obtain ⟨p, hp⟩ := h z
  have hp' (f : StrongDual ℝ (GammaSpace.{u} s)) : z f = f p := by rw [← hp]; rfl
  have hc : p.val.2 = -1 := tendsto_nhds_unique
    (by simpa only [hp', geval_none, gexample, gc_make_snd] using hz (geval s none))
    (show Tendsto (fun _ : ℕ => (-1 : ℝ)) (hyperfilter ℕ) (𝓝 (-1)) from tendsto_const_nhds)
  have hv (i : ℕ) : gc p.val i = 1 := tendsto_nhds_unique
    (by simpa only [hp', geval_some] using hz (geval s (some i)))
    ((gexample_outer.{u} s i).mono_left Nat.hyperfilter_le_atTop)
  have ht : Tendsto (gc p.val) atTop (𝓝 (s*p.val.2)) := p.property
  have hone : Tendsto (gc p.val) atTop (𝓝 1) := tendsto_const_nhds.congr (fun i => (hv i).symm)
  have he : s * p.val.2 = 1 := tendsto_nhds_unique ht hone
  rw [hc] at he
  nlinarith
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_443726.main := by
  constructor
  · intro h
    have hs : (0 : ℝ) ≤ 1/2 := by norm_num
    have hs' : (1/2 : ℝ) ≤ 1 := by norm_num
    have hh := h ℝ (GammaSpace (1/2)) (gammaSpace_nonreflexive hs hs')
    rw [gammaSpace_value hs hs'] at hh
    norm_num at hh
  · intro t ht
    have hs : 0 ≤ t-1 := sub_nonneg.mpr ht.1
    have hs' : t-1 ≤ 1 := by linarith [ht.2]
    refine ⟨ℝ, inferInstance, GammaSpace (t-1), inferInstance, inferInstance, inferInstance, ?_⟩
    rw [gammaSpace_value hs hs']
    ring