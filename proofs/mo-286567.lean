import OMAStatements.S_mo_286567
import Mathlib

namespace OMA.P_mo_286567

open OMA.S_mo_286567 MeasureTheory
open scoped ENNReal Pointwise

private lemma volume_linearIsometryEquiv {n : ℕ} (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) (E : Set (Eucl n)) :
    volume (O '' E) = volume E := by
  have h := O.measurePreserving.measure_preimage_emb O.toHomeomorph.measurableEmbedding (O '' E)
  rw [Set.preimage_image_eq E O.injective] at h
  exact h.symm

private lemma volume_add_right {n : ℕ} (v : Eucl n) (E : Set (Eucl n)) :
    volume ((fun y => y + v) '' E) = volume E := by
  have hmp := measurePreserving_add_right (volume : Measure (Eucl n)) v
  have h := hmp.measure_preimage_emb (Homeomorph.addRight v).measurableEmbedding ((fun y => y + v) '' E)
  rw [Set.preimage_image_eq E (add_left_injective v)] at h
  exact h.symm

private lemma volume_affineIsometryEquiv {n : ℕ} (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n) (E : Set (Eucl n)) :
    volume (g '' E) = volume E := by
  have h : g '' E = (fun y => y + g 0) '' (g.linearIsometryEquiv '' E) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨g.linearIsometryEquiv x, ⟨x, hx, rfl⟩, ?_⟩
      have := g.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at this
      exact this.symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      have := g.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at this
      exact this
  rw [h, volume_add_right, volume_linearIsometryEquiv]

private lemma volume_sim {n : ℕ} (c : ℝ) (hc : 0 < c) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n)
    (E : Set (Eucl n)) :
    volume (sim c O '' E) = ENNReal.ofReal (c ^ n) * volume E := by
  have himg : sim c O '' E = c • (O '' E) := by
    ext y
    simp [sim, Set.mem_smul_set, Set.mem_image]
  rw [himg, Measure.addHaar_smul, volume_linearIsometryEquiv]
  rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hc n)]

private noncomputable def scale {n : ℕ} (i : Fin n) : ℝ :=
  (2 : ℝ) ^ ((i : ℝ) / (n : ℝ))

private lemma scale_pos {n : ℕ} (i : Fin n) : 0 < scale i := by
  unfold scale
  positivity

private noncomputable def latVec {n : ℕ} (k : Fin n → ℤ) : Eucl n :=
  WithLp.toLp 2 (fun i => (k i : ℝ) * scale i)

private noncomputable def transIso {n : ℕ} (v : Eucl n) : Eucl n ≃ᵃⁱ[ℝ] Eucl n :=
  AffineIsometryEquiv.constVAdd ℝ (Eucl n) v

private lemma transIso_apply {n : ℕ} (v x : Eucl n) : transIso v x = v + x := rfl

private lemma transIso_zero {n : ℕ} : transIso (0 : Eucl n) = 1 := by
  ext x
  simp [transIso_apply]

private lemma transIso_add {n : ℕ} (u v : Eucl n) :
    transIso (u + v) = transIso u * transIso v := by
  ext x
  simp [transIso_apply, add_assoc]

private lemma transIso_neg {n : ℕ} (v : Eucl n) :
    transIso (-v) = (transIso v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← transIso_add, neg_add_cancel, transIso_zero]

private lemma latVec_zero {n : ℕ} : latVec (0 : Fin n → ℤ) = 0 := by
  ext i
  simp [latVec]

private lemma latVec_add {n : ℕ} (k₁ k₂ : Fin n → ℤ) :
    latVec (k₁ + k₂) = latVec k₁ + latVec k₂ := by
  ext i
  simp [latVec, add_mul]

private lemma latVec_neg {n : ℕ} (k : Fin n → ℤ) :
    latVec (-k) = -latVec k := by
  ext i
  simp [latVec]

private noncomputable def latGroup (n : ℕ) : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n) where
  carrier := {g | ∃ k : Fin n → ℤ, g = transIso (latVec k)}
  one_mem' := ⟨0, by rw [latVec_zero, transIso_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    exact ⟨k₁ + k₂, by rw [latVec_add, transIso_add]⟩
  inv_mem' := by
    rintro _ ⟨k, rfl⟩
    exact ⟨-k, by rw [latVec_neg, transIso_neg]⟩

private noncomputable def boxSet (n : ℕ) : Set (Eucl n) :=
  {x | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ scale i}

private noncomputable def boxCorner {n : ℕ} (b : Fin n → Bool) : Eucl n :=
  WithLp.toLp 2 (fun i => if b i then scale i else 0)

private lemma boxSet_isConvexPolytope (n : ℕ) : IsConvexPolytope (boxSet n) := by
  classical
  refine ⟨Finset.univ.image (boxCorner (n := n)), ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    let t : Fin n → ℝ := fun i => x i / scale i
    have ht0 : ∀ i, 0 ≤ t i := fun i => div_nonneg (hx i).1 (le_of_lt (scale_pos i))
    have ht1 : ∀ i, t i ≤ 1 := fun i => (div_le_one (scale_pos i)).mpr (hx i).2
    let w : (Fin n → Bool) → ℝ := fun b => ∏ i : Fin n, if b i then t i else 1 - t i
    have hw_nonneg : ∀ b, 0 ≤ w b := fun b =>
      Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [ht0 i, ht1 i]
    have hw_sum : ∑ b : Fin n → Bool, w b = 1 := by
      have h := Fintype.prod_sum (fun (i : Fin n) (c : Bool) => if c then t i else 1 - t i)
      rw [← h]
      apply Finset.prod_eq_one
      intro i _
      simp
    have hx_eq : x = ∑ b : Fin n → Bool, w b • boxCorner b := by
      ext j
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        boxCorner]
      let f : Fin n → Bool → ℝ := fun i c =>
        if i = j then (if c then t i * scale i else 0) else (if c then t i else 1 - t i)
      have hterm : ∀ b : Fin n → Bool,
          w b * (if b j then scale j else 0) = ∏ i : Fin n, f i (b i) := by
        intro b
        dsimp only [w, f]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have herase : ∏ i ∈ Finset.univ.erase j,
            (if i = j then (if b i then t i * scale i else 0)
              else (if b i then t i else 1 - t i)) =
            ∏ i ∈ Finset.univ.erase j, (if b i then t i else 1 - t i) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [if_neg (Finset.ne_of_mem_erase hi)]
        rw [herase, if_pos rfl]
        by_cases hbj : b j
        · simp [hbj]; ring
        · simp [hbj]
      simp_rw [hterm]
      rw [← Fintype.prod_sum f]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest : ∏ i ∈ Finset.univ.erase j, ∑ c : Bool, f i c = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        simp [f, Finset.ne_of_mem_erase hi]
      rw [hrest, mul_one]
      simp [f, t, div_mul_cancel₀ _ (ne_of_gt (scale_pos j))]
    rw [hx_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun b _ => hw_nonneg b) hw_sum fun b _ =>
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  · refine convexHull_min ?_ ?_
    · rintro _ h
      rw [Finset.mem_coe, Finset.mem_image] at h
      rcases h with ⟨b, _, rfl⟩
      intro i
      simp only [boxCorner, WithLp.ofLp_toLp]
      split_ifs
      · exact ⟨le_of_lt (scale_pos i), le_rfl⟩
      · exact ⟨le_rfl, le_of_lt (scale_pos i)⟩
    · intro x hx y hy a b ha hb hab i
      have hxi := hx i
      have hyi := hy i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · nlinarith
      · nlinarith

private lemma interior_boxSet (n : ℕ) :
    interior (boxSet n) = {x : Eucl n | ∀ i : Fin n, 0 < x i ∧ x i < scale i} := by
  let Uopen : Set (Eucl n) := {x : Eucl n | ∀ i : Fin n, 0 < x i ∧ x i < scale i}
  have hopen : IsOpen Uopen := by
    have : Uopen = ⋂ i : Fin n, {x : Eucl n | x i ∈ Set.Ioo 0 (scale i)} := by
      ext x; simp [Uopen]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hsub : Uopen ⊆ boxSet n := fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
  apply Set.Subset.antisymm
  · intro x hx i
    rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨r, hr, hball⟩
    let e : Eucl n := EuclideanSpace.single i 1
    have he_norm : ‖e‖ = 1 := by
      simp [e]
    have hplus : x + (r / 2) • e ∈ boxSet n := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith),
        he_norm, mul_one]
      linarith
    have hminus : x - (r / 2) • e ∈ boxSet n := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by linarith), he_norm, mul_one]
      linarith
    have h1 := (hminus i).1
    have h2 := (hplus i).2
    simp only [e, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · exact interior_maximal hsub hopen

private def shiftEquiv {n : ℕ} (hn : 1 ≤ n) : Fin n ≃ Fin n where
  toFun j := if h : j.1 = 0 then ⟨n - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
  invFun j := if h : j.1 + 1 = n then ⟨0, by omega⟩ else ⟨j.1 + 1, by omega⟩
  left_inv j := by
    ext
    dsimp only
    by_cases h0 : j.1 = 0
    · simp only [h0, ↓reduceDIte]
      have h1 : n - 1 + 1 = n := by omega
      simp [h1]
      omega
    · simp only [h0, ↓reduceDIte]
      have h1 : ¬ (j.1 - 1 + 1 = n) := by omega
      simp [h1]
      omega
  right_inv j := by
    ext
    dsimp only
    by_cases h1 : j.1 + 1 = n
    · simp only [h1, ↓reduceDIte]
      change (if h : (0 : ℕ) = 0 then n - 1 else 0 - 1) = j.1
      simp only [↓reduceDIte]
      omega
    · simp only [h1, ↓reduceDIte]
      change (if h : j.1 + 1 = 0 then n - 1 else j.1 + 1 - 1) = j.1
      simp

private noncomputable def shiftIso {n : ℕ} (hn : 1 ≤ n) : Eucl n ≃ₗᵢ[ℝ] Eucl n :=
  { toFun := fun x => WithLp.toLp 2 (fun i => x (shiftEquiv hn i))
    invFun := fun x => WithLp.toLp 2 (fun i => x ((shiftEquiv hn).symm i))
    map_add' := fun x y => by ext i; rfl
    map_smul' := fun c x => by ext i; rfl
    left_inv := fun x => by ext i; simp
    right_inv := fun x => by ext i; simp
    norm_map' := fun x => by
      dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      have h : ‖WithLp.toLp 2 (fun i => x (shiftEquiv hn i))‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp (shiftEquiv hn) (fun i => ‖x i‖ ^ 2)
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => x (shiftEquiv hn i))), norm_nonneg x] }

private lemma two_mem_ratios (n : ℕ) (hn : 3 ≤ n) : (2 : ℝ≥0∞) ∈ ratios n := by
  have hn1 : 1 ≤ n := by omega
  let c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  have hc_gt1 : 1 < c := by
    exact Real.one_lt_rpow (by norm_num) (by positivity)
  have hc_pos : 0 < c := by linarith
  refine ⟨latGroup n, boxSet n, c, shiftIso hn1, ?_, ?_, ?_, hc_gt1, ?_, ?_⟩
  · constructor
    · intro x R
      let M : ℤ := ⌈|R|⌉ + 1
      let S : Finset (Fin n → ℤ) :=
        Fintype.piFinset fun i : Fin n => Finset.Icc (-M) M
      refine (S.finite_toSet.image (fun k => transIso (latVec k))).subset ?_
      rintro g ⟨⟨k, rfl⟩, hdist⟩
      refine ⟨k, ?_, rfl⟩
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hnorm : ‖latVec k‖ ≤ R := by
        simpa [transIso_apply, dist_eq_norm] using hdist
      have hi_le : |(k i : ℝ) * scale i| ≤ R := by
        have hcoord : ‖(latVec k) i‖ ≤ ‖latVec k‖ := PiLp.norm_apply_le (latVec k) i
        simpa [latVec, Real.norm_eq_abs] using hcoord.trans hnorm
      have hs_ge1 : (1 : ℝ) ≤ scale i := by
        unfold scale
        exact Real.one_le_rpow (by norm_num) (by positivity)
      have hki_abs : |(k i : ℝ)| ≤ |R| := by
        have h1 : |(k i : ℝ)| * scale i ≤ R := by
          simpa [abs_mul, abs_of_pos (scale_pos i)] using hi_le
        have h2 : |(k i : ℝ)| ≤ |(k i : ℝ)| * scale i := le_mul_of_one_le_right (abs_nonneg _) hs_ge1
        exact (h2.trans h1).trans (le_abs_self R)
      have hM : |R| ≤ (M : ℝ) := by
        have := Int.le_ceil |R|
        push_cast [M]
        linarith
      have hle : |(k i : ℝ)| ≤ (M : ℝ) := hki_abs.trans hM
      rw [abs_le] at hle
      exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
    · refine ⟨boxSet n, ?_, ?_⟩
      · rcases boxSet_isConvexPolytope n with ⟨S, hS⟩
        rw [hS]
        exact S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
      · intro x
        let k : Fin n → ℤ := fun i => -⌊x i / scale i⌋
        refine ⟨transIso (latVec k), ⟨k, rfl⟩, ?_⟩
        intro i
        have hfl := Int.floor_le (x i / scale i)
        have hlt := Int.lt_floor_add_one (x i / scale i)
        have hs := scale_pos i
        have h1 : (⌊x i / scale i⌋ : ℝ) * scale i ≤ x i := (le_div_iff₀ hs).mp hfl
        have h2 : x i < ((⌊x i / scale i⌋ : ℝ) + 1) * scale i := (div_lt_iff₀ hs).mp hlt
        simp only [transIso_apply, latVec, k, WithLp.ofLp_add, Pi.add_apply,
          Int.cast_neg, neg_mul]
        exact ⟨by linarith, by linarith⟩
  · rintro _ ⟨k, rfl⟩
    have hlin : ((transIso (latVec k)).linear : Eucl n →ₗ[ℝ] Eucl n) = LinearMap.id := rfl
    rw [hlin, LinearMap.det_id]
    norm_num
  · refine ⟨boxSet_isConvexPolytope n, ?_, ?_, ?_⟩
    · rw [interior_boxSet]
      refine ⟨WithLp.toLp 2 (fun i => scale i / 2), fun i => ?_⟩
      have hs := scale_pos i
      exact ⟨by linarith, by linarith⟩
    · apply Set.eq_univ_of_forall
      intro x
      rw [Set.mem_iUnion₂]
      let k : Fin n → ℤ := fun i => ⌊x i / scale i⌋
      refine ⟨transIso (latVec k), ⟨k, rfl⟩, x - latVec k, ?_, ?_⟩
      · intro i
        have hfl := Int.floor_le (x i / scale i)
        have hlt := Int.lt_floor_add_one (x i / scale i)
        have hs := scale_pos i
        have h1 : (⌊x i / scale i⌋ : ℝ) * scale i ≤ x i := (le_div_iff₀ hs).mp hfl
        have h2 : x i < ((⌊x i / scale i⌋ : ℝ) + 1) * scale i := (div_lt_iff₀ hs).mp hlt
        simp only [latVec, k, WithLp.ofLp_sub, Pi.sub_apply]
        exact ⟨by linarith, by linarith⟩
      · simp [transIso_apply]
    · rintro _ ⟨k, rfl⟩ hne
      rw [Set.disjoint_left]
      rintro y ⟨x, hx, rfl⟩ hy
      rw [interior_boxSet] at hx hy
      have hk0 : ∃ i : Fin n, k i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        have : k = 0 := funext hall
        rw [this, latVec_zero, transIso_zero]
      rcases hk0 with ⟨i, hi⟩
      have hxi := hx i
      have hyi := hy i
      simp only [transIso_apply, latVec, WithLp.ofLp_add, Pi.add_apply] at hyi
      have hs := scale_pos i
      have hlt : -scale i < (k i : ℝ) * scale i ∧ (k i : ℝ) * scale i < scale i :=
        ⟨by linarith, by linarith⟩
      have h1 : (-1 : ℝ) < (k i : ℝ) := by nlinarith
      have h2 : (k i : ℝ) < (1 : ℝ) := by nlinarith
      have hk1 : (-1 : ℤ) < k i := by exact_mod_cast h1
      have hk2 : k i < (1 : ℤ) := by exact_mod_cast h2
      omega
  · rintro _ ⟨k, rfl⟩
    let k' : Fin n → ℤ := fun j => if j.1 = 0 then 2 * k (shiftEquiv hn1 j) else k (shiftEquiv hn1 j)
    refine ⟨transIso (latVec k'), ⟨k', rfl⟩, fun x => ?_⟩
    have hlin : sim c (shiftIso hn1) (latVec k + x) =
        sim c (shiftIso hn1) (latVec k) + sim c (shiftIso hn1) x := by
      simp [sim, map_add, smul_add]
    rw [transIso_apply, transIso_apply, hlin]
    congr 1
    ext j
    simp only [sim, shiftIso, latVec, k', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
      have hsh : (shiftEquiv hn1 j).1 = n - 1 := by
        simp [shiftEquiv, hj]
      have hsc_j : scale j = 1 := by
        simp [scale, hj]
      have hsc_prod : c * scale (shiftEquiv hn1 j) = 2 := by
        dsimp only [c, scale]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsh]
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn1]
        rw [hcast]
        have h1 : (1 : ℝ) / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) = 1 := by
          field_simp; ring
        rw [h1, Real.rpow_one]
      rw [hsc_j, mul_one]
      calc
        c * ((k (shiftEquiv hn1 j) : ℝ) * scale (shiftEquiv hn1 j))
          = (k (shiftEquiv hn1 j) : ℝ) * (c * scale (shiftEquiv hn1 j)) := by ring
        _ = 2 * (k (shiftEquiv hn1 j) : ℝ) := by rw [hsc_prod]; ring
    · simp only [hj, ↓reduceIte]
      have hsh : (shiftEquiv hn1 j).1 = j.1 - 1 := by
        simp [shiftEquiv, hj]
      have hsc_prod : c * scale (shiftEquiv hn1 j) = scale j := by
        dsimp only [c, scale]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsh]
        have hj1 : 1 ≤ j.1 := by omega
        have hcast : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by simp [Nat.cast_sub hj1]
        rw [hcast]
        congr 1
        field_simp
        ring
      calc
        c * ((k (shiftEquiv hn1 j) : ℝ) * scale (shiftEquiv hn1 j))
          = (k (shiftEquiv hn1 j) : ℝ) * (c * scale (shiftEquiv hn1 j)) := by ring
        _ = (k (shiftEquiv hn1 j) : ℝ) * scale j := by rw [hsc_prod]
  · rw [volume_sim c hc_pos (shiftIso hn1) (boxSet n)]
    have hvol_pos : volume (boxSet n) ≠ 0 := by
      have hne : (interior (boxSet n)).Nonempty := by
        rw [interior_boxSet]
        exact ⟨WithLp.toLp 2 (fun i => scale i / 2), fun i => by
          have hs := scale_pos i; exact ⟨by linarith, by linarith⟩⟩
      exact ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume hne)
        (measure_mono interior_subset))
    have hvol_top : volume (boxSet n) ≠ ⊤ := by
      rcases boxSet_isConvexPolytope n with ⟨S, hS⟩
      rw [hS]
      exact ne_of_lt (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top
    rw [ENNReal.mul_div_cancel_right hvol_pos hvol_top]
    have hcn : c ^ n = 2 := by
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have : (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 := by
        have : (n : ℝ) ≠ 0 := by positivity
        field_simp
      rw [this, Real.rpow_one]
    rw [hcn, ENNReal.ofReal_ofNat]

private lemma countable_of_isDiscrete {n : ℕ} {G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)}
    (hD : IsDiscrete G) : Countable G := by
  have hcov : (G : Set (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) =
      ⋃ m : ℕ, {g : Eucl n ≃ᵃⁱ[ℝ] Eucl n | g ∈ G ∧ dist (g 0) 0 ≤ (m : ℝ)} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hg
      rcases exists_nat_ge (dist (g 0) 0) with ⟨m, hm⟩
      exact ⟨m, hg, hm⟩
    · rintro ⟨m, hg, _⟩
      exact hg
  have hcount : (G : Set (Eucl n ≃ᵃⁱ[ℝ] Eucl n)).Countable := by
    rw [hcov]
    exact Set.countable_iUnion fun m => (hD 0 m).countable
  exact hcount.to_subtype

private lemma lower_bound (n : ℕ) (hn : 3 ≤ n) : ∀ r ∈ ratios n, (2 : ℝ≥0∞) ≤ r := by
  rintro r ⟨G, U, c, O, ⟨hDisc, _⟩, _, ⟨⟨S, hU⟩, hIntNe, hCov, hDisj⟩, hc1, hConj, rfl⟩
  have hc_pos : 0 < c := by linarith
  have hU_conv : Convex ℝ U := hU ▸ convex_convexHull ℝ (S : Set (Eucl n))
  have hU_comp : IsCompact U := hU ▸ S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  let V : Set (Eucl n) := interior U
  let A : Eucl n → Eucl n := sim c O
  let Ainv : Eucl n → Eucl n := fun y => c⁻¹ • O.symm y
  have hA_Ainv : ∀ y, A (Ainv y) = y := fun y => by
    simp [A, Ainv, sim, smul_smul, mul_inv_cancel₀ (ne_of_gt hc_pos)]
  have hAinv_A : ∀ x, Ainv (A x) = x := fun x => by
    simp [A, Ainv, sim, smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos)]
  let Ahomeo : Eucl n ≃ₜ Eucl n :=
    { toFun := A
      invFun := Ainv
      left_inv := hAinv_A
      right_inv := hA_Ainv
      continuous_toFun := O.continuous.const_smul c
      continuous_invFun := O.symm.continuous.const_smul c⁻¹ }
  let W : Set (Eucl n) := A '' V
  have hW_eq : W = interior (A '' U) := Ahomeo.image_interior U
  have hW_open : IsOpen W := hW_eq ▸ isOpen_interior
  have hV_open : IsOpen V := isOpen_interior
  have hU_diff : volume (U \ V) = 0 := by
    have hsub : U \ V ⊆ frontier U := by
      intro x ⟨hxU, hxV⟩
      exact ⟨subset_closure hxU, hxV⟩
    exact measure_mono_null hsub (hU_conv.addHaar_frontier (μ := volume))
  have hV_vol : volume V = volume U := by
    have hunion : U = V ∪ (U \ V) := (Set.union_sdiff_cancel interior_subset).symm
    have hdisj : Disjoint V (U \ V) := disjoint_sdiff_self_right
    calc
      volume V = volume V + volume (U \ V) := by rw [hU_diff, add_zero]
      _ = volume (V ∪ (U \ V)) := (measure_union hdisj (hU_comp.isClosed.measurableSet.diff isOpen_interior.measurableSet)).symm
      _ = volume U := by rw [← hunion]
  have hV_pos : 0 < volume V := hV_open.measure_pos volume hIntNe
  have hV_top : volume V ≠ ⊤ := hV_vol ▸ ne_of_lt hU_comp.measure_lt_top
  have hW_vol : volume W = ENNReal.ofReal (c ^ n) * volume V := by
    rw [volume_sim c hc_pos O V]
  have hAU_diff : volume ((A '' U) \ W) = 0 := by
    have hAU_eq : (A '' U) \ W = A '' (U \ V) := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_image, W]
      constructor
      · rintro ⟨⟨x, hxU, rfl⟩, hnW⟩
        exact ⟨x, ⟨hxU, fun hxV => hnW ⟨x, hxV, rfl⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hxU, hxV⟩, rfl⟩
        refine ⟨⟨x, hxU, rfl⟩, fun ⟨x', hx'V, hxx'⟩ => hxV ?_⟩
        have h := congrArg Ainv hxx'
        simp only [hAinv_A] at h
        exact h ▸ hx'V
    rw [hAU_eq, volume_sim c hc_pos O (U \ V), hU_diff, mul_zero]
  have hW_top : volume W ≠ ⊤ := by
    rw [hW_vol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_top
  let H : Subgroup G :=
    { carrier := {h : G | ∃ g : G, ∀ x : Eucl n, A (g.1 x) = h.1 (A x)}
      one_mem' := ⟨1, fun x => rfl⟩
      mul_mem' := by
        rintro h₁ h₂ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
        refine ⟨g₁ * g₂, fun x => ?_⟩
        change A (g₁.1 (g₂.1 x)) = h₁.1 (h₂.1 (A x))
        rw [hg₁, hg₂]
      inv_mem' := by
        rintro h ⟨g, hg⟩
        refine ⟨g⁻¹, fun x => ?_⟩
        have h1 : h.1 (A (g⁻¹.1 x)) = A (g.1 (g⁻¹.1 x)) := (hg (g⁻¹.1 x)).symm
        have h2 : g.1 (g⁻¹.1 x) = x := by
          change (g * g⁻¹).1 x = x; simp
        rw [h2] at h1
        have h3 := congrArg h⁻¹.1 h1
        have h4 : h⁻¹.1 (h.1 (A (g⁻¹.1 x))) = A (g⁻¹.1 x) := by
          change (h⁻¹ * h).1 (A (g⁻¹.1 x)) = A (g⁻¹.1 x); simp
        rw [h4] at h3
        exact h3 }
  have : Countable G := countable_of_isDiscrete hDisc
  have : Countable H := Subtype.countable
  have hG_disj : Pairwise (fun g₁ g₂ : G => Disjoint (g₁.1 '' V) (g₂.1 '' V)) := by
    intro g₁ g₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hg_ne : (g₂⁻¹ * g₁).1 ≠ 1 := by
      intro h1
      apply hne
      have : g₂⁻¹ * g₁ = 1 := Subtype.ext h1
      exact (inv_mul_eq_one.mp this).symm
    have hdisj' := hDisj (g₂⁻¹ * g₁).1 (g₂⁻¹ * g₁).2 hg_ne
    refine Set.disjoint_left.mp hdisj' ⟨x₁, hx₁, ?_⟩ hx₂
    change g₂⁻¹.1 (g₁.1 x₁) = x₂
    rw [← hEq]
    change (g₂⁻¹ * g₂).1 x₂ = x₂
    simp
  have hH_disj : Pairwise (fun h₁ h₂ : H => Disjoint (h₁.1.1 '' W) (h₂.1.1 '' W)) := by
    intro h₁ h₂ hne
    rcases h₁.2 with ⟨g₁, hg₁⟩
    rcases h₂.2 with ⟨g₂, hg₂⟩
    have hg_ne : g₁ ≠ g₂ := by
      intro heq
      subst heq
      apply hne
      apply Subtype.ext
      apply Subtype.ext
      ext y
      have hy := hA_Ainv y
      rw [← hy, ← hg₁, ← hg₂]
    rw [Set.disjoint_left]
    rintro y ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩ ⟨_, ⟨x₂, hx₂, rfl⟩, hEq⟩
    rw [← hg₁, ← hg₂] at hEq
    have hxEq : g₁.1 x₁ = g₂.1 x₂ := by
      have := congrArg Ainv hEq
      simpa [hAinv_A] using this.symm
    exact Set.disjoint_left.mp (hG_disj hg_ne) ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hxEq.symm⟩
  have hG_ae : volume ((⋃ g : G, g.1 '' V)ᶜ) = 0 := by
    have hsub : (⋃ g : G, g.1 '' V)ᶜ ⊆ ⋃ g : G, g.1 '' (U \ V) := by
      intro y hy
      have hyU : y ∈ ⋃ g ∈ G, g '' U := hCov.symm ▸ Set.mem_univ y
      rw [Set.mem_iUnion₂] at hyU
      rcases hyU with ⟨g, hg, x, hxU, rfl⟩
      rw [Set.mem_iUnion]
      refine ⟨⟨g, hg⟩, x, ⟨hxU, ?_⟩, rfl⟩
      intro hxV
      exact hy (Set.mem_iUnion.mpr ⟨⟨g, hg⟩, x, hxV, rfl⟩)
    refine measure_mono_null hsub ?_
    rw [measure_iUnion_null_iff]
    intro g
    rw [volume_affineIsometryEquiv, hU_diff]
  have hH_ae : volume ((⋃ h : H, (h⁻¹).1.1 '' W)ᶜ) = 0 := by
    have hsub : (⋃ h : H, (h⁻¹).1.1 '' W)ᶜ ⊆ ⋃ h : H, (h⁻¹).1.1 '' ((A '' U) \ W) := by
      intro y hy
      have hyU : Ainv y ∈ ⋃ g ∈ G, g '' U := hCov.symm ▸ Set.mem_univ (Ainv y)
      rw [Set.mem_iUnion₂] at hyU
      rcases hyU with ⟨g, hg, x, hxU, hgx⟩
      rcases hConj g hg with ⟨h0, hh0, hEq⟩
      let hElem : H := ⟨⟨h0, hh0⟩, ⟨⟨g, hg⟩, hEq⟩⟩
      let hInv : H := hElem⁻¹
      have hy_eq : y = (hInv⁻¹).1.1 (A x) := by
        change y = h0 (A x)
        have hAA : sim c O (Ainv y) = y := hA_Ainv y
        rw [← hEq, hgx, hAA]
      rw [Set.mem_iUnion]
      refine ⟨hInv, A x, ⟨⟨x, hxU, rfl⟩, ?_⟩, hy_eq.symm⟩
      intro hxW
      exact hy (Set.mem_iUnion.mpr ⟨hInv, A x, hxW, hy_eq.symm⟩)
    refine measure_mono_null hsub ?_
    rw [measure_iUnion_null_iff]
    intro h
    rw [volume_affineIsometryEquiv, hAU_diff]
  have hIsoOpenMeas : ∀ (f : Eucl n ≃ᵃⁱ[ℝ] Eucl n) (E : Set (Eucl n)),
      IsOpen E → MeasurableSet (f '' E) := by
    intro f E hE
    have heq : f '' E = f.symm ⁻¹' E := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨f.symm y, hy, f.apply_symm_apply y⟩
    rw [heq]
    exact (hE.preimage f.symm.continuous).measurableSet
  have hInterFull : ∀ (S T : Set (Eucl n)), MeasurableSet S → MeasurableSet T →
      volume Tᶜ = 0 → volume (S ∩ T) = volume S := by
    intro S T hS hT hTc
    have hunion : S = (S ∩ T) ∪ (S \ T) := (Set.inter_union_sdiff S T).symm
    have hdisj : Disjoint (S ∩ T) (S \ T) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hdiff0 : volume (S \ T) = 0 :=
      measure_mono_null (fun x hx => hx.2) hTc
    calc
      volume (S ∩ T) = volume (S ∩ T) + volume (S \ T) := by rw [hdiff0, add_zero]
      _ = volume ((S ∩ T) ∪ (S \ T)) := (measure_union hdisj (hS.diff hT)).symm
      _ = volume S := by rw [← hunion]
  have horbit : ∀ g : G, ∑' h : H, volume (W ∩ (h.1 * g).1 '' V) = volume V := by
    intro g
    have hterm : ∀ h : H, volume (W ∩ (h.1 * g).1 '' V) = volume ((h⁻¹).1.1 '' W ∩ g.1 '' V) := by
      intro h
      rw [← volume_affineIsometryEquiv (h⁻¹).1.1 (W ∩ (h.1 * g).1 '' V)]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨z, ⟨hzW, x, hxV, hzx⟩, rfl⟩
        refine ⟨⟨z, hzW, rfl⟩, x, hxV, ?_⟩
        change g.1 x = (h⁻¹).1.1 z
        rw [← hzx]
        change g.1 x = (h.1⁻¹ * (h.1 * g)).1 x
        simp
      · rintro ⟨⟨z, hzW, rfl⟩, x, hxV, hEq⟩
        refine ⟨z, ⟨hzW, x, hxV, ?_⟩, rfl⟩
        change (h.1 * g).1 x = z
        have hmul : h.1.1 (g.1 x) = h.1.1 ((h⁻¹).1.1 z) := congrArg h.1.1 hEq
        have hcancel : h.1.1 ((h⁻¹).1.1 z) = z := by
          change (h.1 * h.1⁻¹).1 z = z; simp
        rw [hcancel] at hmul
        exact hmul
    simp_rw [hterm]
    have hdisj_inter : Pairwise (fun h₁ h₂ : H =>
        Disjoint ((h₁⁻¹).1.1 '' W ∩ g.1 '' V) ((h₂⁻¹).1.1 '' W ∩ g.1 '' V)) := by
      intro h₁ h₂ hne
      have hne' : h₁⁻¹ ≠ h₂⁻¹ := by intro h; exact hne (inv_injective h)
      exact (hH_disj hne').mono Set.inter_subset_left Set.inter_subset_left
    have hmeas : ∀ h : H, MeasurableSet ((h⁻¹).1.1 '' W ∩ g.1 '' V) := fun h =>
      (hIsoOpenMeas _ W hW_open).inter (hIsoOpenMeas _ V hV_open)
    rw [← measure_iUnion hdisj_inter hmeas, ← Set.iUnion_inter]
    rw [Set.inter_comm, hInterFull (g.1 '' V) (⋃ h : H, (h⁻¹).1.1 '' W)
      (hIsoOpenMeas _ V hV_open)
      (MeasurableSet.iUnion fun h => hIsoOpenMeas _ W hW_open) hH_ae]
    exact volume_affineIsometryEquiv g.1 V
  let setoid : Setoid G :=
    { r := fun g₁ g₂ => ∃ h : H, h.1 * g₁ = g₂
      iseqv :=
        { refl := fun g => ⟨1, one_mul g⟩
          symm := by rintro g₁ g₂ ⟨h, rfl⟩; exact ⟨h⁻¹, by simp⟩
          trans := by rintro g₁ g₂ g₃ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩; exact ⟨h₂ * h₁, by simp [mul_assoc]⟩ } }
  let Q := Quotient setoid
  let e : Q × H ≃ G :=
    { toFun := fun ⟨q, h⟩ => h.1 * Quotient.out q
      invFun := fun g =>
        ⟨Quotient.mk setoid g,
          ⟨g * (Quotient.out (Quotient.mk setoid g))⁻¹, by
            have hrel : setoid.r (Quotient.out (Quotient.mk setoid g)) g :=
              Quotient.exact (Quotient.out_eq (Quotient.mk setoid g))
            rcases hrel with ⟨h, hh⟩
            have hEq : g * (Quotient.out (Quotient.mk setoid g))⁻¹ = h.1 :=
              calc
                g * (Quotient.out (Quotient.mk setoid g))⁻¹
                  = (h.1 * Quotient.out (Quotient.mk setoid g)) *
                      (Quotient.out (Quotient.mk setoid g))⁻¹ := by rw [hh]
                _ = h.1 := mul_inv_cancel_right _ _
            rw [hEq]; exact h.2⟩⟩
      left_inv := by
        rintro ⟨q, h⟩
        have hmk : Quotient.mk setoid (h.1 * Quotient.out q) = q := by
          have hrel : setoid.r (Quotient.out q) (h.1 * Quotient.out q) := ⟨h, rfl⟩
          rw [← Quotient.sound hrel, Quotient.out_eq]
        refine Prod.ext hmk ?_
        apply Subtype.ext
        simp [hmk]
      right_inv := fun g => by simp }
  have hW_tsum : volume W = ∑' q : Q, volume V := by
    have hdisj_W : Pairwise (fun g₁ g₂ : G => Disjoint (W ∩ g₁.1 '' V) (W ∩ g₂.1 '' V)) :=
      fun g₁ g₂ hne => (hG_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    have hmeas_W : ∀ g : G, MeasurableSet (W ∩ g.1 '' V) := fun g =>
      hW_open.measurableSet.inter (hIsoOpenMeas _ V hV_open)
    have h1 : volume W = ∑' g : G, volume (W ∩ g.1 '' V) := by
      rw [← measure_iUnion hdisj_W hmeas_W, ← Set.inter_iUnion]
      exact (hInterFull W (⋃ g : G, g.1 '' V) hW_open.measurableSet
        (MeasurableSet.iUnion fun g => hIsoOpenMeas _ V hV_open) hG_ae).symm
    rw [h1, ← e.tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun q => ?_
    exact horbit (Quotient.out q)
  have hQ_fin : Finite Q := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have htop : (∑' _ : Q, volume V) = ⊤ := by
      by_contra hne
      have hpos_toReal : 0 < (volume V).toReal := ENNReal.toReal_pos (ne_of_gt hV_pos) hV_top
      let a : ℝ := (∑' _ : Q, volume V).toReal + 1
      rcases exists_nat_gt (a / (volume V).toReal) with ⟨m, hm⟩
      let f : ℕ ↪ Q := Infinite.natEmbedding Q
      let s : Finset Q := (Finset.range m).map f
      have hs_card : s.card = m := by simp [s]
      have hle1 : (m : ℝ≥0∞) * volume V ≤ ∑' _ : Q, volume V := by
        calc
          (m : ℝ≥0∞) * volume V = ∑ _ ∈ s, volume V := by rw [Finset.sum_const, hs_card, nsmul_eq_mul]
          _ ≤ ∑' _ : Q, volume V := ENNReal.sum_le_tsum s
      have hle_real : (m : ℝ) * (volume V).toReal ≤ (∑' _ : Q, volume V).toReal := by
        have h := ENNReal.toReal_mono hne hle1
        simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
      have hgt : a < (m : ℝ) * (volume V).toReal := (div_lt_iff₀ hpos_toReal).mp hm
      linarith
    exact hW_top (hW_tsum.trans htop)
  have : Fintype Q := Fintype.ofFinite Q
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hW_tsum
  have hEq : ENNReal.ofReal (c ^ n) * volume V = (Fintype.card Q : ℝ≥0∞) * volume V :=
    hW_vol.symm.trans hW_tsum
  have hcn_eq : ENNReal.ofReal (c ^ n) = (Fintype.card Q : ℝ≥0∞) := by
    have hdiv := congrArg (· / volume V) hEq
    simpa [ENNReal.mul_div_cancel_right (ne_of_gt hV_pos) hV_top] using hdiv
  have h1_lt_cn : (1 : ℝ) < c ^ n := one_lt_pow₀ hc1 (by omega)
  have h1_lt_card : (1 : ℝ≥0∞) < (Fintype.card Q : ℝ≥0∞) := by
    rw [← hcn_eq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr h1_lt_cn
  have hcard_ge2 : 2 ≤ Fintype.card Q := by
    have : 1 < Fintype.card Q := by exact_mod_cast h1_lt_card
    omega
  rw [volume_sim c hc_pos O U, ENNReal.mul_div_cancel_right (hV_vol ▸ ne_of_gt hV_pos) (hV_vol ▸ hV_top),
    hcn_eq]
  exact_mod_cast hcard_ge2

lemma main_proof : type_of% @OMA.S_mo_286567.main := by
  intro n hn
  exact ⟨two_mem_ratios n hn, lower_bound n hn⟩

end OMA.P_mo_286567

theorem OMA.solution : type_of% @OMA.S_mo_286567.main := OMA.P_mo_286567.main_proof
