import OMAStatements.S_mo_423475
import Mathlib

namespace OMA.S_mo_423475

open scoped Manifold ContDiff Topology

section Pigeonhole

private noncomputable def linOfMat {n : ℕ} (a : Fin 2 → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun j => ∑ i : Fin n, a j i * v i
      map_add' := fun v w => by
        ext j
        simp only [WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext j
        simp only [WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }

private lemma linOfMat_apply {n : ℕ} (a : Fin 2 → Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n))
    (j : Fin 2) : linOfMat a v j = ∑ i : Fin n, a j i * v i := rfl

private lemma norm_linOfMat_le {n : ℕ} (a : Fin 2 → Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ j i, |a j i| ≤ δ) :
    ‖linOfMat a‖ ≤ 2 * (n : ℝ) * δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hcoord : ∀ j : Fin 2, |linOfMat a v j| ≤ (n : ℝ) * δ * ‖v‖ := by
    intro j
    rw [linOfMat_apply]
    calc |∑ i : Fin n, a j i * v i|
        ≤ ∑ i : Fin n, |a j i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, δ * ‖v‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (ha j i) (PiLp.norm_apply_le v i) (abs_nonneg _) hδ
      _ = (n : ℝ) * δ * ‖v‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hsq : ‖linOfMat a v‖ ^ 2 ≤ (2 * (n : ℝ) * δ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h0 : ‖linOfMat a v 0‖ ^ 2 ≤ ((n : ℝ) * δ * ‖v‖) ^ 2 := by
      rw [Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (linOfMat a v 0), hcoord 0]) (hcoord 0)
    have h1 : ‖linOfMat a v 1‖ ^ 2 ≤ ((n : ℝ) * δ * ‖v‖) ^ 2 := by
      rw [Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (linOfMat a v 1), hcoord 1]) (hcoord 1)
    rw [Fin.sum_univ_two]
    nlinarith [sq_nonneg ((n : ℝ) * δ * ‖v‖)]
  have hnonneg : 0 ≤ 2 * (n : ℝ) * δ * ‖v‖ := by positivity
  nlinarith [norm_nonneg (linOfMat a v)]

private lemma entry_le_norm_linOfMat_sub {n : ℕ} (a b : Fin 2 → Fin n → ℝ) (j : Fin 2) (i : Fin n) :
    |a j i - b j i| ≤ ‖linOfMat a - linOfMat b‖ := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = 1 := by
    simp [e, EuclideanSpace.norm_single]
  have hval : (linOfMat a - linOfMat b) e j = a j i - b j i := by
    simp only [ContinuousLinearMap.sub_apply, PiLp.sub_apply, linOfMat_apply]
    have hsum : ∀ (c : Fin 2 → Fin n → ℝ), ∑ k : Fin n, c j k * e k = c j i := by
      intro c
      rw [Finset.sum_eq_single i]
      · simp [e, EuclideanSpace.single_apply]
      · intro k _ hki
        simp [e, EuclideanSpace.single_apply, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum a, hsum b]
  calc |a j i - b j i|
      = ‖(linOfMat a - linOfMat b) e j‖ := by rw [← hval, Real.norm_eq_abs]
    _ ≤ ‖(linOfMat a - linOfMat b) e‖ := PiLp.norm_apply_le _ j
    _ ≤ ‖linOfMat a - linOfMat b‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
    _ = ‖linOfMat a - linOfMat b‖ := by rw [he, mul_one]

private lemma exists_clm_not_in_image {n : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r)
    (g : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ‖g x - g y‖ ≤ C * ‖x - y‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ‖L‖ < ε ∧ ∀ x ∈ Metric.closedBall c r, g x ≠ L := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (8 * C * (n : ℝ) ^ 2 * r / ε)
  let K : ℕ := max K₀ 1
  have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hKgt : 8 * C * (n : ℝ) ^ 2 * r / ε < (K : ℝ) :=
    lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_left K₀ 1)
  let M : ℕ := K + 2
  let N : ℕ := K * M + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let s : ℝ := ε / (4 * (n : ℝ) * (M : ℝ))
  have hs_pos : 0 < s := by positivity
  let gridPt : (Fin 2 → Fin n → Fin M) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun a => linOfMat fun j i => ((a j i : ℕ) : ℝ) * s
  have hgrid_norm : ∀ a, ‖gridPt a‖ < ε := by
    intro a
    have hle := norm_linOfMat_le (fun j i => ((a j i : ℕ) : ℝ) * s) (by positivity : 0 ≤ (M : ℝ) * s)
      (fun j i => by
        rw [abs_of_nonneg (by positivity)]
        have hlt : ((a j i : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (a j i).isLt.le
        exact mul_le_mul_of_nonneg_right hlt hs_pos.le)
    have hval : 2 * (n : ℝ) * ((M : ℝ) * s) = ε / 2 := by
      dsimp only [s]
      field_simp [hn_pos.ne', hMpos.ne']
      ring
    linarith
  have hgrid_sep : ∀ a b, a ≠ b → s ≤ ‖gridPt a - gridPt b‖ := by
    intro a b hab
    have hex : ∃ j i, a j i ≠ b j i := by
      by_contra h
      push Not at h
      exact hab (funext fun j => funext fun i => h j i)
    obtain ⟨j, i, hji⟩ := hex
    have h1 := entry_le_norm_linOfMat_sub
      (fun j i => ((a j i : ℕ) : ℝ) * s) (fun j i => ((b j i : ℕ) : ℝ) * s) j i
    have hdiff : (1 : ℝ) ≤ |((a j i : ℕ) : ℝ) - ((b j i : ℕ) : ℝ)| := by
      have hne : (a j i : ℕ) ≠ (b j i : ℕ) := fun h => hji (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((a j i : ℕ) : ℝ) + 1 ≤ ((b j i : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : ((b j i : ℕ) : ℝ) + 1 ≤ ((a j i : ℕ) : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hmul : s ≤ |((a j i : ℕ) : ℝ) * s - ((b j i : ℕ) : ℝ) * s| := by
      rw [← sub_mul, abs_mul, abs_of_pos hs_pos]
      nlinarith
    exact hmul.trans h1
  by_contra hall
  push Not at hall
  have hhit : ∀ a : Fin 2 → Fin n → Fin M, ∃ x ∈ Metric.closedBall c r, g x = gridPt a :=
    fun a => hall (gridPt a) (hgrid_norm a)
  choose x hx_mem hxg using hhit
  let box : EuclideanSpace ℝ (Fin n) → (Fin n → Fin N) := fun v i =>
    ⟨min (N - 1) ⌊(v i - (c i - r)) / (2 * r / (N : ℝ))⌋₊, by
      have : min (N - 1) ⌊(v i - (c i - r)) / (2 * r / (N : ℝ))⌋₊ ≤ N - 1 := min_le_left _ _
      omega⟩
  have hbox_close : ∀ u ∈ Metric.closedBall c r, ∀ v ∈ Metric.closedBall c r,
      box u = box v → ‖u - v‖ ≤ (n : ℝ) * (2 * r / (N : ℝ)) := by
    intro u hu v hv hbv
    have hstep_pos : 0 < 2 * r / (N : ℝ) := by positivity
    have hcoord : ∀ i : Fin n, |u i - v i| ≤ 2 * r / (N : ℝ) := by
      intro i
      have hu_bd : |u i - c i| ≤ r := by
        have h1 : ‖(u - c) i‖ ≤ ‖u - c‖ := PiLp.norm_apply_le (u - c) i
        have h2 : ‖u - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        simpa [Real.norm_eq_abs] using h1.trans h2
      have hv_bd : |v i - c i| ≤ r := by
        have h1 : ‖(v - c) i‖ ≤ ‖v - c‖ := PiLp.norm_apply_le (v - c) i
        have h2 : ‖v - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
        simpa [Real.norm_eq_abs] using h1.trans h2
      set tu := (u i - (c i - r)) / (2 * r / (N : ℝ))
      set tv := (v i - (c i - r)) / (2 * r / (N : ℝ))
      have htu0 : 0 ≤ tu := div_nonneg (by linarith [(abs_le.mp hu_bd).1]) hstep_pos.le
      have htv0 : 0 ≤ tv := div_nonneg (by linarith [(abs_le.mp hv_bd).1]) hstep_pos.le
      have htuN : tu ≤ (N : ℝ) := by
        rw [div_le_iff₀ hstep_pos]
        have h1 : u i - (c i - r) ≤ 2 * r := by linarith [(abs_le.mp hu_bd).2]
        have h2 : (N : ℝ) * (2 * r / (N : ℝ)) = 2 * r := by field_simp [hNpos.ne']
        linarith
      have htvN : tv ≤ (N : ℝ) := by
        rw [div_le_iff₀ hstep_pos]
        have h1 : v i - (c i - r) ≤ 2 * r := by linarith [(abs_le.mp hv_bd).2]
        have h2 : (N : ℝ) * (2 * r / (N : ℝ)) = 2 * r := by field_simp [hNpos.ne']
        linarith
      have hmin_eq : min (N - 1) ⌊tu⌋₊ = min (N - 1) ⌊tv⌋₊ :=
        congrArg Fin.val (congrFun hbv i)
      have htu_fl : ∀ (t : ℝ), 0 ≤ t → t ≤ (N : ℝ) →
          ((min (N - 1) ⌊t⌋₊ : ℕ) : ℝ) ≤ t ∧ t ≤ ((min (N - 1) ⌊t⌋₊ : ℕ) : ℝ) + 1 := by
        intro t ht0 htN
        by_cases hlt : ⌊t⌋₊ ≤ N - 1
        · rw [min_eq_right hlt]
          exact ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
        · rw [min_eq_left (by omega)]
          have hge : N ≤ ⌊t⌋₊ := by omega
          have htge : (N : ℝ) ≤ t := (by exact_mod_cast hge : (N : ℝ) ≤ (⌊t⌋₊ : ℝ)).trans (Nat.floor_le ht0)
          have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
            have : 1 ≤ N := by omega
            rw [Nat.cast_sub this]; simp
          constructor <;> linarith
      have hu_rng := htu_fl tu htu0 htuN
      have hv_rng := htu_fl tv htv0 htvN
      rw [hmin_eq] at hu_rng
      have htdiff : |tu - tv| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hratio : tu - tv = (u i - v i) / (2 * r / (N : ℝ)) := by
        dsimp only [tu, tv]; ring
      rw [hratio, abs_div, abs_of_pos hstep_pos, div_le_one hstep_pos] at htdiff
      exact htdiff
    have hsq : ‖u - v‖ ^ 2 ≤ ((n : ℝ) * (2 * r / (N : ℝ))) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖(u - v) i‖ ^ 2
          ≤ ∑ _i : Fin n, (2 * r / (N : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (u i - v i), hcoord i]) (hcoord i)
        _ = (n : ℝ) * (2 * r / (N : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * (2 * r / (N : ℝ)) ^ 2 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = ((n : ℝ) * (2 * r / (N : ℝ))) ^ 2 := by ring
    have hnn : 0 ≤ (n : ℝ) * (2 * r / (N : ℝ)) := by positivity
    nlinarith [norm_nonneg (u - v)]
  have hinj : Function.Injective (fun a => box (x a)) := by
    intro a b hab
    by_contra hne
    have hsep := hgrid_sep a b hne
    have hclose := hbox_close (x a) (hx_mem a) (x b) (hx_mem b) hab
    have hlip_ab : ‖g (x a) - g (x b)‖ ≤ C * ((n : ℝ) * (2 * r / (N : ℝ))) :=
      (hlip (x a) (hx_mem a) (x b) (hx_mem b)).trans (mul_le_mul_of_nonneg_left hclose hC)
    rw [hxg a, hxg b] at hlip_ab
    have hlt_s : C * ((n : ℝ) * (2 * r / (N : ℝ))) < s := by
      have hK_mul : 8 * C * (n : ℝ) ^ 2 * r < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hKgt
      have hN_ge : (K : ℝ) * (M : ℝ) < (N : ℝ) := by
        dsimp only [N]
        push_cast
        linarith
      have h1 : 8 * C * (n : ℝ) ^ 2 * r * (M : ℝ) < (N : ℝ) * ε := by
        nlinarith [hK_mul, hN_ge]
      dsimp only [s]
      rw [show C * ((n : ℝ) * (2 * r / (N : ℝ))) = (2 * C * (n : ℝ) * r) / (N : ℝ) by ring]
      rw [div_lt_div_iff₀ hNpos (by positivity)]
      have hmul_eq : (2 * C * (n : ℝ) * r) * (4 * (n : ℝ) * (M : ℝ)) =
          8 * C * (n : ℝ) ^ 2 * r * (M : ℝ) := by ring
      linarith
    linarith
  have hcard := Fintype.card_le_of_injective (fun a => box (x a)) hinj
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
  have hNM : N < M ^ 2 := by
    dsimp only [N, M]
    nlinarith
  have hpow : N ^ n < (M ^ 2) ^ n := Nat.pow_lt_pow_left hNM (by omega)
  have hpow2 : (M ^ 2) ^ n = (M ^ n) ^ 2 := by ring
  omega

end Pigeonhole

section ManifoldBuild

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

private lemma chartAt_contMDiffAt (x₀ x : M) (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (EuclideanSpace ℝ (Fin n)) x₀) x :=
  (contMDiffOn_chart (I := 𝓡 n) (x := x₀)).contMDiffAt
    ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).open_source.mem_nhds hx)

private lemma chartAt_symm_contMDiffAt (x₀ : M) (y : EuclideanSpace ℝ (Fin n))
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm y :=
  (contMDiffOn_chart_symm (I := 𝓡 n) (x := x₀)).contMDiffAt
    ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).open_target.mem_nhds hy)

private lemma mfderiv_eq_zero_iff_fderiv_chart {f : M → EuclideanSpace ℝ (Fin 2)}
    (hf : ContMDiff (𝓡 n) (𝓡 2) ∞ f) (x₀ x : M)
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) :
    mfderiv (𝓡 n) (𝓡 2) f x = 0 ↔
      fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm)
        (chartAt (EuclideanSpace ℝ (Fin n)) x₀ x) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := chartAt E x₀
  have hye : e x ∈ e.target := e.map_source hx
  have he_md : MDifferentiableAt (𝓡 n) (𝓡 n) e x :=
    (chartAt_contMDiffAt x₀ x hx).mdifferentiableAt (by simp)
  have hsymm_md : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (e x) :=
    (chartAt_symm_contMDiffAt x₀ (e x) hye).mdifferentiableAt (by simp)
  have hcomp_md : MDifferentiableAt (𝓡 n) (𝓡 2) (f ∘ e.symm) (e x) := by
    have hf' : MDifferentiableAt (𝓡 n) (𝓡 2) f (e.symm (e x)) :=
      (hf.contMDiffAt).mdifferentiableAt (by simp)
    exact hf'.comp (e x) hsymm_md
  have hleft_eq : (f ∘ e.symm) ∘ e =ᶠ[𝓝 x] f := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    simp [Function.comp_apply, e.left_inv hz]
  have hmf1 : mfderiv (𝓡 n) (𝓡 2) f x =
      (mfderiv (𝓡 n) (𝓡 2) (f ∘ e.symm) (e x)).comp (mfderiv (𝓡 n) (𝓡 n) e x) := by
    rw [← hleft_eq.mfderiv_eq]
    exact mfderiv_comp x hcomp_md he_md
  have hmf_fderiv : mfderiv (𝓡 n) (𝓡 2) (f ∘ e.symm) (e x) = fderiv ℝ (f ∘ e.symm) (e x) :=
    mfderiv_eq_fderiv
  have hcomp2 : mfderiv (𝓡 n) (𝓡 2) (f ∘ e.symm) (e x) =
      (mfderiv (𝓡 n) (𝓡 2) f (e.symm (e x))).comp (mfderiv (𝓡 n) (𝓡 n) e.symm (e x)) := by
    have hf' : MDifferentiableAt (𝓡 n) (𝓡 2) f (e.symm (e x)) :=
      (hf.contMDiffAt).mdifferentiableAt (by simp)
    exact mfderiv_comp (e x) hf' hsymm_md
  constructor
  · intro h0
    rw [← hmf_fderiv, hcomp2]
    have h0' : mfderiv (𝓡 n) (𝓡 2) f (e.symm (e x)) = 0 := by rwa [e.left_inv hx]
    rw [h0', ContinuousLinearMap.zero_comp]
    rfl
  · intro h0
    have h0' : mfderiv (𝓡 n) (𝓡 2) (f ∘ e.symm) (e x) = 0 := by
      rw [hmf_fderiv]
      exact h0
    rw [hmf1, h0', ContinuousLinearMap.zero_comp]
    rfl

private structure Patch (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  x₀ : M
  r : ℝ
  hr : 0 < r
  hball : Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin n)) x₀ x₀) (2 * r) ⊆
    (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target

private noncomputable def Patch.c (p : Patch n M) : EuclideanSpace ℝ (Fin n) :=
  chartAt (EuclideanSpace ℝ (Fin n)) p.x₀ p.x₀

private noncomputable def Patch.e (p : Patch n M) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) :=
  chartAt (EuclideanSpace ℝ (Fin n)) p.x₀

private noncomputable def Patch.bump (p : Patch n M) : ContDiffBump p.c :=
  { rIn := p.r
    rOut := 2 * p.r
    rIn_pos := p.hr
    rIn_lt_rOut := by linarith [p.hr] }

private def Patch.K (p : Patch n M) : Set M :=
  p.e.symm '' Metric.closedBall p.c (p.r / 2)

private def Patch.S (p : Patch n M) : Set M :=
  p.e.symm '' Metric.closedBall p.c (2 * p.r)

private lemma Patch.K_subset_S (p : Patch n M) : p.K ⊆ p.S := by
  refine Set.image_mono (Metric.closedBall_subset_closedBall ?_)
  linarith [p.hr]

private lemma Patch.S_subset_source (p : Patch n M) : p.S ⊆ p.e.source := by
  rintro _ ⟨y, hy, rfl⟩
  exact p.e.map_target (p.hball hy)

private lemma Patch.S_isCompact (p : Patch n M) : IsCompact p.S := by
  have hc : IsCompact (Metric.closedBall p.c (2 * p.r)) := isCompact_closedBall p.c (2 * p.r)
  exact hc.image_of_continuousOn (p.e.continuousOn_symm.mono p.hball)

private lemma Patch.K_isCompact (p : Patch n M) : IsCompact p.K := by
  have hsub : Metric.closedBall p.c (p.r / 2) ⊆ p.e.target :=
    (Metric.closedBall_subset_closedBall (by linarith [p.hr])).trans p.hball
  exact (isCompact_closedBall p.c (p.r / 2)).image_of_continuousOn (p.e.continuousOn_symm.mono hsub)

open Classical in
private noncomputable def Patch.term (p : Patch n M)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (x : M) :
    EuclideanSpace ℝ (Fin 2) :=
  if x ∈ p.e.source then p.bump (p.e x) • L (p.e x) else 0

private lemma Patch.term_eq_zero_of_notMem_S (p : Patch n M)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)) {x : M} (hx : x ∉ p.S) :
    p.term L x = 0 := by
  unfold Patch.term
  split_ifs with hsrc
  · have hnot : p.e x ∉ Metric.closedBall p.c (2 * p.r) := by
      intro hmem
      exact hx ⟨p.e x, hmem, p.e.left_inv hsrc⟩
    have hnot_tsupp : p.e x ∉ tsupport (p.bump : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rwa [p.bump.tsupport_eq]
    have hb0 : p.bump (p.e x) = 0 := image_eq_zero_of_notMem_tsupport hnot_tsupp
    rw [hb0, zero_smul]
  · rfl

private lemma Patch.term_contMDiff (p : Patch n M)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ContMDiff (𝓡 n) (𝓡 2) ∞ (p.term L) := by
  intro x
  by_cases hsrc : x ∈ p.e.source
  · have heq : p.term L =ᶠ[𝓝 x] (fun y => p.bump y • L y) ∘ p.e := by
      filter_upwards [p.e.open_source.mem_nhds hsrc] with z hz
      simp [Patch.term, hz]
    have hsmooth_loc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => p.bump y • L y) :=
      (p.bump.contDiff (n := (⊤ : ℕ∞))).smul L.contDiff
    have h1 : ContMDiffAt (𝓡 n) (𝓡 2) ∞ (fun y => p.bump y • L y) (p.e x) :=
      hsmooth_loc.contMDiff.contMDiffAt
    have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ p.e x := chartAt_contMDiffAt p.x₀ x hsrc
    exact (h1.comp x h2).congr_of_eventuallyEq heq
  · have hnotS : x ∉ p.S := fun h => hsrc (p.S_subset_source h)
    have hopen : IsOpen p.Sᶜ := p.S_isCompact.isClosed.isOpen_compl
    have heq : p.term L =ᶠ[𝓝 x] fun _ => (0 : EuclideanSpace ℝ (Fin 2)) := by
      filter_upwards [hopen.mem_nhds hnotS] with z hz
      exact p.term_eq_zero_of_notMem_S L hz
    exact contMDiffAt_const.congr_of_eventuallyEq heq

private lemma Patch.term_comp_symm_eq (p : Patch n M)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ p.e.target) :
    p.term L (p.e.symm y) = p.bump y • L y := by
  simp [Patch.term, p.e.map_target hy, p.e.right_inv hy]

private lemma Patch.fderiv_term_bound (p : Patch n M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      ∀ y ∈ Metric.closedBall p.c (2 * p.r),
        ‖fderiv ℝ (p.term L ∘ p.e.symm) y‖ ≤ C * ‖L‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hcont_b : Continuous (fun y : E => ‖fderiv ℝ (p.bump : E → ℝ) y‖ * ‖y‖ + |p.bump y|) := by
    have hb_cd : ContDiff ℝ 1 (p.bump : E → ℝ) := (p.bump.contDiff (n := 1))
    exact ((hb_cd.continuous_fderiv (by simp)).norm.mul continuous_norm).add
      (p.bump.continuous.abs)
  obtain ⟨C, hC⟩ := (isCompact_closedBall p.c (2 * p.r)).exists_bound_of_continuousOn
    hcont_b.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun L y hy => ?_⟩
  have hyt : y ∈ p.e.target := p.hball hy
  have heq : (p.term L ∘ p.e.symm) =ᶠ[𝓝 y] (fun z => p.bump z • L z) := by
    filter_upwards [p.e.open_target.mem_nhds hyt] with z hz
    exact p.term_comp_symm_eq L hz
  rw [heq.fderiv_eq]
  have hb_diff : DifferentiableAt ℝ (p.bump : E → ℝ) y :=
    ((p.bump.contDiff (n := 1)).differentiable (by simp)).differentiableAt
  have hL_diff : DifferentiableAt ℝ L y := L.differentiableAt
  have hfd : fderiv ℝ (fun z => p.bump z • L z) y =
      (fderiv ℝ (p.bump : E → ℝ) y).smulRight (L y) + p.bump y • L := by
    have h1 := hb_diff.hasFDerivAt.smul hL_diff.hasFDerivAt
    rw [L.fderiv] at h1
    change fderiv ℝ ((p.bump : E → ℝ) • (L : E → EuclideanSpace ℝ (Fin 2))) y = _
    rw [h1.fderiv]
    ext v
    simp [add_comm]
  rw [hfd]
  have h1 : ‖(fderiv ℝ (p.bump : E → ℝ) y).smulRight (L y)‖ ≤
      ‖fderiv ℝ (p.bump : E → ℝ) y‖ * ‖y‖ * ‖L‖ := by
    calc ‖(fderiv ℝ (p.bump : E → ℝ) y).smulRight (L y)‖
        = ‖fderiv ℝ (p.bump : E → ℝ) y‖ * ‖L y‖ :=
          ContinuousLinearMap.norm_smulRight_apply (fderiv ℝ (p.bump : E → ℝ) y) (L y)
      _ ≤ ‖fderiv ℝ (p.bump : E → ℝ) y‖ * (‖L‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm y) (norm_nonneg _)
      _ = ‖fderiv ℝ (p.bump : E → ℝ) y‖ * ‖y‖ * ‖L‖ := by ring
  have h2 : ‖p.bump y • L‖ = |p.bump y| * ‖L‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have h3 : ‖fderiv ℝ (p.bump : E → ℝ) y‖ * ‖y‖ + |p.bump y| ≤ max C 0 := by
    have hCy := hC y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hCy
    exact hCy.trans (le_max_left _ _)
  calc ‖(fderiv ℝ (p.bump : E → ℝ) y).smulRight (L y) + p.bump y • L‖
      ≤ ‖(fderiv ℝ (p.bump : E → ℝ) y).smulRight (L y)‖ + ‖p.bump y • L‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ (p.bump : E → ℝ) y‖ * ‖y‖ * ‖L‖ + |p.bump y| * ‖L‖ := by linarith
    _ = (‖fderiv ℝ (p.bump : E → ℝ) y‖ * ‖y‖ + |p.bump y|) * ‖L‖ := by ring
    _ ≤ max C 0 * ‖L‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg L)

private lemma Patch.fderiv_term_on_K (p : Patch n M)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.closedBall p.c (p.r / 2)) :
    fderiv ℝ (p.term L ∘ p.e.symm) y = L := by
  have hy_ball : y ∈ Metric.ball p.c p.r := by
    simp only [Metric.mem_closedBall, Metric.mem_ball] at hy ⊢
    linarith [p.hr]
  have heq : (p.term L ∘ p.e.symm) =ᶠ[𝓝 y] L := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz
    have hz_cl : z ∈ Metric.closedBall p.c p.r := Metric.ball_subset_closedBall hz
    have hz_t : z ∈ p.e.target := p.hball (Metric.closedBall_subset_closedBall (by linarith [p.hr]) hz_cl)
    rw [Function.comp_apply, p.term_comp_symm_eq L hz_t]
    have hb1 : p.bump z = 1 := p.bump.one_of_mem_closedBall hz_cl
    rw [hb1, one_smul]
  rw [heq.fderiv_eq, L.fderiv]

private lemma improve_one_patch (hn : 1 ≤ n) (K₀ : Set M) (hK₀ : IsCompact K₀)
    (f : M → EuclideanSpace ℝ (Fin 2)) (hf : ContMDiff (𝓡 n) (𝓡 2) ∞ f)
    (hnz : ∀ x ∈ K₀, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0) (p : Patch n M) :
    ∃ f' : M → EuclideanSpace ℝ (Fin 2),
      ContMDiff (𝓡 n) (𝓡 2) ∞ f' ∧
      (∀ x ∈ K₀ ∪ p.K, mfderiv (𝓡 n) (𝓡 2) f' x ≠ 0) ∧
      (∀ x, x ∉ p.S → f' x = f x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F₂ := EuclideanSpace ℝ (Fin 2)
  have hf_loc_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (f ∘ p.e.symm) p.e.target := by
    intro y hy
    have h1 : ContMDiffAt (𝓡 n) (𝓡 2) ∞ (f ∘ p.e.symm) y :=
      hf.contMDiffAt.comp y (chartAt_symm_contMDiffAt p.x₀ y hy)
    exact (contMDiffAt_iff_contDiffAt.mp h1).contDiffWithinAt
  -- Bound on fderiv of p.term L on closedBall p.c (2 * p.r)
  obtain ⟨Cb, hCb, hterm_bd⟩ := p.fderiv_term_bound
  -- Find ε > 0 so that ‖L‖ < ε preserves mfderiv ≠ 0 on K₀ ∩ p.S
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      ∀ (L : E →L[ℝ] F₂), ‖L‖ < ε → ∀ x ∈ K₀,
        mfderiv (𝓡 n) (𝓡 2) (fun z => f z + p.term L z) x ≠ 0 := by
    let Q : Set E := p.e '' (K₀ ∩ p.S)
    have hQ_sub_cl : Q ⊆ Metric.closedBall p.c (2 * p.r) := by
      rintro _ ⟨x, ⟨_, ⟨y, hy, rfl⟩⟩, rfl⟩
      rwa [p.e.right_inv (p.hball hy)]
    have hQ_compact : IsCompact Q := by
      have hKS : IsCompact (K₀ ∩ p.S) := hK₀.inter_right p.S_isCompact.isClosed
      have hsub : K₀ ∩ p.S ⊆ p.e.source := Set.inter_subset_right.trans p.S_subset_source
      exact hKS.image_of_continuousOn (p.e.continuousOn.mono hsub)
    have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Q, δ ≤ ‖fderiv ℝ (f ∘ p.e.symm) y‖ := by
      by_cases hQe : Q.Nonempty
      · have hcont : ContinuousOn (fun y => ‖fderiv ℝ (f ∘ p.e.symm) y‖) Q := by
          have hcd1 : ContDiffOn ℝ 1 (f ∘ p.e.symm) p.e.target :=
            hf_loc_cd.of_le (by simp)
          have hfcont : ContinuousOn (fderiv ℝ (f ∘ p.e.symm)) p.e.target := by
            intro y hy
            have hda : ContDiffAt ℝ 1 (f ∘ p.e.symm) y :=
              hcd1.contDiffAt (p.e.open_target.mem_nhds hy)
            exact (hda.continuousAt_fderiv (by simp)).continuousWithinAt
          exact (hfcont.mono (hQ_sub_cl.trans p.hball)).norm
        obtain ⟨y₀, hy₀Q, hmin⟩ := hQ_compact.exists_isMinOn hQe hcont
        rcases hy₀Q with ⟨x₀, ⟨hx₀K, hx₀S⟩, rfl⟩
        have hne0 : fderiv ℝ (f ∘ p.e.symm) (p.e x₀) ≠ 0 :=
          (mfderiv_eq_zero_iff_fderiv_chart hf p.x₀ x₀ (p.S_subset_source hx₀S)).not.mp (hnz x₀ hx₀K)
        refine ⟨‖fderiv ℝ (f ∘ p.e.symm) (p.e x₀)‖, norm_pos_iff.mpr hne0, fun y hy => hmin hy⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hQe
        exact ⟨1, zero_lt_one, fun y hy => by rw [hQe] at hy; exact hy.elim⟩
    obtain ⟨δ, hδ, hδ_le⟩ := hδ_exists
    refine ⟨δ / (Cb + 1), by positivity, fun L hL x hxK => ?_⟩
    have hfL : ContMDiff (𝓡 n) (𝓡 2) ∞ (fun z => f z + p.term L z) :=
      hf.add (p.term_contMDiff L)
    by_cases hxS : x ∈ p.S
    · have hxsrc : x ∈ p.e.source := p.S_subset_source hxS
      rw [ne_eq, mfderiv_eq_zero_iff_fderiv_chart hfL p.x₀ x hxsrc]
      change ¬fderiv ℝ ((fun z => f z + p.term L z) ∘ p.e.symm) (p.e x) = 0
      have hye : p.e x ∈ Q := ⟨x, ⟨hxK, hxS⟩, rfl⟩
      have hye_cl : p.e x ∈ Metric.closedBall p.c (2 * p.r) := hQ_sub_cl hye
      have hye_t : p.e x ∈ p.e.target := p.hball hye_cl
      have hf_diff : DifferentiableAt ℝ (f ∘ p.e.symm) (p.e x) :=
        (hf_loc_cd.contDiffAt (p.e.open_target.mem_nhds hye_t)).differentiableAt (by simp)
      have ht_diff : DifferentiableAt ℝ (p.term L ∘ p.e.symm) (p.e x) := by
        have h1 : ContMDiffAt (𝓡 n) (𝓡 2) ∞ (p.term L ∘ p.e.symm) (p.e x) :=
          (p.term_contMDiff L).contMDiffAt.comp (p.e x) (chartAt_symm_contMDiffAt p.x₀ (p.e x) hye_t)
        exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
      have hsum_fd : fderiv ℝ ((fun z => f z + p.term L z) ∘ p.e.symm) (p.e x) =
          fderiv ℝ (f ∘ p.e.symm) (p.e x) + fderiv ℝ (p.term L ∘ p.e.symm) (p.e x) :=
        fderiv_add hf_diff ht_diff
      rw [hsum_fd]
      intro h0
      have hnorm_eq : ‖fderiv ℝ (f ∘ p.e.symm) (p.e x)‖ = ‖fderiv ℝ (p.term L ∘ p.e.symm) (p.e x)‖ := by
        have : fderiv ℝ (f ∘ p.e.symm) (p.e x) = -fderiv ℝ (p.term L ∘ p.e.symm) (p.e x) :=
          eq_neg_of_add_eq_zero_left h0
        rw [this, norm_neg]
      have h1 := hδ_le (p.e x) hye
      have h2 := hterm_bd L (p.e x) hye_cl
      have h3 : Cb * ‖L‖ < δ := by
        have hCb1 : 0 < Cb + 1 := by linarith
        have hL' : ‖L‖ * (Cb + 1) < δ := (lt_div_iff₀ hCb1).mp hL
        nlinarith [norm_nonneg L]
      linarith
    · have hopen : IsOpen p.Sᶜ := p.S_isCompact.isClosed.isOpen_compl
      have heq : (fun z => f z + p.term L z) =ᶠ[𝓝 x] f := by
        filter_upwards [hopen.mem_nhds hxS] with z hz
        simp [p.term_eq_zero_of_notMem_S L hz]
      rw [heq.mfderiv_eq]
      exact hnz x hxK
  obtain ⟨ε, hε, hkeep⟩ := hε_exists
  -- Now show g(y) := -fderiv ℝ (f ∘ p.e.symm) y is Lipschitz on closedBall p.c (p.r / 2)
  let g : E → (E →L[ℝ] F₂) := fun y => -fderiv ℝ (f ∘ p.e.symm) y
  have hg_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall p.c (p.r / 2),
      ∀ y ∈ Metric.closedBall p.c (p.r / 2), ‖g x - g y‖ ≤ C * ‖x - y‖ := by
    have hsub_t : Metric.closedBall p.c (p.r / 2) ⊆ p.e.target :=
      (Metric.closedBall_subset_closedBall (by linarith [p.hr])).trans p.hball
    have hcd2 : ContDiffOn ℝ 2 (f ∘ p.e.symm) p.e.target :=
      hf_loc_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hg_cd1 : ∀ y ∈ Metric.closedBall p.c (p.r / 2), ContDiffAt ℝ 1 g y := by
      intro y hy
      have hda : ContDiffAt ℝ 2 (f ∘ p.e.symm) y :=
        hcd2.contDiffAt (p.e.open_target.mem_nhds (hsub_t hy))
      exact (hda.fderiv_right (m := 1) (by norm_num)).neg
    have hcont_fd : ContinuousOn (fun y => ‖fderiv ℝ g y‖₊) (Metric.closedBall p.c (p.r / 2)) := by
      intro y hy
      exact ((hg_cd1 y hy).continuousAt_fderiv (by simp)).nnnorm.continuousWithinAt
    obtain ⟨C, _, hC⟩ := (isCompact_closedBall p.c (p.r / 2)).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr (by linarith [p.hr])) hcont_fd
    let Cnn : NNReal := ‖fderiv ℝ g C‖₊
    have hlip := (convex_closedBall p.c (p.r / 2)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (hg_cd1 y hy).differentiableAt (by simp))
      (fun y hy => hC hy)
    refine ⟨(Cnn : ℝ), Cnn.coe_nonneg, fun x hx y hy => ?_⟩
    simpa [dist_eq_norm, Cnn] using hlip.dist_le_mul x hx y hy
  obtain ⟨Cg, hCg, hglip⟩ := hg_lip
  obtain ⟨L, hLnorm, hLavoid⟩ := exists_clm_not_in_image hn p.c (by linarith [p.hr]) g hCg hglip hε
  refine ⟨fun z => f z + p.term L z, hf.add (p.term_contMDiff L), ?_, ?_⟩
  · intro x hx
    rcases hx with hxK₀ | hxK
    · exact hkeep L hLnorm x hxK₀
    · rcases hxK with ⟨y, hy, rfl⟩
      have hyt : y ∈ p.e.target :=
        p.hball (Metric.closedBall_subset_closedBall (by linarith [p.hr]) hy)
      have hxsrc : p.e.symm y ∈ p.e.source := p.e.map_target hyt
      have hfL : ContMDiff (𝓡 n) (𝓡 2) ∞ (fun z => f z + p.term L z) :=
        hf.add (p.term_contMDiff L)
      rw [ne_eq, mfderiv_eq_zero_iff_fderiv_chart hfL p.x₀ (p.e.symm y) hxsrc]
      change ¬fderiv ℝ ((fun z => f z + p.term L z) ∘ p.e.symm) (p.e (p.e.symm y)) = 0
      rw [p.e.right_inv hyt]
      have hf_diff : DifferentiableAt ℝ (f ∘ p.e.symm) y :=
        (hf_loc_cd.contDiffAt (p.e.open_target.mem_nhds hyt)).differentiableAt (by simp)
      have ht_diff : DifferentiableAt ℝ (p.term L ∘ p.e.symm) y := by
        have h1 : ContMDiffAt (𝓡 n) (𝓡 2) ∞ (p.term L ∘ p.e.symm) y :=
          (p.term_contMDiff L).contMDiffAt.comp y (chartAt_symm_contMDiffAt p.x₀ y hyt)
        exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
      change ¬fderiv ℝ (f ∘ p.e.symm + p.term L ∘ p.e.symm) y = 0
      rw [fderiv_add hf_diff ht_diff, p.fderiv_term_on_K L hy]
      intro h0
      exact hLavoid y hy (by dsimp only [g]; exact (eq_neg_of_add_eq_zero_right h0).symm)
  · intro x hxS
    simp [p.term_eq_zero_of_notMem_S L hxS]

private lemma improve_on_list (hn : 1 ≤ n) :
    ∀ (L : List (Patch n M)) (K₀ : Set M), IsCompact K₀ →
      ∀ (f : M → EuclideanSpace ℝ (Fin 2)), ContMDiff (𝓡 n) (𝓡 2) ∞ f →
        (∀ x ∈ K₀, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0) →
        ∃ f' : M → EuclideanSpace ℝ (Fin 2),
          ContMDiff (𝓡 n) (𝓡 2) ∞ f' ∧
          (∀ x ∈ K₀ ∪ ⋃ p ∈ L, p.K, mfderiv (𝓡 n) (𝓡 2) f' x ≠ 0) ∧
          (∀ x, (∀ p ∈ L, x ∉ p.S) → f' x = f x) := by
  intro L
  induction L with
  | nil =>
    intro K₀ _ f hf hnz
    exact ⟨f, hf, by simpa using hnz, fun _ _ => rfl⟩
  | cons p ps ih =>
    intro K₀ hK₀ f hf hnz
    obtain ⟨f₁, hf₁, hnz₁, hagree₁⟩ := improve_one_patch hn K₀ hK₀ f hf hnz p
    obtain ⟨f₂, hf₂, hnz₂, hagree₂⟩ := ih (K₀ ∪ p.K) (hK₀.union p.K_isCompact) f₁ hf₁ hnz₁
    refine ⟨f₂, hf₂, ?_, ?_⟩
    · intro x hx
      apply hnz₂ x
      rcases hx with hx0 | hxU
      · exact Or.inl (Or.inl hx0)
      · simp only [Set.mem_iUnion, List.mem_cons] at hxU
        rcases hxU with ⟨q, (rfl | hq), hxq⟩
        · exact Or.inl (Or.inr hxq)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hxq⟩⟩)
    · intro x hx
      rw [hagree₂ x (fun q hq => hx q (List.mem_cons_of_mem p hq)),
        hagree₁ x (hx p List.mem_cons_self)]

private lemma exists_patch_list_cover (A W : Set M) (hA : IsCompact A) (hW : IsOpen W)
    (hAW : A ⊆ W) :
    ∃ L : List (Patch n M), A ⊆ (⋃ p ∈ L, p.K) ∧ ∀ p ∈ L, p.S ⊆ W := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpt : ∀ x ∈ A, ∃ p : Patch n M, p.x₀ = x ∧ p.S ⊆ W := by
    intro x hx
    let e := chartAt E x
    have hxsrc : x ∈ e.source := mem_chart_source E x
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
    have hmem : e x ∈ e.target ∩ e.symm ⁻¹' W :=
      ⟨e.map_source hxsrc, by simpa [e.left_inv hxsrc] using hAW hx⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen (e x) hmem
    let r := ρ / 3
    have hr : 0 < r := by positivity
    have h2r : 2 * r < ρ := by dsimp only [r]; linarith
    have hcl : Metric.closedBall (e x) (2 * r) ⊆ e.target ∩ e.symm ⁻¹' W :=
      (Metric.closedBall_subset_ball h2r).trans hball
    refine ⟨⟨x, r, hr, hcl.trans Set.inter_subset_left⟩, rfl, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hcl hy).2
  choose p hp_x₀ hp_S using hpt
  let U : A → Set M := fun x =>
    (p x.1 x.2).e.symm '' Metric.ball (p x.1 x.2).c ((p x.1 x.2).r / 2)
  have hU_open : ∀ x : A, IsOpen (U x) := by
    intro x
    let q := p x.1 x.2
    have hsub : Metric.ball q.c (q.r / 2) ⊆ q.e.target :=
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [q.hr]))).trans q.hball
    have h1 : q.e.symm '' Metric.ball q.c (q.r / 2) =
        q.e.source ∩ q.e ⁻¹' Metric.ball q.c (q.r / 2) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨q.e.map_target (hsub hy), by simpa [q.e.right_inv (hsub hy)] using hy⟩
      · rintro ⟨hzs, hzm⟩
        exact ⟨q.e z, hzm, q.e.left_inv hzs⟩
    rw [show U x = q.e.symm '' Metric.ball q.c (q.r / 2) from rfl, h1]
    exact q.e.continuousOn.isOpen_inter_preimage q.e.open_source Metric.isOpen_ball
  have hcov : A ⊆ ⋃ x : A, U x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    refine ⟨(p x hx).c, Metric.mem_ball_self (by linarith [(p x hx).hr]), ?_⟩
    dsimp only [Patch.c, Patch.e]
    rw [hp_x₀ x hx]
    exact (chartAt E x).left_inv (mem_chart_source E x)
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover U hU_open hcov
  refine ⟨t.toList.map (fun x => p x.1 x.2), ?_, ?_⟩
  · intro x hx
    have hx' := ht hx
    simp only [Set.mem_iUnion] at hx'
    rcases hx' with ⟨a, ha, hxa⟩
    refine Set.mem_iUnion.mpr ⟨p a.1 a.2, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
    · exact Set.image_mono Metric.ball_subset_closedBall hxa
  · intro q hq
    rcases List.mem_map.mp hq with ⟨a, _, rfl⟩
    exact hp_S a.1 a.2

end ManifoldBuild

private theorem w_main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
      ∃ f : M → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡 n) (𝓡 2) ∞ f ∧
        ∀ x : M, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0 := by
  intro n hn M _ _ _ _ _
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have ex : CompactExhaustion M := CompactExhaustion.choice M
  let A : ℕ → Set M
    | 0 => ex 0
    | m + 1 => ex (m + 1) \ interior (ex m)
  let W : ℕ → Set M
    | 0 => Set.univ
    | 1 => Set.univ
    | m + 2 => (ex m)ᶜ
  have hA_comp : ∀ m, IsCompact (A m) := by
    intro m
    cases m with
    | zero => exact ex.isCompact 0
    | succ m => exact (ex.isCompact (m + 1)).diff isOpen_interior
  have hW_open : ∀ m, IsOpen (W m) := by
    intro m
    match m with
    | 0 => exact isOpen_univ
    | 1 => exact isOpen_univ
    | m + 2 => exact (ex.isCompact m).isClosed.isOpen_compl
  have hAW : ∀ m, A m ⊆ W m := by
    intro m
    match m with
    | 0 => exact Set.subset_univ _
    | 1 => exact Set.subset_univ _
    | m + 2 =>
      intro x hx hxm
      exact hx.2 (ex.subset_interior_succ m hxm)
  have hcov_all : ∀ m, ∃ L : List (Patch n M), A m ⊆ (⋃ p ∈ L, p.K) ∧ ∀ p ∈ L, p.S ⊆ W m :=
    fun m => exists_patch_list_cover (A m) (W m) (hA_comp m) (hW_open m) (hAW m)
  choose L hLA hLS using hcov_all
  let Kprev : ℕ → Set M
    | 0 => ∅
    | m + 1 => ex m
  have hKprev_comp : ∀ m, IsCompact (Kprev m) := by
    intro m
    cases m with
    | zero => exact isCompact_empty
    | succ m => exact ex.isCompact m
  have hstep_sub : ∀ m, ex m ⊆ Kprev m ∪ ⋃ p ∈ L m, p.K := by
    intro m x hx
    cases m with
    | zero => exact Or.inr (hLA 0 hx)
    | succ m =>
      by_cases hxm : x ∈ ex m
      · exact Or.inl hxm
      · have hxint : x ∉ interior (ex m) := fun h => hxm (interior_subset h)
        exact Or.inr (hLA (m + 1) ⟨hx, hxint⟩)
  let State (m : ℕ) :=
    {f : M → EuclideanSpace ℝ (Fin 2) //
      ContMDiff (𝓡 n) (𝓡 2) ∞ f ∧ ∀ x ∈ Kprev m, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0}
  have hstep : ∀ (m : ℕ) (s : State m),
      ∃ s' : State (m + 1), ∀ x, (∀ p ∈ L m, x ∉ p.S) → s'.1 x = s.1 x := by
    intro m s
    obtain ⟨f', hf', hnz', hagree⟩ := improve_on_list hn (L m) (Kprev m) (hKprev_comp m) s.1 s.2.1 s.2.2
    exact ⟨⟨f', hf', fun x hx => hnz' x (hstep_sub m hx)⟩, hagree⟩
  let nextState : ∀ (m : ℕ), State m → State (m + 1) :=
    fun m s => Classical.choose (hstep m s)
  have hnext_agree : ∀ (m : ℕ) (s : State m) (x : M),
      (∀ p ∈ L m, x ∉ p.S) → (nextState m s).1 x = s.1 x :=
    fun m s => Classical.choose_spec (hstep m s)
  let seq : ∀ m : ℕ, State m := Nat.rec ⟨fun _ => 0, contMDiff_const, fun _ hx => hx.elim⟩ nextState
  have hseq_agree : ∀ (r k : ℕ) (x : M), x ∈ ex r → r + 2 ≤ k → (seq k).1 x = (seq (r + 2)).1 x := by
    intro r k x hx hle
    induction k, hle using Nat.le_induction with
    | base => rfl
    | succ k hle ih =>
      have hnotS : ∀ p ∈ L k, x ∉ p.S := by
        intro p hp hxp
        have hxW : x ∈ W k := hLS k p hp hxp
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have hxrj : ex r ⊆ ex j := ex.subset (by omega)
        exact hxW (hxrj hx)
      calc (seq (k + 1)).1 x
          = (seq k).1 x := hnext_agree k (seq k) x hnotS
        _ = (seq (r + 2)).1 x := ih
  have hex_mem : ∀ x : M, ∃ m : ℕ, x ∈ ex m := by
    intro x
    have hx : x ∈ ⋃ m, ex m := by rw [ex.iUnion_eq]; trivial
    exact Set.mem_iUnion.mp hx
  classical
  let idx : M → ℕ := fun x => Nat.find (hex_mem x)
  let f : M → EuclideanSpace ℝ (Fin 2) := fun x => (seq (idx x + 2)).1 x
  have hlocal : ∀ x₀ : M, ∃ N : ℕ, x₀ ∈ ex N ∧ f =ᶠ[𝓝 x₀] (seq (N + 2)).1 := by
    intro x₀
    obtain ⟨m, hm⟩ := hex_mem x₀
    let N := m + 1
    have hx₀_int : x₀ ∈ interior (ex N) := ex.subset_interior_succ m hm
    refine ⟨N, interior_subset hx₀_int, ?_⟩
    filter_upwards [isOpen_interior.mem_nhds hx₀_int] with x hx
    have hxN : x ∈ ex N := interior_subset hx
    have hidx_le : idx x ≤ N := Nat.find_min' (hex_mem x) hxN
    have hx_idx : x ∈ ex (idx x) := Nat.find_spec (hex_mem x)
    exact (hseq_agree (idx x) (N + 2) x hx_idx (by omega)).symm
  refine ⟨f, ?_, ?_⟩
  · intro x₀
    obtain ⟨N, _, heq⟩ := hlocal x₀
    exact (seq (N + 2)).2.1.contMDiffAt.congr_of_eventuallyEq heq
  · intro x₀
    obtain ⟨N, hxN, heq⟩ := hlocal x₀
    rw [heq.mfderiv_eq]
    have hxN1 : x₀ ∈ Kprev (N + 2) := ex.subset (Nat.le_succ N) hxN
    exact (seq (N + 2)).2.2 x₀ hxN1

end OMA.S_mo_423475

theorem OMA.solution : type_of% @OMA.S_mo_423475.main := OMA.S_mo_423475.w_main
