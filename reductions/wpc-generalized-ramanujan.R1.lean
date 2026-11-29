import OMAStatements.S_wpc_generalized_ramanujan

-- Reduction wpc-generalized-ramanujan.R1 of Generalized Ramanujan for GL(n)
-- Credit: @perturbedmuffin

namespace OMA.R_wpc_generalized_ramanujan_R1

open NumberField IsDedekindDomain MeasureTheory OMA.S_wpc_generalized_ramanujan
open scoped Topology

/-- Singleton representatives of the identity and central Hecke double cosets. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ v : HeightOneSpectrum (𝓞 K),
    IsHeckeCosetReps (n := n) v 0 {1} ∧
    ∃ z : (Adeles K)ˣ, IsHeckeCosetReps v n
      {Units.map (Matrix.scalar (Fin n) : Adeles K →+* _).toMonoidHom z}

/-- Local spherical transfer from trace temperedness to a one-sided Satake bound. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n →
  ∀ (ω : (Adeles K)ˣ → ℂ) (v : HeightOneSpectrum (𝓞 K)),
    IsTemperedAt (n := n) (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω →
    ∀ φ : GLA K n → ℂ, IsUnitaryCuspForm φ ω →
      ∀ c : ℕ → ℂ, IsSphericalHeckeEigenformAt φ v c →
        ∀ z : ℂ, satakePolynomialEval n (Ideal.absNorm v.asIdeal) c z = 0 → ‖z‖ ≤ 1

/-- A common infinite-place majorant for the compact-type traces, with countably many moments. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ v : InfinitePlace K,
  let F := v.Completion
  let E := infinitePlaceMatrix (n := n) v
  let Kmax := infiniteMaxCompact (n := n) v
  let slab := infiniteSlab (n := n) v
  letI : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
  ∀ μ : Measure (Matrix (Fin n) (Fin n) F), μ.IsAddHaarMeasure →
  ∃ w : Matrix (Fin n) (Fin n) F → ℝ, (∀ M, 0 ≤ w M ∧ w M ≤ 1) ∧
    (∀ k : ℕ, 0 < k → IntegrableOn (fun M => w M ^ (2 + (k : ℝ)⁻¹)) slab μ) ∧
  ∀ ω : (Adeles K)ˣ → ℂ,
  ∀ (d : ℕ) (f : Fin d → GLA K n → ℂ), (∀ i, IsUnitaryCuspForm (f i) ω) →
    LinearIndependent ℂ f →
  ∀ ρ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ k ∈ Kmax, ∀ j x, f j (x * toGL (E k)) = ∑ i, ρ k i j * f i x) →
  ∀ Φ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ ν : Measure (Matrix (Fin n) (Fin n) F), IsProbabilityMeasure ν → ν Kmaxᶜ = 0 →
      (∀ k ∈ Kmax, ν.map (k * ·) = ν) →
      ∀ M, M.det ≠ 0 → ∀ j x,
        ∫ k, starRingEnd ℂ (ρ k).trace * f j (x * toGL (E k) * toGL (E M)) ∂ν =
          ∑ i, Φ M i j * f i x) →
    AEStronglyMeasurable (fun M => ‖(Φ M).trace‖) (μ.restrict slab) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ M ∂μ.restrict slab, ‖(Φ M).trace‖ ≤ C * w M

/-- A common finite-place majorant for the compact-type traces, with countably many moments. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ v : HeightOneSpectrum (𝓞 K),
  let F := (v.adicCompletion K)
  let E := finitePlaceMatrix (n := n) v
  let Kmax := finiteMaxCompact (n := n) v
  let slab := finiteSlab (n := n) v
  letI : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
  ∀ μ : Measure (Matrix (Fin n) (Fin n) F), μ.IsAddHaarMeasure →
  ∃ w : Matrix (Fin n) (Fin n) F → ℝ, (∀ M, 0 ≤ w M ∧ w M ≤ 1) ∧
    (∀ k : ℕ, 0 < k → IntegrableOn (fun M => w M ^ (2 + (k : ℝ)⁻¹)) slab μ) ∧
  ∀ ω : (Adeles K)ˣ → ℂ,
  ∀ (d : ℕ) (f : Fin d → GLA K n → ℂ), (∀ i, IsUnitaryCuspForm (f i) ω) →
    LinearIndependent ℂ f →
  ∀ ρ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ k ∈ Kmax, ∀ j x, f j (x * toGL (E k)) = ∑ i, ρ k i j * f i x) →
  ∀ Φ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ ν : Measure (Matrix (Fin n) (Fin n) F), IsProbabilityMeasure ν → ν Kmaxᶜ = 0 →
      (∀ k ∈ Kmax, ν.map (k * ·) = ν) →
      ∀ M, M.det ≠ 0 → ∀ j x,
        ∫ k, starRingEnd ℂ (ρ k).trace * f j (x * toGL (E k) * toGL (E M)) ∂ν =
          ∑ i, Φ M i j * f i x) →
    AEStronglyMeasurable (fun M => ‖(Φ M).trace‖) (μ.restrict slab) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ M ∂μ.restrict slab, ‖(Φ M).trace‖ ≤ C * w M

open NumberField IsDedekindDomain OMA.S_wpc_generalized_ramanujan

theorem hecke_endpoint_normalization {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ) (c : ℕ → ℂ)
    (hcusp : IsUnitaryCuspForm φ ω) (heigen : IsSphericalHeckeEigenformAt φ v c)
    (hzero : IsHeckeCosetReps (n := n) v 0 {1})
    (hcentral : ∃ z : (Adeles K)ˣ, IsHeckeCosetReps v n
      {Units.map (Matrix.scalar (Fin n) : Adeles K →+* _).toMonoidHom z}) :
    c 0 = 1 ∧ ‖c n‖ = 1 := by
  classical
  obtain ⟨⟨g, hg⟩, _, _, _, hunit, hchar, _, _⟩ := hcusp
  obtain ⟨z, hz⟩ := hcentral
  let s := Matrix.GeneralLinearGroup.scalar (Fin n) z
  have h0 : φ g = c 0 * φ g := by
    simpa only [Finset.sum_singleton, mul_one] using heigen.2 0 (Nat.zero_le n) {1} hzero g
  have hn : φ (g * s) = c n * φ g := by
    simpa only [Finset.sum_singleton] using heigen.2 n (le_refl n) {s} hz g
  have hchar' : φ (g*s) = ω z * φ g := by
    rw [show g*s = s*g from (Matrix.GeneralLinearGroup.scalar_commute z g).symm]
    exact hchar z g
  have hcn : c n = ω z := mul_right_cancel₀ hg (hn.symm.trans hchar')
  exact ⟨mul_right_cancel₀ hg (h0.symm.trans (one_mul _).symm), hcn ▸ hunit z⟩

open Polynomial OMA.S_wpc_generalized_ramanujan

private theorem prod_norm_le_one (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    simpa using mul_le_mul (h a (by simp)) (ih (fun z hz => h z (by simp [hz])))
      (norm_nonneg s.prod) (by norm_num : (0 : ℝ) ≤ 1)

theorem unit_roots (P : ℂ[X]) (hm : P.Monic) (hc : ‖P.coeff 0‖ = 1)
    (hb : ∀ z : ℂ, P.eval z = 0 → ‖z‖ ≤ 1) (z : ℂ) (hz : P.eval z = 0) : ‖z‖ = 1 := by
  have hprod := congrArg (fun w : ℂ => ‖w‖) ((IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hm)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hc] at hprod
  have hzin := (Polynomial.mem_roots hm.ne_zero).mpr hz
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hzin
  rw [hs, Multiset.prod_cons, norm_mul] at hprod
  have hle : ‖s.prod‖ ≤ 1 := by
    apply prod_norm_le_one
    intro w hw
    apply hb
    apply (Polynomial.mem_roots hm.ne_zero).mp
    rw [hs]
    exact Multiset.mem_cons_of_mem hw
  apply le_antisymm (hb z hz)
  calc 1 = ‖z‖ * ‖s.prod‖ := hprod
       _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hle (norm_nonneg z)
       _ = ‖z‖ := mul_one _

theorem satake_unit_of_upper (n q : ℕ) (c : ℕ → ℂ) (hzero : c 0 = 1) (hdet : ‖c n‖ = 1)
    (hupper : ∀ z : ℂ, satakePolynomialEval n q c z = 0 → ‖z‖ ≤ 1) :
    ∀ z : ℂ, satakePolynomialEval n q c z = 0 → ‖z‖ = 1 := by
  classical
  let a (k : ℕ) : ℂ := (-1 : ℂ)^k * c k / (Real.sqrt q : ℂ)^(k*(n-k))
  let P : ℂ[X] := ∑ k ∈ Finset.range (n+1), Polynomial.monomial (n-k) (a k)
  have heval (z : ℂ) : P.eval z = satakePolynomialEval n q c z := by
    simp [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, a, satakePolynomialEval]
  have hcoeff (j : ℕ) (hj : j ≤ n) : P.coeff (n-j) = a j := by
    change (∑ k ∈ Finset.range (n+1), Polynomial.monomial (n-k) (a k)).coeff (n-j) = a j
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro k hk hkj
      apply Polynomial.coeff_monomial_of_ne
      have := Finset.mem_range.mp hk
      omega
    · simp [Finset.mem_range, hj]
  have hmonic : P.Monic := by
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one n
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro k _
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le _ _)
    · simpa [a, hzero] using hcoeff 0 (Nat.zero_le n)
  have hconst : ‖P.coeff 0‖ = 1 := by
    have h := hcoeff n (le_refl n)
    simpa [Nat.sub_self, a, norm_mul, norm_pow, hdet] using congrArg (fun z : ℂ => ‖z‖) h
  intro z hz
  exact unit_roots P hmonic hconst (fun w hw => hupper w ((heval w).symm.trans hw)) z ((heval z).trans hz)


lemma integrable_of_envelope_samples {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {g w : α → ℝ} (hg : AEStronglyMeasurable g (μ.restrict s))
    (hgn : ∀ x, 0 ≤ g x) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hm : ∀ k : ℕ, 0 < k → IntegrableOn (fun x => w x ^ (2 + (k : ℝ)⁻¹)) s μ)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ.restrict s, g x ≤ C * w x)
    {ε : ℝ} (he : 0 < ε) : IntegrableOn (fun x => g x ^ (2 + ε)) s μ := by
  obtain ⟨C, hCpos, hbound⟩ := hC
  obtain ⟨k, hk, hke⟩ := Real.exists_nat_pos_inv_lt he
  have hq : 0 ≤ 2 + ε := by linarith
  have hs : 0 ≤ 2 + (k : ℝ)⁻¹ := by positivity
  have hdom := (hm k hk).const_mul (C ^ (2 + ε))
  apply hdom.mono' ((hg.aemeasurable.pow_const _).aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hgn x) _)]
  calc
    g x ^ (2 + ε) ≤ (C * w x) ^ (2 + ε) := Real.rpow_le_rpow (hgn x) hx hq
    _ = C ^ (2 + ε) * w x ^ (2 + ε) := Real.mul_rpow hCpos.le (hw x).1
    _ ≤ C ^ (2 + ε) * w x ^ (2 + (k : ℝ)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hCpos.le _)
      exact Real.rpow_le_rpow_of_exponent_ge' (hw x).1 (hw x).2 hs (by linarith)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wpc_generalized_ramanujan.main := by
  intro hcoset hspherical hinfinite hfinite K _ _ n hn ω
  have infiniteTempered (v : InfinitePlace K) : IsTemperedAt (n := n)
      (infinitePlaceMatrix v) (infiniteMaxCompact v) (infiniteSlab v) ω := by
    letI : MeasurableSpace (Matrix (Fin n) (Fin n) v.Completion) := borel _
    intro d f hf hlin ρ hρ Φ hΦ μ hμ ε hε
    obtain ⟨w, hw, hm, hdom⟩ := hinfinite K n hn v μ hμ
    obtain ⟨hMeas, hBound⟩ := hdom ω d f hf hlin ρ hρ Φ hΦ
    exact integrable_of_envelope_samples hMeas (fun _ => norm_nonneg _) hw hm hBound hε
  have finiteTempered (v : HeightOneSpectrum (𝓞 K)) : IsTemperedAt (n := n)
      (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω := by
    letI : MeasurableSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K)) := borel _
    intro d f hf hlin ρ hρ Φ hΦ μ hμ ε hε
    obtain ⟨w, hw, hm, hdom⟩ := hfinite K n hn v μ hμ
    obtain ⟨hMeas, hBound⟩ := hdom ω d f hf hlin ρ hρ Φ hΦ
    exact integrable_of_envelope_samples hMeas (fun _ => norm_nonneg _) hw hm hBound hε
  refine ⟨?_, infiniteTempered, finiteTempered⟩
  intro φ hφ v c hc
  obtain ⟨hid, hcentral⟩ := hcoset K n hn v
  obtain ⟨hc0, hcn⟩ := hecke_endpoint_normalization v φ ω c hφ hc hid hcentral
  exact satake_unit_of_upper n _ c hc0 hcn (hspherical K n hn ω v (finiteTempered v) φ hφ c hc)

end OMA.R_wpc_generalized_ramanujan_R1
