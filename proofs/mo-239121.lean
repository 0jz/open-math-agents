import OMAStatements.S_mo_239121
import Mathlib

namespace OMA.W248b

open MeasureTheory

abbrev X := OnePoint ℤ
abbrev H := Multiplicative ℤ

instance : MulAction H X where
  smul h x := OnePoint.map (fun z => z + Multiplicative.toAdd h) x
  one_smul x := by
    cases x with
    | none => rfl
    | some z => exact congrArg OnePoint.some (by simp)
  mul_smul a b x := by
    show OnePoint.map (fun z => z + Multiplicative.toAdd (a * b)) x =
      OnePoint.map (fun z => z + Multiplicative.toAdd a)
        (OnePoint.map (fun z => z + Multiplicative.toAdd b) x)
    cases x with
    | none => rfl
    | some z => exact congrArg OnePoint.some (by rw [toAdd_mul]; ring)

theorem smul_inf (h : H) : h • (OnePoint.infty : X) = OnePoint.infty := rfl

theorem smul_coe (h : H) (z : ℤ) : h • ((z : ℤ) : X) = ((z + Multiplicative.toAdd h : ℤ) : X) := rfl

instance : ContinuousSMul H X where
  continuous_smul := by
    rw [continuous_prod_of_discrete_left]
    intro h
    show Continuous (OnePoint.map (fun z : ℤ => z + Multiplicative.toAdd h))
    apply OnePoint.continuous_map continuous_of_discreteTopology
    rw [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite]
    exact (add_left_injective _).tendsto_cofinite

instance : MeasurableSpace X := borel X
instance : BorelSpace X := ⟨rfl⟩

noncomputable def chi : H →* ℂˣ := zpowersHom ℂˣ (Units.mk0 (2 : ℂ) two_ne_zero)

theorem chi_apply (h : H) : ((chi h : ℂˣ) : ℂ) = (2 : ℂ) ^ (Multiplicative.toAdd h) := by
  simp [chi, zpowersHom_apply]

noncomputable def en (n : ℕ) : X := ((Equiv.intEquivNat.symm n : ℤ) : X)

noncomputable def mu : Measure X :=
  Measure.sum fun n : ℕ => ((2 : ENNReal)⁻¹) ^ n • Measure.dirac (en n)

instance : IsFiniteMeasure mu := ⟨by
  rw [mu, Measure.sum_apply _ MeasurableSet.univ]
  simp [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]⟩

theorem mu_pos (z : ℤ) : mu {((z : ℤ) : X)} ≠ 0 := by
  intro h0
  have h1 := Measure.le_sum (fun n : ℕ => ((2 : ENNReal)⁻¹) ^ n • Measure.dirac (en n))
    (Equiv.intEquivNat z)
  have h2 := h1 {((z : ℤ) : X)}
  rw [← mu, h0] at h2
  simp [en] at h2

theorem fin_ne (g : LocallyConstant X ℂ) : {z : ℤ | g (z : X) ≠ g OnePoint.infty}.Finite := by
  have hU : IsOpen (g ⁻¹' {g OnePoint.infty}) := g.isLocallyConstant.isOpen_fiber _
  have hm : OnePoint.infty ∈ g ⁻¹' {g OnePoint.infty} := rfl
  have := ((OnePoint.isOpen_iff_of_mem hm).1 hU).2
  exact this.finite_of_discrete

theorem equi_zero (φ : LocallyConstant X ℂ)
    (hφ : ∀ (h : H) (x : X), φ (h • x) = (chi h : ℂ) * φ x) : ∀ x, φ x = 0 := by
  have hinf : φ OnePoint.infty = 0 := by
    have := hφ (Multiplicative.ofAdd 1) OnePoint.infty
    rw [smul_inf, chi_apply] at this
    simp at this
    linear_combination -this
  have hfin := fin_ne φ
  rw [hinf] at hfin
  intro x
  cases x with
  | none => exact hinf
  | some z =>
    by_contra hz
    refine (Set.infinite_of_injective_forall_mem (f := fun n : ℤ => z + n)
      (add_right_injective z) ?_) hfin
    intro n
    have := hφ (Multiplicative.ofAdd n) ((z : ℤ) : X)
    rw [smul_coe, chi_apply] at this
    show φ ((z + n : ℤ) : X) ≠ 0
    simp only [toAdd_ofAdd] at this
    rw [this]
    exact mul_ne_zero (zpow_ne_zero _ two_ne_zero) hz

noncomputable def FF (v : X → ℂ) (z : ℤ) : ℂ := (v (z : X) - v OnePoint.infty) * (2 : ℂ) ^ z

def PP (v : X → ℂ) : Prop := (Function.support (FF v)).Finite ∧ ∑ᶠ z, FF v z = 0

theorem FF_fin (g : LocallyConstant X ℂ) : (Function.support (FF (fun x => g x))).Finite := by
  refine (fin_ne g).subset ?_
  intro z hz
  simp only [Function.mem_support, FF] at hz
  intro h
  apply hz
  rw [h]; simp

theorem span_PP (v : X → ℂ) (hv : v ∈ OMA.S_mo_239121.twistedSpan (X := X) chi) : PP v := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro v ⟨h, g, _, rfl⟩
    have hF : FF (fun x => g (h⁻¹ • x) - (chi h : ℂ) * g x) =
        fun z => (2 : ℂ) ^ (Multiplicative.toAdd h) *
          (FF (fun x => g x) ((Equiv.subRight (Multiplicative.toAdd h)) z) - FF (fun x => g x) z) := by
      funext z
      simp only [FF, smul_inf, smul_coe, chi_apply, Equiv.subRight_apply, toAdd_inv]
      have : (2 : ℂ) ^ z = (2 : ℂ) ^ (Multiplicative.toAdd h) * (2 : ℂ) ^ (z - Multiplicative.toAdd h) := by
        rw [← zpow_add₀ two_ne_zero]; congr 1; ring
      rw [this, ← sub_eq_add_neg]
      ring
    have hfin1 := FF_fin g
    have hfin2 : (Function.support (fun z => FF (fun x => g x)
        ((Equiv.subRight (Multiplicative.toAdd h)) z))).Finite := by
      have : (Function.support (fun z => FF (fun x => g x)
        ((Equiv.subRight (Multiplicative.toAdd h)) z))) =
          (Equiv.subRight (Multiplicative.toAdd h)) ⁻¹' (Function.support (FF (fun x => g x))) := rfl
      rw [this]
      exact hfin1.preimage (Equiv.injective _).injOn
    constructor
    · rw [hF]
      refine (hfin1.union hfin2).subset ?_
      intro z hz
      simp only [Function.mem_support] at hz
      by_contra hc
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
      apply hz
      rw [hc.1, hc.2]; simp
    · rw [hF, ← mul_finsum, finsum_sub_distrib hfin2 hfin1,
        finsum_comp_equiv (Equiv.subRight (Multiplicative.toAdd h)) (f := FF (fun x => g x))]
      simp
  · refine ⟨?_, ?_⟩
    · have : FF (0 : X → ℂ) = 0 := by funext z; simp [FF]
      rw [this]; simp
    · have : FF (0 : X → ℂ) = 0 := by funext z; simp [FF]
      rw [this]; simp
  · rintro a b _ _ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    have hF : FF (a + b) = FF a + FF b := by funext z; simp [FF]; ring
    rw [PP, hF]
    refine ⟨(ha1.union hb1).subset (Function.support_add _ _), ?_⟩
    have := finsum_add_distrib ha1 hb1
    rw [show (fun i => FF a i + FF b i) = FF a + FF b from rfl] at this
    rw [this, ha2, hb2, add_zero]
  · rintro c a _ ⟨ha1, ha2⟩
    have hF : FF (c • a) = fun z => c * FF a z := by funext z; simp [FF]; ring
    rw [PP, hF]
    refine ⟨ha1.subset ?_, ?_⟩
    · intro z hz
      simp only [Function.mem_support] at hz ⊢
      intro h; apply hz; rw [h, mul_zero]
    · rw [← mul_finsum, ha2, mul_zero]

theorem aux : ¬ (type_of% @OMA.S_mo_239121.main) := by
  intro hmain
  have hclopen : IsClopen ({((0 : ℤ) : X)} : Set X) := by
    refine ⟨isClosed_singleton, ?_⟩
    rw [OnePoint.isOpen_iff_of_notMem (by simp)]
    exact isOpen_discrete _
  have key := hmain X H mu chi continuous_of_discreteTopology
    (by
      intro g ψ _
      exact (g.continuous.mul ψ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    (by
      intro ψ hψ
      have h0 := hψ (ψ.map (starRingEnd ℂ)) (HasCompactSupport.of_compactSpace _)
      have h1 : (fun x => (ψ.map (starRingEnd ℂ)) x * ψ x) =
          fun x => (((‖ψ x‖ ^ 2 : ℝ)) : ℂ) := by
        funext x
        simp [Complex.conj_mul']
      rw [h1, integral_complex_ofReal] at h0
      have h2 : ∫ x, ‖ψ x‖ ^ 2 ∂mu = 0 := by exact_mod_cast h0
      have hint : Integrable (fun x => ‖ψ x‖ ^ 2) mu :=
        ((ψ.continuous.norm.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hae := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).1 h2
      have hz : ∀ z : ℤ, ψ (z : X) = 0 := by
        intro z
        by_contra hne
        apply mu_pos z
        refine measure_mono_null ?_ (Filter.eventually_iff.1 hae |> fun h => by
          simpa [Filter.EventuallyEq, ae_iff] using hae)
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        simpa using hne
      have hfin := fin_ne ψ
      obtain ⟨z, hz'⟩ := hfin.infinite_compl.nonempty
      have hz2 : ψ (z : X) = ψ OnePoint.infty := by
        simpa using hz'
      ext x
      cases x with
      | none => exact (hz2.symm.trans (hz z))
      | some z => exact hz z)
    (by
      intro v _ φ hφ
      have := equi_zero φ hφ
      simp [this])
    (LocallyConstant.charFn ℂ hclopen) (HasCompactSupport.of_compactSpace _)
    (by
      intro φ hφ
      have := equi_zero φ hφ
      simp [this])
  have hP := span_PP _ key
  have h1 := hP.2
  rw [finsum_eq_single _ 0 (by
    intro z hz
    simp [FF, LocallyConstant.charFn, Set.indicator, hz])] at h1
  simp [FF, LocallyConstant.charFn, Set.indicator] at h1

end OMA.W248b

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239121.main) := OMA.W248b.aux
