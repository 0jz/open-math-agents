import OMAStatements.S_mo_301291
import Mathlib

namespace OMA.W241

open Filter Topology

theorem sm : Algebra.Smooth ℂ ((MvPolynomial (Fin 3) ℂ) ⧸ (⊥ : Ideal (MvPolynomial (Fin 3) ℂ))) := by
  have e : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ]
      ((MvPolynomial (Fin 3) ℂ) ⧸ (⊥ : Ideal (MvPolynomial (Fin 3) ℂ))) :=
    AlgEquiv.ofBijective (Ideal.Quotient.mkₐ ℂ ⊥)
      ⟨by
        rw [← AlgHom.coe_toRingHom, RingHom.injective_iff_ker_eq_bot]
        exact Ideal.mk_ker, Ideal.Quotient.mk_surjective⟩
  have : Algebra.Smooth ℂ (MvPolynomial (Fin 3) ℂ) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_equiv e

noncomputable def rf (z : Fin 3 → ℂ) : Fin (2 * 3) → ℝ := fun i =>
  if i.val % 2 = 0 then (z ⟨i.val / 2, by omega⟩).re else (z ⟨i.val / 2, by omega⟩).im

noncomputable def rg (w : Fin (2 * 3) → ℝ) : Fin 3 → ℂ := fun j =>
  Complex.equivRealProdCLM.symm (w ⟨2 * j.val, by omega⟩, w ⟨2 * j.val + 1, by omega⟩)

theorem rgf (z : Fin 3 → ℂ) : rg (rf z) = z := by
  funext j
  apply Complex.ext
  · simp [rg, rf]
  · simp [rg, rf]
    rw [show (⟨(2 * (j : ℕ) + 1) / 2, by omega⟩ : Fin 3) = j from Fin.ext (by simp; omega)]

theorem rfg (w : Fin (2 * 3) → ℝ) : rf (rg w) = w := by
  funext i
  unfold rf
  split_ifs with hi
  · simp only [rg]
    have : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * 3)) = i := Fin.ext (by simp; omega)
    simp [this]
  · simp only [rg]
    have : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * 3)) = i := Fin.ext (by simp; omega)
    simp [this]

open OMA.S_mo_301291 in
theorem rdiff (s : Set (Fin 3 → ℂ)) (hs : s = Set.univ) : diffeoOn ℝ s Set.univ rf := by
  subst hs
  refine ⟨rg, fun _ _ => trivial, fun _ _ => trivial, fun z _ => rgf z, fun w _ => rfg w, ?_, ?_⟩
  · intro k
    apply ContDiff.contDiffOn
    rw [contDiff_pi]
    intro i
    unfold rf
    split_ifs
    · exact Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ _)
    · exact Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ _)
  · intro k
    apply ContDiff.contDiffOn
    rw [contDiff_pi]
    intro j
    unfold rg
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_apply ℝ ℝ _).prodMk (contDiff_apply ℝ ℝ _))

def U : Set (Fin 3 → ℂ) := {z | z 0 ≠ 0}

noncomputable def hh (z : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => if i = 0 then (z 0)⁻¹ else z i

theorem hh0 (z : Fin 3 → ℂ) : hh z 0 = (z 0)⁻¹ := by simp [hh]

theorem hhhh (z : Fin 3 → ℂ) : hh (hh z) = z := by
  funext i
  by_cases hi : i = 0
  · subst hi
    rw [hh0, hh0, inv_inv]
  · simp [hh, hi]

theorem hcd (k : ℕ) : ContDiffOn ℂ k hh U := by
  rw [contDiffOn_pi]
  intro i
  by_cases hi : i = 0
  · simp only [hh, hi, if_true]
    exact ContDiffOn.inv (contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffOn (fun z hz => hz)
  · simp only [hh, hi, if_false]
    exact (contDiff_apply ℂ ℂ i).contDiffOn

open OMA.S_mo_301291 in
theorem hdiff : diffeoOn ℂ U U hh := by
  have mt : Set.MapsTo hh U U := by
    intro z hz
    show hh z 0 ≠ 0
    rw [hh0]
    exact inv_ne_zero hz
  exact ⟨hh, mt, mt, fun z _ => hhhh z, fun z _ => hhhh z, hcd, hcd⟩

theorem Uopen : IsOpen U :=
  isOpen_ne_fun (continuous_apply 0) continuous_const

theorem Udense : Dense U := by
  have : U = (fun z : Fin 3 → ℂ => z 0) ⁻¹' ({0}ᶜ : Set ℂ) := rfl
  rw [this]
  exact (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval 0)

theorem noext (H : (Fin 3 → ℂ) → (Fin 3 → ℂ)) (hc : Continuous H) (he : Set.EqOn H hh U) :
    False := by
  have t0 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcs : Continuous (fun x : ℂ => (Pi.single 0 x : Fin 3 → ℂ)) := by
    refine continuous_pi fun i => ?_
    by_cases h : i = 0
    · subst h
      simp only [Pi.single_eq_same]
      exact continuous_id'
    · simpa [Pi.single_apply, h] using continuous_const
  have t1 : Tendsto (fun n : ℕ => (Pi.single 0 (1 / ((n : ℂ) + 1)) : Fin 3 → ℂ)) atTop
      (𝓝 (Pi.single 0 0)) :=
    (hcs.tendsto 0).comp t0
  have t2 := ((continuous_norm.comp ((continuous_apply (0 : Fin 3)).comp hc)).tendsto _).comp t1
  have e : ∀ n : ℕ, (Function.comp (fun z => ‖H z 0‖)
      (fun n : ℕ => (Pi.single 0 (1 / ((n : ℂ) + 1)) : Fin 3 → ℂ))) n = (n : ℝ) + 1 := by
    intro n
    have hn : ((n : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have hu : (Pi.single 0 (1 / ((n : ℂ) + 1)) : Fin 3 → ℂ) ∈ U := by
      show (Pi.single 0 (1 / ((n : ℂ) + 1)) : Fin 3 → ℂ) 0 ≠ 0
      simp [hn]
    simp only [Function.comp]
    rw [he hu, hh0]
    simp only [Pi.single_eq_same, one_div, inv_inv]
    have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have t3 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have t2' := t2.congr e
  exact not_tendsto_nhds_of_tendsto_atTop t3 _ t2'

end OMA.W241

theorem OMA.solution : type_of% @OMA.S_mo_301291.main := by
  intro H
  have hX : {z : Fin 3 → ℂ | ∀ p ∈ (⊥ : Ideal (MvPolynomial (Fin 3) ℂ)),
      MvPolynomial.eval z p = 0} = Set.univ := by
    ext z
    simp
  obtain ⟨H', hH', hEq⟩ := H 3 3 3 ⊥ ⊥ le_rfl Ideal.isPrime_bot Ideal.isPrime_bot
    OMA.W241.sm OMA.W241.sm ⟨OMA.W241.rf, OMA.W241.rdiff _ hX⟩ ⟨OMA.W241.rf, OMA.W241.rdiff _ hX⟩
    OMA.W241.U OMA.W241.U OMA.W241.hh (by rw [hX]; exact Set.subset_univ _)
    (by rw [hX]; exact Set.subset_univ _)
    (OMA.W241.Uopen.preimage continuous_subtype_val)
    (OMA.W241.Uopen.preimage continuous_subtype_val)
    (fun z _ => OMA.W241.Udense z) (fun z _ => OMA.W241.Udense z) OMA.W241.hdiff
  obtain ⟨g, -, -, -, -, hc, -⟩ := hH'
  have h0 := hc 0
  rw [hX] at h0
  have h0' : ContDiffOn ℂ 0 H' Set.univ := by exact_mod_cast h0
  exact OMA.W241.noext H' (contDiffOn_univ.mp h0').continuous hEq

