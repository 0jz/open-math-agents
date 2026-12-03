import OMAStatements.S_mo_469695
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.S_mo_469695

open Polynomial

private noncomputable abbrev Qbar := ↥(algebraicClosure ℚ ℂ)

private instance : IsAlgClosure ℚ Qbar := algebraicClosure.isAlgClosure ℚ ℂ

private instance : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ
private abbrev Gamma := Qbar ≃ₐ[ℚ] Qbar

private noncomputable def conjOnComplex : ℂ ≃ₐ[ℚ] ℂ :=
  Complex.conjAe.restrictScalars ℚ

private noncomputable def conjHom : Qbar →ₐ[ℚ] Qbar :=
  (conjOnComplex.toAlgHom.comp (algebraicClosure ℚ ℂ).val).codRestrict
    (algebraicClosure ℚ ℂ).toSubalgebra
    (fun z => (map_mem_algebraicClosure_iff conjOnComplex.toAlgHom).mpr z.property)

private theorem conjHom_square (x : Qbar) : conjHom (conjHom x) = x := by
  apply Subtype.ext
  change star (star (x : ℂ)) = (x : ℂ)
  exact star_star _

private noncomputable def conjugation : Gamma :=
  AlgEquiv.ofAlgHom conjHom conjHom
    (AlgHom.ext conjHom_square) (AlgHom.ext conjHom_square)

private theorem conjugation_sq : conjugation * conjugation = 1 := by
  apply AlgEquiv.ext
  exact conjHom_square

private noncomputable def cycloField (n : ℕ) : IntermediateField ℚ Qbar :=
  IntermediateField.adjoin ℚ {x : Qbar | ∃ m ∈ ({n} : Set ℕ), m ≠ 0 ∧ x ^ m = 1}

private instance cycloField.isCyclotomic (n : ℕ) :
    IsCyclotomicExtension ({n} : Set ℕ) ℚ (cycloField n) := by
  apply IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
  intro m _ hm
  have : NeZero m := ⟨hm⟩
  have : NeZero (m : Qbar) := ⟨Nat.cast_ne_zero.mpr hm⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qbar m

private instance cycloField.isGalois (n : ℕ) : IsGalois ℚ (cycloField n) :=
  IsCyclotomicExtension.isGalois ({n} : Set ℕ) ℚ (cycloField n)

private noncomputable def cycloEquiv (n : ℕ) [NeZero n] :
    (cycloField n ≃ₐ[ℚ] cycloField n) ≃* (ZMod n)ˣ :=
  IsCyclotomicExtension.autEquivPow _ (cyclotomic.irreducible_rat (NeZero.pos n))

private noncomputable def cyclo (n : ℕ) [NeZero n] : Gamma →* (ZMod n)ˣ :=
  (cycloEquiv n).toMonoidHom.comp (AlgEquiv.restrictNormalHom (cycloField n))

private theorem cyclo_surjective (n : ℕ) [NeZero n] : Function.Surjective (cyclo n) :=
  (cycloEquiv n).surjective.comp (AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := ↥(cycloField n)) (E := Qbar))

private theorem continuous_cyclo (n : ℕ) [NeZero n] [TopologicalSpace (ZMod n)ˣ] :
    Continuous (cyclo n) := by
  have := IsCyclotomicExtension.finiteDimensional ({n} : Set ℕ) ℚ (cycloField n)
  exact (continuous_of_discreteTopology (f := cycloEquiv n)).comp
    (@InfiniteGalois.restrictNormalHom_continuous ℚ Qbar _ _ _ (cycloField n)
      (cycloField.isGalois n).to_normal)

private theorem cyclo_four_conjugation : cyclo 4 conjugation ≠ 1 := by
  intro h
  have hrest : AlgEquiv.restrictNormalHom (cycloField 4) conjugation = 1 :=
    (cycloEquiv 4).injective (h.trans (map_one _).symm)
  have hInt : IsIntegral ℚ Complex.I := by
    refine ⟨X ^ 4 - 1, ?_, ?_⟩
    · exact monic_X_pow_sub_C 1 (by decide)
    · simp [Complex.isPrimitiveRoot_I.pow_eq_one]
  let i : Qbar := ⟨Complex.I, mem_algebraicClosure_iff'.mpr hInt⟩
  have hi : i ^ 4 = 1 := by
    apply Subtype.ext
    exact Complex.isPrimitiveRoot_I.pow_eq_one
  have himem : i ∈ cycloField 4 :=
    IntermediateField.subset_adjoin ℚ _ ⟨4, Set.mem_singleton _, by decide, hi⟩
  let i' : cycloField 4 := ⟨i, himem⟩
  have he := AlgEquiv.restrictNormal_commutes conjugation (cycloField 4) i'
  change conjugation.restrictNormal (cycloField 4) = 1 at hrest
  rw [hrest] at he
  have he' : Complex.I = star Complex.I := congrArg Subtype.val he
  have him : (1 : ℝ) = -1 := by simpa using congrArg Complex.im he'
  norm_num at him

private abbrev A := Coefficients 2

private theorem add_self_two (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private def rotation : Multiplicative (AddAut A) := Multiplicative.ofAdd {
  toFun x := (x.2, x.1 + x.2)
  invFun x := (x.1 + x.2, x.1)
  left_inv x := by
    apply Prod.ext
    · change x.2 + (x.1 + x.2) = x.1
      rw [add_left_comm, add_self_two, add_zero]
    · rfl
  right_inv x := by
    apply Prod.ext
    · rfl
    · change x.1 + x.2 + x.1 = x.2
      rw [add_comm x.1 x.2, add_assoc, add_self_two, add_zero]
  map_add' x y := by
    apply Prod.ext
    · rfl
    · change (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2)
      abel }

private theorem rotation_cubed : rotation ^ 3 = 1 := by
  change (rotation ^ 3).toAdd = (1 : Multiplicative (AddAut A)).toAdd
  apply DFunLike.ext
  intro x
  apply Prod.ext
  · change x.2 + (x.1 + x.2) = x.1
    rw [add_left_comm, add_self_two, add_zero]
  · change x.1 + x.2 + (x.2 + (x.1 + x.2)) = x.2
    linear_combination add_self_two x.1 + add_self_two x.2

private def exponentSeven (u : ZMod 7) : ZMod 3 :=
  if u ^ 2 = 1 then 0 else if u ^ 2 = 2 then 1 else 2

private theorem exponentSeven_mul : ∀ a b : ZMod 7, a ≠ 0 → b ≠ 0 →
    exponentSeven (a * b) = exponentSeven a + exponentSeven b := by decide

private def characterSeven : (ZMod 7)ˣ →* Multiplicative (ZMod 3) where
  toFun u := Multiplicative.ofAdd (exponentSeven u.val)
  map_one' := by decide
  map_mul' u v := by
    have : Fact (1 < 7) := ⟨by decide⟩
    exact exponentSeven_mul _ _ (Units.ne_zero u) (Units.ne_zero v)

private def exponentFour (u : ZMod 4) : ZMod 2 :=
  if u = 1 then 0 else 1

private theorem exponentFour_mul : ∀ a b : ZMod 4, a.val.Coprime 4 → b.val.Coprime 4 →
    exponentFour (a * b) = exponentFour a + exponentFour b := by decide

private def characterFour : (ZMod 4)ˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (exponentFour u.val)
  map_one' := by decide
  map_mul' u v := exponentFour_mul _ _ (ZMod.val_coe_unit_coprime u) (ZMod.val_coe_unit_coprime v)

private def rotationLiftInput : {f : ℤ →+ AddAut A // f 3 = 0} :=
  ⟨zmultiplesHom (AddAut A) rotation.toAdd, by
    change rotation ^ (3 : ℤ) = 1
    simpa using rotation_cubed⟩

private def rotationMap : Multiplicative (ZMod 3) →* Multiplicative (AddAut A) :=
  (ZMod.lift 3 rotationLiftInput).toMultiplicative

private theorem rotationMap_int (i : ℤ) :
    rotationMap (Multiplicative.ofAdd (i : ZMod 3)) = rotation ^ i :=
  ZMod.lift_coe 3 rotationLiftInput i

private def v : A := (1, 0)

private theorem residuesThree : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

private theorem rotationMap_ker (x : Multiplicative (ZMod 3)) :
    rotationMap x = 1 ↔ x = 1 := by
  constructor
  · intro h
    have ha := DFunLike.congr_fun (congrArg Multiplicative.toAdd h) v
    change (rotationMap (Multiplicative.ofAdd x.toAdd)).toAdd v = v at ha
    change x.toAdd = 0
    rcases residuesThree x.toAdd with h0 | h1 | h2
    · exact h0
    · rw [h1] at ha
      change (rotationMap (Multiplicative.ofAdd (((1 : ℤ) : ZMod 3)))).toAdd v = v at ha
      rw [rotationMap_int, zpow_one] at ha
      exact False.elim ((by decide : (0 : ZMod 2) ≠ 1) (congrArg Prod.fst ha))
    · rw [h2] at ha
      change (rotationMap (Multiplicative.ofAdd (((2 : ℤ) : ZMod 3)))).toAdd v = v at ha
      rw [rotationMap_int, zpow_ofNat, pow_two] at ha
      exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.snd ha))
  · rintro rfl
    exact map_one _

/-- The cubic character from the seventh cyclotomic field. -/
private noncomputable def theta : Gamma →* Multiplicative (ZMod 3) :=
  characterSeven.comp (cyclo 7)

/-- The quadratic character of the extension obtained by adjoining the imaginary unit. -/
private noncomputable def chi : Gamma →* Multiplicative (ZMod 2) :=
  characterFour.comp (cyclo 4)

private noncomputable def rho : Gamma →* Multiplicative (AddAut A) :=
  rotationMap.comp theta

private theorem rho_ker : rho.ker = theta.ker := by
  ext x
  exact rotationMap_ker (theta x)

private theorem theta_surjective : Function.Surjective theta := by
  intro z
  suffices ∃ u : (ZMod 7)ˣ, characterSeven u = z by
    obtain ⟨u, rfl⟩ := this
    obtain ⟨g, rfl⟩ := cyclo_surjective 7 u
    exact ⟨g, rfl⟩
  change ∃ u : (ZMod 7)ˣ, characterSeven u = Multiplicative.ofAdd z.toAdd
  rcases residuesThree z.toAdd with h0 | h1 | h2
  · rw [h0]
    exact ⟨1, by decide⟩
  · rw [h1]
    exact ⟨ZMod.unitOfCoprime 3 (by decide), by decide⟩
  · rw [h2]
    exact ⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩

private theorem rho_ker_open : IsOpen (rho.ker : Set Gamma) := by
  rw [rho_ker]
  let : TopologicalSpace (ZMod 7)ˣ := ⊥
  let : DiscreteTopology (ZMod 7)ˣ := ⟨rfl⟩
  change IsOpen (cyclo 7 ⁻¹' {u | characterSeven u = 1})
  exact (continuous_cyclo 7).isOpen_preimage _ (isOpen_discrete _)

private theorem rho_ker_index : rho.ker.index = 3 := by
  rw [rho_ker, Subgroup.index]
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective theta theta_surjective).toEquiv]
  change Nat.card (ZMod 3) = 3
  simp [Nat.card_eq_fintype_card]

private theorem conjugation_mem : conjugation ∈ rho.ker := by
  rw [rho_ker]
  have ht := congrArg (fun g : Gamma => (theta g).toAdd) conjugation_sq
  have ha : (theta conjugation).toAdd + (theta conjugation).toAdd = 0 := by
    rw [map_mul, map_one] at ht
    exact ht
  exact (by decide : ∀ x : ZMod 3, x + x = 0 → x = 0) _ ha

private theorem chi_conjugation : (chi conjugation).toAdd = 1 := by
  have h : ((cyclo 4 conjugation : (ZMod 4)ˣ) : ZMod 4) ≠ 1 :=
    fun he => cyclo_four_conjugation (Units.ext he)
  exact if_neg h

private theorem chi_conjugate (s t : Gamma) :
    chi (s * t * s⁻¹) = chi t := by
  simp [mul_assoc]

/-- The square of the restricted quadratic character with coefficients in the vector v. -/
private noncomputable def localCocycle : C(rho.ker × rho.ker, A) where
  toFun p := ((chi p.1.val).toAdd * (chi p.2.val).toAdd, 0)
  continuous_toFun := by
    let : TopologicalSpace (ZMod 4)ˣ := ⊥
    let : DiscreteTopology (ZMod 4)ˣ := ⟨rfl⟩
    exact (continuous_of_discreteTopology
      (f := fun p : (ZMod 4)ˣ × (ZMod 4)ˣ =>
        ((characterFour p.1).toAdd * (characterFour p.2).toAdd, (0 : ZMod 2)))).comp
      (((continuous_cyclo 4).comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_cyclo 4).comp (continuous_subtype_val.comp continuous_snd)))

private theorem localCocycle_apply (x y : rho.ker) :
    localCocycle (x, y) = ((chi x.val).toAdd * (chi y.val).toAdd, 0) := rfl

private theorem localCocycle_isCocycle : IsTwoCocycle (rho.comp rho.ker.subtype) localCocycle := by
  constructor
  · intro x
    constructor
    · change ((chi 1).toAdd * (chi x.val).toAdd, (0 : ZMod 2)) = 0
      simp
    · change ((chi x.val).toAdd * (chi 1).toAdd, (0 : ZMod 2)) = 0
      simp
  · intro x y z
    have hx : rho x.val = 1 := x.property
    change localCocycle (x, y) + localCocycle (x * y, z) =
      (rho x.val).toAdd (localCocycle (y, z)) + localCocycle (x, y * z)
    rw [hx]
    apply Prod.ext
    · have hmul (a b : Gamma) :
          (chi (a * b)).toAdd = (chi a).toAdd + (chi b).toAdd := map_mul chi a b
      change (chi x.val).toAdd * (chi y.val).toAdd +
          (chi (x.val * y.val)).toAdd * (chi z.val).toAdd =
        (chi y.val).toAdd * (chi z.val).toAdd +
          (chi x.val).toAdd * (chi (y.val * z.val)).toAdd
      rw [hmul, hmul]
      ring
    · rfl

private theorem globalCocycle_conjugate {G : Type*} [Group G]
    (action : G →* Multiplicative (AddAut A)) (f : G × G → A) (hf : IsTwoCocycle action f)
    (s t u : G) (hus : u * s = s * t) (ht : t * t = 1) (hu : u * u = 1)
    (hact : action u = 1) :
    f (u, u) = (action s).toAdd (f (t, t)) := by
  have h1 := hf.2 s t t
  rw [ht, (hf.1 s).2, add_zero] at h1
  have h2 := hf.2 u s t
  rw [hus, hact] at h2
  have h3 := hf.2 u u s
  rw [hus, hu, (hf.1 s).1, add_zero, hact] at h3
  change f (u, s) + f (s * t, t) = f (s, t) + f (u, s * t) at h2
  change f (u, u) = f (u, s) + f (u, s * t) at h3
  apply Prod.ext
  · have h1' := congrArg Prod.fst h1
    have h2' := congrArg Prod.fst h2
    have h3' := congrArg Prod.fst h3
    simp only [Prod.fst_add] at *
    linear_combination h3' - h2' + h1' +
      add_self_two (f (u, s)).1 - add_self_two (f (s, t)).1
  · have h1' := congrArg Prod.snd h1
    have h2' := congrArg Prod.snd h2
    have h3' := congrArg Prod.snd h3
    simp only [Prod.snd_add] at *
    linear_combination h3' - h2' + h1' +
      add_self_two (f (u, s)).2 - add_self_two (f (s, t)).2

private theorem cocycle_value_in_kernel
    (f : C(Gamma × Gamma, A)) (hf : IsTwoCocycle rho f) (b : C(rho.ker, A))
    (hb : ∀ x y : rho.ker, localCocycle (x, y) =
      f (x.val, y.val) + (((rho.comp rho.ker.subtype) x).toAdd (b y) - b (x * y) + b x))
    (x : rho.ker) (hx : x * x = 1) (hχ : (chi x.val).toAdd = 1) :
    f (x.val, x.val) = v := by
  have hb₁ := hb 1 1
  have h1 : b 1 = 0 := by
    change b 1 = ((0 : ZMod 2), (0 : ZMod 2))
    simpa [localCocycle_apply, (hf.1 1).1] using hb₁.symm
  have hact : (rho.comp rho.ker.subtype) x = 1 := x.property
  have hh := hb x x
  rw [hx, h1, sub_zero, hact] at hh
  change localCocycle (x, x) = f (x.val, x.val) + (b x + b x) at hh
  have hbb : b x + b x = 0 :=
    Prod.ext (add_self_two _) (add_self_two _)
  rw [hbb, add_zero] at hh
  simpa [localCocycle_apply, v, hχ] using hh.symm

end OMA.S_mo_469695

open OMA.S_mo_469695 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469695.main) := by
  intro claimed
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hIndex : Nat.Coprime rho.ker.index 2 := by
    rw [rho_ker_index]
    decide
  have hRelIndex : ∃ n : ℕ, (rho.ker.subgroupOf rho.ker).index = 2 ^ n :=
    ⟨0, by rw [Subgroup.subgroupOf_self, Subgroup.index_top, pow_zero]⟩
  obtain ⟨f, hf, b, hb⟩ :=
    (claimed ℚ Qbar 2 rho rho.ker rho_ker_open le_rfl hIndex hRelIndex).2
      localCocycle localCocycle_isCocycle
  obtain ⟨s, hs⟩ := theta_surjective (Multiplicative.ofAdd 1)
  let t : rho.ker := ⟨conjugation, conjugation_mem⟩
  let u : rho.ker := ⟨s * conjugation * s⁻¹, by
    show rho (s * conjugation * s⁻¹) = 1
    have ht : rho conjugation = 1 := conjugation_mem
    simp [ht]⟩
  have htsq : t * t = 1 := Subtype.ext conjugation_sq
  have hus : u.val * s = s * t.val := by
    change s * conjugation * s⁻¹ * s = s * conjugation
    group
  have husq : u * u = 1 := by
    apply Subtype.ext
    change (s * conjugation * s⁻¹) * (s * conjugation * s⁻¹) = 1
    calc
      _ = s * (conjugation * conjugation) * s⁻¹ := by group
      _ = 1 := by rw [conjugation_sq]; simp
  have hχu : (chi u.val).toAdd = 1 := by
    change (chi (s * conjugation * s⁻¹)).toAdd = 1
    rw [chi_conjugate, chi_conjugation]
  have h := globalCocycle_conjugate rho f hf s t.val u.val hus
    (congrArg Subtype.val htsq) (congrArg Subtype.val husq) u.property
  rw [cocycle_value_in_kernel f hf b hb t htsq chi_conjugation,
    cocycle_value_in_kernel f hf b hb u husq hχu] at h
  have hrotate : rho s = rotation := by
    change rotationMap (theta s) = rotation
    rw [hs]
    change rotationMap (Multiplicative.ofAdd (((1 : ℤ) : ZMod 3))) = rotation
    rw [rotationMap_int, zpow_one]
  rw [hrotate] at h
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.fst h)
