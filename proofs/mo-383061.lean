import OMAStatements.S_mo_383061
import Mathlib

namespace OMA.W290F

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable instance alg24 : Algebra (ZMod 4) (ZMod 2) :=
  (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAlgebra

lemma smul_eq (r : ZMod 4) (b : ZMod 2) : r • b = ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) r * b :=
  rfl

lemma key (r : ZMod 4) (b : ZMod 2) (h : 2 * r = 0) : r • b = 0 := by
  rw [smul_eq]
  revert h
  fin_cases r <;> fin_cases b <;> decide

noncomputable def pl : ZMod 2 →ₗ[ZMod 4] ZMod 4 where
  toFun x := 2 * (x.val : ZMod 4)
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide
  map_smul' r x := by
    rw [smul_eq]
    fin_cases r <;> fin_cases x <;> decide

end OMA.W290F

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory in
theorem OMA.solution : type_of% @OMA.S_mo_383061.main := by
  intro H
  let A : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 2)
  let alg : MonObj A :=
    ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of (ZMod 4) (ZMod 2))
  let p : A ⟶ 𝟙_ (ModuleCat.{0} (ZMod 4)) := ModuleCat.ofHom OMA.W290F.pl
  have hcomm : (β_ A A).hom ≫ @MonObj.mul _ _ _ A alg = @MonObj.mul _ _ _ A alg := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    change y * x = x * y
    exact mul_comm y x
  have hiso : IsIso (MonoidalClosed.curry (@MonObj.mul _ _ _ A alg ≫ p)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have two2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have four : ∀ z : ZMod 4, 2 * z = 0 → z = 0 ∨ z = 2 := by decide
    have ev : ∀ (y x : ZMod 2), ((ConcreteCategory.hom (MonoidalClosed.curry
        (@MonObj.mul _ _ _ A alg ≫ p)) y).hom x : ZMod 4) = 2 * ((x * y).val : ZMod 4) :=
      fun y x => rfl
    constructor
    · intro y1 y2 h
      have h1 := congrArg (fun g : A ⟶ 𝟙_ (ModuleCat.{0} (ZMod 4)) => (g.hom (1 : ZMod 2) : ZMod 4)) h
      rw [ev, ev] at h1
      change ZMod 2 at y1 y2
      replace h1 : (2 * (((1 : ZMod 2) * y1).val : ZMod 4)) = 2 * (((1 : ZMod 2) * y2).val : ZMod 4) := h1
      rcases two2 y1 with rfl | rfl <;> rcases two2 y2 with rfl | rfl <;> revert h1 <;> decide
    · intro g
      have hz : 2 * (g.hom (1 : ZMod 2) : ZMod 4) = 0 := by
        have t : (2 : ZMod 4) • (1 : ZMod 2) = 0 := by rw [OMA.W290F.smul_eq]; decide
        have := congrArg g.hom t
        rw [map_smul, map_zero] at this
        simpa using this
      have hg0 : (g.hom (0 : ZMod 2) : ZMod 4) = 0 := map_zero g.hom
      rcases four _ hz with h0 | h2
      · refine ⟨(0 : ZMod 2), ?_⟩
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change ZMod 2 at x
        rw [ev]
        rcases two2 x with rfl | rfl
        · rw [hg0]; rfl
        · rw [h0]; rfl
      · refine ⟨(1 : ZMod 2), ?_⟩
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change ZMod 2 at x
        rw [ev]
        rcases two2 x with rfl | rfl
        · rw [hg0]; rfl
        · rw [h2]; rfl
  obtain ⟨d, hd1, hd2⟩ := H (ModuleCat.{0} (ZMod 4)) A alg p hcomm hiso
  have hc := d.counit_comul
  have h2 := congrArg (fun f => f ≫ (λ_ A).hom) hc
  simp only [Category.assoc, Iso.inv_hom_id] at h2
  have h3 := congrArg (fun f => f.hom (1 : ZMod 2)) h2
  have hz : ∀ t : (A ⊗ A : ModuleCat.{0} (ZMod 4)),
      (d.counit ▷ A ≫ (λ_ A).hom).hom t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change ((show ZMod 4 from d.counit.hom a) • (show ZMod 2 from b)) = (0 : ZMod 2)
      apply OMA.W290F.key
      have two : ∀ z : ZMod 2, (2 : ZMod 4) • z = 0 := by
        intro z; rw [OMA.W290F.smul_eq]; fin_cases z <;> decide
      have h := congrArg d.counit.hom (two a)
      rw [map_smul, map_zero] at h
      simpa using h
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  rw [ModuleCat.comp_apply, hz] at h3
  exact absurd h3 (by decide)
