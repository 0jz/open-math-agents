import OMAStatements.S_mo_506793
import Mathlib
open scoped Manifold ContDiff
namespace OMA.S_mo_506793
noncomputable def altEquiv : ZMod 4 ≃ ZMod 2 × ZMod 2 := Fintype.equivOfCardEq (by simp)
noncomputable def altMul (a b : ZMod 4) : ZMod 4 := altEquiv.symm (altEquiv a + altEquiv b)
noncomputable def altInv (a : ZMod 4) : ZMod 4 := altEquiv.symm (-altEquiv a)
noncomputable def altOne : ZMod 4 := altEquiv.symm 0
noncomputable def altLaw : ContinuousFamilyOfGroupLaws (EuclideanSpace ℝ (Fin 0)) (ZMod 4) :=
  { mul := fun _ => altMul, inv := fun _ => altInv, one := fun _ => altOne
    continuous_mul := by exact continuous_of_discreteTopology
    continuous_inv := by exact continuous_of_discreteTopology
    continuous_one := by fun_prop
    mul_assoc := by intro x a b c; apply altEquiv.injective; simp [altMul, add_assoc]
    one_mul := by intro x a; apply altEquiv.injective; simp [altMul, altOne]
    mul_one := by intro x a; apply altEquiv.injective; simp [altMul, altOne]
    mul_left_inv := by intro x a; apply altEquiv.injective; simp [altMul, altInv, altOne] }
lemma alt_square (a : ZMod 4) : altMul a a = altOne := by
  apply altEquiv.injective
  simp only [altMul, altOne, Equiv.apply_symm_apply]
  exact (show ∀ z : ZMod 2 × ZMod 2, z + z = 0 by decide) _
noncomputable def altMulM (a b : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) := Multiplicative.ofAdd (altMul a.toAdd b.toAdd)
noncomputable def altInvM (a : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) := Multiplicative.ofAdd (altInv a.toAdd)
noncomputable def altOneM : Multiplicative (ZMod 4) := Multiplicative.ofAdd altOne
noncomputable def altLawM : ContinuousFamilyOfGroupLaws (EuclideanSpace ℝ (Fin 0)) (Multiplicative (ZMod 4)) :=
  { mul := fun _ => altMulM, inv := fun _ => altInvM, one := fun _ => altOneM
    continuous_mul := by exact continuous_of_discreteTopology
    continuous_inv := by exact continuous_of_discreteTopology
    continuous_one := by fun_prop
    mul_assoc := by intro x a b c; change altMul (altMul a.toAdd b.toAdd) c.toAdd = altMul a.toAdd (altMul b.toAdd c.toAdd); exact altLaw.mul_assoc x _ _ _
    one_mul := by intro x a; change altMul altOne a.toAdd = a.toAdd; exact altLaw.one_mul x _
    mul_one := by intro x a; change altMul a.toAdd altOne = a.toAdd; exact altLaw.mul_one x _
    mul_left_inv := by intro x a; change altMul (altInv a.toAdd) a.toAdd = altOne; exact altLaw.mul_left_inv x _ }
lemma alt_squareM (a : Multiplicative (ZMod 4)) : altMulM a a = altOneM := by change altMul a.toAdd a.toAdd = altOne; exact alt_square _
end OMA.S_mo_506793
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506793.main) := by
  intro H
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Multiplicative (ZMod 4)) := ChartedSpace.ofDiscreteTopology
  letI : IsManifold (𝓡 0) ∞ (Multiplicative (ZMod 4)) :=
    IsManifold.of_discreteTopology (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) (M := Multiplicative (ZMod 4)) ∞
  letI : LieGroup (𝓡 0) ∞ (Multiplicative (ZMod 4)) := by
    refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
    · exact contMDiff_of_discreteTopology (I := (𝓡 0).prod (𝓡 0)) (I' := 𝓡 0)
    · exact contMDiff_of_discreteTopology (I := 𝓡 0) (I' := 𝓡 0)
  have hh := H 0 0 (Multiplicative (ZMod 4)) OMA.S_mo_506793.altLawM
  obtain ⟨_, ⟨h, _, _, hhom⟩⟩ := hh
  let e := h 0
  obtain ⟨_, _, hm⟩ := hhom 0
  have qone := hm OMA.S_mo_506793.altOneM OMA.S_mo_506793.altOneM
  rw [show OMA.S_mo_506793.altLawM.mul 0 OMA.S_mo_506793.altOneM OMA.S_mo_506793.altOneM = OMA.S_mo_506793.altOneM by exact OMA.S_mo_506793.altLawM.mul_one 0 _] at qone
  have hone : e OMA.S_mo_506793.altOneM = 1 := by
    have q : e OMA.S_mo_506793.altOneM = e OMA.S_mo_506793.altOneM * e OMA.S_mo_506793.altOneM := by simpa [e] using qone
    exact (mul_left_cancel ((mul_one _).trans q)).symm
  let u : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
  let a : Multiplicative (ZMod 4) := e.symm u
  have ha : e a = u := by simp [a]
  have q := hm a a
  rw [show OMA.S_mo_506793.altLawM.mul 0 a a = OMA.S_mo_506793.altOneM by exact OMA.S_mo_506793.alt_squareM a, hone, ha] at q
  change (1 : Multiplicative (ZMod 4)) = u * u at q
  have hu : u * u ≠ (1 : Multiplicative (ZMod 4)) := by
    change Multiplicative.ofAdd ((1 : ZMod 4) + 1) ≠ Multiplicative.ofAdd 0
    decide
  exact hu q.symm
