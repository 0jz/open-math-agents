import Mathlib

/-!
# Deformation of the Hochschild-Kostant-Rosenberg isomorphism for universal enveloping algebra

Source: https://mathoverflow.net/questions/324782
Credit: @bufoproover

Let G be a Lie algebra over a field K of characteristic zero, with no
finite-dimensionality assumption. Write U and S for its universal enveloping
algebra and symmetric algebra. Let ι : U → S be the inverse of PBW
symmetrization: the symmetrization of a product of m linear generators is
the average of their m! ordered products in U, counting permutations of
positions even when some generators coincide.

Use the unnormalized Hochschild complex over K. A degree n pure tensor
has factors a₀ through aₙ. Its boundary multiplies adjacent factors in
order with sign (-1)^i for the pair at positions i and i+1, then adds the
cyclic term with sign (-1)^n and first factor aₙa₀. The fixed PBW–HKR map F
applies ι to each factor and sends the result to
ι(a₀) dι(a₁) ∧ ⋯ ∧ dι(aₙ) divided by n!, where d is the universal Kähler
derivation over K. These values uniquely specify F by linearity. Ordered
products and wedges use increasing index order, and empty products are units.

Does there exist a K-linear differential D on Ω*(S) for which this fixed
F intertwines the Hochschild boundary and D, and whose leading filtration
term is the Lie derivative for the Poisson–Kirillov bracket? The statement
asserts the expected affirmative answer. The differential lowers form
degree by one and squares to zero; both boundaries are zero out of degree
zero. It suffices to check the intertwining identity on every pure tensor.

The chain filtration uses the sum of the PBW degrees of the factors.
On forms each linear generator x and its differential dx have filtration
degree one. In each form degree the filtration at p is the K-span of
monomial forms of total degree at most p, and is zero for negative p.
The Poisson–Kirillov bracket extends the bracket of linear generators by
the Leibniz rule. The Lie derivative uses the sign sending f dg to {f,g}:
for zero-based wedge positions it takes the coefficient bracket with the
i-th generator with sign (-1)^i and omits that differential; the pair
i < j contributes the differential of the bracket in front of the
remaining wedge, with sign (-1)^(i+j). On each monomial form of total
degree p, D minus this Lie derivative must belong to filtration p-2.
-/

namespace OMA.S_mo_324782

open scoped BigOperators

variable (K : Type*) [Field K] (G : Type*) [LieRing G] [LieAlgebra K G]

abbrev U := UniversalEnvelopingAlgebra K G

abbrev S := SymmetricAlgebra K G

abbrev FormAlgebra := ExteriorAlgebra (S K G) (KaehlerDifferential K (S K G))

abbrev ExteriorDegree (n : ℕ) :=
  ↥(ExteriorAlgebra.exteriorPower (S K G) n (KaehlerDifferential K (S K G)))

abbrev Forms (n : ℕ) := RestrictScalars K (S K G) (ExteriorDegree K G n)

abbrev Chains (n : ℕ) := PiTensorProduct K (fun _ : Fin (n + 1) => U K G)

noncomputable def formValue {n : ℕ} (ω : Forms K G n) : FormAlgebra K G :=
  (show ExteriorDegree K G n from ω).val

noncomputable def symmetricMonomial {m : ℕ} (a : Fin m → G) : S K G :=
  ∏ i : Fin m, SymmetricAlgebra.ι K G (a i)

def IsPBW (e : U K G ≃ₗ[K] S K G) : Prop := by
  classical
  exact ∀ (m : ℕ) (a : Fin m → G),
    e.symm (symmetricMonomial K G a) =
      ((m.factorial : K)⁻¹) •
        (∑ σ : Equiv.Perm (Fin m),
          (List.ofFn (fun i : Fin m => UniversalEnvelopingAlgebra.ι K (a (σ i)))).prod)

noncomputable def pureChain {n : ℕ} (a : Fin (n + 1) → U K G) : Chains K G n :=
  PiTensorProduct.tprod K a

noncomputable def hochschildBoundaryOnPure {n : ℕ}
    (a : Fin (n + 2) → U K G) : Chains K G n :=
  (∑ i : Fin (n + 1),
    ((-1 : K) ^ i.val) •
      pureChain K G (n := n) (fun j =>
        if j < i then a j.castSucc
        else if j = i then a j.castSucc * a j.succ
        else a j.succ)) +
  ((-1 : K) ^ (n + 1)) •
    pureChain K G (n := n)
      (Fin.cons (a (Fin.last (n + 1)) * a 0)
        (fun j : Fin n => a j.succ.castSucc))

noncomputable def hkrOnPure (e : U K G ≃ₗ[K] S K G) {n : ℕ}
    (a : Fin (n + 1) → U K G) : Forms K G n :=
  show ExteriorDegree K G n from
    (algebraMap K (S K G) ((n.factorial : K)⁻¹) * e (a 0)) •
      exteriorPower.ιMulti (S K G) n
        (fun i : Fin n => KaehlerDifferential.D K (S K G) (e (a i.succ)))

noncomputable def monomialForm {m n : ℕ} (a : Fin m → G) (x : Fin n → G) :
    Forms K G n :=
  show ExteriorDegree K G n from
    symmetricMonomial K G a •
      exteriorPower.ιMulti (S K G) n
        (fun i : Fin n => KaehlerDifferential.D K (S K G) (SymmetricAlgebra.ι K G (x i)))

noncomputable def formFiltration (n : ℕ) (p : ℤ) :
    Submodule K (RestrictScalars K (S K G) (FormAlgebra K G)) :=
  Submodule.span K
    {z | ∃ (m : ℕ) (a : Fin m → G) (x : Fin n → G),
      (m : ℤ) + (n : ℤ) ≤ p ∧
        (show FormAlgebra K G from z) = formValue K G (monomialForm K G a x)}

noncomputable def poissonBoundaryOnMonomial {m n : ℕ}
    (a : Fin m → G) (x : Fin (n + 1) → G) : FormAlgebra K G :=
  let dgen := fun v : G =>
    ExteriorAlgebra.ι (S K G)
      (KaehlerDifferential.D K (S K G) (SymmetricAlgebra.ι K G v))
  let wedge := fun keep : Fin (n + 1) → Bool =>
    (((List.ofFn (fun i : Fin (n + 1) => i)).filter keep).map (fun i => dgen (x i))).prod
  (∑ i : Fin (n + 1),
    (((-1 : S K G) ^ i.val) *
      (∑ t : Fin m, SymmetricAlgebra.ι K G ⁅a t, x i⁆ *
        ∏ s ∈ (Finset.univ : Finset (Fin m)).erase t, SymmetricAlgebra.ι K G (a s))) •
      wedge (fun j => decide (j ≠ i))) +
  (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if i < j then
      (((-1 : S K G) ^ (i.val + j.val)) * symmetricMonomial K G a) •
        (dgen ⁅x i, x j⁆ * wedge (fun l => decide (l ≠ i ∧ l ≠ j)))
    else 0)

theorem main :
    ∀ [CharZero K] (e : U K G ≃ₗ[K] S K G), IsPBW K G e →
      ∃ (F : (n : ℕ) → Chains K G n →ₗ[K] Forms K G n)
        (D : (n : ℕ) → Forms K G (n + 1) →ₗ[K] Forms K G n),
        (∀ (n : ℕ) (a : Fin (n + 1) → U K G),
          F n (pureChain K G a) = hkrOnPure K G e a) ∧
        (∀ (n : ℕ) (ω : Forms K G (n + 2)), D n (D (n + 1) ω) = 0) ∧
        (∀ (n : ℕ) (a : Fin (n + 2) → U K G),
          D n (F (n + 1) (pureChain K G a)) =
            F n (hochschildBoundaryOnPure K G a)) ∧
        (∀ (m n : ℕ) (a : Fin m → G) (x : Fin (n + 1) → G),
          (show RestrictScalars K (S K G) (FormAlgebra K G) from
            (formValue K G (D n (monomialForm K G a x)) -
              poissonBoundaryOnMonomial K G a x : FormAlgebra K G)) ∈
            formFiltration K G n ((m : ℤ) + (n : ℤ) - 1)) := by
  sorry

end OMA.S_mo_324782
