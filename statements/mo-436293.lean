import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.GroupTheory.Perm.Sign

/-!
# Jucys-Murphy elements and permutation modules

Source: https://mathoverflow.net/questions/436293

For every partition of $n$, represented by its Young diagram, the complex permutation
module on its tabloids has a joint eigenbasis for the Jucys–Murphy operators. The basis
is indexed by joint eigenvalue tuples and basis indices within their joint eigenspaces.
Projecting any basis, including the tabloid basis or a basis from James’s decomposition,
onto a joint eigenspace gives a spanning family for it.

James's map for a semistandard tableau takes a source tabloid to the sum of target
tabloids with the specified row multiplicities. The semistandard homomorphism is its
restriction to the polytabloid span. Each semistandard homomorphism takes a joint
eigenvector to the same joint eigenspace in the target. The ambient tableau map
commutes with the joint spectral projections, so the projected vectors of James's
basis can be computed by projecting their source vectors first.
-/

namespace OMA.S_mo_436293

open scoped BigOperators DirectSum
open Module.End

noncomputable section

abbrev Shape (n : ℕ) := {ν : YoungDiagram // ν.cells.card = n}

abbrev Cell {n : ℕ} (ν : Shape n) := {c // c ∈ ν.val.cells}

abbrev Tableau {n : ℕ} (ν : Shape n) := Cell ν ≃ Fin n

def rows {n : ℕ} {ν : Shape n} (t : Tableau ν) : Fin n → ℕ :=
  fun i => (t.symm i).val.1

def Tabloid {n : ℕ} (ν : Shape n) := Set.range (@rows n ν)

instance {n : ℕ} {ν : Shape n} : Fintype (Tabloid ν) :=
  (Set.finite_range (@rows n ν)).fintype

instance {n : ℕ} {ν : Shape n} : DecidableEq (Tabloid ν) := Classical.decEq _

abbrev PermutationModule {n : ℕ} (ν : Shape n) := EuclideanSpace ℂ (Tabloid ν)

def tableauTabloid {n : ℕ} {ν : Shape n} (t : Tableau ν) : Tabloid ν :=
  ⟨rows t, t, rfl⟩

def tabloidVector {n : ℕ} {ν : Shape n} (t : Tabloid ν) : PermutationModule ν :=
  PiLp.single 2 t 1

def relabel {n : ℕ} {ν : Shape n} (σ : Equiv.Perm (Fin n)) (t : Tabloid ν) :
    Tabloid ν :=
  ⟨fun i => t.val (σ.symm i), by
    obtain ⟨s, hs⟩ := t.property
    refine ⟨s.trans σ, ?_⟩
    rw [← hs]
    rfl⟩

def permutationAction {n : ℕ} (ν : Shape n) (σ : Equiv.Perm (Fin n)) :
    Module.End ℂ (PermutationModule ν) where
  toFun v := WithLp.toLp 2 (fun t => v (relabel σ.symm t))
  map_add' v w := by rfl
  map_smul' a v := by rfl

def jucysMurphy {n : ℕ} (ν : Shape n) (i : Fin n) :
    Module.End ℂ (PermutationModule ν) :=
  ∑ j : {j : Fin n // j < i}, permutationAction ν (Equiv.swap j.val i)

def joint {n : ℕ} (ν : Shape n) (a : Fin n → ℂ) :
    Submodule ℂ (PermutationModule ν) :=
  ⨅ i, eigenspace (jucysMurphy ν i) (a i)

open Classical in
def project {n : ℕ} {ν : Shape n} (h : DirectSum.IsInternal (joint ν))
    (a : Fin n → ℂ) : Module.End ℂ (PermutationModule ν) :=
  (joint ν a).subtype ∘ₗ
    DirectSum.component ℂ (Fin n → ℂ) (fun b => joint ν b) a ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (joint ν)) h).symm.toLinearMap

def columnPermutations {n : ℕ} (ν : Shape n) : Finset (Equiv.Perm (Cell ν)) :=
  Finset.univ.filter fun σ => ∀ c, (σ c).val.2 = c.val.2

def polytabloid {n : ℕ} {ν : Shape n} (t : Tableau ν) : PermutationModule ν :=
  ∑ σ ∈ columnPermutations ν,
    (↑(Equiv.Perm.sign σ) : ℤ) • tabloidVector (tableauTabloid (σ.trans t))

def specht {n : ℕ} (ν : Shape n) : Submodule ℂ (PermutationModule ν) :=
  Submodule.span ℂ (Set.range (@polytabloid n ν))

def HasContent {n : ℕ} {μ : Shape n} (ν : Shape n)
    (T : SemistandardYoungTableau μ.val) : Prop :=
  ∀ j, (μ.val.cells.filter fun c => T c.1 c.2 = j).card = ν.val.rowLen j

def rowCounts {n : ℕ} {μ ν : Shape n} (s : Tabloid μ) (t : Tabloid ν)
    (i j : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin n => s.val a = i ∧ t.val a = j).card

def tableauRowCounts {n : ℕ} {μ : Shape n}
    (T : SemistandardYoungTableau μ.val) (i j : ℕ) : ℕ :=
  (μ.val.cells.filter fun c => c.1 = i ∧ T c.1 c.2 = j).card

open Classical in
def jamesMap {n : ℕ} {μ ν : Shape n} (T : SemistandardYoungTableau μ.val) :
    PermutationModule μ →ₗ[ℂ] PermutationModule ν where
  toFun v := WithLp.toLp 2 (fun t => ∑ s : Tabloid μ,
    if ∀ i j, rowCounts s t i j = tableauRowCounts T i j then v s else 0)
  map_add' v w := by
    apply PiLp.ext
    intro t
    simp only [PiLp.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : ∀ i j, rowCounts s t i j = tableauRowCounts T i j <;> simp [hs]
  map_smul' a v := by
    apply PiLp.ext
    intro t
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : ∀ i j, rowCounts s t i j = tableauRowCounts T i j <;> simp [hs]

def jamesHom {n : ℕ} {μ ν : Shape n} (T : SemistandardYoungTableau μ.val) :
    specht μ →ₗ[ℂ] PermutationModule ν :=
  jamesMap T ∘ₗ (specht μ).subtype

open Classical in
theorem main :
    ∀ n : ℕ, ∃ h : ∀ ν : Shape n, DirectSum.IsInternal (joint ν),
      (∀ ν : Shape n,
        ∃ B : Module.Basis (Σ a : Fin n → ℂ, Fin (Module.finrank ℂ (joint ν a)))
            ℂ (PermutationModule ν),
          ∀ a j i, jucysMurphy ν i (B ⟨a, j⟩) = a i • B ⟨a, j⟩) ∧
      (∀ (ν : Shape n) (a : Fin n → ℂ) (ι : Type)
          (B : Module.Basis ι ℂ (PermutationModule ν)),
        Submodule.span ℂ (Set.range fun i => project (h ν) a (B i)) = joint ν a) ∧
      (∀ (μ ν : Shape n) (T : SemistandardYoungTableau μ.val), HasContent ν T →
        ∀ (a : Fin n → ℂ) (v : specht μ),
          ((v : PermutationModule μ) ∈ joint μ a → jamesHom T v ∈ joint ν a) ∧
          project (h ν) a (jamesHom T v) = jamesMap T (project (h μ) a v)) := by
  sorry

end

end OMA.S_mo_436293
