import Mathlib

/-!
# Interesting Subgroups of $SU(2^n)$

Source: https://mathoverflow.net/questions/314750
Credit: @bufoproover

For each integer $n \geq 2$, is there a subgroup of $SU(2^n)$ isomorphic
as a group to $SU(k)$ for some integer $k \geq 2$ whose intersection
with $SU(2)^{\otimes n}$ contains only scalar multiples of the identity?
As the author clarifies in the comments, nonidentity scalar matrices
are allowed in the intersection but are not required to occur.

Here $SU(d)$ is the group of complex unitary matrices of determinant
one. The rows and columns of $SU(k)$ use the zero-based index type
`Fin k`, and those of $SU(2^n)$ use bit strings `Fin n → Fin 2`.
The fixed tensor-product subgroup consists of Kronecker products
of $n$ independently chosen matrices $U_i \in SU(2)$: the entry at
bit strings $x,y$ is the product of the entries $(U_i)_{x_i,y_i}$
over all positions $i$. The empty product is the identity. The case
$n=0$ has trivial ambient group, and for $n=1$ the tensor-product
subgroup is the entire ambient group. A solution is an injective
group homomorphism from $SU(k)$ into $SU(2^n)$ whose image meets
the fixed tensor-product subgroup only in scalar matrices.
-/

namespace OMA.S_mo_314750

open scoped BigOperators

abbrev SU (ι : Type) [Fintype ι] [DecidableEq ι] : Type := by
  first
  | haveI : Group (↥(Matrix.specialUnitaryGroup ι ℂ)) := inferInstance
    exact ↥(Matrix.specialUnitaryGroup ι ℂ)
  | let detHom : Matrix ι ι ℂ →* ℂ := by
      apply Matrix.detMonoidHom
    exact ↥((detHom.comp (Matrix.unitaryGroup ι ℂ).subtype).ker)

abbrev entries {ι : Type} [Fintype ι] [DecidableEq ι] (A : SU ι) :
    Matrix ι ι ℂ := by
  first
  | exact A.val
  | exact A.val.val

noncomputable def tensorMatrix (n : ℕ) (U : Fin n → SU (Fin 2)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of (fun x y => ∏ i : Fin n, entries (U i) (x i) (y i))

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ k : ℕ, 2 ≤ k ∧
        ∃ f : SU (Fin k) →* SU (Fin n → Fin 2),
          Function.Injective f ∧
            ∀ (A : SU (Fin k)) (U : Fin n → SU (Fin 2)),
              entries (f A) = tensorMatrix n U →
                ∃ z : ℂ, entries (f A) = Matrix.scalar (Fin n → Fin 2) z := by
  sorry

end OMA.S_mo_314750
