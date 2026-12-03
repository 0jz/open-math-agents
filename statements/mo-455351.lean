import Mathlib

/-! # Smoothness of locus of triples in Nakajima's notes
https://mathoverflow.net/questions/455351

Regular-level-set criterion in the auxiliary covector presentation. Cyclicity is the open rank condition on the columns of monomial vectors. The auxiliary polynomial equations have independent differentials, and on this open set their zero locus is exactly the given reduced locus embedded with zero auxiliary coordinate.
-/
namespace OMA.S_mo_455351
open Matrix
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev V (n : ℕ) := Fin n → ℂ
def Cyclic {n : ℕ} (A B : M n) (v : V n) : Prop :=
  Submodule.span ℂ (Set.range fun p : ℕ × ℕ => (A ^ p.1 * B ^ p.2) *ᵥ v) = ⊤
theorem main : ∀ (n : ℕ) (_ : 0 < n) (A B : M n) (v : V n), Cyclic A B v →
    (∀ j : V n, A * B - B * A = vecMulVec v j ↔ A * B = B * A ∧ j = 0) ∧
    (A * B = B * A → ∀ T : M n, ∃ X Y : M n, ∃ k : V n,
      X * B - B * X + (A * Y - Y * A) - vecMulVec v k = T) := by sorry
end OMA.S_mo_455351
