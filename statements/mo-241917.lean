import Mathlib
/-! # Method of characteristic for a system of first order PDEs
https://mathoverflow.net/questions/241917 -/
namespace OMA.S_mo_241917
abbrev Field := ℝ × ℝ → ℝ
noncomputable def transport (u : Field) (a t : ℝ) :=
  fderiv ℝ u (a,t) (0,1) + fderiv ℝ u (a,t) (1,0)
def along (u : Field) (x t : ℝ) := u (x+t,t)
theorem main : ∀ (S I L lam : Field) (eta r s₀ i₀ l₀ : ℝ),
  Differentiable ℝ S → Differentiable ℝ I → Differentiable ℝ L →
  (((∀ a t : ℝ, 0 ≤ a → 0 ≤ t →
    transport S a t = -lam (a,t)*S (a,t) ∧
    transport I a t = lam (a,t)*S (a,t)-eta*I (a,t)+r*L (a,t) ∧
    transport L a t = eta*I (a,t)-r*L (a,t)) ∧
    (∀ t : ℝ, 0 ≤ t → S (0,t)=1 ∧ I (0,t)=0 ∧ L (0,t)=0) ∧
    (∀ a : ℝ, 0 ≤ a → S (a,0)=s₀ ∧ I (a,0)=i₀ ∧ L (a,0)=l₀)) ↔
   ((∀ x t : ℝ, 0 ≤ x+t → 0 ≤ t →
    HasDerivAt (along S x) (-along lam x t * along S x t) t ∧
    HasDerivAt (along I x) (along lam x t * along S x t - eta*along I x t + r*along L x t) t ∧
    HasDerivAt (along L x) (eta*along I x t - r*along L x t) t) ∧
    (∀ t : ℝ, 0 ≤ t → along S (-t) t=1 ∧ along I (-t) t=0 ∧ along L (-t) t=0) ∧
    (∀ x : ℝ, 0 ≤ x → along S x 0=s₀ ∧ along I x 0=i₀ ∧ along L x 0=l₀) ∧
    (∀ x t : ℝ, 0 ≤ x+t → 0 ≤ t →
      let b := max 0 (-x)
      let N := if 0 ≤ x then s₀+i₀+l₀ else 1
      let v := if 0 ≤ x then l₀ else 0
      let w := fun z : ℝ => Real.exp ((eta+r)*z)
      let ans := (w b*v + ∫ z in b..t, w z*(eta*(N-along S x z))) / w t
      along L x t = ans ∧ along I x t = N-along S x t-ans))) := by sorry
end OMA.S_mo_241917
