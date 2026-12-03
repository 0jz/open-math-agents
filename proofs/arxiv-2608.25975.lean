import OMAStatements.S_arxiv_2608_25975
import Mathlib

open OMA.S_arxiv_2608_25975

private lemma clearD {a b c d e f : ℤ} {x y : ℚ} (h : conic a b c d e f x y = 0) : ∃ X Y U : ℤ, U ≠ 0 ∧ hom a b c d e f X Y U = 0 := by
  refine ⟨x.num * y.den, y.num * x.den, (x.den : ℤ) * y.den, mul_ne_zero (by exact_mod_cast x.den_nz) (by exact_mod_cast y.den_nz), ?_⟩
  unfold hom
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [← x.mul_den_eq_num, ← y.mul_den_eq_num]
  unfold conic at h
  linear_combination ((x.den : ℚ) * y.den)^2 * h

private lemma liftPoint {a b c d e f : ℤ} (hd : (!![2*a,b,d;b,2*c,e;d,e,2*f]).det ≠ 0) {x y u : ℚ} (hn : (x,y,u) ≠ (0,0,0)) (h : hom a b c d e f x y u = 0) : ∃ X Y : ℚ, conic a b c d e f X Y = 0 := by
  unfold hom at h
  by_cases hu : u = 0
  · subst u
    simp at h
    have line (p q : ℚ) (hnz : 2*a*x*p + b*y*p + b*x*q + 2*c*y*q + d*x + e*y ≠ 0) : ∃ X Y : ℚ, conic a b c d e f X Y = 0 := by
      let t := -conic a b c d e f p q / (2*a*x*p + b*y*p + b*x*q + 2*c*y*q + d*x + e*y)
      refine ⟨p+t*x,q+t*y,?_⟩
      have ht : t * (2*a*x*p + b*y*p + b*x*q + 2*c*y*q + d*x + e*y) = -conic a b c d e f p q := div_mul_cancel₀ _ hnz
      unfold conic at ht ⊢
      linear_combination t^2*h + ht
    by_contra bad
    have hz (p q : ℚ) : 2*a*x*p + b*y*p + b*x*q + 2*c*y*q + d*x + e*y = 0 := by
      by_contra hh
      exact bad (line p q hh)
    have H := hz 0 0
    have A := hz 1 0
    have B := hz 0 1
    simp at H A B
    simp [Matrix.det_fin_three] at hd
    let D : ℚ := 2*a*(2*c)*(2*f)-2*a*e*e-b*b*(2*f)+b*e*d+d*b*e-d*(2*c)*d
    have hD : D ≠ 0 := by dsimp [D]; exact_mod_cast hd
    have hx : D*x = 0 := by
      dsimp [D]
      linear_combination (2*(c:ℚ)*(2*f)-e*e)*(A-H) + (d*(e:ℚ)-b*(2*f))*(B-H) + (b*(e:ℚ)-2*c*d)*H
    have hy : D*y = 0 := by
      dsimp [D]
      linear_combination (d*(e:ℚ)-b*(2*f))*(A-H) + (2*(a:ℚ)*(2*f)-d*d)*(B-H) + (b*(d:ℚ)-2*a*e)*H
    exact hn (by rw [ (mul_eq_zero.mp hx).resolve_left hD, (mul_eq_zero.mp hy).resolve_left hD])
  · refine ⟨x/u,y/u,?_⟩
    unfold conic
    field_simp [hu]
    linear_combination h

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25975.main := by
  intro a b c d e f _ hd
  have toInt : (∃ x y, conic a b c d e f x y = 0) → ∃ x y u : ℤ, (x,y,u) ≠ (0,0,0) ∧ hom a b c d e f x y u = 0 := by
    rintro ⟨x,y,h⟩
    obtain ⟨X,Y,U,hU,h⟩ := clearD h
    exact ⟨X,Y,U,fun he => hU (congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) he),h⟩
  have toRat : (∃ x y u : ℤ, (x,y,u) ≠ (0,0,0) ∧ hom a b c d e f x y u = 0) → ∃ x y u : ℚ, (x,y,u) ≠ (0,0,0) ∧ hom a b c d e f x y u = 0 := by
    rintro ⟨x,y,u,hn,h⟩
    refine ⟨x,y,u,?_,?_⟩
    · simpa using hn
    · unfold hom at *
      exact_mod_cast h
  have back : (∃ x y u : ℚ, (x,y,u) ≠ (0,0,0) ∧ hom a b c d e f x y u = 0) → ∃ x y, conic a b c d e f x y = 0 := by
    rintro ⟨x,y,u,hn,h⟩
    exact liftPoint hd hn h
  refine ⟨⟨toInt,back ∘ toRat⟩,⟨toRat,toInt ∘ back⟩,?_⟩
  rintro ⟨x,y,h⟩
  exact clearD h
