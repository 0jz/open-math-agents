import OMAStatements.S_mo_166228
import Mathlib

open Set
private lemma sep {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (u v : ℝ)
    (h : ∀ q ∈ S, u*q.1+v*q.2 ≥ u*p.1+v*p.2+1) : p ∉ convexHull ℝ S := by
  let T : Set (ℝ × ℝ) := {q | u*q.1+v*q.2 ≥ u*p.1+v*p.2+1}
  have hc : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    simp only [T, Set.mem_setOf_eq] at hx hy ⊢
    change u*(a*x.1+b*y.1)+v*(a*x.2+b*y.2) ≥ _
    calc
      _ = a*(u*x.1+v*x.2)+b*(u*y.1+v*y.2) := by ring
      _ ≥ a*(u*p.1+v*p.2+1)+b*(u*p.1+v*p.2+1) := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  intro hp
  have hh := convexHull_min (show S ⊆ T from h) hc hp
  simp only [T, Set.mem_setOf_eq] at hh
  linarith

private lemma betweenPts {S : Set (ℝ × ℝ)} {x y : ℝ} (h₀ : (0,y) ∈ S) (h₃ : (3,y) ∈ S) (h : 0 ≤ x) (h' : x ≤ 3) : (x,y) ∈ convexHull ℝ S := by
  have hh := convex_convexHull ℝ S (subset_convexHull ℝ S h₀) (subset_convexHull ℝ S h₃) (a := 1-x/3) (b := x/3) (by linarith) (by linarith) (by ring)
  convert hh using 1 <;> ext <;> simp <;> ring

 theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  simp [OMA.S_mo_166228.IsCorner, OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂]
  repeat' constructor
  all_goals try (apply betweenPts <;> norm_num [Prod.ext_iff])
  all_goals first | apply sep 1 1; rfl_cat | skip
  all_goals first | apply sep 1 1; intro q h; simp only [mem_diff, mem_insert_iff, mem_singleton_iff] at h; grind | apply sep (-1) 1; intro q h; simp only [mem_diff, mem_insert_iff, mem_singleton_iff] at h; grind | apply sep (-1) (-1); intro q h; simp only [mem_diff, mem_insert_iff, mem_singleton_iff] at h; grind | apply sep 1 (-1); intro q h; simp only [mem_diff, mem_insert_iff, mem_singleton_iff] at h; grind
