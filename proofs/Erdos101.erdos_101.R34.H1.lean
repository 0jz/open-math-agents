import OMAReductions.R_Erdos101_erdos_101_R34
import Mathlib

/-!
Step Erdos101.erdos_101.R34.H1: hypothesis H1 of reduction Erdos101.erdos_101.R34 (Pappus's
hexagon theorem, in the plane and for two four-point lines of a finite set).

If `a₁, a₂, a₃` are distinct points of one line and `b₁, b₂, b₃` distinct points of another, no
point of either triple on the other line, then the three cross-joins `p₁₂ = a₁b₂ ∩ a₂b₁`,
`p₁₃ = a₁b₃ ∩ a₃b₁`, `p₂₃ = a₂b₃ ∩ a₃b₂` are collinear; the second part applies this to two
distinct lines, each with exactly four points of a finite set `S`, whose point sets are disjoint.

Proof. Write `a₃ = a₁ + s (a₂ - a₁)`, `b₃ = b₁ + u (b₂ - b₁)`, `p₁₂ = a₁ + α (b₂ - a₁)`,
`p₁₃ = a₁ + γ (b₃ - a₁)`, `p₂₃ = a₂ + ε (b₃ - a₂)`. The second line through each `p` gives, by
Cramer's rule, `α Δ₁₂ = N₁₂`, `γ Δ₁₃ = N₁₃`, `ε Δ₂₃ = N₂₃` (determinants in the coordinates
relative to `a₁`). Each `Δ` is nonzero: otherwise the two cross lines are parallel and, sharing a
point, equal, which puts `b₂` or `b₃` on the line `a₁a₂`. Then `Δ₁₂ Δ₁₃ Δ₂₃` times the signed area of
`p₁₂ p₁₃ p₂₃` is an explicit combination of the three Cramer relations (`linear_combination`,
a polynomial identity found and checked with a computer algebra system), so the area is zero.
For the second part, `a₃ ∈ line[a₁, a₂]` because all three lie on the line `L₁`, and the
disjointness of the two point sets keeps every `bᵢ` off `L₁ ⊇ line[a₁, a₂]`.
-/

namespace OMA.Erdos101R34H1Proof

open EuclideanGeometry
open scoped Classical

theorem ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i <;> simp [h0, h1]

/-- A point with zero signed area against `q₀ ≠ q₁` lies on the line `q₀ q₁`. -/
theorem mem_line_of_area {q₀ q₁ z : ℝ²} (h01 : q₀ ≠ q₁)
    (harea : (q₁ 0 - q₀ 0) * (z 1 - q₀ 1) - (q₁ 1 - q₀ 1) * (z 0 - q₀ 0) = 0) :
    ∃ r : ℝ, z = r • (q₁ -ᵥ q₀) +ᵥ q₀ := by
  by_cases ha : q₁ 0 - q₀ 0 = 0
  · have hb : q₁ 1 - q₀ 1 ≠ 0 := by
      intro hb
      exact h01 (ext2 (by linarith) (by linarith)).symm
    refine ⟨(z 1 - q₀ 1) / (q₁ 1 - q₀ 1), ext2 ?_ ?_⟩
    · simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      rw [ha] at harea ⊢
      have : z 0 - q₀ 0 = 0 := by
        rcases mul_eq_zero.1 (show (q₁ 1 - q₀ 1) * (z 0 - q₀ 0) = 0 by linarith) with h | h
        · exact absurd h hb
        · exact h
      linarith
    · simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      field_simp
      ring
  · refine ⟨(z 0 - q₀ 0) / (q₁ 0 - q₀ 0), ext2 ?_ ?_⟩
    · simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      field_simp
      ring
    · simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      field_simp
      linear_combination harea

theorem mem_affineSpan_of_area {a₁ a₂ z : ℝ²} (h : a₁ ≠ a₂)
    (harea : (a₂ 0 - a₁ 0) * (z 1 - a₁ 1) - (a₂ 1 - a₁ 1) * (z 0 - a₁ 0) = 0) :
    z ∈ line[ℝ, a₁, a₂] := by
  obtain ⟨r, hr⟩ := mem_line_of_area h harea
  rw [hr, ← AffineMap.lineMap_apply]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

theorem lineMap_coord (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t : ℝ²) i = t * (q i - p i) + p i := by
  simp [AffineMap.lineMap_apply]

/-- Pappus's identity in coordinates with `a₁` at the origin: `a₂ = (x2, y2)`, `b₁ = (u1, v1)`,
`b₂ = (u2, v2)`, `a₃ = s a₂`, `b₃ = b₁ + u (b₂ - b₁)`, and `p₁₂ = α b₂`, `p₁₃ = γ b₃`,
`p₂₃ = a₂ + ε (b₃ - a₂)` with the intersection conditions in Cramer form. -/
theorem pappus_core (x2 y2 u1 v1 u2 v2 s u b3x b3y α γ ε : ℝ)
    (hb3x : b3x = u1 + u * (u2 - u1)) (hb3y : b3y = v1 + u * (v2 - v1))
    (d12 : (u2 * (v1 - y2) - v2 * (u1 - x2)) ≠ 0) (h12 : α * (u2 * (v1 - y2) - v2 * (u1 - x2)) = (x2 * (v1 - y2) - y2 * (u1 - x2)))
    (d13 : (b3x * (v1 - s * y2) - b3y * (u1 - s * x2)) ≠ 0) (h13 : γ * (b3x * (v1 - s * y2) - b3y * (u1 - s * x2)) = (s * x2 * (v1 - s * y2) - s * y2 * (u1 - s * x2)))
    (d23 : ((b3x - x2) * (v2 - s * y2) - (b3y - y2) * (u2 - s * x2)) ≠ 0) (h23 : ε * ((b3x - x2) * (v2 - s * y2) - (b3y - y2) * (u2 - s * x2)) = ((s * x2 - x2) * (v2 - s * y2) - (s * y2 - y2) * (u2 - s * x2))) :
    (γ * b3x - α * u2) * (y2 + ε * (b3y - y2) - α * v2) -
      (γ * b3y - α * v2) * (x2 + ε * (b3x - x2) - α * u2) = 0 := by
  have key : (u2 * (v1 - y2) - v2 * (u1 - x2)) * (b3x * (v1 - s * y2) - b3y * (u1 - s * x2)) * ((b3x - x2) * (v2 - s * y2) - (b3y - y2) * (u2 - s * x2)) * ((γ * b3x - α * u2) * (y2 + ε * (b3y - y2) - α * v2) -
      (γ * b3y - α * v2) * (x2 + ε * (b3x - x2) - α * u2)) = 0 := by
    subst hb3x hb3y
    linear_combination ((x2 * v2 - y2 * u2) * ((u1 + u * (u2 - u1)) * (v1 - s * y2) - (v1 + u * (v2 - v1)) * (u1 - s * x2)) * (((u1 + u * (u2 - u1)) - x2) * (v2 - s * y2) - ((v1 + u * (v2 - v1)) - y2) * (u2 - s * x2)) + (u2 * (v1 + u * (v2 - v1)) - v2 * (u1 + u * (u2 - u1))) * (γ * ((u1 + u * (u2 - u1)) * (v1 - s * y2) - (v1 + u * (v2 - v1)) * (u1 - s * x2))) * (((u1 + u * (u2 - u1)) - x2) * (v2 - s * y2) - ((v1 + u * (v2 - v1)) - y2) * (u2 - s * x2)) + (((u1 + u * (u2 - u1)) - x2) * v2 - ((v1 + u * (v2 - v1)) - y2) * u2) * (ε * (((u1 + u * (u2 - u1)) - x2) * (v2 - s * y2) - ((v1 + u * (v2 - v1)) - y2) * (u2 - s * x2))) * ((u1 + u * (u2 - u1)) * (v1 - s * y2) - (v1 + u * (v2 - v1)) * (u1 - s * x2))) * h12 + (((u1 + u * (u2 - u1)) * y2 - (v1 + u * (v2 - v1)) * x2) * (u2 * (v1 - y2) - v2 * (u1 - x2)) * (((u1 + u * (u2 - u1)) - x2) * (v2 - s * y2) - ((v1 + u * (v2 - v1)) - y2) * (u2 - s * x2)) + (u2 * (v1 + u * (v2 - v1)) - v2 * (u1 + u * (u2 - u1))) * (x2 * (v1 - y2) - y2 * (u1 - x2)) * (((u1 + u * (u2 - u1)) - x2) * (v2 - s * y2) - ((v1 + u * (v2 - v1)) - y2) * (u2 - s * x2)) + (-((u1 + u * (u2 - u1)) * y2 - (v1 + u * (v2 - v1)) * x2)) * (ε * (((u1 + u * (u2 - u1)) - x2) * (v2 - s * y2) - ((v1 + u * (v2 - v1)) - y2) * (u2 - s * x2))) * (u2 * (v1 - y2) - v2 * (u1 - x2))) * h13 + ((((u1 + u * (u2 - u1)) - x2) * v2 - ((v1 + u * (v2 - v1)) - y2) * u2) * (x2 * (v1 - y2) - y2 * (u1 - x2)) * ((u1 + u * (u2 - u1)) * (v1 - s * y2) - (v1 + u * (v2 - v1)) * (u1 - s * x2)) + (-((u1 + u * (u2 - u1)) * y2 - (v1 + u * (v2 - v1)) * x2)) * (s * x2 * (v1 - s * y2) - s * y2 * (u1 - s * x2)) * (u2 * (v1 - y2) - v2 * (u1 - x2))) * h23
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h (mul_ne_zero (mul_ne_zero d12 d13) d23)
  · exact h

/-- Pappus's hexagon theorem in the plane. -/
theorem pappus (a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ : ℝ²)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (ha3 : a₃ ∈ line[ℝ, a₁, a₂]) (hb3 : b₃ ∈ line[ℝ, b₁, b₂])
    (hb2n : b₂ ∉ line[ℝ, a₁, a₂]) (hb3n : b₃ ∉ line[ℝ, a₁, a₂])
    (h12a : p₁₂ ∈ line[ℝ, a₁, b₂]) (h12b : p₁₂ ∈ line[ℝ, a₂, b₁])
    (h13a : p₁₃ ∈ line[ℝ, a₁, b₃]) (h13b : p₁₃ ∈ line[ℝ, a₃, b₁])
    (h23a : p₂₃ ∈ line[ℝ, a₂, b₃]) (h23b : p₂₃ ∈ line[ℝ, a₃, b₂]) :
    Collinear ℝ ({p₁₂, p₁₃, p₂₃} : Set ℝ²) := by
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 ha3
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hb3
  obtain ⟨α, hα⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h12a
  obtain ⟨β, hβ⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h12b
  obtain ⟨γ, hγ⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h13a
  obtain ⟨δ, hδ⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h13b
  obtain ⟨ε, hε⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h23a
  obtain ⟨η, hη⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h23b
  -- coordinates
  have cs : ∀ i, a₃ i = s * (a₂ i - a₁ i) + a₁ i := fun i => by rw [← hs, lineMap_coord]
  have cu : ∀ i, b₃ i = u * (b₂ i - b₁ i) + b₁ i := fun i => by rw [← hu, lineMap_coord]
  have cα : ∀ i, p₁₂ i = α * (b₂ i - a₁ i) + a₁ i := fun i => by rw [← hα, lineMap_coord]
  have cβ : ∀ i, p₁₂ i = β * (b₁ i - a₂ i) + a₂ i := fun i => by rw [← hβ, lineMap_coord]
  have cγ : ∀ i, p₁₃ i = γ * (b₃ i - a₁ i) + a₁ i := fun i => by rw [← hγ, lineMap_coord]
  have cδ : ∀ i, p₁₃ i = δ * (b₁ i - a₃ i) + a₃ i := fun i => by rw [← hδ, lineMap_coord]
  have cε : ∀ i, p₂₃ i = ε * (b₃ i - a₂ i) + a₂ i := fun i => by rw [← hε, lineMap_coord]
  have cη : ∀ i, p₂₃ i = η * (b₂ i - a₃ i) + a₃ i := fun i => by rw [← hη, lineMap_coord]
  -- relative coordinates
  set X2 := a₂ 0 - a₁ 0 with hX2
  set Y2 := a₂ 1 - a₁ 1 with hY2
  set U1 := b₁ 0 - a₁ 0 with hU1
  set V1 := b₁ 1 - a₁ 1 with hV1
  set U2 := b₂ 0 - a₁ 0 with hU2
  set V2 := b₂ 1 - a₁ 1 with hV2
  set B3x := b₃ 0 - a₁ 0 with hB3x
  set B3y := b₃ 1 - a₁ 1 with hB3y
  have eB3x : B3x = U1 + u * (U2 - U1) := by rw [hB3x, cu 0]; ring
  have eB3y : B3y = V1 + u * (V2 - V1) := by rw [hB3y, cu 1]; ring
  -- the intersection equations
  have E12x : α * U2 - β * (U1 - X2) = X2 := by linear_combination (cα 0).symm.trans (cβ 0)
  have E12y : α * V2 - β * (V1 - Y2) = Y2 := by linear_combination (cα 1).symm.trans (cβ 1)
  have E13x : γ * B3x - δ * (U1 - s * X2) = s * X2 := by
    linear_combination (cγ 0).symm.trans (cδ 0) + (1 - δ) * cs 0
  have E13y : γ * B3y - δ * (V1 - s * Y2) = s * Y2 := by
    linear_combination (cγ 1).symm.trans (cδ 1) + (1 - δ) * cs 1
  have E23x : ε * (B3x - X2) - η * (U2 - s * X2) = s * X2 - X2 := by
    linear_combination (cε 0).symm.trans (cη 0) + (1 - η) * cs 0
  have E23y : ε * (B3y - Y2) - η * (V2 - s * Y2) = s * Y2 - Y2 := by
    linear_combination (cε 1).symm.trans (cη 1) + (1 - η) * cs 1
  -- Cramer's rule
  have h12 : α * (U2 * (V1 - Y2) - V2 * (U1 - X2)) = X2 * (V1 - Y2) - Y2 * (U1 - X2) := by
    linear_combination (V1 - Y2) * E12x - (U1 - X2) * E12y
  have h13 : γ * (B3x * (V1 - s * Y2) - B3y * (U1 - s * X2)) =
      s * X2 * (V1 - s * Y2) - s * Y2 * (U1 - s * X2) := by
    linear_combination (V1 - s * Y2) * E13x - (U1 - s * X2) * E13y
  have h23 : ε * ((B3x - X2) * (V2 - s * Y2) - (B3y - Y2) * (U2 - s * X2)) =
      (s * X2 - X2) * (V2 - s * Y2) - (s * Y2 - Y2) * (U2 - s * X2) := by
    linear_combination (V2 - s * Y2) * E23x - (U2 - s * X2) * E23y
  -- the three determinants are nonzero
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact ha13 (ext2 (by rw [cs 0]; ring) (by rw [cs 1]; ring))
  have hs1 : s ≠ 1 := by
    rintro rfl
    exact ha23 (ext2 (by rw [cs 0]; ring) (by rw [cs 1]; ring))
  have b2off : X2 * V2 - Y2 * U2 ≠ 0 := fun h => hb2n (mem_affineSpan_of_area ha12 h)
  have b3off : X2 * B3y - Y2 * B3x ≠ 0 := fun h => hb3n (mem_affineSpan_of_area ha12 h)
  have d12 : U2 * (V1 - Y2) - V2 * (U1 - X2) ≠ 0 := by
    intro h
    apply b2off
    linear_combination -V2 * E12x + U2 * E12y + β * h
  have d13 : B3x * (V1 - s * Y2) - B3y * (U1 - s * X2) ≠ 0 := by
    intro h
    apply b3off
    have : s * (X2 * B3y - Y2 * B3x) = 0 := by
      linear_combination -B3y * E13x + B3x * E13y + δ * h
    exact (mul_eq_zero.1 this).resolve_left hs0
  have d23 : (B3x - X2) * (V2 - s * Y2) - (B3y - Y2) * (U2 - s * X2) ≠ 0 := by
    intro h
    apply b3off
    have : (s - 1) * (X2 * B3y - Y2 * B3x) = 0 := by
      linear_combination -(B3y - Y2) * E23x + (B3x - X2) * E23y + η * h
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hs1)
  have core := pappus_core X2 Y2 U1 V1 U2 V2 s u B3x B3y α γ ε eB3x eB3y d12 h12 d13 h13 d23 h23
  have harea : (p₁₃ 0 - p₁₂ 0) * (p₂₃ 1 - p₁₂ 1) - (p₁₃ 1 - p₁₂ 1) * (p₂₃ 0 - p₁₂ 0) = 0 := by
    rw [cα 0, cα 1, cγ 0, cγ 1, cε 0, cε 1]
    linear_combination core
  by_cases he : p₁₂ = p₁₃
  · rw [he, Set.insert_eq_of_mem (Set.mem_insert _ _)]
    exact collinear_pair ℝ _ _
  · obtain ⟨r, hr⟩ := mem_line_of_area he harea
    rw [collinear_iff_of_mem (p₀ := p₁₂) (by simp)]
    refine ⟨p₁₃ -ᵥ p₁₂, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨r, hr⟩

/-- Three points of a line through two distinct points: the third is on the line of the first two. -/
theorem mem_of_three_on_line {p q a₁ a₂ a₃ : ℝ²} (ha12 : a₁ ≠ a₂)
    (h1 : a₁ ∈ line[ℝ, p, q]) (h2 : a₂ ∈ line[ℝ, p, q]) (h3 : a₃ ∈ line[ℝ, p, q]) :
    a₃ ∈ line[ℝ, a₁, a₂] :=
  (collinear_insert_insert_insert_of_mem_affineSpan_pair h1 h2 h3).mem_affineSpan_of_mem_of_ne
    (by simp) (by simp) (by simp) ha12

end OMA.Erdos101R34H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R34.H1 := by
  refine ⟨fun a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ ha12 ha13 ha23 _ _ _ ha3 hb3 _ _ _ _ hb2n hb3n
    h12a h12b h13a h13b h23a h23b =>
    OMA.Erdos101R34H1Proof.pappus a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ ha12 ha13 ha23 ha3 hb3 hb2n hb3n
      h12a h12b h13a h13b h23a h23b, ?_⟩
  classical
  intro S L₁ L₂ hL₁ hL₂ _ hdisj a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ ha1S ha1L ha2S ha2L ha3S ha3L
    hb1S hb1L hb2S hb2L hb3S hb3L ha12 ha13 ha23 hb12 hb13 hb23 h12a h12b h13a h13b h23a h23b
  have hL₁' := hL₁
  have hL₂' := hL₂
  simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_ofPred_eq] at hL₁' hL₂'
  obtain ⟨⟨p, -, q, -, -, hpq⟩, -⟩ := hL₁'
  obtain ⟨⟨p', -, q', -, -, hpq'⟩, -⟩ := hL₂'
  subst hpq hpq'
  have off : ∀ z, z ∈ S → z ∈ line[ℝ, p', q'] → z ∉ line[ℝ, a₁, a₂] := by
    intro z hzS hzL₂ hz
    have hzL₁ : z ∈ line[ℝ, p, q] := affineSpan_pair_le_of_mem_of_mem ha1L ha2L hz
    exact Finset.disjoint_left.1 hdisj (Finset.mem_filter.2 ⟨hzS, hzL₁⟩)
      (Finset.mem_filter.2 ⟨hzS, hzL₂⟩)
  exact OMA.Erdos101R34H1Proof.pappus a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ ha12 ha13 ha23
    (OMA.Erdos101R34H1Proof.mem_of_three_on_line ha12 ha1L ha2L ha3L)
    (OMA.Erdos101R34H1Proof.mem_of_three_on_line hb12 hb1L hb2L hb3L)
    (off b₂ hb2S hb2L) (off b₃ hb3S hb3L) h12a h12b h13a h13b h23a h23b
