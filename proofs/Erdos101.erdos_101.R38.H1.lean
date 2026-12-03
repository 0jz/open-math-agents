import OMAReductions.R_Erdos101_erdos_101_R38
import Mathlib

/-!
Step Erdos101.erdos_101.R38.H1: hypothesis H1 of reduction Erdos101.erdos_101.R38.

(1) Four distinct points of the plane are collinear exactly when some nowhere-zero weights
`w₀, …, w₃` annihilate the six quadratic monomials `1, x, y, x², xy, y²` at the points.
(2) On every line carrying exactly four points of a finite set `S`, the four points can be listed as
`q₀, q₁, q₂, q₃` with weights of signs `-, +, -, +` that annihilate the same six monomials.

Proof. If the points are `q_i = t_i v + p₀` with distinct `t_i`, the weights
`w_i = 1 / ∏_{j ≠ i} (t_i - t_j)` satisfy `∑ w_i = ∑ w_i t_i = ∑ w_i t_i² = 0` (partial fractions),
and every quadratic monomial at `q_i` is a quadratic polynomial in `t_i`. Conversely, if the weights
exist, apply them to `f(z) = A(q₁, q₂, z) · ⟪q₀ - q₃, z - q₃⟫`, where `A` is the signed area: `f`
is quadratic and vanishes at `q₁, q₂, q₃`, so `w₀ f(q₀) = 0`, whence `A(q₁, q₂, q₀) = 0`; likewise
`A(q₁, q₃, q₀) = 0`, so `q₂` and `q₃` lie on the line `q₀ q₁`. For (2), parametrize the line
through two points `p ≠ q` of `S`, sort the four parameters `t₀ < t₁ < t₂ < t₃`
(`Finset.orderEmbOfFin`), and take the same weights, whose signs alternate.
-/

namespace OMA.Erdos101R38H1Proof

open EuclideanGeometry
open scoped Classical

/-- The partial-fraction weight of `a` against `b, c, d`. -/
noncomputable def wt (a b c d : ℝ) : ℝ := 1 / ((a - b) * (a - c) * (a - d))

theorem pf_identities (t0 t1 t2 t3 : ℝ) (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h03 : t0 ≠ t3)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    wt t0 t1 t2 t3 + wt t1 t0 t2 t3 + wt t2 t0 t1 t3 + wt t3 t0 t1 t2 = 0 ∧
    wt t0 t1 t2 t3 * t0 + wt t1 t0 t2 t3 * t1 + wt t2 t0 t1 t3 * t2 + wt t3 t0 t1 t2 * t3 = 0 ∧
    wt t0 t1 t2 t3 * t0 ^ 2 + wt t1 t0 t2 t3 * t1 ^ 2 + wt t2 t0 t1 t3 * t2 ^ 2 +
      wt t3 t0 t1 t2 * t3 ^ 2 = 0 := by
  have a01 := sub_ne_zero.2 h01
  have a02 := sub_ne_zero.2 h02
  have a03 := sub_ne_zero.2 h03
  have a12 := sub_ne_zero.2 h12
  have a13 := sub_ne_zero.2 h13
  have a23 := sub_ne_zero.2 h23
  have a10 := sub_ne_zero.2 h01.symm
  have a20 := sub_ne_zero.2 h02.symm
  have a30 := sub_ne_zero.2 h03.symm
  have a21 := sub_ne_zero.2 h12.symm
  have a31 := sub_ne_zero.2 h13.symm
  have a32 := sub_ne_zero.2 h23.symm
  unfold wt
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem wt_ne_zero {a b c d : ℝ} (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d) : wt a b c d ≠ 0 := by
  unfold wt
  exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hb) (sub_ne_zero.2 hc))
    (sub_ne_zero.2 hd))

/-- The six annihilation equations for points that are affine in the parameters. -/
theorem syzygies (t0 t1 t2 t3 w0 w1 w2 w3 a0 a1 d0 d1 x0 y0 x1 y1 x2 y2 x3 y3 : ℝ)
    (hA : w0 + w1 + w2 + w3 = 0) (hB : w0 * t0 + w1 * t1 + w2 * t2 + w3 * t3 = 0)
    (hC : w0 * t0 ^ 2 + w1 * t1 ^ 2 + w2 * t2 ^ 2 + w3 * t3 ^ 2 = 0)
    (ex0 : x0 = t0 * d0 + a0) (ey0 : y0 = t0 * d1 + a1)
    (ex1 : x1 = t1 * d0 + a0) (ey1 : y1 = t1 * d1 + a1)
    (ex2 : x2 = t2 * d0 + a0) (ey2 : y2 = t2 * d1 + a1)
    (ex3 : x3 = t3 * d0 + a0) (ey3 : y3 = t3 * d1 + a1) :
    w0 * x0 + w1 * x1 + w2 * x2 + w3 * x3 = 0 ∧
    w0 * y0 + w1 * y1 + w2 * y2 + w3 * y3 = 0 ∧
    w0 * x0 ^ 2 + w1 * x1 ^ 2 + w2 * x2 ^ 2 + w3 * x3 ^ 2 = 0 ∧
    w0 * (x0 * y0) + w1 * (x1 * y1) + w2 * (x2 * y2) + w3 * (x3 * y3) = 0 ∧
    w0 * y0 ^ 2 + w1 * y1 ^ 2 + w2 * y2 ^ 2 + w3 * y3 ^ 2 = 0 := by
  subst ex0 ey0 ex1 ey1 ex2 ey2 ex3 ey3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination a0 * hA + d0 * hB
  · linear_combination a1 * hA + d1 * hB
  · linear_combination a0 ^ 2 * hA + 2 * a0 * d0 * hB + d0 ^ 2 * hC
  · linear_combination a0 * a1 * hA + (a0 * d1 + a1 * d0) * hB + d0 * d1 * hC
  · linear_combination a1 ^ 2 * hA + 2 * a1 * d1 * hB + d1 ^ 2 * hC

/-- The quadratic test function `A(q₁, q₂, z) · ⟪q₀ - q₃, z - q₃⟫` against the weights. -/
theorem quad_trick (x0 y0 x1 y1 x2 y2 x3 y3 w0 w1 w2 w3 : ℝ)
    (hA : w0 + w1 + w2 + w3 = 0)
    (hx : w0 * x0 + w1 * x1 + w2 * x2 + w3 * x3 = 0)
    (hy : w0 * y0 + w1 * y1 + w2 * y2 + w3 * y3 = 0)
    (hxx : w0 * x0 ^ 2 + w1 * x1 ^ 2 + w2 * x2 ^ 2 + w3 * x3 ^ 2 = 0)
    (hxy : w0 * (x0 * y0) + w1 * (x1 * y1) + w2 * (x2 * y2) + w3 * (x3 * y3) = 0)
    (hyy : w0 * y0 ^ 2 + w1 * y1 ^ 2 + w2 * y2 ^ 2 + w3 * y3 ^ 2 = 0) :
    w0 * (((x2 - x1) * (y0 - y1) - (y2 - y1) * (x0 - x1)) *
      ((x0 - x3) ^ 2 + (y0 - y3) ^ 2)) = 0 := by
  linear_combination
    ((-(x2 - x1) * y1 + (y2 - y1) * x1) * (-(x0 - x3) * x3 - (y0 - y3) * y3)) * hA +
    ((-(x2 - x1) * y1 + (y2 - y1) * x1) * (x0 - x3) +
      (-(y2 - y1)) * (-(x0 - x3) * x3 - (y0 - y3) * y3)) * hx +
    ((-(x2 - x1) * y1 + (y2 - y1) * x1) * (y0 - y3) +
      (x2 - x1) * (-(x0 - x3) * x3 - (y0 - y3) * y3)) * hy +
    ((-(y2 - y1)) * (x0 - x3)) * hxx +
    ((-(y2 - y1)) * (y0 - y3) + (x2 - x1) * (x0 - x3)) * hxy +
    ((x2 - x1) * (y0 - y3)) * hyy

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

theorem sq_add_sq_ne_zero {p q : ℝ²} (h : p ≠ q) : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≠ 0 := by
  intro hz
  apply h
  have h0 : (p 0 - q 0) ^ 2 = 0 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  have h1 : (p 1 - q 1) ^ 2 = 0 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  exact ext2 (by nlinarith [pow_eq_zero_iff (n := 2) (a := p 0 - q 0) two_ne_zero |>.1 h0])
    (by nlinarith [pow_eq_zero_iff (n := 2) (a := p 1 - q 1) two_ne_zero |>.1 h1])

/-- Part (1). -/
theorem part1 (q₀ q₁ q₂ q₃ : ℝ²) (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h03 : q₀ ≠ q₃)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    (Collinear ℝ ({q₀, q₁, q₂, q₃} : Set ℝ²) ↔
      ∃ w₀ w₁ w₂ w₃ : ℝ,
        w₀ ≠ 0 ∧ w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ w₃ ≠ 0 ∧
        w₀ + w₁ + w₂ + w₃ = 0 ∧
        w₀ * q₀ 0 + w₁ * q₁ 0 + w₂ * q₂ 0 + w₃ * q₃ 0 = 0 ∧
        w₀ * q₀ 1 + w₁ * q₁ 1 + w₂ * q₂ 1 + w₃ * q₃ 1 = 0 ∧
        w₀ * q₀ 0 ^ 2 + w₁ * q₁ 0 ^ 2 + w₂ * q₂ 0 ^ 2 + w₃ * q₃ 0 ^ 2 = 0 ∧
        w₀ * (q₀ 0 * q₀ 1) + w₁ * (q₁ 0 * q₁ 1) + w₂ * (q₂ 0 * q₂ 1) + w₃ * (q₃ 0 * q₃ 1) = 0 ∧
        w₀ * q₀ 1 ^ 2 + w₁ * q₁ 1 ^ 2 + w₂ * q₂ 1 ^ 2 + w₃ * q₃ 1 ^ 2 = 0) := by
  constructor
  · intro hcol
    obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hcol
    obtain ⟨r₀, hr₀⟩ := hv q₀ (by simp)
    obtain ⟨r₁, hr₁⟩ := hv q₁ (by simp)
    obtain ⟨r₂, hr₂⟩ := hv q₂ (by simp)
    obtain ⟨r₃, hr₃⟩ := hv q₃ (by simp)
    have d01 : r₀ ≠ r₁ := fun h => h01 (by rw [hr₀, hr₁, h])
    have d02 : r₀ ≠ r₂ := fun h => h02 (by rw [hr₀, hr₂, h])
    have d03 : r₀ ≠ r₃ := fun h => h03 (by rw [hr₀, hr₃, h])
    have d12 : r₁ ≠ r₂ := fun h => h12 (by rw [hr₁, hr₂, h])
    have d13 : r₁ ≠ r₃ := fun h => h13 (by rw [hr₁, hr₃, h])
    have d23 : r₂ ≠ r₃ := fun h => h23 (by rw [hr₂, hr₃, h])
    obtain ⟨hA, hB, hC⟩ := pf_identities r₀ r₁ r₂ r₃ d01 d02 d03 d12 d13 d23
    have c : ∀ (q : ℝ²) (r : ℝ), q = r • v +ᵥ p₀ → q 0 = r * v 0 + p₀ 0 ∧ q 1 = r * v 1 + p₀ 1 := by
      intro q r hq
      subst hq
      constructor <;> simp
    obtain ⟨e00, e01⟩ := c q₀ r₀ hr₀
    obtain ⟨e10, e11⟩ := c q₁ r₁ hr₁
    obtain ⟨e20, e21⟩ := c q₂ r₂ hr₂
    obtain ⟨e30, e31⟩ := c q₃ r₃ hr₃
    obtain ⟨s1, s2, s3, s4, s5⟩ := syzygies r₀ r₁ r₂ r₃ _ _ _ _ (p₀ 0) (p₀ 1) (v 0) (v 1)
      (q₀ 0) (q₀ 1) (q₁ 0) (q₁ 1) (q₂ 0) (q₂ 1) (q₃ 0) (q₃ 1) hA hB hC
      e00 e01 e10 e11 e20 e21 e30 e31
    exact ⟨_, _, _, _, wt_ne_zero d01 d02 d03, wt_ne_zero d01.symm d12 d13,
      wt_ne_zero d02.symm d12.symm d23, wt_ne_zero d03.symm d13.symm d23.symm,
      hA, s1, s2, s3, s4, s5⟩
  · rintro ⟨w₀, w₁, w₂, w₃, hw₀, -, -, -, hA, hx, hy, hxx, hxy, hyy⟩
    have k2 := quad_trick (q₀ 0) (q₀ 1) (q₁ 0) (q₁ 1) (q₂ 0) (q₂ 1) (q₃ 0) (q₃ 1)
      w₀ w₁ w₂ w₃ hA hx hy hxx hxy hyy
    have k3 := quad_trick (q₀ 0) (q₀ 1) (q₁ 0) (q₁ 1) (q₃ 0) (q₃ 1) (q₂ 0) (q₂ 1)
      w₀ w₁ w₃ w₂ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    have a2 : (q₁ 0 - q₀ 0) * (q₂ 1 - q₀ 1) - (q₁ 1 - q₀ 1) * (q₂ 0 - q₀ 0) = 0 := by
      have := (mul_eq_zero.1 ((mul_eq_zero.1 k2).resolve_left hw₀)).resolve_right
        (sq_add_sq_ne_zero h03)
      linear_combination this
    have a3 : (q₁ 0 - q₀ 0) * (q₃ 1 - q₀ 1) - (q₁ 1 - q₀ 1) * (q₃ 0 - q₀ 0) = 0 := by
      have := (mul_eq_zero.1 ((mul_eq_zero.1 k3).resolve_left hw₀)).resolve_right
        (sq_add_sq_ne_zero h02)
      linear_combination this
    obtain ⟨r₂, hr₂⟩ := mem_line_of_area h01 a2
    obtain ⟨r₃, hr₃⟩ := mem_line_of_area h01 a3
    rw [collinear_iff_of_mem (p₀ := q₀) (by simp)]
    refine ⟨q₁ -ᵥ q₀, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨r₂, hr₂⟩
    · exact ⟨r₃, hr₃⟩

/-- The position of `z` along the line `p q`, scaled by `|q - p|²`. -/
noncomputable def prm (p q z : ℝ²) : ℝ := (z 0 - p 0) * (q 0 - p 0) + (z 1 - p 1) * (q 1 - p 1)

/-- Part (2), for one line. -/
theorem line_data (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ (q0 q1 q2 q3 : ℝ²) (w0 w1 w2 w3 : ℝ),
      S.filter (fun p => p ∈ L) = {q0, q1, q2, q3} ∧
      w0 < 0 ∧ 0 < w1 ∧ w2 < 0 ∧ 0 < w3 ∧
      w0 + w1 + w2 + w3 = 0 ∧
      w0 * q0 0 + w1 * q1 0 + w2 * q2 0 + w3 * q3 0 = 0 ∧
      w0 * q0 1 + w1 * q1 1 + w2 * q2 1 + w3 * q3 1 = 0 ∧
      w0 * q0 0 ^ 2 + w1 * q1 0 ^ 2 + w2 * q2 0 ^ 2 + w3 * q3 0 ^ 2 = 0 ∧
      w0 * (q0 0 * q0 1) + w1 * (q1 0 * q1 1) + w2 * (q2 0 * q2 1) + w3 * (q3 0 * q3 1) = 0 ∧
      w0 * q0 1 ^ 2 + w1 * q1 1 ^ 2 + w2 * q2 1 ^ 2 + w3 * q3 1 ^ 2 = 0 := by
  simp only [linesWithPointsFor, Set.mem_ofPred_eq] at hL
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩ := hL
  set P := S.filter (fun z => z ∈ line[ℝ, p, q]) with hP
  have hPcard : P.card = 4 := by
    rw [← hcard, ← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [hP, and_comm]
  set c := (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 with hcdef
  have hc : 0 < c := by
    have := sq_add_sq_ne_zero (Ne.symm hpq)
    positivity
  have hparam : ∀ z ∈ P, ∃ t : ℝ, z 0 = t * (q 0 - p 0) + p 0 ∧ z 1 = t * (q 1 - p 1) + p 1 ∧
      prm p q z = t * c := by
    intro z hz
    have hzL : z ∈ line[ℝ, p, q] := (Finset.mem_filter.1 hz).2
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hzL
    have e0 : (AffineMap.lineMap p q t : ℝ²) 0 = t * (q 0 - p 0) + p 0 := by
      simp [AffineMap.lineMap_apply]
    have e1 : (AffineMap.lineMap p q t : ℝ²) 1 = t * (q 1 - p 1) + p 1 := by
      simp [AffineMap.lineMap_apply]
    refine ⟨t, e0, e1, ?_⟩
    rw [prm, e0, e1, hcdef]
    ring
  have hinj : Set.InjOn (prm p q) P := by
    intro z₁ hz₁ z₂ hz₂ h
    obtain ⟨t₁, a₁, b₁, c₁⟩ := hparam z₁ hz₁
    obtain ⟨t₂, a₂, b₂, c₂⟩ := hparam z₂ hz₂
    have ht : t₁ = t₂ := by
      have : t₁ * c = t₂ * c := by rw [← c₁, ← c₂]; exact h
      exact mul_right_cancel₀ hc.ne' this
    exact ext2 (by rw [a₁, a₂, ht]) (by rw [b₁, b₂, ht])
  have hT : (P.image (prm p q)).card = 4 := by rw [Finset.card_image_of_injOn hinj, hPcard]
  set τ := (P.image (prm p q)).orderEmbOfFin hT with hτ
  have hmemT : ∀ i, ∃ z ∈ P, prm p q z = τ i := fun i =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hT i)
  obtain ⟨q0, hq0P, hφ0⟩ := hmemT 0
  obtain ⟨q1, hq1P, hφ1⟩ := hmemT 1
  obtain ⟨q2, hq2P, hφ2⟩ := hmemT 2
  obtain ⟨q3, hq3P, hφ3⟩ := hmemT 3
  obtain ⟨t0, x0e, y0e, c0e⟩ := hparam q0 hq0P
  obtain ⟨t1, x1e, y1e, c1e⟩ := hparam q1 hq1P
  obtain ⟨t2, x2e, y2e, c2e⟩ := hparam q2 hq2P
  obtain ⟨t3, x3e, y3e, c3e⟩ := hparam q3 hq3P
  have lt_of : ∀ {a b : ℝ} {za zb : ℝ²} {i j : Fin 4}, i < j → prm p q za = τ i →
      prm p q zb = τ j → prm p q za = a * c → prm p q zb = b * c → a < b := by
    intro a b za zb i j hij ha hb hca hcb
    have h1 : τ i < τ j := τ.strictMono hij
    rw [← ha, ← hb, hca, hcb] at h1
    exact lt_of_mul_lt_mul_right h1 hc.le
  have t01 : t0 < t1 := lt_of (by decide) hφ0 hφ1 c0e c1e
  have t12 : t1 < t2 := lt_of (by decide) hφ1 hφ2 c1e c2e
  have t23 : t2 < t3 := lt_of (by decide) hφ2 hφ3 c2e c3e
  have hPeq : P = {q0, q1, q2, q3} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      have hzT : prm p q z ∈ Set.range τ := by
        rw [hτ, Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)
      obtain ⟨i, hi⟩ := hzT
      fin_cases i
      · exact Or.inl (hinj hz hq0P (hi.symm.trans hφ0.symm))
      · exact Or.inr (Or.inl (hinj hz hq1P (hi.symm.trans hφ1.symm)))
      · exact Or.inr (Or.inr (Or.inl (hinj hz hq2P (hi.symm.trans hφ2.symm))))
      · exact Or.inr (Or.inr (Or.inr (hinj hz hq3P (hi.symm.trans hφ3.symm))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact hq0P
      · exact hq1P
      · exact hq2P
      · exact hq3P
  obtain ⟨hA, hB, hC⟩ := pf_identities t0 t1 t2 t3 t01.ne (t01.trans t12).ne
    ((t01.trans t12).trans t23).ne t12.ne (t12.trans t23).ne t23.ne
  obtain ⟨s1, s2, s3, s4, s5⟩ := syzygies t0 t1 t2 t3 _ _ _ _ (p 0) (p 1) (q 0 - p 0) (q 1 - p 1)
    (q0 0) (q0 1) (q1 0) (q1 1) (q2 0) (q2 1) (q3 0) (q3 1) hA hB hC
    x0e y0e x1e y1e x2e y2e x3e y3e
  refine ⟨q0, q1, q2, q3, _, _, _, _, hPeq, ?_, ?_, ?_, ?_, hA, s1, s2, s3, s4, s5⟩
  · unfold wt
    exact one_div_neg.2 (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (by linarith))
  · unfold wt
    exact one_div_pos.2 (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))
      (by linarith))
  · unfold wt
    exact one_div_neg.2 (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith))
  · unfold wt
    exact one_div_pos.2 (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))

end OMA.Erdos101R38H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R38.H1 := by
  refine ⟨fun q₀ q₁ q₂ q₃ h01 h02 h03 h12 h13 h23 =>
    OMA.Erdos101R38H1Proof.part1 q₀ q₁ q₂ q₃ h01 h02 h03 h12 h13 h23, ?_⟩
  intro S B hB
  choose! q0 q1 q2 q3 w0 w1 w2 w3 hq using
    fun L (hL : L ∈ B) => OMA.Erdos101R38H1Proof.line_data S L (hB L hL)
  exact ⟨q0, q1, q2, q3, w0, w1, w2, w3, hq⟩
