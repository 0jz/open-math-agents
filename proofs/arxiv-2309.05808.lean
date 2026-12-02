import OMAStatements.S_arxiv_2309_05808
import Mathlib

open OMA.S_arxiv_2309_05808

private lemma projectiveAtCritical_eq_zero {s t A B C D : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : projectiveAtCritical s t A B C D) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have h1m1 := h 1 (-1)
  have hB : B = 0 := by nlinarith
  have hC : C = 0 := by nlinarith
  have hA : A = 0 := by nlinarith
  have hD : D = 0 := by nlinarith
  exact ⟨hA, hB, hC, hD⟩

private lemma traceCorrection_bound {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |traceCorrection x y z (-y) x 0| ≤ 3000 * (|x * y| + |y * z| + |z * x|) := by
  have hpoly : ∀ a : ℝ, |a| ≤ 1 → |24 - 216 * a ^ 2| ≤ 240 := fun a ha => by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha]
    have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
    rw [abs_le]; constructor <;> linarith
  have hpoly2 : ∀ a : ℝ, |a| ≤ 1 → |12 * a ^ 2 - 54 * a ^ 4| ≤ 66 := fun a ha => by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha]
    have ha4 : a ^ 4 ≤ 1 := by nlinarith [sq_nonneg a]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg a]
  have hpoly3 : ∀ a : ℝ, |a| ≤ 1 → |12 * a - 54 * a ^ 3| ≤ 66 := fun a ha => by
    have ha3 : |a ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg a) ha
    have h1 := abs_le.mp ha
    have h3 := abs_le.mp ha3
    rw [abs_le]; constructor <;> linarith
  have hcub : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a ^ 3 - 3 * a * b ^ 2| ≤ 4 := fun a b ha hb => by
    have ha3 : |a ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg a) ha
    have hb2 : |b ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg b) hb
    have hab : |a * b ^ 2| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ ha (abs_nonneg _) hb2
    have h3 := abs_le.mp ha3
    have hab' := abs_le.mp hab
    rw [abs_le]; constructor <;> linarith
  have ht1 : |traceTerm x y z (-y) x 0| ≤ 1158 * |x * y| + 198 * |z * x| := by
    have hsplit : traceTerm x y z (-y) x 0 =
        -(x * y) * ((24 - 216 * x ^ 2) * (y ^ 3 - 3 * y * z ^ 2)) +
        (12 * x ^ 2 - 54 * x ^ 4) * (3 * y * (x * y) - 3 * z * (z * x)) := by
      unfold traceTerm harmonicCubic cubicD; ring
    rw [hsplit]
    have ha : |-(x * y) * ((24 - 216 * x ^ 2) * (y ^ 3 - 3 * y * z ^ 2))| ≤ 960 * |x * y| := by
      rw [abs_mul, abs_neg]
      have hprod : |(24 - 216 * x ^ 2) * (y ^ 3 - 3 * y * z ^ 2)| ≤ 960 := by
        rw [abs_mul]
        calc |24 - 216 * x ^ 2| * |y ^ 3 - 3 * y * z ^ 2|
            ≤ 240 * 4 := mul_le_mul (hpoly x hx) (hcub y z hy hz) (abs_nonneg _) (by norm_num)
          _ = 960 := by norm_num
      calc |x * y| * |(24 - 216 * x ^ 2) * (y ^ 3 - 3 * y * z ^ 2)|
          ≤ |x * y| * 960 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ = 960 * |x * y| := mul_comm _ _
    have hb : |(12 * x ^ 2 - 54 * x ^ 4) * (3 * y * (x * y) - 3 * z * (z * x))| ≤
        198 * |x * y| + 198 * |z * x| := by
      rw [abs_mul]
      have h2 : |3 * y * (x * y) - 3 * z * (z * x)| ≤ 3 * |x * y| + 3 * |z * x| := by
        have htri := abs_sub (3 * y * (x * y)) (3 * z * (z * x))
        have h2a : |3 * y * (x * y)| ≤ 3 * |x * y| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          have : 3 * |y| ≤ 3 := by linarith
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
        have h2b : |3 * z * (z * x)| ≤ 3 * |z * x| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          have : 3 * |z| ≤ 3 := by linarith
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
        linarith
      calc |12 * x ^ 2 - 54 * x ^ 4| * |3 * y * (x * y) - 3 * z * (z * x)|
          ≤ 66 * (3 * |x * y| + 3 * |z * x|) :=
            mul_le_mul (hpoly2 x hx) h2 (abs_nonneg _) (by norm_num)
        _ = 198 * |x * y| + 198 * |z * x| := by ring
    linarith [abs_add_le (-(x * y) * ((24 - 216 * x ^ 2) * (y ^ 3 - 3 * y * z ^ 2)))
      ((12 * x ^ 2 - 54 * x ^ 4) * (3 * y * (x * y) - 3 * z * (z * x)))]
  have ht2 : |traceTerm y z x x 0 (-y)| ≤ 1356 * |x * y| := by
    have hsplit : traceTerm y z x x 0 (-y) =
        (x * y) * ((24 - 216 * y ^ 2) * (z ^ 3 - 3 * z * x ^ 2)) +
        (x * y) * ((12 * y ^ 2 - 54 * y ^ 4) * (6 * z)) := by
      unfold traceTerm harmonicCubic cubicD; ring
    rw [hsplit]
    have ha : |(x * y) * ((24 - 216 * y ^ 2) * (z ^ 3 - 3 * z * x ^ 2))| ≤ 960 * |x * y| := by
      rw [abs_mul]
      have hprod : |(24 - 216 * y ^ 2) * (z ^ 3 - 3 * z * x ^ 2)| ≤ 960 := by
        rw [abs_mul]
        calc |24 - 216 * y ^ 2| * |z ^ 3 - 3 * z * x ^ 2|
            ≤ 240 * 4 := mul_le_mul (hpoly y hy) (hcub z x hz hx) (abs_nonneg _) (by norm_num)
          _ = 960 := by norm_num
      calc |x * y| * |(24 - 216 * y ^ 2) * (z ^ 3 - 3 * z * x ^ 2)|
          ≤ |x * y| * 960 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ = 960 * |x * y| := mul_comm _ _
    have hb : |(x * y) * ((12 * y ^ 2 - 54 * y ^ 4) * (6 * z))| ≤ 396 * |x * y| := by
      rw [abs_mul]
      have hprod : |(12 * y ^ 2 - 54 * y ^ 4) * (6 * z)| ≤ 396 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have h6z : 6 * |z| ≤ 6 := by linarith
        calc |12 * y ^ 2 - 54 * y ^ 4| * (6 * |z|)
            ≤ 66 * 6 := mul_le_mul (hpoly2 y hy) h6z (by positivity) (by norm_num)
          _ = 396 := by norm_num
      calc |x * y| * |(12 * y ^ 2 - 54 * y ^ 4) * (6 * z)|
          ≤ |x * y| * 396 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ = 396 * |x * y| := mul_comm _ _
    linarith [abs_add_le ((x * y) * ((24 - 216 * y ^ 2) * (z ^ 3 - 3 * z * x ^ 2)))
      ((x * y) * ((12 * y ^ 2 - 54 * y ^ 4) * (6 * z)))]
  have ht3 : |traceTerm z x y 0 (-y) x| ≤ 198 * |y * z| + 594 * |z * x| := by
    have hsplit : traceTerm z x y 0 (-y) x =
        (12 * z - 54 * z ^ 3) * (3 * y ^ 2 * (y * z) - 9 * x * y * (z * x)) := by
      unfold traceTerm harmonicCubic cubicD; ring
    rw [hsplit, abs_mul]
    have h2 : |3 * y ^ 2 * (y * z) - 9 * x * y * (z * x)| ≤ 3 * |y * z| + 9 * |z * x| := by
      have htri := abs_sub (3 * y ^ 2 * (y * z)) (9 * x * y * (z * x))
      have h2a : |3 * y ^ 2 * (y * z)| ≤ 3 * |y * z| := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hy2 : |y| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
        have : 3 * |y| ^ 2 ≤ 3 := by linarith
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      have h2b : |9 * x * y * (z * x)| ≤ 9 * |z * x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
        have hxy : |x| * |y| ≤ 1 := mul_le_one₀ hx (abs_nonneg y) hy
        have : 9 * |x| * |y| ≤ 9 := by linarith
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      linarith
    calc |12 * z - 54 * z ^ 3| * |3 * y ^ 2 * (y * z) - 9 * x * y * (z * x)|
        ≤ 66 * (3 * |y * z| + 9 * |z * x|) :=
          mul_le_mul (hpoly3 z hz) h2 (abs_nonneg _) (by norm_num)
      _ = 198 * |y * z| + 594 * |z * x| := by ring
  unfold traceCorrection
  have htri1 := abs_add_le (traceTerm x y z (-y) x 0 + traceTerm y z x x 0 (-y))
    (traceTerm z x y 0 (-y) x)
  have htri2 := abs_add_le (traceTerm x y z (-y) x 0) (traceTerm y z x x 0 (-y))
  linarith [abs_nonneg (x * y), abs_nonneg (y * z), abs_nonneg (z * x)]

private lemma traceCorrection_cyclic (x y z u v w : ℝ) :
    traceCorrection x y z u v w = traceCorrection y z x v w u := by
  unfold traceCorrection; ring

private lemma not_vanishingAt (p : UnitSphere) : ¬ vanishingAt p := by
  intro hvan
  unfold vanishingAt vanishingShapeDerivative at hvan
  set x := p.val 0
  set y := p.val 1
  set z := p.val 2
  have hnorm : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have hp : ‖p.val‖ = 1 := by simp [UnitSphere]
    have hsq : ‖p.val‖ ^ 2 = 1 := by rw [hp]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq
    exact hsq
  have hx : |x| ≤ 1 := by
    have : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z]
    nlinarith [sq_abs x]
  have hy : |y| ≤ 1 := by
    have : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg z]
    nlinarith [sq_abs y]
  have hz : |z| ≤ 1 := by
    have : z ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
    nlinarith [sq_abs z]
  have hxy0 : traceDerivative 1 2 3 x y z (-y) x 0 = 0 :=
    (hvan (-y) x 0 (by ring)).1
  have hyz0 : traceDerivative 1 2 3 x y z 0 (-z) y = 0 :=
    (hvan 0 (-z) y (by ring)).1
  have hzx0 : traceDerivative 1 2 3 x y z z 0 (-x) = 0 :=
    (hvan z 0 (-x) (by ring)).1
  have h1 : 8 * |x * y| ≤ 3 / 10 * (|x * y| + |y * z| + |z * x|) := by
    unfold traceDerivative perturbationSize at hxy0
    have heq : 8 * (x * y) = (1 / 10000 : ℝ) * traceCorrection x y z (-y) x 0 := by linarith
    have habs : |8 * (x * y)| = |(1 / 10000 : ℝ) * traceCorrection x y z (-y) x 0| :=
      congrArg abs heq
    rw [abs_mul 8, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_mul (1 / 10000 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)] at habs
    linarith [traceCorrection_bound hx hy hz]
  have h2 : 8 * |y * z| ≤ 3 / 10 * (|x * y| + |y * z| + |z * x|) := by
    unfold traceDerivative perturbationSize at hyz0
    have heq : 8 * (y * z) = (1 / 10000 : ℝ) * traceCorrection x y z 0 (-z) y := by linarith
    rw [traceCorrection_cyclic] at heq
    have habs : |8 * (y * z)| = |(1 / 10000 : ℝ) * traceCorrection y z x (-z) y 0| :=
      congrArg abs heq
    rw [abs_mul 8, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_mul (1 / 10000 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)] at habs
    have hbd := traceCorrection_bound hy hz hx
    linarith
  have h3 : 16 * |z * x| ≤ 3 / 10 * (|x * y| + |y * z| + |z * x|) := by
    unfold traceDerivative perturbationSize at hzx0
    have heq : -(16 * (z * x)) = (1 / 10000 : ℝ) * traceCorrection x y z z 0 (-x) := by linarith
    rw [traceCorrection_cyclic, traceCorrection_cyclic] at heq
    have habs : |-(16 * (z * x))| = |(1 / 10000 : ℝ) * traceCorrection z x y (-x) z 0| :=
      congrArg abs heq
    rw [abs_neg, abs_mul 16, abs_of_pos (by norm_num : (0 : ℝ) < 16),
      abs_mul (1 / 10000 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)] at habs
    have hbd := traceCorrection_bound hz hx hy
    linarith
  have hsum_zero : |x * y| + |y * z| + |z * x| = 0 := by
    linarith [abs_nonneg (x * y), abs_nonneg (y * z), abs_nonneg (z * x)]
  have hxy : x * y = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x * y), abs_nonneg (y * z), abs_nonneg (z * x)])
  have hyz : y * z = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x * y), abs_nonneg (y * z), abs_nonneg (z * x)])
  have hzx : z * x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x * y), abs_nonneg (y * z), abs_nonneg (z * x)])
  rcases eq_or_ne x 0 with hx0 | hx0
  · rcases eq_or_ne y 0 with hy0 | hy0
    · have hz2 : z ^ 2 = 1 := by rw [hx0, hy0] at hnorm; linarith
      have hc := (hvan 1 0 0 (by rw [hx0, hy0]; ring)).2 (by norm_num)
      unfold cubicDerivative perturbationSize radiusTerm harmonicCubic cubicD cubicDD at hc
      rw [hx0, hy0] at hc
      have hval : (1 / 10000 : ℝ) * (6 * z ^ 4) = 0 := by linear_combination hc
      have hz4 : z ^ 4 = 1 := by nlinarith
      rw [hz4] at hval
      norm_num at hval
    · have hz0 : z = 0 := (mul_eq_zero.mp hyz).resolve_left hy0
      have hy2 : y ^ 2 = 1 := by rw [hx0, hz0] at hnorm; linarith
      have hc := (hvan 0 0 1 (by rw [hx0, hz0]; ring)).2 (by norm_num)
      unfold cubicDerivative perturbationSize radiusTerm harmonicCubic cubicD cubicDD at hc
      rw [hx0, hz0] at hc
      have hval : (1 / 10000 : ℝ) * (6 * y ^ 4) = 0 := by linear_combination hc
      have hy4 : y ^ 4 = 1 := by nlinarith
      rw [hy4] at hval
      norm_num at hval
  · have hy0 : y = 0 := (mul_eq_zero.mp hxy).resolve_left hx0
    have hz0 : z = 0 := (mul_eq_zero.mp hzx).resolve_right hx0
    have hx2 : x ^ 2 = 1 := by rw [hy0, hz0] at hnorm; linarith
    have hc := (hvan 0 1 0 (by rw [hy0, hz0]; ring)).2 (by norm_num)
    unfold cubicDerivative perturbationSize radiusTerm harmonicCubic cubicD cubicDD at hc
    rw [hy0, hz0] at hc
    have hval : (1 / 10000 : ℝ) * (6 * x ^ 4) = 0 := by linear_combination hc
    have hx4 : x ^ 4 = 1 := by nlinarith
    rw [hx4] at hval
    norm_num at hval

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_05808.main) := by
  rintro ⟨r, hr_cont, hmax⟩
  have hne : (Set.univ : Set UnitSphere).Nonempty := by
    refine ⟨⟨!₂[1, 0, 0], ?_⟩, Set.mem_univ _⟩
    simp [UnitSphere, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hcomp : IsCompact (Set.univ : Set UnitSphere) := isCompact_univ
  obtain ⟨p, -, hp_max⟩ := hcomp.exists_isMaxOn hne hr_cont.continuousOn
  obtain ⟨s, t, A, B, C, D, hs, ht, hproj, himp⟩ := hmax p hp_max
  exact not_vanishingAt p (himp (projectiveAtCritical_eq_zero hs ht hproj))
