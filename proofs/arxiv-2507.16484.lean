import OMAStatements.S_arxiv_2507_16484
import Mathlib

namespace OMA.S_arxiv_2507_16484

theorem off4 : diagonalOffset 4 = 3 := by decide +kernel
theorem off3 : diagonalOffset 3 = 2 := by decide +kernel

theorem tail_eq (t : ℝ) : tail t = ![2, t, 0, 0] := by
  unfold tail
  rw [off4, off3]
  norm_num

def Mv (t : ℝ) (x : Vec) : Vec :=
  ![2 * (x 1 + x 2), 2 * x 0 + (1 + 3 * t) * x 1 + t * x 3, 2 * x 0 - x 2,
    t * x 1 + (1 + 2 * t) * x 3]

theorem eig_iff (t : ℝ) (x : Vec) (l : ℝ) : eig t x l ↔ Mv t x = l • x := by
  unfold eig
  rw [off4, off3]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i
    · simpa [Mv] using h0
    · norm_num at h1
      simpa [Mv] using h1
    · simpa [Mv] using h2
    · norm_num at h3
      simpa [Mv] using h3
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [Mv] at h0 h1 h2 h3
    refine ⟨h0, ?_, h2, ?_⟩
    · norm_num
      exact h1
    · norm_num
      exact h3

noncomputable def MM (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 2, 2, 0; 2, 1 + 3 * t, 0, t; 2, 0, -1, 0; 0, t, 0, 1 + 2 * t]

theorem MM_herm (t : ℝ) : (MM t).IsHermitian := by
  refine Matrix.IsHermitian.ext ?_
  intro i j
  fin_cases i <;> fin_cases j <;> simp [MM]

theorem MM_mulVec (t : ℝ) (x : Vec) : (MM t).mulVec x = Mv t x := by
  ext i
  fin_cases i <;> simp [MM, Mv, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem exists_basis (t : ℝ) : ∃ (s : Fin 4 → Vec) (l : Fin 4 → ℝ),
    (∀ i, eig t (s i) (l i)) ∧ (∀ i j, dot (s i) (s j) = if i = j then 1 else 0) := by
  have hM := MM_herm t
  refine ⟨fun i => ⇑(hM.eigenvectorBasis i), hM.eigenvalues, ?_, ?_⟩
  · intro i
    rw [eig_iff, ← MM_mulVec]
    exact hM.mulVec_eigenvectorBasis i
  · intro i j
    have h := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i j
    rw [← h]
    simp [dot, PiLp.inner_apply, mul_comm]

theorem L1 (t v0 v1 v2 : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 10000)
    (h : (2 * v0 + t * v1) ^ 2 ≤ (1 / 10000) ^ 2 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2)) :
    v0 ^ 2 ≤ 2 * (1 / 10000) ^ 2 * (v1 ^ 2 + v2 ^ 2) := by
  have ht2 : t ^ 2 ≤ (1 / 10000) ^ 2 := by nlinarith
  have h1 : t ^ 2 * v1 ^ 2 ≤ (1 / 10000) ^ 2 * v1 ^ 2 :=
    mul_le_mul_of_nonneg_right ht2 (sq_nonneg v1)
  linarith [sq_nonneg (2 * v0 + 2 * t * v1), sq_nonneg v2, sq_nonneg v1, sq_nonneg v0]

theorem pb (t x B : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : -B ≤ x ∧ x ≤ B) :
    -B ≤ t * x ∧ t * x ≤ B := by
  have hB : 0 ≤ B := by linarith [hx.1, hx.2]
  have e1 := mul_nonneg ht0 (sub_nonneg.2 hx.2)
  have e2 := mul_nonneg ht0 (by linarith [hx.1] : (0:ℝ) ≤ x + B)
  have e3 := mul_nonneg (sub_nonneg.2 ht1) hB
  constructor <;> linarith

theorem sqb (x B : ℝ) (hB : 0 ≤ B) (h : x ^ 2 ≤ B ^ 2) : -B ≤ x ∧ x ≤ B :=
  abs_le.mp (abs_le_of_sq_le_sq h hB)

theorem bsq (x B : ℝ) (hx : -B ≤ x ∧ x ≤ B) : x ^ 2 ≤ B ^ 2 := by
  have := mul_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x + B) (sub_nonneg.2 hx.2)
  linarith

theorem tsq (t x : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (t * x) ^ 2 ≤ x ^ 2 := by
  have h' : t ^ 2 ≤ 1 := by nlinarith
  have := mul_le_mul_of_nonneg_right h' (sq_nonneg x)
  linarith

theorem sq_ge (x : ℝ) (h : x ≤ -3) : 9 ≤ x ^ 2 := by nlinarith

theorem num (t p q r u : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 10000)
    (h2 : p ^ 2 + q ^ 2 + r ^ 2 ≤ (1 / 10000) ^ 2)
    (h1 : (2 * (u + r)) ^ 2 ≤ 2 * (1 / 10000) ^ 2 *
      ((2 * p + (1 + 3 * t) * q + t * (u - 1)) ^ 2 + (2 * p - 1 - r) ^ 2))
    (h3 : (-4 - 4 * t + 8 * p + 2 * (1 + 2 * t) * u + 2 * t * q - 2 * r) ^ 2 ≤
      2 * (1 / 10000) ^ 2 *
      ((4 * u + 4 * r + 2 * p + 8 * t * p + (1 + 6 * t + 10 * t * t) * q
          + (2 * t + 5 * t * t) * u - 2 * t - 5 * t * t) ^ 2
        + (1 + 4 * u + 5 * r - 2 * p) ^ 2)) : False := by
  have ht1 : t ≤ 1 := by linarith
  have hp2 : p ^ 2 ≤ (1 / 10000) ^ 2 := by linarith [sq_nonneg q, sq_nonneg r]
  have hq2 : q ^ 2 ≤ (1 / 10000) ^ 2 := by linarith [sq_nonneg p, sq_nonneg r]
  have hr2 : r ^ 2 ≤ (1 / 10000) ^ 2 := by linarith [sq_nonneg p, sq_nonneg q]
  have hp := sqb p (1 / 10000) (by norm_num) hp2
  have hq := sqb q (1 / 10000) (by norm_num) hq2
  have hr := sqb r (1 / 10000) (by norm_num) hr2
  have htq := pb t q (1 / 10000) ht0.le ht1 hq
  have htp := pb t p (1 / 10000) ht0.le ht1 hp
  -- bound on u
  have hc0 : -1 ≤ 2 * p + (1 + 3 * t) * q - t ∧ 2 * p + (1 + 3 * t) * q - t ≤ 1 := by
    constructor <;> linarith [htq.1, htq.2, hp.1, hp.2, hq.1, hq.2]
  have hc0sq := bsq _ _ hc0
  have htu2 := tsq t u ht0.le ht1
  have hc : (2 * p + (1 + 3 * t) * q + t * (u - 1)) ^ 2 ≤ 2 + 2 * u ^ 2 := by
    linarith [sq_nonneg ((2 * p + (1 + 3 * t) * q - t) - t * u)]
  have he : (2 * p - 1 - r) ^ 2 ≤ 2 ^ 2 := by
    apply bsq
    constructor <;> linarith [hp.1, hp.2, hr.1, hr.2]
  have hu2 : u ^ 2 ≤ (3 / 10000) ^ 2 := by
    linarith [sq_nonneg (u + 2 * r)]
  have hu := sqb u (3 / 10000) (by norm_num) hu2
  -- products
  have htu := pb t u (3 / 10000) ht0.le ht1 hu
  have httq := pb t (t * q) (1 / 10000) ht0.le ht1 htq
  have httu := pb t (t * u) (3 / 10000) ht0.le ht1 htu
  have htt := pb t t (1 / 10000) ht0.le ht1 ⟨by linarith, ht⟩
  have hC0 : -4 - 4 * t + 8 * p + 2 * (1 + 2 * t) * u + 2 * t * q - 2 * r ≤ -3 := by
    linarith [htq.1, htq.2, hp.1, hp.2, hq.1, hq.2, hr.1, hr.2, hu.1, hu.2, htu.1, htu.2]
  have hC0sq := sq_ge _ hC0
  have hC1 : -1 ≤ 4 * u + 4 * r + 2 * p + 8 * t * p + (1 + 6 * t + 10 * t * t) * q
          + (2 * t + 5 * t * t) * u - 2 * t - 5 * t * t ∧
      4 * u + 4 * r + 2 * p + 8 * t * p + (1 + 6 * t + 10 * t * t) * q
          + (2 * t + 5 * t * t) * u - 2 * t - 5 * t * t ≤ 1 := by
    constructor <;>
    linarith [htq.1, htq.2, hp.1, hp.2, hq.1, hq.2, hr.1, hr.2, hu.1, hu.2, htu.1, htu.2,
      htp.1, htp.2, httq.1, httq.2, httu.1, httu.2, htt.1, htt.2]
  have hC1sq := bsq _ _ hC1
  have hC2 : -2 ≤ 1 + 4 * u + 5 * r - 2 * p ∧ 1 + 4 * u + 5 * r - 2 * p ≤ 2 := by
    constructor <;> linarith [hp.1, hp.2, hr.1, hr.2, hu.1, hu.2]
  have hC2sq := bsq _ _ hC2
  linarith

theorem Mv0 (t : ℝ) (x : Vec) : Mv t x 0 = 2 * (x 1 + x 2) := by simp [Mv]
theorem Mv1 (t : ℝ) (x : Vec) : Mv t x 1 = 2 * x 0 + (1 + 3 * t) * x 1 + t * x 3 := by simp [Mv]
theorem Mv2 (t : ℝ) (x : Vec) : Mv t x 2 = 2 * x 0 - x 2 := by simp [Mv]
theorem Mv3 (t : ℝ) (x : Vec) : Mv t x 3 = t * x 1 + (1 + 2 * t) * x 3 := by simp [Mv]

theorem dot_lift_cur (y : Vec) : dot (lift y - current) (lift y - current)
    = (y 0) ^ 2 + (y 1 + y 3) ^ 2 + (y 2 - 1) ^ 2 := by
  simp [dot, lift, current, Fin.sum_univ_four]
  ring

theorem dot_tail_lift (t : ℝ) (z : Vec) : dot (tail t) (lift z) = 2 * z 0 + t * (z 1 + z 3) := by
  rw [tail_eq]
  simp [dot, lift, Fin.sum_univ_four]

theorem dot_lift_lift (z : Vec) : dot (lift z) (lift z)
    = (z 0) ^ 2 + (z 1 + z 3) ^ 2 + (z 2) ^ 2 := by
  simp [dot, lift, Fin.sum_univ_four]
  ring

theorem clause1 (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 10000) (z : Vec)
    (h : dot (tail t) (lift z) ^ 2 ≤ (1 / 10000) ^ 2 * dot (lift z) (lift z)) :
    (z 0) ^ 2 ≤ 2 * (1 / 10000) ^ 2 * ((z 1 + z 3) ^ 2 + (z 2) ^ 2) := by
  rw [dot_tail_lift, dot_lift_lift] at h
  exact L1 t _ _ _ ht0 ht h

theorem contra (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 10000) (y : Vec)
    (h2 : dot (lift y - current) (lift y - current) ≤ (1 / 10000) ^ 2)
    (c1 : dot (tail t) (lift (Mv t y)) ^ 2
      ≤ (1 / 10000) ^ 2 * dot (lift (Mv t y)) (lift (Mv t y)))
    (c2 : dot (tail t) (lift (Mv t (Mv t y))) ^ 2
      ≤ (1 / 10000) ^ 2 * dot (lift (Mv t (Mv t y))) (lift (Mv t (Mv t y)))) : False := by
  have a1 := clause1 t ht0.le ht _ c1
  have a2 := clause1 t ht0.le ht _ c2
  rw [dot_lift_cur] at h2
  simp only [Mv0, Mv1, Mv2, Mv3] at a1 a2
  refine num t (y 0) (y 1 + y 3) (y 2 - 1) (y 1 + 1) ht0 ht h2 ?_ ?_
  · linarith [a1]
  · linarith [a2]

def liftL : Vec →ₗ[ℝ] Vec where
  toFun := lift
  map_add' x y := by
    ext i
    fin_cases i <;> simp [lift]
    ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [lift]
    ring

def MvL (t : ℝ) : Vec →ₗ[ℝ] Vec where
  toFun := Mv t
  map_add' x y := by
    ext i
    fin_cases i <;> simp [Mv] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [Mv] <;> ring

theorem no_within (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 10000) (s : Fin 4 → Vec) (l : Fin 4 → ℝ)
    (hs : ∀ i, eig t (s i) (l i)) (I : Finset (Fin 4)) : ¬ within t (1 / 10000) s I := by
  rintro ⟨h1, v, hv, h2⟩
  have hW : Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4))))
      = (Submodule.span ℝ (s '' (I : Set (Fin 4)))).map liftL :=
    (Submodule.map_span liftL _).symm
  have hinv : ∀ y ∈ Submodule.span ℝ (s '' (I : Set (Fin 4))),
      Mv t y ∈ Submodule.span ℝ (s '' (I : Set (Fin 4))) := by
    have hle : Submodule.span ℝ (s '' (I : Set (Fin 4)))
        ≤ (Submodule.span ℝ (s '' (I : Set (Fin 4)))).comap (MvL t) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      show Mv t (s i) ∈ Submodule.span ℝ (s '' (I : Set (Fin 4)))
      rw [(eig_iff t _ _).mp (hs i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    exact fun y hy => hle hy
  rw [hW] at hv h1
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hv
  have m1 : liftL (Mv t y) ∈ (Submodule.span ℝ (s '' (I : Set (Fin 4)))).map liftL :=
    Submodule.mem_map_of_mem (hinv y hy)
  have m2 : liftL (Mv t (Mv t y)) ∈ (Submodule.span ℝ (s '' (I : Set (Fin 4)))).map liftL :=
    Submodule.mem_map_of_mem (hinv _ (hinv y hy))
  exact contra t ht0 ht y h2 (h1 _ m1) (h1 _ m2)

end OMA.S_arxiv_2507_16484

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_16484.main) := by
  rintro ⟨m₀, h⟩
  have ht0 : (0:ℝ) < (1 / 2) ^ (max 14 m₀) := by positivity
  have ht : ((1 / 2 : ℝ)) ^ (max 14 m₀) ≤ 1 / 10000 := by
    have h14 : ((1 / 2 : ℝ)) ^ (max 14 m₀) ≤ (1 / 2) ^ 14 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    have h14' : ((1 / 2 : ℝ)) ^ 14 ≤ 1 / 10000 := by norm_num
    exact le_trans h14 h14'
  obtain ⟨s, l, hs, ho⟩ := OMA.S_arxiv_2507_16484.exists_basis ((1 / 2 : ℝ) ^ (max 14 m₀))
  obtain ⟨I, hI⟩ := h (max 14 m₀) le_rfl s l hs ho
  exact OMA.S_arxiv_2507_16484.no_within _ ht0 ht s l hs I hI
