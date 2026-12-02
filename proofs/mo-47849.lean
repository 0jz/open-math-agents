import OMAStatements.S_mo_47849

/-!
# Disproof of `mo-47849` (Discrete gradient ascent cycles)

Proves `¬ type_of% @OMA.S_mo_47849.main` via an explicit counterexample on the `2 × 2` grid
`[0, 2]^2` using the strictly concave tilted-ellipse objective
`f (x, y) = -((x - 1)^2 + (y - 1)^2 + 9 * (x - y)^2)` with unique interior maximum `m = (1, 1)`.
The greedy clockwise-tie-breaking ascent walk enters an explicit period-8 figure-eight cycle
`(1, 1) → (2, 1) → (2, 2) → (1, 2) → (1, 1) → (0, 1) → (0, 0) → (1, 0) → (1, 1)`
visiting both `(0, 0)` and `(2, 2)`, which cannot lie in any `1 × 1` lattice cell
`{(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)}`.
-/

namespace OMA.D_mo_47849

open OMA.S_mo_47849

/-- Strictly concave tilted-ellipse objective with unique maximum at `(1, 1)`. -/
private def f (q : ℝ × ℝ) : ℝ :=
  -((q.1 - 1) * (q.1 - 1) + (q.2 - 1) * (q.2 - 1) + 9 * ((q.1 - q.2) * (q.1 - q.2)))

private lemma f_hasFDerivAt (q : ℝ × ℝ) :
    HasFDerivAt f
      (-((q.1 - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (q.1 - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((q.2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ + (q.2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (9 : ℝ) • ((q.1 - q.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (q.1 - q.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)))) q := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - 1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.sub_const 1
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 - 1) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd.sub_const 1
  have h12 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - p.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  exact (((h1.mul h1).add (h2.mul h2)).add ((h12.mul h12).const_mul 9)).neg

private lemma f_differentiable : Differentiable ℝ f :=
  fun q => (f_hasFDerivAt q).differentiableAt

private lemma f_lt_max (q : ℝ × ℝ) (hq : q ≠ (1, 1)) : f q < f (1, 1) := by
  have hne : q.1 ≠ 1 ∨ q.2 ≠ 1 := by
    by_contra h
    exact hq (Prod.ext (by_contra fun h1 => h (Or.inl h1)) (by_contra fun h2 => h (Or.inr h2)))
  unfold f
  rcases hne with h1 | h2
  · have hpos : 0 < (q.1 - 1) * (q.1 - 1) := mul_self_pos.mpr (sub_ne_zero.mpr h1)
    nlinarith [mul_self_nonneg (q.2 - 1), mul_self_nonneg (q.1 - q.2)]
  · have hpos : 0 < (q.2 - 1) * (q.2 - 1) := mul_self_pos.mpr (sub_ne_zero.mpr h2)
    nlinarith [mul_self_nonneg (q.1 - 1), mul_self_nonneg (q.1 - q.2)]

private lemma f_fderiv_ne_zero (q : ℝ × ℝ) (hq : q ≠ (1, 1)) : fderiv ℝ f q ≠ 0 := by
  intro hzero
  have hfd := (f_hasFDerivAt q).fderiv
  rw [hzero] at hfd
  have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) hfd.symm
  have e2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hfd.symm
  have hf1 : (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) = 1 := rfl
  have hf2 : (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) = 0 := rfl
  have hs1 : (ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) = 0 := rfl
  have hs2 : (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) = 1 := rfl
  simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hf1, hf2, hs1, hs2] at e1 e2
  exact hq (Prod.ext (by linarith) (by linarith))

private lemma f_strictConvex_superlevel (c : ℝ) : StrictConvex ℝ {q : ℝ × ℝ | c ≤ f q} := by
  intro x hx y hy hxy a b ha hb hab
  have hne : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra h
    exact hxy (Prod.ext (by_contra fun h1 => h (Or.inl h1)) (by_contra fun h2 => h (Or.inr h2)))
  have hqpos : 0 < (x.1 - y.1) * (x.1 - y.1) + (x.2 - y.2) * (x.2 - y.2) +
      9 * ((x.1 - y.1 - (x.2 - y.2)) * (x.1 - y.1 - (x.2 - y.2))) := by
    rcases hne with h1 | h2
    · have hp : 0 < (x.1 - y.1) * (x.1 - y.1) := mul_self_pos.mpr (sub_ne_zero.mpr h1)
      nlinarith [mul_self_nonneg (x.2 - y.2), mul_self_nonneg (x.1 - y.1 - (x.2 - y.2))]
    · have hp : 0 < (x.2 - y.2) * (x.2 - y.2) := mul_self_pos.mpr (sub_ne_zero.mpr h2)
      nlinarith [mul_self_nonneg (x.1 - y.1), mul_self_nonneg (x.1 - y.1 - (x.2 - y.2))]
  have hident : f (a • x + b • y) = a * f x + b * f y +
      a * b * ((x.1 - y.1) * (x.1 - y.1) + (x.2 - y.2) * (x.2 - y.2) +
        9 * ((x.1 - y.1 - (x.2 - y.2)) * (x.1 - y.1 - (x.2 - y.2)))) := by
    have hb_eq : b = 1 - a := by linarith
    simp only [f, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, hb_eq]
    ring
  have hgt : c < f (a • x + b • y) := by
    have hfx : c ≤ f x := hx
    have hfy : c ≤ f y := hy
    have hcomb : c ≤ a * f x + b * f y := by
      nlinarith [show c = a * c + b * c by linear_combination -c * hab]
    have habpos : 0 < a * b := mul_pos ha hb
    nlinarith
  refine mem_interior.mpr ⟨{q : ℝ × ℝ | c < f q}, fun _ hq => show c ≤ f _ from le_of_lt hq,
    isOpen_lt continuous_const f_differentiable.continuous, hgt⟩

/-- The 8 states of the figure-eight ascent cycle in `[0, 2]^2`. -/
private def cyc : Fin 8 → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 1), (2, 1))
  | 1 => ((2, 1), (2, 2))
  | 2 => ((2, 2), (1, 2))
  | 3 => ((1, 2), (1, 1))
  | 4 => ((1, 1), (0, 1))
  | 5 => ((0, 1), (0, 0))
  | 6 => ((0, 0), (1, 0))
  | 7 => ((1, 0), (1, 1))

private def walk (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  cyc ⟨k % 8, Nat.mod_lt k (by decide)⟩

private lemma cyc_step (r : Fin 8) :
    IsStep 2 f (cyc r) (cyc ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) := by
  fin_cases r <;>
    (refine ⟨rfl, by decide, by decide, by simp only [cyc, inBox, Nat.cast_ofNat]; omega, ?_⟩
     intro d hd hne1 hne2 hbox
     simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
     rcases hd with rfl | rfl | rfl | rfl <;>
       (simp only [cyc, inBox, toR, f, Prod.mk_add_mk, Nat.cast_ofNat] at hne1 hne2 hbox ⊢
        solve
          | exact absurd (by decide) hne1
          | exact absurd (by decide) hne2
          | (exfalso; omega)
          | (left; norm_num)
          | (right; exact ⟨by norm_num, by decide⟩)))

private lemma walk_step (k : ℕ) : IsStep 2 f (walk k) (walk (k + 1)) := by
  have hmod : (k + 1) % 8 = (k % 8 + 1) % 8 := by omega
  have h1 : walk (k + 1) = cyc ⟨(k % 8 + 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
    unfold walk
    congr 1
    exact Fin.ext hmod
  rw [h1]
  exact cyc_step ⟨k % 8, Nat.mod_lt k (by decide)⟩

private theorem disproof_main : ¬ type_of% @OMA.S_mo_47849.main := by
  intro hmain
  obtain ⟨i, j, hset, _⟩ := hmain 2 f (1, 1) (by norm_num) f_lt_max f_differentiable
    f_fderiv_ne_zero f_strictConvex_superlevel walk (by decide) walk_step 0 8 (by decide) rfl
  have hmem00 : ((0 : ℤ), (0 : ℤ)) ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Set (ℤ × ℤ)) := by
    rw [← hset]
    exact ⟨5, Nat.zero_le 5, rfl⟩
  have hmem22 : ((2 : ℤ), (2 : ℤ)) ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Set (ℤ × ℤ)) := by
    rw [← hset]
    exact ⟨1, Nat.zero_le 1, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem00 hmem22
  omega

end OMA.D_mo_47849

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) :=
  OMA.D_mo_47849.disproof_main
