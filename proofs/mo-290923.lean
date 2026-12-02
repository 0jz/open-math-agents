import OMAStatements.S_mo_290923
import Mathlib

namespace W212
noncomputable def bvec : lp (fun _ : ℕ => ℝ) 1 :=
  ⟨fun n => (1/2:ℝ)^n, by
    apply memℓp_gen
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have : (fun i : ℕ => ‖(1/2:ℝ)^i‖) = fun i : ℕ => (1/2:ℝ)^i := by
      funext i; rw [Real.norm_of_nonneg (by positivity)]
    rw [this]
    exact summable_geometric_two⟩

theorem bvec_apply (n : ℕ) : bvec n = (1/2:ℝ)^n := rfl

theorem single_eq (f : lp (fun _ : ℕ => ℝ) 1) (k : ℕ) :
    lp.single 1 k (f k) = (f k) • (lp.single 1 k (1:ℝ) : lp (fun _ : ℕ => ℝ) 1) := by
  ext j
  simp only [lp.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = k
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem phi_sum (φ : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] ℝ) (f : lp (fun _ : ℕ => ℝ) 1) :
    HasSum (fun k : ℕ => f k * φ (lp.single 1 k (1:ℝ))) (φ f) := by
  have : Fact ((1:ENNReal) ≤ 1) := ⟨le_refl _⟩
  have h := (lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 1) ENNReal.one_ne_top f).mapL φ
  have e : (fun k : ℕ => φ (lp.single 1 k (f k))) = fun k : ℕ => f k * φ (lp.single 1 k (1:ℝ)) := by
    funext k
    rw [single_eq f k, map_smul, smul_eq_mul]
  rw [e] at h
  exact h
theorem finsupp_of_mem (x : lp (fun _ : ℕ => ℝ) 1)
    (hxa : x ∈ Submodule.span {c : ℝ // 0 ≤ c} (Set.range (fun k : ℕ => (lp.single 1 k (1:ℝ) : lp (fun _ : ℕ => ℝ) 1)))) :
    ∃ N : ℕ, ∀ n, N ≤ n → x n = 0 := by
  induction hxa using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    refine ⟨k + 1, fun n hn => ?_⟩
    have : n ≠ k := by omega
    simp [Pi.single_eq_of_ne this]
  | zero => exact ⟨0, fun n _ => rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨N1, h1⟩ := hy
    obtain ⟨N2, h2⟩ := hz
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have a1 := h1 n (le_trans (le_max_left _ _) hn)
    have a2 := h2 n (le_trans (le_max_right _ _) hn)
    simp [a1, a2]
  | smul c y _ hy =>
    obtain ⟨N1, h1⟩ := hy
    refine ⟨N1, fun n hn => ?_⟩
    have a1 := h1 n hn
    show (c : ℝ) * y n = 0
    rw [a1, mul_zero]

theorem mult_of_mem (x : lp (fun _ : ℕ => ℝ) 1)
    (hxb : x ∈ Submodule.span {c : ℝ // 0 ≤ c} (Set.range (fun _ : ℕ => bvec))) :
    ∃ c : ℝ, ∀ n, x n = c * bvec n := by
  induction hxb using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact ⟨1, fun n => by simp⟩
  | zero => exact ⟨0, fun n => by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy
    obtain ⟨c2, h2⟩ := hz
    refine ⟨c1 + c2, fun n => ?_⟩
    have a1 := h1 n
    have a2 := h2 n
    simp [a1, a2, add_mul]
  | smul c y _ hy =>
    obtain ⟨c1, h1⟩ := hy
    refine ⟨c * c1, fun n => ?_⟩
    show (c : ℝ) * y n = _
    rw [h1 n, mul_assoc]

end W212

open W212 in
theorem OMA.solution : type_of% @OMA.S_mo_290923.main := by
  intro H
  obtain ⟨φ, hφ, hA, hB⟩ := H (fun k => lp.single 1 k (1:ℝ)) (fun _ => bvec)
    (by
      intro k n
      simp only [lp.single_apply]
      by_cases h : n = k
      · subst h; simp
      · simp [Pi.single_eq_of_ne h])
    (by intro k n; rw [bvec_apply]; positivity)
    (by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxa, hxb⟩
        have h1 := finsupp_of_mem x hxa
        have h2 := mult_of_mem x hxb
        obtain ⟨N, hN⟩ := h1
        obtain ⟨c, hc⟩ := h2
        have hc0 : c = 0 := by
          have := hN N le_rfl
          rw [hc N, bvec_apply] at this
          have hp : (0:ℝ) < (1/2:ℝ)^N := by positivity
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · exact absurd h hp.ne'
        ext n
        rw [hc n, hc0, zero_mul]
        rfl
      · rintro rfl
        exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)
  have hA' : ∀ k : ℕ, 0 ≤ φ (lp.single 1 k (1:ℝ)) := fun k =>
    hA _ (Submodule.subset_span ⟨k, rfl⟩)
  have hB' : φ bvec ≤ 0 := hB _ (Submodule.subset_span ⟨0, rfl⟩)
  have hs := phi_sum φ bvec
  have hz : ∀ k : ℕ, φ (lp.single 1 k (1:ℝ)) = 0 := by
    intro k
    have hnn : ∀ j : ℕ, 0 ≤ bvec j * φ (lp.single 1 j (1:ℝ)) := by
      intro j
      rw [bvec_apply]
      exact mul_nonneg (by positivity) (hA' j)
    have hle := le_hasSum hs k (fun j _ => hnn j)
    have h0 : bvec k * φ (lp.single 1 k (1:ℝ)) = 0 := le_antisymm (le_trans hle hB') (hnn k)
    rw [bvec_apply] at h0
    have hp : (0:ℝ) < (1/2:ℝ)^k := by positivity
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hp.ne'
    · exact h
  apply hφ
  ext f
  have hf := phi_sum φ f
  simp only [hz, mul_zero] at hf
  exact hf.unique hasSum_zero
