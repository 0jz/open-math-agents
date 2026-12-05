import OMAStatements.S_mo_356802
import Mathlib

namespace Aux356802

-- `f d = 1 / d ^ 2`, with the Lean convention `f 0 = 0`.
noncomputable def f (d : ℤ) : ℝ := ((d : ℝ) ^ 2)⁻¹

lemma f_nonneg (d : ℤ) : 0 ≤ f d := by unfold f; positivity

lemma f_zero : f 0 = 0 := by simp [f]

lemma sum_Icc (M : ℕ) :
    ∑ d ∈ Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1), f d ≤ 4 - 2 / ((M : ℝ) + 1) := by
  induction M with
  | zero =>
    have h : Finset.Icc (-(((0 : ℕ) : ℤ) + 1)) (((0 : ℕ) : ℤ) + 1) = {-1, 0, 1} := by decide
    rw [h]
    simp [f]
    norm_num
  | succ M ih =>
    have h : Finset.Icc (-(((M + 1 : ℕ) : ℤ) + 1)) (((M + 1 : ℕ) : ℤ) + 1)
        = insert (-((M : ℤ) + 2)) (insert ((M : ℤ) + 2)
            (Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1))) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [h, Finset.sum_insert, Finset.sum_insert]
    · have h1 : f (-((M : ℤ) + 2)) = 1 / ((M : ℝ) + 2) ^ 2 := by
        unfold f; push_cast; ring
      have h2 : f ((M : ℤ) + 2) = 1 / ((M : ℝ) + 2) ^ 2 := by
        unfold f; push_cast; ring
      rw [h1, h2]
      have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have key : 1 / ((M : ℝ) + 2) ^ 2 + 1 / ((M : ℝ) + 2) ^ 2
          ≤ 2 / ((M : ℝ) + 1) - 2 / ((M : ℝ) + 1 + 1) := by
        rw [← add_div, div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_Icc, Finset.mem_insert]; omega

lemma sum_range (k i : ℕ) (hi : i < k) :
    ∑ i' ∈ Finset.range k, f ((i' : ℤ) - (i : ℤ)) ≤ 4 := by
  have h1 : ∑ d ∈ (Finset.range k).map
      ⟨fun i' : ℕ => (i' : ℤ) - (i : ℤ), fun a b h => by simpa using h⟩, f d
      = ∑ i' ∈ Finset.range k, f ((i' : ℤ) - (i : ℤ)) := Finset.sum_map _ _ _
  rw [← h1]
  have h2 : (Finset.range k).map
      ⟨fun i' : ℕ => (i' : ℤ) - (i : ℤ), fun a b h => by simpa using h⟩
      ⊆ Finset.Icc (-((k : ℤ) + 1)) ((k : ℤ) + 1) := by
    intro d hd
    simp only [Finset.mem_map, Finset.mem_range] at hd
    obtain ⟨i', hi', rfl⟩ := hd
    rw [Finset.mem_Icc]
    show -((k : ℤ) + 1) ≤ (i' : ℤ) - (i : ℤ) ∧ (i' : ℤ) - (i : ℤ) ≤ (k : ℤ) + 1
    omega
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg h2 (fun d _ _ => f_nonneg d)
  have h4 := sum_Icc k
  have h5 : (0 : ℝ) ≤ 2 / ((k : ℝ) + 1) := by positivity
  linarith

lemma sum_fin (k : ℕ) (i : Fin k) :
    ∑ i' : Fin k, f (((i' : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ≤ 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun i' : ℕ => f ((i' : ℤ) - ((i : ℕ) : ℤ))) k]
  exact sum_range k i i.2

lemma real_bound (a u v : ℝ) (ha : 0 < a) :
    (a ^ 2 * (u ^ 2 + v ^ 2))⁻¹ ≤ (a ^ 2)⁻¹ * ((u ^ 2)⁻¹ + (v ^ 2)⁻¹) := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hu : 0 ≤ (u ^ 2)⁻¹ := by positivity
  have hv : 0 ≤ (v ^ 2)⁻¹ := by positivity
  by_cases h : u = 0
  · subst h
    rw [show a ^ 2 * ((0 : ℝ) ^ 2 + v ^ 2) = a ^ 2 * v ^ 2 by ring, mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ha2.le)
  · have hu2 : 0 < u ^ 2 := by positivity
    have h1 : (a ^ 2 * (u ^ 2 + v ^ 2))⁻¹ ≤ (a ^ 2)⁻¹ * (u ^ 2)⁻¹ := by
      rw [← mul_inv]
      apply inv_anti₀ (by positivity)
      nlinarith [sq_nonneg v]
    exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ha2.le))

-- The grid point with coordinates `(a * q.1, a * q.2)`.
noncomputable def P (a : ℝ) (k : ℕ) (q : Fin k × Fin k) : EuclideanSpace ℝ (Fin 2) :=
  !₂[a * ((q.1 : ℕ) : ℝ), a * ((q.2 : ℕ) : ℝ)]

lemma norm_sq_P (a : ℝ) (k : ℕ) (q : Fin k × Fin k) :
    ‖P a k q‖ ^ 2 = a ^ 2 * (((q.1 : ℕ) : ℝ) ^ 2 + ((q.2 : ℕ) : ℝ) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [P, Fin.sum_univ_two]
  ring

lemma norm_sq_sub (a : ℝ) (k : ℕ) (p q : Fin k × Fin k) :
    ‖P a k p - P a k q‖ ^ 2
      = a ^ 2 * ((((q.1 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) ^ 2
          + (((q.2 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [P, Fin.sum_univ_two]
  ring

lemma P_injective (a : ℝ) (ha : 0 < a) (k : ℕ) : Function.Injective (P a k) := by
  intro p q h
  have h0 : ‖P a k p - P a k q‖ ^ 2 = 0 := by rw [h]; simp
  rw [norm_sq_sub] at h0
  have ha2 : 0 < a ^ 2 := by positivity
  have h1 : (((q.1 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) ^ 2
      + (((q.2 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) ^ 2 = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h ha2.ne'
    · exact h
  have e1 : ((q.1 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ) = 0 := by
    nlinarith [sq_nonneg (((q.1 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)),
      sq_nonneg (((q.2 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ))]
  have e2 : ((q.2 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) = 0 := by
    nlinarith [sq_nonneg (((q.1 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)),
      sq_nonneg (((q.2 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ))]
  have e1' : (q.1 : ℕ) = (p.1 : ℕ) := by exact_mod_cast sub_eq_zero.mp e1
  have e2' : (q.2 : ℕ) = (p.2 : ℕ) := by exact_mod_cast sub_eq_zero.mp e2
  exact Prod.ext (Fin.ext e1'.symm) (Fin.ext e2'.symm)

lemma term_le (a : ℝ) (ha : 0 < a) (k : ℕ) (p q : Fin k × Fin k) :
    (‖P a k p - P a k q‖ ^ 2)⁻¹
      ≤ (a ^ 2)⁻¹ * (f (((q.1 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ))
          + f (((q.2 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ))) := by
  rw [norm_sq_sub]
  have := real_bound a (((q.1 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ))
    (((q.2 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) ha
  unfold f
  push_cast
  exact this

lemma sum_grid (a : ℝ) (ha : 0 < a) (k : ℕ) (p : Fin k × Fin k) :
    ∑ q : Fin k × Fin k, (‖P a k p - P a k q‖ ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ * (8 * (k : ℝ)) := by
  have ha2 : 0 ≤ (a ^ 2)⁻¹ := by positivity
  calc ∑ q : Fin k × Fin k, (‖P a k p - P a k q‖ ^ 2)⁻¹
      ≤ ∑ q : Fin k × Fin k, (a ^ 2)⁻¹ * (f (((q.1 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ))
          + f (((q.2 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ))) :=
        Finset.sum_le_sum (fun q _ => term_le a ha k p q)
    _ = (a ^ 2)⁻¹ * ((k : ℝ) * ∑ i' : Fin k, f (((i' : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ))
          + (k : ℝ) * ∑ j' : Fin k, f (((j' : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ))) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
    _ ≤ (a ^ 2)⁻¹ * (8 * (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ ha2
        have h1 := sum_fin k p.1
        have h2 := sum_fin k p.2
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith

-- The grid configuration on `Fin (k * k)`.
noncomputable def cfg (a : ℝ) (k : ℕ) (n : Fin (k * k)) : EuclideanSpace ℝ (Fin 2) :=
  P a k (finProdFinEquiv.symm n)

lemma cfg_injective (a : ℝ) (ha : 0 < a) (k : ℕ) : Function.Injective (cfg a k) :=
  (P_injective a ha k).comp finProdFinEquiv.symm.injective

lemma inner_le (a : ℝ) (ha : 0 < a) (k : ℕ) (n : Fin (k * k)) :
    ∑ m ∈ Finset.univ.filter (fun m => m ≠ n), (‖cfg a k n - cfg a k m‖ ^ 2)⁻¹
      ≤ (a ^ 2)⁻¹ * (8 * (k : ℝ)) := by
  calc ∑ m ∈ Finset.univ.filter (fun m => m ≠ n), (‖cfg a k n - cfg a k m‖ ^ 2)⁻¹
      ≤ ∑ m : Fin (k * k), (‖cfg a k n - cfg a k m‖ ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun m _ _ => by positivity)
    _ = ∑ q : Fin k × Fin k, (‖P a k (finProdFinEquiv.symm n) - P a k q‖ ^ 2)⁻¹ :=
        Equiv.sum_comp finProdFinEquiv.symm
          (fun q => (‖P a k (finProdFinEquiv.symm n) - P a k q‖ ^ 2)⁻¹)
    _ ≤ (a ^ 2)⁻¹ * (8 * (k : ℝ)) := sum_grid a ha k _

lemma F_le (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : 0 < k) :
    OMA.S_mo_356802.F (cfg a k) ≤ 8 / ((k : ℝ) * a ^ 2) := by
  unfold OMA.S_mo_356802.F
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ∑ n : Fin (k * k), ∑ m ∈ Finset.univ.filter (fun m => m ≠ n),
      (‖cfg a k n - cfg a k m‖ ^ 2)⁻¹ ≤ ∑ n : Fin (k * k), (a ^ 2)⁻¹ * (8 * (k : ℝ)) :=
    Finset.sum_le_sum (fun n _ => inner_le a ha k n)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : (0 : ℝ) ≤ 1 / (((k * k : ℕ) : ℝ)) ^ 2 := by positivity
  calc 1 / (((k * k : ℕ) : ℝ)) ^ 2 * ∑ n : Fin (k * k),
        ∑ m ∈ Finset.univ.filter (fun m => m ≠ n), (‖cfg a k n - cfg a k m‖ ^ 2)⁻¹
      ≤ 1 / (((k * k : ℕ) : ℝ)) ^ 2 * (((k * k : ℕ) : ℝ) * ((a ^ 2)⁻¹ * (8 * (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = 8 / ((k : ℝ) * a ^ 2) := by
        push_cast
        field_simp

lemma confNorm_lt (c : ℝ) (hc : 0 < c) (k : ℕ) (hk : 0 < k) :
    OMA.S_mo_356802.confNorm (cfg (c / 2) k) < c * ((k * k : ℕ) : ℝ) := by
  unfold OMA.S_mo_356802.confNorm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < c * ((k * k : ℕ) : ℝ) := by push_cast; positivity
  rw [Real.sqrt_lt' hpos]
  have h1 : ∑ n : Fin (k * k), ‖cfg (c / 2) k n‖ ^ 2
      ≤ ∑ n : Fin (k * k), (c / 2) ^ 2 * (2 * (k : ℝ) ^ 2) := by
    apply Finset.sum_le_sum
    intro n _
    unfold cfg
    rw [norm_sq_P]
    have hc2 : 0 ≤ (c / 2) ^ 2 := by positivity
    apply mul_le_mul_of_nonneg_left _ hc2
    have b1 : (((finProdFinEquiv.symm n).1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast (finProdFinEquiv.symm n).1.2.le
    have b2 : (((finProdFinEquiv.symm n).2 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast (finProdFinEquiv.symm n).2.2.le
    have n1 : (0 : ℝ) ≤ (((finProdFinEquiv.symm n).1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have n2 : (0 : ℝ) ≤ (((finProdFinEquiv.symm n).2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : ((k * k : ℕ) : ℝ) * ((c / 2) ^ 2 * (2 * (k : ℝ) ^ 2))
      < (c * ((k * k : ℕ) : ℝ)) ^ 2 := by
    push_cast
    have : 0 < c ^ 2 * (k : ℝ) ^ 4 := by positivity
    nlinarith
  linarith

end Aux356802

theorem OMA.solution : type_of% @OMA.S_mo_356802.main := by
  rintro ⟨c, hc, N₀, h⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (max (N₀ : ℝ) (max 1 (32 / c ^ 2)))
  have hk1 : (1 : ℝ) ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk32 : 32 / c ^ 2 ≤ (k : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hkN : N₀ ≤ k := by exact_mod_cast le_trans (le_max_left _ _) hk
  have hkpos : 0 < k := by exact_mod_cast lt_of_lt_of_le one_pos hk1
  have hN : k * k ≥ N₀ := le_trans hkN (Nat.le_mul_self k)
  have hc2 : 0 < c / 2 := by positivity
  have hF : OMA.S_mo_356802.F (Aux356802.cfg (c / 2) k) ≤ 1 := by
    refine le_trans (Aux356802.F_le (c / 2) hc2 k hkpos) ?_
    have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
    rw [div_le_one (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hk32
    nlinarith
  have h1 := h (k * k) hN (Aux356802.cfg (c / 2) k) (Aux356802.cfg_injective (c / 2) hc2 k) hF
  have h2 := Aux356802.confNorm_lt c hc k hkpos
  linarith
