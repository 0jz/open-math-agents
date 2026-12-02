import OMAStatements.S_mo_272771
import Mathlib

namespace OMA.P272

noncomputable def phi (l a x : ℝ) : ℝ := (x + a) * Real.exp (-(l * x))

noncomputable def psi (l x : ℝ) : ℝ := Real.exp (-(l * x))

theorem phi_hasDeriv (l a x : ℝ) :
    HasDerivAt (phi l a) (1 * Real.exp (-(l * x)) + (x + a) * (Real.exp (-(l * x)) * -(l * 1))) x := by
  have h1 : HasDerivAt (fun x : ℝ => x + a) 1 x := (hasDerivAt_id x).add_const a
  have h2 : HasDerivAt (fun x : ℝ => -(l * x)) (-(l * 1)) x := ((hasDerivAt_id x).const_mul l).neg
  exact h1.mul h2.exp

theorem psi_hasDeriv (l x : ℝ) :
    HasDerivAt (psi l) (Real.exp (-(l * x)) * -(l * 1)) x := by
  have h2 : HasDerivAt (fun x : ℝ => -(l * x)) (-(l * 1)) x := ((hasDerivAt_id x).const_mul l).neg
  exact h2.exp

/-- key exponential comparison: for x ≤ y, exp(-l y) * u = exp(-l x) with u ≥ 1 + l (y - x). -/
theorem exp_split (l x y : ℝ) :
    Real.exp (-(l * y)) * Real.exp (l * (y - x)) = Real.exp (-(l * x)) := by
  rw [← Real.exp_add]; congr 1; ring

theorem phi_convex (l a : ℝ) (hl : 0 < l) (ha : 2 ≤ l * a) :
    ConvexOn ℝ (Set.Ici 0) (phi l a) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0)
  · exact fun x _ => (phi_hasDeriv l a x).continuousAt.continuousWithinAt
  · exact fun x _ => (phi_hasDeriv l a x).differentiableAt.differentiableWithinAt
  · have hd : deriv (phi l a) = fun x =>
        1 * Real.exp (-(l * x)) + (x + a) * (Real.exp (-(l * x)) * -(l * 1)) :=
      funext fun x => (phi_hasDeriv l a x).deriv
    rw [hd, interior_Ici]
    intro x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    have hs := exp_split l x y
    have hu := Real.add_one_le_exp (l * (y - x))
    have hE := Real.exp_pos (-(l * x))
    have hF := Real.exp_pos (-(l * y))
    have hU := Real.exp_pos (l * (y - x))
    set E := Real.exp (-(l * x))
    set F := Real.exp (-(l * y))
    set U := Real.exp (l * (y - x))
    have hyx : 0 ≤ y - x := by linarith
    have hlh : 0 ≤ l * (y - x) := mul_nonneg hl.le hyx
    have ht : 1 ≤ l * (x + a) - 1 := by nlinarith
    -- want E (1 - l(x+a)) ≤ F (1 - l(y+a)); multiply by U
    have key : (l * (x + a) - 1) * (l * (y - x) + 1) ≥ l * (y + a) - 1 := by nlinarith
    have key2 : (1 - l * (x + a)) * U ≤ 1 - l * (y + a) := by nlinarith
    have : (1 * E + (x + a) * (E * -(l * 1))) * U ≤ (1 * F + (y + a) * (F * -(l * 1))) * U := by
      have e1 : (1 * E + (x + a) * (E * -(l * 1))) * U = E * ((1 - l * (x + a)) * U) := by ring
      have e2 : (1 * F + (y + a) * (F * -(l * 1))) * U = (F * U) * (1 - l * (y + a)) := by ring
      rw [e1, e2, hs]
      exact mul_le_mul_of_nonneg_left key2 hE.le
    exact le_of_mul_le_mul_right this hU

theorem psi_convex (l : ℝ) (hl : 0 < l) : ConvexOn ℝ (Set.Ici 0) (psi l) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0)
  · exact fun x _ => (psi_hasDeriv l x).continuousAt.continuousWithinAt
  · exact fun x _ => (psi_hasDeriv l x).differentiableAt.differentiableWithinAt
  · have hd : deriv (psi l) = fun x => Real.exp (-(l * x)) * -(l * 1) :=
      funext fun x => (psi_hasDeriv l x).deriv
    rw [hd]
    intro x _ y _ hxy
    have : Real.exp (-(l * y)) ≤ Real.exp (-(l * x)) :=
      Real.exp_le_exp.2 (by nlinarith)
    simp only [mul_one, mul_neg]
    linarith [mul_le_mul_of_nonneg_left this hl.le]

theorem phi_nonneg (l a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ phi l a x :=
  mul_nonneg (by linarith) (Real.exp_pos _).le

theorem phi_anti (l a : ℝ) (hl : 0 < l) (ha : 2 ≤ l * a) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    phi l a y ≤ phi l a x := by
  unfold phi
  have hs := exp_split l x y
  have hu := Real.add_one_le_exp (l * (y - x))
  have hE := Real.exp_pos (-(l * x))
  have hF := Real.exp_pos (-(l * y))
  have hU := Real.exp_pos (l * (y - x))
  set E := Real.exp (-(l * x))
  set F := Real.exp (-(l * y))
  set U := Real.exp (l * (y - x))
  have hyx : 0 ≤ y - x := by linarith
  have ha0 : 0 < a := by
    by_contra h
    push Not at h
    nlinarith
  have hxa : 0 ≤ x + a := by linarith
  have h2 : (x + a) * (l * (y - x) + 1) ≤ (x + a) * U := mul_le_mul_of_nonneg_left hu hxa
  have h3 : 1 ≤ l * (x + a) := by nlinarith
  have h1 : y + a ≤ (x + a) * U := by nlinarith [mul_le_mul_of_nonneg_right h3 hyx]
  have : (y + a) * F * U ≤ (x + a) * E * U := by
    have e1 : (y + a) * F * U = (y + a) * (F * U) := by ring
    rw [e1, hs]
    nlinarith
  exact le_of_mul_le_mul_right this hU

theorem psi_anti (l : ℝ) (hl : 0 < l) (x y : ℝ) (hxy : x ≤ y) : psi l y ≤ psi l x :=
  Real.exp_le_exp.2 (by nlinarith)

theorem phipsi (l a x : ℝ) (k : ℕ) (hl : l * ((k : ℝ) + 1) = Real.log 2) :
    phi l a x ^ k * psi l x = (x + a) ^ k * (2 : ℝ) ^ (-x) := by
  unfold phi psi
  rw [mul_pow, mul_assoc, ← pow_succ, ← Real.exp_nat_mul, Real.rpow_def_of_pos two_pos]
  congr 2
  rw [← hl]
  push_cast
  ring

theorem sum_ge (n k : ℕ) (a c : ℝ) (ha : 1 ≤ a) (hc : c = 1 / ((a + k) ^ k * (k.factorial : ℝ))) :
    c * ((n : ℝ) + a) ^ k ≤ ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) := by
  have hA : 0 < a + k := by positivity
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hc0 : 0 < c := by rw [hc]; positivity
  rcases lt_or_ge n k with hnk | hkn
  · have h1 : (n : ℝ) + a ≤ a + k := by
      have : (n : ℝ) ≤ k := by exact_mod_cast hnk.le
      linarith
    have h2 : ((n : ℝ) + a) ^ k ≤ (a + k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    have h3 : c * (a + k) ^ k ≤ 1 := by
      rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
      nlinarith [pow_pos hA k]
    have h4 : (1 : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) := by
      have := Finset.single_le_sum (f := fun i => (n.choose i : ℝ)) (fun i _ => by positivity)
        (Finset.mem_range.2 (Nat.succ_pos k))
      simpa using this
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0.le]
  · have hm : (((n + 1 - k : ℕ)) : ℝ) = (n : ℝ) + 1 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    set m : ℝ := (((n + 1 - k : ℕ)) : ℝ) with hmdef
    have hm1 : 1 ≤ m := by
      rw [hm]; have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      linarith
    have h1 : (n : ℝ) + a ≤ (a + k) * m := by
      rw [hm] at hm1 ⊢
      have hk0 : (0 : ℝ) ≤ k := by positivity
      nlinarith
    have h2 : ((n : ℝ) + a) ^ k ≤ ((a + k) * m) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    have h3 : c * ((a + k) * m) ^ k = m ^ k / k.factorial := by
      rw [hc, mul_pow]; field_simp
    have h4 := Nat.pow_le_choose (α := ℝ) k n
    have h5 : (n.choose k : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) :=
      Finset.single_le_sum (f := fun i => (n.choose i : ℝ)) (fun i _ => by positivity)
        (Finset.mem_range.2 (Nat.lt_succ_self k))
    have h6 : c * ((n : ℝ) + a) ^ k ≤ c * ((a + k) * m) ^ k := mul_le_mul_of_nonneg_left h2 hc0.le
    rw [h3] at h6
    exact h6.trans (h4.trans h5)

end OMA.P272

theorem OMA.solution : type_of% @OMA.S_mo_272771.main := by
  intro k
  set l : ℝ := Real.log 2 / ((k : ℝ) + 1) with hldef
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hl : 0 < l := div_pos hlog hk1
  have hlk : l * ((k : ℝ) + 1) = Real.log 2 := by rw [hldef]; field_simp
  have hl1 : l < 1 := by
    rw [hldef, div_lt_one hk1]
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  set a : ℝ := 2 / l with hadef
  have hla : 2 ≤ l * a := by rw [hadef]; field_simp; rfl
  have ha1 : 1 ≤ a := by
    rw [hadef, le_div_iff₀ hl]; linarith
  set c : ℝ := 1 / ((a + k) ^ k * (k.factorial : ℝ)) with hcdef
  have hc0 : 0 < c := by
    rw [hcdef]
    have : 0 < a + k := by positivity
    have : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    positivity
  refine ⟨fun x => c * (OMA.P272.phi l a x ^ k * OMA.P272.psi l x), ?_, ?_, ?_⟩
  · have hφ := OMA.P272.phi_convex l a hl hla
    have hφ0 : ∀ ⦃x : ℝ⦄, x ∈ Set.Ici (0 : ℝ) → 0 ≤ OMA.P272.phi l a x :=
      fun x hx => OMA.P272.phi_nonneg l a x (by linarith) hx
    have hpow := hφ.pow hφ0 k
    have hmono : MonovaryOn (OMA.P272.phi l a ^ k) (OMA.P272.psi l) (Set.Ici 0) := by
      intro i hi j hj hlt
      have hji : j < i := by
        by_contra h
        push Not at h
        have := OMA.P272.psi_anti l hl i j h
        linarith
      exact pow_le_pow_left₀ (hφ0 hi) (OMA.P272.phi_anti l a hl hla j i hj hji.le) k
    have hprod := hpow.mul (OMA.P272.psi_convex l hl)
      (fun x hx => pow_nonneg (hφ0 hx) k) (fun x _ => (Real.exp_pos _).le) hmono
    exact hprod.smul hc0.le
  · intro n
    dsimp only
    rw [OMA.P272.phipsi l a n k hlk]
    have := OMA.P272.sum_ge n k a c ha1 hcdef
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h2.le]
  · refine ⟨c, hc0, Filter.eventually_atTop.2 ⟨0, fun x hx => ?_⟩⟩
    dsimp only
    rw [OMA.P272.phipsi l a x k hlk]
    have h1 : x ^ k ≤ (x + a) ^ k := pow_le_pow_left₀ hx (by linarith) k
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-x) := by positivity
    have := mul_le_mul_of_nonneg_left h1 h2.le
    nlinarith [mul_le_mul_of_nonneg_left this hc0.le]
