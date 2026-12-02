import OMAStatements.S_mo_165461

open Filter Set MeasureTheory Polynomial
open scoped Topology BigOperators

namespace OMA.S_mo_165461

noncomputable abbrev hc (N T j : ℕ) : ℝ := ordinaryHypergeometricCoefficient (-(T : ℝ)) ((N : ℝ) + 1) ((N : ℝ) + 2 - T) j

lemma fsum (N T : ℕ) (x : ℝ) : F N T x = ∑ k ∈ Finset.range (T + 1), hc N T k * x ^ k := by
  unfold F ordinaryHypergeometric
  rw [ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := Finset.range (T + 1))]
  · simp [smul_eq_mul]
  · intro k hk
    have hk' : T < k := by simp only [Finset.mem_range] at hk; omega
    have h := ordinaryHypergeometricSeries_eq_zero_of_neg_nat (𝔸 := ℝ) (a := -(T : ℝ)) (b := (N : ℝ) + 1) (c := (N : ℝ) + 2 - T) (Or.inl (neg_neg (T : ℝ)).symm) (n := k) hk'
    rw [← ordinaryHypergeometricSeries_apply_eq, h]
    rfl

lemma fcont (N T : ℕ) : Continuous (F N T) := by
  have e := funext (fsum N T)
  rw [e]
  fun_prop

lemma betaNat (a b : ℕ) : (∫ x in (0:ℝ)..1, x ^ a * (1 - x) ^ b) =
    (a.factorial : ℝ) * b.factorial / (a + b + 1).factorial := by
  have hp (k : ℕ) : 0 < ((k : ℂ) + 1).re := by simp; positivity
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (hp a) (hp b)
  rw [show (a : ℂ) + 1 + ((b : ℂ) + 1) = ((a + b + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at h
  have hh : (∫ x in (0:ℝ)..1, (x : ℂ) ^ ((a : ℂ) + 1 - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) + 1 - 1)) =
      ((∫ x in (0:ℝ)..1, x ^ a * (1 - x) ^ b : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun x _ => by simp [Complex.cpow_natCast]
  rw [hh, mul_comm ((↑(a + b + 1).factorial : ℂ))] at h
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast h.symm

lemma altChoose (T m d : ℕ) (h : d < T) :
    (∑ j ∈ Finset.range (T + 1), (-1 : ℝ) ^ j * (T.choose j : ℝ) * ((m + j).choose d : ℝ)) = 0 := by
  let Q : Polynomial ℝ := 1 + X
  have e := add_pow (-Q) 1 T
  simp only [one_pow, mul_one] at e
  have e' := congrArg (fun p : Polynomial ℝ => (Q ^ m * p).coeff d) e
  have hzero : (Q ^ m * (-Q + 1) ^ T).coeff d = 0 := by
    have he : -Q + 1 = -X := by dsimp [Q]; ring
    rw [he, neg_pow, ← mul_assoc, Polynomial.coeff_mul_X_pow']
    simp [not_le.mpr h]
  rw [hzero] at e'
  symm
  refine e'.trans ?_
  change (Q ^ m * ∑ j ∈ Finset.range (T + 1), (-Q) ^ j * (T.choose j : Polynomial ℝ)).coeff d = _
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  rw [neg_pow, show Q ^ m * (((-1 : Polynomial ℝ) ^ j * Q ^ j) * (T.choose j : Polynomial ℝ)) =
      C ((-1 : ℝ) ^ j * (T.choose j : ℝ)) * Q ^ (m+j) by
      simp only [map_mul, map_pow, map_neg, map_one, Polynomial.C_eq_natCast, pow_add]
      ring]
  rw [Polynomial.coeff_C_mul]
  congr 1
  dsimp [Q]
  rw [add_comm, Polynomial.coeff_X_add_one_pow]

lemma rise (m j : ℕ) : eval ((m : ℝ) + 1) (ascPochhammer ℝ j) = ((m+j).factorial : ℝ) / m.factorial := by
  rw [← Nat.cast_succ, ascPochhammer_nat_eq_natCast_ascFactorial, eq_div_iff (by positivity)]
  rw [mul_comm]
  exact_mod_cast Nat.factorial_mul_ascFactorial m j

lemma betaTerm (N T a b j : ℕ) (hT : T ≤ N) (hs : a + b + 1 = N) (ha : N + 1 - T ≤ a) :
    hc N T j * ((a+j).factorial * (b.factorial : ℝ) / (a+j+b+1).factorial) =
      ((N+1-T).factorial * (b.factorial : ℝ) * (a-(N+1-T)).factorial / N.factorial) *
      ((-1 : ℝ)^j * (T.choose j : ℝ) * ((a+j).choose (a-(N+1-T)) : ℝ)) := by
  let c := N + 1 - T
  let d := a - c
  change hc N T j * _ = ((c.factorial : ℝ) * b.factorial * d.factorial / N.factorial) *
    ((-1 : ℝ)^j * (T.choose j : ℝ) * ((a+j).choose d : ℝ))
  have hc' : (N : ℝ) + 2 - T = (c : ℝ) + 1 := by dsimp [c]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hfac : ((a+j).factorial : ℝ) = (c+j).factorial * (d.factorial : ℝ) * ((a+j).choose d : ℝ) := by
    have e := Nat.factorial_mul_descFactorial (show d ≤ a+j by dsimp [d]; omega)
    rw [show a+j-d = c+j by dsimp [d]; omega, Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc] at e
    exact_mod_cast e.symm
  have hsum : a+j+b+1 = N+j := by omega
  simp only [hc, ordinaryHypergeometricCoefficient, hc', rise, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, hsum,
    hfac]
  have hn (k : ℕ) : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn]
  <;> rfl

noncomputable abbrev moment (N T a b : ℕ) : ℝ := ∫ u in (0:ℝ)..1, u^a * (1-u)^b * F N T u

lemma cancelMoment (N T a b : ℕ) (hT : T ≤ N) (hs : a + b + 1 = N) (ha : N + 1 - T ≤ a) :
    moment N T a b = 0 := by
  calc
    _ = ∫ x in (0:ℝ)..1, ∑ j ∈ Finset.range (T + 1), hc N T j * (x ^ (a+j) * (1-x)^b) := by
      unfold moment
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [fsum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_add]
      ring
    _ = ∑ j ∈ Finset.range (T+1), hc N T j * ((a+j).factorial * (b.factorial : ℝ) / (a+j+b+1).factorial) := by
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [intervalIntegral.integral_const_mul, betaNat]
      · intro j hj
        apply Continuous.intervalIntegrable
        fun_prop
    _ = 0 := by
      simp_rw [betaTerm N T a b _ hT hs ha, ← Finset.mul_sum]
      rw [altChoose _ _ _ (by omega), mul_zero]

lemma chooseBound (n : ℕ) (hn : 3 ≤ n) : 2*n ≤ n.choose 2 + 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 3 ≤ n
    · have h' := ih h
      rw [show n.succ.choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ n 1, Nat.choose_one_right]
      omega
    · have : n = 2 := by omega
      subst n
      decide

lemma substitute (n N T a b k : ℕ) (hab : a + 2*b + 2 = N + 1)
    (hb : b = n - 2) (hk : k + (N+1-T) = a+b+1)
    (z : ℝ) (hz : 0 < z) :
    z ^ k * P n N T z = ∫ u in (0:ℝ)..1, (1-u)^b * (u+z*(1-u))^a * (2*u+z*(1-u))^b * F N T u := by
  let D (t : ℝ) := 1 - (1-z)*t
  let φ (t : ℝ) := t*z / D t
  have hD : ∀ t ∈ uIcc (0:ℝ) 1, D t ≠ 0 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have e : D t = (1-t) + z*t := by dsimp [D]; ring
    rw [e]
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [← h]
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos hz h))
  have hDer : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt φ (z / (D t)^2) t := by
    intro t ht
    have h₁ : HasDerivAt (fun t : ℝ => t*z) z t := by simpa using (hasDerivAt_id t).mul_const z
    have h₂ : HasDerivAt D (-(1-z)) t := by simpa [D] using ((hasDerivAt_id t).const_mul (1-z)).const_sub 1
    have e : z * D t - (t*z) * (-(1-z)) = z := by dsimp [D]; ring
    have h := h₁.div h₂ (hD t ht)
    change HasDerivAt φ ((z * D t - (t*z) * (-(1-z))) / (D t)^2) t at h
    simpa only [e] using h
  have hDerC : ContinuousOn (fun t : ℝ => z / (D t)^2) (uIcc 0 1) := by
    apply continuousOn_const.div (Continuous.continuousOn (show Continuous (fun t => (D t)^2) by dsimp [D]; fun_prop))
    intro t ht
    exact pow_ne_zero _ (hD t ht)
  let g (u : ℝ) := (1-u)^b * (u+z*(1-u))^a * (2*u+z*(1-u))^b * F N T u
  have hF := fcont N T
  have hg : Continuous g := by dsimp [g]; fun_prop
  have e := intervalIntegral.integral_comp_mul_deriv hDer hDerC hg
  have hφ0 : φ 0 = 0 := by simp [φ, D]
  have hφ1 : φ 1 = 1 := by simp [φ, D, ne_of_gt hz]
  rw [hφ0, hφ1] at e
  rw [← e, P, ← mul_assoc, ← pow_add, hk, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  change z^(a+b+1) * ((1-t^2)^(n-2) / (D t)^(N+1) * F N T (φ t)) = g (φ t) * (z / (D t)^2)
  have hn := hD t ht
  have e1 : 1 - φ t = (1-t) / D t := by dsimp [φ]; field_simp [hn]; dsimp [D]; ring
  have e2 : φ t + z*(1-φ t) = z / D t := by rw [e1]; dsimp [φ]; field_simp [hn]; ring
  have e3 : (1-φ t)*(2*φ t+z*(1-φ t)) = z*(1-t^2) / (D t)^2 := by rw [e1]; dsimp [φ]; field_simp [hn]; ring
  have eg : g (φ t) = ((φ t+z*(1-φ t))^a * ((1-φ t)*(2*φ t+z*(1-φ t)))^b) * F N T (φ t) := by dsimp [g]; rw [mul_pow]; ring
  rw [eg, e2, e3, ← hb, ← hab]
  simp only [mul_pow, pow_add, div_eq_mul_inv, mul_inv_rev, pow_one]
  ring

noncomputable abbrev formQ (a b : ℕ) : Polynomial ℝ := (1+X)^a * (2+X)^b

lemma homogeneous (a b : ℕ) (u v : ℝ) (hu : u ≠ 0) :
    (u+v)^a * (2*u+v)^b = ∑ k ∈ Finset.range (a+b+1),
    (formQ a b).coeff k * (u^(a+b-k) * v^k) := by
  have hdeg (r : ℝ) : (C r + (X : Polynomial ℝ)).natDegree ≤ 1 := by
    simpa using (natDegree_add_le (C r) X)
  have e2 : (2 : Polynomial ℝ) = C (2:ℝ) := (Polynomial.C_eq_natCast 2).symm
  have ha : (1+X : Polynomial ℝ).natDegree ≤ 1 := by simpa only [map_one] using hdeg 1
  have hb : (2+X : Polynomial ℝ).natDegree ≤ 1 := by rw [e2]; exact hdeg 2
  have h₁ : ((1+X : Polynomial ℝ)^a).natDegree ≤ a :=
    natDegree_pow_le.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a ha)
  have h₂ : ((2+X : Polynomial ℝ)^b).natDegree ≤ b :=
    natDegree_pow_le.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left b hb)
  have hQ : (formQ a b).natDegree < a+b+1 := by
    exact Nat.lt_succ_of_le (natDegree_mul_le.trans (Nat.add_le_add h₁ h₂))
  have he := Polynomial.eval_eq_sum_range' hQ (v/u)
  have hleft : (u+v)^a * (2*u+v)^b = u^(a+b) * (formQ a b).eval (v/u) := by
    simp only [formQ, eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_ofNat, pow_add]
    have h1 : u+v = u*(1+v/u) := by field_simp
    have h2 : 2*u+v = u*(2+v/u) := by field_simp
    rw [h1, h2, mul_pow, mul_pow]
    ring
  rw [hleft, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hka : a+b = (a+b-k)+k := by simp only [Finset.mem_range] at hk; omega
  conv_lhs => rw [hka, pow_add, div_pow]
  field_simp [pow_ne_zero k hu]
  <;> ring

lemma expandIntegral (N T a b : ℕ) (z : ℝ) :
    (∫ u in (0:ℝ)..1, (1-u)^b * (u+z*(1-u))^a * (2*u+z*(1-u))^b * F N T u) =
    ∑ k ∈ Finset.range (a+b+1), z^k * ((formQ a b).coeff k * moment N T (a+b-k) (b+k)) := by
  let g (k : ℕ) (u : ℝ) := (z^k * (formQ a b).coeff k) * (u^(a+b-k) * (1-u)^(b+k) * F N T u)
  calc
    _ = ∫ u in (0:ℝ)..1, ∑ k ∈ Finset.range (a+b+1), g k u := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      change (1-u)^b * (u+z*(1-u))^a * (2*u+z*(1-u))^b * F N T u = _
      rw [mul_assoc ((1-u)^b), homogeneous a b u _ (ne_of_gt hu.1), Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [g]
      rw [mul_pow, pow_add (1-u) b k]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro k hk
        change (∫ u in (0:ℝ)..1, (z^k * (formQ a b).coeff k) * _) = _
        rw [intervalIntegral.integral_const_mul, mul_assoc]
      · intro k hk
        apply Continuous.intervalIntegrable
        dsimp [g]
        have hF := fcont N T
        fun_prop

lemma shiftedLimit (s k : ℕ) (hk : k < s) (p : ℝ → ℝ) (c : ℕ → ℝ)
    (hz : ∀ j < k, c j = 0)
    (hp : ∀ z > 0, z^k * p z = ∑ j ∈ Finset.range s, z^j * c j) :
    Tendsto p (𝓝[>] (0:ℝ)) (𝓝 (c k)) := by
  let q (z : ℝ) := ∑ j ∈ Finset.range s, z^(j-k) * c j
  have hq : ∀ z > 0, q z = p z := by
    intro z hz'
    apply mul_left_cancel₀ (pow_ne_zero k hz'.ne')
    rw [hp z hz']
    dsimp [q]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j < k
    · simp [hz j h]
    · rw [← mul_assoc, ← pow_add, show k + (j-k) = j by omega]
  have hq0 : q 0 = c k := by
    dsimp [q]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hne
      by_cases h : j < k
      · simp [hz j h]
      · rw [zero_pow (show j-k ≠ 0 by omega), zero_mul]
    · simp [hk]
  have hqc : Continuous q := by dsimp [q]; fun_prop
  have ht : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (c k)) := by
    rw [← hq0]
    exact hqc.continuousWithinAt
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with z h
  exact hq z h

end OMA.S_mo_165461

open OMA.S_mo_165461

theorem OMA.solution : type_of% @OMA.S_mo_165461.main := by
  intro n N T hN hn hnt hT
  let a := N + 3 - 2*n
  let b := n - 2
  let k := T + 1 - n
  have hchoose : 2*n ≤ N+3 := hN ▸ chooseBound n hn
  have hab : a+2*b+2 = N+1 := by dsimp [a,b]; omega
  have hshift : k+(N+1-T) = a+b+1 := by dsimp [a,b,k]; omega
  have hk : k < a+b+1 := by omega
  let c (j : ℕ) := (formQ a b).coeff j * moment N T (a+b-j) (b+j)
  have hc0 : ∀ j < k, c j = 0 := by
    intro j hj
    have hzero := cancelMoment N T (a+b-j) (b+j) hT (by omega) (by omega)
    simp only [c, hzero, mul_zero]
  have hz : ∀ z > 0, z^k * P n N T z = ∑ j ∈ Finset.range (a+b+1), z^j * c j := by
    intro z hz
    rw [substitute n N T a b k hab rfl hshift z hz, expandIntegral]
  have hlim := shiftedLimit (a+b+1) k hk (P n N T) c hc0 hz
  have h₁ : a+b-k = N-T := by omega
  have h₂ : b+k = T-1 := by dsimp [b,k]; omega
  change Tendsto (P n N T) _ (𝓝 ((formQ a b).coeff k * moment N T (N-T) (T-1)))
  simpa only [c, h₁, h₂] using hlim