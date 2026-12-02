import OMAStatements.S_mo_514984

open OMA.S_mo_514984

private def HasMinDeg (k : ℕ) (P : Poly) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, P.coeff d ≠ 0 → k ≤ d 0 + d 1

private lemma hasMinDeg_zero (k : ℕ) : HasMinDeg k 0 := by
  intro d h; simp at h

private lemma hasMinDeg_mono {k₁ k₂ : ℕ} {P : Poly} (hk : k₁ ≤ k₂) (hP : HasMinDeg k₂ P) :
    HasMinDeg k₁ P :=
  fun d hd => le_trans hk (hP d hd)

private lemma hasMinDeg_add {k : ℕ} {P Q : Poly} (hP : HasMinDeg k P) (hQ : HasMinDeg k Q) :
    HasMinDeg k (P + Q) := by
  intro d hd
  rw [MvPolynomial.coeff_add] at hd
  by_cases h1 : P.coeff d = 0
  · rw [h1, zero_add] at hd
    exact hQ d hd
  · exact hP d h1

private lemma hasMinDeg_neg {k : ℕ} {P : Poly} (hP : HasMinDeg k P) : HasMinDeg k (-P) := by
  intro d hd
  rw [MvPolynomial.coeff_neg] at hd
  exact hP d (neg_ne_zero.mp hd)

private lemma hasMinDeg_sub {k : ℕ} {P Q : Poly} (hP : HasMinDeg k P) (hQ : HasMinDeg k Q) :
    HasMinDeg k (P - Q) := by
  rw [sub_eq_add_neg]
  exact hasMinDeg_add hP (hasMinDeg_neg hQ)

private lemma hasMinDeg_mul {k₁ k₂ : ℕ} {P Q : Poly} (hP : HasMinDeg k₁ P) (hQ : HasMinDeg k₂ Q) :
    HasMinDeg (k₁ + k₂) (P * Q) := by
  intro d hd
  rw [MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hab' : a + b = d := by simpa using hab
  have ha : P.coeff a ≠ 0 := left_ne_zero_of_mul hne
  have hb : Q.coeff b ≠ 0 := right_ne_zero_of_mul hne
  have h1 := hP a ha
  have h2 := hQ b hb
  have h0 : d 0 = a 0 + b 0 := by rw [← hab']; rfl
  have h1' : d 1 = a 1 + b 1 := by rw [← hab']; rfl
  omega

private lemma hasMinDeg_pow {k : ℕ} {P : Poly} (hP : HasMinDeg k P) :
    ∀ n : ℕ, HasMinDeg (n * k) (P ^ n)
  | 0 => fun _ _ => by simp
  | n + 1 => by
    rw [pow_succ, Nat.add_mul, one_mul]
    exact hasMinDeg_mul (hasMinDeg_pow hP n) hP

private lemma hasMinDeg_X (i : Fin 2) : HasMinDeg 1 (MvPolynomial.X i) := by
  intro d hd
  rw [MvPolynomial.coeff_X] at hd
  split_ifs at hd with h
  · subst h
    fin_cases i <;> simp
  · exact absurd rfl hd

private lemma hasMinDeg_mul_natCast {k : ℕ} {P : Poly} (hP : HasMinDeg k P) (c : ℕ) :
    HasMinDeg k (P * (c : Poly)) := by
  simpa using hasMinDeg_mul hP (show HasMinDeg 0 (c : Poly) from fun _ _ => Nat.zero_le _)

private lemma hasMinDeg_sum {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → Poly)
    (hf : ∀ i ∈ s, HasMinDeg k (f i)) : HasMinDeg k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasMinDeg_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasMinDeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasMinDeg_coeff_eq_zero {k : ℕ} {P : Poly} (hP : HasMinDeg k P)
    {d : Fin 2 →₀ ℕ} (hd : d 0 + d 1 < k) : P.coeff d = 0 := by
  by_contra h
  have := hP d h
  omega

private lemma pderiv_pow_succ (T : Poly) :
    ∀ r : ℕ, MvPolynomial.pderiv 0 (T ^ (r + 1)) = ((r + 1 : ℕ) : Poly) * T ^ r * MvPolynomial.pderiv 0 T
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, Derivation.leibniz, pderiv_pow_succ T r]
    push_cast
    ring

private lemma dvd_sub_pow_of_dvd {a b c : Polynomial ℚ} (h : c ∣ a - b) :
    ∀ r : ℕ, c ∣ a ^ r - b ^ r
  | 0 => by simp
  | r + 1 => by
    have hident : a ^ (r + 1) - b ^ (r + 1) = (a - b) * a ^ r + b * (a ^ r - b ^ r) := by ring
    rw [hident]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right (dvd_sub_pow_of_dvd h r) _)

private lemma X_dvd_pow_sub_pow {a b : Polynomial ℚ} {k : ℕ}
    (ha : Polynomial.X ∣ a) (hb : Polynomial.X ∣ b) (hab : Polynomial.X ^ k ∣ a - b) :
    ∀ r : ℕ, 1 ≤ r → Polynomial.X ^ (k + 1) ∣ a ^ (r + 1) - b ^ (r + 1) := by
  intro r hr
  have hident : a ^ (r + 1) - b ^ (r + 1) =
      (a - b) * (∑ j ∈ Finset.range (r + 1), a ^ j * b ^ (r - j)) := by
    simpa [mul_comm] using (geom_sum₂_mul a b (r + 1)).symm
  rw [hident, pow_succ]
  refine mul_dvd_mul hab ?_
  refine Finset.dvd_sum fun j hj => ?_
  have hjlt : j < r + 1 := Finset.mem_range.mp hj
  by_cases hj0 : j = 0
  · subst hj0
    simp only [pow_zero, one_mul, Nat.sub_zero]
    exact dvd_pow hb (by omega)
  · exact dvd_mul_of_dvd_left (dvd_pow ha hj0) _

private lemma not_prime_divisor_ne_self {m : ℕ} (hm : 2 ≤ m) (hnot : ¬ m.Prime) :
    divisor m ≠ m := by
  intro heq
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp_gt1 : 1 < p := hp.one_lt
  have hp_lt : p < m := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hpm) with hlt | heq'
    · exact hlt
    · exact absurd (heq' ▸ hp) hnot
  have hp_mem : p ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, hp_lt⟩
  have hm_dvd_choose : m ∣ m.choose p := by
    have h := Finset.gcd_dvd hp_mem (f := Nat.choose m)
    change divisor m ∣ m.choose p at h
    rwa [heq] at h
  obtain ⟨q, hq⟩ := hm_dvd_choose
  have hmul : m * (m - 1).choose (p - 1) = p * m.choose p := by
    have h1 := Nat.add_one_mul_choose_eq (m - 1) (p - 1)
    have hm1 : m - 1 + 1 = m := by omega
    have hp1 : p - 1 + 1 = p := by omega
    rw [hm1, hp1] at h1
    simpa [mul_comm] using h1
  rw [hq] at hmul
  have hp_dvd_ch : p ∣ (m - 1).choose (p - 1) := by
    refine ⟨q, ?_⟩
    have : m * (m - 1).choose (p - 1) = m * (p * q) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) this
  have hdesc : (m - 1).descFactorial (p - 1) = (p - 1).factorial * (m - 1).choose (p - 1) :=
    Nat.descFactorial_eq_factorial_mul_choose (m - 1) (p - 1)
  have hp_dvd_desc : p ∣ (m - 1).descFactorial (p - 1) := by
    rw [hdesc]
    exact dvd_mul_of_dvd_right hp_dvd_ch _
  rw [Nat.descFactorial_eq_prod_range] at hp_dvd_desc
  obtain ⟨j, hj, hp_dvd_j⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hp_dvd_desc
  have hjlt : j < p - 1 := Finset.mem_range.mp hj
  have hsub : m = (m - 1 - j) + (j + 1) := by omega
  have hp_dvd_j1 : p ∣ j + 1 := by
    have : p ∣ (m - 1 - j) + (j + 1) := by rwa [← hsub]
    exact (Nat.dvd_add_right hp_dvd_j).mp this
  have hle := Nat.le_of_dvd (by omega : 0 < j + 1) hp_dvd_j1
  omega

theorem OMA.solution : type_of% @OMA.S_mo_514984.main := by
  intro m hm b hbez hsupp
  constructor
  · intro hall
    by_contra hnot
    let g : ℕ → ℚ := fun r => if r = m - 1 then 1 else 0
    have hrec : reciprocal g (m - 1) = -(m : ℚ) := by
      unfold reciprocal
      dsimp only
      set q : Polynomial ℚ :=
        ∑ r ∈ Finset.Icc 1 (m - 1), Polynomial.C (((r + 1 : ℕ) : ℚ) * g r) * Polynomial.X ^ r
      have hq : q = Polynomial.C (m : ℚ) * Polynomial.X ^ (m - 1) := by
        dsimp only [q]
        rw [Finset.sum_eq_single (m - 1)]
        · have hm1 : m - 1 + 1 = m := by omega
          simp [g, hm1]
        · intro r _ hr
          simp [g, hr]
        · intro hnotmem
          exfalso
          exact hnotmem (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
      rw [hq]
      rw [Polynomial.finsetSum_coeff]
      have hrange : m - 1 + 1 = m := by omega
      rw [hrange]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro j _ hj1
        by_cases hj0 : j = 0
        · subst hj0
          simp only [pow_zero, Polynomial.coeff_one]
          have : m - 1 ≠ 0 := by omega
          simp [this]
        · have hge2 : 2 ≤ j := by omega
          have hpow : (-(Polynomial.C (m : ℚ) * Polynomial.X ^ (m - 1))) ^ j =
              Polynomial.C ((-(m : ℚ)) ^ j) * Polynomial.X ^ ((m - 1) * j) := by
            rw [← neg_mul, ← Polynomial.C_neg, mul_pow, ← Polynomial.C_pow, ← pow_mul]
          rw [hpow, Polynomial.coeff_C_mul_X_pow]
          have hne : m - 1 ≠ (m - 1) * j := by
            have h1 : 1 ≤ m - 1 := by omega
            nlinarith
          rw [if_neg hne]
      · intro hnotmem
        exfalso
        exact hnotmem (Finset.mem_range.mpr (by omega))
    have hnl : ∀ T : Poly, nonlinear g m T = T ^ m := by
      intro T
      unfold nonlinear
      rw [Finset.sum_eq_single (m - 1)]
      · have hm1 : m - 1 + 1 = m := by omega
        simp [g, hm1]
      · intro r _ hr
        simp [g, hr]
      · intro hnotmem
        exfalso
        exact hnotmem (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    let u : Poly := MvPolynomial.X 0
    let v : Poly := MvPolynomial.X 1
    let w : Poly := u + u ^ m + v + v ^ m
    let step : Poly → Poly := fun f => w - f ^ m
    have hlaw_eq : law g m = step^[m] 0 := by
      unfold law
      simp only [hnl]
      rfl
    let base : Poly := w - (u + v) ^ m
    have huv_deg : HasMinDeg 1 (u + v) := hasMinDeg_add (hasMinDeg_X 0) (hasMinDeg_X 1)
    have hpow_diff : ∀ R : Poly, HasMinDeg m R →
        HasMinDeg (m + 1) (((u + v) + R) ^ m - (u + v) ^ m) := by
      intro R hR
      have hexp : ((u + v) + R) ^ m =
          (u + v) ^ m + ∑ j ∈ Finset.range m,
            R ^ (j + 1) * (u + v) ^ (m - (j + 1)) * (m.choose (j + 1) : Poly) := by
        rw [add_comm, add_pow, Finset.sum_range_succ']
        simp [add_comm]
      rw [hexp, add_sub_cancel_left]
      refine hasMinDeg_sum _ _ fun j hj => ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      have h1 : HasMinDeg ((j + 1) * m) (R ^ (j + 1)) := hasMinDeg_pow hR (j + 1)
      have h2 : HasMinDeg ((m - (j + 1)) * 1) ((u + v) ^ (m - (j + 1))) :=
        hasMinDeg_pow huv_deg (m - (j + 1))
      have h3 := hasMinDeg_mul_natCast (hasMinDeg_mul h1 h2) (m.choose (j + 1))
      refine hasMinDeg_mono ?_ h3
      by_cases hj0 : j = 0
      · subst hj0; omega
      · have : 2 ≤ j + 1 := by omega
        nlinarith
    have hbase_diff : HasMinDeg m (base - (u + v)) := by
      have heq : base - (u + v) = u ^ m + v ^ m - (u + v) ^ m := by
        dsimp only [base, w]
        ring
      rw [heq]
      refine hasMinDeg_sub (hasMinDeg_add ?_ ?_) ?_
      · simpa using hasMinDeg_pow (hasMinDeg_X 0) m
      · simpa using hasMinDeg_pow (hasMinDeg_X 1) m
      · simpa using hasMinDeg_pow huv_deg m
    have hiter : ∀ k : ℕ, 1 ≤ k →
        HasMinDeg m (step^[k] 0 - (u + v)) ∧
        (2 ≤ k → HasMinDeg (m + 1) (step^[k] 0 - base)) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        by_cases hk0 : k = 0
        · subst hk0
          refine ⟨?_, fun h => by omega⟩
          have h1 : step 0 - (u + v) = u ^ m + v ^ m := by
            dsimp only [step, w]
            rw [zero_pow (by omega : m ≠ 0)]
            ring
          simp only [Function.iterate_zero_apply]
          rw [h1]
          exact hasMinDeg_add (by simpa using hasMinDeg_pow (hasMinDeg_X 0) m)
            (by simpa using hasMinDeg_pow (hasMinDeg_X 1) m)
        · have hprev := (ih (by omega)).1
          set fk := step^[k] 0
          have hfk_eq : fk = (u + v) + (fk - (u + v)) := by ring
          have hdiff : step fk - base = -(((u + v) + (fk - (u + v))) ^ m - (u + v) ^ m) := by
            dsimp only [step, base]
            rw [← hfk_eq]
            ring
          have hdeg_base : HasMinDeg (m + 1) (step fk - base) := by
            rw [hdiff]
            exact hasMinDeg_neg (hpow_diff _ hprev)
          refine ⟨?_, fun _ => hdeg_base⟩
          have hsplit : step fk - (u + v) = (step fk - base) + (base - (u + v)) := by ring
          rw [hsplit]
          exact hasMinDeg_add (hasMinDeg_mono (by omega) hdeg_base) hbase_diff
    have hlaw_base : HasMinDeg (m + 1) (law g m - base) := by
      rw [hlaw_eq]
      exact (hiter m (by omega)).2 hm
    have halpha : ∀ i ∈ Finset.Ico 1 m, alpha g m i = -(m.choose i : ℚ) := by
      intro i hi
      obtain ⟨hi1, him⟩ := Finset.mem_Ico.mp hi
      unfold alpha
      set d : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (m - i)
      have hd_deg : d 0 + d 1 < m + 1 := by
        simp [d]
        omega
      have hsub0 : (law g m - base).coeff d = 0 := hasMinDeg_coeff_eq_zero hlaw_base hd_deg
      rw [MvPolynomial.coeff_sub, sub_eq_zero] at hsub0
      rw [hsub0]
      have hbase_eq : base = u + v + u ^ m + v ^ m - (u + v) ^ m := by
        dsimp only [base, w]; ring
      rw [hbase_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_add]
      have hmon : ∀ a b (c : ℚ), (u ^ a * v ^ b * MvPolynomial.C c).coeff d =
          if a = i ∧ b = m - i then c else 0 := by
        intro a b c
        have hm' : u ^ a * v ^ b * MvPolynomial.C c =
            MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
          rw [show u ^ a = MvPolynomial.monomial (Finsupp.single 0 a) (1 : ℚ) by
              simp [u, MvPolynomial.X_pow_eq_monomial],
            show v ^ b = MvPolynomial.monomial (Finsupp.single 1 b) (1 : ℚ) by
              simp [v, MvPolynomial.X_pow_eq_monomial],
            MvPolynomial.monomial_mul, one_mul, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
        rw [hm', MvPolynomial.coeff_monomial]
        congr 1; refine propext ⟨fun h => ?_, fun ⟨ha, hb⟩ => by simp [d, ha, hb]⟩
        exact ⟨by simpa [d] using congrArg (· 0) h, by simpa [d] using congrArg (· 1) h⟩
      have hu0 : u.coeff d = 0 := by
        have h := hmon 1 0 1; simp only [pow_one, pow_zero, mul_one, map_one] at h
        rw [h, if_neg (by omega)]
      have hv0 : v.coeff d = 0 := by
        have h := hmon 0 1 1; simp only [pow_one, pow_zero, one_mul, mul_one, map_one] at h
        rw [h, if_neg (by omega)]
      have hum0 : (u ^ m).coeff d = 0 := by
        have h := hmon m 0 1; simp only [pow_zero, mul_one, map_one] at h
        rw [h, if_neg (by omega)]
      have hvm0 : (v ^ m).coeff d = 0 := by
        have h := hmon 0 m 1; simp only [pow_zero, one_mul, mul_one, map_one] at h
        rw [h, if_neg (by omega)]
      have huv_m : ((u + v) ^ m).coeff d = (m.choose i : ℚ) := by
        rw [add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
        · have h := hmon i (m - i) (m.choose i : ℚ)
          simpa using h
        · intro j _ hji
          have h := hmon j (m - j) (m.choose j : ℚ)
          simpa [hji] using h
        · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
      rw [hu0, hv0, hum0, hvm0, huv_m]
      ring
    have heq_g := hall g
    rw [hrec] at heq_g
    have hrhs : (∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * alpha g m i) = -(divisor m : ℚ) := by
      have h1 : (∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * alpha g m i) =
          -(∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * (m.choose i : ℚ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [halpha i hi]
        ring
      rw [h1]
      have hcast : (∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * (m.choose i : ℚ)) = (divisor m : ℚ) := by
        exact_mod_cast hbez
      rw [hcast]
    rw [hrhs] at heq_g
    have hdiv_eq : divisor m = m := by
      have : (divisor m : ℚ) = (m : ℚ) := by linarith
      exact_mod_cast this
    exact not_prime_divisor_ne_self hm hnot hdiv_eq
  · intro hprime
    have hdiv_eq : divisor m = m := by
      apply Nat.dvd_antisymm
      · have h1 : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩
        simpa [divisor] using Finset.gcd_dvd h1 (f := Nat.choose m)
      · unfold divisor
        refine Finset.dvd_gcd fun i hi => ?_
        obtain ⟨hi1, him⟩ := Finset.mem_Ico.mp hi
        exact hprime.dvd_choose_self (by omega) (by omega)
    have hb1 : b 1 = 1 := by
      rw [Finset.sum_eq_single 1] at hbez
      · rw [Nat.choose_one_right, hdiv_eq] at hbez
        have hm0 : (m : ℤ) ≠ 0 := by omega
        have : b 1 * (m : ℤ) = 1 * (m : ℤ) := by linarith
        exact mul_right_cancel₀ hm0 this
      · intro i hi hi1
        rw [hsupp hprime i hi hi1, zero_mul]
      · intro hnotmem
        exfalso
        exact hnotmem (Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩)
    intro g
    have hrhs : (∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * alpha g m i) = alpha g m 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [hb1]
      · intro i hi hi1
        rw [hsupp hprime i hi hi1]
        simp
      · intro hnotmem
        exfalso
        exact hnotmem (Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩)
    rw [hrhs]
    let e0 : Poly →+* Polynomial ℚ :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)
    let d0 : Poly → Polynomial ℚ := fun f => e0 (MvPolynomial.pderiv 0 f)
    have hd0_add : ∀ P Q : Poly, d0 (P + Q) = d0 P + d0 Q := fun _ _ => by simp [d0, map_add]
    have hd0_sub : ∀ P Q : Poly, d0 (P - Q) = d0 P - d0 Q := fun _ _ => by simp [d0, map_sub]
    have hd0_sum : ∀ (s : Finset ℕ) (F : ℕ → Poly), d0 (∑ i ∈ s, F i) = ∑ i ∈ s, d0 (F i) :=
      fun _ _ => by simp [d0, map_sum]
    have hd0_C_mul : ∀ (c : ℚ) (P : Poly), d0 (MvPolynomial.C c * P) = Polynomial.C c * d0 P :=
      fun _ _ => by simp [d0, Derivation.leibniz, e0]
    have hd0_pow : ∀ (r : ℕ) (T : Poly),
        d0 (T ^ (r + 1)) = Polynomial.C ((r + 1 : ℕ) : ℚ) * (e0 T) ^ r * d0 T :=
      fun _ _ => by simp [d0, e0, mul_assoc]
    have hd0_coeff : ∀ (P : Poly) (k : ℕ),
        (d0 P).coeff k = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 k) := by
      intro P k
      induction P using MvPolynomial.induction_on' with
      | monomial d c =>
        have hmon : MvPolynomial.monomial d c =
            MvPolynomial.C c * (MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 1) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_two]
          ring
        have hd_rhs : (MvPolynomial.monomial d c).coeff (Finsupp.single 0 1 + Finsupp.single 1 k) =
            if d 0 = 1 ∧ d 1 = k then c else 0 := by
          rw [MvPolynomial.coeff_monomial]
          congr 1
          refine propext ⟨fun h => ?_, fun ⟨h0, h1⟩ => ?_⟩
          · rw [h]; simp
          · ext i; fin_cases i <;> simp [h0, h1]
        rw [hd_rhs, hmon]
        have hx1 : MvPolynomial.pderiv (0 : Fin 2) ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ (d 1)) = 0 := by
          cases d 1 with
          | zero => simp
          | succ r => simp
        have hp : MvPolynomial.pderiv (0 : Fin 2)
            (MvPolynomial.C c * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (d 0) *
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (d 1)) =
            MvPolynomial.C c * (MvPolynomial.pderiv (0 : Fin 2)
              ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (d 0))) *
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (d 1) := by
          simp [Derivation.leibniz, hx1, smul_eq_mul]
          ring
        dsimp only [d0]
        rw [hp]
        cases h0 : d 0 with
        | zero =>
          simp [e0]
        | succ r =>
          rw [pderiv_pow_succ]
          cases r with
          | zero =>
            simp [e0, eq_comm]
          | succ r' =>
            simp only [map_mul, map_pow, e0, MvPolynomial.eval₂Hom_X', ↓reduceIte,
              zero_pow (Nat.succ_ne_zero r'), mul_zero, zero_mul, Polynomial.coeff_zero]
            simp
      | add P Q ihP ihQ =>
        rw [hd0_add, Polynomial.coeff_add, MvPolynomial.coeff_add, ihP, ihQ]
    let nlP : Polynomial ℚ → Polynomial ℚ := fun A =>
      ∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * A ^ (r + 1)
    let q : Polynomial ℚ :=
      ∑ r ∈ Finset.Ico 1 m, Polynomial.C (((r + 1 : ℕ) : ℚ) * g r) * Polynomial.X ^ r
    let qOf : Polynomial ℚ → Polynomial ℚ := fun A =>
      ∑ r ∈ Finset.Ico 1 m, Polynomial.C (((r + 1 : ℕ) : ℚ) * g r) * A ^ r
    have he0_nl : ∀ T : Poly, e0 (nonlinear g m T) = nlP (e0 T) := by
      intro T
      unfold nonlinear nlP
      simp [e0, map_sum]
    have hd0_nl : ∀ T : Poly, d0 (nonlinear g m T) = qOf (e0 T) * d0 T := by
      intro T
      unfold nonlinear qOf
      rw [hd0_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hd0_C_mul, hd0_pow]
      simp [mul_assoc, mul_left_comm, mul_comm]
    let u : Poly := MvPolynomial.X 0
    let v : Poly := MvPolynomial.X 1
    let w : Poly := u + nonlinear g m u + v + nonlinear g m v
    let step : Poly → Poly := fun f => w - nonlinear g m f
    have he0_u : e0 u = 0 := by simp [e0, u]
    have he0_v : e0 v = Polynomial.X := by simp [e0, v]
    have hd0_u : d0 u = 1 := by simp [d0, e0, u]
    have hd0_v : d0 v = 0 := by simp [d0, e0, v]
    have he0_w : e0 w = Polynomial.X + nlP Polynomial.X := by
      have hnl0 : nlP 0 = 0 := by
        unfold nlP
        refine Finset.sum_eq_zero fun r hr => ?_
        have : r + 1 ≠ 0 := by omega
        simp [zero_pow this]
      simp only [w, map_add, he0_u, he0_v, he0_nl, hnl0, zero_add]
    have hd0_w : d0 w = 1 := by
      have hq0 : qOf 0 = 0 := by
        unfold qOf
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
        simp [zero_pow (by omega : r ≠ 0)]
      simp only [w, hd0_add, hd0_u, hd0_v, hd0_nl, he0_u, he0_v, hq0, zero_mul, mul_zero, add_zero]
    have hX_dvd_q : Polynomial.X ∣ q := by
      unfold q
      refine Finset.dvd_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hA_iter : ∀ k : ℕ, Polynomial.X ^ (k + 1) ∣ Polynomial.X - e0 (step^[k] 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        set A := e0 (step^[k] 0)
        have hstepA : e0 (step (step^[k] 0)) = Polynomial.X + nlP Polynomial.X - nlP A := by
          change e0 (w - nonlinear g m (step^[k] 0)) = _
          rw [map_sub, he0_w, he0_nl]
        rw [hstepA]
        have hsub : Polynomial.X - (Polynomial.X + nlP Polynomial.X - nlP A) =
            -(nlP Polynomial.X - nlP A) := by ring
        rw [hsub, dvd_neg]
        have hX_dvd_A : Polynomial.X ∣ A := by
          have h1 : Polynomial.X ∣ Polynomial.X - A :=
            dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) ih
          have : A = Polynomial.X - (Polynomial.X - A) := by ring
          rw [this]
          exact dvd_sub dvd_rfl h1
        unfold nlP
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right (X_dvd_pow_sub_pow dvd_rfl hX_dvd_A ih r hr1) _
    let S : ℕ → Polynomial ℚ := fun k => ∑ j ∈ Finset.range k, (-q) ^ j
    have hS_succ : ∀ k : ℕ, S (k + 1) = 1 - q * S k := by
      intro k
      dsimp only [S]
      rw [Finset.sum_range_succ', pow_zero, add_comm]
      have hmul : ∑ j ∈ Finset.range k, (-q) ^ (j + 1) = -q * ∑ j ∈ Finset.range k, (-q) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
      rw [hmul]
      ring
    have hB_iter : ∀ k : ℕ, Polynomial.X ^ k ∣ d0 (step^[k] 0) - S k := by
      intro k
      induction k with
      | zero => simp [S]
      | succ k ih =>
        rw [Function.iterate_succ_apply', hS_succ]
        set A := e0 (step^[k] 0)
        set B := d0 (step^[k] 0)
        have hstepB : d0 (step (step^[k] 0)) = 1 - qOf A * B := by
          change d0 (w - nonlinear g m (step^[k] 0)) = _
          rw [hd0_sub, hd0_w, hd0_nl]
        rw [hstepB]
        have hdiff : (1 - qOf A * B) - (1 - q * S k) =
            q * (S k - B) + (q - qOf A) * B := by ring
        rw [hdiff]
        refine dvd_add ?_ ?_
        · rw [pow_succ']
          have hneg : Polynomial.X ^ k ∣ S k - B := by
            have : S k - B = -(B - S k) := by ring
            rw [this, dvd_neg]
            exact ih
          exact mul_dvd_mul hX_dvd_q hneg
        · refine dvd_mul_of_dvd_left ?_ B
          unfold q qOf
          rw [← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun r _ => ?_
          rw [← mul_sub]
          exact dvd_mul_of_dvd_right (dvd_sub_pow_of_dvd (hA_iter k) r) _
    have hm_dvd := hB_iter m
    have hcoeff_eq : (d0 (law g m)).coeff (m - 1) = (S m).coeff (m - 1) := by
      have hlaw_step : law g m = step^[m] 0 := rfl
      rw [hlaw_step]
      have hsub0 : (d0 (step^[m] 0) - S m).coeff (m - 1) = 0 :=
        Polynomial.X_pow_dvd_iff.mp hm_dvd (m - 1) (by omega)
      rw [Polynomial.coeff_sub, sub_eq_zero] at hsub0
      exact hsub0
    have halpha1 : alpha g m 1 = (d0 (law g m)).coeff (m - 1) := by
      unfold alpha
      exact (hd0_coeff (law g m) (m - 1)).symm
    have hrec_eq : reciprocal g (m - 1) = (S m).coeff (m - 1) := by
      unfold reciprocal
      dsimp only [S]
      have hIcc : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      have hrange : m - 1 + 1 = m := by omega
      rw [hIcc, hrange]
    rw [hrec_eq, halpha1, hcoeff_eq]
