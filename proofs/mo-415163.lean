import OMAStatements.S_mo_415163

namespace OMA.S_mo_415163
open scoped BigOperators
open Finset
abbrev K := CoeffField
abbrev P := Polynomial K
abbrev PS := PowerSeries P
open Polynomial (C)

lemma fall_choose_gen {F : Type*} [Field F] [CharZero F] (z : F) (n : ℕ) :
    (descPochhammer F n).eval z / (n.factorial : F) = Ring.choose z n := by
  rw [Ring.choose_eq_smul]
  have e : (descPochhammer ℤ n).smeval z = (descPochhammer F n).eval z := by
    rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, ← Polynomial.eval_map, descPochhammer_map]
  rw [e, smul_eq_mul, div_eq_mul_inv, mul_comm]

noncomputable def rg {F : Type*} [Field F] [CharZero F] (z : F) : PowerSeries (Polynomial F) :=
  PowerSeries.rescale (-1) (PowerSeries.binomialSeries (Polynomial F) (-z))
noncomputable def fg {F : Type*} [Field F] [CharZero F] (z : F) : PowerSeries (Polynomial F) :=
  PowerSeries.rescale Polynomial.X (PowerSeries.binomialSeries (Polynomial F) z)

lemma rg_coeff_gen {F : Type*} [Field F] [CharZero F] (z : F) (n : ℕ) :
    PowerSeries.coeff n (rg z) = C ((ascPochhammer F n).eval z / (n.factorial : F)) := by
  have h := ascPochhammer_eval_neg_eq_descPochhammer F (-z) n
  rw [neg_neg] at h
  rw [h, mul_div_assoc, fall_choose_gen]
  simp [rg, Algebra.smul_def]

lemma fg_coeff_gen {F : Type*} [Field F] [CharZero F] (z : F) (n : ℕ) :
    PowerSeries.coeff n (fg z) = Polynomial.monomial n ((descPochhammer F n).eval z / (n.factorial : F)) := by
  rw [fall_choose_gen]
  simp only [fg, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, Algebra.smul_def,
    Polynomial.algebraMap_eq, mul_one]
  rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

@[simp] lemma rg_coeff (z : K) (n : ℕ) : PowerSeries.coeff n (rg z) = C (rise z n) := rg_coeff_gen z n
@[simp] lemma fg_coeff (z : K) (n : ℕ) : PowerSeries.coeff n (fg z) = Polynomial.monomial n (fall z n) := fg_coeff_gen z n

lemma rg_add {F : Type*} [Field F] [CharZero F] (z w : F) : rg (z+w) = rg z * rg w := by
  rw [rg, show -(z+w) = -z + -w by ring, PowerSeries.binomialSeries_add, map_mul]
  rfl
lemma fg_add {F : Type*} [Field F] [CharZero F] (z w : F) : fg (z+w) = fg z * fg w := by
  simp [fg, PowerSeries.binomialSeries_add]

lemma rise_fall (z : K) (n : ℕ) : rise z n = (-1 : K)^n * fall (-z) n := by
  unfold rise fall
  rw [← neg_neg z, ascPochhammer_eval_neg_eq_descPochhammer]
  simp [mul_div_assoc]

lemma fall_neg_one (n : ℕ) : fall (-1 : K) n = (-1 : K)^n := by
  induction n with
  | zero => simp [fall]
  | succ n hn =>
    rw [fall, descPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, ← hn, fall]
    have hh : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring

lemma rise_one (n : ℕ) : rise 1 n = 1 := by
  rw [rise_fall, fall_neg_one, ← mul_pow]
  simp

lemma coeff_mul_range {R : Type*} [Semiring R] (n : ℕ) (g h : PowerSeries R) :
    PowerSeries.coeff n (g*h) = ∑ k ∈ range (n+1), PowerSeries.coeff k g * PowerSeries.coeff (n-k) h := by
  rw [PowerSeries.coeff_mul]
  exact Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a g * PowerSeries.coeff b h) n

noncomputable def geo : PS := fg (-1) * rg 1
noncomputable def seg (n : ℕ) : P := ∑ k ∈ range (n+1), (-Polynomial.X)^k

lemma negX_pow (k : ℕ) : (-Polynomial.X : P)^k = Polynomial.monomial k ((-1 : K)^k) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_pow, map_neg, map_one, ← mul_pow]
  exact congrArg (fun x : P => x ^ k) (neg_one_mul (Polynomial.X : P)).symm

@[simp] lemma geo_coeff (n : ℕ) : PowerSeries.coeff n geo = seg n := by
  rw [geo, coeff_mul_range, seg]
  simp only [fg_coeff, rg_coeff, rise_one, map_one, mul_one, fall_neg_one, negX_pow]

lemma seg_step (n : ℕ) : seg (n+1) = 1 + (-Polynomial.X) * seg n := by
  rw [seg, sum_range_succ', seg, mul_sum]
  simp only [pow_zero, add_comm _ (1 : P)]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [pow_succ']

lemma seg_add (n m : ℕ) : seg ((n+1)+(m+1)) = seg (n+1)*seg (m+1) + Polynomial.X * seg n * seg m := by
  induction n with
  | zero =>
    have hz : seg 0 = 1 := by simp [seg]
    rw [show 1 + (m+1) = (m+1)+1 by omega, seg_step (m+1), seg_step 0, hz, seg_step m]
    ring
  | succ n ih =>
    rw [show n+1+1+(m+1) = (n+1+(m+1))+1 by omega, seg_step (n+1+(m+1)), ih,
      seg_step (n+1), seg_step n, seg_step m]
    ring

lemma geo_add (n m : ℕ) : seg (n+m) = PowerSeries.coeff n geo * PowerSeries.coeff m geo +
    Polynomial.X * (PowerSeries.coeff n (PowerSeries.X * geo) * PowerSeries.coeff m (PowerSeries.X * geo)) := by
  cases n <;> cases m <;> simp [PowerSeries.coeff_zero_X_mul, show seg 0 = 1 by simp [seg]]
  rw [seg_add]
  ring

noncomputable def side (z : K) : PS := fg (z-1) * rg (z+1)

lemma side_geo (z : K) : geo * (rg z * fg z) = side z := by
  rw [geo, side, sub_eq_add_neg, fg_add, rg_add]
  ring

lemma side_coeff (z : K) (n : ℕ) : PowerSeries.coeff n (side z) =
    ∑ u ∈ range (n+1), Polynomial.monomial u (fall (z-1) u * rise (z+1) (n-u)) := by
  rw [side, coeff_mul_range]
  simp [Polynomial.monomial_mul_C]

noncomputable def basis (z : K) (i l : ℕ) : P := C (rise z i) * Polynomial.monomial l (fall z l)
abbrev rf (A n i : ℕ) := (range (A+1)).filter (fun l => n+i+l=A)

lemma triple_coeff (z : K) (g : PS) (A : ℕ) :
    PowerSeries.coeff A (g * (rg z * fg z)) =
      ∑ n ∈ range (A+1), ∑ i ∈ range (A+1),
        ∑ l ∈ rf A n i, PowerSeries.coeff n g * basis z i l := by
  rw [coeff_mul_range]
  apply sum_congr rfl
  intro n hn
  have hn' := mem_range.mp hn
  rw [coeff_mul_range, mul_sum, ← sum_subset (s₁ := range (A-n+1)) (s₂ := range (A+1))]
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : rf A n i = {A-n-i} := by
      ext l
      simp only [rf, mem_filter, mem_range, mem_singleton]
      omega
    simp [he, basis]
  · intro i hi
    simp only [mem_range] at hi ⊢
    omega
  · intro i hi hni
    have he : rf A n i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      simp only [rf, mem_filter, mem_range] at hl
      simp only [mem_range] at hni
      omega
    simp [he]

noncomputable def load (d : ℕ) : P →ₗ[K] K :=
  ∑ j ∈ range (d+1), weight (d-j) j • Polynomial.lcoeff K j

lemma load_monomial (d j : ℕ) (c : K) (hj : j ≤ d) :
    load d (Polynomial.monomial j c) = weight (d-j) j * c := by
  simp [load, Polynomial.coeff_monomial, mem_range.mpr (by omega : j < d+1)]

lemma reorder {R : Type*} [AddCommMonoid R] (A B : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R) :
    (∑ n ∈ range (A+1), ∑ m ∈ range (B+1), ∑ i ∈ range (A+1), ∑ r ∈ range (B+1),
      ∑ q ∈ rf B m r, ∑ l ∈ rf A n i, f n m i r q l) =
    ∑ n ∈ range (A+1), ∑ i ∈ range (A+1), ∑ l ∈ rf A n i, ∑ m ∈ range (B+1),
      ∑ r ∈ range (B+1), ∑ q ∈ rf B m r, f n m i r q l := by
  apply sum_congr rfl
  intro n hn
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [sum_comm]

noncomputable def block (A B : ℕ) (g : ℕ → ℕ → P) : P :=
  ∑ n ∈ range (A+1), ∑ i ∈ range (A+1), ∑ l ∈ rf A n i, ∑ m ∈ range (B+1),
    ∑ r ∈ range (B+1), ∑ q ∈ rf B m r, g n m * (basis (coord 0) i l * basis (coord 1) r q)

noncomputable def origPoly (A B : ℕ) : P := block A B (fun n m => seg (n+m))

set_option maxHeartbeats 2000000 in
lemma original_load (A B : ℕ) : coeff A B = load (A+B) (origPoly A B) := by
  unfold coeff origPoly block
  rw [reorder A B (fun n m i r q l => ∑ k ∈ range (n+m+1), summand n m i r q l k)]
  simp only [map_sum]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro q hq
  have ha := (mem_filter.mp hl).2
  have hb := (mem_filter.mp hq).2
  rw [seg, sum_mul, map_sum]
  apply sum_congr rfl
  intro k hk
  have hkk := mem_range.mp hk
  simp only [basis, negX_pow, Polynomial.C_mul_monomial, Polynomial.monomial_mul_monomial]
  rw [load_monomial _ _ _ (by omega), summand]
  rw [show A+B-(k+(l+q)) = n+m+r+i-k by omega, show k+(l+q) = q+l+k by omega]
  ring

lemma block_sep (A B : ℕ) (g h : PS) :
    block A B (fun n m => PowerSeries.coeff n g * PowerSeries.coeff m h) =
    PowerSeries.coeff A (g * (rg (coord 0) * fg (coord 0))) *
    PowerSeries.coeff B (h * (rg (coord 1) * fg (coord 1))) := by
  rw [triple_coeff, triple_coeff, block]
  simp only [sum_mul]
  simp only [mul_sum]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

lemma block_add (A B : ℕ) (g h : ℕ → ℕ → P) :
    block A B (fun n m => g n m + h n m) = block A B g + block A B h := by
  simp only [block, add_mul, sum_add_distrib]

lemma block_factor (A B : ℕ) (c : P) (g : ℕ → ℕ → P) :
    block A B (fun n m => c * g n m) = c * block A B g := by
  simp only [block, mul_sum, mul_assoc]

lemma orig_split (A B : ℕ) : origPoly A B =
    PowerSeries.coeff A (side (coord 0)) * PowerSeries.coeff B (side (coord 1)) +
    Polynomial.X * (PowerSeries.coeff A (PowerSeries.X * side (coord 0)) *
      PowerSeries.coeff B (PowerSeries.X * side (coord 1))) := by
  simp only [origPoly, geo_add]
  rw [block_add, block_factor, block_sep, block_sep]
  simp only [mul_assoc PowerSeries.X geo, side_geo]

lemma red_load (A B h : ℕ) :
    reducedSum A B h = load (A+B+2*h) ((Polynomial.X : P)^h *
      (PowerSeries.coeff A (side (coord 0)) * PowerSeries.coeff B (side (coord 1)))) := by
  rw [side_coeff, side_coeff, reducedSum]
  simp only [sum_mul]
  simp only [mul_sum, map_sum]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  have hu' := mem_range.mp hu
  have hv' := mem_range.mp hv
  rw [Polynomial.X_pow_eq_monomial, Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial,
    load_monomial _ _ _ (by omega), show A+B+2*h-(h+(u+v)) = (A-u)+(B-v)+h by omega,
    show h+(u+v) = u+v+h by omega]
  ring

lemma red (A B : ℕ) : coeff A B = reducedSum A B 0 +
    (if 0 < A ∧ 0 < B then reducedSum (A-1) (B-1) 1 else 0) := by
  rw [original_load, orig_split, map_add, red_load A B 0]
  simp only [mul_zero, add_zero, pow_zero, one_mul]
  congr 1
  cases A <;> cases B <;> simp [PowerSeries.coeff_zero_X_mul]
  rename_i a b
  rw [red_load, pow_one, show a+1+(b+1) = a+b+2*1 by omega]

noncomputable def ss : K := coord 0 + coord 1

lemma ss_ne_rat (r : ℚ) : ss ≠ algebraMap ℚ K r := by
  intro h
  have hh : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C r := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K
    simpa [ss, coord, IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) K] using h
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) hh
  have h1 := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)) hh
  norm_num at h0 h1
  linarith

lemma ss_nr (t : ℤ) : ss ≠ (t : K) := by
  simpa using ss_ne_rat (t : ℚ)

lemma sm : ss-1 ≠ 0 := sub_ne_zero.mpr (by simpa using ss_nr 1)
lemma sp : ss+1 ≠ 0 := by
  intro h
  apply ss_nr (-1)
  push_cast
  linear_combination h

lemma asc_nz (p : ℕ) : (ascPochhammer K p).eval (ss+1) ≠ 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih ?_
    intro h
    apply ss_nr (-1-(p : ℤ))
    push_cast
    linear_combination h

lemma desc_nz (j : ℕ) : (descPochhammer K j).eval (ss-1) ≠ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_eval]
    refine mul_ne_zero ih ?_
    intro h
    apply ss_nr (1+(j : ℤ))
    push_cast
    linear_combination h

lemma ar (p : ℕ) : (ascPochhammer K p).eval (ss+2) =
    (ascPochhammer K p).eval (ss+1) * (ss+1+p) / (ss+1) := by
  apply (eq_div_iff sp).2
  have h := congrArg (Polynomial.eval (ss+1)) (ascPochhammer_succ_left K p)
  rw [ascPochhammer_succ_eval] at h
  simp [Polynomial.eval_comp, show ss+1+1 = ss+2 by ring] at h
  linear_combination -h

lemma dr (j : ℕ) : (descPochhammer K j).eval (ss-2) =
    (descPochhammer K j).eval (ss-1) * (ss-1-j) / (ss-1) := by
  apply (eq_div_iff sm).2
  have h := congrArg (Polynomial.eval (ss-1)) (descPochhammer_succ_left K j)
  rw [descPochhammer_succ_eval] at h
  simp [Polynomial.eval_comp, show ss-1-1 = ss-2 by ring] at h
  linear_combination -h

lemma term0 (p j : ℕ) : weight p j * (fall (ss-2) j * rise (ss+2) p) =
    (ss-1-j)*(ss+1+p)/(((p+j+1 : ℕ) : K)*((ss-1)*(ss+1))) := by
  change (((p.factorial*j.factorial : ℕ) : K) /
    (((p+j+1 : ℕ) : K) * (ascPochhammer K p).eval (ss+1) * (descPochhammer K j).eval (ss-1))) * _ = _
  rw [fall, rise, ar, dr, Nat.cast_mul]
  have hp : (p.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  have hj : (j.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hd : ((p+j+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p+j)
  have ha := asc_nz p
  have hb := desc_nz j
  generalize (ascPochhammer K p).eval (ss+1) = a at ha ⊢
  generalize (descPochhammer K j).eval (ss-1) = b at hb ⊢
  field_simp [sp, sm, ha, hb, hp, hj, hd] <;> ring

lemma term1 (p j : ℕ) : weight p j *
    (if 1 ≤ j ∧ 1 ≤ p then fall (ss-2) (j-1) * rise (ss+2) (p-1) else 0) =
    (p : K)*j/(((p+j+1 : ℕ) : K)*((ss-1)*(ss+1))) := by
  cases p with
  | zero => simp
  | succ p =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, and_self, if_true, Nat.succ_sub_one]
      change (((((p+1).factorial*(j+1).factorial : ℕ) : K)) /
        (((p+1+(j+1)+1 : ℕ) : K) * (ascPochhammer K (p+1)).eval (ss+1) * (descPochhammer K (j+1)).eval (ss-1))) * _ = _
      have ha : (ascPochhammer K (p+1)).eval (ss+1) = (ss+1)*(ascPochhammer K p).eval (ss+2) := by
        simp [ascPochhammer_succ_left, Polynomial.eval_comp, show ss+1+1 = ss+2 by ring]
      have he : (descPochhammer K (j+1)).eval (ss-1) = (ss-1)*(descPochhammer K j).eval (ss-2) := by
        simp [descPochhammer_succ_left, Polynomial.eval_comp, show ss-1-1 = ss-2 by ring]
      have hpa : (ascPochhammer K p).eval (ss+2) ≠ 0 := right_ne_zero_of_mul (ha ▸ asc_nz (p+1))
      have hjd : (descPochhammer K j).eval (ss-2) ≠ 0 := right_ne_zero_of_mul (he ▸ desc_nz (j+1))
      have hp : (p.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
      have hj : (j.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      have hd : ((p+1+(j+1)+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p+1+(j+1))
      rw [ha, he, rise, fall, Nat.factorial_succ, Nat.factorial_succ]
      simp only [Nat.cast_mul]
      field_simp [sp, sm, hpa, hjd, hp, hj, hd]

noncomputable def full : PS := fg (ss-2) * rg (ss+2)

lemma side_mul : side (coord 0) * side (coord 1) = full := by
  unfold side full
  rw [show ss-2 = (coord 0-1)+(coord 1-1) by unfold ss; ring,
    show ss+2 = (coord 0+1)+(coord 1+1) by unfold ss; ring,
    fg_add (coord 0-1) (coord 1-1), rg_add (coord 0+1) (coord 1+1)]
  ring

lemma diagonal_poly (d : ℕ) : (∑ A ∈ range (d+1), origPoly A (d-A)) =
    PowerSeries.coeff d full + Polynomial.X * (if 2 ≤ d then PowerSeries.coeff (d-2) full else 0) := by
  simp only [orig_split]
  rw [sum_add_distrib, ← mul_sum, ← coeff_mul_range, ← coeff_mul_range, side_mul]
  rw [show (PowerSeries.X * side (coord 0)) * (PowerSeries.X * side (coord 1)) =
      PowerSeries.X ^ 2 * full by rw [← side_mul]; ring, PowerSeries.coeff_X_pow_mul']

lemma read_full (d j : ℕ) : (PowerSeries.coeff d full).coeff j =
    if j ≤ d then fall (ss-2) j * rise (ss+2) (d-j) else 0 := by
  rw [full, coeff_mul_range]
  simp [Polynomial.monomial_mul_C, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, sum_ite_eq']

lemma read_shift (d j : ℕ) (hj : j ≤ d) :
    (Polynomial.X * (if 2 ≤ d then PowerSeries.coeff (d-2) full else 0)).coeff j =
    if 1 ≤ j ∧ 1 ≤ d-j then fall (ss-2) (j-1) * rise (ss+2) (d-j-1) else 0 := by
  cases j with
  | zero => rw [Polynomial.coeff_X_mul_zero]; simp
  | succ j =>
    rw [Polynomial.coeff_X_mul]
    by_cases hd : 2 ≤ d
    · rw [if_pos hd, read_full]
      have he : j ≤ d-2 ↔ 1 ≤ j+1 ∧ 1 ≤ d-(j+1) := by omega
      simp only [he, Nat.add_sub_cancel, show d-2-j = d-(j+1)-1 by omega]
    · rw [if_neg hd, if_neg (by omega)]
      simp

noncomputable def nm (d j : ℕ) : K :=
  ((ss-1)*(ss+1)+(ss-1)*((d-j : ℕ):K)-(ss+1)*(j : K))/(((d+1 : ℕ):K)*((ss-1)*(ss+1)))

lemma sum_nm (d : ℕ) :
    (∑ j ∈ range (d+1), nm d j) = (d : K)+1 - ss^2*(d : K)/((ss-1)*(ss+1)) := by
  have hr : (∑ j ∈ range (d+1), nm d (d-j)) = ∑ j ∈ range (d+1), nm d j := by
    simpa using sum_range_reflect (nm d) (d+1)
  have hs : (∑ j ∈ range (d+1), (nm d j + nm d (d-j))) =
      ∑ j ∈ range (d+1), (2 * (((ss-1)*(ss+1)-(d : K))/(((d+1 : ℕ):K)*((ss-1)*(ss+1)))) : K) := by
    apply sum_congr rfl
    intro j hj
    have h : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [nm, nm, show d-(d-j)=j by omega, Nat.cast_sub h]
    ring
  rw [sum_add_distrib, hr, sum_const, card_range, nsmul_eq_mul] at hs
  have hd : ((d+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  field_simp [sm, sp, hd] at hs ⊢
  linear_combination hs / 2

lemma diag (d : ℕ) : (∑ A ∈ range (d+1), coeff A (d-A)) =
    (d : K)+1 - ss^2*(d : K)/((ss-1)*(ss+1)) := by
  rw [← sum_nm]
  calc
    (∑ A ∈ range (d+1), coeff A (d-A)) = ∑ A ∈ range (d+1), load d (origPoly A (d-A)) := by
      apply sum_congr rfl
      intro A hA
      have h := mem_range.mp hA
      rw [original_load, show A+(d-A)=d by omega]
    _ = _ := by
      rw [← map_sum, diagonal_poly]
      simp only [load, LinearMap.sum_apply, LinearMap.smul_apply, Polynomial.lcoeff_apply, smul_eq_mul]
      apply sum_congr rfl
      intro j hj
      have h := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [Polynomial.coeff_add, read_full, if_pos h, read_shift _ _ h, mul_add, term0, term1, nm]
      rw [show d-j+j+1=d+1 by omega, ← add_div]
      congr 1
      ring

end OMA.S_mo_415163

theorem OMA.solution : type_of% @OMA.S_mo_415163.main := by
  exact ⟨OMA.S_mo_415163.red, OMA.S_mo_415163.diag⟩
