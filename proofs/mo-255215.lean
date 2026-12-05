import OMAStatements.S_mo_255215
open scoped Polynomial BigOperators
open Finset Polynomial
namespace OMA.S_mo_255215

lemma qpow_ne_one (n : ℕ) (hn : 0 < n) : q ^ n ≠ 1 := by
  intro h
  unfold q at h
  rw [← map_pow, ← map_one RatFunc.C] at h
  have h' := RatFunc.C_injective h
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at h'
  have hh := IsFractionRing.injective ℚ[X] (RatFunc ℚ) h'
  have hc := congrArg (fun p : ℚ[X] => p.coeff n) hh
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, show n ≠ 0 by omega] at hc
lemma q_ne : q ≠ 0 := by
  unfold q
  exact fun h => RatFunc.X_ne_zero (RatFunc.C_injective (h.trans RatFunc.C.map_zero.symm))
noncomputable def v : Coeff := q*t
lemma v_ne : v ≠ 0 := mul_ne_zero q_ne RatFunc.X_ne_zero

noncomputable def fac : ℕ → Coeff | 0 => 1 | n+1 => fac n * (1-q^(n+1))
@[simp] lemma fac_zero : fac 0 = 1 := rfl
lemma fac_succ (n : ℕ) : fac (n+1) = fac n * (1-q^(n+1)) := rfl
lemma fac_step (n : ℕ) (h : 0 < n) : fac n = fac (n-1) * (1-q^n) := by
  cases n <;> first | omega | rfl
lemma one_sub_q_ne (n : ℕ) (h : 0 < n) : 1-q^n ≠ 0 :=
  sub_ne_zero.mpr (qpow_ne_one n h).symm
lemma fac_ne (n : ℕ) : fac n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih => exact mul_ne_zero ih (one_sub_q_ne _ (by omega))
@[simp] lemma gauss_zero (n : ℕ) : gaussian n 0 = 1 := by cases n <;> rfl
lemma gauss_out (n k : ℕ) (h : n < k) : gaussian n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussian] at *
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [gaussian, ih k (by omega), ih (k+1) (by omega)]
lemma gauss_fac (n k : ℕ) (hk : k ≤ n) : gaussian n k = fac n / (fac k * fac (n-k)) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp
  | succ n ih =>
    cases k with
    | zero => simp [fac_ne]
    | succ k =>
      rw [gaussian, ih k (by omega), show n+1-(k+1)=n-k by omega]
      by_cases h : k = n
      · subst k
        rw [gauss_out _ _ (by omega)]
        simp [fac_ne]
      · have hA := one_sub_q_ne (k+1) (by omega)
        have hB := one_sub_q_ne (n-(k+1)+1) (by omega)
        rw [ih (k+1) (by omega), fac_succ n, fac_succ k,
          show n-k = (n-(k+1))+1 by omega, fac_succ (n-(k+1))]
        have hp : q^(n+1) = q^(k+1) * q^(n-(k+1)+1) := by rw [← pow_add]; congr 1; omega
        rw [hp]
        field_simp [fac_ne, hA, hB]
        ring
@[simp] lemma gauss_diag (n : ℕ) : gaussian n n = 1 := by simp [gauss_fac, fac_ne]

lemma choose_two_succ (a : ℕ) : (a+1).choose 2 = a.choose 2 + a := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
lemma choose_two_add (a b : ℕ) : (a+b).choose 2 = a.choose 2 + b.choose 2 + a*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega, choose_two_succ, choose_two_succ b, ih, Nat.mul_succ]
    omega
lemma square_split (a : ℕ) : a^2 = a.choose 2 + a.choose 2 + a := by
  induction a with
  | zero => decide
  | succ a ih => rw [choose_two_succ]; nlinarith

noncomputable def gp (a : Coeff) (n : ℕ) : Coeff[X] :=
  ∏ i ∈ range n, (1 + C (q^i*a) * X)
lemma gp_succ_left (a : Coeff) (n : ℕ) : gp a (n+1) =
    (1 + C a * X) * gp (q*a) n := by
  rw [gp, prod_range_succ', gp]
  simp only [pow_zero, one_mul, pow_succ, mul_assoc]
  ac_rfl
lemma coeff_gp (a : Coeff) (n k : ℕ) : (gp a n).coeff k =
    q ^ (k.choose 2) * a^k * gaussian n k := by
  induction n generalizing a k with
  | zero => cases k <;> simp [gp, gaussian, coeff_one]
  | succ n ih =>
    rw [gp_succ_left, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [mul_comm X, coeff_mul_X, ih, ih, gaussian, mul_pow,
        mul_pow, choose_two_succ, pow_add, pow_succ a]
      ring

noncomputable def lin (a : Coeff) : Coeff[X] := 1+C a*X
noncomputable def quad (i : ℕ) : Coeff[X] := lin ((q^i)⁻¹) * lin (q^i*v)
noncomputable def qp (a b : ℕ) : Coeff[X] := ∏ i ∈ Ico a b, quad i
lemma lin_degree (a : Coeff) : (lin a).natDegree ≤ 1 := by
  unfold lin
  exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
lemma quad_expand (i : ℕ) : quad i = 1+C ((q^i)⁻¹+q^i*v)*X+C v*X^2 := by
  have hh : C (R := Coeff) ((q^i)⁻¹) * C (q^i*v) = C v := by
    rw [← map_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero i q_ne), one_mul]
  rw [quad, lin, lin, map_add, ← hh]
  ring
lemma quad_degree (i : ℕ) : (quad i).natDegree ≤ 2 :=
  natDegree_mul_le.trans (add_le_add (lin_degree _) (lin_degree _))
lemma qp_step (a b : ℕ) (h : a ≤ b) : qp a (b+1) = qp a b * quad b := by
  rw [qp, qp, prod_Ico_succ_top h]
lemma qp_deg_symm (a d : ℕ) : (qp a (a+d)).natDegree ≤ 2*d ∧
    ((qp a (a+d)).reflect (2*d)).comp (C v*X) = C (v^d) * qp a (a+d) := by
  have hquad (i : ℕ) : ((quad i).reflect 2).comp (C v * X) = C v * quad i := by
    rw [quad_expand i, reflect_add, reflect_add, reflect_one,
      show C ((q^i)⁻¹+q^i*v)*X = C ((q^i)⁻¹+q^i*v)*X^1 by simp,
      reflect_C_mul_X_pow, reflect_C_mul_X_pow, revAt_le (by decide : 1 ≤ 2),
      revAt_le (by decide : 2 ≤ 2)]
    norm_num [add_comp, mul_comp, C_comp, X_comp, pow_comp]
    ring
  induction d with
  | zero => simp [qp]
  | succ d ih =>
    rw [show a+(d+1)=a+d+1 by omega, qp_step _ _ (by omega), show 2*(d+1)=2*d+2 by omega]
    refine ⟨natDegree_mul_le.trans (add_le_add ih.1 (quad_degree _)), ?_⟩
    rw [reflect_mul _ _ ih.1 (quad_degree _), mul_comp, ih.2, hquad, pow_succ, map_mul]
    ac_rfl
lemma coeff_comp_scale (p : Coeff[X]) (a : Coeff) (i : ℕ) :
    (p.comp (C a*X)).coeff i = a^i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [add_comp, hf, hg, mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, pow_comp, C_comp, X_comp,
      mul_pow, ← mul_assoc, ← map_pow, ← map_mul, C_mul_X_pow_eq_monomial,
      C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst i; ring
    · simp
lemma qp_pair (a d k : ℕ) (hk : k ≤ d) :
    (qp a (a+d)).coeff (d+k) = v^k * (qp a (a+d)).coeff (d-k) := by
  have h := congrArg (fun p : Coeff[X] => p.coeff (d+k)) (qp_deg_symm a d).2
  simp only [coeff_comp_scale, coeff_reflect, coeff_C_mul] at h
  rw [revAt_le (by omega), show 2*d-(d+k)=d-k by omega, pow_add, mul_assoc] at h
  exact (mul_left_cancel₀ (pow_ne_zero d v_ne) h).symm
lemma qp_zero (a b : ℕ) : (qp a b).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, qp, eval_prod]
  simp [quad, lin]
lemma refl_gp (n : ℕ) : (gp 1 n).reflect n =
    C (q^(n.choose 2)) * ∏ i ∈ range n, lin ((q^i)⁻¹) := by
  induction n with
  | zero => simp [gp]
  | succ n ih =>
    have h : (lin (q^n)).reflect 1 = C (q^n) * lin ((q^n)⁻¹) := by
      unfold lin
      rw [reflect_add, reflect_one, show C (q^n)*X = C (q^n)*X^1 by simp, reflect_C_mul_X_pow,
        revAt_le (by decide : 1 ≤ 1), Nat.sub_self, pow_zero, mul_one, mul_add, mul_one,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero n q_ne), map_one, one_mul, add_comm, pow_one]
    have hgp : (gp 1 n).natDegree ≤ n := (natDegree_le_iff_coeff_eq_zero).mpr fun i hi => by
      rw [coeff_gp, gauss_out _ _ hi, mul_zero]
    have hs : gp 1 (n+1) = gp 1 n * lin (q^n) := by
      rw [gp, prod_range_succ, gp, lin, mul_one]
    rw [hs, reflect_mul _ _ hgp (lin_degree _), ih, h, prod_range_succ,
      choose_two_succ, pow_add, map_mul]
    ring
lemma qp_split (n : ℕ) : qp 0 n = (∏ i ∈ range n, lin ((q^i)⁻¹)) * gp v n := by
  simp only [qp, Nat.Ico_zero_eq_range, quad, prod_mul_distrib, gp, lin]
lemma qp_factor (n : ℕ) : C (q^(n.choose 2)) * qp 0 n = (gp 1 n).reflect n * gp v n := by
  rw [refl_gp, qp_split, mul_assoc]
lemma qp_scaled_coeff (n k : ℕ) (hk : k ≤ n) :
    q^(n.choose 2) * (qp 0 n).coeff (n-k) = q^(k.choose 2) * D n k := by
  rw [← coeff_C_mul, qp_factor, mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold D
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj : j ≤ n-k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simp only
  rw [coeff_reflect, revAt_le (by omega), show n-(n-k-j)=k+j by omega, coeff_gp, coeff_gp,
    one_pow, mul_one, choose_two_add, square_split, v, mul_pow]
  simp only [pow_add]
  ring

noncomputable def ig (a : Coeff) (m : ℕ) : PowerSeries Coeff :=
  PowerSeries.mk fun i => a^i * gaussian (m+i) i
lemma coeff_ig (a : Coeff) (m i : ℕ) : PowerSeries.coeff i (ig a m) = a^i * gaussian (m+i) i := by
  rw [ig, PowerSeries.coeff_mk]
lemma ig_step (a : Coeff) (m : ℕ) :
    (1 - PowerSeries.C a * PowerSeries.X) * ig a (m+1) = ig (q*a) m := by
  ext1 i
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  cases i with
  | zero => simp [coeff_ig]
  | succ i =>
    have hs := PowerSeries.coeff_X_pow_mul (ig a (m+1)) 1 i
    rw [pow_one] at hs
    rw [hs, coeff_ig, coeff_ig, coeff_ig, show m+1+(i+1)=(m+(i+1))+1 by omega,
      gaussian, mul_pow, pow_succ a, show m+1+i=m+(i+1) by omega]
    ring
lemma ig_inv (a : Coeff) (m : ℕ) :
    ((gp (-a) (m+1) : Coeff[X]) : PowerSeries Coeff) * ig a m = 1 := by
  induction m generalizing a with
  | zero =>
    have hp : ((gp (-a) 1 : Coeff[X]) : PowerSeries Coeff) = 1-PowerSeries.C a*PowerSeries.X := by
      simp [gp, sub_eq_add_neg]
    rw [hp]
    ext1 i
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
    cases i with
    | zero => simp [coeff_ig]
    | succ i =>
      have hs := PowerSeries.coeff_X_pow_mul (ig a 0) 1 i
      rw [pow_one] at hs
      rw [hs]
      simp [coeff_ig, pow_succ, mul_comm]
  | succ m ih =>
    rw [gp_succ_left, mul_neg]
    have h : ((1+C (-a)*X : Coeff[X]) : PowerSeries Coeff) = 1-PowerSeries.C a*PowerSeries.X := by
      simp [sub_eq_add_neg]
    rw [Polynomial.coe_mul, h, mul_comm (1 - _), mul_assoc, ig_step, ih]

noncomputable def igprod (m : ℕ) : PowerSeries Coeff := ig (-v) m * ig (-(q^m)⁻¹) m
noncomputable def kernel (m : ℕ) : PowerSeries Coeff := (1-PowerSeries.C v*PowerSeries.X^2)*igprod m
lemma qp_inv (m : ℕ) : ((qp 0 (m+1) : Coeff[X]) : PowerSeries Coeff) * igprod m = 1 := by
  have hl : (∏ i ∈ range (m+1), lin ((q^i)⁻¹)) = gp ((q^m)⁻¹) (m+1) := by
    rw [← prod_range_reflect (fun i => lin ((q^i)⁻¹)) (m+1), gp]
    apply prod_congr rfl
    intro i hi
    have hi : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show m+1-1-i=m-i by omega, lin]
    have hq : q^m = q^i * q^(m-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
    rw [hq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ q_ne), one_mul]
  rw [qp_split, hl, Polynomial.coe_mul, igprod, mul_comm (ig (-v) m), mul_mul_mul_comm]
  have h1 := ig_inv (-(q^m)⁻¹) m
  have h2 := ig_inv (-v) m
  rw [neg_neg] at h1 h2
  rw [h1, h2, mul_one]
lemma pc_shift (a : Coeff) (p : PowerSeries Coeff) (d : ℕ) :
    PowerSeries.coeff d ((1-PowerSeries.C a*PowerSeries.X^2)*p) =
      PowerSeries.coeff d p - if 2 ≤ d then a*PowerSeries.coeff (d-2) p else 0 := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp
lemma central (n m : ℕ) (hm : m ≤ n) :
    PowerSeries.coeff (n-m) (((qp 0 n : Coeff[X]) : PowerSeries Coeff) * kernel m) =
    if m=n then 1 else 0 := by
  by_cases h : m=n
  · subst n
    simp [kernel, igprod, ig, qp_zero]
  · have hmn : m+1 ≤ n := by omega
    have hfact : qp 0 n = qp 0 (m+1) * qp (m+1) n := by
      symm
      exact prod_Ico_consecutive _ (by omega) hmn
    rw [if_neg h, hfact, Polynomial.coe_mul, kernel,
      show ∀ (a b c d : PowerSeries Coeff), (a*b)*(c*d)=c*(b*(a*d)) by intros; ac_rfl,
      qp_inv, mul_one, pc_shift]
    simp only [Polynomial.coeff_coe]
    by_cases h' : n = m+1
    · simp [h', qp, show m+1-m=1 by omega, coeff_one]
    · have hh := qp_pair (m+1) (n-(m+1)) 1 (by omega)
      rw [show m+1+(n-(m+1))=n by omega, show n-(m+1)+1=n-m by omega,
        show n-(m+1)-1=n-m-2 by omega, pow_one] at hh
      rw [if_pos (by omega), hh, sub_self]

noncomputable def weight (m a b : ℕ) : Coeff :=
    gaussian (m+b) b * gaussian (m+a) a -
      q^m * ((if 0 < b then gaussian (m+b-1) (b-1) else 0) *
              (if 0 < a then gaussian (m+a-1) (a-1) else 0))
lemma gauss_weight (m a b : ℕ) (hm : 0 < m) :
    weight m a b = gaussian (m+(a+b)) (a+b) * gaussian (a+b) a * gaussian (m+a-1) a /
        gaussian (m+(a+b)-1) a := by
  have h (z : ℕ) : gaussian (m+z) z = fac (m+z-1)*(1-q^(m+z))/(fac z*fac m) := by
    rw [gauss_fac _ _ (by omega), show m+z-z=m by omega, fac_step (m+z) (by omega)]
  have h' (z : ℕ) : (if 0 < z then gaussian (m+z-1) (z-1) else 0) =
      fac (m+z-1)*(1-q^z)/(fac z*fac m) := by
    by_cases hz : 0 < z
    · rw [if_pos hz, gauss_fac _ _ (by omega), show m+z-1-(z-1)=m by omega]
      nth_rw 1 [fac_step z hz]
      field_simp [fac_ne, one_sub_q_ne z hz]
    · have : z=0 := by omega
      simp [this]
  have hr : gaussian (m+(a+b)) (a+b) * gaussian (a+b) a * gaussian (m+a-1) a /
        gaussian (m+(a+b)-1) a =
        fac (m+b-1)*fac (m+a-1)*(1-q^(m+(a+b))) /
        (fac a*fac b*fac m*fac (m-1)) := by
    rw [gauss_fac _ _ (by omega), gauss_fac (a+b) a (by omega), gauss_fac (m+a-1) a (by omega),
      gauss_fac (m+(a+b)-1) a (by omega), show m+(a+b)-(a+b)=m by omega,
      show a+b-a=b by omega, show m+a-1-a=m-1 by omega,
      show m+(a+b)-1-a=m+b-1 by omega, fac_step (m+(a+b)) (by omega)]
    field_simp [fac_ne]
  rw [weight, h a, h b, h' a, h' b, hr]
  have he : (1-q^(m+b))*(1-q^(m+a))-q^m*((1-q^b)*(1-q^a)) =
      (1-q^m)*(1-q^(m+(a+b))) := by simp only [pow_add]; ring
  calc
    _ = fac (m+b-1)*fac (m+a-1)*((1-q^(m+b))*(1-q^(m+a))-q^m*((1-q^b)*(1-q^a))) /
          (fac a*fac b*fac m*fac m) := by ring
    _ = _ := by
      rw [he]
      nth_rw 2 [fac_step m hm]
      field_simp [fac_ne, one_sub_q_ne m hm]

lemma coeff_sX (i : ℕ) (f : PowerSeries Coeff) : PowerSeries.coeff i (PowerSeries.X*f) =
    if 0 < i then PowerSeries.coeff (i-1) f else 0 := by
  simpa only [pow_one, Nat.succ_le_iff] using PowerSeries.coeff_X_pow_mul' f 1 i
lemma kernel_pow (u z : Coeff) (hu : u ≠ 0) (a b : ℕ) :
    u^(a+b) * (-z)^a * (-u⁻¹)^b = (-1 : Coeff)^(a+b)*(u*z)^a := by
  rw [pow_add, show ∀ (x y z w : Coeff), (x*y)*z*w=(x*z)*(y*w) by intros; ac_rfl,
    ← mul_pow, ← mul_pow, mul_neg, mul_neg, mul_inv_cancel₀ hu, ← neg_one_mul (u*z),
    mul_pow, pow_add]
  ring
set_option maxRecDepth 1024 in
lemma coeff_kernel_term (m a b : ℕ) :
    (q^m)^(a+b) * (PowerSeries.coeff a (ig (-v) m)*PowerSeries.coeff b (ig (-(q^m)⁻¹) m) -
      v*(PowerSeries.coeff a (PowerSeries.X*ig (-v) m)*PowerSeries.coeff b (PowerSeries.X*ig (-(q^m)⁻¹) m))) =
    (-1:Coeff)^(a+b)*(q^m*v)^a*weight m a b := by
  rw [weight, coeff_sX, coeff_sX]
  simp only [coeff_ig]
  generalize hu : q^m = u
  have hu0 : u ≠ 0 := hu ▸ pow_ne_zero _ q_ne
  have h₀ : u^(a+b)*((-v)^a*gaussian (m+a) a*((-u⁻¹)^b*gaussian (m+b) b)) =
      (-1:Coeff)^(a+b)*(u*v)^a*(gaussian (m+b) b*gaussian (m+a) a) := by
    rw [← kernel_pow u v hu0 a b]
    ac_rfl
  rw [mul_sub, h₀, mul_sub]
  congr 1
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp only [Nat.lt_irrefl, Nat.succ_pos, if_true, if_false, zero_mul, mul_zero, Nat.succ_sub_one]
  rw [show (a+1)+(b+1)=a+b+2 by omega, pow_add u,
    show m+(a+1)-1=m+a by omega, show m+(b+1)-1=m+b by omega]
  calc
    _ = (u^(a+b)*(-v)^a*(-u⁻¹)^b) * (u^2*v*(gaussian (m+b) b*gaussian (m+a) a)) := by ac_rfl
    _ = _ := by rw [kernel_pow u v hu0, pow_add (-1 : Coeff), pow_succ (u*v)]; ring
lemma coeff_kernel (m i : ℕ) :
    (q^m)^i * PowerSeries.coeff i (kernel m) =
    ∑ a ∈ range (i+1), (-1 : Coeff)^i*(q^m*v)^a*weight m a (i-a) := by
  rw [kernel, igprod, sub_mul, one_mul, mul_assoc,
    show ∀ (x f g : PowerSeries Coeff), x^2*(f*g)=(x*f)*(x*g) by intros; rw [pow_two]; ac_rfl,
    map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro a ha
  have h : a+(i-a)=i := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp ha))
  simpa only [h] using coeff_kernel_term m a (i-a)
lemma kernel_match (m i : ℕ) :
    q^((m+i).choose 2) * PowerSeries.coeff i (kernel m) = q^(m.choose 2) * rCoeff (m+i) m := by
  rw [choose_two_add, pow_add, pow_add, pow_mul, mul_assoc, mul_assoc, coeff_kernel]
  by_cases hm : m=0
  · subst m
    cases i with
    | zero => simp [weight, rCoeff]
    | succ i =>
      have hsum : (∑ a ∈ range (i+1+1), (-1:Coeff)^(i+1) * (q^0*v)^a * weight 0 a (i+1-a)) =
          (-1:Coeff)^(i+1) * (1+v^(i+1)) := by
        rw [sum_range_succ, sum_eq_single 0]
        · simp [weight]; ring
        · intro a ha hne
          have hp : 0 < a := by omega
          have hp' : 0 < i+1-a := by have := mem_range.mp ha; omega
          simp [weight, hp, hp']
        · simp
      simp only [Nat.zero_add] at hsum ⊢
      rw [hsum, rCoeff, if_neg (by omega), if_pos (by omega), Nat.sub_zero, gauss_diag,
        c, if_neg (by omega), Nat.choose_zero_succ, pow_zero, one_mul, mul_one, v, mul_pow]
      ring
  · have hmp : 0 < m := by omega
    rw [rCoeff, if_neg (by omega), if_pos (by omega), show m+i-m=i by omega,
      c, if_pos (by omega), show m+i+1-i=m+1 by omega]
    simp only [mul_sum]
    apply sum_congr rfl
    intro a ha
    have hh : a+(i-a)=i := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp ha))
    rw [gauss_weight _ _ _ hmp, hh, show m+i+a-i-1=m+a-1 by omega]
    simp only [v, mul_pow, ← pow_mul]
    ring

end OMA.S_mo_255215

open OMA.S_mo_255215 in
theorem OMA.solution : type_of% @OMA.S_mo_255215.main := by
  intro n m hm
  have hcen := central n m hm
  rw [mul_comm _ (kernel m), PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcen
  simp only [Polynomial.coeff_coe] at hcen
  have hI : Icc m n = Ico m (n+1) := by ext i; simp
  rw [hI, sum_Ico_eq_sum_range, show n+1-m=n-m+1 by omega]
  apply mul_left_cancel₀ (pow_ne_zero (m.choose 2) q_ne)
  calc
    _ = q^(n.choose 2) * ∑ i ∈ range (n-m+1),
        PowerSeries.coeff i (kernel m) * (qp 0 n).coeff (n-m-i) := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro i hi
      have hik : m+i ≤ n := by have := mem_range.mp hi; omega
      have h := qp_scaled_coeff n (m+i) hik
      rw [show n-(m+i)=n-m-i by omega] at h
      have h' := kernel_match m i
      calc
        _ = D n (m+i) * (q^(m.choose 2)*rCoeff (m+i) m) := by ac_rfl
        _ = PowerSeries.coeff i (kernel m) * (q^((m+i).choose 2)*D n (m+i)) := by rw [← h']; ac_rfl
        _ = _ := by rw [← h]; ac_rfl
    _ = _ := by rw [hcen]; split_ifs with h <;> simp [h]