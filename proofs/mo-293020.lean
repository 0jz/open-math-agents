import OMAStatements.S_mo_293020
open OMA.S_mo_293020 MeasureTheory intervalIntegral
namespace OMA.Mo293020

def face (k : ℕ) (j : Fin (2*k)) : ℤ := 2 * (j.val : ℤ) + 1 - 2 * (k : ℤ)
def score (k t : ℕ) (a : Fin t → Fin (2*k)) : ℤ := ∑ i, face k (a i)
noncomputable def avg (k t : ℕ) (f : ℤ → ℝ) : ℝ :=
  (∑ a : Fin t → Fin (2*k), f (score k t a)) / (2 * (k : ℝ))^t
lemma avg_zero (k : ℕ) (f : ℤ → ℝ) : avg k 0 f = f 0 := by simp [avg, score]
lemma avg_succ (k t : ℕ) (f : ℤ → ℝ) :
    avg k (t+1) f = (1 / (2 * (k : ℝ))) * ∑ j : Fin (2*k), avg k t (fun z => f (face k j + z)) := by
  unfold avg
  rw [← ((Fin.consEquiv (fun _ : Fin (t+1) => Fin (2*k))).sum_comp (fun a => f (score k (t+1) a)))]
  rw [Fintype.sum_prod_type, ← Finset.sum_div, pow_succ]
  simp only [Fin.consEquiv_apply, score, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring
lemma pmf_avg (k t : ℕ) (z : ℤ) : diePMF t k z = avg k t (fun w => if w = z then 1 else 0) := by
  induction t generalizing z with
  | zero => simp [diePMF, avg_zero, eq_comm]
  | succ t ih =>
    rw [diePMF, avg_succ]
    simp only [ih, face, add_comm, ← eq_sub_iff_add_eq]
lemma coin_die (t : ℕ) (z : ℤ) : coinPMF t z = diePMF t 1 z := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [coinPMF, diePMF]
    simp only [ih, Nat.cast_one]
    change _ = (1 / (2 * (1 : ℝ))) * ∑ j : Fin 2, diePMF t 1 (z - (2 * (j.val : ℤ) + 1 - 2 * (1 : ℤ)))
    norm_num [Fin.sum_univ_two]
    ring
lemma sum_weight (k t : ℕ) (S : Finset ℤ) (hS : ∀ a, score k t a ∈ S) (f : ℤ → ℝ) :
    ∑ z ∈ S, f z * diePMF t k z = avg k t f := by
  simp only [pmf_avg, avg, ← Finset.sum_div, ← mul_div_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hS, mul_ite]
lemma off (k t : ℕ) (S : Finset ℤ) (hS : ∀ a, score k t a ∈ S) {z : ℤ} (hz : z ∉ S) : diePMF t k z = 0 := by
  rw [pmf_avg, avg]
  have h (a : Fin t → Fin (2*k)) : score k t a ≠ z := by intro he; exact hz (he ▸ hS a)
  simp [h]
lemma tsum_weight (k t : ℕ) (f : ℤ → ℝ) : ∑' z, f z * diePMF t k z = avg k t f := by
  classical
  let S := Finset.univ.image (score k t)
  have hS (a) : score k t a ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  rw [tsum_eq_sum (s := S) (fun z hz => by rw [off k t S hS hz, mul_zero]), sum_weight k t S hS]
lemma mass (k t : ℕ) (hk : 0 < k) : avg k t (fun _ => 1) = 1 := by
  simp [avg, div_self (show (2 * (k : ℝ)) ^ t ≠ 0 by positivity)]
lemma nonneg_pmf (k t : ℕ) (z : ℤ) : 0 ≤ diePMF t k z := by
  rw [pmf_avg, avg]
  exact div_nonneg (Finset.sum_nonneg fun a _ => by split_ifs <;> norm_num) (by positivity)
lemma score_par (k t : ℕ) (a : Fin t → Fin (2*k)) : score k t a % 2 = (t : ℤ) % 2 := by
  induction t with
  | zero => simp [score]
  | succ t ih =>
    rw [score, Fin.sum_univ_succ]
    change (face k (a 0) + score k t (fun i => a i.succ)) % 2 = _
    have hh := ih (fun i => a i.succ)
    unfold face
    omega
lemma parity_tv (n m k : ℕ) (hk : 1 ≤ k) (hp : n % 2 ≠ m % 2) : tvDist (coinPMF n) (diePMF m k) = 1 := by
  classical
  simp only [tvDist, coin_die]
  let S := Finset.univ.image (score 1 n) ∪ Finset.univ.image (score k m)
  have h1 (a) : score 1 n a ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have h2 (a) : score k m a ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  rw [tsum_eq_sum (s := S) (fun z hz => by rw [off 1 n S h1 hz, off k m S h2 hz]; simp)]
  have h (z : ℤ) : |diePMF n 1 z - diePMF m k z| = diePMF n 1 z + diePMF m k z := by
    by_cases hz : z ∈ Finset.univ.image (score 1 n)
    · have hd : z ∉ Finset.univ.image (score k m) := by
        intro hd
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hd
        have H := score_par 1 n a
        have G := score_par k m b
        omega
      rw [off k m _ (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) hd, sub_zero, add_zero, abs_of_nonneg (nonneg_pmf ..)]
    · rw [off 1 n _ (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) hz, zero_add, zero_sub, abs_neg, abs_of_nonneg (nonneg_pmf ..)]
  simp only [h, Finset.sum_add_distrib]
  have A := sum_weight 1 n S h1 (fun _ => 1)
  have B := sum_weight k m S h2 (fun _ => 1)
  simp only [one_mul, mass 1 n (by decide), mass k m hk] at A B
  rw [A,B]
  norm_num
lemma tv_one (n m k : ℕ) (hk : 0 < k) : tvDist (coinPMF n) (diePMF m k) ≤ 1 := by
  classical
  simp only [tvDist, coin_die]
  let S := Finset.univ.image (score 1 n) ∪ Finset.univ.image (score k m)
  have h1 (a) : score 1 n a ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have h2 (a) : score k m a ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  rw [tsum_eq_sum (s := S) (fun z hz => by rw [off 1 n S h1 hz, off k m S h2 hz]; simp)]
  have A := sum_weight 1 n S h1 (fun _ => 1)
  have B := sum_weight k m S h2 (fun _ => 1)
  simp only [one_mul, mass 1 n (by decide), mass k m hk] at A B
  have H := Finset.sum_le_sum (s := S) (fun z _ => by
    simpa only [abs_of_nonneg (nonneg_pmf 1 n z), abs_of_nonneg (nonneg_pmf k m z)] using abs_sub (diePMF n 1 z) (diePMF m k z))
  rw [Finset.sum_add_distrib, A, B] at H
  linarith
noncomputable def vDie (k : ℕ) : ℝ := (4*(k : ℝ)^2-1)/3
noncomputable def w (k j : ℕ) : ℝ := 2*(j : ℝ)+1-2*k
lemma face_cast (k : ℕ) (j : Fin (2*k)) : (face k j : ℝ) = w k j.val := by simp [face, w]
lemma tel (N : ℕ) (f : ℕ → ℝ) : ∑ j ∈ Finset.range N, (f (j+1) - f j) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring
lemma die_var (k : ℕ) : ∑ j ∈ Finset.range (2*k), w k j ^ 2 = (2*k) * vDie k := by
  let f (j : ℕ) : ℝ := (2 * (j : ℝ) - 2*k)^3
  have h (j : ℕ) : w k j ^ 2 = (f (j+1) - f j - 2) / 6 := by simp [f, w]; ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, tel]
  simp [f, vDie]
  ring
lemma face_odd (k : ℕ) (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) :
    ∑ j ∈ Finset.range (2*k), f (w k j) = 0 := by
  have h := Finset.sum_range_reflect (fun j => f (w k j)) (2*k)
  have he : (∑ j ∈ Finset.range (2*k), f (w k (2*k - 1 - j))) = ∑ j ∈ Finset.range (2*k), -f (w k j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have H := Finset.mem_range.mp hj
    rw [← hf]
    congr 1
    unfold w
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [he, Finset.sum_neg_distrib] at h
  linarith
lemma avg_var (k t : ℕ) (hk : 0 < k) (y : ℝ) :
    avg k t (fun z => (y + (z : ℝ))^2) = y^2 + t * vDie k := by
  induction t generalizing y with
  | zero => simp [avg_zero]
  | succ t ih =>
    rw [avg_succ]
    simp only [Int.cast_add, ← add_assoc, ih, face_cast]
    rw [Fin.sum_univ_eq_sum_range (fun j => (y + w k j)^2 + t * vDie k)]
    have h (j : ℕ) : (y + w k j)^2 + (t : ℝ)*vDie k = (y^2 + t*vDie k) + 2*y*w k j + w k j^2 := by ring
    have hz : ∑ j ∈ Finset.range (2*k), w k j = 0 := face_odd k id (by simp)
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, die_var, hz, mul_zero, add_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
    field_simp
    ring
noncomputable def die (k : ℕ) (x : ℝ) : ℝ := (∑ j ∈ Finset.range (2*k), Real.cos (w k j*x)) / (2*k)
lemma die_one (x : ℝ) : die 1 x = Real.cos x := by
  norm_num [die, w, Finset.sum_range_succ, Real.cos_neg]
lemma die_cont (k : ℕ) : Continuous (die k) := by
  unfold die
  apply Continuous.div_const
  exact continuous_finsetSum _ (fun j _ => by fun_prop)
lemma avg_cos (k t : ℕ) (x y : ℝ) :
    avg k t (fun z => Real.cos ((z : ℝ)*x + y)) = die k x ^ t * Real.cos y := by
  induction t generalizing y with
  | zero => simp [avg_zero]
  | succ t ih =>
    rw [avg_succ, pow_succ]
    have H (j : Fin (2*k)) (z : ℤ) : ((face k j + z : ℤ) : ℝ)*x+y = (z:ℝ)*x+(w k j.val*x+y) := by rw [Int.cast_add, face_cast]; ring
    simp only [H, ih]
    rw [Fin.sum_univ_eq_sum_range (fun j => die k x ^ t * Real.cos (w k j*x + y))]
    have hz : ∑ j ∈ Finset.range (2*k), Real.sin (w k j*x) = 0 := face_odd k (fun z => Real.sin (z*x)) (by simp)
    simp only [← Finset.mul_sum, Real.cos_add, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]
    unfold die
    ring
lemma int_cos_par (w : ℤ) (hw : w % 2 = 0) :
    (∫ x in (0 : ℝ)..(Real.pi/2), Real.cos ((w : ℝ)*x)) = if w = 0 then Real.pi/2 else 0 := by
  split_ifs with h
  · simp [h]
  · have hk : w = 2*(w/2) := by omega
    have h' : (w : ℝ) ≠ 0 := by exact_mod_cast h
    rw [integral_comp_mul_left Real.cos h', integral_cos]
    simp only [mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]
    have hh : (w : ℝ) * (Real.pi / 2) = (w / 2 : ℤ) * Real.pi := by
      conv_lhs => rw [hk]
      push_cast
      ring
    rw [hh, Real.sin_int_mul_pi, mul_zero]
lemma four_inv (k t : ℕ) (z : ℤ) (hk : 0 < k) (hp : z % 2 = (t : ℤ) % 2) :
    diePMF t k z = (∫ x in (0 : ℝ)..(Real.pi/2), die k x ^ t * Real.cos ((z : ℝ)*x)) / (Real.pi/2) := by
  have hu (x : ℝ) : avg k t (fun a => Real.cos (((a-z : ℤ) : ℝ)*x)) = die k x ^ t * Real.cos ((z:ℝ)*x) := by
    simp only [Int.cast_sub, sub_mul]
    simp only [sub_eq_add_neg, avg_cos, Real.cos_neg]
  rw [pmf_avg]
  simp_rw [← hu]
  unfold avg
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun a _ => (by fun_prop : Continuous (fun x => Real.cos (((score k t a - z : ℤ) : ℝ)*x))).intervalIntegrable _ _)]
  have hpar (a : Fin t → Fin (2*k)) : (score k t a - z) % 2 = 0 := by have := score_par k t a; omega
  simp_rw [int_cos_par _ (hpar _), sub_eq_zero]
  have H (a : Fin t → Fin (2*k)) : (if score k t a = z then Real.pi/2 else 0) = (Real.pi/2)*(if score k t a = z then 1 else 0) := by split_ifs <;> simp
  simp only [H, ← Finset.mul_sum]
  have hp' := Real.pi_pos
  field_simp
lemma sup_tv (n m k : ℕ) (hk : 0 < k) (hm : 0 < m) (e : ℝ) (he : 0 ≤ e)
    (h : ∀ z ∈ Finset.univ.image (score k m), |diePMF n 1 z - diePMF m k z| ≤ e) :
    tvDist (coinPMF n) (diePMF m k) ≤ 5*(m:ℝ)*k*e := by
  classical
  let D := Finset.univ.image (score k m)
  let S := Finset.univ.image (score 1 n) ∪ D
  let f (z : ℤ) := diePMF n 1 z - diePMF m k z
  have h1 (a) : score 1 n a ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have h2 (a) : score k m a ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have A := sum_weight 1 n S h1 (fun _ => 1)
  have B := sum_weight k m S h2 (fun _ => 1)
  simp only [one_mul, mass 1 n (by decide), mass k m hk] at A B
  have hf : ∑ z ∈ S, f z = 0 := by simp only [f, Finset.sum_sub_distrib, A, B, sub_self]
  have hg (z : ℤ) : |f z| ≤ f z + if z ∈ D then 2*e else 0 := by
    split_ifs with hh
    · have H := abs_le.mp (h z hh)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp [f, off k m D (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) hh, abs_of_nonneg (nonneg_pmf 1 n z)]
  have hcount : (D.card : ℝ) ≤ 5*(m:ℝ)*k := by
    let b : ℤ := 2*(m:ℤ)*k
    have hb : 0 ≤ b := by positivity
    have hd : D ⊆ Finset.Icc (-b) b := by
      intro z hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_Icc]
      have he' (i : Fin m) : -(2*(k:ℤ)) ≤ face k (a i) ∧ face k (a i) ≤ 2*(k:ℤ) := by
        have := (a i).isLt
        unfold face
        omega
      constructor
      · have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (he' i).1)
        simpa [b, score, nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hle
      · have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (he' i).2)
        simpa [b, score, nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hle
    have hc := Finset.card_le_card hd
    rw [Int.card_Icc] at hc
    have hh : (((b + 1 - -b).toNat : ℕ) : ℝ) = 4*(m:ℝ)*k+1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      dsimp [b]
      push_cast
      ring
    have H := (show (D.card : ℝ) ≤ ((b + 1 - -b).toNat : ℝ) by exact_mod_cast hc)
    rw [hh] at H
    have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_le_mul hM hK (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ (m:ℝ))]
  simp only [tvDist, coin_die]
  change (1/2) * (∑' z, |f z|) ≤ _
  rw [tsum_eq_sum (s := S) (fun z hz => by simp [f, off 1 n S h1 hz, off k m S h2 hz])]
  have Hbound := Finset.sum_le_sum (s := S) (fun z _ => hg z)
  rw [Finset.sum_add_distrib, hf, zero_add, ← Finset.sum_filter] at Hbound
  have H : S.filter (· ∈ D) = D := by ext z; simp [S]
  rw [H, Finset.sum_const, nsmul_eq_mul] at Hbound
  nlinarith [Hbound.trans (mul_le_mul_of_nonneg_right hcount (show 0 ≤ 2*e by positivity))]
lemma v_bounds (k : ℕ) (hk : 0 < k) : (k:ℝ)^2 ≤ vDie k ∧ vDie k ≤ 2*(k:ℝ)^2 := by
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have H : 1 ≤ (k:ℝ)^2 := one_le_pow₀ hK
  constructor <;> unfold vDie <;> linarith
lemma die_trig (k : ℕ) (x : ℝ) (hk : 0 < k) (hx : 0 < Real.sin x) :
    die k x = Real.sin (2*k*x) / (2*k*Real.sin x) := by
  unfold die
  apply (eq_div_iff (by positivity)).mpr
  have hk' : (2 * (k : ℝ)) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, show 2 * (k : ℝ) * Real.sin x = Real.sin x * (2*k) by ring, ← mul_assoc, mul_div_cancel_right₀ _ hk']
  have h (j : ℕ) : Real.cos (w k j * x) * Real.sin x =
      (Real.sin ((2 * ((j+1 : ℕ) : ℝ) - 2*k)*x) - Real.sin ((2*(j : ℝ)-2*k)*x)) / 2 := by
    rw [Real.sin_sub_sin]
    push_cast
    unfold w
    ring_nf
  rw [Finset.sum_mul]
  simp_rw [h]
  rw [← Finset.sum_div, tel (2*k) (fun j : ℕ => Real.sin ((2 * (j : ℝ) - 2 * k) * x))]
  push_cast
  rw [show (2 * (2 * (k : ℝ)) - 2*k)*x = 2*k*x by ring, show (2 * (0 : ℝ) - 2*k)*x = -(2*k*x) by ring, Real.sin_neg]
  ring
lemma near_cos (x : ℝ) (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 := by
  calc
    _ ≤ |x| ^ 4 * (5 / 96) := Real.cos_bound hx
    _ ≤ x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]; nlinarith [show 0 ≤ x ^ 4 by positivity]
lemma exp_cos (x : ℝ) (hx : |x| ≤ Real.pi / 2) : |Real.cos x| ≤ Real.exp (-(x ^ 2 / 8)) := by
  have hb : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hh : 1 / 8 ≤ 2 / Real.pi ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  rw [abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hx).1 (abs_le.mp hx).2)]
  calc
    _ ≤ 1 - 2 / Real.pi ^ 2 * x ^ 2 := Real.cos_le_one_sub_mul_cos_sq (by linarith [Real.pi_pos])
    _ ≤ -(x ^ 2 / 8) + 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg x)]
    _ ≤ _ := Real.add_one_le_exp _
lemma split_range (k : ℕ) (f : ℕ → ℝ) : (∑ j ∈ Finset.range (2*k), f j) = ∑ j ∈ Finset.range k, (f j + f (k+j)) := by
  rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
lemma die_factor (k : ℕ) (x : ℝ) :
    die k x = Real.cos (k*x) * ((∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1 - k) * x)) / k) := by
  by_cases hk : k = 0
  · subst k; simp [die]
  unfold die
  rw [split_range]
  have hh (j : ℕ) : Real.cos (w k j * x) + Real.cos (w k (k+j)*x) =
      (2 * Real.cos (k * x)) * Real.cos ((2 * (j : ℝ) + 1 - k) * x) := by
    rw [Real.cos_add_cos]
    unfold w
    push_cast
    rw [show ((2 * (j : ℝ) + 1 - 2*k)*x + (2*((k : ℝ)+j)+1-2*k)*x)/2 = (2*j+1-k)*x by ring,
      show ((2 * (j : ℝ) + 1 - 2*k)*x - (2*((k : ℝ)+j)+1-2*k)*x)/2 = -(k*x) by ring, Real.cos_neg]
    ring
  simp only [hh, ← Finset.mul_sum]
  field_simp
lemma die_abs_le (k : ℕ) (x : ℝ) : |die k x| ≤ |Real.cos (k * x)| := by
  rw [die_factor, abs_mul]
  have h : |(∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1 - k) * x)) / (k : ℝ)| ≤ 1 := by
    by_cases hk : k = 0
    · simp [hk]
    have hk' : 0 < (k : ℝ) := by positivity
    rw [abs_div, abs_of_nonneg hk'.le, div_le_iff₀ hk', one_mul]
    calc
     _ ≤ ∑ j ∈ Finset.range k, |Real.cos ((2 * (j : ℝ) + 1 - k) * x)| := Finset.abs_sum_le_sum_abs _ _
     _ ≤ ∑ _ ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => Real.abs_cos_le_one _)
     _ = _ := by simp
  simpa using mul_le_mul_of_nonneg_left h (abs_nonneg (Real.cos (k * x)))
lemma near_die (k : ℕ) (x : ℝ) (hk : 0 < k) (hx : 0 ≤ x) (hsmall : (k:ℝ)*x ≤ 1/2) :
    |die k x - (1 - vDie k*x^2/2)| ≤ 16*((k : ℝ)*x)^4 := by
  let f (j : ℕ) : ℝ := w k j * x
  have H : ∑ j ∈ Finset.range (2*k), (1 - f j ^ 2 / 2) = (2*(k : ℝ)) * (1 - vDie k*x^2/2) := by
    have e (j) : f j ^ 2 / 2 = w k j ^ 2 * (x^2/2) := by dsimp [f]; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, die_var, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one]
    ring
  have e : die k x - (1 - vDie k*x^2/2) =
    (∑ j ∈ Finset.range (2*k), (Real.cos (f j) - (1 - f j^2/2))) / (2*(k : ℝ)) := by
    change (∑ j ∈ Finset.range (2*k), Real.cos (f j)) / (2*(k : ℝ)) - _ = _
    rw [Finset.sum_sub_distrib, H]
    field_simp
  rw [e, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2*(k : ℝ)), div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ j ∈ Finset.range (2*k), |Real.cos (f j) - (1 - f j^2/2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (2*k), 16*((k : ℝ)*x)^4 := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : (j : ℝ) + 1 ≤ 2*(k : ℝ) := by exact_mod_cast (show j + 1 ≤ 2*k from Finset.mem_range.mp hj)
      have hf : |f j| ≤ 2*((k : ℝ)*x) := by
        dsimp [f, w]
        rw [abs_mul, abs_of_nonneg hx]
        have hc : |2*(j : ℝ)+1-2*k| ≤ 2*(k : ℝ) := abs_le.mpr ⟨by linarith [show 0 ≤ (j:ℝ) by positivity], by linarith⟩
        calc
          _ ≤ (2*(k:ℝ))*x := mul_le_mul_of_nonneg_right hc hx
          _ = _ := by ring
      have h1 : |f j| ≤ 1 := by linarith
      refine (near_cos (f j) h1).trans ?_
      have hp := pow_le_pow_left₀ (abs_nonneg (f j)) hf 4
      rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ f j ^ 4)] at hp
      convert hp using 1
      ring
    _ = _ := by simp; ring
lemma far_die (k : ℕ) (x : ℝ) (hk : 0 < k) (hx : x ≤ Real.pi/2) (hu : 1 ≤ (k:ℝ)*x) :
    |die k x| ≤ (4/5)/((k:ℝ)*x) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hx' : 0 < x := pos_of_mul_pos_left (by linarith) hk'.le
  have hp : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx' (by linarith [Real.pi_pos])
  rw [die_trig k x hk hp, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ)*Real.sin x)]
  have H := Real.mul_le_sin hx'.le hx
  have hpi : Real.pi ≤ 16/5 := by linarith [Real.pi_lt_d2]
  have h4 : (5/8:ℝ)*x ≤ Real.sin x := by
    have hh : (5/8:ℝ) ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right hh hx'.le).trans H
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 1 * ((k:ℝ)*x) := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h4 hk'.le]
lemma pow_bound {a b L : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L) (m : ℕ) :
    |a^(m+1) - b^(m+1)| ≤ ((m : ℝ) + 1) * L^m * |a-b| := by
  have hL := (abs_nonneg a).trans ha
  induction m with
  | zero => simp
  | succ m ih =>
    have e : a^(m+1+1) - b^(m+1+1) = a * (a^(m+1) - b^(m+1)) + (a-b) * b^(m+1) := by rw [pow_succ a (m+1), pow_succ b (m+1)]; ring
    rw [e]
    calc
      _ ≤ |a * (a^(m+1)-b^(m+1))| + |(a-b)*b^(m+1)| := abs_add_le _ _
      _ ≤ L * (((m : ℝ)+1)*L^m*|a-b|) + |a-b| * L^(m+1) := by
        simp only [abs_mul, abs_pow]
        gcongr
      _ = _ := by push_cast; rw [pow_succ]; ring
lemma gauss_approx (a b y D : ℝ) (ha : |a| ≤ Real.exp (-y)) (hy : 0 ≤ y) (hb : y ≤ b)
    (hD : |a - Real.exp (-b)| ≤ D) (t : ℕ) (ht : 2 ≤ t) :
    |a^t - Real.exp (-(t:ℝ)*b)| ≤ (t:ℝ)*D*Real.exp (-(t:ℝ)*y/2) := by
  have hb' : |Real.exp (-b)| ≤ Real.exp (-y) := by rw [abs_of_pos (Real.exp_pos _)]; gcongr
  have H := pow_bound ha hb' (t-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one, sub_add_cancel] at H
  rw [show -(t:ℝ)*b = (t:ℝ)*(-b) by ring, Real.exp_nat_mul]
  refine H.trans ?_
  rw [mul_right_comm]
  have hh : (2:ℝ) ≤ t := by exact_mod_cast ht
  have he : Real.exp (-y)^(t-1) ≤ Real.exp (-(t:ℝ)*y/2) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) hy]
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  gcongr
lemma exp_diff (a b L : ℝ) (ha : L ≤ a) (hb : L ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a-b| * Real.exp (-L) := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (a := Real.exp (-a)), abs_sub_comm (a := a)]
    exact this b a hb ha (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))), abs_of_nonpos (sub_nonpos.mpr hab)]
  have he : Real.exp (-b) = Real.exp (-a)*Real.exp (a-b) := by rw [← Real.exp_add]; congr 1; ring
  rw [he, ← mul_one_sub]
  calc
    _ ≤ Real.exp (-a) * (-(a-b)) := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a-b)]) (Real.exp_nonneg _)
    _ ≤ _ := by rw [mul_comm]; gcongr; linarith
lemma exp_near (a b u D : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ u^2) (hu : u^2 ≤ 1)
    (h : |a - (1-b)| ≤ D*u^4) : |a - Real.exp (-b)| ≤ (D+1)*u^4 := by
  have H := Real.abs_exp_sub_one_sub_id_le (x := -b) (by rw [abs_neg, abs_of_nonneg hb0]; linarith)
  have hb2 := pow_le_pow_left₀ hb0 hb1 2
  have H' : |1-b-Real.exp (-b)| ≤ b^2 := by
    rw [abs_sub_comm, show Real.exp (-b) - (1-b) = Real.exp (-b) - 1 - (-b) by ring]
    simpa using H
  exact ((abs_sub_le a (1-b) _).trans (add_le_add h H')).trans (by nlinarith)
set_option maxHeartbeats 600000 in
lemma envelope_near (m n : ℕ) (u x q c d : ℝ) (hm : 4 ≤ m) (hx : 0 ≤ x) (hxu : x ≤ u)
    (hq : u^2 ≤ q*x^2) (hq2 : q*x^2 ≤ 2*u^2)
    (hn : (m:ℝ)*u^2/2 ≤ (n:ℝ)*x^2) (hn' : (n:ℝ)*x^2 ≤ 3*(m:ℝ)*u^2)
    (hn2 : 2 ≤ n) (hmatch : |(n:ℝ)*x^2-(m:ℝ)*q*x^2| ≤ 2*u^2)
    (hc : |c| ≤ Real.exp (-x^2/8))
    (hd : |d| ≤ Real.exp (-u^2/8))
    (hc' : |c-(1-x^2/2)| ≤ x^4)
    (hd' : |d-(1-q*x^2/2)| ≤ 16*u^4)
    (h : u ≤ 1/2) :
    |c^n-d^m| ≤ (23*((m:ℝ)*u^2)^2+8*((m:ℝ)*u^2))*Real.exp (-((m:ℝ)*u^2)/32) / m := by
  let v := (m:ℝ)*u^2
  have hm0 : 0 < (m:ℝ) := by positivity
  have hu : 0 ≤ u := hx.trans hxu
  have hu2 : u^2 ≤ 1 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr h)]
  have hx2 : x^2 ≤ u^2 := pow_le_pow_left₀ hx hxu 2
  have ha' := exp_near c (x^2/2) x 1 (by positivity) (by nlinarith [sq_nonneg x]) (hx2.trans hu2) (by simpa using hc')
  norm_num at ha'
  have ha := gauss_approx c (x^2/2) (x^2/8) (2*x^4) (by simpa only [neg_div] using hc)
    (by positivity) (by nlinarith [sq_nonneg x]) ha' n hn2
  have hbd := exp_near d (q*x^2/2) u 16 (by nlinarith [sq_nonneg u]) (by linarith) hu2 hd'
  norm_num at hbd
  have hb := gauss_approx d (q*x^2/2) (u^2/8) (17*u^4) (by simpa only [neg_div] using hd) (by positivity)
    (by nlinarith [sq_nonneg u]) hbd m (by omega)
  have hc1 : |c^n - Real.exp (-(n:ℝ)*(x^2/2))| ≤ 6*(m:ℝ)*u^4*Real.exp (-v/32) := by
    refine ha.trans ?_
    apply mul_le_mul
    · nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg x),
        mul_le_mul_of_nonneg_left hx2 (show 0 ≤ 3*(m:ℝ)*u^2 by positivity)]
    · apply Real.exp_le_exp.mpr
      dsimp [v]; linarith
    · positivity
    · positivity
  have hd1 : |d^m - Real.exp (-(m:ℝ)*(q*x^2/2))| ≤ 17*(m:ℝ)*u^4*Real.exp (-v/32) := by
    refine hb.trans ?_
    rw [show (m:ℝ)*(17*u^4) = 17*(m:ℝ)*u^4 by ring]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    dsimp [v]; nlinarith [show 0 ≤ (m:ℝ)*u^2 by positivity]
  have H := exp_diff ((n:ℝ)*(x^2/2)) ((m:ℝ)*(q*x^2/2)) (v/32) (by dsimp [v]; linarith)
    (by dsimp [v]; nlinarith [mul_le_mul_of_nonneg_left hq hm0.le])
  have H' : |Real.exp (-(n:ℝ)*(x^2/2)) - Real.exp (-(m:ℝ)*(q*x^2/2))| ≤ u^2*Real.exp (-v/32) := by
    simp only [neg_mul, neg_div] at H ⊢
    refine H.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    rw [show (n:ℝ)*(x^2/2)-(m:ℝ)*(q*x^2/2) = ((n:ℝ)*x^2-(m:ℝ)*q*x^2)/2 by ring, abs_div]
    norm_num
    linarith
  rw [abs_sub_comm] at hd1
  have HH := (abs_sub_le (c^n) _ (d^m)).trans (add_le_add hc1 ((abs_sub_le _ _ (d^m)).trans (add_le_add H' hd1)))
  refine HH.trans ?_
  apply (le_div_iff₀ hm0).mpr
  dsimp [v]
  nlinarith [show 0 ≤ (m:ℝ)*u^2*Real.exp (-((m:ℝ)*u^2)/32) by positivity]
lemma pow_exp (a y : ℝ) (ha : |a| ≤ Real.exp y) (m : ℕ) : |a^m| ≤ Real.exp ((m:ℝ)*y) := by
  rw [abs_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) ha _
lemma exp_bound_aux (v : ℝ) (hv : 0 ≤ v) (i : ℕ) :
    v^i * Real.exp (-v/32) ≤ (32 : ℝ)^i * (i.factorial : ℝ) := by
  have hi : 0 < (i.factorial : ℝ) := by positivity
  have h := (div_le_iff₀ hi).mp (Real.pow_div_factorial_le_exp (v/32) (by positivity) i)
  rw [div_pow, div_le_iff₀ (by positivity : 0 < (32:ℝ)^i)] at h
  calc
    _ ≤ Real.exp (v/32) * i.factorial * (32:ℝ)^i * Real.exp (-v/32) := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = _ := by rw [show -v/32 = -(v/32) by ring, Real.exp_neg]; field_simp
lemma alg_bound (v : ℝ) (hv : 0 ≤ v) :
    (23*v^2 + 8*v) * Real.exp (-v/32) ≤ 10000000 / (1+v) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have h1 := exp_bound_aux v hv 1
  have h2 := exp_bound_aux v hv 2
  have h3 := exp_bound_aux v hv 3
  norm_num at h1 h2 h3
  nlinarith
lemma exp_m_bound (m : ℕ) : (m : ℝ)^2 * (4/5 : ℝ)^m ≤ 50 := by
  have h := Real.add_one_le_exp (-(1/5 : ℝ))
  have hp : (4/5 : ℝ)^m ≤ Real.exp (-(m : ℝ)/5) := by
    rw [show -(m : ℝ)/5 = (m : ℝ)*(-(1/5)) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    linarith
  have h2 := Real.pow_div_factorial_le_exp ((m : ℝ)/5) (by positivity) 2
  norm_num at h2
  calc
    _ ≤ (m : ℝ)^2 * Real.exp (-(m : ℝ)/5) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ (50 * Real.exp ((m : ℝ)/5)) * Real.exp (-(m : ℝ)/5) := by gcongr; nlinarith
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show (m:ℝ)/5 + -(m:ℝ)/5 = 0 by ring, Real.exp_zero, mul_one]
lemma geometric_tail (m : ℕ) (u d : ℝ) (hm : 2 ≤ m) (hu : 1 ≤ u)
    (hd : |d| ≤ (4/5)/u) :
    |d^m| ≤ 100 / ((m:ℝ)*(1+(m:ℝ)*u^2)) := by
  have hg := exp_m_bound m
  have hp : (0 : ℝ) < m := by positivity
  have hU : 0 < u := by linarith
  have h1 : 1 ≤ (m:ℝ)*u^2 := by
    have hh : 1 ≤ u^2 := one_le_pow₀ hu
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ (m:ℝ) by exact_mod_cast (show 1 ≤ m by omega))) (sq_nonneg u)]
  have h2 : |d^m| ≤ (4/5:ℝ)^m/u^2 := by
    rw [abs_pow]
    calc
      _ ≤ ((4/5:ℝ)/u)^m := pow_le_pow_left₀ (abs_nonneg _) hd _
      _ = (4/5:ℝ)^m/u^m := div_pow ..
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hu hm)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ((4/5:ℝ)^m/u^2) * (2*(m:ℝ)^2*u^2) := by
      apply mul_le_mul h2 _ (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
    _ = 2*((m:ℝ)^2*(4/5:ℝ)^m) := by field_simp
    _ ≤ 100 := by linarith
lemma exponential_tail {u v M : ℝ} (hu : 1/2 ≤ u) (hm : 0 < M) (hv : v = M*u^2) :
    Real.exp (-v/16) ≤ 4*v * Real.exp (-v/32) / M := by
  have h1 : 1 ≤ 4*u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u + 1/2 by linarith)]
  have h2 : 0 ≤ v := by rw [hv]; positivity
  apply (le_div_iff₀ hm).mpr
  have h3 : M ≤ 4*v := by rw [hv]; nlinarith [mul_le_mul_of_nonneg_left h1 hm.le]
  calc
    _ ≤ Real.exp (-v/32) * (4*v) := mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h3 hm.le (Real.exp_nonneg _)
    _ = _ := mul_comm _ _
lemma envelope_aux (m n : ℕ) (u x q c d : ℝ) (hm : 4 ≤ m) (hx : 0 ≤ x) (hxu : x ≤ u)
    (hq : u^2 ≤ q*x^2) (hq2 : q*x^2 ≤ 2*u^2)
    (hn : (m:ℝ)*u^2/2 ≤ (n:ℝ)*x^2) (hn' : (n:ℝ)*x^2 ≤ 3*(m:ℝ)*u^2)
    (hn2 : 2 ≤ n) (hmatch : |(n:ℝ)*x^2-(m:ℝ)*q*x^2| ≤ 2*u^2)
    (hc : |c| ≤ Real.exp (-x^2/8))
    (hd : u ≤ 1 → |d| ≤ Real.exp (-u^2/8))
    (hc' : u ≤ 1/2 → |c-(1-x^2/2)| ≤ x^4)
    (hd' : u ≤ 1/2 → |d-(1-q*x^2/2)| ≤ 16*u^4)
    (hf : 1 ≤ u → |d| ≤ (4/5)/u) :
    |c^n-d^m| ≤ 20000000 / ((m:ℝ)*(1+(m:ℝ)*u^2)) := by
  let v := (m:ℝ)*u^2
  have hv : 0 ≤ v := by positivity
  have hm0 : 0 < (m:ℝ) := by positivity
  have Hpoly : (23*v^2+8*v)*Real.exp (-v/32) / m ≤ 10000000 / ((m:ℝ)*(1+v)) := by
    simpa only [div_div, mul_comm (1+v)] using div_le_div_of_nonneg_right (alg_bound v hv) hm0.le
  have Hsmall : 8*v*Real.exp (-v/32)/m ≤ 10000000 / ((m:ℝ)*(1+v)) := by
    refine le_trans ?_ Hpoly
    gcongr
    nlinarith [sq_nonneg v]
  have Hconst : 10000000 / ((m:ℝ)*(1+v)) ≤ 20000000 / ((m:ℝ)*(1+v)) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  by_cases h : u ≤ 1/2
  · exact (envelope_near m n u x q c d hm hx hxu hq hq2 hn hn' hn2 hmatch hc (hd (by linarith)) (hc' h) (hd' h) h).trans (Hpoly.trans Hconst)
  · have ht := exponential_tail (show 1/2 ≤ u by linarith) hm0 (rfl : v = (m:ℝ)*u^2)
    have hcn : |c^n| ≤ 4*v*Real.exp (-v/32)/m := by
      refine (pow_exp c _ hc n).trans ((Real.exp_le_exp.mpr ?_).trans ht)
      dsimp [v]; linarith
    by_cases hu : u ≤ 1
    · have hdm : |d^m| ≤ 4*v*Real.exp (-v/32)/m := by
        refine (pow_exp d _ (hd hu) m).trans ((Real.exp_le_exp.mpr ?_).trans ht)
        dsimp [v]; nlinarith [show 0 ≤ (m:ℝ)*u^2 by positivity]
      refine ((abs_sub _ _).trans (add_le_add hcn hdm)).trans ?_
      rw [show 4*v*Real.exp (-v/32)/m + 4*v*Real.exp (-v/32)/m = 8*v*Real.exp (-v/32)/m by ring]
      exact Hsmall.trans Hconst
    · have hdm := geometric_tail m u d (by omega) (by linarith) (hf (by linarith))
      have hcn' : |c^n| ≤ 10000000 / ((m:ℝ)*(1+v)) := by
        refine hcn.trans (le_trans ?_ Hsmall)
        gcongr
        linarith
      refine ((abs_sub _ _).trans (add_le_add hcn' hdm)).trans ?_
      change 10000000 / ((m:ℝ)*(1+v)) + 100 / ((m:ℝ)*(1+v)) ≤ _
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
lemma envelope (m n k : ℕ) (x : ℝ) (hm : 4 ≤ m) (hk : 0 < k) (hx : 0 ≤ x) (hx2 : x ≤ Real.pi/2)
    (h : |(n:ℝ)-(m:ℝ)*vDie k| ≤ vDie k) :
    |Real.cos x^n-die k x^m| ≤ 20000000 / ((m:ℝ)*(1+(m:ℝ)*((k:ℝ)*x)^2)) := by
  let u := (k:ℝ)*x
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hxu : x ≤ u := by dsimp [u]; nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hx]
  have huv : u^2 = (k:ℝ)^2 * x^2 := by dsimp [u]; ring
  have ⟨hqa,hqb⟩ := v_bounds k hk
  have ⟨hlo,hhi⟩ := abs_le.mp h
  have hq1 : 1 ≤ vDie k := (one_le_pow₀ hk1).trans hqa
  have hm0 : 0 ≤ (m:ℝ) := by positivity
  have hna : (m:ℝ)*(k:ℝ)^2/2 ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left hqa (show 0 ≤ (m:ℝ)/2 by positivity),
      mul_nonneg (show 0 ≤ (m:ℝ)/2-1 by linarith) (show 0 ≤ vDie k by linarith)]
  have hnb : (n:ℝ) ≤ 3*(m:ℝ)*(k:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hqb (show 0 ≤ (m:ℝ)+1 by positivity),
      mul_nonneg (show 0 ≤ (m:ℝ)-2 by linarith) (sq_nonneg (k:ℝ))]
  have hn2 : 2 ≤ n := by
    have H : (2:ℝ) ≤ n := by nlinarith [mul_le_mul hm4 (show 1 ≤ (k:ℝ)^2 from one_le_pow₀ hk1) (by norm_num) hm0]
    exact_mod_cast H
  refine envelope_aux m n u x (vDie k) _ _ hm hx hxu ?_ ?_ ?_ ?_ hn2 ?_ ?_ ?_ ?_ (near_die k x hk hx) (far_die k x hk hx2)
  · rw [huv]; gcongr
  · rw [huv]; nlinarith [mul_le_mul_of_nonneg_right hqb (sq_nonneg x)]
  · rw [huv]; nlinarith [mul_le_mul_of_nonneg_right hna (sq_nonneg x)]
  · rw [huv]; nlinarith [mul_le_mul_of_nonneg_right hnb (sq_nonneg x)]
  · rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg x), huv]
    nlinarith [mul_le_mul_of_nonneg_right (h.trans hqb) (sq_nonneg x)]
  · simpa only [neg_div] using exp_cos x (by rwa [abs_of_nonneg hx])
  · intro hu
    have H := (die_abs_le k x).trans (exp_cos u (by rw [abs_of_nonneg (hx.trans hxu)]; linarith [Real.pi_gt_three]))
    simpa only [neg_div] using H
  · intro hu
    exact near_cos x (by rw [abs_of_nonneg hx]; linarith)
noncomputable def J : ℝ := ∫ x : ℝ, (1+x^2)⁻¹
lemma J_nonneg : 0 ≤ J := MeasureTheory.integral_nonneg (fun x => by positivity)
lemma scaled_integral (m k : ℕ) (f : ℝ → ℝ) (hm : 0 < m) (hk : 0 < k) (hf : Continuous f)
    (h : ∀ x ∈ Set.Icc (0:ℝ) (Real.pi/2), |f x| ≤ 20000000 / ((m:ℝ)*(1+(m:ℝ)*((k:ℝ)*x)^2))) :
    |∫ x in (0:ℝ)..(Real.pi/2), f x| ≤ 20000000 * J / ((m:ℝ)*(k:ℝ)*Real.sqrt m) := by
  let b := Real.pi/2
  let M : ℝ := m
  let c := (k:ℝ)*Real.sqrt M
  let g (x : ℝ) := (1+x^2)⁻¹
  have hM : 0 < M := by positivity
  have hb : 0 ≤ b := by positivity
  have hc : 0 < c := by positivity
  have Cg : Continuous g := by
    unfold g
    apply Continuous.inv₀ (by fun_prop)
    intro x
    positivity
  have he (x : ℝ) : 20000000 / ((m:ℝ)*(1+(m:ℝ)*((k:ℝ)*x)^2)) = (20000000/M)*g (c*x) := by
    have H : (c*x)^2 = M*((k:ℝ)*x)^2 := by dsimp [c]; rw [mul_pow, mul_pow, Real.sq_sqrt hM.le]; ring
    dsimp only [g]
    rw [H, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
    dsimp [M]
    ring
  have hg : (∫ x in (0:ℝ)..(b*c), g x) ≤ J := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    exact MeasureTheory.integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall (fun x => by dsimp [g]; positivity)) integrable_inv_one_add_sq
  calc
    _ ≤ ∫ x in (0:ℝ)..b, |f x| := by simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm (f := f) hb)
    _ ≤ ∫ x in (0:ℝ)..b, (20000000/M)*g (c*x) := by
      have C : Continuous fun x => (20000000/M)*g (c*x) := continuous_const.mul (Cg.comp (continuous_const.mul continuous_id))
      apply intervalIntegral.integral_mono_on hb (hf.abs.intervalIntegrable _ _) (C.intervalIntegrable _ _)
      intro x hx
      rw [← he]
      exact h x hx
    _ = (20000000/M)*(c⁻¹ * ∫ x in (0:ℝ)..(b*c), g x) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left g hc.ne', mul_zero, mul_comm c b, smul_eq_mul]
    _ ≤ (20000000/M)*(c⁻¹ * J) := by gcongr
    _ = _ := by dsimp [c, M]; ring
lemma rate (m n k : ℕ) (hm : 4 ≤ m) (hk : 0 < k) (hp : n%2 = m%2)
    (hv : |(n:ℝ)-(m:ℝ)*vDie k| ≤ vDie k) :
    tvDist (coinPMF n) (diePMF m k) ≤ (100000000*J/(Real.pi/2)) / Real.sqrt m := by
  have hm' : 0 < m := by omega
  let e := 20000000*J / ((m:ℝ)*(k:ℝ)*Real.sqrt m) / (Real.pi/2)
  have he : 0 ≤ e := by dsimp [e]; positivity [J_nonneg]
  have H : tvDist (coinPMF n) (diePMF m k) ≤ 5*(m:ℝ)*k*e := by
    apply sup_tv n m k hk hm' e he
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    let z := score k m a
    have zm : z % 2 = (m:ℤ)%2 := score_par k m a
    have zn : z % 2 = (n:ℤ)%2 := by omega
    change |diePMF n 1 z - diePMF m k z| ≤ e
    rw [four_inv 1 n z (by decide) zn, four_inv k m z hk zm, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
    simp only [die_one]
    let f (x : ℝ) := (Real.cos x^n-die k x^m)*Real.cos ((z:ℝ)*x)
    have C1 : Continuous fun x : ℝ => Real.cos x^n * Real.cos ((z:ℝ)*x) := by fun_prop
    have C2 : Continuous fun x : ℝ => die k x^m * Real.cos ((z:ℝ)*x) := (die_cont k |>.pow m).mul (by fun_prop)
    have Cf : Continuous f := (Real.continuous_cos.pow n |>.sub (die_cont k |>.pow m)).mul (by fun_prop)
    rw [← intervalIntegral.integral_sub (C1.intervalIntegrable _ _) (C2.intervalIntegrable _ _)]
    simp_rw [← sub_mul]
    apply div_le_div_of_nonneg_right (scaled_integral m k f hm' hk Cf ?_) (by positivity)
    intro x hx
    change |(Real.cos x^n-die k x^m)*Real.cos ((z:ℝ)*x)| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans (by rw [mul_one]; exact envelope m n k x hm hk hx.1 hx.2 hv)
  refine H.trans_eq ?_
  dsimp [e]
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  have hm0 : (m:ℝ) ≠ 0 := by positivity
  field_simp
  ring
end OMA.Mo293020

open OMA.Mo293020

theorem OMA.solution : type_of% @OMA.S_mo_293020.main := by
  refine ⟨parity_tv, ?_, ?_, ?_⟩
  · intro n
    simp_rw [coin_die, tsum_weight]
    have H := avg_var 1 n (by decide) 0
    norm_num [vDie] at H
    exact H
  · intro m k hk
    rw [tsum_weight]
    simpa [vDie, mul_div_assoc] using avg_var k m hk 0
  · refine ⟨2 + 100000000*J/(Real.pi/2), by positivity [J_nonneg], ?_⟩
    intro m k n hm hk hp hv
    have hM : 0 < (m:ℝ) := by positivity
    have hC : 0 ≤ 100000000*J/(Real.pi/2) := by positivity [J_nonneg]
    have hV : |(n:ℝ)-(m:ℝ)*vDie k| ≤ vDie k := by simpa [vDie, mul_div_assoc] using hv
    by_cases hh : 4 ≤ m
    · exact (rate m n k hh hk hp hV).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    · have H : (m:ℝ) ≤ 2^2 := by norm_num; exact_mod_cast (by omega : m ≤ 4)
      have hs : Real.sqrt (m:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, H⟩
      exact (tv_one n m k hk).trans ((le_div_iff₀ (Real.sqrt_pos.2 hM)).mpr (by linarith))
