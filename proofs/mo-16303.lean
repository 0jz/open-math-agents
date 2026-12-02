import OMAStatements.S_mo_16303

open Filter
open scoped BigOperators

namespace OMA.S_mo_16303

noncomputable def g (c : ℝ) (k : ℤ) : ℝ := Real.exp (-c * (k : ℝ)^2)
noncomputable def theta (c : ℝ) : ℝ := ∑' k : ℤ, g c k
noncomputable def s (T : ℝ) (a : ℤ) : ℝ := ∑' k : ℤ, g (1/(4*T)) (2*k+a)
noncomputable def b (T : ℝ) : ℝ := (Real.pi*T) ^ (1/2 : ℝ)
noncomputable def v (c : ℝ) (a : ℤ) : ℝ := if a % 2 = 1 then 2*theta (4*c)-theta c else theta c
noncomputable def d (a : ℤ) : ℝ := if a % 2 = 1 then -2 else 2

lemma g_even (c : ℝ) : Function.Even (g c) := by
  intro k
  simp [g]

lemma gs {c : ℝ} (hc : 0 < c) : Summable (g c) := by
  have hn : Summable (fun n : ℕ => g c (n : ℤ)) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    intro n
    rw [← Real.exp_nat_mul]
    unfold g
    simp only [Int.cast_natCast]
    apply Real.exp_le_exp.mpr
    have hh : (n : ℝ) ≤ (n : ℝ)^2 := by
      cases n with
      | zero => norm_num
      | succ n => push_cast; nlinarith [sq_nonneg (n : ℝ)]
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hh)]
  exact Summable.of_nat_of_neg hn (by simpa only [g_even c _] using hn)

lemma gt {c : ℝ} (hc : 1 ≤ c) : |theta c - (1 + 2 * Real.exp (-c))| ≤ 4 * Real.exp (-2*c) := by
  have hc0 : 0 < c := by linarith
  have heq : theta c = 1 + 2 * (∑' n : ℕ, g c ((n : ℤ) + 1)) := by
    rw [theta, tsum_int_eq_zero_add_two_mul_tsum_pnat (g_even c) (gs hc0), ← Nat.cast_ofNat (R := ℝ), nsmul_eq_mul]
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => g c (n : ℤ))]
    simp [g]
  have hs : Summable (fun n : ℕ => g c ((n : ℤ) + 1)) := (gs hc0).comp_injective (by intro a b hab; exact_mod_cast (add_right_cancel hab : (a : ℤ) = (b : ℤ)))
  rw [heq, hs.tsum_eq_zero_add]
  have ha : g c 1 = Real.exp (-c) := by simp [g]
  simp only [Nat.cast_zero, zero_add, ha]
  let f : ℕ → ℝ := fun n => g c (((n+1 : ℕ) : ℤ) + 1)
  change |1 + 2 * (Real.exp (-c) + ∑' n, f n) - (1 + 2 * Real.exp (-c))| ≤ _
  have hb : ∀ n, f n ≤ Real.exp (-2*c) * (1/2 : ℝ)^n := by
    intro n
    have hh : Real.exp (-1 : ℝ) ≤ 1/2 := by
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ (by norm_num : (0:ℝ) < 2)
      linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      f n ≤ Real.exp (-2*c + (n : ℝ)*(-1)) := by
        unfold f g
        push_cast
        apply Real.exp_le_exp.mpr
        have hsub : 0 ≤ ((n : ℝ)+1+1)^2 - 2 := by nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
        nlinarith [mul_nonneg (sub_nonneg.mpr hc) hsub, sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
      _ = Real.exp (-2*c) * Real.exp (-1)^n := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hh _) (Real.exp_pos _).le
  have hf (n : ℕ) : 0 ≤ f n := (Real.exp_pos _).le
  have hgeom : Summable (fun n : ℕ => Real.exp (-2*c) * (1/2 : ℝ)^n) := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have hu := (hgeom.of_nonneg_of_le hf hb).tsum_le_tsum hb hgeom
  rw [tsum_mul_left, tsum_geometric_two] at hu
  have he : 1 + 2 * (Real.exp (-c) + ∑' n, f n) - (1 + 2 * Real.exp (-c)) = 2 * (∑' n, f n) := by ring
  rw [he, abs_of_nonneg (mul_nonneg (by norm_num) (tsum_nonneg hf))]
  linarith

lemma theta_inv {T : ℝ} (hT : 0 < T) :
    theta (1/T) = b T * theta (Real.pi^2*T) := by
  have hp : 0 < Real.pi*T := mul_pos Real.pi_pos hT
  have hh := Real.tsum_exp_neg_mul_int_sq (inv_pos.mpr hp)
  have h₁ : -Real.pi * (Real.pi*T)⁻¹ = -(1/T) := by field_simp
  have h₂ : -Real.pi / (Real.pi*T)⁻¹ = -(Real.pi^2*T) := by rw [div_inv_eq_mul]; ring
  rw [h₁, h₂, Real.inv_rpow hp.le, div_inv_eq_mul, one_mul] at hh
  exact hh

lemma ss {T : ℝ} (hT : 0 < T) (a : ℤ) :
    Summable (fun k : ℤ => g (1/(4*T)) (2*k+a)) :=
  (gs (by positivity)).comp_injective (by intro x y h; dsimp at h; omega)

def parityEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun k => 2*k) (fun k => 2*k+1)
  invFun k := if k % 2 = 0 then Sum.inl (k/2) else Sum.inr (k/2)
  left_inv := by rintro (k|k) <;> dsimp <;> split <;> simp_all <;> omega
  right_inv := by intro k; dsimp; split <;> dsimp <;> omega

lemma s_add (T : ℝ) (a d : ℤ) : s T (a + 2*d) = s T a := by
  unfold s
  refine Eq.trans (tsum_congr ?_) ((Equiv.addRight d).tsum_eq (fun k : ℤ => g (1/(4*T)) (2*k+a)))
  intro k
  change g (1/(4*T)) (2*k+(a+2*d)) = g (1/(4*T)) (2*(k+d)+a)
  congr 1
  ring

lemma s_zero (T : ℝ) : s T 0 = theta (1/T) := by
  unfold s theta
  apply tsum_congr
  intro k
  unfold g
  push_cast
  congr 1
  ring

lemma s_split {T : ℝ} (hT : 0 < T) : theta (1/(4*T)) = s T 0 + s T 1 := by
  rw [theta, ← parityEquiv.tsum_eq (g (1/(4*T)))]
  have hf := Summable.tsum_sum (f := fun z => g (1/(4*T)) (parityEquiv z))
    (by simpa [Function.comp_def, parityEquiv] using ss hT 0)
    (by simpa [Function.comp_def, parityEquiv] using ss hT 1)
  change _ = (∑' i : ℤ, g (1/(4*T)) (2*i)) + (∑' i : ℤ, g (1/(4*T)) (2*i+1)) at hf
  simpa only [s, add_zero] using hf

lemma b_four {T : ℝ} (hT : 0 < T) : b (4*T) = 2*b T := by
  unfold b
  rw [show Real.pi*(4*T) = 4*(Real.pi*T) by ring, Real.mul_rpow (by norm_num) (by positivity)]
  norm_num [← Real.sqrt_eq_rpow]

lemma s_eval {T : ℝ} (hT : 0 < T) (a : ℤ) : s T a = b T * v (Real.pi^2*T) a := by
  have hr : a = a % 2 + 2*(a/2) := by omega
  conv_lhs => rw [hr, s_add]
  have he := theta_inv hT
  have h4 := theta_inv (show 0 < 4*T by positivity)
  rw [b_four hT, show Real.pi^2*(4*T) = 4*(Real.pi^2*T) by ring] at h4
  have h0 : s T 0 = b T * theta (Real.pi^2*T) := (s_zero T).trans he
  have h1 : s T 1 = b T * (2*theta (4*(Real.pi^2*T))-theta (Real.pi^2*T)) := by
    linarith [s_split hT]
  unfold v
  split
  · rename_i hh; rw [hh, h1]
  · rename_i hh; rw [show a % 2 = 0 by omega, h0]

lemma hasSum_mul_pair {α β : Type} {f : α → ℝ} {g : β → ℝ} {F G : ℝ} (hf : HasSum f F) (hg : HasSum g G)
    (hf₀ : ∀ i, 0 ≤ f i) (hg₀ : ∀ j, 0 ≤ g j) :
    HasSum (fun p : α × β => f p.1 * g p.2) (F * G) := by
  apply hf.mul hg
  exact summable_mul_of_summable_norm (by simpa [Real.norm_eq_abs, abs_of_nonneg, hf₀] using hf.summable) (by simpa [Real.norm_eq_abs, abs_of_nonneg, hg₀] using hg.summable)

def finEquiv (n : ℕ) : (ℤ × (Fin n → ℤ)) ≃ (Fin (n+1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun k := (k 0, fun i => k i.succ)
  left_inv := by rintro ⟨x,xs⟩; simp
  right_inv := by intro k; exact Fin.cons_self_tail k

set_option maxHeartbeats 1000000 in
lemma lattice {n : ℕ} (f : Fin n → ℤ → ℝ) (hf : ∀ i, Summable (f i))
    (hn : ∀ i k, 0 ≤ f i k) :
    HasSum (fun k : Fin n → ℤ => ∏ i, f i (k i)) (∏ i, ∑' j, f i j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (finEquiv n).hasSum_iff, Fin.prod_univ_succ]
    simp only [Function.comp_def, Fin.prod_univ_succ]
    change HasSum (fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ i, f i.succ (p.2 i)) _
    have hh := ih (fun i => f i.succ) (fun i => hf i.succ) (fun i => hn i.succ)
    exact hasSum_mul_pair (hf 0).hasSum hh
      (hn 0) (fun k => Finset.prod_nonneg (fun i _ => hn i.succ (k i)))

lemma lattice_eval {n : ℕ} {T : ℝ} (hT : 0 < T) (a : Fin n → ℤ) :
    gaussianSum T a = Real.exp (-(sqNorm a) / (4*T)) * ∏ i, s T (a i) := by
  rw [gaussianSum]
  unfold s
  have hl := (lattice (fun i k => g (1/(4*T)) (2*k+a i)) (fun i => ss hT (a i)) (fun _ _ => (Real.exp_pos _).le)).tsum_eq
  rw [← hl, ← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [g, ← Real.exp_sum, ← Real.exp_add, sqNorm, Pi.add_apply, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  congr 1
  simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp <;> ring

lemma normalized {n : ℕ} {T : ℝ} (hT : 0 < T) (a : Fin n → ℤ) :
    gaussianSum T a / (Real.rpow (Real.pi*T) ((n : ℝ)/2) * Real.exp (-(sqNorm a) / (4*T))) =
      ∏ i, v (Real.pi^2*T) (a i) := by
  have hp : 0 < Real.pi*T := mul_pos Real.pi_pos hT
  have hr : Real.rpow (Real.pi*T) ((n : ℝ)/2) = b T ^ n := by
    unfold b
    change (Real.pi*T)^((n : ℝ)/2) = _
    rw [div_eq_mul_inv, mul_comm (n : ℝ), Real.rpow_mul hp.le, Real.rpow_natCast, one_div]
  rw [lattice_eval hT, hr]
  simp_rw [s_eval hT, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb : 0 < b T := Real.rpow_pos_of_pos hp _
  field_simp

lemma abs_add_rewrite {a b c : ℝ} (h : a = b+c) : |a| ≤ |b|+|c| := by
  rw [h]
  exact abs_add_le _ _

lemma v_err {c : ℝ} (hc : 1 ≤ c) (a : ℤ) :
    |v c a - (1+d a*Real.exp (-c))| ≤ 16*Real.exp (-2*c) := by
  have h0 := gt hc
  unfold v d
  split
  · have he4 : Real.exp (-(4*c)) ≤ Real.exp (-2*c) := Real.exp_le_exp.mpr (by linarith)
    have he8 : Real.exp (-2*(4*c)) ≤ Real.exp (-2*c) := Real.exp_le_exp.mpr (by linarith)
    have h4 := gt (show 1 ≤ 4*c by linarith)
    have h4' : |theta (4*c)-1| ≤ 6*Real.exp (-2*c) := by
      calc
        _ ≤ |theta (4*c) - (1+2*Real.exp (-(4*c)))| + |2*Real.exp (-(4*c))| := abs_add_rewrite (by ring)
        _ ≤ _ := by
          rw [abs_of_nonneg (by positivity : 0 ≤ 2 * Real.exp (-(4*c)))]
          linarith
    calc
      _ = |2*(theta (4*c)-1) - (theta c - (1+2*Real.exp (-c)))| := by congr 1; ring
      _ ≤ |2*(theta (4*c)-1)| + |theta c - (1+2*Real.exp (-c))| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (2*(theta (4*c)-1)) (-(theta c - (1+2*Real.exp (-c))))
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith
  · have := Real.exp_pos (-2*c)
    linarith

noncomputable def err : ℕ → ℝ
  | 0 => 0
  | n+1 => 16 + 36*(n : ℝ) + 19*err n

lemma err_nn (n : ℕ) : 0 ≤ err n := by
  induction n with
  | zero => simp [err]
  | succ n ih => simp only [err]; positivity

lemma prod_err {ι : Type} (s : Finset ι) (x y : ι → ℝ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : ∀ i, |x i| ≤ 2*q) (hy : ∀ i, |y i - (1+x i)| ≤ 16*q^2) :
    |(∏ i ∈ s, y i) - (1 + ∑ i ∈ s, x i)| ≤ err s.card * q^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [err]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, err]
    let A := ∑ j ∈ s, x j
    let P := ∏ j ∈ s, y j
    have ha : |A| ≤ 2*(s.card : ℝ)*q := by
      calc
        _ ≤ ∑ j ∈ s, |x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ s, 2*q := Finset.sum_le_sum (fun j _ => hx j)
        _ = _ := by simp; ring
    have hq2 : q^2 ≤ q := by nlinarith [mul_nonneg hq (sub_nonneg.mpr hq1)]
    have hy1 : |y i - 1| ≤ 18*q := by
      calc
        _ ≤ |y i - (1+x i)| + |x i| := abs_add_rewrite (by ring)
        _ ≤ _ := by linarith [hy i, hx i]
    have hy2 : |y i| ≤ 19 := by
      calc
        _ ≤ |y i - 1| + |(1 : ℝ)| := abs_add_rewrite (by ring)
        _ ≤ _ := by rw [abs_one]; linarith
    change |y i * P - (1 + (x i + A))| ≤ _
    calc
      _ = |(y i - (1+x i)) + (y i - 1)*A + y i*(P-(1+A))| := by congr 1; ring
      _ ≤ |y i - (1+x i)| + |(y i - 1)*A| + |y i*(P-(1+A))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 16*q^2 + (18*q)*(2*(s.card : ℝ)*q) + 19*(err s.card*q^2) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (add_le_add (hy i) (mul_le_mul hy1 ha (abs_nonneg _) (by positivity)))
          (mul_le_mul hy2 ih (abs_nonneg _) (by norm_num))
      _ = _ := by ring

lemma sum_d {n : ℕ} (a : Fin n → ℤ) : (∑ i, d (a i)) = 2*((n : ℝ) - 2*(oddCount a : ℝ)) := by
  classical
  have h (j : ℤ) : d j = 2 - (if j % 2 = 1 then 4 else 0) := by unfold d; split <;> norm_num
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp [oddCount]
  ring

end OMA.S_mo_16303

open OMA.S_mo_16303

theorem OMA.solution : type_of% @OMA.S_mo_16303.main := by
  intro n
  refine ⟨err n, err_nn n, ?_⟩
  have hp : 0 < Real.pi ^ 2 := by positivity
  filter_upwards [eventually_ge_atTop ((Real.pi ^ 2)⁻¹)] with T hT
  intro a
  have ht : 0 < T := lt_of_lt_of_le (inv_pos.mpr hp) hT
  let c : ℝ := Real.pi^2*T
  have hc : 1 ≤ c := by
    calc
      1 = (Real.pi ^ 2)⁻¹ * Real.pi ^ 2 := by field_simp
      _ ≤ T * Real.pi ^ 2 := mul_le_mul_of_nonneg_right hT hp.le
      _ = c := mul_comm _ _
  have hq2 : Real.exp (-c)^2 = Real.exp (-2*c) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [normalized ht]
  have h := prod_err Finset.univ (fun i : Fin n => d (a i)*Real.exp (-c)) (fun i => v c (a i))
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith : -c ≤ 0))
    (fun i => by unfold d; split <;> simp [abs_mul, abs_of_nonneg (Real.exp_pos (-c)).le])
    (fun i => by rw [hq2]; exact v_err hc (a i))
  rw [← Finset.sum_mul, sum_d, Finset.card_univ, Fintype.card_fin, hq2] at h
  simpa only [c, show -2 * (Real.pi^2*T) = -(2*Real.pi^2*T) by ring] using h