import OMAStatements.S_mo_119134

open Filter Finset
open scoped BigOperators

namespace OMA.S_mo_119134

noncomputable def mass (k : ℕ) : ℝ := (1 / 2 : ℝ)^k / (k.factorial : ℝ)

lemma mass_pos (k : ℕ) : 0 < mass k := by
  unfold mass
  positivity

lemma mass_succ (k : ℕ) : mass (k+1) * (2 * ((k:ℝ)+1)) = mass k := by
  have h : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [mass, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

lemma mass_sum : HasSum mass (Real.exp (1 / 2)) := by
  change HasSum (fun n : ℕ => (1/2:ℝ)^n / ↑n.factorial) _
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (1/2:ℝ)

lemma diagonal_eq (s k : ℕ) :
    (1 : ℝ) / (2 ^ (2*k+s) * (k.factorial : ℝ) * ((k+s).factorial : ℝ)) = mass k * mass (k+s) := by
  simp only [mass, div_eq_mul_inv, one_mul, mul_inv, inv_pow]
  rw [show 2*k+s = k+(k+s) by omega, pow_add]
  ring

lemma diagonal_summable (s : ℕ) : Summable (fun k => mass k * mass (k+s)) := by
  have hb (k : ℕ) : mass k ≤ 1 := by
    unfold mass
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (by exact_mod_cast Nat.factorial_pos k)
  exact mass_sum.summable.of_nonneg_of_le (fun k => mul_nonneg (mass_pos _).le (mass_pos _).le) (fun k => mul_le_of_le_one_right (mass_pos k).le (hb _))

lemma lv_eq (s : ℕ) : limitValue s = Real.exp (-1) * ∑' k, mass k * mass (k+s) := by
  unfold limitValue
  congr 1
  exact tsum_congr (diagonal_eq s)

lemma lv_pos (s : ℕ) : 0 < limitValue s := by
  rw [lv_eq]
  apply mul_pos (Real.exp_pos _)
  exact (mul_pos (mass_pos 0) (mass_pos (0+s))).trans_le ((diagonal_summable s).le_tsum 0 (fun k _ => mul_nonneg (mass_pos k).le (mass_pos _).le))

lemma lv_half (s : ℕ) : limitValue (s+1) ≤ (1/2) * limitValue s := by
  rw [lv_eq, lv_eq, mul_left_comm (1/2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← tsum_mul_left]
  apply (diagonal_summable (s+1)).tsum_le_tsum _ ((diagonal_summable s).mul_left _)
  intro k
  have hh := mass_succ (k+s)
  rw [show k+(s+1) = k+s+1 by omega]
  have hle : mass (k+s+1) ≤ (1/2) * mass (k+s) := by
    have h : (0:ℝ) ≤ (↑(k+s):ℝ) * mass (k+s+1) := mul_nonneg (by positivity) (mass_pos _).le
    nlinarith only [hh, h]
  nlinarith only [mul_le_mul_of_nonneg_left hle (mass_pos k).le]

lemma diag_rec (s k : ℕ) : mass (k+1) * mass (k+1+s) -
    2*((s:ℝ)+1) * (mass (k+1) * mass (k+1+(s+1))) = mass k * mass (k+(s+2)) := by
  have h1 := mass_succ k
  have h2 := mass_succ (k+1+s)
  rw [show k+1+(s+1) = k+1+s+1 by omega, show k+(s+2) = k+1+s+1 by omega]
  rw [← h1, ← h2]
  push_cast
  ring

lemma lv_rec (s : ℕ) : limitValue (s+2) = limitValue s - 2*((s:ℝ)+1) * limitValue (s+1) := by
  simp only [lv_eq]
  have h := ((diagonal_summable s).sub ((diagonal_summable (s+1)).mul_left (2*((s:ℝ)+1)))).tsum_eq_zero_add
  have h0 : mass 0 * mass (0+s) - 2*((s:ℝ)+1) * (mass 0 * mass (0+(s+1))) = 0 := by
    simp only [zero_add]
    rw [← mass_succ s]
    ring
  rw [h0, zero_add, (diagonal_summable s).tsum_sub ((diagonal_summable (s+1)).mul_left _), tsum_mul_left] at h
  have h' : (∑' k, _) = _ := tsum_congr (L := SummationFilter.unconditional ℕ) (diag_rec s)
  rw [← h', ← h]
  ring

noncomputable def flipTerm (r s m k : ℕ) : ℝ :=
  if (0 < m ∧ r+s ≤ m) ∧ k < m-r-s+1 then
    (Nat.choose (m+r) k : ℝ) / (↑(2*m):ℝ)^k *
    ((Nat.choose (m-r) (k+s) : ℝ) / (↑(2*m):ℝ)^(k+s)) *
    (1 - 1 / (↑(2*m):ℝ)) ^ (2*m - (2*k+s))
  else 0

lemma flip_eq_tsum (r s m : ℕ) : flipProbability r s m = ∑' k, flipTerm r s m k := by
  by_cases h : 0 < m ∧ r+s ≤ m
  · rw [flipProbability, if_pos h, tsum_eq_sum (s := range (m-r-s+1))]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [flipTerm, if_pos ⟨h,hk⟩, show 2*k+s=k+(k+s) by omega, pow_add, div_mul_div_comm]
    · intro k hk
      rw [flipTerm, if_neg (by rw [Finset.mem_range] at hk; exact fun hc => hk hc.2)]
  · simp [flipProbability, flipTerm, h]

lemma double_top : Tendsto (fun m : ℕ => 2*m) atTop atTop := by
  exact (tendsto_id.atTop_mul_const' (by norm_num : 0 < (2:ℕ))).congr (by intro n; simp [mul_comm])

lemma tend_choose (f : ℕ → ℕ) (a : ℝ) (ha : ∀ᶠ m in atTop, (f m : ℝ) = (m : ℝ) + a) (k : ℕ) :
    Tendsto (fun m : ℕ => (Nat.choose (f m) k : ℝ) / (↑(2*m) : ℝ)^k) atTop (nhds (mass k)) := by
  have hi (i : ℕ) : Tendsto (fun m : ℕ => ((f m-i : ℕ) : ℝ) / (↑(2*m) : ℝ)) atTop (nhds (1/2 : ℝ)) := by
    have hz := (tendsto_const_nhds (x := (1/2 : ℝ))).add ((tendsto_const_div_atTop_nhds_zero_nat (a-i)).comp double_top)
    refine (by simpa only [add_zero, Function.comp_apply] using hz : Tendsto (fun m : ℕ => (1/2:ℝ) + (a-i) / (↑(2*m):ℝ)) atTop (nhds (1/2:ℝ))).congr' ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((i:ℝ)-a)
    filter_upwards [ha, eventually_ge_atTop M, eventually_gt_atTop (0:ℕ)] with m hma hmi hm0
    have hle : i ≤ f m := by
      have hh : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast hmi
      exact_mod_cast (show (i:ℝ) ≤ (f m:ℝ) by linarith)
    rw [Nat.cast_sub hle, hma, Nat.cast_mul]
    have hn : (m:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have ht : Tendsto (fun m : ℕ => (∏ i ∈ range k, ((f m-i : ℕ) : ℝ) / (↑(2*m):ℝ)) / (k.factorial:ℝ)) atTop (nhds (mass k)) := by
    simpa [mass] using (tendsto_finsetProd (range k) (fun i _ => hi i)).div_const (k.factorial:ℝ)
  refine ht.congr ?_
  intro m
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hk : (k.factorial:ℝ) ≠ 0 := by positivity
  rw [div_div, mul_comm _ (k.factorial:ℝ), mul_div_mul_left _ _ hk]

lemma choose_bound {n m k : ℕ} (h : n ≤ m) (hm : 0 < m) :
    (n.choose k : ℝ) / (m:ℝ)^k ≤ 1 / (k.factorial:ℝ) := by
  have ht : n.descFactorial k ≤ m^k := by
    rw [Nat.descFactorial_eq_prod_range]
    calc
      _ ≤ ∏ _i ∈ range k, m := Finset.prod_le_prod' (fun i _ => (Nat.sub_le n i).trans h)
      _ = _ := by simp
  rw [Nat.descFactorial_eq_factorial_mul_choose] at ht
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa [mul_comm] using (show (k.factorial:ℝ) * (n.choose k:ℝ) ≤ (m:ℝ)^k by exact_mod_cast ht)

lemma flipTerm_bound (r s m k : ℕ) : |flipTerm r s m k| ≤ 1/(k.factorial:ℝ) := by
  unfold flipTerm
  split
  · rename_i h
    have hm : 0 < 2*m := by omega
    have h₁ := choose_bound (k := k) (show m+r ≤ 2*m by omega) hm
    have h₂ := choose_bound (k := k+s) (show m-r ≤ 2*m by omega) hm
    have hb : 0 ≤ (1 - 1/(↑(2*m):ℝ)) := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ (by positivity)).2 (by norm_cast; omega)
    have ht : (1 - 1/(↑(2*m):ℝ)) ≤ 1 := sub_le_self _ (by positivity)
    have h₂' : (Nat.choose (m-r) (k+s) : ℝ) / (↑(2*m):ℝ)^(k+s) ≤ 1 := h₂.trans ((div_le_iff₀ (by positivity)).2 (by rw [one_mul]; exact_mod_cast Nat.factorial_pos (k+s)))
    rw [abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hb _))]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hb ht)).trans ((mul_le_of_le_one_right (by positivity) h₂').trans h₁)
  · simp

lemma tend_power (c : ℕ) : Tendsto (fun m : ℕ => (1 - 1/(↑(2*m):ℝ)) ^ (2*m-c)) atTop (nhds (Real.exp (-1))) := by
  have hz := (Real.tendsto_one_add_div_pow_exp (-1)).comp double_top
  change Tendsto (fun m : ℕ => (1 + (-1:ℝ)/(↑(2*m):ℝ))^(2*m)) atTop (nhds (Real.exp (-1))) at hz
  have hy := ((tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp double_top)).pow c
  have hy' : Tendsto (fun m : ℕ => (1 - 1/(↑(2*m):ℝ)) ^ c) atTop (nhds 1) := by simpa using hy
  have hh := hz.div hy' (by norm_num : (1:ℝ) ≠ 0)
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (c+1)] with m hm
  have hmn : 0 < 2*m := by omega
  let x : ℝ := 1 - 1/(↑(2*m):ℝ)
  have hb : x ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    exact (div_lt_iff₀ (by positivity)).2 (by norm_cast; omega)
  have hpow : x^(2*m) = x^(2*m-c)*x^c := by
    rw [← pow_add, Nat.sub_add_cancel (show c ≤ 2*m by omega)]
  change (1 + (-1:ℝ)/(↑(2*m):ℝ))^(2*m) / x^c = x^(2*m-c)
  rw [neg_div, ← sub_eq_add_neg]
  change x^(2*m)/x^c = x^(2*m-c)
  rw [hpow, mul_div_cancel_right₀ _ (pow_ne_zero _ hb)]

lemma flipTerm_lim (r s k : ℕ) : Tendsto (fun m => flipTerm r s m k) atTop (nhds (Real.exp (-1) * (mass k * mass (k+s)))) := by
  have h₁ := tend_choose (fun m => m+r) (r:ℝ) (by simp) k
  have h₂ := tend_choose (fun m => m-r) (-(r:ℝ)) (by
    filter_upwards [eventually_ge_atTop r] with m hm
    simp [Nat.cast_sub hm, sub_eq_add_neg]) (k+s)
  refine (mul_comm (mass k * mass (k+s)) (Real.exp (-1)) ▸ (h₁.mul h₂).mul (tend_power (2*k+s))).congr' ?_
  filter_upwards [eventually_ge_atTop (r+s+k+1)] with m hm
  rw [flipTerm, if_pos (by omega)]

lemma conv_of_bound (f : ℕ → ℕ → ℝ) (g b : ℕ → ℝ) (hb : Summable b)
    (hle : ∀ n k, |f n k| ≤ b k) (h : ∀ k, Tendsto (fun n => f n k) atTop (nhds (g k))) :
    Tendsto (fun n => ∑' k, f n k) atTop (nhds (∑' k, g k)) := by
  have hg (k : ℕ) : |g k| ≤ b k := le_of_tendsto ((h k).abs) (Eventually.of_forall (fun n => hle n k))
  have fs n : Summable (f n) := hb.of_norm_bounded (by simpa only [Real.norm_eq_abs] using hle n)
  have gs : Summable g := hb.of_norm_bounded (by simpa only [Real.norm_eq_abs] using hg)
  have hs := hb.hasSum.tendsto_sum_nat
  have he : Tendsto (fun N : ℕ => (∑' k, b k) - ∑ k ∈ range N, b k) atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k, b k)).sub hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he (ε/3) (by positivity)
  have hB : (∑' k, b (k+N)) < ε/3 := by
    have ht := hN N le_rfl
    rw [Real.dist_eq, sub_zero, ← hb.sum_add_tsum_nat_add N, add_sub_cancel_left] at ht
    exact (le_abs_self _).trans_lt ht
  have tail (u : ℕ → ℝ) (hu : Summable u) (hub : ∀ k, |u k| ≤ b k) :
      |(∑' k, u k) - ∑ k ∈ range N, u k| < ε/3 := by
    rw [← hu.sum_add_tsum_nat_add N, add_sub_cancel_left]
    have hsB : Summable (fun k : ℕ => b (k+N)) := (summable_nat_add_iff N).2 hb
    have hsU : Summable (fun k : ℕ => ‖u (k+N)‖) := hsB.of_norm_bounded (fun k => by simpa using hub (k+N))
    calc
      |∑' k, u (k+N)| = ‖∑' k, u (k+N)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k, ‖u (k+N)‖ := norm_tsum_le_tsum_norm hsU
      _ ≤ ∑' k, b (k+N) := hsU.tsum_le_tsum (fun k => by simpa only [Real.norm_eq_abs] using hub (k+N)) hsB
      _ < ε/3 := hB
  have hm := tendsto_finsetSum (range N) (fun k _ => h k)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hm (ε/3) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  let x := (∑' k, f n k) - ∑ k ∈ range N, f n k
  let y := (∑ k ∈ range N, f n k) - ∑ k ∈ range N, g k
  let z := (∑' k, g k) - ∑ k ∈ range N, g k
  have hx : |x| < ε/3 := tail (f n) (fs n) (hle n)
  have hz : |z| < ε/3 := tail g gs hg
  have hy : |y| < ε/3 := hM n hn
  rw [Real.dist_eq, show (∑' k, f n k) - (∑' k, g k) = x+y-z by dsimp [x,y,z]; ring]
  calc
    |x+y-z| ≤ |x+y|+|z| := abs_sub _ _
    _ ≤ |x|+|y|+|z| := add_le_add (abs_add_le x y) le_rfl
    _ < ε := by linarith only [hx,hy,hz]

lemma flip_convergence (r s : ℕ) : Tendsto (flipProbability r s) atTop (nhds (limitValue s)) := by
  have hb : Summable (fun n : ℕ => (1:ℝ) / ↑n.factorial) := by simpa using Real.summable_pow_div_factorial 1
  rw [lv_eq, ← tsum_mul_left]
  exact (conv_of_bound (flipTerm r s) _ _ hb (flipTerm_bound r s) (flipTerm_lim r s)).congr (fun m => (flip_eq_tsum r s m).symm)

-- Partition pairs of indices by the sign of their difference.
def splitPair : (ℕ × ℕ) ≃ (ℕ × ℕ) ⊕ (ℕ × ℕ) where
  toFun p := if p.1 ≤ p.2 then Sum.inl (p.2-p.1,p.1) else Sum.inr (p.1-p.2-1,p.2)
  invFun := Sum.elim (fun p => (p.2,p.2+p.1)) (fun p => (p.2+(p.1+1),p.2))
  left_inv := by
    rintro ⟨a,b⟩
    dsimp
    split <;> simp <;> omega
  right_inv := by
    rintro (⟨a,b⟩|⟨a,b⟩) <;> dsimp <;> split <;> simp_all

set_option maxHeartbeats 2000000 in
lemma split_sum : Summable limitValue ∧ limitValue 0 + 2 * ∑' s, limitValue (s+1) = 1 := by
  let f : ℕ × ℕ → ℝ := fun p => mass p.1 * mass p.2
  let l : ℕ × ℕ → ℝ := fun p => mass p.2 * mass (p.2+p.1)
  let r : ℕ × ℕ → ℝ := fun p => mass (p.2+(p.1+1)) * mass p.2
  have hn : Summable (fun n => ‖mass n‖) := mass_sum.summable.congr (fun n => (Real.norm_of_nonneg (mass_pos n).le).symm)
  have hp : Summable f := summable_mul_of_summable_norm hn hn
  have hpv : ∑' p, f p = Real.exp 1 := by
    rw [hp.tsum_prod]
    simp only [f, tsum_mul_left, tsum_mul_right, mass_sum.tsum_eq, ← Real.exp_add]
    norm_num
  have heq (p : (ℕ × ℕ) ⊕ (ℕ × ℕ)) : f (splitPair.symm p) = Sum.elim l r p := by cases p <;> rfl
  have hg : Summable (Sum.elim l r) := (splitPair.symm.summable_iff.mpr hp).congr heq
  have hl : Summable l := hg.comp_injective Sum.inl_injective
  have hr : Summable r := hg.comp_injective Sum.inr_injective
  have hv : Summable limitValue := (hl.prod.mul_left (Real.exp (-1))).congr (fun s => (lv_eq s).symm)
  refine ⟨hv, ?_⟩
  have he : (∑' p, Sum.elim l r p) = Real.exp 1 := (tsum_congr (fun p => (heq p).symm)).trans ((splitPair.symm.tsum_eq f).trans hpv)
  rw [Summable.tsum_sum hl hr] at he
  change (∑' p, l p) + (∑' p, r p) = _ at he
  rw [hl.tsum_prod, hr.tsum_prod] at he
  simp only [l, r, show ∀ a b : ℕ, mass (b+(a+1))*mass b = mass b*mass (b+(a+1)) from fun a b => mul_comm ..] at he
  have hh : (∑' s, limitValue s) + (∑' s, limitValue (s+1)) = 1 := by
    simp only [lv_eq, tsum_mul_left, ← mul_add, he, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hv.tsum_eq_zero_add] at hh
  linarith only [hh]

def intRec (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n+2 => intRec a b n - 2*((n:ℤ)+1)*intRec a b (n+1)

lemma linear_rep (h : ℕ → ℝ) (hr : ∀ n, h (n+2) = h n - 2*((n:ℝ)+1)*h (n+1)) (s : ℕ) :
    ∃ a b : ℕ → ℤ, a s = 1 ∧ a (s+1) = 0 ∧ b s = 0 ∧ b (s+1) = 1 ∧
      (∀ n, (a n : ℝ)*h s + (b n : ℝ)*h (s+1) = h n) ∧
      (∀ n, a (n+2) = a n - 2*((n:ℤ)+1)*a (n+1)) ∧
      (∀ n, b (n+2) = b n - 2*((n:ℤ)+1)*b (n+1)) := by
  induction s with
  | zero =>
    refine ⟨intRec 1 0, intRec 0 1, rfl, rfl, rfl, rfl, ?_, fun _ => rfl, fun _ => rfl⟩
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [intRec]
    | one => simp [intRec]
    | more n h1 h2 =>
      rw [intRec, intRec, hr n, ← h1, ← h2]
      push_cast
      ring
  | succ s ih =>
    obtain ⟨a,b,ha0,ha1,hb0,hb1,he,ha,hb⟩ := ih
    refine ⟨fun n => 2*((s:ℤ)+1)*a n + b n, a, ?_, ?_, ha1, ?_, ?_, ?_, ha⟩
    · simp [ha1,hb1]
    · change _ * a (s+2) + b (s+2) = 0
      rw [ha, hb, ha0, ha1, hb0, hb1]
      ring
    · simpa [ha0,ha1] using ha s
    · intro n
      rw [hr s, ← he n]
      push_cast
      ring
    · intro n
      dsimp only
      rw [ha, hb]
      ring

lemma abs_add_signed {x y : ℝ} (h : 0 ≤ x*y) : |x+y| = |x|+|y| := by
  rcases mul_nonneg_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy)]
    ring

lemma coeff_growth (b : ℕ → ℤ) (s : ℕ) (hb0 : b s = 0)
    (hb : ∀ n, b (n+2) = b n - 2*((n:ℤ)+1)*b (n+1)) :
    ∀ k, |(b (s+k+2) : ℝ)| = |(b (s+k) : ℝ)| + 2*((s:ℝ)+(k:ℝ)+1)*|(b (s+k+1) : ℝ)| := by
  have hrec (n : ℕ) : (b (n+2) : ℝ) = (b n : ℝ) - 2*((n:ℝ)+1)*(b (n+1):ℝ) := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] using congrArg (fun z : ℤ => (z:ℝ)) (hb n)
  have hsign (k : ℕ) : (b (s+k) : ℝ) * (b (s+k+1) : ℝ) ≤ 0 := by
    induction k with
    | zero => simp [hb0]
    | succ k ih =>
      change (b (s+k+1):ℝ)*(b (s+k+2):ℝ) ≤ 0
      rw [hrec (s+k)]
      have hsq : 0 ≤ 2*(((s+k:ℕ):ℝ)+1) := by positivity
      nlinarith only [ih, mul_nonneg hsq (sq_nonneg (b (s+k+1):ℝ))]
  intro k
  rw [hrec (s+k), sub_eq_add_neg, abs_add_signed, abs_neg, abs_mul, Nat.cast_add, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*((s:ℝ)+(k:ℝ)+1))]
  have hh := mul_nonneg (by positivity : (0:ℝ) ≤ 2*(((s+k:ℕ):ℝ)+1)) (neg_nonneg.mpr (hsign k))
  nlinarith only [hh]

lemma coeff_estimates (h : ℕ → ℝ) (hp : ∀ n, 0 < h n)
    (hr : ∀ n, h (n+2) = h n - 2*((n:ℝ)+1)*h (n+1))
    (b : ℕ → ℤ) (s : ℕ) (hb0 : b s = 0) (hb1 : b (s+1) = 1)
    (hc : ∀ k, |(b (s+k+2) : ℝ)| = |(b (s+k) : ℝ)| + 2*((s:ℝ)+(k:ℝ)+1)*|(b (s+k+1) : ℝ)|) :
    ∀ k, let c := fun j => |(b (s+j) : ℝ)|
      1 ≤ c (k+1) ∧ (∑ j ∈ range (k+2), c j) ≤ 2*c (k+1) ∧
      (2*((s:ℝ)+(k:ℝ)+2)) * c (k+2) * h (s+k+2) ≤ h s := by
  let c (j : ℕ) := |(b (s+j) : ℝ)|
  have c0 : c 0 = 0 := by simp [c,hb0]
  have c1 : c 1 = 1 := by simp [c,hb1]
  have cp (k : ℕ) : 0 ≤ c k := abs_nonneg _
  change ∀ j, c (j+2) = c j + 2*((s:ℝ)+(j:ℝ)+1)*c (j+1) at hc
  have cg (k : ℕ) : 2*c (k+1) ≤ c (k+2) := by
    have hh : 0 ≤ ((s:ℝ)+(k:ℝ))*c (k+1) := mul_nonneg (by positivity) (cp _)
    nlinarith only [hc k, cp k, hh]
  have hge (k : ℕ) : 1 ≤ c (k+1) ∧ (∑ j ∈ range (k+2), c j) ≤ 2*c (k+1) := by
    induction k with
    | zero => simp [sum_range_succ, c0, c1]
    | succ k ih =>
      rw [show k+1+2 = k+2+1 by omega, sum_range_succ]
      constructor <;> (have := cg k; linarith only [this, ih.1, ih.2])
  have hinv (k : ℕ) : c (k+1) * h (s+k) + c k * h (s+k+1) = h s := by
    induction k with
    | zero => simp [c0,c1]
    | succ k ih =>
      change c (k+2) * h (s+k+1) + c (k+1) * h (s+k+2) = h s
      rw [hc k, hr (s+k), ← ih, Nat.cast_add]
      ring
  intro k
  refine ⟨(hge k).1, (hge k).2, ?_⟩
  have hh := hinv (k+1)
  change c (k+2) * h (s+k+1) + c (k+1) * h (s+k+2) = h s at hh
  have hr' : h (s+k+3) = h (s+k+1) - 2*((s:ℝ)+(k:ℝ)+2)*h (s+k+2) := by
    have e := hr (s+k+1)
    push_cast at e
    convert e using 1; ring
  have h₁ := mul_nonneg (cp (k+1)) (hp (s+k+2)).le
  have h₂ := mul_nonneg (cp (k+2)) (hp (s+k+3)).le
  have h₃ := congrArg (fun x => c (k+2)*x) hr'
  change 2*((s:ℝ)+(k:ℝ)+2) * c (k+2) * h (s+k+2) ≤ h s
  nlinarith only [hh, h₃, h₁, h₂]

lemma big_weight (b : ℕ → ℤ) (s k : ℕ)
    (hc : |(b (s+k+2) : ℝ)| = |(b (s+k) : ℝ)| + 2*((s:ℝ)+(k:ℝ)+1)*|(b (s+k+1) : ℝ)|)
    (h₁ : 1 ≤ |(b (s+k+1):ℝ)|)
    (h₂ : ∑ j ∈ range (k+2), |(b (s+j):ℝ)| ≤ 2*|(b (s+k+1):ℝ)|)
    (hk : 4 + 2*(∑ i ∈ range s, |(b i:ℝ)|) + |(b 0:ℝ)| ≤ (k:ℝ)) :
    let N := s+k+2
    let B : ℤ := 2*(∑ i ∈ range (N+1), b i) - b 0
    |(B:ℝ)-2*(b N:ℝ)| ≤ |(b N:ℝ)| := by
  intro N B
  have hsum : (∑ i ∈ range N, |(b i:ℝ)|) = (∑ i ∈ range s, |(b i:ℝ)|) + (∑ j ∈ range (k+2), |(b (s+j):ℝ)|) := by
    exact Finset.sum_range_add (fun i => |(b i:ℝ)|) s (k+2)
  have hN : 4*|(b (s+k+1):ℝ)| + (k:ℝ) ≤ |(b N:ℝ)| := by
    change _ ≤ |(b (s+k+2):ℝ)|
    have hk0 : 4 ≤ (k:ℝ) := by
      have hh : 0 ≤ ∑ i ∈ range s, |(b i:ℝ)| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      linarith only [hk, hh, abs_nonneg (b 0:ℝ)]
    have hka : (k:ℝ)+4 ≤ 2*((s:ℝ)+(k:ℝ)+1) := by linarith only [hk0, show (0:ℝ) ≤ s by positivity]
    have hm := mul_le_mul_of_nonneg_right hka (abs_nonneg (b (s+k+1):ℝ))
    have hn := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ k by positivity)
    nlinarith only [hc, hm, hn, abs_nonneg (b (s+k):ℝ)]
  dsimp only [B]
  push_cast
  rw [Finset.sum_range_succ]
  rw [show 2*((∑ i ∈ range N, (b i:ℝ))+(b N:ℝ))-(b 0:ℝ)-2*(b N:ℝ) = 2*(∑ i ∈ range N, (b i:ℝ))-(b 0:ℝ) by ring]
  calc
    _ ≤ |2*(∑ i ∈ range N, (b i:ℝ))| + |(b 0:ℝ)| := abs_sub _ _
    _ ≤ 2*(∑ i ∈ range N, |(b i:ℝ)|) + |(b 0:ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)) le_rfl
    _ ≤ _ := by rw [hsum]; linarith only [h₂, hN, hk]

lemma tail_bound (h : ℕ → ℝ) (hs : Summable h) (hp : ∀ n, 0 < h n)
    (hh : ∀ n, h (n+1) ≤ (1/2)*h n) (N : ℕ) :
    0 < (∑' j, h (j+(N+1))) ∧ (∑' j, h (j+(N+1))) ≤ h N := by
  have ht : Summable (fun j => h (j+(N+1))) := (summable_nat_add_iff (N+1)).mpr hs
  refine ⟨(hp (0+(N+1))).trans_le (ht.le_tsum 0 (fun j _ => (hp _).le)), ?_⟩
  have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)
  have hd (j : ℕ) : h (j+(N+1)) ≤ (h N / 2) * (1/2:ℝ)^j := by
    induction j with
    | zero => simpa using (show h (N+1) ≤ h N / 2 by linarith only [hh N])
    | succ j ih =>
      rw [show j+1+(N+1) = j+(N+1)+1 by omega, pow_succ]
      nlinarith only [hh (j+(N+1)), ih]
  refine (ht.tsum_le_tsum hd (hg.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

lemma weighted_rep (a b : ℕ → ℤ) (x y : ℝ) (h : ℕ → ℝ)
    (he : ∀ i, (a i : ℝ)*x + (b i : ℝ)*y = h i) (N : ℕ) :
    ((2*∑ i ∈ range (N+1), a i) - a 0 : ℤ) * x +
      ((2*∑ i ∈ range (N+1), b i) - b 0 : ℤ) * y = 2*(∑ i ∈ range (N+1), h i) - h 0 := by
  have hs : ∑ i ∈ range (N+1), h i = (∑ i ∈ range (N+1), (a i:ℝ))*x + (∑ i ∈ range (N+1), (b i:ℝ))*y := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (he i).symm)
  push_cast
  rw [hs, ← he 0]
  ring

lemma stable_sign (B z : ℝ) (he : |B-2*z| ≤ |z|) : 0 ≤ B*z ∧ |B| ≤ 3*|z| := by
  refine ⟨?_, ?_⟩
  · by_cases hz : 0 ≤ z
    · have hB : 0 ≤ B := by have := (abs_le.mp he).1; rw [abs_of_nonneg hz] at this; linarith
      exact mul_nonneg hB hz
    · have hz' := le_of_not_ge hz
      have hB : B ≤ 0 := by have := (abs_le.mp he).2; rw [abs_of_nonpos hz'] at this; linarith
      exact mul_nonneg_of_nonpos_of_nonpos hB hz'
  · calc
      |B| = |(B-2*z)+2*z| := by congr 1; ring
      _ ≤ |B-2*z|+|2*z| := abs_add_le ..
      _ ≤ 3*|z| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith only [he]

-- Eliminate the coefficient of h (s+1) using h N and the weighted partial sum.
-- The resulting linear form in 1 and h s is nonzero and tends to zero in size.
set_option maxHeartbeats 2000000 in
lemma irrational_from_estimates (h : ℕ → ℝ) (hs : Summable h) (hp : ∀ n, 0 < h n)
    (hh : ∀ n, h (n+1) ≤ (1/2)*h n) (ht : h 0 + 2 * ∑' j, h (j+1) = 1)
    (s : ℕ) (a b : ℕ → ℤ) (he : ∀ n, (a n : ℝ)*h s + (b n : ℝ)*h (s+1) = h n)
    (bounds : ∀ k : ℕ, let N := s+k+2
      let B : ℤ := 2*(∑ i ∈ range (N+1), b i) - b 0
      4 + 2*(∑ i ∈ range s, |(b i:ℝ)|) + |(b 0:ℝ)| ≤ (k:ℝ) →
      0 < |(b N:ℝ)| ∧ |(B:ℝ)-2*(b N:ℝ)| ≤ |(b N:ℝ)| ∧ 2*(N:ℝ)*|(b N:ℝ)| * h N ≤ h s) :
    Irrational (h s) := by
  rintro ⟨q, hq⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (4 + 2*(∑ i ∈ range s, |(b i:ℝ)|) + |(b 0:ℝ)|) (5*(q.den:ℝ)*h s))
  let N := s+k+2
  let A : ℤ := 2*(∑ i ∈ range (N+1), a i) - a 0
  let B : ℤ := 2*(∑ i ∈ range (N+1), b i) - b 0
  let R : ℝ := 2*(∑' j, h (j+(N+1)))
  obtain ⟨hbpos, hb, hbound⟩ := bounds k ((le_max_left _ _).trans hk.le)
  change 0 < |(b N:ℝ)| at hbpos
  change |(B:ℝ)-2*(b N:ℝ)| ≤ |(b N:ℝ)| at hb
  change 2*(N:ℝ)*|(b N:ℝ)| * h N ≤ h s at hbound
  have hRpos : 0 < R := mul_pos (by norm_num) (tail_bound h hs hp hh N).1
  have hRle : R ≤ 2*h N := mul_le_mul_of_nonneg_left (tail_bound h hs hp hh N).2 (by norm_num)
  have hS : (A:ℝ)*h s + (B:ℝ)*h (s+1) = 1-R := by
    have h0 := hs.tsum_eq_zero_add
    have hN := hs.sum_add_tsum_nat_add (N+1)
    have hW := weighted_rep a b (h s) (h (s+1)) h he N
    change (A:ℝ)*h s + (B:ℝ)*h (s+1) = _ at hW
    dsimp only [R]
    linarith only [h0, hN, ht, hW]
  obtain ⟨hsg, hBs⟩ := stable_sign (B:ℝ) (b N:ℝ) hb
  let L : ℝ := (b N:ℝ)*R + (B:ℝ)*h N
  have hLa : |L| = |(b N:ℝ)| * R + |(B:ℝ)| * h N := by
    have hprod : 0 ≤ ((b N:ℝ)*R)*((B:ℝ)*h N) := by
      have he' := mul_nonneg hsg (mul_nonneg hRpos.le (hp N).le)
      nlinarith only [he']
    change |(b N:ℝ)*R + (B:ℝ)*h N| = _
    rw [abs_add_signed hprod, abs_mul (b N:ℝ) R, abs_mul (B:ℝ) (h N), abs_of_nonneg hRpos.le, abs_of_nonneg (hp N).le]
  have hLp : 0 < |L| := by
    rw [hLa]
    exact add_pos_of_pos_of_nonneg (mul_pos hbpos hRpos) (mul_nonneg (abs_nonneg _) (hp N).le)
  have hLu : |L| ≤ 5*|(b N:ℝ)| * h N := by
    rw [hLa]
    nlinarith only [mul_le_mul_of_nonneg_left hRle hbpos.le, mul_le_mul_of_nonneg_right hBs (hp N).le]
  have hden : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have hN : (k:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show k ≤ N by dsimp [N]; omega)
  have hN0 : 0 < N := by dsimp [N]; omega
  have hlt : (q.den:ℝ)*|L| < 1 := by
    have hNpos : 0 < 2*(N:ℝ) := by positivity
    apply (mul_lt_mul_iff_of_pos_left hNpos).mp
    have h1 := mul_le_mul_of_nonneg_left hLu (mul_nonneg hNpos.le hden.le)
    have h2 := mul_le_mul_of_nonneg_left hbound (show (0:ℝ) ≤ 5*(q.den:ℝ) by positivity)
    have h3 := lt_of_le_of_lt (le_max_right _ _) hk
    nlinarith only [h1, h2, h3, hN, hNpos]
  let Z : ℤ := (q.den:ℤ)*b N + (B*a N - b N*A)*q.num
  have hrat : (q.den:ℝ)*h s = (q.num:ℝ) := by
    rw [← hq, Rat.cast_def]
    field_simp
  have hL : L = (b N:ℝ) + ((B:ℝ)*(a N:ℝ) - (b N:ℝ)*(A:ℝ))*h s := by
    dsimp only [L]
    have h1 := congrArg (fun x => (b N:ℝ)*x) hS
    have h2 := congrArg (fun x => (B:ℝ)*x) (he N)
    nlinarith only [h1,h2]
  have hZ : (Z:ℝ) = (q.den:ℝ)*L := by
    dsimp only [Z]
    push_cast
    rw [hL, mul_add, ← hrat]
    ring
  have hz : |(Z:ℝ)| = (q.den:ℝ)*|L| := by rw [hZ, abs_mul, abs_of_nonneg hden.le]
  have hposZ : 0 < |Z| := by exact_mod_cast (show (0:ℝ) < |(Z:ℝ)| by rw [hz]; positivity)
  have hgeZ : (1:ℤ) ≤ |Z| := by omega
  have hgeZR : (1:ℝ) ≤ |(Z:ℝ)| := by exact_mod_cast hgeZ
  linarith only [hgeZR, hz, hlt]

lemma flip_irrational (s : ℕ) : Irrational (limitValue s) := by
  obtain ⟨a,b,_,_,hb0,hb1,he,_,hb⟩ := linear_rep limitValue lv_rec s
  apply irrational_from_estimates limitValue split_sum.1 lv_pos lv_half split_sum.2 s a b he
  intro k N B hk
  have hc := coeff_growth b s hb0 hb
  obtain ⟨h₁,h₂,h₃⟩ := coeff_estimates limitValue lv_pos lv_rec b s hb0 hb1 hc k
  change 1 ≤ |(b (s+k+1):ℝ)| at h₁
  have hpos : 0 < |(b N:ℝ)| := by
    change 0 < |(b (s+k+2):ℝ)|
    have hh := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 2*((s:ℝ)+(k:ℝ)+1) by positivity)
    nlinarith only [hh, hc k, abs_nonneg (b (s+k):ℝ), show (0:ℝ) ≤ s by positivity, show (0:ℝ) ≤ k by positivity]
  refine ⟨hpos, big_weight b s k (hc k) h₁ h₂ hk, ?_⟩
  simpa only [N, Nat.cast_add, Nat.cast_ofNat, add_assoc] using h₃

end OMA.S_mo_119134

theorem OMA.solution : type_of% @OMA.S_mo_119134.main := by
  intro r s
  exact ⟨OMA.S_mo_119134.flip_convergence r s, OMA.S_mo_119134.flip_irrational s⟩
