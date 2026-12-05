import OMAStatements.S_mo_223060

open Finset intervalIntegral
open scoped BigOperators
namespace OMA.LCM

noncomputable def area (s : ℝ) : ℝ := 1 - s * (1 - Real.log s)
noncomputable def grid (x q : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (((Icc 1 ⌊x⌋₊).product (Icc 1 ⌊x⌋₊)).filter fun p => q < (p.1 : ℝ) * p.2)
noncomputable def row (x s y : ℝ) : ℝ := if y ≤ s*x then 0 else x - s*x^2/y

lemma row_bounds {x s y : ℝ} (hx : 0 < x) (hs : 0 < s) : 0 ≤ row x s y ∧ row x s y ≤ x := by
  by_cases hy : y ≤ s*x
  · simp [row, hy, hx.le]
  have hy' : 0 < y := (mul_pos hs hx).trans (lt_of_not_ge hy)
  rw [row, if_neg hy]
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ hy').2
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hy) hx.le]
  · exact sub_le_self _ (by positivity)

lemma row_mono {x s : ℝ} (hx : 0 < x) (hs : 0 < s) : Monotone (row x s) := by
  intro a b hab
  by_cases ha : a ≤ s*x
  · rw [row, if_pos ha]
    exact (row_bounds hx hs).1
  have hb : ¬ b ≤ s*x := fun h => ha (hab.trans h)
  have hap : 0 < a := (mul_pos hs hx).trans (lt_of_not_ge ha)
  simp only [row, if_neg ha, if_neg hb]
  gcongr

lemma row_int {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (hs' : s ≤ 1) :
    (∫ y in 0..x, row x s y) = x^2 * area s := by
  have ha : 0 < s*x := mul_pos hs hx
  have hb : s*x ≤ x := by nlinarith
  have hi (a b : ℝ) : IntervalIntegrable (row x s) MeasureTheory.volume a b := (row_mono hx hs).intervalIntegrable
  rw [← integral_add_adjacent_intervals (hi 0 (s*x)) (hi (s*x) x)]
  have h0 : (∫ y in 0..s*x, row x s y) = 0 := by
    calc
      _ = ∫ _ in 0..s*x, (0:ℝ) := by
        apply integral_congr
        intro y hy
        rw [Set.uIcc_of_le ha.le] at hy
        simp [row, hy.2]
      _ = _ := intervalIntegral.integral_zero
  rw [h0, zero_add]
  calc
    (∫ y in s*x..x, row x s y) = ∫ y in s*x..x, x - (s*x^2)*y⁻¹ := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le hb] at hy
      rcases eq_or_lt_of_le hy.1 with he | he
      · rw [← he, row, if_pos le_rfl]
        field_simp; ring
      · rw [row, if_neg (not_le.mpr he), div_eq_mul_inv]
    _ = _ := by
      have hi' : IntervalIntegrable (fun y : ℝ => y⁻¹) MeasureTheory.volume (s*x) x := by
        apply intervalIntegrable_inv
        · intro y hy
          rw [Set.uIcc_of_le hb] at hy
          exact (ha.trans_le hy.1).ne'
        · exact continuous_id.continuousOn
      rw [integral_sub intervalIntegrable_const (hi'.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_inv_of_pos ha hx]
      simp only [smul_eq_mul, area]
      rw [show x/(s*x) = s⁻¹ by field_simp, Real.log_inv]
      ring

lemma grid_rows (x q : ℝ) (hq : 0 ≤ q) :
    ((grid x q).card : ℝ) = ∑ i ∈ Icc 1 ⌊x⌋₊,
      ((⌊x⌋₊ - min ⌊x⌋₊ ⌊q/(i:ℝ)⌋₊ : ℕ) : ℝ) := by
  classical
  have hf := Finset.sum_fiberwise_of_maps_to (s := grid x q) (t := Icc 1 ⌊x⌋₊)
    (g := Prod.fst) (fun p hp => ((mem_product.mp (mem_filter.mp hp).1).1)) (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hf
  rw [← hf]
  apply sum_congr rfl
  intro i hi
  congr 1
  have hip : (0 : ℝ) < i := by exact_mod_cast (mem_Icc.mp hi).1
  rw [← Nat.card_Ioc]
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨hp, hpi⟩ := mem_filter.mp hp
    obtain ⟨hp, hh⟩ := mem_filter.mp hp
    have hm := mem_Icc.mp (mem_product.mp hp).2
    change p.1 = i at hpi
    rw [hpi] at hh
    have hlt := (div_lt_iff₀ hip).2 (by rwa [mul_comm])
    exact mem_Ioc.mpr ⟨(min_le_right ..).trans_lt ((Nat.floor_lt (by positivity)).2 hlt), hm.2⟩
  · intro p hp r hr h
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) h
  · intro j hj
    have hm := mem_Ioc.mp hj
    have ht : ⌊q/(i:ℝ)⌋₊ < j := by omega
    have hr := (Nat.floor_lt (by positivity : 0 ≤ q/(i:ℝ))).1 ht
    refine ⟨(i,j), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_Icc.mpr ⟨by omega, hm.2⟩⟩, ?_⟩, rfl⟩, rfl⟩
    dsimp
    rw [mul_comm]
    exact (div_lt_iff₀ hip).1 hr

lemma row_err (x s : ℝ) (hx : 1 ≤ x) (hs : 0 < s) {i : ℕ} (hi : i ∈ Icc 1 ⌊x⌋₊) :
    |((⌊x⌋₊ - min ⌊x⌋₊ ⌊(s*x^2)/(i:ℝ)⌋₊ : ℕ) : ℝ) - row x s i| ≤ 1 := by
  have xp : 0 < x := by linarith
  have ip : (0:ℝ) < i := by exact_mod_cast (mem_Icc.mp hi).1
  have hq : 0 ≤ s*x^2/(i:ℝ) := by positivity
  by_cases h : (i:ℝ) ≤ s*x
  · have h' : x ≤ s*x^2/(i:ℝ) := (le_div_iff₀ ip).2 (by nlinarith [mul_le_mul_of_nonneg_left h xp.le])
    simp [row, h, min_eq_left (Nat.floor_le_floor h')]
  · have h' : s*x^2/(i:ℝ) ≤ x := (div_le_iff₀ ip).2 (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) xp.le])
    rw [row, if_neg h, min_eq_right (Nat.floor_le_floor h'), Nat.cast_sub (Nat.floor_le_floor h')]
    have a := Nat.floor_le xp.le
    have b := Nat.lt_floor_add_one x
    have c := Nat.floor_le hq
    have d := Nat.lt_floor_add_one (s*x^2/(i:ℝ))
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_sum_sub {ι : Type} (I : Finset ι) (f g b : ι → ℝ)
    (h : ∀ i ∈ I, |f i - g i| ≤ b i) :
    |(∑ i ∈ I, f i) - ∑ i ∈ I, g i| ≤ ∑ i ∈ I, b i := by
  rw [← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum h)

lemma sum_icc_succ (f : ℕ → ℝ) (m : ℕ) : (∑ i ∈ Icc 1 m, f i) = ∑ i ∈ range m, f (i+1) := by
  apply sum_bij (fun i _ => i-1)
  · intro i hi; simp only [mem_Icc] at hi; simp only [mem_range]; omega
  · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
  · intro i hi; simp only [mem_range] at hi; exact ⟨i+1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; simp only [mem_Icc] at hi; congr 1; omega

lemma row_quad (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x) (hm : Monotone f)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ x) :
    |(∑ i ∈ Icc 1 ⌊x⌋₊, f i) - ∫ y in 0..x, f y| ≤ 2*x := by
  let m := ⌊x⌋₊
  have hi (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b := hm.intervalIntegrable
  have hmlo : (m:ℝ) ≤ x := Nat.floor_le hx
  have hmhi : x < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  have hleft : (∑ i ∈ range m, f i) ≤ ∫ y in 0..(m:ℝ), f y := by
    simpa using (hm.monotoneOn (s := Set.Icc (0:ℝ) (0 + m))).sum_le_integral
  have hright : (∫ y in 0..(m:ℝ), f y) ≤ ∑ i ∈ range m, f ((i+1:ℕ):ℝ) := by
    simpa using (hm.monotoneOn (s := Set.Icc (0:ℝ) (0 + m))).integral_le_sum
  have hind : (∑ i ∈ range m, f ((i+1:ℕ):ℝ)) + f 0 = (∑ i ∈ range m, f i) + f m := by
    simpa only [Nat.cast_zero, sum_range_succ] using (Finset.sum_range_succ' (fun i : ℕ => f i) m).symm
  have hadd := integral_add_adjacent_intervals (hi 0 (m:ℝ)) (hi (m:ℝ) x)
  have htail : (∫ y in (m:ℝ)..x, f y) ≤ x := by
    calc
      _ ≤ ∫ _ in (m:ℝ)..x, x := intervalIntegral.integral_mono hmlo (hi _ _) intervalIntegrable_const (fun y => (hf y).2)
      _ = (x - (m:ℝ))*x := by simp
      _ ≤ x := by nlinarith [mul_le_mul_of_nonneg_right (show x-(m:ℝ) ≤ 1 by linarith) hx]
  have htail' : 0 ≤ ∫ y in (m:ℝ)..x, f y := intervalIntegral.integral_nonneg hmlo (fun y _ => (hf y).1)
  rw [sum_icc_succ]
  change |(∑ i ∈ range m, f ((i+1:ℕ):ℝ)) - ∫ y in 0..x, f y| ≤ 2*x
  exact abs_le.mpr ⟨by linarith, by linarith [(hf 0).1,(hf m).2]⟩

lemma grid_est (x s : ℝ) (hx : 1 ≤ x) (hs : 0 < s) (hs' : s ≤ 1) :
    |((grid x (s*x^2)).card : ℝ) - x^2 * area s| ≤ 3*x := by
  have xp : 0 < x := by linarith
  have hq := row_quad (row x s) x xp.le (row_mono xp hs) (fun _ => row_bounds xp hs)
  rw [row_int xp hs hs'] at hq
  have hr : |((grid x (s*x^2)).card : ℝ) - ∑ i ∈ Icc 1 ⌊x⌋₊, row x s i| ≤ x := by
    rw [grid_rows _ _ (by positivity)]
    apply (abs_sum_sub _ _ _ (fun _ => 1) (fun _ hi => row_err x s hx hs hi)).trans
    simpa using Nat.floor_le xp.le
  exact (abs_sub_le _ _ _).trans (by linarith [add_le_add hr hq])

noncomputable def cop (x q : ℝ) : Finset (ℕ × ℕ) := (grid x q).filter fun p => p.1.Coprime p.2
noncomputable def mu (d : ℕ) : ℝ := ArithmeticFunction.moebius d
noncomputable def coeff (d : ℕ) : ℝ := mu d / (d : ℝ)^2

def scale (d : ℕ) (p : ℕ × ℕ) := (d*p.1,d*p.2)
def gc (p : ℕ × ℕ) := p.1.gcd p.2

lemma scale_inj {d : ℕ} (hd : 0 < d) : Function.Injective (scale d) := by
  intro a b h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.fst h))
    (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.snd h))

lemma scale_exists {d : ℕ} {p : ℕ × ℕ} (h : d ∣ gc p) : ∃ r, scale d r = p := by
  obtain ⟨a,ha⟩ := (Nat.dvd_gcd_iff.mp h).1
  obtain ⟨b,hb⟩ := (Nat.dvd_gcd_iff.mp h).2
  exact ⟨(a,b), Prod.ext ha.symm hb.symm⟩

lemma scale_gc (d : ℕ) (p : ℕ × ℕ) : gc (scale d p) = d * gc p := Nat.gcd_mul_left ..

lemma grid_mem {x q : ℝ} {p : ℕ × ℕ} (hx : 0 ≤ x) : p ∈ grid x q ↔
    0 < p.1 ∧ (p.1 : ℝ) ≤ x ∧ 0 < p.2 ∧ (p.2 : ℝ) ≤ x ∧ q < (p.1 : ℝ) * p.2 := by
  simp only [grid, mem_filter, product_eq_sprod, mem_product, mem_Icc, Nat.le_floor_iff hx]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hc,hd⟩,hh⟩; exact ⟨ha,hb,hc,hd,hh⟩
  · rintro ⟨ha,hb,hc,hd,hh⟩; exact ⟨⟨⟨ha,hb⟩,hc,hd⟩,hh⟩

lemma prod_pos_nat (d b : ℕ) (hd : 0 < d) : 0 < d*b ↔ 0 < b := by
  constructor
  · intro hh
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hh
  · exact Nat.mul_pos hd

lemma scale_grid {x q : ℝ} {d : ℕ} (hx : 0 ≤ x) (hd : 0 < d) (p : ℕ × ℕ) :
    scale d p ∈ grid x q ↔ p ∈ grid (x/d) (q/(d:ℝ)^2) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [grid_mem hx, grid_mem (by positivity)]
  simp only [scale, prod_pos_nat d _ hd, Nat.cast_mul, le_div_iff₀ hp, div_lt_iff₀ (sq_pos_of_pos hp)]
  rw [mul_comm (p.1:ℝ) d, mul_comm (p.2:ℝ) d, show (d:ℝ)*p.1*(d*p.2) = (p.1:ℝ)*p.2*(d:ℝ)^2 by ring]

lemma mu_sum (g : ℕ) : (∑ d ∈ g.divisors, mu d) = if g = 1 then 1 else 0 := by
  have hh := congrArg (fun f : ArithmeticFunction ℝ => f g)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  change ((↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ↑ArithmeticFunction.zeta) g = _ at hh
  rw [ArithmeticFunction.coe_mul_zeta_apply] at hh
  simpa [mu, ArithmeticFunction.one_apply] using hh

lemma mob_count (x q : ℝ) (hx : 0 ≤ x) :
    ((cop x q).card : ℝ) = ∑ d ∈ Icc 1 ⌊x⌋₊,
      mu d * ((grid (x/d) (q/(d:ℝ)^2)).card : ℝ) := by
  classical
  calc
    _ = ∑ p ∈ grid x q, if gc p = 1 then (1:ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    _ = ∑ p ∈ grid x q, ∑ d ∈ Icc 1 ⌊x⌋₊, if d ∣ gc p then mu d else 0 := by
      apply sum_congr rfl
      intro p hp
      have ha := (grid_mem hx).1 hp
      have hg : 0 < gc p := Nat.gcd_pos_of_pos_left _ ha.1
      rw [← mu_sum, ← sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hd, _⟩
        have hle := (Nat.le_of_dvd hg hd).trans (Nat.gcd_le_left _ ha.1)
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hg, (Nat.le_floor_iff hx).2 ((Nat.cast_le.mpr hle).trans ha.2.1)⟩, hd⟩
      · intro hd; exact ⟨hd.2, hg.ne'⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have hdp := (mem_Icc.mp hd).1
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      symm
      apply card_bij (fun p _ => scale d p)
      · intro p hp
        exact mem_filter.mpr ⟨(scale_grid hx hdp p).2 hp, by rw [scale_gc]; exact dvd_mul_right ..⟩
      · intro p hp r hr hh
        exact scale_inj hdp hh
      · intro p hp
        obtain ⟨hp,hdv⟩ := mem_filter.mp hp
        obtain ⟨r, rfl⟩ := scale_exists hdv
        exact ⟨r, (scale_grid hx hdp r).1 hp, rfl⟩

noncomputable def raw (n : ℕ) (q : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (((Icc 1 n).product (Icc 1 n)).filter fun p => q < (p.1.lcm p.2 : ℝ))

noncomputable def inds (t : ℝ) : Finset ℕ := by
  classical
  exact (Icc 1 ⌊1/t⌋₊).filter (fun j : ℕ => (j : ℝ) < 1/t)

lemma raw_mem {n : ℕ} {q : ℝ} {p : ℕ × ℕ} : p ∈ raw n q ↔
    0 < p.1 ∧ p.1 ≤ n ∧ 0 < p.2 ∧ p.2 ≤ n ∧ q < (p.1.lcm p.2 : ℝ) := by
  simp only [raw, mem_filter, product_eq_sprod, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hc,hd⟩,hh⟩; exact ⟨ha,hb,hc,hd,hh⟩
  · rintro ⟨ha,hb,hc,hd,hh⟩; exact ⟨⟨⟨ha,hb⟩,hc,hd⟩,hh⟩

lemma scale_raw {n d : ℕ} {q : ℝ} (hd : 0 < d) (p : ℕ × ℕ) :
    scale d p ∈ (raw n q).filter (fun p => gc p = d) ↔ p ∈ cop ((n:ℝ)/d) (q/d) := by
  classical
  have hr : (0:ℝ) < d := by exact_mod_cast hd
  rw [mem_filter, raw_mem, cop, mem_filter, grid_mem (by positivity), scale_gc]
  have hgc : d * gc p = d ↔ p.1.Coprime p.2 := by
    change d * gc p = d ↔ gc p = 1
    constructor
    · intro h; apply Nat.eq_of_mul_eq_mul_left hd; simpa using h
    · intro h; simp [h]
  rw [hgc]
  simp only [scale, prod_pos_nat d _ hd, le_div_iff₀ hr, div_lt_iff₀ hr, Nat.lcm_mul_left, Nat.cast_mul]
  constructor <;> rintro ⟨⟨ha,hb,hc,he,hh⟩,hcop⟩ <;> refine ⟨⟨ha,?_,hc,?_,?_⟩,hcop⟩
  · rw [mul_comm]; exact_mod_cast hb
  · rw [mul_comm]; exact_mod_cast he
  · rw [hcop.lcm_eq_mul] at hh
    push_cast at hh
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
  · rw [mul_comm] at hb; exact_mod_cast hb
  · rw [mul_comm] at he; exact_mod_cast he
  · rw [hcop.lcm_eq_mul]
    push_cast
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

lemma gcd_count (n : ℕ) (t : ℝ) (ht : 0 < t) (hn : 0 < n) :
    ((raw n (t*(n:ℝ)^2)).card : ℝ) =
      ∑ j ∈ inds t, ((cop ((n : ℝ)/j) (t*(n : ℝ)^2/j)).card : ℝ) := by
  classical
  have hg (p : ℕ × ℕ) (hp : p ∈ raw n (t*(n:ℝ)^2)) : gc p ∈ inds t := by
    obtain ⟨ha, hb, hc, hd, he⟩ := raw_mem.mp hp
    have hpos : 0 < gc p := Nat.gcd_pos_of_pos_left _ ha
    have hh : (p.1.lcm p.2 : ℝ) * (gc p : ℝ) = (p.1 : ℝ) * p.2 := by
      unfold gc
      exact_mod_cast Nat.lcm_mul_gcd p.1 p.2
    have hi : (p.1 : ℝ) * p.2 ≤ (n : ℝ)^2 := by
      rw [pow_two]
      gcongr
    have hj : t * (n : ℝ)^2 * (gc p : ℝ) < (n : ℝ)^2 := by
      exact (mul_lt_mul_of_pos_right he (by exact_mod_cast hpos)).trans_le (hh.trans_le hi)
    have hk : (gc p : ℝ) < 1/t := by
      apply (lt_div_iff₀ ht).2
      apply (mul_lt_mul_iff_of_pos_right (show 0 < (n : ℝ)^2 by positivity)).1
      simp only [one_mul]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, (Nat.le_floor_iff (by positivity)).2 hk.le⟩, hk⟩
  have hf := Finset.sum_fiberwise_of_maps_to hg (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hf
  rw [← hf]
  apply sum_congr rfl
  intro j hj
  congr 1
  have hjp : 0 < j := (mem_Icc.mp (mem_filter.mp hj).1).1
  symm
  apply card_bij (fun p _ => scale j p)
  · intro p hp; exact (scale_raw hjp p).2 hp
  · intro p hp r hr hh; exact scale_inj hjp hh
  · intro p hp
    have hh := (mem_filter.mp hp).2
    obtain ⟨r,rfl⟩ := scale_exists (show j ∣ gc p by rw [hh])
    exact ⟨r, (scale_raw hjp r).1 hp, rfl⟩

lemma mu_le (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

lemma summ_coeff : Summable coeff := by
  apply Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  intro d
  rw [Real.norm_eq_abs, coeff, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
  exact div_le_div_of_nonneg_right (mu_le d) (sq_nonneg (d : ℝ))

lemma basel : 1 / (riemannZeta (2 : ℂ)).re = 6 / Real.pi ^ 2 := by
  have h : riemannZeta (2 : ℂ) = ∑' (d : ℕ), (1 : ℂ) / (d:ℂ)^2 := by
    simpa only [Nat.cast_ofNat] using zeta_nat_eq_tsum_of_gt_one (k := 2) (by decide)
  have hc (d : ℕ) : (1 : ℂ) / (d:ℂ)^2 = ((1 / (d:ℝ)^2 : ℝ) : ℂ) := by simp
  rw [h, show (fun d : ℕ => (1:ℂ)/(d:ℂ)^2) = _ from funext hc,
    ← Complex.ofReal_tsum, hasSum_zeta_two.tsum_eq, Complex.ofReal_re]
  field_simp [Real.pi_ne_zero]

lemma zeta_coeff : (∑' d, coeff d) = 6 / Real.pi ^ 2 := by
  rw [← basel]
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have hz := LSeries_one_mul_Lseries_moebius h2
  rw [LSeries_one_eq_riemannZeta h2] at hz
  have hterm (d : ℕ) : LSeries.term (fun d => (ArithmeticFunction.moebius d : ℂ)) 2 d = (coeff d : ℂ) := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp [coeff, mu, LSeries.term]
    · rw [LSeries.term_of_ne_zero hd, ← show ((2:ℕ):ℂ) = 2 by norm_num, Complex.cpow_natCast]
      simp [coeff, mu]
  simp only [LSeries, hterm] at hz
  rw [← Complex.ofReal_tsum] at hz
  have hr := congrArg Complex.re hz
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re] at hr
  exact eq_div_of_mul_eq (by intro h; rw [h, zero_mul] at hr; norm_num at hr) (by rw [mul_comm]; exact hr)

lemma tail_point (m k : ℕ) (hm : 1 ≤ m) :
    |coeff (k + (m+1))| ≤ 1 / ((k:ℝ)+m) - 1 / ((k:ℝ)+m+1) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have ha : 0 < (k:ℝ)+m := by positivity
  have hb : 0 < (k:ℝ)+m+1 := by positivity
  rw [coeff, abs_div, abs_of_nonneg (sq_nonneg ((↑(k+(m+1))):ℝ))]
  push_cast
  refine (div_le_div_of_nonneg_right (mu_le _) (sq_nonneg _)).trans ?_
  have hh := inv_anti₀ (show 0 < ((k:ℝ)+m)*((k:ℝ)+m+1) by positivity)
    (show ((k:ℝ)+m)*((k:ℝ)+m+1) ≤ ((k:ℝ)+m+1)^2 by nlinarith)
  convert hh using 1
  · simp [one_div, add_assoc]
  · field_simp; ring

lemma mob_tail (m : ℕ) (hm : 1 ≤ m) :
    |(∑ d ∈ Icc 1 m, coeff d) - 6 / Real.pi ^ 2| ≤ 1 / (m : ℝ) := by
  rw [← zeta_coeff]
  have h0 : coeff 0 = 0 := by simp [coeff]
  have hf : (∑ d ∈ range (m+1), coeff d) = ∑ d ∈ Icc 1 m, coeff d := by
    rw [← sum_erase_add _ _ (show 0 ∈ range (m+1) by simp), h0, add_zero]
    congr 1
    ext d
    simp
    omega
  rw [← hf, ← summ_coeff.sum_add_tsum_nat_add (m+1)]
  rw [show (∑ d ∈ range (m+1), coeff d) - ((∑ d ∈ range (m+1), coeff d) + ∑' k, coeff (k+(m+1))) =
    -(∑' k, coeff (k+(m+1))) by ring, abs_neg]
  have ht := (summable_nat_add_iff (m+1)).2 summ_coeff
  have ht' := ht.abs
  have hh : |∑' k, coeff (k+(m+1))| ≤ ∑' k, |coeff (k+(m+1))| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k => coeff (k+(m+1))) (by simpa only [Real.norm_eq_abs] using ht')
  apply hh.trans
  apply ht'.tsum_le_of_sum_range_le
  intro k
  calc
    _ ≤ ∑ i ∈ range k, (1 / ((i:ℝ)+m) - 1 / ((i:ℝ)+m+1)) := sum_le_sum fun i _ => tail_point m i hm
    _ = 1 / (m:ℝ) - 1 / ((k:ℝ)+m) := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
    _ ≤ _ := sub_le_self _ (by positivity)

lemma area_pos {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) : 0 ≤ area s ∧ area s ≤ 1 := by
  have hlog := Real.log_nonpos hs.le hs'
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at hi
  have hh := mul_le_mul_of_nonneg_left hi hs.le
  rw [mul_sub, mul_inv_cancel₀ hs.ne', mul_one] at hh
  constructor
  · unfold area; linarith
  · unfold area; nlinarith [mul_nonneg hs.le (show 0 ≤ 1 - Real.log s by linarith)]

lemma cop_est (x s n : ℝ) (xp : 0 < x) (hxn : x ≤ n) (hs : 0 < s) (hs' : s ≤ 1)
    (hn : 1/2 ≤ Real.log n) :
    |((cop x (s*x^2)).card : ℝ) - x^2 * area s * (6 / Real.pi ^ 2)| ≤
      13*x*Real.log n := by
  let m := ⌊x⌋₊
  let z : ℝ := 6 / Real.pi ^ 2
  let a := x^2 * area s
  have ha : 0 ≤ a := mul_nonneg (sq_nonneg _) (area_pos hs hs').1
  have ha' : a ≤ x^2 := by dsimp [a]; nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (area_pos hs hs').2)]
  rw [mob_count _ _ xp.le]
  change |(∑ d ∈ Icc 1 m, _) - a*z| ≤ _
  by_cases hx : 1 ≤ x
  swap
  · have hf : m < 1 := (Nat.floor_lt xp.le).2 (by simpa using lt_of_not_ge hx)
    have he : Icc 1 m = ∅ := Icc_eq_empty_of_lt hf
    have hp : 0 ≤ z := by dsimp [z]; positivity
    have hq : z ≤ 1 := by
      dsimp [z]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
    rw [he, sum_empty, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg ha hp)]
    calc
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hq ha
      _ ≤ x^2 := by simpa using ha'
      _ ≤ 13*x*Real.log n := by
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) xp.le,
          mul_nonneg xp.le (show 0 ≤ Real.log n - 1/2 by linarith)]
  have hm : 1 ≤ m := (Nat.le_floor_iff xp.le).2 (by simpa)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let f (d : ℕ) := mu d * ((grid (x/d) ((s*x^2)/(d:ℝ)^2)).card : ℝ)
  have hfirst' : |(∑ d ∈ Icc 1 m, f d) - a * ∑ d ∈ Icc 1 m, coeff d| ≤ 3*x*(1 + Real.log n) := by
    rw [mul_sum]
    refine (abs_sum_sub (Icc 1 m) f (fun d => a * coeff d) (fun d => 3*x*(1/(d:ℝ))) ?_).trans ?_
    · intro d hd
      have dp : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      have dx : (d:ℝ) ≤ x := (Nat.le_floor_iff xp.le).1 (mem_Icc.mp hd).2
      dsimp [f]
      rw [show s*x^2/(d:ℝ)^2 = s*(x/d)^2 by rw [div_pow]; ring,
        show a * coeff d = mu d * ((x/d)^2 * area s) by dsimp [a, coeff]; rw [div_pow]; ring,
        ← mul_sub, abs_mul]
      calc
        _ ≤ 1 * (3*(x/d)) := mul_le_mul (mu_le d) (grid_est _ _ ((le_div_iff₀ dp).2 (by simpa)) hs hs') (abs_nonneg _) zero_le_one
        _ = _ := by ring
    · rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh := harmonic_floor_le_one_add_log x hx
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
      simp only [Rat.cast_inv, Rat.cast_natCast] at hh
      simp only [one_div]
      exact hh.trans (by linarith [Real.log_le_log xp hxn])
  have hsecond : |a * (∑ d ∈ Icc 1 m, coeff d) - a*z| ≤ 2*x := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    calc
      _ ≤ x^2 * (1/(m:ℝ)) := mul_le_mul ha' (mob_tail m hm) (abs_nonneg _) (sq_nonneg _)
      _ ≤ 2*x := by
        have hh : x ≤ 2*(m:ℝ) := by have h := Nat.lt_floor_add_one x; change x < (m:ℝ) + 1 at h; linarith
        rw [mul_one_div]
        apply (div_le_iff₀ (show (0:ℝ) < m by linarith)).2
        nlinarith [mul_le_mul_of_nonneg_left hh xp.le]
  refine (abs_sub_le _ (a * ∑ d ∈ Icc 1 m, coeff d) _).trans ((add_le_add hfirst' hsecond).trans ?_)
  nlinarith [mul_nonneg xp.le (show 0 ≤ Real.log n - 1/2 by linarith)]

open OMA.S_mo_223060

lemma cdf_comp (n : ℕ) (t : ℝ) (hn : 0 < n) :
    lcmCDF n t = 1 - ((raw n (t*(n:ℝ)^2)).card : ℝ)/(n:ℝ)^2 := by
  classical
  let A := (Icc 1 n).product (Icc 1 n)
  let P (p : ℕ × ℕ) := (p.1.lcm p.2 : ℝ) ≤ t*(n:ℝ)^2
  have hh := Finset.card_filter_add_card_filter_not (s := A) P
  have he : A.filter (fun p => ¬P p) = raw n (t*(n:ℝ)^2) := by
    ext p
    simp only [A, P, raw, mem_filter, not_le]
  rw [he] at hh
  have hA : A.card = n*n := by simp [A]
  rw [hA] at hh
  have hr := congrArg (fun d : ℕ => (d:ℝ)) hh
  push_cast at hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  change ((A.filter P).card : ℝ) / (n:ℝ)^2 = _
  apply (eq_sub_iff_add_eq).2
  rw [← add_div, hr, ← pow_two, div_self (pow_ne_zero 2 hn'.ne')]

lemma inds_bound {t : ℝ} (ht : 0 < t) : (∑ j ∈ inds t, 1/(j:ℝ)) ≤ 1/t := by
  classical
  calc
    _ ≤ ∑ j ∈ inds t, (1:ℝ) := by
      apply sum_le_sum
      intro j hj
      have h : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hj).1).1
      exact (div_le_iff₀ (by linarith)).2 (by simpa using h)
    _ = ((inds t).card : ℝ) := by simp
    _ ≤ (⌊1/t⌋₊ : ℝ) := by
      exact_mod_cast (show (inds t).card ≤ ⌊1/t⌋₊ by
        have h := card_le_card (filter_subset (fun j : ℕ => (j : ℝ) < 1/t) (Icc 1 ⌊1/t⌋₊))
        simpa [inds] using h)
    _ ≤ _ := Nat.floor_le (by positivity)

end OMA.LCM

open OMA.LCM OMA.S_mo_223060

theorem OMA.solution : type_of% @OMA.S_mo_223060.main := by
  classical
  intro t ht _ n hn
  have hn' : 0 < n := by omega
  have nr : (0:ℝ) < n := by exact_mod_cast hn'
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hln : 1/2 ≤ Real.log (n:ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 2) n2]
  let z : ℝ := 6 / Real.pi ^ 2
  have hsum : (∑ j ∈ inds t, area ((j:ℝ)*t)/(j:ℝ)^2) =
      ∑ j ∈ Icc 1 ⌊1/t⌋₊, area ((j:ℝ)*t)/(j:ℝ)^2 := by
    unfold inds
    apply sum_subset (filter_subset ..)
    intro j hj hnj
    have hj' := (Nat.le_floor_iff (by positivity : 0 ≤ 1/t)).1 (mem_Icc.mp hj).2
    have hj'' : ¬ (j:ℝ) < 1/t := fun h => hnj (mem_filter.mpr ⟨hj,h⟩)
    have heq : (j:ℝ) = 1/t := le_antisymm hj' (le_of_not_gt hj'')
    rw [heq, div_mul_cancel₀ _ ht.ne']
    simp [area]
  rw [cdf_comp n t hn', gcd_count n t ht hn']
  change |1 - (∑ j ∈ inds t, ((cop ((n:ℝ)/j) (t*(n:ℝ)^2/j)).card : ℝ)) / (n:ℝ)^2 -
    (1 - z * ∑ j ∈ Icc 1 ⌊1/t⌋₊, area ((j:ℝ)*t)/(j:ℝ)^2)| ≤ _
  rw [← hsum]
  have hm : z * (∑ j ∈ inds t, area ((j:ℝ)*t)/(j:ℝ)^2) =
      (∑ j ∈ inds t, ((n:ℝ)/j)^2 * area ((j:ℝ)*t) * z) / (n:ℝ)^2 := by
    rw [mul_sum, sum_div]
    apply sum_congr rfl
    intro j hj
    rw [div_pow]
    have jp : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hj).1).1
    field_simp [nr.ne', jp.ne']
  rw [hm]
  rw [show ∀ a b : ℝ, 1 - a - (1 - b) = -(a-b) by intros; ring, abs_neg, ← sub_div,
    abs_div, abs_of_pos (sq_pos_of_pos nr)]
  apply (div_le_iff₀ (sq_pos_of_pos nr)).2
  calc
    _ ≤ ∑ j ∈ inds t, 13 * ((n:ℝ)/j) * Real.log (n:ℝ) := by
      apply abs_sum_sub
      intro j hj
      have hj1 := (mem_Icc.mp (mem_filter.mp hj).1).1
      have jp : (0:ℝ) < j := by exact_mod_cast hj1
      have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj1
      have js : (j:ℝ)*t ≤ 1 := (le_div_iff₀ ht).1 (mem_filter.mp hj).2.le
      rw [show t*(n:ℝ)^2/j = ((j:ℝ)*t)*((n:ℝ)/j)^2 by field_simp [jp.ne']]
      exact cop_est _ _ _ (div_pos nr jp) (div_le_self nr.le j1) (mul_pos jp ht) js hln
    _ = (13 * ((n:ℝ)*Real.log (n:ℝ))) * ∑ j ∈ inds t, 1/(j:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      ring
    _ ≤ (20 * ((n:ℝ)*Real.log (n:ℝ))) * (1/t) := by
      have hl : 0 ≤ Real.log (n:ℝ) := by linarith
      apply (mul_le_mul_of_nonneg_left (inds_bound ht) (by positivity)).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (13:ℝ) ≤ 20) (by positivity)) (by positivity)
    _ = _ := by field_simp [nr.ne']