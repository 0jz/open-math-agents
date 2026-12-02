import OMAStatements.S_arxiv_2603_08378

open OMA.S_arxiv_2603_08378 Function Set Filter
open scoped BigOperators ENNReal Topology
namespace OMA.BrjunoProof

lemma eta_basic {n : ℕ} (hn : 0 < n) :
    0 < eta n ∧ eta n < 1 ∧ (eta n)^2 + (n : ℝ) * eta n = 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ)^2 + 4 by positivity)
  have hs' := Real.sqrt_nonneg ((n : ℝ)^2 + 4)
  have ht : (n : ℝ) < Real.sqrt ((n : ℝ)^2 + 4) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (n : ℝ) + Real.sqrt ((n : ℝ)^2 + 4) by positivity)]
  have he : 0 < eta n := by unfold eta; linarith
  have eq : (eta n)^2 + (n : ℝ) * eta n = 1 := by unfold eta; nlinarith
  exact ⟨he, by nlinarith [mul_pos (show (0 : ℝ) < n by positivity) he, sq_nonneg (eta n - 1)], eq⟩

lemma eta_inv {n : ℕ} (hn : 0 < n) : (eta n)⁻¹ = (n : ℝ) + eta n := by
  obtain ⟨h, _, he⟩ := eta_basic hn
  field_simp [h.ne']
  nlinarith

lemma eta_irr {n : ℕ} (hn : 0 < n) : Irrational (eta n) := by
  have hs : Irrational (Real.sqrt ((n : ℝ)^2 + 4)) := by
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn'
    · norm_num
    · apply Mathlib.Meta.NormNum.irrational_sqrt_nat (n := n^2+4) (k := n)
      · constructor
        push_cast
        rfl
      · omega
      · nlinarith
  simpa [eta] using (hs.sub_natCast n).div_natCast (m := 2) (by omega)

lemma eta_fixed {n : ℕ} (hn : 0 < n) : gauss (eta n) = eta n := by
  obtain ⟨he, he', _⟩ := eta_basic hn
  have hi : ⌊(n : ℝ) + eta n⌋ = (n : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  unfold gauss Int.fract
  rw [eta_inv hn, hi]
  push_cast
  ring

lemma gauss_irr {x : ℝ} (hx : Irrational x) : Irrational (gauss x) := by
  exact hx.inv.sub_intCast _

lemma gauss_pos {x : ℝ} (hx : Irrational x) : 0 < gauss x := by
  exact lt_of_le_of_ne (Int.fract_nonneg _) (gauss_irr hx).ne_zero.symm

lemma gauss_lt (x : ℝ) : gauss x < 1 := Int.fract_lt_one _

lemma gauss_digit {x : ℝ} (hx' : x < 1) (hx : 0 < x) :
    ∃ n : ℕ, 0 < n ∧ x * gauss x = 1 - (n : ℝ) * x := by
  have hi : (1 : ℝ) ≤ x⁻¹ := by rw [le_inv_comm₀ zero_lt_one hx, inv_one]; exact hx'.le
  have hik : (1 : ℤ) ≤ ⌊x⁻¹⌋ := Int.le_floor.mpr (by simpa using hi)
  let k := (⌊x⁻¹⌋).toNat
  have hk : (k : ℤ) = ⌊x⁻¹⌋ := Int.toNat_of_nonneg (by omega)
  refine ⟨k, by omega, ?_⟩
  have hk' : (k : ℝ) = (⌊x⁻¹⌋ : ℤ) := by exact_mod_cast hk
  rw [gauss, Int.fract, ← hk']
  field_simp

lemma step (σ : ℝ) {x : ℝ} (hx : Irrational x) (hx0 : 0 ≤ x) :
    brjuno σ x = ENNReal.ofReal (x ^ (-1 / σ : ℝ)) +
      ENNReal.ofReal x * brjuno σ (gauss x) := by
  classical
  unfold brjuno
  rw [if_pos hx, if_pos (gauss_irr hx)]
  let f : ℕ → ENNReal := fun j => ENNReal.ofReal ((∏ i ∈ Finset.range j, (gauss^[i]) x) * Real.rpow ((gauss^[j]) x) (-1 / σ))
  change (∑' j, f j) = _
  rw [tsum_eq_zero_add' (f := f) ENNReal.summable, ← ENNReal.tsum_mul_left]
  congr 1
  · simp [f]
  · apply tsum_congr
    intro j
    dsimp [f]
    rw [Finset.prod_range_succ']
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]
    rw [mul_comm _ x, mul_assoc, ENNReal.ofReal_mul hx0]

noncomputable def H (σ e : ℝ) : ℝ := e ^ (-1 / σ : ℝ) / (1 - e)

lemma fixed_formula (σ : ℝ) {e : ℝ} (he : 0 < e) (he' : e < 1)
    (hi : Irrational e) (hf : gauss e = e) : brjuno σ e = ENNReal.ofReal (H σ e) := by
  classical
  have hiter (j : ℕ) : (gauss^[j]) e = e := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, hf, ih]
  unfold brjuno H
  rw [if_pos hi]
  simp only [hiter, Finset.prod_const, Finset.card_range]
  change (∑' (j : ℕ), ENNReal.ofReal (e ^ j * e ^ (-1/σ : ℝ))) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (pow_nonneg he.le j) (Real.rpow_nonneg he.le (-1/σ))) ((summable_geometric_of_lt_one he.le he').mul_right (e ^ (-1/σ : ℝ))), tsum_mul_right, tsum_geometric_of_lt_one he.le he']
  congr 1
  ring

lemma tangent {p u e : ℝ} (hp : p ≤ 0) (hu : 0 < u) (he : 0 < e) :
    e ^ p + e ^ p * p / e * (u-e) ≤ u ^ p := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu he)
  have h' := mul_le_mul_of_nonpos_left h hp
  have h'' := Real.add_one_le_exp (p * Real.log (u/e))
  have hb : u ^ p = e ^ p * Real.exp (p * Real.log (u/e)) := by
    rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos he, ← Real.exp_add,
      Real.log_div hu.ne' he.ne']
    congr 1
    ring
  rw [hb]
  have hl := mul_le_mul_of_nonneg_left (h'.trans (show p * Real.log (u / e) ≤ Real.exp (p * Real.log (u/e)) - 1 by linarith)) (Real.rpow_nonneg he.le p)
  calc
    _ = e ^ p + e ^ p * (p * (u / e - 1)) := by field_simp [he.ne']
    _ ≤ _ := by linarith

lemma one_two {σ x y e n : ℝ} (hs : 0 < σ) (hx : 0 < x) (hy : 0 < y)
    (he : 0 < e) (he' : e < 1) (heq : e^2 + n*e = 1) (hxy : x*y = 1 - n*x) :
    (1-x)*H σ e ≤ x ^ (-1 / σ : ℝ) ∨
      (1-x*y)*H σ e ≤ x ^ (-1 / σ : ℝ) + x*y ^ (-1 / σ : ℝ) := by
  let p : ℝ := -1 / σ
  let D := e ^ p * p / e + H σ e
  have hE : (1-e) * H σ e = e ^ p := by
    unfold H p
    field_simp [ne_of_gt (sub_pos.mpr he')]
  have hQ (u : ℝ) (hu : 0 < u) : D*(u-e) ≤ u ^ p - (1-u)*H σ e := by
    have ht := tangent (p := p) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le) hu he
    dsimp [D]
    nlinarith only [ht, hE]
  by_cases h : 0 ≤ D*(x-e)
  · left
    change (1-x)*H σ e ≤ x ^ p
    linarith only [h, hQ x hx]
  · right
    change (1-x*y)*H σ e ≤ x ^ p + x*y ^ p
    have hid : (x-e)+x*(y-e) = -((1-e)/e)*(x-e) := by
      have heq' : e * (n+e) = 1 := by linarith only [heq]
      field_simp [he.ne']
      linear_combination e*hxy - x*heq'
    have hpos : 0 ≤ D*((x-e)+x*(y-e)) := by
      rw [hid, show D * (-((1-e)/e)*(x-e)) = ((1-e)/e)*(-(D*(x-e))) by ring]
      exact mul_nonneg (by positivity) (by linarith only [lt_of_not_ge h])
    have hy' := mul_le_mul_of_nonneg_left (hQ y hy) hx.le
    nlinarith only [hQ x hx, hy', hpos]

lemma brjuno_block {σ M : ℝ} (hs : 0 < σ) (hM : ∀ n : ℕ, 0 < n → M ≤ H σ (eta n))
    {x : ℝ} (hx : Irrational x) (hx0 : 0 < x) (hx1 : x < 1) :
    let y := gauss x
    (ENNReal.ofReal ((1-x)*M) + ENNReal.ofReal x * brjuno σ y ≤ brjuno σ x) ∨
      (ENNReal.ofReal ((1-x*y)*M) + ENNReal.ofReal (x*y) * brjuno σ (gauss y) ≤ brjuno σ x) := by
  dsimp only
  have hy := gauss_pos hx
  obtain ⟨n, hn, hxy⟩ := gauss_digit hx1 hx0
  obtain ⟨he, he', heq⟩ := eta_basic hn
  rcases one_two hs hx0 hy he he' heq hxy with h | h
  · left
    rw [step σ hx hx0.le]
    exact add_le_add (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hM n hn) (by linarith)).trans h)) le_rfl
  · right
    rw [step σ hx hx0.le, step σ (gauss_irr hx) hy.le, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hx0.le, ← add_assoc]
    rw [← ENNReal.ofReal_mul hx0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hb : 0 ≤ 1 - x*gauss x := by rw [hxy]; ring_nf; positivity
    exact add_le_add (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hM n hn) hb).trans h)) le_rfl

lemma glue {M q t : ℝ} (hq : 0 ≤ q) {z w : ENNReal}
    (h : ENNReal.ofReal ((1-q)*M) + ENNReal.ofReal q * z ≤ w)
    (hl : ENNReal.ofReal (M-t) ≤ z) : ENNReal.ofReal (M-q*t) ≤ w := by
  calc
    _ = ENNReal.ofReal (((1-q)*M) + q*(M-t)) := by congr 1; ring
    _ ≤ ENNReal.ofReal ((1-q)*M) + ENNReal.ofReal q * ENNReal.ofReal (M-t) := by
      rw [← ENNReal.ofReal_mul hq]
      exact ENNReal.ofReal_add_le
    _ ≤ _ := by
      apply le_trans _ h
      gcongr

lemma uniform {σ M : ℝ} (hs : 0 < σ) (hM0 : 0 ≤ M)
    (hM : ∀ n : ℕ, 0 < n → M ≤ H σ (eta n)) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal M ≤ brjuno σ x := by
  classical
  have improve {t : ℝ} (ht : 0 ≤ t)
      (h : ∀ u : ℝ, Irrational u → 0 < u → u < 1 → ENNReal.ofReal (M-t) ≤ brjuno σ u)
      (u : ℝ) (hi : Irrational u) (h0 : 0 < u) (h1 : u < 1) :
      ENNReal.ofReal (M-u*t) ≤ brjuno σ u := by
    have hy := gauss_irr hi
    have hy0 := gauss_pos hi
    have hy1 := gauss_lt u
    rcases brjuno_block hs hM hi h0 h1 with hb | hb
    · exact glue h0.le hb (h _ hy hy0 hy1)
    · apply le_trans _ (glue (mul_nonneg h0.le hy0.le) hb (h _ (gauss_irr hy) (gauss_pos hy) (gauss_lt _)))
      apply ENNReal.ofReal_le_ofReal
      have hu := mul_le_mul_of_nonneg_left hy1.le h0.le
      linarith only [mul_le_mul_of_nonneg_right hu ht, mul_one u]
  have limits (j : ℕ) (u : ℝ) (hi : Irrational u) (h0 : 0 < u) (h1 : u < 1) :
      ENNReal.ofReal (M - M*(1/2 : ℝ)^j) ≤ brjuno σ u := by
    induction j generalizing u with
    | zero => simp
    | succ j ih =>
      let t := M*(1/2 : ℝ)^j
      have ht : 0 ≤ t := by dsimp [t]; positivity
      have hy := gauss_irr hi
      have hy0 := gauss_pos hi
      have hy1 := gauss_lt u
      obtain ⟨n, hn, heq⟩ := gauss_digit h1 h0
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hhalf : u*gauss u ≤ 1/2 := by
        have ha := mul_le_mul_of_nonneg_right hn' h0.le
        have hb := mul_le_mul_of_nonneg_left hy1.le h0.le
        linarith only [heq, ha, hb, one_mul u, mul_one u]
      have hh : ENNReal.ofReal (M - M*(1/2 : ℝ)^(j+1)) ≤ ENNReal.ofReal (M-(u*gauss u)*t) := by
        apply ENNReal.ofReal_le_ofReal
        rw [pow_succ, ← mul_assoc]
        linarith only [mul_le_mul_of_nonneg_right hhalf ht, mul_comm (1/2 : ℝ) t]
      apply hh.trans
      rcases brjuno_block hs hM hi h0 h1 with hb | hb
      · have hl := glue h0.le hb (improve ht ih _ hy hy0 hy1)
        simpa only [← mul_assoc] using hl
      · exact glue (mul_nonneg h0.le hy0.le) hb (ih _ (gauss_irr hy) (gauss_pos hy) (gauss_lt _))
  by_cases hi : Irrational x
  · have hx0 : 0 < x := lt_of_le_of_ne hx.1 hi.ne_zero.symm
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 (by intro he; subst x; exact (by norm_num : ¬ Irrational (1 : ℝ)) hi)
    have ht : Tendsto (fun j : ℕ => M - M*(1/2 : ℝ)^j) atTop (𝓝 M) := by
      simpa using (tendsto_const_nhds (x := M)).sub ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).const_mul M)
    exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht) (fun j => limits j x hi hx0 hx1)
  · rw [brjuno, if_neg hi]
    exact le_top

lemma bcompare (m : ℕ) {a b u v : ℝ} (hb : 0 < b) (hv : 0 < v) (ha : 0 ≤ a)
    (h : (u-v)*b < (m : ℝ)*(a-b)*v) : u/v < (a/b)^m := by
  have harg : -2 ≤ (a-b)/b := by
    rw [le_div_iff₀ hb]
    linarith
  have hh : 1 + (m : ℝ)*((a-b)/b) ≤ (1+(a-b)/b)^m := one_add_mul_le_pow harg m
  have hr : 1+(a-b)/b = a/b := by field_simp [hb.ne']; ring
  have hlt : u/v < 1+(m : ℝ)*((a-b)/b) := by
    rw [show 1+(m : ℝ)*((a-b)/b) = (b+(m : ℝ)*(a-b))/b by field_simp [hb.ne']]
    apply (div_lt_div_iff₀ hv hb).2
    nlinarith only [h]
  exact hlt.trans_le (hr ▸ hh)

lemma thresholds {n : ℕ} (hn : 0 < n) {e d : ℝ} (hd : 0 < d) (hde : d < e) (he : e < 1)
    (heq : e^2 + (n : ℝ)*e = 1) (hdq : d^2 + ((n : ℝ)+1)*d = 1) :
    ((n : ℝ)-1)*Real.log ((1-d)/(1-e)) < Real.log (e/d) ∧
      Real.log (e/d) < (n : ℝ)*Real.log ((1-d)/(1-e)) := by
  have he0 : 0 < e := hd.trans hde
  have hd1 : d < 1 := hde.trans he
  have hde' : d+d^2 < e := by
    have hp : d^2+d-1 < 0 := by nlinarith [mul_pos (show (0 : ℝ) < n by positivity) hd]
    have hidentity : (d+d^2)^2+(n : ℝ)*(d+d^2)-1 = d^2*(d^2+d-1) := by
      linear_combination (1+d)*hdq
    have hm := mul_neg_of_pos_of_neg (sq_pos_of_pos hd) hp
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ d+d^2+e+(n : ℝ) by positivity)
    nlinarith only [hh, hidentity, hm, heq]
  have hup : 1-e < (n : ℝ)*d := by linarith only [hde', hdq]
  have hlo : ((n : ℝ)-1)*e < 1-d := by nlinarith [sq_pos_of_pos he0]
  have ha : 0 < (1-d)/(1-e) := by positivity
  have hb : 0 < (1-e)/(1-d) := by positivity
  have hm : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  constructor
  · have hh : d/e < ((1-e)/(1-d))^(n-1) := by
      apply bcompare _ (sub_pos.mpr hd1) he0 (sub_nonneg.mpr he.le)
      rw [hm]
      nlinarith only [mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hde)]
    have hlog := Real.strictMonoOn_log (show d/e ∈ Ioi 0 from div_pos hd he0)
      (show ((1-e)/(1-d))^(n-1) ∈ Ioi 0 from pow_pos hb _) hh
    rw [Real.log_pow, hm, Real.log_div hd.ne' he0.ne',
      Real.log_div (by positivity : 1-e ≠ 0) (by positivity : 1-d ≠ 0)] at hlog
    rw [Real.log_div he0.ne' hd.ne', Real.log_div (by positivity : 1-d ≠ 0) (by positivity : 1-e ≠ 0)]
    linarith only [hlog]
  · have hh : e/d < ((1-d)/(1-e))^n := by
      apply bcompare _ (sub_pos.mpr he) hd (sub_nonneg.mpr hd1.le)
      nlinarith only [mul_pos (sub_pos.mpr hup) (sub_pos.mpr hde)]
    have hlog := Real.strictMonoOn_log (show e/d ∈ Ioi 0 from div_pos he0 hd)
      (show ((1-d)/(1-e))^n ∈ Ioi 0 from pow_pos ha _) hh
    simpa only [Real.log_pow] using hlog

noncomputable def C (n : ℕ) : ℝ := Real.log (eta n / eta (n+1)) / Real.log ((1-eta (n+1))/(1-eta n))

lemma comparison {σ e d : ℝ} (hs : 0 < σ) (hd : 0 < d) (hde : d < e) (he : e < 1) :
    (H σ e ≤ H σ d ↔ σ ≤ Real.log (e/d) / Real.log ((1-d)/(1-e))) ∧
    (H σ d ≤ H σ e ↔ Real.log (e/d) / Real.log ((1-d)/(1-e)) ≤ σ) := by
  have he0 := hd.trans hde
  have hd1 := hde.trans he
  have hA : 0 < Real.log ((1-d)/(1-e)) := Real.log_pos (by rw [lt_div_iff₀ (sub_pos.mpr he)]; linarith)
  have hlog (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      Real.log (H σ x) = (-1 / σ) * Real.log x - Real.log (1 - x) := by
    unfold H
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hx, mul_comm]
  have heH : 0 < H σ e := by unfold H; positivity
  have hdH : 0 < H σ d := by unfold H; positivity
  have hdiff : σ * (Real.log (H σ e) - Real.log (H σ d)) =
      σ * Real.log ((1-d)/(1-e)) - Real.log (e/d) := by
    rw [hlog e he0 he, hlog d hd hd1, Real.log_div (by positivity : 1-d ≠ 0) (by positivity : 1-e ≠ 0), Real.log_div he0.ne' hd.ne']
    field_simp
    ring
  constructor
  · rw [← Real.log_le_log_iff heH hdH, le_div_iff₀ hA]
    constructor <;> intro h
    · linarith only [hdiff, mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr h)]
    · by_contra! hn
      linarith only [hdiff, mul_pos hs (sub_pos.mpr hn), h]
  · rw [← Real.log_le_log_iff hdH heH, div_le_iff₀ hA]
    constructor <;> intro h
    · linarith only [hdiff, mul_nonneg hs.le (sub_nonneg.mpr h)]
    · by_contra! hn
      linarith only [hdiff, mul_neg_of_pos_of_neg hs (sub_neg.mpr hn), h]

lemma eta_next {n : ℕ} (hn : 0 < n) : eta (n+1) < eta n := by
  obtain ⟨he, _, heq⟩ := eta_basic hn
  obtain ⟨hd, _, hdq⟩ := eta_basic (n := n+1) (by omega)
  push_cast at hdq
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ eta n + eta (n+1) + (n : ℝ) by positivity)
  nlinarith only [hmul, heq, hdq, hd]

lemma C_bounds {n : ℕ} (hn : 0 < n) : (n : ℝ)-1 < C n ∧ C n < n := by
  obtain ⟨_, he, heq⟩ := eta_basic hn
  obtain ⟨hd, _, hdq⟩ := eta_basic (n := n+1) (by omega)
  push_cast at hdq
  have hde := eta_next hn
  have ha : 0 < Real.log ((1-eta (n+1))/(1-eta n)) :=
    Real.log_pos (by rw [lt_div_iff₀ (sub_pos.mpr he)]; linarith)
  rcases thresholds hn hd hde he heq hdq with ⟨hlo,hup⟩
  exact ⟨(lt_div_iff₀ ha).2 hlo, (div_lt_iff₀ ha).2 hup⟩

lemma adj {n : ℕ} (hn : 0 < n) {σ : ℝ} (hs : 0 < σ) :
    (H σ (eta n) ≤ H σ (eta (n+1)) ↔ σ ≤ C n) ∧
    (H σ (eta (n+1)) ≤ H σ (eta n) ↔ C n ≤ σ) :=
  comparison hs (eta_basic (n := n+1) (by omega)).1 (eta_next hn) (eta_basic hn).2.1

lemma chain {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) (hh : ∀ k, a ≤ k → k < b → f (k+1) ≤ f k) : f b ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (hh b hab (by omega)).trans (ih (fun k hk hk' => hh k hk (by omega)))

lemma fixed (σ : ℝ) {n : ℕ} (hn : 0 < n) : brjuno σ (eta n) = ENNReal.ofReal (H σ (eta n)) :=
  fixed_formula σ (eta_basic hn).1 (eta_basic hn).2.1 (eta_irr hn) (eta_fixed hn)

lemma minimum_at {σ : ℝ} (hs : 0 < σ) {k : ℕ} (hk : 0 < k)
    (hl : ∀ j : ℕ, 0 < j → j < k → C j ≤ σ)
    (hr : ∀ j : ℕ, k ≤ j → σ ≤ C j) :
    IsMinOn (brjuno σ) (Icc (0 : ℝ) 1) (eta k) := by
  intro x hx
  rw [fixed σ hk]
  have hM : 0 ≤ H σ (eta k) := by
    obtain ⟨he, he', _⟩ := eta_basic hk
    unfold H
    positivity
  apply uniform hs hM _ x hx
  intro j hj
  by_cases hkj : k ≤ j
  · exact chain (f := fun i => - H σ (eta i)) hkj (fun i hi _ =>
      neg_le_neg ((adj (by omega : 0 < i) hs).1.mpr (hr i hi))) |> neg_le_neg_iff.mp
  · exact chain (f := fun i => H σ (eta i)) (by omega : j ≤ k) (fun i hi hik =>
      (adj (by omega : 0 < i) hs).2.mpr (hl i (by omega) hik))

end OMA.BrjunoProof

open OMA.BrjunoProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08378.main := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < n+1 := by omega
  obtain ⟨hc0, hc1⟩ := C_bounds hn
  have hc : 0 < C n := by linarith
  refine ⟨C n, hc0, hc1, ?_, ?_, ?_⟩
  · rw [fixed (C n) hn, fixed (C n) hn1]
    have hh := adj hn hc
    exact congrArg ENNReal.ofReal (le_antisymm (hh.1.mpr le_rfl) (hh.2.mpr le_rfl))
  · intro σ hs hlow hhigh
    apply minimum_at hs hn
    · intro j hj hjn
      have hjn' : (j : ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n by omega)
      linarith only [(C_bounds hj).2, hjn', hlow]
    · intro j hj
      rcases eq_or_lt_of_le hj with rfl | hj'
      · exact hhigh.le
      · have hjn' : (n : ℝ)+1 ≤ j := by exact_mod_cast (show n+1 ≤ j by omega)
        linarith only [(C_bounds (by omega : 0 < j)).1, hjn', hhigh, hc1]
  · intro σ hs hlow hhigh
    apply minimum_at hs hn1
    · intro j hj hjn
      rcases eq_or_lt_of_le (show j ≤ n by omega) with rfl | hj'
      · exact hlow.le
      · have hjn' : (j : ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n by omega)
        linarith only [(C_bounds hj).2, hjn', hlow, hc0]
    · intro j hj
      have hjn' : (n : ℝ)+1 ≤ j := by exact_mod_cast hj
      linarith only [(C_bounds (by omega : 0 < j)).1, hjn', hhigh]
