import OMAStatements.S_mo_334739
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open OMA.S_mo_334739 MeasureTheory Set Filter intervalIntegral
namespace WaveCounter
abbrev P := ℝ × ℝ
noncomputable def F (k t : ℝ) (p : P) : P :=
  (Real.cos (k*t)*p.1 + Real.sin (k*t)/k*p.2,
   -(k*Real.sin (k*t))*p.1 + Real.cos (k*t)*p.2)
noncomputable def R (k : ℝ) (p : P) : P := (p.2, -(k^2)*p.1)
lemma F_zero (k : ℝ) (p : P) : F k 0 p = p := by simp [F]
lemma F_add {k : ℝ} (hk : k ≠ 0) (t s : ℝ) (p : P) :
    F k t (F k s p) = F k (t+s) p := by
  ext <;> simp [F, mul_add k, Real.cos_add, Real.sin_add] <;> field_simp <;> ring
lemma F_deriv {k : ℝ} (hk : k ≠ 0) (a x : ℝ) (p : P) :
    HasDerivAt (fun t => F k (t-a) p) (R k (F k (x-a) p)) x := by
  have hd : HasDerivAt (fun t : ℝ => k*(t-a)) k x := by
    simpa using (((hasDerivAt_id x).sub_const a).const_mul k)
  have h1 := (hd.cos.mul_const p.1).add ((hd.sin.div_const k).mul_const p.2)
  have h2 := ((hd.sin.const_mul k).neg.mul_const p.1).add (hd.cos.mul_const p.2)
  convert h1.prodMk h2 using 1
  · rfl
  · apply Prod.ext <;> simp only [F, R, mul_div_cancel_right₀ _ hk] <;> field_simp <;> ring
lemma F_cont (k a : ℝ) (p : P) : Continuous (fun t => F k (t-a) p) := by
  unfold F
  fun_prop
noncomputable def rhs (c : ℝ → ℝ) (z : ℝ → P) (t : ℝ) := R (1 / c t) (z t)
def Arc (r z : ℝ → P) (a b : ℝ) : Prop :=
  IntervalIntegrable r volume a b ∧ (∫ t in a..b, r t) = z b - z a
lemma Arc.refl (r z : ℝ → P) (a : ℝ) : Arc r z a a := by simp [Arc]
lemma Arc.symm {r z : ℝ → P} {a b : ℝ} (h : Arc r z a b) : Arc r z b a := by
  refine ⟨h.1.symm, ?_⟩
  rw [integral_symm, h.2, neg_sub]
lemma Arc.trans {r z : ℝ → P} {a b d : ℝ} (h : Arc r z a b) (h' : Arc r z b d) :
    Arc r z a d := by
  refine ⟨h.1.trans h'.1, ?_⟩
  rw [← integral_add_adjacent_intervals h.1 h'.1, h.2, h'.2]
  abel
lemma Arc.localize {r z r' z' : ℝ → P} {a b : ℝ} (hab : a ≤ b)
    (hz : EqOn z z' (Icc a b)) (hr : EqOn r r' (Ioo a b))
    (hc : ContinuousOn z' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt z' (r' t) t)
    (hi : IntervalIntegrable r' volume a b) : Arc r z a b := by
  have hr' : EqOn r r' (uIoo a b) := by simpa [uIoo_of_le hab] using hr
  refine ⟨hi.congr_uIoo hr'.symm, ?_⟩
  rw [integral_congr_uIoo hr', integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi,
      hz ⟨le_rfl, hab⟩, hz ⟨hab, le_rfl⟩]
lemma flow_arc {c : ℝ → ℝ} {z : ℝ → P} {a b k l : ℝ} {p : P} (hab : a ≤ b)
    (hk : k ≠ 0) (hz : EqOn z (fun t => F k (t-l) p) (Icc a b))
    (hr : ∀ t ∈ Ioo a b, 1 / c t = k) : Arc (rhs c z) z a b := by
  apply Arc.localize hab hz (r' := fun t => R k (F k (t-l) p))
  · intro t ht
    simp [rhs, hr t ht, hz (Ioo_subset_Icc_self ht)]
  · exact (F_cont k l p).continuousOn
  · exact fun t _ => F_deriv hk l t p
  · apply Continuous.intervalIntegrable
    unfold R F
    fun_prop
lemma grid_spec {d : ℝ} (hd : 0 < d) (x : ℝ) :
    (⌊x/d⌋ : ℤ)*d ≤ x ∧ x < ((⌊x/d⌋ : ℤ)+1)*d := by
  exact ⟨(le_div_iff₀ hd).mp (Int.floor_le _), (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)⟩
lemma grid_floor {d x : ℝ} (hd : 0 < d) (i : ℤ)
    (h₁ : (i : ℝ)*d ≤ x) (h₂ : x < ((i : ℝ)+1)*d) : ⌊x/d⌋ = i := by
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hd).mpr h₁, (div_lt_iff₀ hd).mpr h₂⟩
lemma locally_of_all {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (h : ∀ a b, IntervalIntegrable f volume a b) : LocallyIntegrable f volume := by
  intro x
  refine ⟨Icc (x-1) (x+1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp (h (x-1) (x+1))
noncomputable def liftP : P →L[ℝ] ℂ × ℂ :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
lemma lift_rhs (c : ℝ → ℝ) (z : ℝ → P) (t : ℝ) :
    liftP (rhs c z t) = ((liftP (z t)).2,
      -((Complex.ofReal 1 / Complex.ofReal (c t)) ^ 2) * (liftP (z t)).1) := by
  apply Prod.ext <;> simp [liftP, rhs, R, Complex.ofReal_inv]
lemma lift_sol {c : ℝ → ℝ} {z : ℝ → P} {a : ℝ}
    (h : ∀ b, Arc (rhs c z) z a b) : IsSolution c 1 a (liftP (z a)) (liftP ∘ z) := by
  have hh (b d : ℝ) := ((h b).symm.trans (h d)).1
  unfold IsSolution
  dsimp only [Function.comp_apply]
  simp_rw [← lift_rhs c z]
  refine ⟨locally_of_all (fun b d => ⟨liftP.integrable_comp (hh b d).1,
    liftP.integrable_comp (hh b d).2⟩), ?_⟩
  intro b
  rw [liftP.intervalIntegral_comp_comm (h b).1, (h b).2, map_sub]
  abel
lemma cont_of_arc {r z : ℝ → P} {a : ℝ}
    (h : ∀ b, Arc r z a b) : Continuous z := by
  have he : z = fun b => z a + ∫ t in a..b, r t := by
    funext b
    rw [(h b).2]
    abel
  rw [he]
  exact continuous_const.add (continuous_primitive (fun b d => ((h b).symm.trans (h d)).1) a)

noncomputable def states0 (k : ℤ → ℝ) (d : ℝ) (p : P) : ℤ → P
  | .ofNat n => Nat.rec p (fun i q => F (k i) d q) n
  | .negSucc n => Nat.rec (F (k (-1)) (-d) p) (fun i q => F (k (-(i : ℤ)-2)) (-d) q) n
lemma states0_step {k : ℤ → ℝ} (hk : ∀ i, k i ≠ 0) (d : ℝ) (p : P) (i : ℤ) :
    states0 k d p (i+1) = F (k i) d (states0 k d p i) := by
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change p = F (k (-1)) d (F (k (-1)) (-d) p)
      rw [F_add (hk _), add_neg_cancel, F_zero]
    | succ n =>
      have he : Int.negSucc (n+1) + 1 = Int.negSucc n := by omega
      have he' : Int.negSucc (n+1) = -(n : ℤ)-2 := by omega
      rw [he]
      change states0 k d p (Int.negSucc n) =
        F (k (Int.negSucc (n+1))) d (F (k (-(n : ℤ)-2)) (-d) (states0 k d p (Int.negSucc n)))
      rw [he', F_add (hk _), add_neg_cancel, F_zero]
noncomputable def state (c : ℝ → ℝ) (d a : ℝ) (p : P) (i : ℤ) : P :=
  let m := ⌊a/d⌋
  let k := fun j : ℤ => 1 / c ((j+m : ℤ)*d)
  states0 k d (F (k 0) ((m : ℝ)*d-a) p) (i-m)
lemma state_step {c : ℝ → ℝ} (hc : ∀ x, c x ≠ 0) (d a : ℝ) (p : P) (i : ℤ) :
    state c d a p (i+1) = F (1 / c ((i : ℝ)*d)) d (state c d a p i) := by
  dsimp [state]
  rw [show i + 1 - ⌊a/d⌋ = i - ⌊a/d⌋ + 1 by omega, states0_step (fun j => one_div_ne_zero (hc _))]
  rw [sub_add_cancel]
noncomputable def Zmesh (c : ℝ → ℝ) (d a : ℝ) (p : P) (x : ℝ) : P :=
  let i := ⌊x/d⌋
  F (1/c ((i : ℝ)*d)) (x-(i : ℝ)*d) (state c d a p i)
lemma Zmesh_init {c : ℝ → ℝ} (hc : ∀ x, c x ≠ 0) (d a : ℝ) (p : P) :
    Zmesh c d a p a = p := by
  simp only [Zmesh, state, sub_self, zero_add]
  change F (1/c ((⌊a/d⌋ : ℤ)*d)) (a-(⌊a/d⌋ : ℤ)*d)
    (F (1/c ((⌊a/d⌋ : ℤ)*d)) ((⌊a/d⌋ : ℤ)*d-a) p) = p
  rw [F_add (one_div_ne_zero (hc _)), sub_add_sub_cancel, sub_self, F_zero]
lemma Zmesh_cell {c : ℝ → ℝ} (hc : ∀ x, c x ≠ 0) {d : ℝ} (hd : 0 < d)
    (a : ℝ) (p : P) (i : ℤ) (x : ℝ) (h₁ : (i : ℝ)*d ≤ x) (h₂ : x ≤ ((i : ℝ)+1)*d) :
    Zmesh c d a p x = F (1/c ((i : ℝ)*d)) (x-(i : ℝ)*d) (state c d a p i) := by
  rcases lt_or_eq_of_le h₂ with h | rfl
  · unfold Zmesh
    rw [grid_floor hd i h₁ h]
  · have he : ⌊(((i : ℝ)+1)*d)/d⌋ = i+1 := by
      apply grid_floor hd
      · push_cast; rfl
      · push_cast; nlinarith
    unfold Zmesh
    rw [he]
    push_cast
    rw [sub_self, F_zero, state_step hc, show ((i : ℝ)+1)*d-(i : ℝ)*d=d by ring]
lemma Zmesh_arcs {c : ℝ → ℝ} (hc : ∀ x, c x ≠ 0) {d : ℝ} (hd : 0 < d)
    (a : ℝ) (p : P) (x y : ℝ) : Arc (rhs (sampledSpeed c d) (Zmesh c d a p)) (Zmesh c d a p) x y := by
  let A := Arc (rhs (sampledSpeed c d) (Zmesh c d a p)) (Zmesh c d a p)
  have step (i : ℤ) (t : ℝ) (ht : (i : ℝ)*d ≤ t) (ht' : t ≤ ((i : ℝ)+1)*d) : A ((i : ℝ)*d) t := by
    apply flow_arc ht (one_div_ne_zero (hc ((i : ℝ)*d))) (l := (i : ℝ)*d)
      (p := state c d a p i)
    · intro s hs
      exact Zmesh_cell hc hd a p i s hs.1 (hs.2.trans ht')
    · intro s hs
      unfold sampledSpeed
      rw [grid_floor hd i hs.1.le (hs.2.trans_le ht')]
  have nodes (i : ℤ) : A 0 ((i : ℝ)*d) := by
    induction i using Int.induction_on with
    | zero => simpa using Arc.refl (rhs (sampledSpeed c d) (Zmesh c d a p)) (Zmesh c d a p) 0
    | succ i ih =>
      have hj := step (i : ℤ) (((i : ℝ)+1)*d) (by push_cast; nlinarith) (by push_cast; rfl)
      simpa using Arc.trans ih hj
    | pred i ih =>
      have hj := step (-(i : ℤ)-1) ((↑(-(i : ℤ)) : ℝ)*d)
        (by push_cast; nlinarith) (by push_cast; ring_nf; rfl)
      exact Arc.trans ih (Arc.symm hj)
  have all (s : ℝ) : A 0 s :=
    Arc.trans (nodes ⌊s/d⌋) (step _ s (grid_spec hd s).1 (grid_spec hd s).2.le)
  exact Arc.trans (Arc.symm (all x)) (all y)
lemma Zmesh_from {c : ℝ → ℝ} (hc : ∀ x, c x ≠ 0) {d : ℝ} (hd : 0 < d)
    (i : ℤ) (x y : ℝ) (hx : (i : ℝ)*d ≤ x) (hx' : x ≤ ((i : ℝ)+1)*d)
    (hy : (i : ℝ)*d ≤ y) (hy' : y ≤ ((i : ℝ)+1)*d) :
    Zmesh c d 1 (1,0) y = F (1/c ((i : ℝ)*d)) (y-x) (Zmesh c d 1 (1,0) x) := by
  rw [Zmesh_cell hc hd 1 (1,0) i x hx hx', Zmesh_cell hc hd 1 (1,0) i y hy hy',
    F_add (one_div_ne_zero (hc _)), sub_add_sub_cancel]

noncomputable def W (t : ℝ) : P := (1 - t * Real.sqrt t / 3, -Real.sqrt t / 2)
noncomputable def D (t : ℝ) : P := (-Real.sqrt t / 2, -1 / (4*Real.sqrt t))
noncomputable def speed0 (t : ℝ) := Real.sqrt (4*Real.sqrt t*(W t).1)
lemma W_cont : Continuous W := by unfold W; fun_prop
lemma W_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt W (D t) t := by
  have h := Real.hasDerivAt_sqrt (ne_of_gt ht)
  have h1 := (((hasDerivAt_id t).mul h).div_const 3).const_sub 1
  have h2 := h.neg.div_const 2
  convert h1.prodMk h2 using 1
  · rfl
  · apply Prod.ext
    · simp [D]
      have hs := Real.sq_sqrt ht.le
      have hp := Real.sqrt_pos.2 ht
      field_simp
      nlinarith
    · simp [D]
      ring
lemma W_low {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : (1/2 : ℝ) ≤ (W t).1 := by
  have h := Real.sqrt_le_sqrt ht'
  rw [Real.sqrt_one] at h
  dsimp [W]
  nlinarith [mul_le_mul_of_nonneg_left h ht]
lemma speed0_sq {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    speed0 t ^ 2 = 4*Real.sqrt t*(W t).1 := by
  exact Real.sq_sqrt (by have := W_low ht ht'; positivity)
lemma speed0_pos {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : 0 < speed0 t := by
  have := W_low ht.le ht'
  unfold speed0
  exact Real.sqrt_pos.2 (by positivity)
lemma speed0_cont : Continuous speed0 := by unfold speed0 W; fun_prop
lemma inv_sqrt_rpow {t : ℝ} (ht : 0 ≤ t) : (Real.sqrt t)⁻¹ = t ^ (-(1/2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg ht]
lemma invSqrt_int (a b : ℝ) : IntervalIntegrable (fun t => (Real.sqrt (t-1))⁻¹) volume a b := by
  have h : IntervalIntegrable (fun t : ℝ => t ^ (-(1/2) : ℝ)) volume (a-1) (b-1) :=
    intervalIntegrable_rpow' (by norm_num)
  have h' := h.comp_sub_right (c := 1)
  have h'' : IntervalIntegrable (fun t : ℝ => (t-1) ^ (-(1/2) : ℝ)) volume a b := by
    convert h' using 1 <;> ring
  have aux (s : Set ℝ) (hi : IntegrableOn (fun t : ℝ => (t-1) ^ (-(1/2) : ℝ)) s volume) :
      IntegrableOn (fun t => (Real.sqrt (t-1))⁻¹) s volume := by
    apply Integrable.mono hi
    · exact (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).measurable.inv.aestronglyMeasurable
    · exact ae_of_all _ (fun t => by
        by_cases hx : 0 ≤ t-1
        · rw [inv_sqrt_rpow hx]
        · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)])
  exact ⟨aux _ h''.1, aux _ h''.2⟩
lemma D_int (a b : ℝ) : IntervalIntegrable (fun t => D (t-1)) volume a b := by
  have h1 : IntervalIntegrable (fun t : ℝ => -Real.sqrt (t-1) / 2) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h2 := (invSqrt_int a b).const_mul (-1/4)
  have he : (fun t => D (t-1)) = fun t : ℝ => (-Real.sqrt (t-1) / 2, (-1/4)*(Real.sqrt (t-1))⁻¹) := by
    funext t
    apply Prod.ext <;> simp [D, div_eq_mul_inv] <;> ring
  rw [he]
  exact ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
noncomputable def C (x : ℝ) := if x ≤ 1 then 1 else speed0 (min (x-1) 1)
lemma C_pos (x : ℝ) : 0 < C x := by
  unfold C
  split
  · norm_num
  · exact speed0_pos (lt_min (by linarith) zero_lt_one) (min_le_right ..)
lemma C_left (x : ℝ) : ContinuousWithinAt C (Iic x) x := by
  by_cases hx : x ≤ 1
  · apply (continuousWithinAt_const (x := x) (s := Iic x) (b := (1 : ℝ))).congr
    · exact fun y hy => if_pos (hy.trans hx)
    · exact if_pos hx
  · apply ContinuousAt.continuousWithinAt
    apply (speed0_cont.comp ((continuous_id.sub continuous_const).min continuous_const)).continuousAt.congr
    filter_upwards [Ioi_mem_nhds (lt_of_not_ge hx)] with y hy
    exact (if_neg (not_le_of_gt (show 1 < y from hy))).symm
lemma sample_lim (x : ℝ) : Tendsto (fun d => sampledSpeed C d x) (nhdsWithin 0 (Ioi 0)) (nhds (C x)) := by
  let f := fun d : ℝ => (⌊x/d⌋ : ℤ)*d
  have he : ∀ᶠ d : ℝ in nhdsWithin 0 (Ioi 0), f d ∈ Iic x ∧ |f d - x| ≤ d := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    obtain ⟨h₁, h₂⟩ := grid_spec (show 0 < d from hd) x
    change f d ≤ x ∧ _
    change f d ≤ x at h₁
    refine ⟨h₁, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    dsimp [f] at *
    linarith [h₂]
  apply (C_left x).tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, he.mono (fun _ h => h.1)⟩
  apply Metric.tendsto_nhds.mpr
  intro e he'
  filter_upwards [he, (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) (Iio_mem_nhds he')] with d hd hd'
  rw [Real.dist_eq]
  exact hd.2.trans_lt hd'
lemma speed0_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : 2*Real.sqrt t ≤ speed0 t ^ 2 := by
  rw [speed0_sq ht ht']
  nlinarith [mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr (W_low ht ht'))]
lemma mesh_exists {ε : ℝ} (hε : 0 < ε) : ∃ (i : ℤ) (d s : ℝ), 0 < d ∧ d < ε ∧
    0 < s ∧ s < d ∧ s ≤ 1 ∧ (i:ℝ)*d = 1+s ∧ speed0 s = d / Real.pi := by
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  have hr' : r ≤ 1 := by norm_num [r]
  have hp := Real.pi_pos
  have hpr := speed0_pos hr hr'
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max ((1+r)/ε) (1+r)) ((1+r)/(Real.pi*speed0 r)))
  have hN : 1+r < (n:ℝ) := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hn)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hNε : (1+r)/ε < (n:ℝ) := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hn)
  let f := fun x : ℝ => speed0 x - (1+x)/((n:ℝ)*Real.pi)
  have hf : Continuous f := speed0_cont.sub ((continuous_const.add continuous_id).div_const _)
  have hf0 : f 0 < 0 := by
    dsimp [f, speed0]
    rw [Real.sqrt_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero, zero_sub]
    exact neg_neg_of_pos (by positivity)
  have hfr : 0 < f r := by
    dsimp [f]
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity)).2
    have h := (div_lt_iff₀ (mul_pos hp hpr)).1 ((le_max_right _ _).trans_lt hn)
    nlinarith [h]
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hr.le hf.continuousOn ⟨hf0.le, hfr.le⟩
  have hs0 : 0 < s := by
    have h := hs.1
    by_contra! hn'
    have he : s = 0 := le_antisymm hn' h
    rw [he] at hfs
    linarith
  have hs1 : s ≤ 1 := hs.2.trans hr'
  let d := (1+s)/(n:ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d < 1 := by
    apply (div_lt_iff₀ hn0).2
    linarith [hs.2]
  have hdε : d < ε := by
    apply (div_lt_iff₀ hn0).2
    have h := (div_lt_iff₀ hε).1 hNε
    linarith [hs.2]
  have hs_eq : speed0 s = d / Real.pi := by
    have h := sub_eq_zero.mp hfs
    rw [h, div_div]
  have hsd : s < d := by
    have h := speed0_lower hs0.le hs1
    rw [hs_eq] at h
    have hq : d/Real.pi ≤ d := (div_le_iff₀ hp).2 (by nlinarith [Real.pi_gt_three])
    have hq0 : 0 ≤ d/Real.pi := by positivity
    have hsqrt : s ≤ Real.sqrt s := by
      have h' := Real.sqrt_le_sqrt hs1
      rw [Real.sqrt_one] at h'
      nlinarith [Real.sq_sqrt hs0.le, mul_nonneg (Real.sqrt_nonneg s) (sub_nonneg.mpr h')]
    nlinarith [sq_le_sq₀ hq0 hd.le |>.2 hq, mul_pos hd (sub_pos.mpr hd1)]
  refine ⟨(n:ℤ), d, s, hd, hdε, hs0, hsd, hs1, ?_, hs_eq⟩
  push_cast
  dsimp [d]
  field_simp

noncomputable def Z (x : ℝ) : P :=
  if x ≤ 1 then F 1 (x-1) (1,0) else
  if x ≤ 2 then W (x-1) else F (1/speed0 1) (x-2) (W 1)
lemma Z_mid {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) : Z x = W (x-1) := by
  rcases eq_or_lt_of_le hx.1 with he | ht
  · subst x
    norm_num [Z, F_zero, W]
  · simp [Z, ht.not_ge, hx.2]
lemma Z_arc (x : ℝ) : Arc (rhs C Z) Z 1 x := by
  have hmid (t : ℝ) (ht : t ∈ Icc (1:ℝ) 2) : Arc (rhs C Z) Z 1 t := by
    apply Arc.localize ht.1 (z' := fun y => W (y-1)) (r' := fun y => D (y-1))
    · exact fun y hy => Z_mid ⟨hy.1, hy.2.trans ht.2⟩
    · intro y hy
      have h₀ : 0 < y-1 := by linarith [hy.1]
      have h₁ : y-1 ≤ 1 := by linarith [hy.2, ht.2]
      rw [rhs, Z_mid ⟨hy.1.le, hy.2.le.trans ht.2⟩, C, if_neg hy.1.not_ge, min_eq_left h₁]
      apply Prod.ext
      · rfl
      · change -((1/speed0 (y-1))^2) * (W (y-1)).1 = -1/(4*Real.sqrt (y-1))
        rw [div_pow, one_pow, speed0_sq h₀.le h₁]
        have := W_low h₀.le h₁
        have := Real.sqrt_pos.2 h₀
        field_simp
    · exact (W_cont.comp (continuous_id.sub continuous_const)).continuousOn
    · intro y hy
      have hd : HasDerivAt (fun t : ℝ => t-1) 1 y := by simpa using (hasDerivAt_id y).sub_const 1
      simpa [Function.comp_def] using (W_deriv (sub_pos.mpr hy.1)).scomp y hd
    · exact D_int 1 t
  by_cases hx : x ≤ 1
  · apply Arc.symm
    apply flow_arc hx (by norm_num : (1:ℝ) ≠ 0) (l := 1) (p := (1,0))
    · exact fun y hy => if_pos hy.2
    · intro y hy
      simp [C, hy.2.le]
  · by_cases hx' : x ≤ 2
    · exact hmid x ⟨(not_le.mp hx).le, hx'⟩
    · apply (hmid 2 ⟨by norm_num, le_rfl⟩).trans
      apply flow_arc (not_le.mp hx').le (one_div_ne_zero (speed0_pos zero_lt_one le_rfl).ne')
        (l := 2) (p := W 1)
      · intro y hy
        rcases eq_or_lt_of_le hy.1 with he | ht
        · subst y
          norm_num [Z, F_zero]
        · simp [Z, show ¬ y ≤ 1 by linarith, ht.not_ge]
      · intro y hy
        simp [C, show ¬ y ≤ 1 by linarith [hy.1], min_eq_right (show 1 ≤ y-1 by linarith [hy.1])]

lemma norm_R {k G : ℝ} (hG : 1 ≤ G) (hk : k^2 ≤ G) (p : P) : ‖R k p‖ ≤ G * ‖p‖ := by
  have hn : 0 ≤ ‖p‖ := norm_nonneg _
  rw [Prod.norm_def] at hn ⊢
  apply max_le
  · change ‖p.2‖ ≤ G * max ‖p.1‖ ‖p.2‖
    exact (le_max_right _ _).trans (le_mul_of_one_le_left hn hG)
  · simp only [R, norm_mul, norm_neg, Real.norm_eq_abs (k^2), abs_of_nonneg (sq_nonneg k)]
    exact mul_le_mul hk (le_max_left _ _) (norm_nonneg _) (by linarith)
lemma stability {z r : ℝ → P} {g : ℝ → ℝ} {b e : ℝ} (hb : 1 ≤ b) (he : b ≤ e)
    (hc : Continuous z) (ha : ∀ t, Arc r z b t)
    (hg : ∀ x y, IntervalIntegrable g volume x y) (hgpos : ∀ t, 0 ≤ g t)
    (hsmall : (∫ t in 1..e, g t) ≤ 1/8)
    (hr : ∀ t ∈ Icc b e, ‖r t‖ ≤ g t * ‖z t‖) (hinit : ‖z b‖ ≤ 1) :
    ‖z e - z b‖ ≤ 1/4 := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 he) hc.norm.continuousOn
  have hbound (x : ℝ) (hx : x ∈ Icc b e) : ‖z x - z b‖ ≤ (1/8) * ‖z m‖ := by
    rw [← (ha x).2]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
    calc
      (∫ t in b..x, ‖r t‖) ≤ ∫ t in b..x, g t * ‖z m‖ := by
        apply intervalIntegral.integral_mono_on hx.1 (ha x).1.norm ((hg b x).mul_const _)
        intro t ht
        have ht' : t ∈ Icc b e := ⟨ht.1, ht.2.trans hx.2⟩
        exact (hr t ht').trans (mul_le_mul_of_nonneg_left (hmax ht') (hgpos t))
      _ ≤ (1/8) * ‖z m‖ := by
        rw [intervalIntegral.integral_mul_const]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (integral_mono_interval hb hx.1 hx.2 (ae_of_all _ hgpos) (hg 1 e)).trans hsmall
  have hm' : ‖z m‖ ≤ 2 := by
    have ht' := norm_add_le (z m - z b) (z b)
    rw [sub_add_cancel] at ht'
    linarith [hbound m hm]
  linarith [hbound e ⟨he, le_rfl⟩]
noncomputable def G (t : ℝ) := 1 + (Real.sqrt (t-1))⁻¹
lemma G_int (a b : ℝ) : IntervalIntegrable G volume a b := intervalIntegrable_const.add (invSqrt_int a b)
lemma G_nonneg (t : ℝ) : 0 ≤ G t := by unfold G; positivity
lemma small_endpoint : ∃ e : ℝ, 1 < e ∧ e < 2 ∧ (∫ t in 1..e, G t) ≤ 1/8 := by
  have hc : Continuous (fun e => ∫ t in 1..e, G t) := continuous_primitive G_int 1
  obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 1)) (1/8) (by norm_num)
  let e : ℝ := 1+min (δ/2) (1/2)
  have he : 1 < e := by dsimp [e]; have := lt_min (half_pos hδ) (by norm_num : (0:ℝ) < 1/2); linarith
  have he' : e < 2 := by dsimp [e]; linarith [min_le_right (δ/2) (1/2)]
  have hdist : dist e 1 < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr he.le)]
    dsimp [e]
    linarith [min_le_left (δ/2) (1/2)]
  have h := hh hdist
  rw [integral_same, Real.dist_eq, sub_zero] at h
  exact ⟨e, he, he', (le_abs_self _).trans h.le⟩

lemma flow_pi {d : ℝ} (hd : 0 < d) (p : P) : F (1/(d/Real.pi)) d p = -p := by
  have hp := Real.pi_ne_zero
  have he : (1/(d/Real.pi))*d = Real.pi := by field_simp
  unfold F
  rw [he]
  apply Prod.ext <;> simp
lemma pi_init (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖-F 1 s (1,0)‖ ≤ 1 ∧ (-F 1 s (1,0)).1 ≤ -1/2 := by
  constructor
  · simp [F, Prod.norm_def, Real.norm_eq_abs, Real.abs_cos_le_one, Real.abs_sin_le_one]
  · have h := Real.one_sub_sq_div_two_le_cos (x := s)
    simp [F]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]
lemma post_bound {d t : ℝ} {i : ℤ} (hd : 0 < d) (hi : 1 < (i : ℝ)*d) (ht : ((i : ℝ)+1)*d ≤ t)
    (ht' : t ≤ 2) : (1 / sampledSpeed C d t)^2 ≤ G t := by
  let j := ⌊t/d⌋
  let u := (j : ℝ)*d - 1
  have hj : i+1 ≤ j := Int.le_floor.mpr ((le_div_iff₀ hd).mpr (by push_cast; exact ht))
  have hji : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hdiff : (i : ℝ)*d+d ≤ (j : ℝ)*d := by
    linarith [mul_le_mul_of_nonneg_right hji hd.le]
  obtain ⟨ht₁, ht₂⟩ := grid_spec hd t
  change (j : ℝ)*d ≤ t at ht₁
  change t < ((j : ℝ)+1)*d at ht₂
  have hu : 0 < u := by dsimp [u]; linarith
  have hu' : u ≤ 1 := by dsimp [u]; linarith
  have htu : t-1 ≤ 4*u := by dsimp [u]; linarith
  have hroot := Real.sqrt_le_sqrt htu
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt (4:ℝ) = 2 by norm_num] at hroot
  have hroot' := hroot.trans (speed0_lower hu.le hu')
  have htpos : 0 < t-1 := by linarith
  have hrootpos := Real.sqrt_pos.2 htpos
  have hden : 0 < speed0 u ^ 2 := hrootpos.trans_le hroot'
  have hC : C ((j : ℝ)*d) = speed0 u := by
    unfold C
    rw [if_neg (by dsimp [u] at hu; linarith), min_eq_left hu']
  change (1 / C ((j : ℝ)*d))^2 ≤ G t
  rw [hC, div_pow, one_pow, one_div]
  have h := inv_le_inv₀ hden hrootpos |>.mpr hroot'
  dsimp [G]
  linarith
lemma after_flip {d s : ℝ} {i : ℤ} (hs : 0 < s) (hsd : s < d) (hs1 : s ≤ 1)
    (hi : (i : ℝ)*d = 1+s) (hphase : speed0 s = d/Real.pi) (hd : 0 < d) :
    Zmesh C d 1 (1,0) (((i : ℝ)+1)*d) = -F 1 s (1,0) := by
  have hc (x : ℝ) := (C_pos x).ne'
  have ha : ((i-1 : ℤ) : ℝ)*d = 1+s-d := by push_cast; linarith
  have hb : (((i-1 : ℤ) : ℝ)+1)*d = 1+s := by push_cast; ring_nf at hi ⊢; exact hi
  have h₁ := Zmesh_from hc hd (i-1) 1 (1+s) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hC₁ : C (((i-1 : ℤ) : ℝ)*d) = 1 := by rw [C, if_pos (by linarith)]
  rw [hC₁, div_one, Zmesh_init hc, show 1+s-1=s by ring] at h₁
  have h₂ := Zmesh_from hc hd i (1+s) (((i : ℝ)+1)*d) hi.le
    (by linarith) (by linarith) le_rfl
  have hC₂ : C ((i : ℝ)*d) = speed0 s := by
    rw [hi, C, if_neg (by linarith), show 1+s-1=s by ring, min_eq_left hs1]
  rw [hC₂, hphase, show ((i : ℝ)+1)*d-(1+s)=d by linarith, flow_pi hd, h₁] at h₂
  exact h₂
lemma end_neg {z : ℝ → P} {b e : ℝ} (hb : (z b).1 ≤ -1/2) (hd : ‖z e - z b‖ ≤ 1/4) :
    (z e).1 ≤ -1/4 := by
  have h₁ : |(z e).1 - (z b).1| ≤ ‖z e - z b‖ := le_max_left _ _
  linarith [le_abs_self ((z e).1 - (z b).1)]
lemma no_lim {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ ε > 0, ∃ d, 0 < d ∧ d < ε ∧ f d ≤ -1/4)
    (hl : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds L)) : False := by
  have hev := hl (Ioi_mem_nhds hL)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨d, hd, hd', hv⟩ := hf ε hε
  have hp := hsub (show d ∈ Metric.ball 0 ε ∩ Ioi 0 from
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd] using hd', hd⟩)
  change 0 < f d at hp
  linarith
lemma bad_mesh {e : ℝ} (he : 1 < e) (he' : e < 2) (hg : (∫ t in 1..e, G t) ≤ 1/8)
    (ε : ℝ) (hε : 0 < ε) : ∃ d, 0 < d ∧ d < ε ∧ (Zmesh C d 1 (1,0) e).1 ≤ -1/4 := by
  obtain ⟨i, d, s, hd, hd', hs, hsd, hs1, hi, hp⟩ :=
    mesh_exists (lt_min hε (half_pos (sub_pos.mpr he)))
  let b := ((i : ℝ)+1)*d
  let z := Zmesh C d 1 (1,0)
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hbe : b ≤ e := by
    have hd'' := hd'.trans_le (min_le_right ε ((e-1)/2))
    dsimp [b]
    linarith
  have harc := Zmesh_arcs (fun x => (C_pos x).ne') hd 1 (1,0)
  have hflip : z b = -F 1 s (1,0) := after_flip hs hsd hs1 hi hp hd
  have hinit : ‖z b‖ ≤ 1 ∧ (z b).1 ≤ -1/2 := by rw [hflip]; exact pi_init s hs.le hs1
  have hstab := stability hb hbe (cont_of_arc (harc b)) (harc b) G_int G_nonneg hg
    (fun t ht => norm_R (show 1 ≤ G t from le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (post_bound hd (by linarith) ht.1 (ht.2.trans he'.le)) (z t)) hinit.1
  exact ⟨d, hd, hd'.trans_le (min_le_left _ _), end_neg hinit.2 hstab⟩
end WaveCounter

open WaveCounter

theorem OMA.solution : type_of% @OMA.S_mo_334739.main := by
  intro h
  have hc (x : ℝ) := (C_pos x).ne'
  have hz0 : Z 1 = (1,0) := by simp [Z, F_zero]
  have hm (d : ℝ) (hd : 0 < d) :
      IsSolution (sampledSpeed C d) 1 1 (liftP (Z 1)) (liftP ∘ Zmesh C d 1 (1,0)) := by
    have hs := lift_sol (Zmesh_arcs hc hd 1 (1,0) 1)
    simpa only [Zmesh_init hc, hz0] using hs
  obtain ⟨e, he, he', hg⟩ := small_endpoint
  have hl := h C 1 1 (liftP (Z 1)) (liftP ∘ Z) (fun d => liftP ∘ Zmesh C d 1 (1,0))
    hc sample_lim (lift_sol Z_arc) hm e
  have hl' : Tendsto (fun d => (Zmesh C d 1 (1,0) e).1) (nhdsWithin 0 (Ioi 0)) (nhds (Z e).1) := by
    simpa [liftP, Function.comp_def] using (Complex.continuous_re.tendsto _).comp hl
  have hp : 0 < (Z e).1 := by
    rw [Z_mid ⟨he.le, he'.le⟩]
    have := W_low (show 0 ≤ e-1 by linarith) (show e-1 ≤ 1 by linarith)
    linarith
  exact no_lim hp (bad_mesh he he' hg) hl'
