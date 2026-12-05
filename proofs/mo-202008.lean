import OMAStatements.S_mo_202008

open Set MeasureTheory OMA.S_mo_202008
open scoped ENNReal

namespace CubicProof

noncomputable abbrev C (x : ℝ) := x ^ ((1 : ℝ) / 3)
noncomputable abbrev L (s : Set ℝ) (g : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ x in s, ENNReal.ofReal (g x)
noncomputable abbrev D (B u : ℝ) := (u^3 - 1)^2 + 4 * B * u^3
noncomputable abbrev P (B x : ℝ) := (x - 1) * ((x + 3) * x^2 - 4 * B)
noncomputable abbrev J (B : ℝ) := L (Ioi 0) (fun u => u / Real.sqrt (D B u))
noncomputable abbrev K (B : ℝ) := L (Ioi 1) (fun x => 1 / Real.sqrt (P B x))
noncomputable abbrev F (A B t : ℝ) := t / C ((t^3 + A) * (t^3 + B)^2)
noncomputable abbrev I (a b : ℝ) := ∫ t in Ioi (0 : ℝ), integrand (a,b) t

lemma cube_C {x : ℝ} (hx : 0 ≤ x) : C x ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma c_deriv {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) (hp : 0 < f x) :
    HasDerivAt (fun t => C (f t)) (d / (3 * C (f x)^2)) x := by
  have H := hf.rpow_const (p := (1 : ℝ) / 3) (Or.inl hp.ne')
  convert H using 1
  rw [show (1 : ℝ) / 3 - 1 = -((1 : ℝ) / 3 * 2) by ring,
    Real.rpow_neg hp.le, Real.rpow_mul hp.le, Real.rpow_two]
  have Hn : C (f x) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  field_simp

lemma cv {f d g k : ℝ → ℝ} {s v : Set ℝ} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, HasDerivAt f (d x) x) (hi : InjOn f s) (hv : f '' s = v)
    (hk : ∀ x ∈ s, |d x| * g (f x) = k x) : L v g = L s k := by
  rw [← hv, L, lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun x hx => (hf x hx).hasDerivWithinAt) hi]
  apply setLIntegral_congr_fun hs
  intro x hx
  change ENNReal.ofReal |d x| * ENNReal.ofReal (g (f x)) = ENNReal.ofReal (k x)
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hk x hx]

lemma Lmul {c : ℝ} (hc : 0 ≤ c) (s : Set ℝ) (g : ℝ → ℝ) :
    L s (fun x => c*g x) = ENNReal.ofReal c * L s g := by
  simp only [L, ENNReal.ofReal_mul hc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma str {f d : ℝ → ℝ} {a : ℝ} (hd : ∀ x > a, HasDerivAt f (d x) x)
    (hp : ∀ x > a, 0 < d x) : StrictMonoOn f (Ioi a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi a)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(hd x hx).deriv]
    exact hp x hx

lemma ray {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Ici a)) (hb : f a = b)
    (hlo : ∀ x > a, b < f x) (hhi : ∀ y > b, ∃ x > a, y ≤ f x) :
    f '' Ioi a = Ioi b := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hlo x hx
  · intro hy
    obtain ⟨x, hx, hyx⟩ := hhi y hy
    have hc : ContinuousOn f (Icc a x) := hf.mono fun _ ht => ht.1
    have hh : y ∈ Icc (f a) (f x) := ⟨by rw [hb]; exact le_of_lt hy, hyx⟩
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc hx.le hc hh
    have hl : a < z := lt_of_le_of_ne hz.1 (by intro he; subst z; simp [hb] at hy)
    exact ⟨z, hl, rfl⟩

lemma Dpos {B u : ℝ} (hB : 0 < B) (hu : 0 < u) : 0 < D B u := by positivity

lemma first {B : ℝ} (hB : 0 < B) : L (Ioi 0) (F 1 B) = J B := by
  let q : ℝ → ℝ := fun t => t^3 * (t^3 + 1) / (t^3 + B)
  let N : ℝ → ℝ := fun t => t^6 + 2 * B * t^3 + B
  let u : ℝ → ℝ := fun t => C (q t)
  let d : ℝ → ℝ := fun t => t^2 * N t / ((t^3+B)^2 * (u t)^2)
  have qp (t : ℝ) (ht : 0 < t) : 0 < q t := by dsimp [q]; positivity
  have up (t : ℝ) (ht : 0 < t) : 0 < u t := Real.rpow_pos_of_pos (qp t ht) _
  have uc (t : ℝ) (ht : 0 < t) : (u t)^3 = q t := cube_C (qp t ht).le
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt u (d t) t := by
    have hT := (hasDerivAt_id t).pow 3
    have htB : t^3 + B ≠ 0 := by positivity
    have H := c_deriv ((hT.mul (hT.add_const 1)).div (hT.add_const B) htB) (qp t ht)
    convert H using 1
    dsimp [d, N, u, q, id]
    have hU := (up t ht).ne'
    change _ = _ / (3 * (u t)^2)
    dsimp [d, N]
    field_simp; ring
  have dp (t : ℝ) (ht : 0 < t) : 0 < d t := by
    have := up t ht
    dsimp [d, N]; positivity
  have hi : u '' Ioi 0 = Ioi 0 := by
    refine ray (f := u) ?_ (by simp [u, q]) up ?_
    · have hq : ContinuousOn q (Ici 0) := by
        apply ((continuous_id.pow 3).mul ((continuous_id.pow 3).add continuous_const)).continuousOn.div
          (((continuous_id.pow 3).add continuous_const).continuousOn)
        intro t ht
        change 0 ≤ t at ht
        change t^3 + B ≠ 0
        positivity
      exact hq.rpow_const (p := (1 : ℝ)/3) (fun _ _ => Or.inr (by norm_num))
    · intro y hy
      let t := C (y^3 + B + 1)
      have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
      have ht3 : t^3 = y^3 + B + 1 := cube_C (by positivity)
      refine ⟨t, ht, ?_⟩
      by_contra! hn
      have hlt := pow_lt_pow_left₀ hn (up t ht).le (by decide : 3 ≠ 0)
      rw [uc t ht] at hlt
      have hh : y^3 ≤ q t := by
        have hden : 0 < t^3+B := by positivity
        dsimp [q]
        apply (le_div_iff₀ hden).2
        rw [ht3]
        nlinarith [sq_nonneg B, mul_nonneg hB.le (pow_nonneg hy.le 3), pow_nonneg hy.le 3]
      exact (not_lt_of_ge hh) hlt
  symm
  apply cv measurableSet_Ioi hd (str hd dp).injOn hi
  intro t ht
  change 0 < t at ht
  have hT : 0 < t^3 + B := by positivity
  have hN : 0 < N t := by dsimp [N]; positivity
  have hU := up t ht
  have hR : Real.sqrt (D B (u t)) = N t / (t^3+B) := by
    rw [← Real.sqrt_sq (div_nonneg hN.le hT.le)]
    congr 1
    dsimp [D]
    rw [uc t ht]
    dsimp [q, N]
    field_simp; ring
  have hC : C ((t^3+1)*(t^3+B)^2) = u t * (t^3+B) / t := by
    have h1 : 0 < C ((t^3+1)*(t^3+B)^2) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < u t * (t^3+B) / t := by positivity
    apply (pow_left_inj₀ h1.le h2.le (by decide : 3 ≠ 0)).1
    rw [cube_C (by positivity), div_pow, mul_pow, uc t ht]
    dsimp [q]
    field_simp
  dsimp [F]
  rw [abs_of_pos (dp t ht), hR, hC]
  dsimp [d]
  field_simp

lemma reflect {B : ℝ} (hB : 0 < B) :
    L (Ioo 0 1) (fun u => u / Real.sqrt (D B u)) = L (Ioi 1) (fun u => 1 / Real.sqrt (D B u)) := by
  have him : (fun u : ℝ => u⁻¹) '' Ioi 1 = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      change 1 < u at hu
      exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hu⟩
    · rintro ⟨hy, hy'⟩
      refine ⟨y⁻¹, ?_, inv_inv y⟩
      exact (one_lt_inv₀ hy).2 hy'
  apply cv measurableSet_Ioi (d := fun u => -(u^2)⁻¹)
    (fun u hu => hasDerivAt_inv (by have : 1 < u := hu; positivity)) inv_injective.injOn him
  intro u hu
  change 1 < u at hu
  have up : 0 < u := by linarith
  have hD := Dpos hB up
  have hr : Real.sqrt (D B u⁻¹) = Real.sqrt (D B u) / u^3 := by
    have he : Real.sqrt (u^6) = u^3 := by
      rw [show u^6 = (u^3)^2 by ring, Real.sqrt_sq (by positivity)]
    calc
      _ = Real.sqrt (D B u / u^6) := by
        congr 1
        dsimp [D]
        field_simp; ring
      _ = _ := by rw [Real.sqrt_div hD.le, he]
  have H : 0 < Real.sqrt (D B u) := Real.sqrt_pos.2 hD
  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (u^2)⁻¹), hr]
  field_simp

lemma collapse {B : ℝ} (hB : 0 < B) : J B = K (1-B) := by
  have hs : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.2 fun _ hx hy => (not_lt_of_ge hx.2) hy
  have ha : L (Ioc 0 1) (fun u => u / Real.sqrt (D B u)) = L (Ioo 0 1) (fun u => u / Real.sqrt (D B u)) := by
    simp only [L, restrict_Ioo_eq_restrict_Ioc]
  have hc : J B = L (Ioi 1) (fun u => (u+1) / Real.sqrt (D B u)) := by
    have hu : J B = L (Ioc 0 1) (fun u => u / Real.sqrt (D B u)) +
        L (Ioi 1) (fun u => u / Real.sqrt (D B u)) := by
      rw [J, L, ← hs, lintegral_union measurableSet_Ioi hd]
    rw [hu, ha, reflect hB, add_comm]
    have hm : Measurable (fun u => ENNReal.ofReal (u / Real.sqrt (D B u))) := by
      apply ENNReal.measurable_ofReal.comp
      dsimp only [D]
      fun_prop
    simp only [L]
    rw [← lintegral_add_left hm]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change 1 < u at hu
    change ENNReal.ofReal (u / Real.sqrt (D B u)) + ENNReal.ofReal (1 / Real.sqrt (D B u)) = _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
  let w : ℝ → ℝ := fun u => u + u⁻¹ - 1
  let d : ℝ → ℝ := fun u => 1 - (u^2)⁻¹
  have hdw (u : ℝ) (hu : 1 < u) : HasDerivAt w (d u) u := by
    simpa [w, d, sub_eq_add_neg] using ((hasDerivAt_id u).add (hasDerivAt_inv (by positivity : u ≠ 0))).sub_const 1
  have hdp (u : ℝ) (hu : 1 < u) : 0 < d u := by
    dsimp [d]
    have H : 1 < u^2 := by nlinarith
    linarith [inv_lt_one_of_one_lt₀ H]
  have hw : w '' Ioi 1 = Ioi 1 := by
    refine ray ?_ (by norm_num [w]) ?_ ?_
    · exact ((continuous_id.continuousOn.add (continuousOn_id.inv₀ fun x hx => by
        have : 1 ≤ x := hx; positivity)).sub continuousOn_const)
    · intro u hu
      dsimp [w]
      have h0 : 0 < u := by linarith
      have he : u + u⁻¹ - 1 - 1 = (u-1)^2/u := by field_simp; ring
      rw [← sub_pos, he]
      exact div_pos (pow_pos (sub_pos.2 hu) _) h0
    · intro y hy
      refine ⟨y+1, by linarith, ?_⟩
      dsimp [w]
      linarith [inv_pos.mpr (by linarith : 0 < y+1)]
  rw [hc]
  symm
  apply cv measurableSet_Ioi hdw (str hdw hdp).injOn hw
  intro u hu
  change 1 < u at hu
  have up : 0 < u := by linarith
  have hD := Dpos hB up
  have HR : Real.sqrt (P (1-B) (w u)) = ((u-1)/u^2) * Real.sqrt (D B u) := by
    rw [← Real.sqrt_sq (show 0 ≤ (u-1)/u^2 by positivity), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    dsimp [P, w, D]
    field_simp; ring
  have H : 0 < Real.sqrt (D B u) := Real.sqrt_pos.2 hD
  have hu1 : u - 1 ≠ 0 := by linarith
  rw [abs_of_pos (hdp u hu), HR]
  dsimp [d]
  field_simp; ring

noncomputable abbrev S (p : ℝ) := 1 + 2*p
noncomputable abbrev E (p x : ℝ) := x^2+x*p+p^2
noncomputable abbrev T (p x : ℝ) := x^3+3*p*x^2+(3*p^2-3*p)*x-3*p^2-p^3
noncomputable abbrev G (p x : ℝ) := 1+(x-p)^2*(x-1)/(E p x*S p)
noncomputable abbrev Gd (p x : ℝ) := (x-p)*T p x/((E p x)^2*S p)
noncomputable abbrev Q (p : ℝ) := 1-((1-p)/S p)^3

lemma Ep {p x : ℝ} (hx : 0 < x) : 0 < E p x := by
  have H : 0 < x^2 := by positivity
  dsimp [E]
  nlinarith [sq_nonneg (x + 2*p)]

lemma Tp {p x : ℝ} (hp : -(1/2) < p) (hp' : p < 1) (hx : 1 < x) : 0 < T p x := by
  have ha : 0 < 1 + p + p^2 := by nlinarith [sq_nonneg (2*p+1)]
  have hb : 0 < 1 + p := by linarith
  have hc : 0 < 1-p^3 := by
    rw [show 1-p^3 = (1-p)*(1+p+p^2) by ring]
    positivity
  rw [show T p x = (x-1)^3 + 3*(1+p)*(x-1)^2 + 3*(1+p+p^2)*(x-1) + (1-p^3) by dsimp [T]; ring]
  positivity

lemma Ppos {q x : ℝ} (hq : q < 1) (hx : 1 < x) : 0 < P q x := by
  have H : 4 ≤ (x+3)*x^2 := by
    calc
      4 = 4 * 1 := by ring
      _ ≤ (x+3)*x^2 := by gcongr <;> nlinarith
  exact mul_pos (sub_pos.2 hx) (by linarith)

lemma G_deriv {p x : ℝ} (hs : 0 < S p) (hx : 1 < x) : HasDerivAt (G p) (Gd p x) x := by
  have hE : 0 < E p x := Ep (by linarith)
  have h := hasDerivAt_id x
  have hN := ((h.sub_const p).pow 2).mul (h.sub_const 1)
  have hM := (((h.pow 2).add (h.mul_const p)).add_const (p^2)).mul_const (S p)
  have H := (hN.div hM (mul_ne_zero hE.ne' hs.ne')).const_add 1
  convert H using 1 <;> try rfl
  norm_num only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one, one_mul]
  change (x-p)*T p x/((E p x)^2*S p) =
    ((2*(x-p)*(x-1)+(x-p)^2)*(E p x*S p)-(x-p)^2*(x-1)*((2*x+p)*S p)) / (E p x*S p)^2
  have aux (n m e s : ℝ) (he : e ≠ 0) (hs : s ≠ 0) (h : n*s = m) :
      n/(e^2*s) = m/(e*s)^2 := by rw [← h]; field_simp
  apply aux _ _ _ _ hE.ne' hs.ne'
  dsimp only [E, T]
  ring

lemma clearP (v e s p : ℝ) (he : e ≠ 0) (hs : s ≠ 0) :
    P (1-((1-p)/s)^3) (1+v/(e*s)) * (e*s)^4 =
      v * ((e*s+v+3*(e*s))*(e*s+v)^2 - 4*e^3*(s^3-(1-p)^3)) := by
  dsimp only [P]
  field_simp; ring

lemma clearD (v e s w : ℝ) (he : e ≠ 0) (hs : s ≠ 0) :
    (v/(e^2*s)/s)^2 * w * (e*s)^4 = v^2*w := by
  field_simp

set_option maxHeartbeats 2000000 in
lemma idSquare {p x : ℝ} (hs : 0 < S p) (hx : 1 < x) :
    P (Q p) (G p x) = (Gd p x / S p)^2 * P (p^3) x := by
  have hE : E p x ≠ 0 := (Ep (by linarith : 0 < x)).ne'
  apply mul_right_cancel₀ (pow_ne_zero 4 (mul_ne_zero hE hs.ne'))
  dsimp only [Q, G, Gd]
  rw [clearP _ _ _ _ hE hs.ne', clearD _ _ _ _ hE hs.ne']
  dsimp only [E, S, T, P]
  ring

lemma G_big {p y : ℝ} (hp : -(1/2) < p) (hp' : p < 1) (hy : 1 < y) :
    ∃ x > 1, y ≤ G p x := by
  have hs : 0 < S p := by dsimp [S]; linarith
  let x := 12*S p*y+2
  have hx : 2 < x := by dsimp [x]; nlinarith [mul_pos hs (show 0 < y by linarith)]
  have hE : 0 < E p x := Ep (by linarith)
  refine ⟨x, by linarith, ?_⟩
  have h1 : x^2/4 ≤ (x-p)^2 := by
    have H : x/2 ≤ x-p := by linarith
    nlinarith [sq_nonneg (x-p-x/2), mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.2 H)]
  have h2 : E p x ≤ 3*x^2 := by
    have hxp : 0 ≤ x-p := by linarith
    have hpx : 0 ≤ x+p := by linarith
    dsimp [E]
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) hxp, mul_nonneg hxp hpx]
  have h3 : 12*S p*(y-1) ≤ x-1 := by
    dsimp [x]; nlinarith
  have hc : (y-1)*(E p x*S p) ≤ (x-p)^2*(x-1) := by
    calc
      _ ≤ (y-1)*(3*x^2*S p) := by gcongr
      _ = (12*S p*(y-1)) * (x^2/4) := by ring
      _ ≤ (x-1)*(x^2/4) := by gcongr
      _ ≤ _ := by rw [mul_comm (x-1)]; gcongr; linarith
  have hh := (le_div_iff₀ (mul_pos hE hs)).2 hc
  dsimp [G]
  linarith

lemma cubic (p : ℝ) (hp : -(1/2) < p) (hp' : p < 1) :
    K (Q p) = ENNReal.ofReal (S p) * K (p^3) := by
  have hs : 0 < S p := by dsimp [S]; linarith
  have dp (x : ℝ) (hx : 1 < x) : 0 < Gd p x := by
    have hE : 0 < E p x := Ep (by linarith)
    have hT := Tp hp hp' hx
    have hxp : 0 < x-p := by linarith
    dsimp only [Gd]
    positivity
  have him : G p '' Ioi 1 = Ioi 1 := by
    refine ray ?_ (by simp [G]) ?_ (fun _ hy => G_big hp hp' hy)
    · try dsimp only [G]
      apply continuousOn_const.add
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      have : 1 ≤ x := hx
      exact (mul_pos (Ep (by linarith)) hs).ne'
    · intro x hx
      have hE : 0 < E p x := Ep (by linarith)
      have hxp : 0 < x-p := by linarith
      try dsimp [G]
      have H : 0 < (x-p)^2*(x-1)/(E p x*S p) := by positivity
      linarith
  rw [← Lmul hs.le]
  apply cv measurableSet_Ioi (fun x hx => G_deriv hs hx) (str (fun _ hx => G_deriv hs hx) dp).injOn him
  intro x hx
  change 1 < x at hx
  have hdp := dp x hx
  have hp3 : p^3 < 1 := by nlinarith [mul_pos (sub_pos.2 hp') (show 0 < 1+p+p^2 by nlinarith [sq_nonneg (2*p+1)])]
  have hR : 0 < Real.sqrt (P (p^3) x) := Real.sqrt_pos.2 (Ppos hp3 hx)
  rw [abs_of_pos hdp, idSquare hs hx, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hdp.le hs.le)]
  have alg (v r s : ℝ) (hv : v ≠ 0) (hr : r ≠ 0) (hs' : s ≠ 0) :
      v * (1 / (v/s*r)) = s * (1/r) := by field_simp
  exact alg _ _ _ hdp.ne' hR.ne' hs.ne'

lemma normL {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    L (Ioi 0) (F (a^3) (b^3)) = ENNReal.ofReal a⁻¹ * L (Ioi 0) (F 1 ((b/a)^3)) := by
  rw [← Lmul (inv_nonneg.2 ha.le)]
  have him : (fun x : ℝ => a*x) '' Ioi 0 = Ioi 0 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact mul_pos ha hx
    · intro hy
      have : 0 < y := hy
      exact ⟨y/a, show 0 < y/a by positivity, by field_simp⟩
  apply cv measurableSet_Ioi (d := fun _ => a)
    (fun x _ => by simpa using (hasDerivAt_id x).const_mul a)
    (fun _ _ _ _ h => mul_left_cancel₀ ha.ne' h) him
  intro x hx
  change 0 < x at hx
  have hC : C (((a*x)^3+a^3)*((a*x)^3+b^3)^2) = a^3 * C ((x^3+1)*(x^3+(b/a)^3)^2) := by
    have h1 : 0 < C (((a*x)^3+a^3)*((a*x)^3+b^3)^2) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < C ((x^3+1)*(x^3+(b/a)^3)^2) := Real.rpow_pos_of_pos (by positivity) _
    apply (pow_left_inj₀ h1.le (by positivity) (by decide : 3 ≠ 0)).1
    rw [cube_C (by positivity), mul_pow (a^3), cube_C (by positivity)]
    field_simp
  dsimp [F]
  rw [abs_of_pos ha, hC]
  have h2 : C ((x^3+1)*(x^3+(b/a)^3)^2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp

lemma measF (A B : ℝ) : Measurable (F A B) := by
  apply measurable_id.div
  exact (Real.continuous_rpow_const (q := (1 : ℝ)/3) (by norm_num)).measurable.comp (by fun_prop)

lemma asL {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    I a b = (L (Ioi 0) (F (a^3) (b^3))).toReal := by
  change (∫ t in Ioi (0 : ℝ), F (a^3) (b^3) t) = _
  apply integral_eq_lintegral_of_nonneg_ae
  · apply (ae_restrict_iff' measurableSet_Ioi).2
    exact Filter.Eventually.of_forall fun t ht => by
      change 0 < t at ht
      exact div_nonneg ht.le (Real.rpow_nonneg (by positivity) _)
  · exact (measF _ _).aestronglyMeasurable

lemma conversion (B : ℝ) (hB : 0 < B) : L (Ioi 0) (F 1 B) = K (1-B) :=
  (first hB).trans (collapse hB)

lemma oneStep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    I a b = I ((a+2*b)/3) (C ((a^2+a*b+b^2)*b/3)) := by
  let A := (a+2*b)/3
  let B := C ((a^2+a*b+b^2)*b/3)
  let c := b/a
  let p := (1-c)/S c
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hc : 0 < c := by dsimp [c]; positivity
  have hS : 0 < S c := by dsimp [S]; positivity
  have hSp : S p = 3/S c := by dsimp [p, S]; field_simp; ring
  have hp : -(1/2) < p := by
    have : 0 < S p := hSp ▸ (by positivity : 0 < 3/S c)
    dsimp [S] at this
    linarith
  have hp' : p < 1 := by
    apply (div_lt_iff₀ hS).2
    dsimp [S]; linarith
  have hQ : Q p = 1-c^3 := by
    have h : (1-p)/S p = c := by rw [hSp]; dsimp [p, S]; field_simp; ring
    dsimp [Q]; rw [h]
  have hP : 1-(B/A)^3 = p^3 := by
    have h : p = (a-b)/(a+2*b) := by
      dsimp [p, c, S]
      have h0 : a+2*b ≠ 0 := by positivity
      field_simp
    rw [h, div_pow, show B^3 = (a^2+a*b+b^2)*b/3 from cube_C (by positivity)]
    dsimp [A]
    have h0 : a+2*b ≠ 0 := by positivity
    field_simp; ring
  have hco : a⁻¹ * S p = A⁻¹ := by
    rw [hSp]; dsimp [A, S, c]
    have h0 : a+2*b ≠ 0 := by positivity
    field_simp
  change I a b = I A B
  rw [asL ha hb, asL hA hB, normL ha hb, normL hA hB]
  congr 1
  change ENNReal.ofReal a⁻¹ * L (Ioi 0) (F 1 (c^3)) = _
  rw [conversion _ (by positivity : 0 < c^3), conversion _ (by positivity : 0 < (B/A)^3),
    ← hQ, cubic p hp hp', hP, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), hco]

lemma intF {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : IntegrableOn (F A B) (Ioi 0) := by
  have hCont : ContinuousOn (F A B) (Icc 0 1) := by
    apply continuousOn_id.div
    · exact ((Real.continuous_rpow_const (q := (1 : ℝ)/3) (by norm_num)).comp
        (by fun_prop : Continuous (fun t : ℝ => (t^3+A)*(t^3+B)^2))).continuousOn
    · intro t ht
      have h0 : 0 ≤ t := ht.1
      exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hnear : IntegrableOn (F A B) (Ioc 0 1) :=
    (hCont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn (F A B) (Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) zero_lt_one).mono' (measF A B).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hprod : 0 < (t^3+A)*(t^3+B)^2 := by positivity
    have hc : 0 < C ((t^3+A)*(t^3+B)^2) := Real.rpow_pos_of_pos hprod _
    have hle : t^3 ≤ C ((t^3+A)*(t^3+B)^2) := by
      apply le_of_not_gt
      intro hn
      have hlt := pow_lt_pow_left₀ hn hc.le (by decide : 3 ≠ 0)
      rw [cube_C hprod.le] at hlt
      apply (not_lt_of_ge ?_) hlt
      calc
        (t^3)^3 = t^3 * (t^3)^2 := by ring
        _ ≤ (t^3+A)*(t^3+B)^2 := by gcongr <;> linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0.le hc.le)]
    calc
      F A B t ≤ t / t^3 := div_le_div_of_nonneg_left ht0.le (by positivity) hle
      _ = t ^ (-2 : ℝ) := by
        rw [Real.rpow_neg ht0.le, Real.rpow_two]
        field_simp
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hnear.union htail

lemma posStep (s : ℝ × ℝ) (hs : 0 < s.1 ∧ 0 < s.2) :
    0 < (cubicStep s).1 ∧ 0 < (cubicStep s).2 := by
  rcases hs with ⟨h₁, h₂⟩
  unfold cubicStep
  constructor
  · dsimp only
    positivity
  · exact Real.rpow_pos_of_pos (by positivity) _

lemma itpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < ((cubicStep^[n]) (a,b)).1 ∧ 0 < ((cubicStep^[n]) (a,b)).2 := by
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact posStep _ ih

end CubicProof

theorem OMA.solution : type_of% @OMA.S_mo_202008.main := by
  intro a b ha hb n
  dsimp only
  obtain ⟨hp,hq⟩ := CubicProof.itpos ha hb n
  obtain ⟨hr,hs⟩ := CubicProof.itpos ha hb (n+1)
  refine ⟨CubicProof.intF (pow_pos hp _) (pow_pos hq _), CubicProof.intF (pow_pos hr _) (pow_pos hs _), ?_⟩
  rw [Function.iterate_succ_apply']
  exact CubicProof.oneStep hp hq