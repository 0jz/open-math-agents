import OMAStatements.S_mo_313840

open Set MeasureTheory intervalIntegral OMA.S_mo_313840

namespace SpringProof

lemma response (a q : ℂ) :
    ∃ R : (ℝ → ℂ) → ℝ → ℂ,
      (∀ f, R f 0 = q) ∧
      (∀ f, Continuous f → ∀ t, HasDerivAt (R f) (a * R f t + f t) t) ∧
      (∀ f g T, 0 ≤ T → EqOn f g (Iic T) → EqOn (R f) (R g) (Iic T)) := by
  let E : ℝ → ℂ := fun t => NormedSpace.exp (t • a)
  let D : ℝ → ℂ := fun t => NormedSpace.exp (t • (-a))
  let R : (ℝ → ℂ) → ℝ → ℂ := fun f t => E t * (q + ∫ s in (0 : ℝ)..t, D s * f s)
  have hE (t : ℝ) : HasDerivAt E (a * E t) t := hasDerivAt_exp_smul_const' a t
  have hD (t : ℝ) : HasDerivAt D ((-a) * D t) t := hasDerivAt_exp_smul_const' (-a) t
  have hd (t : ℝ) : E t * D t = 1 := by
    change NormedSpace.exp (t • a) * NormedSpace.exp (t • (-a)) = 1
    rw [← NormedSpace.exp_add, ← smul_add, add_neg_cancel, smul_zero, NormedSpace.exp_zero]
  refine ⟨R, fun f => ?_, ?_, ?_⟩
  · simp [R, E]
  · intro f hf t
    have hc : Continuous (fun s => D s * f s) :=
      (continuous_iff_continuousAt.mpr fun s => (hD s).continuousAt).mul hf
    have hi := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add q
    have h : HasDerivAt (R f)
        (a * E t * (q + (∫ s in (0 : ℝ)..t, D s * f s)) + E t * (D t * f t)) t :=
      (hE t).fun_mul hi
    rw [← mul_assoc (E t), hd, one_mul, mul_assoc a] at h
    exact h
  · intro f g T hT he t ht
    dsimp [R]
    congr 2
    apply integral_congr
    intro s hs
    have hsT : s ∈ Iic T := by
      rcases mem_uIcc.mp hs with h | h
      · exact h.2.trans ht
      · exact h.2.trans hT
    exact congrArg (D s * ·) (he hsT)

lemma roots (p k : ℝ) : ∃ a b : ℂ, a + b = (p : ℂ) ∧ a * b = (k : ℂ) := by
  let d : ℂ := (p : ℂ)^2 - 4 * (k : ℂ)
  let r : ℂ := d ^ ((2 : ℂ)⁻¹)
  have hr : r ^ 2 = d := Complex.cpow_nat_inv_pow d (n := 2) (by decide)
  refine ⟨((p : ℂ) + r)/2, ((p : ℂ) - r)/2, by ring, ?_⟩
  calc
    _ = ((p : ℂ)^2 - r^2) / 4 := by ring
    _ = _ := by rw [hr]; dsimp [d]; ring

lemma ode (p k v : ℝ) :
    ∃ V W : (ℝ → ℝ) → ℝ → ℝ,
      (∀ f, V f 0 = v ∧ W f 0 = 0) ∧
      (∀ f, Continuous f → ∀ t, HasDerivAt (V f) (W f t) t ∧
        HasDerivAt (W f) (p * W f t - k * V f t + f t) t) ∧
      (∀ f g T, 0 ≤ T → EqOn f g (Iic T) → EqOn (W f) (W g) (Iic T)) := by
  obtain ⟨a,b,hab,hmul⟩ := roots p k
  obtain ⟨R,hR0,hRd,hRe⟩ := response b (-a * (v : ℂ))
  obtain ⟨S,hS0,hSd,hSe⟩ := response a (v : ℂ)
  let Z : (ℝ → ℝ) → ℝ → ℂ := fun f => R (fun t => (f t : ℂ))
  let H : (ℝ → ℝ) → ℝ → ℂ := fun f => S (Z f)
  let J : (ℝ → ℝ) → ℝ → ℂ := fun f t => a * H f t + Z f t
  refine ⟨fun f t => (H f t).re, fun f t => (J f t).re, ?_, ?_, ?_⟩
  · intro f
    simp [H, J, Z, hS0, hR0]
  · intro f hf t
    have hz (s : ℝ) : HasDerivAt (Z f) (b * Z f s + (f s : ℂ)) s :=
      hRd _ (Complex.continuous_ofReal.comp hf) s
    have hh : HasDerivAt (H f) (J f t) t :=
      hSd _ (continuous_iff_continuousAt.mpr fun s => (hz s).continuousAt) t
    have hj : HasDerivAt (J f) (a * J f t + (b * Z f t + (f t : ℂ))) t :=
      (hh.const_mul a).add (hz t)
    have he : a * J f t + (b * Z f t + (f t : ℂ)) =
        (p : ℂ) * J f t - (k : ℂ) * H f t + (f t : ℂ) := by
      rw [← hab, ← hmul]
      dsimp [J]
      ring
    rw [he] at hj
    have hjr : HasDerivAt (fun s => (J f s).re)
        (((p : ℂ) * J f t - (k : ℂ) * H f t + (f t : ℂ)).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hj
    refine ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hh, ?_⟩
    simpa only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hjr
  · intro f g T hT he t ht
    have ez : EqOn (Z f) (Z g) (Iic T) := hRe _ _ T hT (fun s hs => by rw [he hs])
    have eh : EqOn (H f) (H g) (Iic T) := hSe _ _ T hT ez
    dsimp [J]
    rw [ez ht, eh ht]

lemma delay (F : (ℝ → ℝ) → ℝ → ℝ)
    (hc : ∀ f, Continuous f → Continuous (F f))
    (hz : ∀ f, (∀ t ≤ 0, f t = 0) → ∀ t ≤ 0, F f t = 0)
    (hs : ∀ f g (n : ℕ), EqOn f g (Iic (n : ℝ)) → EqOn (F f) (F g) (Iic ((n : ℝ) + 1))) :
    ∃ f, Continuous f ∧ (∀ t ≤ 0, f t = 0) ∧ F f = f := by
  let seq : ℕ → ℝ → ℝ := fun n => Nat.rec (fun _ => 0) (fun _ f => F f) n
  have hn (n : ℕ) : Continuous (seq n) ∧ (∀ t ≤ 0, seq n t = 0) := by
    induction n with
    | zero => exact ⟨continuous_const, fun _ _ => rfl⟩
    | succ n ih => exact ⟨hc _ ih.1, hz _ ih.2⟩
  have hstep (n : ℕ) : EqOn (seq (n+1)) (seq n) (Iic (n : ℝ)) := by
    induction n with
    | zero => exact fun t ht => (hn 1).2 t (by simpa using ht)
    | succ n ih => simpa [Nat.cast_succ] using hs _ _ n ih
  have hagree (n k : ℕ) (hk : n ≤ k) : EqOn (seq k) (seq n) (Iic (n : ℝ)) := by
    induction k, hk using Nat.le_induction with
    | base => exact fun t _ => rfl
    | succ k hk ih =>
      intro t ht
      exact (hstep k (show t ≤ (k : ℝ) from ht.trans (by exact_mod_cast hk))).trans (ih ht)
  choose N hN using (fun t : ℝ => exists_nat_gt t)
  let f : ℝ → ℝ := fun t => seq (N t) t
  have he (n : ℕ) : EqOn f (seq n) (Iic (n : ℝ)) := by
    intro t ht
    rcases le_total n (N t) with hl | hl
    · exact hagree _ _ hl ht
    · exact (hagree _ _ hl (hN t).le).symm
  refine ⟨f, continuous_iff_continuousAt.mpr ?_, fun t ht => he 0 (by simpa using ht), ?_⟩
  · intro t
    apply ((hn (N t)).1.continuousAt : ContinuousAt (seq (N t)) t).congr
    filter_upwards [gt_mem_nhds (hN t)] with s hs
    exact (he _ hs.le).symm
  · funext t
    have ht : t ∈ Iic ((N t : ℝ) + 1) := (hN t).le.trans (le_add_of_nonneg_right zero_le_one)
    exact (hs f (seq (N t)) (N t) (he _) ht).trans ((he (N t+1) (by simpa using ht)).symm)

lemma primitive (U : ℝ → ℝ) (hU : ∀ t ≥ 0, IntervalIntegrable U volume 0 t) :
    ∃ A : ℝ → ℝ, Continuous A ∧ (∀ t ≤ 0, A t = 0) ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → A t - A s = ∫ x in s..t, U x := by
  let A : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..max 0 t, U x
  refine ⟨A, continuous_iff_continuousAt.mpr ?_, ?_, ?_⟩
  · intro t
    let L : ℝ := max 0 t + 1
    have ht : t < L := (le_max_right 0 t).trans_lt (lt_add_one _)
    have hL : 0 ≤ L := (le_max_left 0 t).trans (lt_add_one _).le
    have hp : ContinuousWithinAt (fun b => ∫ x in (0 : ℝ)..b, U x) (Icc 0 L) (max 0 t) :=
      continuousWithinAt_primitive (by simp) (by simpa [max_eq_right hL] using hU L hL)
    have hmax : Continuous (fun t : ℝ => max 0 t) := continuous_const.max continuous_id
    apply (hp.comp (s := Iio L) hmax.continuousWithinAt ?_).continuousAt (gt_mem_nhds ht)
    intro s hs
    exact ⟨le_max_left _ _, max_le hL (le_of_lt hs)⟩
  · intro t ht
    simp [A, max_eq_left ht]
  · intro s t hs ht
    simpa [A, max_eq_right hs, max_eq_right ht] using integral_interval_sub_left (hU t ht) (hU s hs)

lemma char (c : ℝ) (U A B d : ℝ → ℝ)
    (hi : ∀ s t, 0 ≤ s → 0 ≤ t → IntervalIntegrable U volume s t)
    (hA : ∀ s t, 0 ≤ s → 0 ≤ t → A t - A s = ∫ x in s..t, U x)
    (hB : ∀ s t, 0 ≤ s → 0 ≤ t → B t - B s = ∫ x in s..t, x * U x) :
    SatisfiesTransport c U (fun z => (z.1-c*z.2)*A z.2+c*B z.2+d (z.1-c*z.2)) := by
  intro x s t _ hs ht
  have hs0 : 0 ≤ s := hs.2
  have ht0 : 0 ≤ t := ht.2
  let k := x-c*s
  have hk : x+c*(t-s)-c*t = k := by dsimp [k]; ring
  change (x+c*(t-s)-c*t)*A t+c*B t+d (x+c*(t-s)-c*t) -
      ((x-c*s)*A s+c*B s+d (x-c*s)) = _
  rw [hk]
  change k*A t+c*B t+d k - (k*A s+c*B s+d k) = _
  calc
    _ = k*(A t-A s)+c*(B t-B s) := by ring
    _ = (∫ τ in s..t, (k * U τ + c * (τ * U τ))) := by
      rw [hA s t hs0 ht0, hB s t hs0 ht0, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · exact (hi s t hs0 ht0).const_mul k
      · exact ((hi s t hs0 ht0).continuousOn_mul continuous_id.continuousOn).const_mul c
    _ = _ := by apply integral_congr; intro y _; dsimp [k]; ring

lemma regularity {V W Q : ℝ → ℝ} (hV : ∀ t, HasDerivAt V (W t) t)
    (hW : ∀ t, HasDerivAt W (Q t) t) (hQ : Continuous Q) :
    ContDiff ℝ 2 V ∧ (∀ t ∈ timeDomain, derivWithin V timeDomain t = W t ∧
      iteratedDerivWithin 2 V timeDomain t = Q t) := by
  have eV : deriv V = W := funext fun t => (hV t).deriv
  have eW : deriv W = Q := funext fun t => (hW t).deriv
  have cW : ContDiff ℝ 1 W := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hW t).differentiableAt, eW.symm ▸ hQ⟩
  refine ⟨?_, ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, eV]
    exact ⟨fun t => (hV t).differentiableAt, by simp, cW⟩
  · have hd : UniqueDiffOn ℝ timeDomain := uniqueDiffOn_Ici 0
    have he : EqOn (derivWithin V timeDomain) W timeDomain :=
      fun t ht => (hV t).hasDerivWithinAt.derivWithin (hd t ht)
    intro t ht
    refine ⟨he ht, ?_⟩
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr he (he ht)]
    exact (hW t).hasDerivWithinAt.derivWithin (hd t ht)

end SpringProof

open SpringProof

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_313840.main := by
  intro U m ω V₀ _ hU
  obtain ⟨A, cA, zA, eA⟩ := primitive U hU
  obtain ⟨B, cB, zB, eB⟩ := primitive (fun t => t * U t)
    (fun t ht => (hU t ht).continuousOn_mul continuous_id.continuousOn)
  have hi (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : IntervalIntegrable U volume s t :=
    (hU s hs).symm.trans (hU t ht)
  obtain ⟨VV, WW, h0, hder, heq⟩ := ode m⁻¹ (ω^2) V₀
  let g : (ℝ → ℝ) → ℝ → ℝ := fun a t => (-t*A t+B t+2*A (t-1)+a (t-2))/m
  have cg (a : ℝ → ℝ) (ca : Continuous a) : Continuous (g a) := by
    dsimp [g]
    fun_prop
  let F : (ℝ → ℝ) → ℝ → ℝ := fun a t => 2*WW (g a) (max 0 t)+2*A (t-1)+a (t-2)
  have cf (a : ℝ → ℝ) (ca : Continuous a) : Continuous (F a) := by
    have cw : Continuous (WW (g a)) := continuous_iff_continuousAt.mpr
      (fun t => (hder _ (cg a ca) t).2.continuousAt)
    dsimp [F]
    fun_prop
  obtain ⟨a, ca, za, ea⟩ := delay F cf (by
    intro f zf t ht
    dsimp [F]
    rw [max_eq_left ht, (h0 _).2, zA _ (by linarith), zf _ (by linarith)]
    ring) (by
    intro f h n e t ht
    change t ≤ (n : ℝ)+1 at ht
    have hn : 0 ≤ (n : ℝ)+1 := by positivity
    have eg : EqOn (g f) (g h) (Iic ((n : ℝ)+1)) := by
      intro r hr
      change r ≤ (n : ℝ)+1 at hr
      dsimp [g]
      rw [e (show r-2 ≤ (n : ℝ) by linarith)]
    dsimp [F]
    rw [heq _ _ _ hn eg (show max 0 t ≤ (n : ℝ)+1 from max_le hn ht),
      e (show t-2 ≤ (n : ℝ) by linarith)])
  let V := VV (g a)
  let W := WW (g a)
  let Q : ℝ → ℝ := fun t => m⁻¹ * W t - ω^2 * V t + g a t
  have hv (t : ℝ) : HasDerivAt V (W t) t := (hder _ (cg a ca) t).1
  have hw (t : ℝ) : HasDerivAt W (Q t) t := (hder _ (cg a ca) t).2
  have cV : Continuous V := continuous_iff_continuousAt.mpr (fun t => (hv t).continuousAt)
  have cW : Continuous W := continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)
  have cQ : Continuous Q := by
    dsimp [Q]
    exact ((continuous_const.mul cW).sub (continuous_const.mul cV)).add (cg a ca)
  obtain ⟨cv, ed⟩ := regularity hv hw cQ
  let b : ℝ → ℝ := fun t => -2*A t-a (t-1)
  have cb : Continuous b := by dsimp [b]; fun_prop
  let L : ℝ × ℝ → ℝ := fun z => (z.1-z.2)*A z.2+B z.2+a (-(z.1-z.2))
  let R : ℝ × ℝ → ℝ := fun z => (z.1+z.2)*A z.2-B z.2+b (z.1+z.2-1)
  have cL : Continuous L := by dsimp [L]; fun_prop
  have cR : Continuous R := by dsimp [R]; fun_prop
  let u : ℝ × ℝ → ℝ := fun z => (L z + R z)/2
  let P : ℝ × ℝ → ℝ := fun z => (L z - R z)/2
  refine ⟨u, P, V, ((cL.add cR).div_const 2).continuousOn,
    ((cL.sub cR).div_const 2).continuousOn, cv.contDiffOn, ?_, ?_, ?_, ?_, (h0 _).1⟩
  · have e : (fun z => u z + P z) = L := by funext z; dsimp [u,P]; ring
    rw [e]
    simpa [L] using char 1 U A B (fun s => a (-s)) hi eA eB
  · have e : (fun z => u z - P z) = R := by funext z; dsimp [u,P]; ring
    rw [e]
    simpa [R, sub_neg_eq_add, sub_eq_add_neg] using char (-1) U A B (fun s => b (s-1)) hi eA eB
  · intro x hx
    have zl : L (x,0) = 0 := by
      simp [L, zA 0 le_rfl, zB 0 le_rfl, za (-x) (neg_nonpos.mpr hx.1)]
    have zr : R (x,0) = 0 := by
      simp [R, b, zA 0 le_rfl, zB 0 le_rfl, zA (x-1) (sub_nonpos.mpr hx.2),
        za (x-1-1) (by linarith [hx.2])]
    simp [u,P,zl,zr]
  · intro t ht
    have ht0 : 0 ≤ t := ht
    have ef : a t = 2*W t+2*A (t-1)+a (t-2) := by
      simpa only [F, W, max_eq_right ht0] using (congrFun ea t).symm
    have e1 : t+1-1=t := by ring
    have e2 : t-1-1=t-2 := by ring
    have hu1 : u (1,t) = 0 := by
      dsimp [u,L,R,b]
      rw [add_comm (1 : ℝ) t, e1, show -(1-t)=t-1 by ring]
      ring
    have hu0 : u (0,t) = W t := by
      dsimp [u,L,R,b]
      simp only [zero_add, zero_sub, neg_neg, e2]
      rw [ef]
      ring
    have hp0 : P (0,t) = -t*A t+B t+W t+2*A (t-1)+a (t-2) := by
      dsimp [P,L,R,b]
      simp only [zero_add, zero_sub, neg_neg, e2]
      rw [ef]
      ring
    refine ⟨hu1, ?_, hu0.trans (ed t ht).1.symm⟩
    rw [hp0, (ed t ht).2]
    dsimp [Q,g]
    ring
