import OMAStatements.S_mo_394413

open OMA.S_mo_394413 Set Filter Topology MeasureTheory
namespace OMA.Attempt
abbrev J := Icc 0 Real.pi
abbrev T := ℝ × ℝ
abbrev S := J ×ˢ J
def Sol (q y v : ℝ → ℝ) (I : Set ℝ) := ∀ t ∈ I,
  HasDerivWithinAt y (v t) I t ∧ HasDerivWithinAt v (-q t * y t) I t
noncomputable def E (n : ℕ) (α y v : ℝ → ℝ) (t : ℝ) := v t ^ 2 + (1 + (n:ℝ)^2 * α t) * y t ^ 2
lemma weighted_mono {s : Set ℝ} (hs : Convex ℝ s) {E D : ℝ → ℝ} {K : ℝ}
    (hE : ∀ x ∈ s, HasDerivWithinAt E (D x) s x)
    (hd : ∀ x ∈ s, 0 ≤ D x + K * E x) : MonotoneOn (fun x => E x * Real.exp (K*x)) s := by
  have h (x : ℝ) (hx : x ∈ s) : HasDerivWithinAt (fun x => E x * Real.exp (K*x))
      ((D x + K*E x) * Real.exp (K*x)) s x := by
    have h1 := (hE x hx).mul (((hasDerivAt_id x).const_mul K).exp.hasDerivWithinAt)
    convert h1 using 1 <;> first | rfl | (simp; ring)
  apply monotoneOn_of_deriv_nonneg hs (fun x hx => (h x hx).continuousWithinAt)
  · exact fun x hx => ((h x (interior_subset hx)).mono interior_subset).differentiableWithinAt
  · intro x hx
    rw [((h x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
    exact mul_nonneg (hd x (interior_subset hx)) (Real.exp_pos _).le
lemma energy_bound {α : ℝ → ℝ} (ha : ContDiffOn ℝ 1 α J) (hl : ∀ t ∈ J, 1 ≤ α t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (y v : ℝ → ℝ), Sol (fun t => (n:ℝ)^2 * α t) y v J → ∀ t ∈ J,
    E n α y v t ≤ C * E n α y v 0 ∧ E n α y v 0 ≤ C * E n α y v t := by
  let a := derivWithin α J
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl, Real.pi_pos.le⟩
  have ca : ContinuousOn a J := (ha.derivWithin (uniqueDiffOn_Icc Real.pi_pos) (m := 0) (by norm_num)).continuousOn
  obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn ca
  have hc0 := (norm_nonneg _).trans (hc 0 h0)
  let K := c+1
  have hK : 0 ≤ K := by dsimp [K]; linarith
  refine ⟨Real.exp (K*Real.pi), Real.one_le_exp (mul_nonneg hK Real.pi_pos.le), ?_⟩
  intro n y v h t ht
  let D := fun x => (n:ℝ)^2 * a x * y x ^ 2 + 2*y x*v x
  let U := E n α y v
  have dT (x : ℝ) (hx : x ∈ J) : HasDerivWithinAt U (D x) J x := by
    have da := ((ha.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
    obtain ⟨dy,dv⟩ := h x hx
    have d := (dv.pow 2).add (((da.const_mul ((n:ℝ)^2)).const_add 1).mul (dy.pow 2))
    convert d using 1 <;> first | rfl | (simp [D,a,Pi.pow_apply]; ring)
  have hbd (x : ℝ) (hx : x ∈ J) : |D x| ≤ K * U x := by
    have hh := hl x hx
    have h := hc x hx
    rw [Real.norm_eq_abs, abs_le] at h
    have hm : 0 ≤ (n:ℝ)^2 * y x ^ 2 := by positivity
    have hs : (n:ℝ)^2 * y x ^ 2 ≤ (n:ℝ)^2 * y x ^ 2 * α x := le_mul_of_one_le_right hm hh
    have hs' := mul_le_mul_of_nonneg_left hs hc0
    have H := mul_le_mul_of_nonneg_left h.2 hm
    have H' := mul_le_mul_of_nonneg_left h.1 hm
    dsimp [K,U,E,D]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (y x - v x),sq_nonneg (y x + v x), mul_nonneg hc0 (sq_nonneg (y x)),mul_nonneg hc0 (sq_nonneg (v x))]
  have hm := weighted_mono (convex_Icc 0 Real.pi) dT (K := K) (fun x hx => by linarith [(abs_le.mp (hbd x hx)).1]) h0 ht ht.1
  have hM := weighted_mono (convex_Icc 0 Real.pi) (E := fun x => -U x) (D := fun x => -D x) (K := -K) (fun x hx => (dT x hx).neg) (fun x hx => by nlinarith [(abs_le.mp (hbd x hx)).2]) h0 ht ht.1
  simp only [mul_zero, Real.exp_zero,mul_one] at hm hM
  have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)
  have he (x : ℝ) (hx : x ∈ J) : 0 ≤ U x := by dsimp [U,E]; have := hl x hx; positivity
  simp only [neg_mul,Real.exp_neg,neg_le_neg_iff] at hM
  constructor
  · have H : U t / Real.exp (K*t) ≤ U 0 := by simpa [div_eq_mul_inv] using hM
    exact ((div_le_iff₀ (Real.exp_pos _)).mp H).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx (he _ h0))
  · exact hm.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx (he _ ht))
lemma primitive (g : ℝ → ℝ) (hg : ContinuousOn g J) :
    ∃ G : ℝ → ℝ, G 0 = 0 ∧ ∀ t ∈ J, HasDerivWithinAt G (g t) J t := by
  let c := fun x : ℝ => min Real.pi (max 0 x)
  have hc : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  have hm x : c x ∈ J := ⟨le_min Real.pi_pos.le (le_max_left ..), min_le_left ..⟩
  have he : Continuous (fun x => g (c x)) := hg.comp_continuous hc hm
  refine ⟨(fun t => ∫ x in 0..t, g (c x)), by simp, fun t ht => ?_⟩
  have hd := (he.integral_hasStrictDerivAt (a := 0) (b := t)).hasDerivAt.hasDerivWithinAt (s := J)
  simpa [c, max_eq_right ht.1, min_eq_right ht.2] using hd
lemma companion {q y v : ℝ → ℝ} (hq : ContinuousOn q J) (h : Sol q y v J) (hy : y 0=0) (hv : v 0=1)
    (ha : ∀ t ∈ J, y t ^ 2 + v t ^ 2 ≠ 0) :
    ∃ w z, Sol q w z J ∧ w 0=1 ∧ z 0=0 ∧ ∀ t ∈ J, w t * v t - z t * y t = 1 := by
  let A := fun t => y t ^ 2 + v t ^ 2
  let b := fun t => (q t - 1) * (y t ^ 2 - v t ^ 2) / A t ^ 2
  have cy : ContinuousOn y J := fun t ht => (h t ht).1.continuousWithinAt
  have cv : ContinuousOn v J := fun t ht => (h t ht).2.continuousWithinAt
  have cA : ContinuousOn A J := (cy.pow 2).add (cv.pow 2)
  obtain ⟨B, b0, hB⟩ := primitive b (((hq.sub continuousOn_const).mul ((cy.pow 2).sub (cv.pow 2))).div (cA.pow 2) (fun t ht => pow_ne_zero _ (ha t ht)))
  refine ⟨fun t => v t / A t + B t * y t, fun t => -y t / A t + B t * v t, ?_, by simp [A,hy,hv,b0], by simp [hy,b0], ?_⟩
  · intro t ht
    obtain ⟨dy, dv⟩ := h t ht
    have dA : HasDerivWithinAt A (2 * y t * v t + 2 * v t * (-q t * y t)) J t := by
      convert (dy.pow 2).add (dv.pow 2) using 1 <;> first | rfl | ring
    have eA : A t ≠ 0 := ha t ht
    constructor
    · have d1 := (dv.div dA eA).add ((hB t ht).mul dy)
      convert d1 using 1 <;> first | rfl | (dsimp [b]; field_simp; dsimp [A]; ring)
    · have d2 := (dy.neg.div dA eA).add ((hB t ht).mul dv)
      convert d2 using 1 <;> first | rfl | (dsimp [b]; field_simp; dsimp [A]; ring)
  · intro t ht
    have eA : A t ≠ 0 := ha t ht
    field_simp
    dsimp [A]
    ring
lemma wronsk {I : Set ℝ} {q y v w z : ℝ → ℝ} (h : Sol q y v I) (g : Sol q w z I)
    (hI : Convex ℝ I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    y t * z t - v t * w t = y s * z s - v s * w s := by
  let W := fun x => y x*z x-v x*w x
  have d x (hx : x ∈ I) : HasDerivWithinAt W 0 I x := by
    have H := ((h x hx).1.mul (g x hx).2).sub ((h x hx).2.mul (g x hx).1)
    convert H using 1 <;> first | rfl | ring
  have H := hI.norm_image_sub_le_of_norm_hasDerivWithin_le d (C := 0) (fun _ _ => by simp) hs ht
  exact sub_eq_zero.mp (by simpa using H : W t - W s = 0)
lemma kernel_eq {q y v w z : ℝ → ℝ} (h : Sol q y v J) (g : Sol q w z J)
    (unit : ∀ t ∈ J, w t*v t-z t*y t=1) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ Icc s Real.pi)
    {a b : ℝ → ℝ} (p : Sol q a b (Icc s Real.pi)) (az : a s=0) (bo : b s=1) :
    a t = y t*w s-w t*y s := by
  have sub : Icc s Real.pi ⊆ J := Icc_subset_Icc_left hs.1
  have mono {y v : ℝ → ℝ} (h : Sol q y v J) : Sol q y v (Icc s Real.pi) := fun x hx =>
    ⟨((h x (sub hx)).1.mono sub), ((h x (sub hx)).2.mono sub)⟩
  have h1 := wronsk p (mono h) (convex_Icc ..) (left_mem_Icc.mpr hs.2) ht
  have h2 := wronsk p (mono g) (convex_Icc ..) (left_mem_Icc.mpr hs.2) ht
  simp [az,bo] at h1 h2
  linear_combination w t * h1 - y t * h2 - a t * unit t (sub ht)
noncomputable def jet (q y v : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => y
  | 1 => v
  | _+2 => fun t => -q t*y t
lemma jet_cont {q y v : ℝ → ℝ} (cq : ContinuousOn q J) (h : Sol q y v J) (i : ℕ) : ContinuousOn (jet q y v i) J := by
  have cy : ContinuousOn y J := fun t ht => (h t ht).1.continuousWithinAt
  have cv : ContinuousOn v J := fun t ht => (h t ht).2.continuousWithinAt
  cases i with
  | zero => exact cy
  | succ i => cases i with
    | zero => exact cv
    | succ i => exact cq.neg.mul cy
lemma jet_diff {q y v : ℝ → ℝ} (h : Sol q y v J) {i : ℕ} (hi : i < 2) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (jet q y v i) (jet q y v (i+1) t) J t := by
  interval_cases i
  · exact (h t ht).1
  · exact (h t ht).2
lemma jet_bound {α y v : ℝ → ℝ} {n : ℕ} {t K A d : ℝ} (ha : 1 ≤ α t) (hA : α t ≤ A) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (he : E n α y v t ≤ K * d ^ 2) (i : ℕ) (hi : i ≤ 2) :
    ‖jet (fun x => (n:ℝ)^2*α x) y v i t‖ ≤ ((A+1)*Real.sqrt (2*K))*((n:ℝ)+1)^i/((n:ℝ)+1)*d := by
  let N := (n:ℝ)+1
  let R := Real.sqrt (2*K)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hr2 : R^2 = 2*K := Real.sq_sqrt (by positivity)
  have hn : 0 < N := by dsimp [N]; positivity
  have hh := mul_le_mul_of_nonneg_right ha (show 0 ≤ (n:ℝ)^2 * y t ^ 2 by positivity)
  dsimp [E] at he
  have hnum := sq_nonneg ((n:ℝ)*y t-y t)
  have H : (N * ‖y t‖)^2 ≤ (R*d)^2 := by rw [mul_pow,mul_pow,hr2,Real.norm_eq_abs,sq_abs]; dsimp [N]; nlinarith [sq_nonneg (v t)]
  have H' : ‖v t‖ ^ 2 ≤ (R*d)^2 := by rw [mul_pow,hr2,Real.norm_eq_abs,sq_abs]; nlinarith [sq_nonneg (y t),mul_nonneg hK (sq_nonneg d),sq_nonneg ((n:ℝ)*y t)]
  have hy := le_of_sq_le_sq H (mul_nonneg hr hd)
  have hv := le_of_sq_le_sq H' (mul_nonneg hr hd)
  have hM : R*d ≤ ((A+1)*R)*d := by nlinarith [mul_nonneg (show 0 ≤ A by linarith) (mul_nonneg hr hd)]
  change _ ≤ ((A+1)*R)*N^i/N*d
  interval_cases i
  · simp only [jet,pow_zero,mul_one,div_mul_eq_mul_div,le_div_iff₀ hn]; linarith [hy.trans hM]
  · simpa [jet,hn.ne'] using hv.trans hM
  · change ‖-((n:ℝ)^2*α t)*y t‖ ≤ _
    rw [norm_mul,norm_neg,norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by linarith : 0 ≤ α t)]
    have h := mul_le_mul_of_nonneg_left hy (mul_nonneg hn.le (show 0 ≤ A by linarith))
    have hh' := mul_le_mul_of_nonneg_right hA (show 0 ≤ (n:ℝ)^2*‖y t‖ by positivity)
    have hn' : (n:ℝ)^2 ≤ N*N := by dsimp [N]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hh'' := mul_le_mul_of_nonneg_right hn' (mul_nonneg (show 0 ≤ A by linarith) (norm_nonneg (y t)))
    have hcancel : N^2/N=N := by field_simp
    rw [mul_div_assoc,hcancel]
    nlinarith only [h,hh',hh'',mul_nonneg hn.le (mul_nonneg hr hd)]
structure Modes (α : ℝ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) where
  (y v w z : ℕ → ℝ → ℝ)
  (M C : ℝ)
  hm : 0 ≤ M
  hc : 0 ≤ C
  hy : ∀ n : ℕ, Sol (fun t => (n:ℝ)^2*α t) (y n) (v n) J
  hw : ∀ n : ℕ, Sol (fun t => (n:ℝ)^2*α t) (w n) (z n) J
  yz : ∀ n, y n 0 = 0
  slice : ∀ n t, y n t = u n t 0
  lo : ∀ n t, t ∈ J → 1 ≤ C*E n α (y n) (v n) t
  by1 : ∀ i ≤ 2, ∀ (n : ℕ) t, t ∈ J → ‖jet (fun x => (n:ℝ)^2*α x) (y n) (v n) i t‖ ≤ M*((n:ℝ)+1)^i/((n:ℝ)+1)
  bw1 : ∀ i ≤ 2, ∀ (n : ℕ) t, t ∈ J → ‖jet (fun x => (n:ℝ)^2*α x) (w n) (z n) i t‖ ≤ M*((n:ℝ)+1)^i
  ker : ∀ n (p : T), p ∈ timeTriangle → u n p.1 p.2 = y n p.1*w n p.2 - y n p.2*w n p.1
lemma make_modes {α : ℝ → ℝ} {u : ℕ → ℝ → ℝ → ℝ} (ha : ContDiffOn ℝ 1 α J) (hl : ∀ t ∈ J, 1 ≤ α t) (hu : IsPropagator α u) : Nonempty (Modes α u) := by
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl,Real.pi_pos.le⟩
  let q := fun (n : ℕ) t => (n:ℝ)^2*α t
  let y := fun n t => u n t 0
  have pick (n : ℕ) (s : ℝ) (hs : s ∈ J) : ∃ v, u n s s = 0 ∧ v s = 1 ∧ Sol (q n) (fun t => u n t s) v (Icc s Real.pi) := by
    simpa [Sol,q,neg_mul] using hu n s hs
  choose v yz vo hy using fun n => pick n 0 h0
  obtain ⟨C,hC,HC⟩ := energy_bound ha hl
  have hY n t (ht : t ∈ J) : E n α (y n) (v n) t ≤ C ∧ 1 ≤ C*E n α (y n) (v n) t := by
    simpa [E,y,yz n,vo n] using HC n _ _ (hy n) t ht
  have cq n : ContinuousOn (q n) J := continuousOn_const.mul ha.continuousOn
  have hnz n t (ht : t ∈ J) : (y n t)^2+(v n t)^2 ≠ 0 := by
    intro H
    have h1 : y n t=0 := by nlinarith [sq_nonneg (v n t),sq_nonneg (y n t)]
    have h2 : v n t=0 := by nlinarith [sq_nonneg (v n t),sq_nonneg (y n t)]
    have hh := (hY n t ht).2
    simp [E,h1,h2] at hh
    linarith
  choose w z hw wo zz det using fun n => companion (cq n) (hy n) (yz n) (vo n) (hnz n)
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn ha.continuousOn
  have hA' t (ht : t ∈ J) : α t ≤ A := (le_abs_self _).trans (hA t ht)
  have hA0 := (hl 0 h0).trans (hA' 0 h0)
  let K := C*(A+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨⟨y,v,w,z,(A+1)*Real.sqrt (2*K),C,by positivity,by linarith,hy,hw,yz,fun _ _ => rfl,fun n t ht => (hY n t ht).2,?_,?_,?_⟩⟩
  · intro i hi n t ht
    have hh : E n α (y n) (v n) t ≤ K*1^2 := by simp only [one_pow,mul_one]; exact (hY n t ht).1.trans (le_mul_of_one_le_right (by linarith) (by linarith))
    simpa using jet_bound (hl t ht) (hA' t ht) hK zero_le_one hh i hi
  · intro i hi n t ht
    have e0 := (HC n _ _ (hw n) t ht).1
    simp [E, wo n,zz n] at e0
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hh : 1 + (n:ℝ)^2*α 0 ≤ (A+1)*((n:ℝ)+1)^2 := by nlinarith [mul_le_mul_of_nonneg_left (hA' 0 h0) (sq_nonneg (n:ℝ)),mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ A by linarith),sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]
    have H : E n α (w n) (z n) t ≤ K*((n:ℝ)+1)^2 := e0.trans (by dsimp [K]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by linarith))
    simpa [hn.ne'] using jet_bound (hl t ht) (hA' t ht) hK hn.le H i hi
  · intro n p hp
    obtain ⟨a,az,ao,has⟩ := pick n p.2 ⟨hp.1,hp.2.1.trans hp.2.2⟩
    simpa [mul_comm] using kernel_eq (hy n) (hw n) (det n) ⟨hp.1,hp.2.1.trans hp.2.2⟩ ⟨hp.2.1,hp.2.2⟩ has az ao
lemma weak_diff {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {I : Type*} (l : I → G →L[ℝ] ℝ) (sep : ∀ x y, (∀ i, l i x = l i y) → x = y)
    {s : Set E} (hs : Convex ℝ s) {F : E → G} {L : E → E →L[ℝ] G}
    (hL : ContinuousOn L s) (hf : ∀ i x, x ∈ s → HasFDerivWithinAt (fun p => l i (F p)) ((l i).comp (L x)) s x)
    {x : E} (hx : x ∈ s) : HasFDerivWithinAt F (L x) s x := by
  have heq (y : E) (hy : y ∈ s) : F y - F x = curveIntegral L (Path.segment x y) := by
    apply sep
    intro i
    rw [map_sub, curveIntegral_segment]
    let γ := AffineMap.lineMap (k := ℝ) x y
    have hm : MapsTo γ (Icc 0 1) s := fun t ht => hs.lineMap_mem hx hy ht
    have hd (t : ℝ) : HasDerivAt γ (y-x) t := AffineMap.hasDerivAt_lineMap
    have hC : ContinuousOn (fun t => L (γ t) (y-x)) (Icc 0 1) :=
      (hL.comp (fun t _ => (hd t).continuousAt.continuousWithinAt) hm).clm_apply continuousOn_const
    have hi := hC.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (l i) hi]
    have hD (t : ℝ) (ht : t ∈ Icc 0 1) := (hf i _ (hm ht)).comp_hasDerivWithinAt t (hd t).hasDerivWithinAt hm
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht => (hD t ht).continuousWithinAt) (fun t ht => (hD t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (((l i).continuous.comp_continuousOn hC).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    simpa [γ,Function.comp_def] using H.symm
  have hI := HasFDerivWithinAt.curveIntegral_segment_source hs hL hx
  have H := hI.add_const (F x)
  exact H.congr (fun y hy => by dsimp; rw [← heq y hy]; abel) (by simp)
lemma coords_tsum (e : HilbertBasis ℕ ℝ X) (c : ℕ → ℝ) (hc : Summable (fun n => c n ^ 2)) (n : ℕ) :
    inner ℝ (e n) (∑' i, c i • e i) = c n := by
  have h : Memℓp c 2 := by apply memℓp_gen; simpa [Real.norm_eq_abs] using hc
  let v : lp (fun _ : ℕ => ℝ) 2 := ⟨c,h⟩
  have H := (e.hasSum_repr_symm v).tsum_eq
  change inner ℝ (e n) (∑' i, v i • e i) = v n
  rw [H, ← e.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
lemma norm_sq_sum (e : HilbertBasis ℕ ℝ X) (v : X) : ‖v‖ ^ 2 = ∑' n, (inner ℝ (e n) v)^2 := by
  simpa [real_inner_self_eq_norm_sq, sq, real_inner_comm v] using (e.tsum_inner_mul_inner v v).symm
noncomputable def series (e : HilbertBasis ℕ ℝ X) (c : ℕ → T → ℝ) (x : T) := ∑' n, c n x • e n
lemma cont_series (e : HilbertBasis ℕ ℝ X) {c : ℕ → T → ℝ} (hc : ∀ n, ContinuousOn (c n) S)
    {b : ℕ → ℝ} (hb : Summable fun n => b n ^ 2) (hh : ∀ n x, x ∈ S → ‖c n x‖ ≤ b n) : ContinuousOn (series e c) S := by
  let F := series e c
  have hc2 (x : T) (hx : x ∈ S) : Summable fun n => (c n x)^2 := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hb
    intro n
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hh n x hx) 2
  intro x hx
  have hEq {z : T} (hz : z ∈ S) : ‖F z - F x‖ ^ 2 = ∑' n, (c n z - c n x)^2 := by
    rw [norm_sq_sum e]
    apply tsum_congr
    intro n
    simp [F,series, inner_sub_right, coords_tsum _ _ (hc2 z hz), coords_tsum _ _ (hc2 x hx)]
  have ht : ContinuousOn (fun z => ∑' n, (c n z - c n x)^2) S := by
    apply continuousOn_tsum (fun n => ((hc n).sub continuousOn_const).pow 2) (hb.mul_left 4)
    intro n z hz
    have H := (norm_sub_le (c n z) (c n x)).trans (add_le_add (hh n z hz) (hh n x hx))
    have H' := pow_le_pow_left₀ (norm_nonneg _) H 2
    change ‖(c n z - c n x)^2‖ ≤ 4 * b n ^ 2
    rw [norm_pow]
    nlinarith
  have h0 : Tendsto (fun z => Real.sqrt (∑' n, (c n z - c n x)^2)) (𝓝[S] x) (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (ht x hx)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply h0.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← hEq hz, Real.sqrt_sq (norm_nonneg _)]
noncomputable def grad {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (a b : G) : T →L[ℝ] G :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b
@[simp] lemma grad_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (a b : G) (p : T) : grad a b p = p.1 • a + p.2 • b := rfl
lemma series_succ (e : HilbertBasis ℕ ℝ X) {c a b : ℕ → T → ℝ} {k : ℕ}
    (h : ∀ n p, p ∈ S → HasFDerivWithinAt (c n) (grad (a n p) (b n p)) S p)
    (h0 : ∀ p ∈ S, Summable fun n => (c n p)^2) (h1 : ∀ p ∈ S, Summable fun n => (a n p)^2) (h2 : ∀ p ∈ S, Summable fun n => (b n p)^2)
    (ha : ContDiffOn ℝ k (series e a) S) (hb : ContDiffOn ℝ k (series e b) S) : ContDiffOn ℝ (k+1 : ℕ) (series e c) S := by
  let L := fun p => grad (series e a p) (series e b p)
  have hL : ContDiffOn ℝ k L S := by unfold L grad; fun_prop
  have hs : Convex ℝ S := (convex_Icc ..).prod (convex_Icc ..)
  have hd (p : T) (hp : p ∈ S) : HasFDerivWithinAt (series e c) (L p) S p := by
    let l := fun n => innerSL ℝ (e n)
    apply weak_diff l _ hs hL.continuousOn _ hp
    · intro x y H
      apply e.repr.injective
      ext n
      exact (e.repr_apply_apply x n).trans ((H n).trans (e.repr_apply_apply y n).symm)
    · intro n x hx
      have eq1 : (l n).comp (L x) = grad (a n x) (b n x) := by
        apply ContinuousLinearMap.ext
        intro d
        simp only [ContinuousLinearMap.comp_apply,L,grad_apply,map_add,map_smul]
        change d.1 • inner ℝ (e n) (series e a x) + d.2 • inner ℝ (e n) (series e b x) = _
        rw [series,series,coords_tsum e _ (h1 x hx),coords_tsum e _ (h2 x hx)]
      rw [eq1]
      exact (h n x hx).congr (fun y hy => coords_tsum e _ (h0 y hy) n) (coords_tsum e _ (h0 x hx) n)
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro x hx
  refine ⟨S, ?_, ?_, L, hd, hL⟩
  · rw [insert_eq_of_mem hx]
    exact self_mem_nhdsWithin
  · simp
lemma prod_diff {A B : ℝ → ℝ} {p : T} (hp : p ∈ S) {a b c : ℝ}
    (da : HasDerivWithinAt A a J p.1) (db : HasDerivWithinAt B b J p.2) :
    HasFDerivWithinAt (fun z : T => A z.1 * B z.2 * c) (grad (a * B p.2 * c) (A p.1 * b * c)) S p := by
  have h1 := da.hasFDerivWithinAt.comp p (hasFDerivAt_fst.hasFDerivWithinAt) (fun z (hz : z ∈ S) => hz.1)
  have h2 := db.hasFDerivWithinAt.comp p (hasFDerivAt_snd.hasFDerivWithinAt) (fun z (hz : z ∈ S) => hz.2)
  have H := (h1.mul h2).mul_const c
  convert H using 1 <;> first | rfl | skip
  apply ContinuousLinearMap.ext
  intro d
  simp [grad,smul_eq_mul,ContinuousLinearMap.comp_apply]
  ring
lemma product_smooth (e : HilbertBasis ℕ ℝ X) {A B : ℕ → ℕ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (c : ℕ → ℝ) (hc : Summable fun n : ℕ => (((n:ℝ)+1)*‖c n‖)^2)
    (ca : ∀ i ≤ 2, ∀ n, ContinuousOn (A i n) J) (cb : ∀ i ≤ 2, ∀ n, ContinuousOn (B i n) J)
    (da : ∀ i < 2, ∀ n x, x ∈ J → HasDerivWithinAt (A i n) (A (i+1) n x) J x)
    (db : ∀ i < 2, ∀ n x, x ∈ J → HasDerivWithinAt (B i n) (B (i+1) n x) J x)
    (ba : ∀ i ≤ 2, ∀ (n : ℕ) x, x ∈ J → ‖A i n x‖ ≤ M*((n:ℝ)+1)^i/((n:ℝ)+1))
    (bb : ∀ i ≤ 2, ∀ (n : ℕ) x, x ∈ J → ‖B i n x‖ ≤ M*((n:ℝ)+1)^i) :
    ContDiffOn ℝ 2 (series e fun n p => A 0 n p.1 * B 0 n p.2 * c n) S := by
  let F := fun i j n (p : T) => A i n p.1 * B j n p.2 * c n
  let b := fun n : ℕ => M^2*(((n:ℝ)+1)*‖c n‖)
  have bound {i j : ℕ} (hij : i+j ≤ 2) (n : ℕ) (p : T) (hp : p ∈ S) : ‖F i j n p‖ ≤ b n := by
    change ‖A i n p.1 * B j n p.2 * c n‖ ≤ M^2*(((n:ℝ)+1)*‖c n‖)
    rw [norm_mul,norm_mul]
    have hn : 0 < (n:ℝ)+1 := by positivity
    have H := mul_le_mul (ba i (by omega) n p.1 hp.1) (bb j (by omega) n p.2 hp.2) (norm_nonneg _) (by positivity)
    have H' := pow_le_pow_right₀ (show 1 ≤ (n:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) n]) hij
    have H'' := mul_le_mul_of_nonneg_left H' (sq_nonneg M)
    have H3 : ‖A i n p.1‖*‖B j n p.2‖ ≤ M^2*((n:ℝ)+1) := by
      apply H.trans
      rw [div_mul_eq_mul_div,div_le_iff₀ hn]
      rw [pow_add] at H''
      nlinarith only [H'']
    calc _ ≤ _ := mul_le_mul_of_nonneg_right H3 (norm_nonneg _)
         _ = _ := by ring
  have hb : Summable fun n => b n ^ 2 := by simpa [b,mul_pow] using hc.mul_left ((M^2)^2)
  have su {i j : ℕ} (hij : i+j ≤ 2) (p : T) (hp : p ∈ S) : Summable fun n => (F i j n p)^2 := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hb
    intro n
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (bound hij n p hp) 2
  have cd (k i j : ℕ) (hij : i+j+k ≤ 2) : ContDiffOn ℝ k (series e (F i j)) S := by
    induction k generalizing i j with
    | zero =>
      apply contDiffOn_zero.mpr (cont_series e _ hb (bound (by omega)))
      intro n
      exact (((ca i (by omega) n).comp continuous_fst.continuousOn (fun _ h => h.1)).mul ((cb j (by omega) n).comp continuous_snd.continuousOn (fun _ h => h.2))).mul continuousOn_const
    | succ k ih =>
      exact series_succ e (fun n p hp => prod_diff hp (da i (by omega) n _ hp.1) (db j (by omega) n _ hp.2)) (su (by omega)) (su (i := i+1) (j := j) (by omega)) (su (i := i) (j := j+1) (by omega)) (ih _ _ (by omega)) (ih _ _ (by omega))
  exact cd 2 0 0 (by decide)
lemma scaled_sum {c k : ℕ → ℝ} (hc : Summable fun n => c n ^ 2) {M : ℝ} (h : ∀ n, ‖k n‖ ≤ M) : Summable fun n => (k n * c n)^2 := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hc.mul_left (M^2))
  intro n
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (h n) 2) (sq_nonneg _)
lemma vector_sum (e : HilbertBasis ℕ ℝ X) (c : ℕ → ℝ) (hc : Summable fun n => c n ^ 2) : Summable fun n => c n • e n := by
  have h : Memℓp c 2 := by apply memℓp_gen; simpa [Real.norm_eq_abs] using hc
  exact (e.hasSum_repr_symm (⟨c,h⟩ : lp (fun _ : ℕ => ℝ) 2)).summable
lemma smooth_sub (e : HilbertBasis ℕ ℝ X) {u : ℕ → ℝ → ℝ → ℝ} (f : X) (y w : ℕ → ℝ → ℝ) (M : ℝ)
    (by1 : ∀ n t, t ∈ J → ‖y n t‖ ≤ M) (bw1 : ∀ n t, t ∈ J → ‖w n t‖ ≤ M)
    (ker : ∀ n (p : T), p ∈ timeTriangle → u n p.1 p.2 = y n p.1*w n p.2 - y n p.2*w n p.1)
    (H : ContDiffOn ℝ 2 (series e fun n p => y n p.1*w n p.2*inner ℝ f (e n)) S) :
    ContDiffOn ℝ 2 (fun p : T => P e u p.1 p.2 f) timeTriangle := by
  let c := fun n => inner ℝ f (e n)
  have hc : Summable fun n => c n ^ 2 := by simpa [c,sq,real_inner_comm f] using e.summable_inner_mul_inner f f
  have sub : timeTriangle ⊆ S := fun p hp => ⟨⟨hp.1.trans hp.2.1,hp.2.2⟩,⟨hp.1,hp.2.1.trans hp.2.2⟩⟩
  have sw : MapsTo Prod.swap S S := fun _ hp => ⟨hp.2,hp.1⟩
  have csw : ContDiffOn ℝ 2 Prod.swap S := by change ContDiffOn ℝ 2 (fun p : T => (p.2,p.1)) S; fun_prop
  apply ((H.sub (H.comp csw sw)).mono sub).congr
  intro p hp
  have sm {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) : Summable fun n => (y n t*w n s*c n) • e n := by
    apply vector_sum e _ (scaled_sum hc (M := M*M) _)
    intro n
    rw [norm_mul]
    exact mul_le_mul (by1 n _ ht) (bw1 n _ hs) (norm_nonneg _) ((norm_nonneg _).trans (by1 n _ ht))
  change (∑' n, (u n p.1 p.2*c n) • e n) = (∑' n, (y n p.1*w n p.2*c n) • e n) - ∑' n, (y n p.2*w n p.1*c n) • e n
  rw [← (sm (sub hp).1 (sub hp).2).tsum_sub (sm (sub hp).2 (sub hp).1)]
  apply tsum_congr
  intro n
  rw [ker n p hp,sub_mul,sub_smul]
lemma weight_sum {c : ℕ → ℝ} (hc : Summable fun n => c n ^ 2) (hf : Summable fun n : ℕ => (n:ℝ)^2*‖c n‖^2) :
    Summable fun n : ℕ => (((n:ℝ)+1)*‖c n‖)^2 := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ ((hc.add hf).mul_left 2)
  intro n
  change _ ≤ 2*(c n^2 + (n:ℝ)^2*‖c n‖^2)
  simp only [mul_pow,Real.norm_eq_abs,sq_abs]
  nlinarith only [sq_nonneg ((n:ℝ)*c n-c n)]
lemma virial_bound {n : ℕ} {a c y v C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C)
    (hE : 1 ≤ C * (v ^ 2 + (1+(n:ℝ)^2*a)*y^2)) :
    (n:ℝ)^2*c^2 ≤ C * ((n:ℝ)^2*c^2*(v^2-(n:ℝ)^2*a*y^2) + 3*((n:ℝ)^2*a*y*c)^2) := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h1 : 1 ≤ (n:ℝ)^2*a := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn') ha
  have h2 : (n:ℝ)^2*a ≤ (n:ℝ)^2*a^2 := by nlinarith [mul_le_mul_of_nonneg_left ha (zero_le_one.trans h1)]
  have h3 : 1 + 2*(n:ℝ)^2*a ≤ 3*((n:ℝ)^2*a^2) := by linarith
  have H := mul_le_mul_of_nonneg_left hE (show 0 ≤ (n:ℝ)^2*c^2 by positivity)
  have H' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C*(n:ℝ)^2*c^2*y^2 by positivity)
  nlinarith only [H,H']
lemma virial_end {n : ℕ} {a c y v : ℝ} (h : 1 ≤ a) :
    (n:ℝ)^2*c^2*(y*v) ≤ ((n:ℝ)^2*a*y*c)^2 + (v*c)^2 := by
  have H := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) h) (sq_nonneg ((n:ℝ)^2*y*c))
  nlinarith only [H, sq_nonneg ((n:ℝ)^2*y*c - v*c),sq_nonneg (v*c), sq_nonneg ((n:ℝ)^2*y*c)]
lemma nec_sum {y v : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {c : ℕ → ℝ} {B C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ x ∈ J, 1 ≤ α x) (ys : ∀ n, y n 0 = 0)
    (h : ∀ n : ℕ, Sol (fun t => (n:ℝ)^2*α t) (y n) (v n) J)
    (hE : ∀ n t, t ∈ J → 1 ≤ C * E n α (y n) (v n) t)
    (hB : ∀ (s : Finset ℕ) t, t ∈ J → (∑ n ∈ s, ((n:ℝ)^2*α t*y n t*c n)^2) ≤ B ∧
      (∑ n ∈ s, (v n t*c n)^2) ≤ B) : Summable fun n : ℕ => (n:ℝ)^2 * c n ^ 2 := by
  apply summable_of_sum_le (fun n => by positivity) (c := C*(2*B/Real.pi+3*B))
  intro s
  let V := fun t => ∑ n ∈ s, (n:ℝ)^2*c n ^2*(y n t * v n t)
  let D := fun t => ∑ n ∈ s, (n:ℝ)^2*c n ^2*((v n t)^2-(n:ℝ)^2*α t*(y n t)^2)
  have dV t (ht : t ∈ J) : HasDerivWithinAt V (D t) J t := by
    apply HasDerivWithinAt.fun_sum
    intro n hn
    apply HasDerivWithinAt.const_mul
    have H := ((h n t ht).1).mul ((h n t ht).2)
    convert H using 1 <;> first | rfl | ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope V D Real.pi_pos (fun t ht => (dV t ht).continuousWithinAt)
    (fun t ht => (dV t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have h0 : V 0 = 0 := by simp [V,ys]
  rw [h0,sub_zero,sub_zero] at he
  have hp : Real.pi ∈ J := ⟨Real.pi_pos.le, le_rfl⟩
  have hend : V Real.pi ≤ 2*B := by
    calc
      _ ≤ ∑ n ∈ s, (((n:ℝ)^2*α Real.pi*y n Real.pi*c n)^2+(v n Real.pi*c n)^2) := Finset.sum_le_sum fun n _ => virial_end (ha _ hp)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [(hB s _ hp).1,(hB s _ hp).2]
  have hdt : D t ≤ 2*B/Real.pi := he.le.trans (div_le_div_of_nonneg_right hend Real.pi_pos.le)
  have ht' := Ioo_subset_Icc_self ht
  calc
    _ ≤ ∑ n ∈ s, C*((n:ℝ)^2*c n ^2*((v n t)^2-(n:ℝ)^2*α t*(y n t)^2) + 3*((n:ℝ)^2*α t*y n t*c n)^2) := Finset.sum_le_sum fun n _ => virial_bound (ha _ ht') hC (hE n _ ht')
    _ ≤ _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (add_le_add hdt (mul_le_mul_of_nonneg_left (hB s _ ht').1 (by norm_num))) hC
lemma deriv_coeffs (e : HilbertBasis ℕ ℝ X) {F : ℝ → X} (hf : ContDiffOn ℝ 2 F J)
    {y v : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {c : ℕ → ℝ} (h : ∀ n : ℕ, Sol (fun t => (n:ℝ)^2*α t) (y n) (v n) J)
    (hc : ∀ n x, x ∈ J → inner ℝ (e n) (F x) = y n x*c n) :
    ∃ B : ℝ, ∀ (s : Finset ℕ) t, t ∈ J → (∑ n ∈ s, ((n:ℝ)^2*α t*y n t*c n)^2) ≤ B ∧
      (∑ n ∈ s, (v n t*c n)^2) ≤ B := by
  let d := fun (G : ℝ → X) => derivWithin G J
  have hJ := uniqueDiffOn_Icc Real.pi_pos
  have h1 : ContDiffOn ℝ 1 (d F) J := hf.derivWithin hJ (by norm_num)
  have h2 : ContDiffOn ℝ 0 (d (d F)) J := h1.derivWithin hJ (by norm_num)
  have deq {G : ℝ → X} {a b : ℝ → ℝ} {n : ℕ} (hG : DifferentiableOn ℝ G J)
      (hEq : ∀ t ∈ J, inner ℝ (e n) (G t) = a t*c n)
      (hd : ∀ t ∈ J, HasDerivWithinAt a (b t) J t) (t : ℝ) (ht : t ∈ J) :
      inner ℝ (e n) (d G t) = b t*c n := by
    have H := (innerSL ℝ (e n)).hasFDerivAt.comp_hasDerivWithinAt t (hG t ht).hasDerivWithinAt
    have H' : HasDerivWithinAt (fun t => inner ℝ (e n) (G t)) (b t*c n) J t := (((hd t ht).mul_const (c n)).congr hEq (hEq t ht))
    exact (HasDerivWithinAt.derivWithin H (hJ t ht)).symm.trans (H'.derivWithin (hJ t ht))
  have c1 n := deq (n := n) (hf.differentiableOn (by norm_num)) (hc n) (fun t ht => (h n t ht).1)
  have c2 n := deq (n := n) (h1.differentiableOn (by norm_num)) (c1 n) (fun t ht => (h n t ht).2)
  obtain ⟨b1,hb1⟩ := isCompact_Icc.exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨b2,hb2⟩ := isCompact_Icc.exists_bound_of_continuousOn h2.continuousOn
  refine ⟨b1^2+b2^2,fun s t ht => ?_⟩
  have bd (x : X) : ∑ n ∈ s, (inner ℝ (e n) x)^2 ≤ ‖x‖^2 := by
    simpa [Real.norm_eq_abs] using e.orthonormal.sum_inner_products_le (s := s) x
  constructor
  · have H := bd (d (d F) t)
    simp only [c2 _ t ht,neg_mul,neg_sq] at H
    nlinarith only [H,pow_le_pow_left₀ (norm_nonneg _) (hb2 t ht) 2,sq_nonneg b1]
  · have H := bd (d F t)
    simp only [c1 _ t ht] at H
    nlinarith only [H,pow_le_pow_left₀ (norm_nonneg _) (hb1 t ht) 2,sq_nonneg b2]
end OMA.Attempt
open OMA.Attempt

theorem OMA.solution : type_of% @OMA.S_mo_394413.main := by
  intro e α ha hl u hu
  obtain ⟨m⟩ := make_modes ha hl hu
  ext f
  change ContDiffOn ℝ 2 (fun p : T => P e u p.1 p.2 f) timeTriangle ↔ Summable (fun n : ℕ => (n:ℝ)^2*‖inner ℝ f (e n)‖^2)
  let c := fun n => inner ℝ f (e n)
  have hc : Summable fun n => c n ^ 2 := by simpa [c,sq,real_inner_comm f] using e.summable_inner_mul_inner f f
  have by1 (n : ℕ) t (ht : t ∈ J) : ‖m.y n t‖ ≤ m.M := by
    have H := m.by1 0 (by decide) n t ht
    simp only [jet,pow_zero,mul_one] at H
    exact H.trans (div_le_self m.hm (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have bw1 (n : ℕ) t (ht : t ∈ J) : ‖m.w n t‖ ≤ m.M := by simpa [jet] using m.bw1 0 (by decide) n t ht
  constructor
  · intro hf
    have hp : ContDiffOn ℝ 2 (fun t : ℝ => (t,(0:ℝ))) J := by fun_prop
    have hm : MapsTo (fun t : ℝ => (t,(0:ℝ))) J timeTriangle := fun _ ht => ⟨le_rfl,ht.1,ht.2⟩
    have hh : ContDiffOn ℝ 2 (fun t => P e u t 0 f) J := hf.comp hp hm
    obtain ⟨B,hB⟩ := deriv_coeffs e hh m.hy (c := c) (by
      intro n t ht
      change inner ℝ (e n) (∑' i, (u i t 0*c i) • e i) = _
      simpa only [m.slice] using coords_tsum e _ (scaled_sum hc (k := fun n => u n t 0) (fun i => by simpa only [← m.slice] using by1 i t ht)) n)
    simpa [c,Real.norm_eq_abs] using nec_sum m.hc hl m.yz m.hy m.lo hB
  · intro hf
    apply smooth_sub e f _ _ _ by1 bw1 m.ker
    let q := fun (n : ℕ) t => (n:ℝ)^2*α t
    have cq n : ContinuousOn (q n) J := continuousOn_const.mul ha.continuousOn
    exact product_smooth e (A := fun i n => jet (q n) (m.y n) (m.v n) i) (B := fun i n => jet (q n) (m.w n) (m.z n) i) m.hm c (weight_sum hc hf)
      (fun i _ n => jet_cont (cq n) (m.hy n) i) (fun i _ n => jet_cont (cq n) (m.hw n) i)
      (fun i hi n _ ht => jet_diff (m.hy n) hi ht) (fun i hi n _ ht => jet_diff (m.hw n) hi ht) m.by1 m.bw1