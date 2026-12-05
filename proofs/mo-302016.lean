import OMAStatements.S_mo_302016
open Set Filter MeasureTheory Module
open scoped Topology Interval Manifold ContDiff InnerProductSpace
namespace Bend

def s (z : ℝ) := 1 - z^2
noncomputable def u (z : ℝ) := (s z)^8 / 1000
noncomputable def a (z : ℝ) := 1 - 9*u z
noncomputable def c (z : ℝ) := z^2 + 8*(u z*s z)
noncomputable def l (z : ℝ) := z^2*(72-5832*u z)/a z + s z*(8*s z + z^2*(144-5184*u z))/c z
noncomputable def q (z : ℝ) := Real.sqrt (a z * l z)
noncomputable def ap (z : ℝ) := -3 * (s z)^7 / 1000 * q z / a z
noncomputable def bp (z : ℝ) := q z / s z
noncomputable def alpha (z : ℝ) := ∫ x in 0..z, ap x
noncomputable def beta (z : ℝ) := ∫ x in 0..z, bp x
noncomputable def spin (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
lemma nspin (t : ℝ) : ‖spin t‖ = 1 := by simp [spin, Complex.norm_exp, Complex.mul_re]
lemma nspinSq (t : ℝ) : Complex.normSq (spin t) = 1 := by rw [← Complex.sq_norm, nspin, one_pow]
lemma dspin {g : ℝ → ℝ} {g' z : ℝ} (h : HasDerivAt g g' z) :
    HasDerivAt (fun x => spin (g x)) (spin (g z) * Complex.I * g') z := by
  have hh := h.ofReal_comp.mul_const Complex.I
  refine (show HasDerivAt (fun x : ℝ => spin (g x)) ((↑g' * Complex.I) * spin (g z)) z from
    (Complex.hasDerivAt_exp ((g z : ℂ) * Complex.I)).scomp z hh).congr_deriv (by ring)
lemma ds (z : ℝ) : HasDerivAt s (-2*z) z := by
  exact ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).pow 2)).congr_deriv (by simp [id])
lemma spos {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : 0 ≤ s z := by
  unfold s
  nlinarith [mul_nonneg (show 0 ≤ 1-z by linarith [hz.2]) (show 0 ≤ 1+z by linarith [hz.1])]
lemma sstrict {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) : 0 < s z := by
  unfold s
  nlinarith [mul_pos (show 0 < 1-z by linarith [hz.2]) (show 0 < 1+z by linarith [hz.1])]
lemma szero {z : ℝ} (hc : z ∈ Icc (-1 : ℝ) 1) (hz : z ∉ Ioo (-1 : ℝ) 1) : s z = 0 := by
  rcases hc.1.eq_or_lt with hh | hh
  · rw [← hh]; norm_num [s]
  · have hh' : z = 1 := by by_contra h; exact hz ⟨hh, lt_of_le_of_ne hc.2 h⟩
    rw [hh']; norm_num [s]
lemma upos {z : ℝ} : 0 ≤ u z := by unfold u; positivity
lemma ubound {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : u z ≤ 1/1000 := by
  have hs : s z ≤ 1 := by unfold s; nlinarith
  unfold u
  gcongr
  exact (pow_le_one₀ (spos hz) hs)
lemma abcpos {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : 0 < a z ∧ 0 < c z ∧ 0 < l z := by
  have ha : 0 < a z := by unfold a; linarith [ubound hz]
  have hc : 0 < c z := by
    unfold c
    by_cases h : z = 0
    · norm_num [h, u, s]
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (by positivity [upos (z := z), spos hz])
  have h1 : 0 < 72-5832*u z := by linarith [ubound hz]
  have h2 : 0 < 144-5184*u z := by linarith [ubound hz]
  refine ⟨ha, hc, ?_⟩
  unfold l
  by_cases hh : z = 0
  · subst z
    norm_num [s, u, a, c]
  · exact add_pos_of_pos_of_nonneg (by positivity [sq_pos_of_ne_zero hh]) (by positivity [spos hz])
lemma cdq_ne {z : ℝ} (ha : 0 < a z) (hc : 0 < c z) (hl : 0 < l z) : ContDiffAt ℝ 1 q z := by
  have hq : 0 < a z * l z := mul_pos ha hl
  have h1 : ContDiffAt ℝ 1 a z := by unfold a u s; fun_prop
  have h2 : ContDiffAt ℝ 1 l z := by
    unfold l
    apply ContDiffAt.add
    · apply ContDiffAt.div _ h1 ha.ne'
      unfold u s
      fun_prop
    · refine ContDiffAt.div (f := fun x => s x*(8*s x + x^2*(144-5184*u x))) (g := c) ?_ ?_ hc.ne'
      · unfold u s; fun_prop
      · unfold c u s; fun_prop
  exact (h1.mul h2).sqrt hq.ne'
lemma cdq {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ 1 q z := by
  obtain ⟨ha,hc,hl⟩ := abcpos hz
  exact cdq_ne ha hc hl
lemma prim {g : ℝ → ℝ} {z : ℝ} {U : Set ℝ} (hU : IsOpen U) (hz : uIcc 0 z ⊆ U)
    (h : ContinuousOn g U) : HasDerivAt (fun y => ∫ x in 0..y, g x) (g z) z := by
  have hz' : z ∈ U := hz right_mem_uIcc
  have hcont := (h z hz').continuousAt (hU.mem_nhds hz')
  exact intervalIntegral.integral_hasDerivAt_right (h.mono hz).intervalIntegrable
    (h.stronglyMeasurableAtFilter hU z hz') hcont
lemma prim_cd {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (h : ContDiffOn ℝ 1 g U)
    (hseg : ∀ z ∈ U, uIcc 0 z ⊆ U) : ContDiffOn ℝ 2 (fun y => ∫ x in 0..y, g x) U := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU]
  have hd (z) (hz : z ∈ U) := prim hU (hseg z hz) h.continuousOn
  exact ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,
    by simp, h.congr fun z hz => (hd z hz).deriv⟩
lemma segment {L R z : ℝ} (h0 : (0 : ℝ) ∈ Ioo L R) (hz : z ∈ Ioo L R) : uIcc 0 z ⊆ Ioo L R := by
  intro x hx
  exact ⟨(lt_min h0.1 hz.1).trans_le hx.1, hx.2.trans_lt (max_lt h0.2 hz.2)⟩
lemma dbeta {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) : HasDerivAt beta (q z / s z) z := by
  apply prim isOpen_Ioo (segment (by norm_num) hz)
  intro x hx
  have h := (cdq (Ioo_subset_Icc_self hx)).continuousAt
  have hh : ContinuousAt s x := by unfold s; fun_prop
  exact (h.div hh (sstrict hx).ne').continuousWithinAt
lemma alpha_props : ∀ z ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 2 alpha z ∧ HasDerivAt alpha (ap z) z := by
  let V := {x : ℝ | 0 < a x ∧ 0 < c x ∧ 0 < l x}
  have hV (x : ℝ) (hx : x ∈ V) : V ∈ 𝓝 x := by
    obtain ⟨ha,hc,hl⟩ := hx
    have ha' : ContinuousAt a x := by unfold a u s; fun_prop
    have hc' : ContinuousAt c x := by unfold c u s; fun_prop
    have hl' : ContinuousAt l x := by
      unfold l
      apply ContinuousAt.add
      · apply ContinuousAt.div _ ha' ha.ne'
        unfold u s; fun_prop
      · apply ContinuousAt.div _ hc' hc.ne'
        unfold u s; fun_prop
    have h := ha'.tendsto.eventually (Ioi_mem_nhds ha)
    have h' := hc'.tendsto.eventually (Ioi_mem_nhds hc)
    have h'' := hl'.tendsto.eventually (Ioi_mem_nhds hl)
    filter_upwards [h,h',h''] with y hy hy' hy''
    exact ⟨hy,hy',hy''⟩
  obtain ⟨L,L',hL,hLV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV (-1) (abcpos (by norm_num)))
  obtain ⟨R',R,hR,hRV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV 1 (abcpos (by norm_num)))
  have hbig : Ioo L R ⊆ V := by
    intro x hx
    by_cases h1 : x < -1
    · exact hLV ⟨hx.1, h1.trans hL.2⟩
    by_cases h2 : 1 < x
    · exact hRV ⟨hR.1.trans h2, hx.2⟩
    exact abcpos ⟨le_of_not_gt h1, le_of_not_gt h2⟩
  have hh : Icc (-1 : ℝ) 1 ⊆ Ioo L R := fun _ hx => ⟨hL.1.trans_le hx.1, hx.2.trans_lt hR.2⟩
  have hp : ContDiffOn ℝ 1 ap (Ioo L R) := by
    intro x hx
    obtain ⟨ha,hc,hl⟩ := hbig hx
    have hQ := cdq_ne ha hc hl
    apply ContDiffAt.contDiffWithinAt
    unfold ap
    apply ContDiffAt.div _ _ ha.ne'
    · unfold s; fun_prop
    · unfold a u s; fun_prop
  have hseg (z : ℝ) (hz : z ∈ Ioo L R) := segment (hh (by norm_num)) hz
  intro z hz
  exact ⟨((prim_cd isOpen_Ioo hp hseg) z (hh hz)).contDiffAt (isOpen_Ioo.mem_nhds (hh hz)),
    prim isOpen_Ioo (hseg z (hh hz)) hp.continuousOn⟩

noncomputable def edge (k : ℕ) (r : ℝ → ℂ) (b : ℝ → ℝ) (z : ℝ) : ℂ :=
  if z ∈ Ioo (-1 : ℝ) 1 then (s z : ℂ)^k * r z * spin (b z) else 0
lemma edge_bound (k : ℕ) (r : ℝ → ℂ) (b : ℝ → ℝ) (z : ℝ) :
    ‖edge k r b z‖ ≤ |s z|^k * ‖r z‖ := by
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1
  · simp [edge, hz, norm_pow, nspin, Complex.norm_real, Real.norm_eq_abs]
  · simp [edge, hz]; positivity
lemma edge_cont (k : ℕ) (hk : 0 < k) {r : ℝ → ℂ} (b : ℝ → ℝ) {z : ℝ}
    (hr : ContinuousAt r z) (hz : s z = 0) : ContinuousAt (edge k r b) z := by
  have hz' : z ∉ Ioo (-1 : ℝ) 1 := fun hh => (sstrict hh).ne' hz
  have ht : ContinuousAt (fun x => |s x|^k * ‖r x‖) z := by
    apply ContinuousAt.mul _ hr.norm
    unfold s
    fun_prop
  have hlim : Tendsto (fun x => |s x|^k * ‖r x‖) (𝓝 z) (𝓝 0) := by
    simpa only [hz, abs_zero, zero_pow hk.ne', zero_mul] using ht.tendsto
  rw [ContinuousAt, show edge k r b z = 0 by simp [edge, hz'], tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall (edge_bound k r b)) hlim
lemma edge_deriv (k : ℕ) (hk : 1 < k) {r : ℝ → ℂ} (b : ℝ → ℝ) {z : ℝ}
    (hr : ContinuousAt r z) (hz : s z = 0) : HasDerivAt (edge k r b) 0 z := by
  have hz' : z ∉ Ioo (-1 : ℝ) 1 := fun hh => (sstrict hh).ne' hz
  have ht : ContinuousAt (fun x => |x+z| * |s x|^(k-1) * ‖r x‖) z := by
    apply ContinuousAt.mul _ hr.norm
    unfold s
    fun_prop
  have hlim : Tendsto (fun x => |x+z| * |s x|^(k-1) * ‖r x‖) (𝓝[≠] z) (𝓝 0) := by
    have hkn : k-1 ≠ 0 := by omega
    simpa only [hz, abs_zero, zero_pow hkn, mul_zero, zero_mul] using ht.tendsto.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin (a := z) (s := ({z} : Set ℝ)ᶜ)] with x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hsx : s x = -(x-z)*(x+z) := by unfold s at *; nlinarith
  rw [slope_def_module, show edge k r b z = 0 by simp [edge, hz'], sub_zero, norm_smul, norm_inv, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (edge_bound k r b x) (by positivity)).trans_eq ?_
  have hp : |s x|^k = |s x| * |s x|^(k-1) := by
    conv_lhs => rw [show k = 1 + (k-1) by omega, pow_add, pow_one]
  rw [hp, show |s x| = |x-z| * |x+z| by rw [hsx, abs_mul, abs_neg] ]
  field_simp [abs_ne_zero.mpr hx']
noncomputable def twist (k : ℕ) (r r' : ℝ → ℂ) (q : ℝ → ℝ) (z : ℝ) : ℂ :=
  (-2 * (k : ℂ) * Complex.ofRealCLM z + Complex.I * Complex.ofRealCLM (q z)) * r z + Complex.ofRealCLM (s z) * r' z
lemma edge_d {k : ℕ} (hk : 1 < k) {r r' : ℝ → ℂ} {q b : ℝ → ℝ} {z : ℝ}
    (hr : z ∈ Icc (-1 : ℝ) 1 → ContinuousAt r z)
    (hd : z ∈ Ioo (-1 : ℝ) 1 → HasDerivAt r (r' z) z)
    (hb : z ∈ Ioo (-1 : ℝ) 1 → HasDerivAt b (q z / s z) z) :
    HasDerivAt (edge k r b) (edge (k-1) (twist k r r' q) b z) z := by
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1
  · rw [edge, if_pos hz]
    have h := ((((ds z).ofReal_comp.pow k).mul (hd hz)).mul (dspin (hb hz)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · change (_ + (s z : ℂ)^k * r' z) * spin (b z) + ((s z : ℂ)^k * r z) * _ = _
      have hz0 : (s z : ℂ) ≠ 0 := by exact_mod_cast (sstrict hz).ne'
      rw [show (s z : ℂ)^k = (s z : ℂ)^(k-1) * (s z : ℂ) by
        conv_lhs => rw [show k = k-1+1 by omega, pow_succ] ]
      simp only [twist, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
      field_simp
      ring
    · filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
      simp [edge, hy]
  · rw [edge, if_neg hz]
    by_cases hc : z ∈ Icc (-1 : ℝ) 1
    · exact edge_deriv k hk b (hr hc) (szero hc hz)
    · apply (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hc] with y hy
      exact if_neg (fun hh => hy (Ioo_subset_Icc_self hh))
lemma edge_smooth {r r' : ℝ → ℂ} {q b : ℝ → ℝ}
    (hr : ∀ z ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 r z)
    (hr' : ∀ z ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 r' z)
    (hq : ∀ z ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 q z)
    (hd : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt r (r' z) z)
    (hb : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt b (q z / s z) z) :
    ContDiff ℝ 2 (edge 3 r b) := by
  have h1 (z : ℝ) : HasDerivAt (edge 3 r b) (edge 2 (twist 3 r r' q) b z) z :=
    edge_d (by decide) (fun h => (hr z h).continuousAt) (hd z) (hb z)
  have hcd (z) (h : z ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ 1 (twist 3 r r' q) z := by
    have := hr z h
    have := hr' z h
    have := hq z h
    unfold twist s
    fun_prop
  let m := twist 3 r r' q
  have h2 (z : ℝ) : HasDerivAt (edge 2 m b) (edge 1 (twist 2 m (deriv m) q) b z) z :=
    edge_d (by decide) (fun h => (hcd z h).continuousAt)
      (fun h => ((hcd z (Ioo_subset_Icc_self h)).differentiableAt one_ne_zero).hasDerivAt) (hb z)
  have hc : Continuous (edge 1 (twist 2 m (deriv m) q) b) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z ∈ Icc (-1 : ℝ) 1
    · have hM : ContinuousAt m z := (hcd z h).continuousAt
      have hMd : ContinuousAt (deriv m) z := ((hcd z h).derivWithin (m := 0) (by simp)).continuousAt
      have hQ := (hq z h).continuousAt
      have hr : ContinuousAt (twist 2 m (deriv m) q) z := by unfold twist s; fun_prop
      by_cases h' : z ∈ Ioo (-1 : ℝ) 1
      · have hb' := (hb z h').continuousAt
        have hsp : Continuous spin := by unfold spin; fun_prop
        have hh := hsp.continuousAt.comp hb'
        unfold Function.comp at hh
        have hx : ContinuousAt (fun x : ℝ => ((s x : ℝ) : ℂ)^1) z := by unfold s; fun_prop
        refine ((hx.mul hr).mul hh).congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds h'] with y hy
        simp [edge, hy]
      · exact edge_cont 1 (by decide) b hr (szero h h')
    · refine (show ContinuousAt (fun _ : ℝ => (0 : ℂ)) z from continuousAt_const).congr ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with y hy
      simp [edge, show y ∉ Ioo (-1 : ℝ) 1 from fun hh => hy (Ioo_subset_Icc_self hh)]
  have h1eq : deriv (edge 3 r b) = edge 2 m b := funext fun z => (h1 z).deriv
  have h2eq : deriv (edge 2 m b) = edge 1 (twist 2 m (deriv m) q) b := funext fun z => (h2 z).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, h1eq]
  exact ⟨fun z => (h1 z).differentiableAt, by simp,
    contDiff_one_iff_deriv.mpr ⟨fun z => (h2 z).differentiableAt, h2eq ▸ hc⟩⟩

noncomputable def C (z : ℝ) := Real.sqrt (c z)
noncomputable def A (z : ℝ) := Complex.ofRealCLM (Real.sqrt (a z)) * spin (alpha z)
noncomputable def K : ℝ := (Real.sqrt 1000)⁻¹
noncomputable def B := edge 3 (fun _ => (K : ℂ)) beta
noncomputable def BD := edge 2 (twist 3 (fun _ => (K : ℂ)) (fun _ => 0) q) beta
noncomputable def da (z : ℝ) := 144*(s z)^7/1000*z
noncomputable def AD (z : ℝ) : ℂ := spin (alpha z) *
  (((da z / (2 * Real.sqrt (a z)) : ℝ) : ℂ) + Complex.I * ((Real.sqrt (a z)*ap z : ℝ) : ℂ))
noncomputable def CD (z : ℝ) := z*(1-72*u z)/Real.sqrt (c z)
lemma du (z : ℝ) : HasDerivAt u (-16 * s z ^ 7 / 1000 * z) z := by
  refine (((ds z).pow 8).div_const 1000).congr_deriv ?_
  norm_num; ring
lemma dA_aux (z : ℝ) : HasDerivAt a (da z) z := by
  refine ((hasDerivAt_const z (1 : ℝ)).sub ((du z).const_mul 9)).congr_deriv ?_
  unfold da
  ring
lemma dC (z : ℝ) (hc : 0 < c z) : HasDerivAt C (CD z) z := by
  have h := (((hasDerivAt_id z).pow 2).add (((du z).mul (ds z)).const_mul 8))
  have hh : HasDerivAt c (2*z*(1-72*u z)) z := by
    refine h.congr_deriv ?_
    simp only [id_eq, Nat.reduceSubDiff, pow_one]
    unfold u
    ring
  refine (hh.sqrt hc.ne').congr_deriv ?_
  unfold CD
  ring
lemma dA {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : HasDerivAt A (AD z) z := by
  have hs := dspin (alpha_props z hz).2
  refine ((((dA_aux z).sqrt (abcpos hz).1.ne').ofReal_comp).mul hs).congr_deriv ?_
  simp only [AD, Complex.ofReal_mul]
  ring
lemma dB (z : ℝ) : HasDerivAt B (BD z) z :=
  edge_d (by decide) (fun _ => continuousAt_const) (fun _ => hasDerivAt_const _ _) dbeta
lemma cdB : ContDiff ℝ 2 B :=
  edge_smooth (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
    (fun _ => cdq) (fun _ _ => hasDerivAt_const _ _) (fun _ => dbeta)
lemma cdA {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ 2 A z := by
  have haa : ContDiffAt ℝ 2 a z := by unfold a u s; fun_prop
  have hh : ContDiffAt ℝ 2 (fun x => Real.sqrt (a x)) z := haa.sqrt (abcpos hz).1.ne'
  have ha := (alpha_props z hz).1
  have hsp : ContDiff ℝ 2 spin := by
    change ContDiff ℝ 2 (fun t : ℝ => Complex.exp (Complex.ofRealCLM t * Complex.I))
    fun_prop
  unfold A
  fun_prop
lemma cdC {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ 2 C z := by
  have h : ContDiffAt ℝ 2 c z := by unfold c u s; fun_prop
  exact h.sqrt (abcpos hz).2.1.ne'
lemma Ksq : K^2 = (1 : ℝ)/1000 := by unfold K; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma nA {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : Complex.normSq (A z) = a z := by
  rw [A, Complex.normSq_mul, nspinSq, mul_one, Complex.ofRealCLM_apply, Complex.normSq_ofReal]
  simpa only [pow_two] using Real.sq_sqrt (abcpos hz).1.le
lemma nB {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : Complex.normSq (B z) = s z ^ 6 / 1000 := by
  by_cases h : z ∈ Ioo (-1 : ℝ) 1
  · simp only [B, edge, h, if_pos, Complex.normSq_mul, map_pow, nspinSq, mul_one, Complex.normSq_ofReal]
    rw [← pow_two K, Ksq]
    ring
  · simp [B, edge, h, szero hz h]
lemma ap_relation (z : ℝ) : ap z * s z = -3 * u z * q z / a z := by unfold ap u; ring
lemma qsquare {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : q z ^ 2 = a z * l z := by
  obtain ⟨ha,_,hl⟩ := abcpos hz
  exact Real.sq_sqrt (mul_nonneg ha.le hl.le)
lemma energy (z r t : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
    s z * ((z*(81*u z-1)/Real.sqrt (a z)*r)^2 + (Real.sqrt (a z)*(t+ap z*s z*r))^2) +
    s z * u z * ((-9*z*r)^2 + (3*t+q z*r)^2) +
    (z*(1-72*u z)/Real.sqrt (c z)*s z*r)^2 = s z*(r^2+t^2) := by
  obtain ⟨ha,hc,_⟩ := abcpos hz
  have hA := Real.sq_sqrt ha.le
  have hC := Real.sq_sqrt hc.le
  have hQ := qsquare hz
  rw [ap_relation]
  simp only [mul_pow, div_pow, hA, hC]
  have ht : a z * (t + -3*u z*q z/a z*r)^2 + u z*(3*t+q z*r)^2 = t^2 + u z*l z*r^2 := by
    field_simp [ha.ne']
    unfold a at *
    linear_combination u z * r^2 * hQ
  calc
    _ = s z * (a z * (t + -3*u z*q z/a z*r)^2 + u z*(3*t+q z*r)^2) +
      s z * (z^2*(81*u z-1)^2/a z + u z*81*z^2 + z^2*(1-72*u z)^2*s z/c z)*r^2 := by ring
    _ = _ := by
      rw [ht]
      unfold l
      field_simp [ha.ne', hc.ne']
      unfold a c s
      ring
lemma AD_identity (z r t : ℝ) (ha : 0 < a z) :
    ((s z*r : ℝ) : ℂ) * AD z + A z * (((-z*r : ℝ) : ℂ) + Complex.I * t) =
    spin (alpha z) * (((z*(81*u z-1)/Real.sqrt (a z)*r : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt (a z)*(t+ap z*s z*r) : ℝ) : ℂ)) := by
  have hq : ((Real.sqrt (a z) : ℝ) : ℂ)^2 = (a z : ℂ) := by exact_mod_cast Real.sq_sqrt ha.le
  have hh : ((Real.sqrt (a z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ha).ne'
  simp only [AD, A, Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp
  linear_combination (norm := skip) (-2 * spin (alpha z) * z * r) * hq
  simp only [da, a, u, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring
lemma BD_identity (z r t : ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    ((s z*r : ℝ) : ℂ)*BD z + B z*(3*(((-z*r : ℝ) : ℂ) + Complex.I*t)) =
    B z*(((-9*z*r : ℝ) : ℂ) + Complex.I*((3*t+q z*r : ℝ) : ℂ)) := by
  simp only [BD, B, edge, hz, if_pos, twist, Complex.ofRealCLM_apply,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_ofNat]
  push_cast
  ring

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
open OMA.S_mo_302016
noncomputable def w (p : E 3) : ℂ := Complex.ofRealCLM (p 0) + Complex.I * Complex.ofRealCLM (p 1)
noncomputable def pack (p q : ℂ) (z : ℝ) : E 5 := WithLp.toLp 2 ![p.re,p.im,q.re,q.im,z]
noncomputable def extend (U V : ℝ → ℂ) (W : ℝ → ℝ) (p : E 3) : E 5 :=
  pack (U (p 2) * w p) (V (p 2) * (w p)^3) (W (p 2))
noncomputable def F := extend A B C
lemma pack_norm (p q : ℂ) (z : ℝ) : ‖pack p q z‖^2 = Complex.normSq p + Complex.normSq q + z^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
  change ‖p.re‖^2+‖p.im‖^2+‖q.re‖^2+‖q.im‖^2+‖z‖^2 = _
  simp only [Real.norm_eq_abs, sq_abs, Complex.normSq_apply]
  ring
lemma norm_sum (a b : ℝ) : Complex.normSq ((a : ℂ) + Complex.I * b) = a^2+b^2 := by
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two]
lemma w_norm (p : E 3) : Complex.normSq (w p) = p 0 ^ 2 + p 1 ^ 2 := norm_sum _ _
lemma e3_norm (p : E 3) : ‖p‖^2 = Complex.normSq (w p) + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, w_norm]
  simp [Real.norm_eq_abs, sq_abs]
lemma proj_cd (i : Fin 3) (p : E 3) : ContDiffAt ℝ 2 (fun x : E 3 => x i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
lemma w_cd (p : E 3) : ContDiffAt ℝ 2 w p := by
  unfold w
  have h0 := proj_cd 0 p
  have h1 := proj_cd 1 p
  fun_prop
lemma extend_cd {U V : ℝ → ℂ} {W : ℝ → ℝ} {p : E 3}
    (hu : ContDiffAt ℝ 2 U (p 2)) (hv : ContDiffAt ℝ 2 V (p 2)) (hw' : ContDiffAt ℝ 2 W (p 2)) :
    ContDiffAt ℝ 2 (extend U V W) p := by
  have hz := proj_cd 2 p
  have hw := w_cd p
  have p1 : ContDiffAt ℝ 2 (fun x : E 3 => U (x 2) * w x) p := by fun_prop
  have p2 : ContDiffAt ℝ 2 (fun x : E 3 => V (x 2) * (w x)^3) p := by fun_prop
  have p3 : ContDiffAt ℝ 2 (fun x : E 3 => W (x 2)) p := by fun_prop
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).symm.contDiff.contDiffAt.comp p
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp p p1
  · exact Complex.imCLM.contDiff.contDiffAt.comp p p1
  · exact Complex.reCLM.contDiff.contDiffAt.comp p p2
  · exact Complex.imCLM.contDiff.contDiffAt.comp p p2
  · exact p3

noncomputable def line (p v : E 3) (t : ℝ) : E 3 := p + t • v
lemma dline (p v : E 3) : HasDerivAt (line p v) v 0 :=
  (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (by simp)
lemma dcoord (p v : E 3) (i : Fin 3) : HasDerivAt (fun t => line p v t i) (v i) 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (dline p v)
lemma dw (p v : E 3) : HasDerivAt (fun t => w (line p v t)) (w v) 0 :=
  ((dcoord p v 0).ofReal_comp.add ((dcoord p v 1).ofReal_comp.const_mul Complex.I))
@[simp] lemma line0 (p v : E 3) : line p v 0 = p := by simp [line]
lemma extend_d {U V : ℝ → ℂ} {W : ℝ → ℝ} {p v : E 3} {a b : ℂ} {c : ℝ}
    (hd : DifferentiableAt ℝ (extend U V W) p)
    (ha : HasDerivAt U a (p 2)) (hb : HasDerivAt V b (p 2)) (hc : HasDerivAt W c (p 2)) :
    fderiv ℝ (extend U V W) p v = pack
      ((v 2 : ℂ)*a*w p + U (p 2)*w v)
      ((v 2 : ℂ)*b*(w p)^3+V (p 2)*(3*(w p)^2*w v)) (v 2*c) := by
  have hbase := (show HasFDerivAt (extend U V W) (fderiv ℝ (extend U V W) p) (line p v 0) by simpa using hd.hasFDerivAt).comp_hasDerivAt 0 (dline p v)
  have hz := dcoord p v 2
  have hA := ha.scomp_of_eq 0 hz (by rw [line0])
  have hB := hb.scomp_of_eq 0 hz (by rw [line0])
  have hC := hc.scomp_of_eq 0 hz (by rw [line0])
  have h1 := hA.mul (dw p v)
  have h2 := hB.mul ((dw p v).pow 3)
  apply PiLp.ext
  intro i
  have hi : deriv (fun t => (extend U V W (line p v t)) i) 0 = (fderiv ℝ (extend U V W) p v) i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hbase).deriv
  rw [← hi]
  fin_cases i
  · simpa only [line0, Function.comp_apply, Algebra.smul_def] using!
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1).deriv
  · simpa only [line0, Function.comp_apply, Algebra.smul_def] using!
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1).deriv
  · simpa only [line0, Function.comp_apply, Pi.pow_apply, Algebra.smul_def,
      Nat.reduceSubDiff, Nat.cast_ofNat] using! (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h2).deriv
  · simpa only [line0, Function.comp_apply, Pi.pow_apply, Algebra.smul_def,
      Nat.reduceSubDiff, Nat.cast_ofNat] using! (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h2).deriv
  · exact hC.deriv
lemma ortho {p : RoundSphere 2} (v : TangentSpace (𝓡 2) p) :
    let d : E 3 := mvfderiv (𝓡 2) (fun x : RoundSphere 2 => (x : E 3)) p v
    (p : E 3) 0 * d 0 + (p : E 3) 1 * d 1 + (p : E 3) 2 * d 2 = 0 := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro d
  have h : d ∈ (ℝ ∙ (p : E 3))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 2) p]
    exact ⟨v,rfl⟩
  have h' := Submodule.mem_orthogonal_singleton_iff_inner_left.mp h
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm] using h'
lemma inner_linear {V W X : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (D : V →L[ℝ] W) (T : V →L[ℝ] X) (h : ∀ v, ‖D v‖ ^ 2 = ‖T v‖ ^ 2) (v w : V) :
    ⟪D v,D w⟫_ℝ = ⟪T v,T w⟫_ℝ := by
  have hh := h (v+w)
  rw [map_add, map_add, norm_add_sq_real, norm_add_sq_real, h v, h w] at hh
  linarith
lemma relative (x y z dx dy dz S : ℝ) (hS : x^2+y^2=S) (hn : S ≠ 0)
    (ht : x*dx+y*dy+z*dz=0) :
    (dx : ℂ)+Complex.I*dy = ((x : ℂ)+Complex.I*y)*
      (((-z*(dz/S) : ℝ) : ℂ) + Complex.I * (((x*dy-y*dx)/S : ℝ) : ℂ)) := by
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  · field_simp
    linear_combination dx * (-hS) + x * ht
  · field_simp
    linear_combination dy * (-hS) + y * ht
lemma horizontal (p : RoundSphere 2) : Complex.normSq (w p) = s ((p : E 3) 2) := by
  have h := e3_norm (p : E 3)
  rw [norm_eq_of_mem_sphere p] at h
  unfold s
  linarith
lemma zbound (p : RoundSphere 2) : (p : E 3) 2 ∈ Icc (-1 : ℝ) 1 := by
  have h := horizontal p
  have hp := Complex.normSq_nonneg (w p)
  unfold s at h
  constructor
  · by_contra! hh
    nlinarith [mul_pos (show 0 < -(p : E 3) 2 - 1 by linarith) (show 0 < -(p : E 3) 2 + 1 by linarith)]
  · by_contra! hh
    nlinarith [mul_pos (show 0 < (p : E 3) 2 - 1 by linarith) (show 0 < (p : E 3) 2 + 1 by linarith)]
lemma F_mem (p : RoundSphere 2) : F p ∈ Metric.sphere (0 : E 5) 1 := by
  let z := (p : E 3) 2
  have hz : z ∈ Icc (-1 : ℝ) 1 := zbound p
  have hh : Complex.normSq (w p) = s z := horizontal p
  have h : ‖F p‖^2 = 1 := by
    change ‖pack (A z * w p) (B z * (w p)^3) (C z)‖^2 = 1
    rw [pack_norm, Complex.normSq_mul, Complex.normSq_mul, map_pow, hh, nA hz, nB hz,
      show C z^2 = c z from Real.sq_sqrt (abcpos hz).2.1.le]
    unfold a c u
    rw [show z^2 = 1 - s z by unfold s; ring]
    ring
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (F p)]
lemma F_cd (p : RoundSphere 2) : ContDiffAt ℝ 2 F (p : E 3) :=
  extend_cd (cdA (zbound p)) cdB.contDiffAt (cdC (zbound p))
lemma F_iso (p : RoundSphere 2) (v : E 3)
    (ht : (p : E 3) 0 * v 0 + (p : E 3) 1 * v 1 + (p : E 3) 2 * v 2 = 0) :
    ‖fderiv ℝ F (p : E 3) v‖^2 = ‖v‖^2 := by
  let z := (p : E 3) 2
  have hz : z ∈ Icc (-1 : ℝ) 1 := zbound p
  have hh : Complex.normSq (w p) = s z := horizontal p
  have e := extend_d (v := v) ((F_cd p).differentiableAt (by norm_num)) (dA hz) (dB z) (dC z (abcpos hz).2.1)
  change fderiv ℝ F (p : E 3) v = pack
    ((v 2 : ℂ)*AD z*w p + A z*w v) ((v 2 : ℂ)*BD z*(w p)^3+B z*(3*(w p)^2*w v)) (v 2*CD z) at e
  rw [e, pack_norm, e3_norm]
  by_cases hi : z ∈ Ioo (-1 : ℝ) 1
  · let r := v 2 / s z
    let t := ((p : E 3) 0 * v 1 - (p : E 3) 1 * v 0) / s z
    have hr : v 2 = s z * r := by dsimp [r]; field_simp [(sstrict hi).ne']
    have hw : w v = w p * (((-z*r : ℝ) : ℂ) + Complex.I*(t : ℂ)) :=
      relative _ _ z _ _ (v 2) (s z) ((w_norm _).symm.trans hh) (sstrict hi).ne' ht
    rw [hr, hw]
    have h1 : ((s z*r : ℝ) : ℂ)*AD z*w p + A z*(w p*(((-z*r : ℝ) : ℂ)+Complex.I*t)) =
      w p * (((s z*r : ℝ) : ℂ)*AD z + A z*(((-z*r : ℝ) : ℂ)+Complex.I*t)) := by ring
    have h2 : ((s z*r : ℝ) : ℂ)*BD z*(w p)^3 + B z*(3*(w p)^2*(w p*(((-z*r : ℝ) : ℂ)+Complex.I*t))) =
      (w p)^3 * (((s z*r : ℝ) : ℂ)*BD z + B z*(3*(((-z*r : ℝ) : ℂ)+Complex.I*t))) := by ring
    rw [h1, h2, AD_identity z r t (abcpos hz).1, BD_identity z r t hi]
    simp only [Complex.normSq_mul, map_pow, hh, nspinSq, one_mul, norm_sum, nB hz]
    have hu : s z^3 * (s z^6/1000) = s z*u z := by unfold u; ring
    rw [← mul_assoc (s z^3) (s z^6/1000), hu]
    calc
      _ = s z*(r^2+t^2) := by convert energy z r t hz using 1 <;> unfold CD <;> ring
      _ = _ := by unfold s; ring
  · have hs := szero hz hi
    have hw : w p = 0 := Complex.normSq_eq_zero.mp (hh.trans hs)
    have hx : (p : E 3) 0 = 0 ∧ (p : E 3) 1 = 0 := by
      have h := (w_norm (p : E 3)).symm.trans (hh.trans hs)
      constructor <;> nlinarith [sq_nonneg ((p : E 3) 0), sq_nonneg ((p : E 3) 1)]
    have hz0 : z ≠ 0 := by unfold s at hs; intro H; rw [H] at hs; norm_num at hs
    have hv : v 2 = 0 := by
      rw [hx.1, hx.2, zero_mul, zero_mul, zero_add, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_left hz0
    have ha : a z = 1 := by simp [a, u, hs]
    simp [hw, hv, Complex.normSq_mul, nA hz, ha]
lemma pole_mem (z : ℝ) (hz : z^2 = 1) : (WithLp.toLp 2 ![0,0,z] : E 3) ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ![0,0,z] : E 3)
  rw [Fin.sum_univ_three] at h
  change _ = ‖(0 : ℝ)‖^2 + ‖(0 : ℝ)‖^2 + ‖z‖^2 at h
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, Real.norm_eq_abs, sq_abs, hz] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0,0,z] : E 3)]
lemma F_cross : ∃ x y : RoundSphere 2, x ≠ y ∧ F x = F y := by
  let x : RoundSphere 2 := ⟨WithLp.toLp 2 ![0,0,1], pole_mem 1 (by norm_num)⟩
  let y : RoundSphere 2 := ⟨WithLp.toLp 2 ![0,0,-1], pole_mem (-1) (by norm_num)⟩
  refine ⟨x,y,?_,?_⟩
  · intro h
    have he := congrArg (fun v : RoundSphere 2 => (v : E 3) 2) h
    change (1 : ℝ) = -1 at he
    norm_num at he
  · have hx : w x = 0 := by change (Complex.ofRealCLM 0 + Complex.I * Complex.ofRealCLM 0) = 0; simp
    have hy : w y = 0 := by change (Complex.ofRealCLM 0 + Complex.I * Complex.ofRealCLM 0) = 0; simp
    change pack (A 1*w x) (B 1*w x^3) (C 1) = pack (A (-1)*w y) (B (-1)*w y^3) (C (-1))
    rw [hx, hy]
    norm_num [C, c, u, s]
end Bend

open Bend OMA.S_mo_302016
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_302016.main := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let f : RoundSphere 2 → RoundSphere 4 := fun p => ⟨F p, F_mem p⟩
  have hsrc : ContMDiff (𝓡 2) 𝓘(ℝ,E 3) 2 (fun x : RoundSphere 2 => (x : E 3)) := contMDiff_coe_sphere
  have htgt : ContMDiff (𝓡 4) 𝓘(ℝ,E 5) 2 (fun x : RoundSphere 4 => (x : E 5)) := contMDiff_coe_sphere
  have hf : ContMDiff (𝓡 2) (𝓡 4) 2 f := by
    apply ContMDiff.codRestrict_sphere _ F_mem
    intro p
    exact (F_cd p).contMDiffAt.comp p (hsrc p)
  refine ⟨f,hf,?_,?_⟩
  · intro p v w
    have hf' := (hf p).mdifferentiableAt (by norm_num)
    have hF := (F_cd p).contMDiffAt.mdifferentiableAt (by norm_num)
    have hsrc' := (hsrc p).mdifferentiableAt (by norm_num)
    have htgt' := (htgt (f p)).mdifferentiableAt (by norm_num)
    let D := mvfderiv (𝓡 2) (fun z : RoundSphere 2 => F z) p
    let T := mvfderiv (𝓡 2) (fun z : RoundSphere 2 => (z : E 3)) p
    have he (vv : TangentSpace (𝓡 2) p) : D vv = fderiv ℝ F (p : E 3) (T vv) := by
      have hh := mfderiv_comp p hF hsrc'
      rw [mfderiv_eq_fderiv] at hh
      exact congrArg (fun L => L vv) hh
    have he' (vv : TangentSpace (𝓡 2) p) : D vv =
        mvfderiv (𝓡 4) (fun z : RoundSphere 4 => (z : E 5)) (f p) (mfderiv (𝓡 2) (𝓡 4) f p vv) := by
      exact congrArg (fun L => L vv) (mfderiv_comp p htgt' hf')
    have hh := inner_linear D T (fun vv => by rw [he]; exact F_iso p (T vv) (ortho vv)) v w
    rw [he' v, he' w] at hh
    exact hh
  · obtain ⟨x,y,hxy,heq⟩ := F_cross
    exact ⟨x,y,hxy,Subtype.ext heq⟩
