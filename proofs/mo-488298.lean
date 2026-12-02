import OMAStatements.S_mo_488298
import Mathlib


namespace W200T

open Complex

def S : Set ℂ := {z | ‖z‖ = 1 ∨ (z.im = 0 ∧ 1 ≤ z.re ∧ z.re ≤ 2)}

noncomputable def sf (z : ℂ) : ℝ := max 0 (z.re - 1)

lemma sf_cont : Continuous sf := by unfold sf; fun_prop

lemma cases_S {z : ℂ} (hz : z ∈ S) :
    (‖z‖ = 1 ∧ sf z = 0) ∨ (z.im = 0 ∧ z.re = 1 + sf z ∧ 0 ≤ sf z ∧ sf z ≤ 1) := by
  rcases hz with h | ⟨h1, h2, h3⟩
  · left
    refine ⟨h, ?_⟩
    have := Complex.re_le_norm z
    unfold sf
    rw [max_eq_left (by linarith)]
  · right
    unfold sf
    rw [max_eq_right (by linarith)]
    refine ⟨h1, by ring, by linarith, by linarith⟩

lemma seg_mem {z : ℂ} (h1 : z.im = 0) (h2 : 1 ≤ z.re) (h3 : z.re ≤ 2) : z ∈ S :=
  Or.inr ⟨h1, h2, h3⟩

lemma sf_le {z : ℂ} (hz : z ∈ S) : sf z ≤ 1 := by
  rcases cases_S hz with h | h
  · rw [h.2]; norm_num
  · exact h.2.2.2

lemma sf_nonneg (z : ℂ) : 0 ≤ sf z := le_max_left _ _

abbrev Xs := S

noncomputable def a0 : Xs := ⟨2, seg_mem (by simp) (by norm_num) (by norm_num)⟩

def Aset : Set Xs := {x | ‖(x : ℂ)‖ = 1 ∨ (x : ℂ) = 2}

lemma sf_two : sf 2 = 1 := by unfold sf; norm_num

lemma r_mem1 (z : ℂ) (hz : z ∈ S) (t : ℝ) (ht : 0 ≤ t) :
    z + ((min 1 (sf z * (1 + t)) - sf z : ℝ) : ℂ) ∈ S := by
  rcases cases_S hz with h | h
  · rw [h.2]; simp only [zero_mul, min_eq_right zero_le_one, sub_zero, ofReal_zero, add_zero]
    exact hz
  · apply seg_mem
    · simp [h.1]
    · simp only [add_re, ofReal_re]
      have : 0 ≤ min 1 (sf z * (1 + t)) := le_min zero_le_one (by nlinarith [h.2.2.1])
      linarith [h.2.1]
    · simp only [add_re, ofReal_re]
      have : min 1 (sf z * (1 + t)) ≤ 1 := min_le_left _ _
      linarith [h.2.1]

lemma r_mem2 (z : ℂ) (hz : z ∈ S) (t : unitInterval) :
    max 0 (sf z * (1 + (t : ℝ)) - 1) ∈ unitInterval := by
  have h1 := sf_le hz
  have h0 := sf_nonneg z
  have ht1 := t.2.2
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  nlinarith

noncomputable def rr : C(Xs × unitInterval, Xs × unitInterval) where
  toFun p := (⟨(p.1 : ℂ) + ((min 1 (sf p.1 * (1 + (p.2 : ℝ))) - sf p.1 : ℝ) : ℂ),
      r_mem1 _ p.1.2 _ p.2.2.1⟩, ⟨_, r_mem2 _ p.1.2 p.2⟩)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · have := sf_cont
      fun_prop
    · have := sf_cont
      fun_prop

lemma rr_zero (x : Xs) : rr (x, 0) = (x, 0) := by
  have h1 := sf_le x.2
  have h0 := sf_nonneg (x : ℂ)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [rr, ContinuousMap.coe_mk, Set.Icc.coe_zero, add_zero, mul_one]
    rw [min_eq_right h1]; simp
  · simp only [rr, ContinuousMap.coe_mk, Set.Icc.coe_zero, add_zero, mul_one]
    rw [max_eq_left (by linarith)]

lemma rr_a (t : unitInterval) : rr (a0, t) = (a0, t) := by
  have ht := t.2.1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [rr, ContinuousMap.coe_mk, a0, sf_two, one_mul]
    rw [min_eq_left (by linarith)]; simp
  · simp only [rr, ContinuousMap.coe_mk, a0, sf_two, one_mul]
    rw [max_eq_right (by linarith)]; ring

lemma rr_range (p : Xs × unitInterval) : (rr p).2 = 0 ∨ (rr p).1 = a0 := by
  by_cases hc : sf p.1 * (1 + (p.2 : ℝ)) ≤ 1
  · left
    apply Subtype.ext
    simp only [rr, ContinuousMap.coe_mk, Set.Icc.coe_zero]
    exact max_eq_left (by linarith)
  · right
    push Not at hc
    have hs : 0 < sf p.1 := by
      by_contra hneg
      push Not at hneg
      have := sf_nonneg (p.1 : ℂ)
      have : sf p.1 = 0 := le_antisymm hneg this
      rw [this] at hc; linarith
    rcases cases_S p.1.2 with h | h
    · linarith [h.2]
    · apply Subtype.ext
      simp only [rr, ContinuousMap.coe_mk, a0]
      rw [min_eq_left hc.le]
      apply Complex.ext
      · simp only [add_re, ofReal_re]; rw [h.2.1]; norm_num
      · simp [h.1]

lemma h_mem (z : ℂ) (hz : z ∈ S) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    z - ((t * sf z : ℝ) : ℂ) ∈ S := by
  rcases cases_S hz with h | h
  · rw [h.2]; simpa using hz
  · apply seg_mem
    · simp [h.1]
    · simp only [sub_re, ofReal_re]
      nlinarith [h.2.1, h.2.2.1, h.2.2.2]
    · simp only [sub_re, ofReal_re]
      nlinarith [h.2.1, h.2.2.1, h.2.2.2]

noncomputable def HH : C(Xs × unitInterval, Xs) where
  toFun p := ⟨(p.1 : ℂ) - (((p.2 : ℝ) * sf p.1 : ℝ) : ℂ), h_mem _ p.1.2 _ p.2.2.1 p.2.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have := sf_cont
    fun_prop

lemma HH_zero (x : Xs) : HH (x, 0) = x := by
  apply Subtype.ext; simp [HH]

lemma HH_one (x : Xs) : HH (x, 1) ∈ Aset := by
  left
  simp only [HH, ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul]
  rcases cases_S x.2 with h | h
  · rw [h.2]; simpa using h.1
  · have : (x : ℂ) - (sf x : ℂ) = 1 := by
      apply Complex.ext
      · simp only [sub_re, ofReal_re, one_re]; linarith [h.2.1]
      · simp [h.1]
    rw [this]; simp

lemma S_conn : IsPreconnected S := by
  have hs : S = Metric.sphere (0 : ℂ) 1 ∪ ((fun x : ℝ => (x : ℂ)) '' Set.Icc 1 2) := by
    ext z
    simp only [S, Set.mem_setOf_eq, Set.mem_union, Metric.mem_sphere, dist_zero_right,
      Set.mem_image, Set.mem_Icc]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · right
        refine ⟨z.re, ⟨h2, h3⟩, ?_⟩
        apply Complex.ext <;> simp [h1]
    · rintro (h | ⟨x, ⟨h2, h3⟩, rfl⟩)
      · exact Or.inl h
      · right; simp [h2, h3]
  rw [hs]
  have h1 : IsPreconnected (Metric.sphere (0 : ℂ) 1) := by
    apply isPreconnected_sphere
    rw [Complex.rank_real_complex]
    norm_num
  have h2 : IsPreconnected ((fun x : ℝ => (x : ℂ)) '' Set.Icc 1 2) :=
    isPreconnected_Icc.image _ (Complex.continuous_ofReal.continuousOn)
  refine h1.union 1 (by simp) ⟨1, by norm_num, by simp⟩ h2

instance : PreconnectedSpace Xs := Subtype.preconnectedSpace S_conn

lemma pi_ne (z : ℂ) (hz : z ∈ S) : z - (sf z : ℂ) ≠ 0 := by
  rcases cases_S hz with h | h
  · rw [h.2]; intro h0; simp only [ofReal_zero, sub_zero] at h0; rw [h0] at h; simp at h
  · intro h0
    have := congrArg Complex.re h0
    simp only [sub_re, ofReal_re, zero_re] at this
    linarith [h.2.1]

lemma circ_mem (s : ℝ) : Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * I) ∈ S :=
  Or.inl (Complex.norm_exp_ofReal_mul_I _)

theorem noK (K : C(Xs × unitInterval, Xs)) (h0 : ∀ x, K (x, 0) = x)
    (h1 : ∀ x, K (x, 1) ∈ Aset) (ha : ∀ t, K (a0, t) = a0) : False := by
  -- step 1: K (x, 1) = a0
  have hk : ∀ x, K (x, 1) = a0 := by
    let φ : Xs → ℝ := fun x => ‖((K (x, 1) : Xs) : ℂ) - 2‖
    have hφ : Continuous φ := by fun_prop
    have hφa : φ a0 = 0 := by
      show ‖((K (a0, 1) : Xs) : ℂ) - 2‖ = 0
      rw [ha]; simp [a0]
    intro x
    rcases h1 x with hx | hx
    · exfalso
      have hge : 1 ≤ φ x := by
        have := norm_sub_norm_le (2 : ℂ) ((K (x, 1) : Xs) : ℂ)
        simp only [φ]
        rw [norm_sub_rev]
        rw [hx] at this
        norm_num at this
        linarith
      obtain ⟨y, hy⟩ := intermediate_value_univ a0 x hφ
        (show (1 / 2 : ℝ) ∈ Set.Icc (φ a0) (φ x) by rw [hφa]; constructor <;> linarith)
      rcases h1 y with hy' | hy'
      · have := norm_sub_norm_le (2 : ℂ) ((K (y, 1) : Xs) : ℂ)
        simp only [φ] at hy
        rw [norm_sub_rev] at hy
        rw [hy'] at this
        norm_num at this
        linarith
      · simp only [φ] at hy
        rw [hy'] at hy
        norm_num at hy
    · exact Subtype.ext hx
  -- step 2: lifting
  let γ : C(unitInterval, Xs) := ⟨fun s => ⟨_, circ_mem s⟩, by
    refine Continuous.subtype_mk ?_ _; fun_prop⟩
  let F : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨((K (γ p.2, p.1) : Xs) : ℂ) - (sf (K (γ p.2, p.1)) : ℂ),
      pi_ne _ (K (γ p.2, p.1)).2⟩, by
      refine Continuous.subtype_mk ?_ _
      have := sf_cont
      fun_prop⟩
  let f : C(unitInterval, ℂ) := ⟨fun s => ((2 * Real.pi * s : ℝ) : ℂ) * I, by fun_prop⟩
  have hF0 : ∀ s, F (0, s) = (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (f s) := by
    intro s
    apply Subtype.ext
    have : sf (Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * I)) = 0 := by
      have h := Complex.re_le_norm (Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * I))
      rw [Complex.norm_exp_ofReal_mul_I] at h
      unfold sf
      exact max_eq_left (by linarith)
    simp only [F, f, γ, ContinuousMap.coe_mk, h0, this, ofReal_zero, sub_zero]
  have cov := Complex.isCoveringMap_exp
  let L := cov.liftHomotopy F f hF0
  have hL : ∀ p, Complex.exp (L p) = (F p : ℂ) := by
    intro p
    have := congrFun (cov.liftHomotopy_lifts F f hF0) p
    exact congrArg Subtype.val this
  have hL0 : ∀ s, L (0, s) = f s := cov.liftHomotopy_zero F f hF0
  have hγ : γ 1 = γ 0 := by
    apply Subtype.ext
    simp only [γ, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
    simp only [mul_one, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero]
    rw [show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I by push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  -- (a)
  have ha' : (fun t => L (t, 1)) = (fun t => L (t, 0) + 2 * Real.pi * I) := by
    refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 ?_
    · funext t
      apply Subtype.ext
      simp only [Function.comp_apply]
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hL, hL]
      simp only [F, ContinuousMap.coe_mk, hγ]
    · simp only [hL0, f, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
      push_cast; ring
  -- (b)
  have hb : (fun s => L (1, s)) = (fun _ => L (1, 0)) := by
    refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 rfl
    funext s
    apply Subtype.ext
    simp only [Function.comp_apply]
    rw [hL, hL]
    simp only [F, ContinuousMap.coe_mk, hk]
  have e1 := congrFun ha' 1
  have e2 := congrFun hb 1
  rw [e2] at e1
  have : (2 * Real.pi * I : ℂ) = 0 := by linear_combination -e1
  exact Complex.two_pi_I_ne_zero this

end W200T

theorem OMA.solution : type_of% @OMA.S_mo_488298.main := by
  intro hall
  obtain ⟨K, hK0, hK1, hKa⟩ := hall (ULift W200T.Xs) (ULift.down ⁻¹' W200T.Aset)
    (ULift.up W200T.a0) (by simp [W200T.Aset, W200T.a0]) isClosed_singleton
    ⟨⟨fun p => (ULift.up (W200T.rr (p.1.down, p.2)).1, (W200T.rr (p.1.down, p.2)).2), by
        have hc : Continuous fun p : ULift W200T.Xs × unitInterval =>
            W200T.rr (p.1.down, p.2) := W200T.rr.continuous.comp (by fun_prop)
        exact (continuous_uliftUp.comp (continuous_fst.comp hc)).prodMk
          (continuous_snd.comp hc)⟩,
      fun x => by simp [W200T.rr_zero],
      fun t => by simp [W200T.rr_a],
      fun z => by
        rcases W200T.rr_range (z.1.down, z.2) with h | h
        · left; exact h
        · right; simp [h]⟩
    ⟨⟨fun p => ULift.up (W200T.HH (p.1.down, p.2)), by
        have hc : Continuous fun p : ULift W200T.Xs × unitInterval =>
            W200T.HH (p.1.down, p.2) := W200T.HH.continuous.comp (by fun_prop)
        exact continuous_uliftUp.comp hc⟩,
      fun x => by simp [W200T.HH_zero], fun x => W200T.HH_one x.down⟩
  exact W200T.noK ⟨fun p => (K (ULift.up p.1, p.2)).down, by
      have hc : Continuous fun p : W200T.Xs × unitInterval =>
          K (ULift.up p.1, p.2) := K.continuous.comp (by fun_prop)
      exact continuous_uliftDown.comp hc⟩
    (fun x => by simp [hK0]) (fun x => hK1 (ULift.up x)) (fun t => by simp [hKa])
