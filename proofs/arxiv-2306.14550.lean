import OMAStatements.S_arxiv_2306_14550
import Mathlib

namespace OMA.W289d

open MeasureTheory Filter Set
open scoped Topology ContDiff

noncomputable def pw (a v : ℝ) (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun t => if t < a then f t else if t = a then v else g t

noncomputable def prof (c : ℝ) : ℝ → ℝ :=
  pw (-2) 1 (fun _ => 1) (pw (-7/32) c (fun _ => 8) (pw (1/4) c (fun _ => c)
    (pw 2 1 (fun _ => 8) (fun _ => 1))))

theorem prof_pieces (c : ℝ) : OMA.S_arxiv_2306_14550.Pieces (prof c) :=
  OMA.S_arxiv_2306_14550.Pieces.cut (-2) 1 (.continuous continuous_const)
    (OMA.S_arxiv_2306_14550.Pieces.cut (-7/32) c (.continuous continuous_const)
      (OMA.S_arxiv_2306_14550.Pieces.cut (1/4) c (.continuous continuous_const)
        (OMA.S_arxiv_2306_14550.Pieces.cut 2 1 (.continuous continuous_const)
          (.continuous continuous_const))))

theorem prof_mid (c t : ℝ) (h1 : -7/32 ≤ t) (h2 : t ≤ 1/4) : prof c t = c := by
  unfold prof pw
  split_ifs <;> (try simp only []) <;> first | rfl | linarith | (exfalso; apply ‹¬t = -2›; linarith) | (exfalso; apply ‹¬t = -7/32›; linarith) | (exfalso; apply ‹¬t = 1/4›; linarith) | (exfalso; apply ‹¬t = 2›; linarith)

theorem prof_far (c t : ℝ) (h : t ≤ -2 ∨ 2 ≤ t) : prof c t = 1 := by
  unfold prof pw
  rcases h with h | h <;> split_ifs <;> (try simp only []) <;> first | rfl | linarith | (exfalso; apply ‹¬t = -2›; linarith) | (exfalso; apply ‹¬t = -7/32›; linarith) | (exfalso; apply ‹¬t = 1/4›; linarith) | (exfalso; apply ‹¬t = 2›; linarith)

theorem prof_else (c t : ℝ) (h1 : -2 < t) (h2 : t < 2) (h3 : t < -7/32 ∨ 1/4 < t) :
    prof c t = 8 := by
  unfold prof pw
  rcases h3 with h | h <;> split_ifs <;> (try simp only []) <;> first | rfl | linarith | (exfalso; apply ‹¬t = -2›; linarith) | (exfalso; apply ‹¬t = -7/32›; linarith) | (exfalso; apply ‹¬t = 1/4›; linarith) | (exfalso; apply ‹¬t = 2›; linarith)

theorem prof_cases (c t : ℝ) :
    (-7/32 ≤ t ∧ t ≤ 1/4 ∧ prof c t = c) ∨ ((t ≤ -2 ∨ 2 ≤ t) ∧ prof c t = 1) ∨
    (-2 < t ∧ t < 2 ∧ (t < -7/32 ∨ 1/4 < t) ∧ prof c t = 8) := by
  by_cases h1 : t ≤ -2 ∨ 2 ≤ t
  · exact Or.inr (Or.inl ⟨h1, prof_far c t h1⟩)
  · push Not at h1
    by_cases h2 : -7/32 ≤ t ∧ t ≤ 1/4
    · exact Or.inl ⟨h2.1, h2.2, prof_mid c t h2.1 h2.2⟩
    · have h3 : t < -7/32 ∨ 1/4 < t := by
        by_contra hh; push Not at hh; exact h2 ⟨hh.1, hh.2⟩
      exact Or.inr (Or.inr ⟨h1.1, h1.2, h3, prof_else c t h1.1 h1.2 h3⟩)

theorem prof_bounds (c t : ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 8) : 1 ≤ prof c t ∧ prof c t ≤ 8 := by
  rcases prof_cases c t with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] <;>
    constructor <;> linarith

theorem prof_tendsto (c : ℝ) : Tendsto (prof c) atBot (𝓝 1) ∧ Tendsto (prof c) atTop (𝓝 1) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (-2 : ℝ)] with t ht
    exact (prof_far c t (Or.inl ht)).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    exact (prof_far c t (Or.inr ht)).symm

noncomputable def hw (y : ℝ) : ℂ := ((max 0 (min 1 (3 - 2 * |y|)) : ℝ) : ℂ)

theorem hw_one (y : ℝ) (h : |y| ≤ 1) : hw y = 1 := by
  unfold hw
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  simp

theorem hw_zero (y : ℝ) (h : 3/2 ≤ |y|) : hw y = 0 := by
  unfold hw
  rw [max_eq_left (by apply min_le_of_right_le; linarith)]
  simp

theorem hw_cont : Continuous hw := by
  unfold hw; fun_prop

theorem hw_supp : HasCompactSupport hw := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
  intro y hy
  apply hw_zero
  simp only [mem_Icc, not_and_or, not_le] at hy
  rcases hy with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

noncomputable def bump : ContDiffBump (1/64 : ℝ) := ⟨1/128, 1/64, by norm_num, by norm_num⟩

noncomputable def f0 (x : ℝ) : ℂ := ((bump x : ℝ) : ℂ)

theorem f0_smooth : ContDiff ℝ ∞ f0 :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff

theorem f0_supp : HasCompactSupport f0 :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

theorem f0_pos (x : ℝ) (h : f0 x ≠ 0) : 0 < x ∧ x < 1/32 := by
  have : x ∈ Function.support bump := by
    intro hh; apply h; unfold f0; rw [hh]; simp
  rw [ContDiffBump.support_eq] at this
  have h2 : dist x (1/64) < 1/64 := this
  rw [Real.dist_eq, abs_lt] at h2
  constructor <;> linarith [h2.1, h2.2, show bump.rOut = 1/64 from rfl]

theorem f0_mem : MemLp f0 2 volume :=
  f0_smooth.continuous.memLp_of_hasCompactSupport f0_supp

noncomputable def F : Lp ℂ 2 (volume : Measure ℝ) := f0_mem.toLp f0

noncomputable def G : Lp ℂ 2 (volume : Measure ℝ) := (2 : ℂ) • F

theorem F_ne_zero : F ≠ 0 := by
  intro h
  have h1 : f0 =ᵐ[volume] (0 : ℝ → ℂ) := by
    have := f0_mem.coeFn_toLp
    rw [← show F = f0_mem.toLp f0 from rfl, h] at this
    exact this.symm.trans (Lp.coeFn_zero _ _ _)
  rw [f0_smooth.continuous.ae_eq_iff_eq volume continuous_zero] at h1
  have h2 : f0 (1/64) = 1 := by
    unfold f0
    rw [ContDiffBump.one_of_mem_closedBall]
    · simp
    · simp [Metric.mem_closedBall]; norm_num [bump]
  rw [h1] at h2
  simp at h2

theorem F_ne_G : F ≠ G := by
  intro h
  apply F_ne_zero
  have : (2 : ℂ) • F - F = 0 := by rw [← G, ← h, sub_self]
  have h2 : (2 : ℂ) • F - F = F := by
    rw [two_smul]; abel
  rw [← h2, this]

theorem F_ae : (F : ℝ → ℂ) =ᵐ[volume] f0 := f0_mem.coeFn_toLp

theorem G_ae : (G : ℝ → ℂ) =ᵐ[volume] fun x => 2 * f0 x := by
  filter_upwards [Lp.coeFn_smul (2 : ℂ) F, F_ae] with x h1 h2
  rw [G, h1, Pi.smul_apply, h2, smul_eq_mul]

open Classical in
noncomputable def sig (Fn : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℝ :=
  if Fn = F then prof 4 else if Fn = G then prof 1 else fun _ => 1

open Classical in
theorem sig_cases (Fn : Lp ℂ 2 (volume : Measure ℝ)) :
    (sig Fn = prof 4 ∨ sig Fn = prof 1 ∨ sig Fn = fun _ => 1) := by
  unfold sig; split_ifs <;> simp

end OMA.W289d

open MeasureTheory Filter Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_14550.main := by
  intro γ _ _ _
  refine ⟨OMA.W289d.hw, OMA.W289d.sig, OMA.W289d.hw_cont, OMA.W289d.hw_supp, ?_, ?_, ?_, ?_⟩
  · rw [OMA.W289d.hw_one 0 (by simp)]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro Fn t
      rcases OMA.W289d.sig_cases Fn with h | h | h <;> rw [h]
      · exact (OMA.W289d.prof_bounds 4 t (by norm_num) (by norm_num)).1
      · exact (OMA.W289d.prof_bounds 1 t (by norm_num) (by norm_num)).1
    · intro Fn a b
      refine ⟨OMA.W289d.sig Fn, ?_, fun _ _ => rfl⟩
      rcases OMA.W289d.sig_cases Fn with h | h | h <;> rw [h]
      · exact OMA.W289d.prof_pieces 4
      · exact OMA.W289d.prof_pieces 1
      · exact .continuous continuous_const
    · intro Fn
      rcases OMA.W289d.sig_cases Fn with h | h | h <;> rw [h]
      · exact OMA.W289d.prof_tendsto 4
      · exact OMA.W289d.prof_tendsto 1
      · exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
    · intro Fn
      by_cases hF : Fn = OMA.W289d.F
      · refine ⟨fun _ => Fn, fun _ => ⟨OMA.W289d.f0, ?_, OMA.W289d.f0_supp, OMA.W289d.f0_smooth⟩,
          tendsto_const_nhds, fun ε hε => Eventually.of_forall fun n t => by simpa using hε⟩
        rw [hF]; exact OMA.W289d.F_ae
      by_cases hG : Fn = OMA.W289d.G
      · refine ⟨fun _ => Fn, fun _ => ⟨fun x => 2 * OMA.W289d.f0 x, ?_,
          OMA.W289d.f0_supp.mul_left, contDiff_const.mul OMA.W289d.f0_smooth⟩,
          tendsto_const_nhds, fun ε hε => Eventually.of_forall fun n t => by simpa using hε⟩
        rw [hG]; exact OMA.W289d.G_ae
      have hd := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (F := ℂ) (E := ℝ)
        (μ := volume) (p := 2) (by norm_num) Fn
      obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hd
      refine ⟨u, hu, hlim, fun ε hε => ?_⟩
      filter_upwards [hlim.eventually_ne hF, hlim.eventually_ne hG] with n h1 h2 t
      have e1 : OMA.W289d.sig (u n) = fun _ => 1 := by
        unfold OMA.W289d.sig; rw [if_neg h1, if_neg h2]
      have e2 : OMA.W289d.sig Fn = fun _ => 1 := by
        unfold OMA.W289d.sig; rw [if_neg hF, if_neg hG]
      rw [e1, e2]; simpa using hε
  · intro Fn t
    rcases OMA.W289d.sig_cases Fn with h | h | h <;> rw [h]
    · exact (OMA.W289d.prof_bounds 4 t (by norm_num) (by norm_num)).2
    · exact (OMA.W289d.prof_bounds 1 t (by norm_num) (by norm_num)).2
    · norm_num
  · intro hinj
    apply OMA.W289d.F_ne_G
    apply hinj
    funext t ν
    unfold OMA.S_arxiv_2306_14550.coefficients
    have sF : OMA.W289d.sig OMA.W289d.F = OMA.W289d.prof 4 := by
      unfold OMA.W289d.sig; rw [if_pos rfl]
    have sG : OMA.W289d.sig OMA.W289d.G = OMA.W289d.prof 1 := by
      unfold OMA.W289d.sig; rw [if_neg (Ne.symm OMA.W289d.F_ne_G), if_pos rfl]
    rw [sF, sG]
    apply integral_congr_ae
    filter_upwards [OMA.W289d.F_ae, OMA.W289d.G_ae] with x h1 h2
    rw [h1, h2]
    by_cases h0 : OMA.W289d.f0 x = 0
    · simp [h0]
    obtain ⟨hx1, hx2⟩ := OMA.W289d.f0_pos x h0
    rcases OMA.W289d.prof_cases 4 t with ⟨ht1, ht2, e4⟩ | ⟨ht, e4⟩ | ⟨ht1, ht2, ht3, e4⟩
    · rw [e4, OMA.W289d.prof_mid 1 t ht1 ht2]
      rw [OMA.W289d.hw_one, OMA.W289d.hw_one]
      · have : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this, Real.sqrt_one]
        simp only [star_mul', mul_one, Complex.ofReal_one, star_one]
        rw [show star ((2 : ℝ) : ℂ) = 2 by simp]
        ring
      · rw [one_mul, abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    · rw [e4, OMA.W289d.prof_far 1 t ht, one_mul, OMA.W289d.hw_zero]
      · simp
      · rcases ht with ht | ht
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
    · rw [e4, OMA.W289d.prof_else 1 t ht1 ht2 ht3, OMA.W289d.hw_zero]
      · simp
      · rcases ht3 with ht | ht
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith

