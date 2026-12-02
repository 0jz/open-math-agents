import OMAStatements.S_mo_215798

open Filter Asymptotics Set

universe u

namespace MO215798

open OMA.S_mo_215798

theorem ratio_bounds {a b c : ℝ} (hc : 0 ≤ c) (h : |a| ≤ c * |b|) :
    ((-c : ℝ) : EReal) ≤ ratio a b ∧ ratio a b ≤ ((c : ℝ) : EReal) := by
  unfold ratio
  by_cases hb : b = 0
  · have ha : a = 0 := by
      rw [hb, abs_zero, mul_zero] at h
      exact abs_nonpos_iff.mp h
    subst ha
    subst hb
    simp only [ne_eq, not_true_eq_false, and_false, if_false, zero_div, EReal.coe_zero]
    exact ⟨EReal.coe_nonpos.mpr (by linarith), EReal.coe_nonneg.mpr hc⟩
  · rw [if_neg (fun h' => hb h'.1)]
    have hb' : 0 < |b| := abs_pos.mpr hb
    have hdiv : |a / b| ≤ c := by
      rw [abs_div]
      exact (div_le_iff₀ hb').mpr h
    obtain ⟨h1, h2⟩ := abs_le.mp hdiv
    exact ⟨EReal.coe_le_coe_iff.mpr h1, EReal.coe_le_coe_iff.mpr h2⟩

theorem abs_le_of_ratio {a b A B : ℝ} (h1 : (A : EReal) < ratio a b)
    (h2 : ratio a b < (B : EReal)) : |a| ≤ max |A| |B| * |b| := by
  unfold ratio at h1 h2
  by_cases hz : b = 0 ∧ a ≠ 0
  · rw [if_pos hz] at h2
    exact absurd h2 (not_lt.mpr le_top)
  · rw [if_neg hz] at h1 h2
    have hA : A < a / b := EReal.coe_lt_coe_iff.mp h1
    have hB : a / b < B := EReal.coe_lt_coe_iff.mp h2
    by_cases hb : b = 0
    · have ha : a = 0 := by
        by_contra ha
        exact hz ⟨hb, ha⟩
      rw [ha, hb]
      simp
    · have hb' : 0 < |b| := abs_pos.mpr hb
      have hq : |a / b| ≤ max |A| |B| := by
        rw [abs_le]
        have e1 := neg_abs_le A
        have e2 := le_abs_self B
        have e3 := le_max_left |A| |B|
        have e4 := le_max_right |A| |B|
        constructor <;> linarith
      rw [abs_div] at hq
      exact (div_le_iff₀ hb').mp hq

theorem part1 (f : ℝ → ℝ) (s : ℝ) (hf : ContinuousOn f (Set.Ioi s)) :
    ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n : ℝ) ≤ x → g x = f x := by
  have hn : s < ((⌈s⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil s]
  refine ⟨⟨fun x => f (max x ((⌈s⌉₊ + 1 : ℕ) : ℝ)), ?_⟩, ⌈s⌉₊ + 1, fun x hx => ?_⟩
  · exact hf.comp_continuous (continuous_id.max continuous_const)
      (fun x => lt_of_lt_of_le hn (le_max_right _ _))
  · show f (max x _) = f x
    rw [max_eq_left hx]

theorem part2 (f g : FunctionRep) : ofFunction none f ≤ ofFunction none g ↔ finiteLimits f g := by
  show (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ) ↔ _
  constructor
  · intro h
    obtain ⟨c, hc, hcw⟩ := h.exists_pos
    have hev : ∀ᶠ x in atTop, ((-c : ℝ) : EReal) ≤ ratio (f x) (g x) ∧
        ratio (f x) (g x) ≤ ((c : ℝ) : EReal) := by
      filter_upwards [hcw.bound] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx
      exact ratio_bounds hc.le hx
    exact ⟨lt_of_lt_of_le (EReal.bot_lt_coe (-c)) (le_liminf_of_le (h := hev.mono fun x hx => hx.1)),
      lt_of_le_of_lt (limsup_le_of_le (h := hev.mono fun x hx => hx.2)) (EReal.coe_lt_top c)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨A, -, hA⟩ := EReal.lt_iff_exists_real_btwn.mp h1
    obtain ⟨B, hB, -⟩ := EReal.lt_iff_exists_real_btwn.mp h2
    have e1 := eventually_lt_of_lt_liminf hA
    have e2 := eventually_lt_of_limsup_lt hB
    refine isBigO_iff.mpr ⟨max |A| |B|, ?_⟩
    filter_upwards [e1, e2] with x hx1 hx2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_le_of_ratio hx1 hx2

theorem part3 : ∃ f g : FunctionRep, (∀ x, 0 < f x ∧ 0 < g x) ∧
    ¬ ofFunction none f ≤ ofFunction none g ∧ ¬ ofFunction none g ≤ ofFunction none f := by
  refine ⟨⟨fun x => Real.exp (x * Real.sin x), by fun_prop⟩, ⟨fun _ => 1, continuous_const⟩,
    fun x => ⟨Real.exp_pos _, one_pos⟩, ?_, ?_⟩
  · intro h
    change (fun x => Real.exp (x * Real.sin x)) =O[atTop] (fun _ => (1 : ℝ)) at h
    obtain ⟨c, hc⟩ := isBigO_iff.mp h
    obtain ⟨N, hN⟩ := eventually_atTop.mp hc
    obtain ⟨k, hk⟩ := exists_nat_gt (max N c)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpi := Real.pi_gt_three
    have hxk : (k : ℝ) ≤ Real.pi / 2 + k * (2 * Real.pi) := by nlinarith
    have hs : Real.sin (Real.pi / 2 + k * (2 * Real.pi)) = 1 := by
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hNx : N ≤ Real.pi / 2 + k * (2 * Real.pi) := by
      have := le_max_left N c
      linarith
    have hb := hN _ hNx
    rw [hs, mul_one, Real.norm_eq_abs, Real.abs_exp, norm_one, mul_one] at hb
    have he := Real.add_one_le_exp (Real.pi / 2 + k * (2 * Real.pi))
    have := le_max_right N c
    linarith
  · intro h
    change (fun _ => (1 : ℝ)) =O[atTop] (fun x => Real.exp (x * Real.sin x)) at h
    obtain ⟨c, hc⟩ := isBigO_iff.mp h
    obtain ⟨N, hN⟩ := eventually_atTop.mp hc
    obtain ⟨k, hk⟩ := exists_nat_gt (max |N| |c| + 1)
    have hk1 : (1 : ℝ) ≤ k := by
      have := le_max_left |N| |c|
      have := abs_nonneg N
      linarith
    have hpi := Real.pi_gt_three
    have hxk : (k : ℝ) ≤ -(Real.pi / 2) + k * (2 * Real.pi) := by nlinarith
    have hs : Real.sin (-(Real.pi / 2) + k * (2 * Real.pi)) = -1 := by
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have hNx : N ≤ -(Real.pi / 2) + k * (2 * Real.pi) := by
      have := le_max_left |N| |c|
      have := le_abs_self N
      linarith
    have hb := hN _ hNx
    rw [hs, mul_neg_one, norm_one, Real.norm_eq_abs, Real.abs_exp, Real.exp_neg] at hb
    have hex := Real.exp_pos (-(Real.pi / 2) + k * (2 * Real.pi))
    have hb' : Real.exp (-(Real.pi / 2) + k * (2 * Real.pi)) ≤ c := by
      have : 1 ≤ c / Real.exp (-(Real.pi / 2) + k * (2 * Real.pi)) := by rwa [div_eq_mul_inv]
      exact (one_le_div hex).mp this
    have he := Real.add_one_le_exp (-(Real.pi / 2) + k * (2 * Real.pi))
    have := le_max_right |N| |c|
    have := le_abs_self c
    linarith

theorem part4 (n m : ℕ) (h : n ≤ m) (x : Stage (some n)) :
    inclusion m (transition n m h x) = inclusion n x := by
  induction x using Antisymmetrization.ind
  rfl

theorem tail_of_atTop (f g : FunctionRep) (h : (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ)) :
    ∃ m : ℕ, (f : ℝ → ℝ) =O[𝓟 (Set.Ici (m : ℝ))] (g : ℝ → ℝ) := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  exact ⟨⌈N⌉₊, isBigO_iff.mpr ⟨c, eventually_principal.mpr fun x hx =>
    hN x (le_trans (Nat.le_ceil N) hx)⟩⟩

theorem transition_ofFunction (n m : ℕ) (h : n ≤ m) (f : FunctionRep) :
    transition n m h (ofFunction (some n) f) = ofFunction (some m) f := rfl

theorem part5 : ∀ (P : Type u) [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P),
    (∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)), F m (transition n m h x) = F n x) →
    ∃! v : Stage none →o P, ∀ (n : ℕ) (x : Stage (some n)), v (inclusion n x) = F n x := by
  intro P _ F hF
  let w : Representative none → P := fun f => F 0 (ofFunction (some 0) f.val)
  have hw : ∀ (m : ℕ) (f : Representative none), w f = F m (ofFunction (some m) f.val) := by
    intro m f
    rw [← transition_ofFunction 0 m (Nat.zero_le m) f.val, hF]
  have wmono : Monotone w := by
    intro f g hfg
    obtain ⟨m, hm⟩ := tail_of_atTop f.val g.val hfg
    rw [hw m f, hw m g]
    exact (F m).mono (show ofFunction (some m) f.val ≤ ofFunction (some m) g.val from hm)
  let v : Stage none →o P :=
    ⟨Quotient.lift w (fun a b hab => le_antisymm (wmono (show a ≤ b ∧ b ≤ a from hab).1)
      (wmono (show a ≤ b ∧ b ≤ a from hab).2)), by
      intro x y hxy
      induction x using Antisymmetrization.ind
      induction y using Antisymmetrization.ind
      exact wmono (toAntisymmetrization_le_toAntisymmetrization_iff.mp hxy)⟩
  refine ⟨v, ?_, ?_⟩
  · intro n x
    induction x using Antisymmetrization.ind
    rename_i a
    exact hw n ⟨a.val⟩
  · intro v' hv'
    ext y
    induction y using Antisymmetrization.ind
    rename_i a
    exact hv' 0 (ofFunction (some 0) a.val)

end MO215798

theorem OMA.solution : type_of% @OMA.S_mo_215798.main := by
  exact ⟨MO215798.part1, MO215798.part2, MO215798.part3, MO215798.part4, MO215798.part5⟩
