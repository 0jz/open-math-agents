import OMAStatements.S_mo_327701
import Mathlib

namespace OMA.S_mo_327701.Aux

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-- Supremum of the truncated distance to `0` along the path stopped at `u`. -/
noncomputable def A (y : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ENNReal.ofReal (min (dist (0 : ℝ) (y (min t u))) 1)

/-- The separating functional before truncation. -/
noncomputable def G (y : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * A y u.toNNReal

/-- The bounded separating functional. -/
noncomputable def F (y : ℝ≥0 → ℝ) : ℝ := (min (G y) 1).toReal

lemma trunc_tri (a b c : ℝ) (h : a ≤ b + c) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min a 1 ≤ min b 1 + min c 1 := by
  rcases le_total b 1 with h1 | h1 <;> rcases le_total c 1 with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact (min_le_left _ _).trans h
  · rw [min_eq_left h1, min_eq_right h2]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_left h2]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_right h2]; exact (min_le_right _ _).trans (by linarith)

lemma ofReal_trunc_tri (p q r : ℝ) :
    ENNReal.ofReal (min (dist p r) 1) ≤
      ENNReal.ofReal (min (dist p q) 1) + ENNReal.ofReal (min (dist q r) 1) := by
  rw [← ENNReal.ofReal_add (le_min dist_nonneg zero_le_one) (le_min dist_nonneg zero_le_one)]
  exact ENNReal.ofReal_le_ofReal (trunc_tri _ _ _ (dist_triangle p q r) dist_nonneg dist_nonneg)

lemma A_le_of_surj (x y : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) (hl : Function.Surjective l) (u : ℝ≥0) :
    A y u ≤ A x u + dU x y l u := by
  refine iSup_le fun t => ?_
  obtain ⟨s, rfl⟩ := hl t
  refine (ofReal_trunc_tri 0 (x (min s u)) (y (min (l s) u))).trans ?_
  exact add_le_add
    (le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (min (dist (0 : ℝ) (x (min t u))) 1)) s)
    (le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (min (dist (x (min t u)) (y (min (l t) u))) 1)) s)

lemma A_le_rev (x y : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) (u : ℝ≥0) :
    A x u ≤ A y u + dU x y l u := by
  refine iSup_le fun t => ?_
  refine (ofReal_trunc_tri 0 (y (min (l t) u)) (x (min t u))).trans ?_
  refine add_le_add
    (le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (min (dist (0 : ℝ) (y (min t u))) 1)) (l t)) ?_
  rw [dist_comm]
  exact le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (min (dist (x (min t u)) (y (min (l t) u))) 1)) t

lemma A_mono (y : ℝ≥0 → ℝ) : Monotone (A y) := by
  intro u v huv
  refine iSup_le fun t => ?_
  refine le_trans (le_of_eq ?_)
    (le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (min (dist (0 : ℝ) (y (min t v))) 1)) (min t u))
  rw [min_eq_left ((min_le_right t u).trans huv)]

lemma meas_integrand (y : ℝ≥0 → ℝ) :
    Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-u)) * A y u.toNNReal) := by
  have h1 : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-u))) := by fun_prop
  have h2 : Measurable (fun u : ℝ => A y u.toNNReal) :=
    ((A_mono y).comp (fun _ _ h => Real.toNNReal_mono h)).measurable
  exact h1.mul h2

lemma G_le (x y : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) (hl : Function.Surjective l) :
    G y ≤ G x + ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU x y l u.toNNReal := by
  unfold G
  rw [← lintegral_add_left (meas_integrand x)]
  refine lintegral_mono fun u => ?_
  simp only [← mul_add]
  gcongr
  exact A_le_of_surj x y l hl _

lemma G_le_rev (x y : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) :
    G x ≤ G y + ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU x y l u.toNNReal := by
  unfold G
  rw [← lintegral_add_left (meas_integrand y)]
  refine lintegral_mono fun u => ?_
  simp only [← mul_add]
  gcongr
  exact A_le_rev x y l _

lemma min_one_le (p q m : ℝ≥0∞) (h : p ≤ q + m) : min p 1 ≤ min q 1 + m := by
  rcases le_total q 1 with h1 | h1
  · rw [min_eq_left h1]; exact (min_le_left _ _).trans h
  · rw [min_eq_right h1]; exact (min_le_right _ _).trans le_self_add

lemma F_lt (x y : ℝ≥0 → ℝ) (m : ℝ≥0∞) (δ : ℝ) (hm : m < ENNReal.ofReal δ)
    (h : G y ≤ G x + m) : F y < F x + δ := by
  have hm_top : m ≠ ⊤ := ne_top_of_lt hm
  have ha : min (G x) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h1 : min (G y) 1 ≤ min (G x) 1 + m := min_one_le _ _ _ h
  have h2 : (min (G y) 1).toReal ≤ (min (G x) 1).toReal + m.toReal := by
    rw [← ENNReal.toReal_add ha hm_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hm_top⟩) h1
  have h3 : m.toReal < δ := (ENNReal.lt_ofReal_iff_toReal_lt hm_top).mp hm
  unfold F
  linarith

lemma F_cont : @Continuous _ _ (skorokhodTopology ℝ) _
    (fun y : {x : ℝ≥0 → ℝ // Cadlag x} => F y.1) := by
  rw [continuous_def]
  intro s hs
  change ∀ x ∈ (fun y : {x : ℝ≥0 → ℝ // Cadlag x} => F y.1) ⁻¹' s, ∃ ε : ℝ≥0∞, 0 < ε ∧
    ∀ y : {x : ℝ≥0 → ℝ // Cadlag x}, skDist x.1 y.1 < ε →
      y ∈ (fun y : {x : ℝ≥0 → ℝ // Cadlag x} => F y.1) ⁻¹' s
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs (F x.1) hx
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, fun y hy => hball ?_⟩
  unfold skDist at hy
  simp only [iInf_lt_iff] at hy
  obtain ⟨l, hl, hs', hlt⟩ := hy
  have hI := lt_of_le_of_lt (le_max_right _ _) hlt
  have h1 := F_lt x.1 y.1 _ δ hI (G_le x.1 y.1 l hs')
  have h2 := F_lt y.1 x.1 _ δ hI (G_le_rev x.1 y.1 l)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma G_zero : G (fun _ => 0) = 0 := by
  simp [G, A]

lemma F_zero : F (fun _ => 0) = 0 := by
  simp [F, G_zero]

/-- Tents of height one with peak at `1 / (n + 1)`. -/
noncomputable def tent (n : ℕ) (t : ℝ≥0) : ℝ := max 0 (1 - |((n : ℝ) + 1) * (t : ℝ) - 1|)

lemma tent_continuous (n : ℕ) : Continuous (tent n) := by
  unfold tent
  fun_prop

lemma cadlag_of_continuous {x : ℝ≥0 → ℝ} (h : Continuous x) : Cadlag x :=
  ⟨fun _ => h.continuousWithinAt, fun t _ => ⟨x t, (h.tendsto t).mono_left nhdsWithin_le_nhds⟩⟩

lemma tent_peak (n : ℕ) : tent n (((n : ℝ≥0) + 1)⁻¹) = 1 := by
  have h : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp [tent, mul_inv_cancel₀ h]

lemma tent_eventually (t : ℝ≥0) : ∀ᶠ n in atTop, tent n t = 0 := by
  by_cases ht : t = 0
  · subst ht
    exact Eventually.of_forall fun n => by simp [tent]
  · have htpos : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.mpr ht
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (t : ℝ))
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : (2 : ℝ) < n * t := by
      have h0 : (N : ℝ) ≤ n := by exact_mod_cast hn
      have := (div_lt_iff₀ htpos).mp (lt_of_lt_of_le hN h0)
      linarith
    have h2 : (1 : ℝ) ≤ |((n : ℝ) + 1) * (t : ℝ) - 1| := by
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    unfold tent
    exact max_eq_left (by linarith)

lemma A_tent_ge (n : ℕ) (u : ℝ) (hu : 1 ≤ u) : 1 ≤ A (tent n) u.toNNReal := by
  have hu1 : (1 : ℝ≥0) ≤ u.toNNReal := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_mono hu
  have ht : ((n : ℝ≥0) + 1)⁻¹ ≤ u.toNNReal :=
    le_trans (inv_le_one_of_one_le₀ (by simp)) hu1
  refine le_trans (le_of_eq ?_)
    (le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (min (dist (0 : ℝ) (tent n (min t u.toNNReal))) 1))
      (((n : ℝ≥0) + 1)⁻¹))
  rw [min_eq_left ht, tent_peak]
  simp

lemma G_tent_ge (n : ℕ) : ENNReal.ofReal (Real.exp (-2)) ≤ G (tent n) := by
  unfold G
  calc ENNReal.ofReal (Real.exp (-2))
      = ∫⁻ _ in Ioc (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-2)) := by
        rw [setLIntegral_const, Real.volume_Ioc]
        norm_num
    _ ≤ ∫⁻ u in Ioc (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-u)) * A (tent n) u.toNNReal := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
        have hA : 1 ≤ A (tent n) u.toNNReal := A_tent_ge n u hu.1.le
        calc ENNReal.ofReal (Real.exp (-2)) ≤ ENNReal.ofReal (Real.exp (-u)) :=
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hu.2]))
          _ = ENNReal.ofReal (Real.exp (-u)) * 1 := (mul_one _).symm
          _ ≤ ENNReal.ofReal (Real.exp (-u)) * A (tent n) u.toNNReal := by gcongr
    _ ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * A (tent n) u.toNNReal :=
        lintegral_mono_set fun u hu => lt_of_lt_of_le zero_lt_one hu.1.le

/-- The positive lower bound for the functional along the tents. -/
noncomputable def cst : ℝ := (min (ENNReal.ofReal (Real.exp (-2))) 1).toReal

lemma cst_pos : 0 < cst := by
  unfold cst
  refine ENNReal.toReal_pos ?_ (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have h : 0 < min (ENNReal.ofReal (Real.exp (-2))) 1 :=
    lt_min (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) one_pos
  exact h.ne'

lemma F_tent_ge (n : ℕ) : cst ≤ F (tent n) := by
  unfold cst F
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    (min_le_min (G_tent_ge n) le_rfl)

lemma F_bdd (y : ℝ≥0 → ℝ) : |F y| ≤ 1 := by
  unfold F
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  have := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right (G y) 1)
  simpa using this

/-- The tent processes on the one point probability space. -/
noncomputable def Xn (n : ℕ) (_ : Unit) : {x : ℝ≥0 → ℝ // Cadlag x} :=
  ⟨tent n, cadlag_of_continuous (tent_continuous n)⟩

/-- The zero process. -/
noncomputable def X0 (_ : Unit) : {x : ℝ≥0 → ℝ // Cadlag x} :=
  ⟨fun _ => 0, cadlag_of_continuous continuous_const⟩

lemma fdd (k : ℕ) (t : Fin (k + 1) → ℝ≥0)
    (φ : BoundedContinuousFunction (Fin (k + 1) → ℝ) ℝ) :
    Tendsto (fun n => ∫ ω, φ (fun i => (Xn n ω).1 (t i)) ∂(Measure.dirac ())) atTop
      (𝓝 (∫ ω, φ (fun i => (X0 ω).1 (t i)) ∂(Measure.dirac ()))) := by
  simp only [integral_dirac]
  have hev : ∀ᶠ n in atTop, ∀ i, tent n (t i) = 0 :=
    eventually_all.mpr fun i => tent_eventually (t i)
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [hev] with n hn
  change φ (fun i => (0 : ℝ)) = φ (fun i => tent n (t i))
  congr 1
  funext i
  exact (hn i).symm

end OMA.S_mo_327701.Aux

open OMA.S_mo_327701 OMA.S_mo_327701.Aux MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327701.main) := by
  intro h
  have key := h Unit ℝ (Measure.dirac ()) Xn X0 (fun n t => measurable_const)
    (fun t => measurable_const) (fun _ => continuous_const) (fun k t _ _ φ => fdd k t φ)
    (fun y => F y.1) ⟨1, fun y => F_bdd y.1⟩ F_cont
  simp only [integral_dirac] at key
  have h0 : F (X0 ()).1 = 0 := F_zero
  rw [h0] at key
  have hc : ∀ n, cst ≤ F (Xn n ()).1 := fun n => F_tent_ge n
  have := ge_of_tendsto' key hc
  linarith [cst_pos]
