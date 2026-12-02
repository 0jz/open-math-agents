import OMAStatements.S_mo_385836
import Mathlib

theorem OMA.S385836_deriv (T : OMA.S_mo_385836.PositiveSemigroup) (x g : OMA.S_mo_385836.Seq)
    (h0 : HasDerivWithinAt (fun t => T.op t x) g (Set.Ici 0) 0) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => T.op s x) (T.op t g) (Set.Ici t) t := by
  have h1 : HasDerivWithinAt (fun s => T.op (s - t) x) g (Set.Ici t) t := by
    have hs : HasDerivWithinAt (fun s : ℝ => s - t) 1 (Set.Ici t) t :=
      ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
    have h0' : HasDerivWithinAt (fun t => T.op t x) g (Set.Ici 0) ((fun s : ℝ => s - t) t) := by
      simpa using h0
    have := HasDerivWithinAt.scomp (x := t) (h := fun s : ℝ => s - t) h0' hs
      (fun s hs => by simpa using (Set.mem_Ici.mp hs))
    rw [one_smul] at this
    exact this
  have h2 : HasDerivWithinAt (fun s => T.op t (T.op (s - t) x)) (T.op t g) (Set.Ici t) t :=
    (T.op t).hasFDerivAt.comp_hasDerivWithinAt t h1
  refine h2.congr (fun s hs => ?_) ?_
  · have hs' : 0 ≤ s - t := by simpa using (Set.mem_Ici.mp hs)
    have := T.add_op ht hs' x
    rw [← this]; congr 2; ring
  · have := T.add_op ht le_rfl x
    simp only [sub_self]
    rw [← this, add_zero]

theorem OMA.S385836_bounds (T : OMA.S_mo_385836.PositiveSemigroup) (x g : OMA.S_mo_385836.Seq) (C : ℝ)
    (h0 : HasDerivWithinAt (fun t => T.op t x) g (Set.Ici 0) 0)
    (hg : ∀ i, |g i| ≤ C * x i) (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    Real.exp (-C*t) * x i ≤ T.op t x i ∧ T.op t x i ≤ Real.exp (C*t) * x i := by
  set E := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i with hEdef
  have hE : ∀ v : OMA.S_mo_385836.Seq, E v = v i := fun _ => rfl
  have hcont : ContinuousOn (fun s => T.op s x i) (Set.Icc 0 t) := by
    have := E.continuous.comp_continuousOn (T.continuous_orbit x)
    exact this.mono Set.Icc_subset_Ici_self
  have hder : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt (fun s => T.op s x i) (T.op s g i) (Set.Ici s) s := by
    intro s hs
    exact E.hasFDerivAt.comp_hasDerivWithinAt s (OMA.S385836_deriv T x g h0 s hs.1)
  have hpos : ∀ s, 0 ≤ s → |T.op s g i| ≤ C * T.op s x i := by
    intro s hs
    have hgle : ∀ j, g j ≤ (C • x) j := fun j => by
      rw [lp.coeFn_smul]; exact (le_abs_self _).trans (by simpa using hg j)
    have hgge : ∀ j, ((-C) • x) j ≤ g j := fun j => by
      rw [lp.coeFn_smul]
      have := neg_abs_le (g j)
      have h2 := hg j
      simp only [Pi.smul_apply, smul_eq_mul]; linarith
    have a1 := T.positive hs hgle i
    have a2 := T.positive hs hgge i
    rw [map_smul, lp.coeFn_smul] at a1 a2
    simp only [Pi.smul_apply, smul_eq_mul] at a1 a2
    rw [abs_le]; constructor <;> linarith
  have hx0 : T.op 0 x i = x i := by rw [T.zero_op]
  constructor
  · -- B(s) = exp(C s) * y s is nondecreasing; f = const x i
    have key := image_le_of_deriv_right_le_deriv_boundary (f := fun _ => x i) (f' := fun _ => 0)
      (a := 0) (b := t) continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
      (B := fun s => Real.exp (C * s) * T.op s x i)
      (B' := fun s => (C * Real.exp (C * s)) * T.op s x i + Real.exp (C * s) * T.op s g i)
      (by simp [hx0])
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont)
      (fun s hs => by
        have he : HasDerivWithinAt (fun s => Real.exp (C * s)) (C * Real.exp (C * s)) (Set.Ici s) s := by
          have := ((hasDerivAt_id s).const_mul C).exp
          simpa [mul_comm] using this.hasDerivWithinAt
        exact he.mul (hder s hs))
      (fun s hs => by
        have h1 := hpos s hs.1
        have h2 := Real.exp_pos (C * s)
        have h3 := neg_abs_le (T.op s g i)
        nlinarith)
      (Set.right_mem_Icc.mpr ht)
    simp only at key
    have h4 : Real.exp (-C * t) * Real.exp (C * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-C*t) * x i ≤ Real.exp (-C*t) * (Real.exp (C * t) * T.op t x i) :=
          mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
      _ = T.op t x i := by rw [← mul_assoc, h4, one_mul]
  · have key := image_le_of_deriv_right_le_deriv_boundary
      (f := fun s => Real.exp (-C * s) * T.op s x i)
      (f' := fun s => (-C * Real.exp (-C * s)) * T.op s x i + Real.exp (-C * s) * T.op s g i)
      (a := 0) (b := t)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont)
      (fun s hs => by
        have he : HasDerivWithinAt (fun s => Real.exp (-C * s)) (-C * Real.exp (-C * s)) (Set.Ici s) s := by
          have := ((hasDerivAt_id s).const_mul (-C)).exp
          simpa [mul_comm] using this.hasDerivWithinAt
        exact he.mul (hder s hs))
      (B := fun _ => x i) (B' := fun _ => 0)
      (by simp [hx0]) continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
      (fun s hs => by
        have h1 := hpos s hs.1
        have h2 := Real.exp_pos (-C * s)
        have h3 := le_abs_self (T.op s g i)
        nlinarith)
      (Set.right_mem_Icc.mpr ht)
    simp only at key
    have h4 : Real.exp (C * t) * Real.exp (-C * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc T.op t x i = Real.exp (C*t) * (Real.exp (-C * t) * T.op t x i) := by
          rw [← mul_assoc, h4, one_mul]
      _ ≤ Real.exp (C*t) * x i := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

theorem OMA.solution : type_of% @OMA.S_mo_385836.main := by
  intro T x g C hx hC h0 hg
  have hb := OMA.S385836_bounds T x g C h0 hg
  have herr : ∀ t : ℝ, 0 ≤ t → ∀ i, |T.op t x i / x i - 1| ≤ Real.exp (C*t) - 1 := by
    intro t ht i
    obtain ⟨l, u⟩ := hb t ht i
    have hxi := hx i
    have hu : T.op t x i / x i ≤ Real.exp (C*t) := (div_le_iff₀ hxi).mpr u
    have hl : Real.exp (-C*t) ≤ T.op t x i / x i := (le_div_iff₀ hxi).mpr l
    have e1 := Real.add_one_le_exp (C*t)
    have e2 := Real.add_one_le_exp (-C*t)
    rw [abs_le]; constructor <;> nlinarith
  have hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove (OMA.S_mo_385836.errors T x t) := by
    intro t ht
    refine ⟨Real.exp (C*t) - 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact herr t ht i
  have hsup : ∀ t : ℝ, 0 ≤ t → sSup (OMA.S_mo_385836.errors T x t) ≤ Real.exp (C*t) - 1 := by
    intro t ht
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    exact herr t ht i
  refine ⟨hb, fun t ht => ⟨hbdd t ht, hsup t ht⟩, ?_⟩
  have hlim : Filter.Tendsto (fun t : ℝ => Real.exp (C*t) - 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun t : ℝ => Real.exp (C*t) - 1) := by fun_prop
    have := hc.tendsto 0
    simp only [mul_zero, Real.exp_zero, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0:ℝ) ≤ t := le_of_lt ht
    exact le_csSup_of_le (hbdd t ht') ⟨0, rfl⟩ (abs_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hsup t (le_of_lt ht)
