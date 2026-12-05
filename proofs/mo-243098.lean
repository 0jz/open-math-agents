import OMAStatements.S_mo_243098

open OMA.S_mo_243098 MeasureTheory Set
open scoped ENNReal ContDiff

namespace Mo243098

def domain (a : ℝ) : Set (Ambient 1) := {x | 0 < x 0 ∧ x 0 < a}

lemma coord_cont : Continuous (fun x : Ambient 1 => x 0) := by fun_prop

lemma domain_open (a : ℝ) : IsOpen (domain a) :=
  (isOpen_lt continuous_const coord_cont).inter (isOpen_lt coord_cont continuous_const)

lemma domain_bounded (a : ℝ) : Bornology.IsBounded (domain a) := by
  apply (Metric.isBounded_closedBall (x := (0 : Ambient 1)) (r := a)).subset
  intro x hx
  change 0 < x 0 ∧ x 0 < a at hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs, abs_of_pos hx.1]
  exact hx.2.le

lemma domain_smooth (a : ℝ) (ha : 0 < a) : SmoothDomain (domain a) := by
  refine ⟨domain_open a, ?_⟩
  intro x hx
  by_cases hl : x 0 < a
  · let s : Set (Ambient 1) := {y | y 0 < a}
    let e := OpenPartialHomeomorph.ofSet s (isOpen_lt coord_cont continuous_const)
    refine ⟨0, e, hl, contDiff_id.contDiffOn, contDiff_id.contDiffOn, ?_⟩
    intro y hy
    change (0 < y 0 ∧ y 0 < a) ↔ 0 < y 0
    exact and_iff_left hy
  · let b : Ambient 1 := WithLp.toLp 2 (fun _ => a)
    let s : Set (Ambient 1) := {y | 0 < y 0}
    let e := (Homeomorph.subLeft b).toOpenPartialHomeomorph.restrOpen s
      (isOpen_lt continuous_const coord_cont)
    have hx0 : 0 < x 0 := lt_of_lt_of_le ha (le_of_not_gt hl)
    have hd : ContDiff ℝ ∞ (fun y : Ambient 1 => b - y) := contDiff_const.sub contDiff_id
    refine ⟨0, e, ?_, hd.contDiffOn, ?_, ?_⟩
    · simpa [e, s, OpenPartialHomeomorph.restrOpen_source] using hx0
    · have hi : ContDiff ℝ ∞ (fun y : Ambient 1 => -y + b) := contDiff_id.neg.add contDiff_const
      exact hi.contDiffOn
    · intro y hy
      have hy' : 0 < y 0 := by simpa [e, s, OpenPartialHomeomorph.restrOpen_source] using hy
      change (0 < y 0 ∧ y 0 < a) ↔ 0 < a - y 0
      rw [and_iff_right hy', sub_pos]

lemma domain_measure (a : ℝ) : domainVolume (domain a) univ = ENNReal.ofReal a := by
  rw [domainVolume, Measure.restrict_apply_univ]
  have h := (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  exact (h.measure_preimage (s := Ioo 0 a) measurableSet_Ioo.nullMeasurableSet).trans
    (by rw [Real.volume_Ioo, sub_zero])

lemma computable_two : IsComputableReal 2 := by
  refine ⟨fun _ => (2, 0), Computable.const _, ?_⟩
  intro k
  norm_num [ratValue]

abbrev Expo := ENNReal.ofReal 2

instance factExpo : Fact (1 ≤ Expo) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

noncomputable abbrev μa (a : ℝ) := domainVolume (domain a)

instance finiteDomain (a : ℝ) : IsFiniteMeasure (μa a) := ⟨by
  rw [domain_measure]
  exact ENNReal.ofReal_lt_top⟩

def constCode (n : ℤ) : CenterCode := [([], (((n, 0), []), ((0, 0), [])))]

lemma eval_code (n : ℤ) (x : Ambient 1) : centerValue ℝ (constCode n) x = n := by
  norm_num [centerValue, constCode, affineValue, ratValue]

lemma cell_const (a : ℝ) (n : ℤ) (r : RatCode) :
    cell ℝ (domain a) 2 (constCode n, r) =
      Metric.closedBall (Lp.const Expo (μa a) (n : ℝ)) (ratValue r : ℝ) := by
  have hc : (fun x => Lp.const Expo (μa a) (n : ℝ) x) =ᵐ[μa a]
      centerValue ℝ (constCode n) := by
    filter_upwards [Lp.coeFn_const Expo (μa a) (n : ℝ)] with x hx
    exact hx.trans (eval_code n x).symm
  ext x
  change (∃ c : Lp ℝ Expo (μa a), (fun t => c t) =ᵐ[μa a] centerValue ℝ (constCode n) ∧
    x ∈ Metric.closedBall c (ratValue r : ℝ)) ↔ _
  constructor
  · rintro ⟨c, hce, hx⟩
    rwa [Lp.ext (hce.trans hc.symm)] at hx
  · exact fun hx => ⟨_, hc, hx⟩

lemma norm_one_const (a : ℝ) (ha : 0 < a) :
    ‖Lp.const Expo (μa a) (1 : ℝ)‖ = Real.sqrt a := by
  rw [Lp.norm_const' _ _ _ (by simp) ENNReal.ofReal_ne_top,
    Measure.real, domain_measure, ENNReal.toReal_ofReal ha.le, Real.sqrt_eq_rpow]
  norm_num [Expo, ENNReal.toReal_ofReal]

lemma subset_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E} (hc : 0 < ‖c‖) (r : ℝ) :
    Metric.closedBall c 1 ⊆ Metric.ball 0 r ↔ ‖c‖ + 1 < r := by
  constructor
  · intro h
    have hx : c + ‖c‖⁻¹ • c ∈ Metric.closedBall c 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
    have hy := h hx
    rw [Metric.mem_ball, dist_zero_right] at hy
    have he : c + ‖c‖⁻¹ • c = (1 + ‖c‖⁻¹) • c := by rw [add_smul, one_smul]
    rwa [he, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 + ‖c‖⁻¹), add_mul,
      one_mul, inv_mul_cancel₀ hc.ne'] at hy
  · intro hr x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖x‖ = ‖x - c + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
      _ < r := by linarith

def rel (a : ℝ) (t : CellTriple) : Prop :=
  cell ℝ (domain a) 2 t.1 ⊆ interior (cell ℝ (domain a) 2 t.2.1 ∪ cell ℝ (domain a) 2 t.2.2)

def test (r : RatCode) : CellTriple := ((constCode 1, (1, 0)), (constCode 0, r), (constCode 0, r))

lemma test_iff (a : ℝ) (ha : 0 < a) (r : RatCode) :
    rel a (test r) ↔ Real.sqrt a + 1 < (ratValue r : ℝ) := by
  have hc : 0 < ‖Lp.const Expo (μa a) (1 : ℝ)‖ := by
    rw [norm_one_const a ha]
    exact Real.sqrt_pos.2 ha
  have : Nontrivial (Lp ℝ Expo (μa a)) :=
    ⟨⟨_, 0, norm_pos_iff.mp hc⟩⟩
  have hzero : Lp.const Expo (μa a) (0 : ℝ) = 0 :=
    (Lp.constₗ Expo (μa a) ℝ).map_zero
  simp only [rel, test, cell_const, Int.cast_zero, Int.cast_one, hzero, union_self,
    interior_closedBall']
  have hone : (ratValue (1, 0) : ℝ) = 1 := by norm_num [ratValue]
  rw [hone, subset_ball hc, norm_one_const a ha]

def ratCode (q : ℚ) : RatCode := (q.num, q.den - 1)

lemma ratCode_val (q : ℚ) : ratValue (ratCode q) = q := by
  have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  have hd' : (↑(q.den - 1) : ℚ) + 1 = q.den := by exact_mod_cast hd
  change (q.num : ℚ) / ((↑(q.den - 1) : ℚ) + 1) = q
  rw [hd', Rat.num_div_den]

instance tripleCoding : Primcodable CellTriple := cellTriplePrimcodable

def machine (a : ℝ) (n : ℕ) : Part ℕ :=
  ((Encodable.decode (α := CellTriple) n : Option CellTriple) : Part CellTriple).bind
    (fun t => Part.map Encodable.encode (Part.assert (rel a t) (fun _ => Part.some ())))

lemma machine_re {a : ℝ} (h : REPred (rel a)) : Nat.Partrec (machine a) := h

lemma machine_dom (a : ℝ) (t : CellTriple) : (machine a (Encodable.encode t)).Dom ↔ rel a t := by
  simp [machine, Part.map_Dom, Part.assert, Part.some]

lemma not_re (h : ForLpDomains (fun R => REPred R)) : False := by
  let f : ℝ → {g : ℕ →. ℕ // Partrec g} := fun x =>
    ⟨machine (Real.exp x), Partrec.nat_iff.mpr (machine_re (h ℝ 1 (by norm_num) _
      (domain_bounded _) (domain_smooth _ (Real.exp_pos x)) 2 (by norm_num) computable_two))⟩
  apply not_injective_uncountable_countable f
  intro x y hxy
  have hm : machine (Real.exp x) = machine (Real.exp y) := congrArg Subtype.val hxy
  have hc : ∀ q : ℚ, Real.sqrt (Real.exp x) + 1 < (q : ℝ) ↔
      Real.sqrt (Real.exp y) + 1 < (q : ℝ) := by
    intro q
    have he := congrArg (fun g : ℕ →. ℕ => (g (Encodable.encode (test (ratCode q)))).Dom) hm
    simpa only [machine_dom, test_iff _ (Real.exp_pos _), ratCode_val] using Iff.of_eq he
  have he : Real.sqrt (Real.exp x) + 1 = Real.sqrt (Real.exp y) + 1 :=
    le_antisymm (le_of_forall_lt_rat_imp_le fun q hq => ((hc q).2 hq).le)
      (le_of_forall_lt_rat_imp_le fun q hq => ((hc q).1 hq).le)
  have hs : Real.sqrt (Real.exp x) ^ 2 = Real.sqrt (Real.exp y) ^ 2 :=
    congrArg (fun z : ℝ => z ^ 2) (add_right_cancel he)
  rw [Real.sq_sqrt (Real.exp_pos x).le, Real.sq_sqrt (Real.exp_pos y).le] at hs
  exact Real.exp_injective hs

end Mo243098

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243098.main) := by
  intro h
  exact Mo243098.not_re h.2.1
