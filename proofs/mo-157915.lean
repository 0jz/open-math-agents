import OMAStatements.S_mo_157915

open Set MeasureTheory Metric
open scoped ENNReal
namespace OMA.Cube
open OMA.S_mo_157915

abbrev F (n : ℕ) := Fin n × Bool
abbrev Y (n : ℕ) := Fin n → ℝ
abbrev coord {n : ℕ} (x : E n) (i : Fin n) : ℝ := x.ofLp i

def sg (b : Bool) : ℝ := if b then 1 else -1

def slack {n : ℕ} (x : E n) (a : F n) : ℝ := 1 - sg a.2 * coord x a.1

def cube (n : ℕ) : Set (E n) := (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' closedBall 0 1
abbrev X (n : ℕ) := ↥(interior (cube n))

lemma cube_compact (n : ℕ) : IsCompact (cube n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

lemma cube_convex (n : ℕ) : Convex ℝ (cube n) :=
  (convex_closedBall _ _).linear_preimage (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

lemma mem_cube {n : ℕ} {x : E n} : x ∈ cube n ↔ ∀ a, 0 ≤ slack x a := by
  rw [cube, mem_preimage, mem_closedBall, dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1)]
  simp only [Real.dist_eq, Pi.zero_apply, sub_zero]
  constructor
  · intro h a
    have hh := abs_le.mp (h a.1)
    rcases a with ⟨i, b⟩
    cases b <;> simp [slack, sg] <;> change -1 ≤ coord x i ∧ coord x i ≤ 1 at hh <;> linarith
  · intro h i
    apply abs_le.mpr
    have h₁ := h (i, true)
    have h₂ := h (i, false)
    simp [slack, sg] at h₁ h₂
    change -1 ≤ coord x i ∧ coord x i ≤ 1
    constructor <;> linarith

lemma mem_int {n : ℕ} {x : E n} : x ∈ interior (cube n) ↔ ∀ a, 0 < slack x a := by
  change x ∈ interior ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹' closedBall 0 1) ↔ _
  rw [← (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.preimage_interior,
    interior_closedBall _ (by norm_num : (1:ℝ) ≠ 0), mem_preimage, mem_ball, dist_pi_lt_iff (by norm_num : (0:ℝ) < 1)]
  simp only [Real.dist_eq, Pi.zero_apply, sub_zero]
  constructor
  · intro h a
    have hh := abs_lt.mp (h a.1)
    rcases a with ⟨i, b⟩
    cases b <;> simp [slack, sg] <;> change -1 < coord x i ∧ coord x i < 1 at hh <;> linarith
  · intro h i
    apply abs_lt.mpr
    have h₁ := h (i, true)
    have h₂ := h (i, false)
    simp [slack, sg] at h₁ h₂
    change -1 < coord x i ∧ coord x i < 1
    constructor <;> linarith

lemma slack_chord {n : ℕ} (x y : E n) (t : ℝ) (a : F n) :
    slack (x + t • (y-x)) a = slack x a + t * (slack y a - slack x a) := by
  simp only [slack, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

lemma slack_pos {n : ℕ} (x : X n) (a : F n) : 0 < slack x.val a := mem_int.mp x.property a

noncomputable def logcoords {n : ℕ} (x : X n) (p : F n × F n) : ℝ :=
  (Real.log (slack x.val p.1) - Real.log (slack x.val p.2))/2

lemma logcoords_inj {n : ℕ} : Function.Injective (@logcoords n) := by
  intro x y h
  apply Subtype.ext
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  funext i
  have h' := congrFun h ((i, false), (i, true))
  have pp (u : X n) : 0 < 1 + coord u.val i ∧ 0 < 1 - coord u.val i := by
    constructor
    · simpa [slack, sg, sub_neg_eq_add] using slack_pos u (i,false)
    · simpa [slack, sg, sub_pos] using slack_pos u (i,true)
  change coord x.val i = coord y.val i
  have heq : Real.log ((1 + coord x.val i) / (1 - coord x.val i)) =
      Real.log ((1 + coord y.val i) / (1 - coord y.val i)) := by
    rw [Real.log_div (pp x).1.ne' (pp x).2.ne', Real.log_div (pp y).1.ne' (pp y).2.ne']
    simpa [logcoords, slack, sg] using h'
  have hh := Real.log_injOn_pos (div_pos (pp x).1 (pp x).2) (div_pos (pp y).1 (pp y).2) heq
  field_simp [(pp x).2.ne', (pp y).2.ne'] at hh
  nlinarith

noncomputable abbrev cubeMetric (n : ℕ) : MetricSpace (X n) :=
  MetricSpace.induced logcoords logcoords_inj inferInstance

lemma chord_formula {n : ℕ} {x y : X n} (hxy : x ≠ y) :
    ∃ m M : ℝ, (0 < m ∧ m < 1 ∧ 1 < M) ∧
      (∃ A B : F n, m = slack y.val A / slack x.val A ∧ M = slack y.val B / slack x.val B) ∧
      (∀ a : F n, m ≤ slack y.val a / slack x.val a ∧ slack y.val a / slack x.val a ≤ M) ∧
      {t : ℝ | x.val + t • (y.val - x.val) ∈ cube n} = Icc (-1/(M-1)) (1/(1-m)) := by
  classical
  let r (a : F n) := slack y.val a / slack x.val a
  have hi : ∃ i, coord x.val i ≠ coord y.val i := by
    by_contra! h
    exact hxy (Subtype.ext ((EuclideanSpace.equiv (Fin n) ℝ).injective (funext h)))
  obtain ⟨i, hi⟩ := hi
  obtain ⟨A, _, hA⟩ := Finset.exists_min_image Finset.univ r ⟨(i,true),Finset.mem_univ _⟩
  obtain ⟨B, _, hB⟩ := Finset.exists_max_image Finset.univ r ⟨(i,true),Finset.mem_univ _⟩
  let m := r A
  let M := r B
  have hm₀ : 0 < m := div_pos (slack_pos y A) (slack_pos x A)
  have hlt : ∃ a, r a < 1 := by
    rcases lt_or_gt_of_ne hi with h | h
    · refine ⟨(i,true), (div_lt_one (slack_pos x _)).mpr ?_⟩
      simpa [slack,sg] using h
    · refine ⟨(i,false), (div_lt_one (slack_pos x _)).mpr ?_⟩
      simpa [slack,sg] using h
  have hgt : ∃ a, 1 < r a := by
    rcases lt_or_gt_of_ne hi with h | h
    · refine ⟨(i,false), (one_lt_div (slack_pos x _)).mpr ?_⟩
      simpa [slack,sg] using h
    · refine ⟨(i,true), (one_lt_div (slack_pos x _)).mpr ?_⟩
      simpa [slack,sg] using h
  obtain ⟨l, hl⟩ := hlt
  obtain ⟨u, hu⟩ := hgt
  have hm : m < 1 := (hA l (Finset.mem_univ _)).trans_lt hl
  have hM : 1 < M := hu.trans_le (hB u (Finset.mem_univ _))
  refine ⟨m,M,⟨hm₀,hm,hM⟩,⟨A,B,rfl,rfl⟩,fun a => ⟨hA a (Finset.mem_univ _),hB a (Finset.mem_univ _)⟩,?_⟩
  ext t
  simp only [mem_ofPred_eq, mem_cube, slack_chord, mem_Icc]
  have hh (a : F n) : 0 ≤ slack x.val a + t * (slack y.val a - slack x.val a) ↔
      0 ≤ 1 + t * (r a - 1) := by
    have he : slack x.val a * (1 + t * (r a - 1)) =
        slack x.val a + t * (slack y.val a - slack x.val a) := by
      dsimp [r]
      field_simp [(slack_pos x a).ne']
    rw [← he, mul_nonneg_iff_of_pos_left (slack_pos x a)]
  simp only [hh]
  rw [div_le_iff₀ (sub_pos.mpr hM), le_div_iff₀ (sub_pos.mpr hm)]
  constructor
  · intro h
    exact ⟨by linarith [h B], by linarith [h A]⟩
  · rintro ⟨ht₁,ht₂⟩ a
    rcases le_total 0 t with h | h
    · have h' := mul_le_mul_of_nonneg_left (hA a (Finset.mem_univ _)) h
      linarith
    · have h' := mul_le_mul_of_nonpos_left (hB a (Finset.mem_univ _)) h
      linarith

lemma hilbert_with_bounds {n : ℕ} {x y : X n} (hxy : x ≠ y)
    {m M : ℝ} (hm₀ : 0 < m) (hm : m < 1) (hM : 1 < M)
    (h : {t : ℝ | x.val + t • (y.val-x.val) ∈ cube n} = Icc (-1/(M-1)) (1/(1-m))) :
    hilbertDist (cube n) x y = (Real.log M - Real.log m)/2 := by
  have hα : -1/(M-1) < (0:ℝ) := div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hM)
  have hβ : (1:ℝ) < 1/(1-m) := (lt_div_iff₀ (sub_pos.mpr hm)).2 (by linarith)
  have hab : -1/(M-1) ≤ 1/(1-m) := by linarith
  let v := y.val-x.val
  let p (t : ℝ) := x.val + t • v
  have hp₀ : p 0 = x.val := by simp [p]
  have hp₁ : p 1 = y.val := by simp [p,v]
  have hp (s t : ℝ) : dist (p s) (p t) = |s-t| * ‖v‖ := by
    simp [p, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hv : ‖v‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro e
    exact hxy (Subtype.ext ((sub_eq_zero.mp e).symm))
  rw [hilbertDist, if_neg hxy]
  dsimp only
  rw [h, csInf_Icc hab, csSup_Icc hab]
  change (1 / 2 : ℝ) * Real.log ((dist x.val (p (1/(1-m))) / dist y.val (p (1/(1-m)))) *
    (dist y.val (p (-1/(M-1))) / dist x.val (p (-1/(M-1))))) = _
  rw [← hp₀, ← hp₁, hp, hp, hp, hp]
  rw [abs_of_neg (by linarith : 0 - 1/(1-m) < 0), abs_of_neg (by linarith : 1 - 1/(1-m) < 0),
    abs_of_pos (by linarith : 0 < 1 - -1/(M-1)), abs_of_pos (by linarith : 0 < 0 - -1/(M-1))]
  have he : ((-(0 - 1/(1-m)) * ‖v‖) / (-(1 - 1/(1-m)) * ‖v‖)) *
      (((1 - -1/(M-1)) * ‖v‖) / ((0 - -1/(M-1)) * ‖v‖)) = M/m := by
    field_simp [hv, hm₀.ne', (sub_pos.mpr hm).ne', (sub_pos.mpr hM).ne']
    ring
  rw [he, Real.log_div (by linarith : M ≠ 0) hm₀.ne']
  ring

lemma dist_log {n : ℕ} (x y : X n) :
    @dist _ (cubeMetric n).toDist x y = dist (logcoords x) (logcoords y) := rfl

lemma dist_with_bounds {n : ℕ} (x y : X n) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    {A B : F n} (hA : m = slack y.val A / slack x.val A) (hB : M = slack y.val B / slack x.val B)
    (h : ∀ a : F n, m ≤ slack y.val a / slack x.val a ∧ slack y.val a / slack x.val a ≤ M) :
    @dist _ (cubeMetric n).toDist x y = (Real.log M - Real.log m)/2 := by
  let D := (Real.log M - Real.log m)/2
  have hD : 0 ≤ D := by dsimp [D]; linarith [Real.log_le_log hm hM]
  have hg (p : F n × F n) : logcoords x p - logcoords y p =
      (Real.log (slack y.val p.2 / slack x.val p.2) - Real.log (slack y.val p.1 / slack x.val p.1))/2 := by
    rw [Real.log_div (slack_pos y _).ne' (slack_pos x _).ne', Real.log_div (slack_pos y _).ne' (slack_pos x _).ne']
    unfold logcoords
    ring
  rw [dist_log]
  change dist (logcoords x) (logcoords y) = D
  apply le_antisymm
  · apply (dist_pi_le_iff hD).mpr
    intro p
    rw [Real.dist_eq, hg, abs_le]
    have h' (a : F n) : Real.log m ≤ Real.log (slack y.val a / slack x.val a) ∧
        Real.log (slack y.val a / slack x.val a) ≤ Real.log M :=
      ⟨Real.log_le_log hm (h a).1, Real.log_le_log (div_pos (slack_pos y a) (slack_pos x a)) (h a).2⟩
    dsimp [D]
    constructor <;> linarith [(h' p.1).1, (h' p.1).2, (h' p.2).1, (h' p.2).2]
  · have hh := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist (logcoords x) (logcoords y))) (A,B)
    rw [Real.dist_eq, hg, ← hA, ← hB] at hh
    change |D| ≤ _ at hh
    rwa [abs_of_nonneg hD] at hh

lemma metric_agrees {n : ℕ} (x y : X n) : @dist _ (cubeMetric n).toDist x y = hilbertDist (cube n) x y := by
  classical
  by_cases h : x = y
  · subst y
    rw [dist_log, dist_self, hilbertDist, if_pos rfl]
  · obtain ⟨m,M,⟨hm₀,hm,hM⟩,⟨A,B,hA,hB⟩,hr,hI⟩ := chord_formula h
    rw [hilbert_with_bounds h hm₀ hm hM hI, dist_with_bounds x y hm₀ (hm.trans hM).le hA hB hr]

-- Use a type synonym to separate the Hilbert metric from the ambient subtype metric.
def HX (n : ℕ) := X n
noncomputable instance (n : ℕ) : MetricSpace (HX n) := cubeMetric n
noncomputable instance (n : ℕ) : MeasurableSpace (HX n) := borel (HX n)
instance (n : ℕ) : BorelSpace (HX n) := ⟨rfl⟩

abbrev raw {n : ℕ} (x : HX n) : X n := x
abbrev wrap {n : ℕ} (x : X n) : HX n := x

noncomputable def center (n : ℕ) : HX n := wrap ⟨0,mem_int.mpr (fun a => by simp [slack])⟩

noncomputable def lc {n : ℕ} (x : HX n) (p : F n × F n) : ℝ := logcoords (raw x) p

lemma lc_iso {n : ℕ} : Isometry (@lc n) := Isometry.of_dist_eq (by intros; rfl)

lemma log_dist {n : ℕ} (x y : HX n) (a b : F n) :
    |(Real.log (slack (raw x).val a) - Real.log (slack (raw y).val a)) -
      (Real.log (slack (raw x).val b) - Real.log (slack (raw y).val b))| ≤ 2 * dist x y := by
  change _ ≤ 2 * dist (lc x) (lc y)
  have h := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist (lc x) (lc y))) (a,b)
  rw [Real.dist_eq] at h
  have hh : (Real.log (slack (raw x).val a) - Real.log (slack (raw y).val a)) -
      (Real.log (slack (raw x).val b) - Real.log (slack (raw y).val b)) = 2 * (lc x (a,b) - lc y (a,b)) := by
    unfold lc logcoords
    ring
  rw [hh, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

lemma one_coord_dist {n : ℕ} (x y : HX n) (a : F n) :
    Real.log (slack (raw x).val a) - Real.log (slack (raw y).val a) ≤ 2 * dist x y := by
  let b : F n := (a.1,!a.2)
  have hsum (u : E n) : slack u a + slack u b = 2 := by
    obtain ⟨i,c⟩ := a
    cases c <;> simp [slack, b, sg] <;> ring
  by_cases h : slack (raw x).val a ≤ slack (raw y).val a
  · have hh := Real.log_le_log (slack_pos (raw x) a) h
    have hp : 0 ≤ dist x y := dist_nonneg
    linarith
  · have h' : ¬ slack (raw y).val b ≤ slack (raw x).val b := by
      intro h''
      apply h
      linarith [hsum (raw x).val, hsum (raw y).val]
    have hh := Real.log_le_log (slack_pos (raw x) b) (le_of_not_ge h')
    have hd := le_trans (le_abs_self _) (log_dist x y a b)
    linarith

noncomputable def chart {n : ℕ} (s : Fin n → Bool) (x : HX n) : Y n :=
  fun i => Real.log (slack (raw x).val (i,s i))

def orth {n : ℕ} (s : Fin n → Bool) : Set (HX n) := {x | ∀ i, 0 < sg (s i) * coord (raw x).val i}

lemma orth_pairwise (n : ℕ) : Pairwise (fun s t => Disjoint (orth (n:=n) s) (orth t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro x hxs hxt
  apply hst
  funext i
  have hs := hxs i
  have ht := hxt i
  cases hsi : s i <;> cases hti : t i <;> simp [hsi,hti,sg] at hs ht ⊢ <;> linarith

lemma orth_measurable {n : ℕ} (s : Fin n → Bool) : MeasurableSet (orth s) := by
  have heq (x : HX n) (i : Fin n) : 0 < sg (s i) * coord (raw x).val i ↔
      0 < lc x ((i,!(s i)),(i,s i)) := by
    rw [lc, logcoords, lt_div_iff₀ (by norm_num : (0:ℝ) < 2), zero_mul, sub_pos,
      Real.log_lt_log_iff (slack_pos (raw x) _) (slack_pos (raw x) _)]
    cases s i <;> simp [slack,sg] <;> constructor <;> intro hh <;> linarith
  have hset : orth s = ⋂ i : Fin n, {x | 0 < lc x ((i,!(s i)),(i,s i))} := by
    ext x
    simp only [orth, mem_ofPred_eq, mem_iInter]
    exact forall_congr' (heq x)
  rw [hset]
  apply MeasurableSet.iInter
  intro i
  apply measurableSet_lt measurable_const
  exact ((continuous_apply _).comp lc_iso.continuous).measurable

lemma chart_surj {n : ℕ} (s : Fin n → Bool) :
    (univ.pi fun _ : Fin n => Ioo (-(138/100 : ℝ)) 0) ⊆ chart s '' (orth s ∩ ball (center n) 1) := by
  intro z hz
  let w : E n := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => sg (s i) * (1 - Real.exp (z i)))
  have hw (i : Fin n) : coord w i = sg (s i) * (1 - Real.exp (z i)) := rfl
  have hExp (i : Fin n) : 1/4 < Real.exp (z i) ∧ Real.exp (z i) < 1 := by
    have hz' := hz i (mem_univ i)
    have hh : -(138/100 : ℝ) > Real.log (1/4) := by
      rw [one_div, Real.log_inv, Real.log_four_eq]
      linarith [Real.log_two_gt_d9]
    exact ⟨Real.lt_exp_of_log_lt (hh.trans hz'.1), Real.exp_lt_one_iff.mpr hz'.2⟩
  have hslack (a : F n) : 1/4 < slack w a ∧ slack w a < 7/4 := by
    obtain ⟨i,b⟩ := a
    have h := hExp i
    simp only [slack, hw]
    cases s i <;> cases b <;> simp [sg] <;> constructor <;> linarith
  let x : HX n := wrap ⟨w, mem_int.mpr fun a => by linarith [(hslack a).1]⟩
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro i
    change 0 < sg (s i) * coord w i
    rw [hw]
    have hi := (hz i (mem_univ i)).2
    cases s i <;> simpa [sg] using hi
  · change dist (lc x) (lc (center n)) < 1
    apply (dist_pi_lt_iff (by norm_num : (0:ℝ) < 1)).mpr
    rintro ⟨a,b⟩
    have hcenter (c : F n) : slack (raw (center n)).val c = 1 := by simp [center,slack]
    rw [Real.dist_eq]
    simp only [lc, logcoords, hcenter, Real.log_one, sub_self, zero_div, sub_zero, abs_lt]
    change -(1:ℝ) < (Real.log (slack w a) - Real.log (slack w b))/2 ∧ _
    have h7 : Real.log (7:ℝ) < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num), show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9, sq_nonneg (Real.exp 1 - 27/10)]
    have hh (c d : F n) : Real.log (slack w c) - Real.log (slack w d) < 2 := by
      rw [← Real.log_div (by linarith [(hslack c).1] : slack w c ≠ 0) (by linarith [(hslack d).1] : slack w d ≠ 0)]
      apply lt_trans _ h7
      apply Real.log_lt_log (div_pos (by linarith [(hslack c).1]) (by linarith [(hslack d).1]))
      apply (div_lt_iff₀ (by linarith [(hslack d).1])).mpr
      linarith [(hslack c).2,(hslack d).1]
    constructor <;> linarith [hh a b,hh b a]
  · funext i
    change Real.log (slack w (i,s i)) = z i
    have h : slack w (i,s i) = Real.exp (z i) := by
      simp only [slack,hw]
      cases s i <;> simp [sg]
    rw [h,Real.log_exp]

noncomputable def penalty (n : ℕ) : ℝ≥0∞ := (n+1 : ℝ≥0∞) * ENNReal.ofReal (101/100 : ℝ)^n

def box {n : ℕ} (a : Y n) (r : ℝ) : Set (Y n) :=
  univ.pi fun i => Ico (a i) (a i + r)

def shift {n : ℕ} (s : Finset (Fin n)) (r : ℝ) : Y n :=
  fun i => if i ∈ s then r else 0

lemma box_volume {n : ℕ} (a : Y n) (r : ℝ) : volume (box a r) = ENNReal.ofReal r ^ n := by
  rw [box, Real.volume_pi_Ico]
  simp

lemma closed_bound {n : ℕ} (S : Set (Y n)) (L : Y n →L[ℝ] ℝ) (D : ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, L x - L y ≤ D) :
    ∀ x ∈ closure S, ∀ y ∈ closure S, L x - L y ≤ D := by
  intro x hx y hy
  have haux (u : Y n) (hu : u ∈ S) : L u - L y ≤ D :=
    closure_minimal (fun v hv => h u hu v hv) (isClosed_le (continuous_const.sub L.continuous) continuous_const) hy
  exact closure_minimal haux (isClosed_le (L.continuous.sub continuous_const) continuous_const) hx

-- Fold into a box of side r. Among shifts with the same number of shifted
-- coordinates, the images are disjoint by the coordinate-difference bound.
lemma closed_outer_bound {n : ℕ} (S : Set (Y n)) (hS : MeasurableSet S) (D r : ℝ) (hr : 0 < r) (hDr : D < 2*r)
    (h₁ : ∀ x ∈ S, ∀ y ∈ S, ∀ i, x i - y i ≤ D)
    (h₂ : ∀ x ∈ S, ∀ y ∈ S, ∀ i j, (x i - y i) - (x j - y j) ≤ D) :
    volume S ≤ (n+1 : ℝ≥0∞) * ENNReal.ofReal r ^ n := by
  classical
  by_cases hn : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn]
  let a (i : Fin n) := sInf ((fun x : Y n => x i) '' S)
  obtain ⟨z,hz⟩ := hn
  have hb (i : Fin n) : BddBelow ((fun x : Y n => x i) '' S) := by
    refine ⟨z i - D, ?_⟩
    rintro x ⟨y,hy,rfl⟩
    linarith [h₁ z hz y hy i]
  let U (s : Finset (Fin n)) := {x ∈ box a r | x + shift s r ∈ S}
  have hU (s : Finset (Fin n)) : MeasurableSet (U s) := by
    exact (MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)).inter ((measurable_id.add_const _ ) hS)
  have hsubset (x : Y n) (hx : x ∈ S) : ∀ i, a i ≤ x i ∧ x i < a i + 2*r := by
    intro i
    constructor
    · exact csInf_le (hb i) (mem_image_of_mem _ hx)
    · have hh : x i - D ≤ a i := by
        apply le_csInf ⟨z i, mem_image_of_mem (fun v : Y n => v i) hz⟩
        rintro _ ⟨y,hy,rfl⟩
        linarith [h₁ x hx y hy i]
      linarith
  let c (s : Finset (Fin n)) : Fin (n+1) := ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)⟩
  let V (k : Fin (n+1)) (s : Finset (Fin n)) := if c s = k then U s else ∅
  have hV (k) : Pairwise (fun s t => Disjoint (V k s) (V k t)) := by
    intro s t hst
    change Disjoint (V k s) (V k t)
    simp only [V]
    split_ifs with hs ht ht
    · have hc : s.card = t.card := congrArg Fin.val (hs.trans ht.symm)
      have hₛ : ¬ s ⊆ t := fun h => hst (Finset.eq_of_subset_of_card_le h hc.ge)
      have hₜ : ¬ t ⊆ s := fun h => hst (Finset.eq_of_subset_of_card_le h hc.le).symm
      obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hₛ
      obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hₜ
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hh := h₂ _ hx.2 _ hy.2 i j
      simp [shift, Pi.add_apply, hi, hi', hj, hj'] at hh
      linarith
    all_goals simp
  have hcov : S ⊆ ⋃ (k : Fin (n+1)) (s : Finset (Fin n)), (fun x => x + shift s r) '' V k s := by
    intro x hx
    let s := Finset.univ.filter fun i => a i + r ≤ x i
    refine mem_iUnion.mpr ⟨c s,mem_iUnion.mpr ⟨s,x - shift s r, ?_, by simp⟩⟩
    simp only [V, if_pos rfl]
    refine ⟨?_, by simpa using hx⟩
    intro i _
    obtain ⟨hl,hu⟩ := hsubset x hx i
    change a i ≤ x i - shift s r i ∧ x i - shift s r i < a i + r
    by_cases h : a i + r ≤ x i
    · simp [shift, s, h]
      constructor <;> linarith
    · simp [shift, s, h, hl, lt_of_not_ge h]
  calc
    volume S ≤ ∑' k : Fin (n+1), ∑' s : Finset (Fin n), volume ((fun x => x + shift s r) '' V k s) :=
      (measure_mono hcov).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun _ => measure_iUnion_le _)))
    _ ≤ ∑' _ : Fin (n+1), volume (box a r) := by
      apply ENNReal.tsum_le_tsum
      intro k
      have hh (s) : volume ((fun x => x + shift s r) '' V k s) = volume (V k s) := by
        simp only [image_add_right, measure_preimage_add_right]
      simp_rw [hh]
      rw [← measure_iUnion (hV k) (fun s => by by_cases h : c s = k <;> simp [V, h, hU])]
      apply measure_mono
      intro x hx
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx
      by_cases h : c s = k
      · exact And.left (show x ∈ U s by simpa [V,h] using hs)
      · simp [V,h] at hs
    _ = _ := by simp [box_volume, tsum_fintype, nsmul_eq_mul]

lemma outer_bound {n : ℕ} (S : Set (Y n)) (D r : ℝ) (hr : 0 < r) (hDr : D < 2*r)
    (h₁ : ∀ x ∈ S, ∀ y ∈ S, ∀ i, x i - y i ≤ D)
    (h₂ : ∀ x ∈ S, ∀ y ∈ S, ∀ i j, (x i - y i) - (x j - y j) ≤ D) :
    volume S ≤ (n+1 : ℝ≥0∞) * ENNReal.ofReal r ^ n := by
  let proj (i : Fin n) : Y n →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  refine (measure_mono subset_closure).trans (closed_outer_bound _ isClosed_closure.measurableSet D r hr hDr ?_ ?_)
  · intro x hx y hy i
    exact closed_bound S (proj i) D (fun u hu v hv => h₁ u hu v hv i) x hx y hy
  · intro x hx y hy i j
    let L : Y n →L[ℝ] ℝ := proj i - proj j
    have hL (u v : Y n) : L u - L v = (u i - v i) - (u j - v j) := by
      change (u i-u j)-(v i-v j) = _
      ring
    simpa only [hL] using closed_bound S L D (fun u hu v hv => by rw [hL]; exact h₂ u hu v hv i j) x hx y hy

lemma image_small {Z : Type*} [MetricSpace Z] {n : ℕ} [NeZero n] {U : Set Z} {f : Z → Y n}
    (h₁ : ∀ x ∈ U, ∀ y ∈ U, ∀ i, f x i - f y i ≤ 2 * dist x y)
    (h₂ : ∀ x ∈ U, ∀ y ∈ U, ∀ i j, (f x i - f y i) - (f x j - f y j) ≤ 2 * dist x y)
    (T : Set Z) (hT : ediam T ≤ 1) : volume (f '' (T ∩ U)) ≤ penalty n * (⨆ (_ : T.Nonempty), ediam T ^ (n : ℝ)) := by
  classical
  let e := ediam T
  have he : e ≠ ⊤ := (hT.trans_lt ENNReal.one_lt_top).ne
  by_cases h₀ : e = 0
  · have hsub : T.Subsingleton := ediam_eq_zero_iff.mp h₀
    have him : (f '' (T ∩ U)).Subsingleton := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact congrArg f (hsub hx.1 hy.1)
    rcases (f '' (T ∩ U)).eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h]
    · have hle : f '' (T ∩ U) ⊆ {x} := fun y hy => him hy hx
      rw [measure_mono_null hle (measure_singleton x)]
      exact zero_le
  · have hpos : 0 < e.toReal := ENNReal.toReal_pos h₀ he
    have hdist {x y : Z} (hx : x ∈ T) (hy : y ∈ T) : dist x y ≤ e.toReal := by
      apply (ENNReal.ofReal_le_iff_le_toReal he).mp
      rw [← edist_dist]
      exact edist_le_ediam_of_mem hx hy
    have hn : T.Nonempty := by
      by_contra! h
      exact h₀ (by simp [e,h])
    rw [iSup_pos hn, ENNReal.rpow_natCast]
    have H := outer_bound (f '' (T ∩ U)) (2*e.toReal) ((101/100)*e.toReal) (by positivity) (by linarith)
    have h : volume (f '' (T ∩ U)) ≤ (n+1 : ℝ≥0∞) * ENNReal.ofReal ((101/100)*e.toReal) ^ n := by
      apply H
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ i
        exact (h₁ x hx.2 y hy.2 i).trans (by linarith [hdist hx.1 hy.1])
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ i j
        exact (h₂ x hx.2 y hy.2 i j).trans (by linarith [hdist hx.1 hy.1])
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 101/100), ENNReal.ofReal_toReal he, mul_pow, ← mul_assoc] at h
    exact h

lemma lower_chart {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {n : ℕ}
    {U : Set Z} {f : Z → Y n}
    (h : ∀ T : Set Z, ediam T ≤ 1 → volume (f '' (T ∩ U)) ≤ penalty n * (⨆ (_ : T.Nonempty), ediam T ^ (n : ℝ))) :
    volume (f '' U) ≤ penalty n * Measure.hausdorffMeasure (n : ℝ) U := by
  have hp : penalty n ≠ 0 := by unfold penalty; positivity
  have hpt : penalty n ≠ ⊤ := by unfold penalty; finiteness
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hp) (Or.inl hpt)]
  rw [Measure.hausdorffMeasure_apply]
  apply le_iSup₂_of_le (1 : ℝ≥0∞) (by norm_num)
  refine le_iInf fun T => le_iInf fun hcov => le_iInf fun hdiam => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hp) (Or.inl hpt), mul_comm]
  have hh : f '' U ⊆ ⋃ i, f '' (T i ∩ U) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨i, mem_image_of_mem _ ⟨hi,hx⟩⟩
  calc
    volume (f '' U) ≤ ∑' i, volume (f '' (T i ∩ U)) := (measure_mono hh).trans (measure_iUnion_le _)
    _ ≤ ∑' i, penalty n * (⨆ (_ : (T i).Nonempty), ediam (T i) ^ (n : ℝ)) := ENNReal.tsum_le_tsum fun i => h (T i) (hdiam i)
    _ = _ := ENNReal.tsum_mul_left

lemma cube_lower (n : ℕ) [NeZero n] : (2:ℝ≥0∞)^n * ENNReal.ofReal (138/100 : ℝ)^n ≤
    penalty n * Measure.hausdorffMeasure (n:ℝ) (ball (center n) 1) := by
  let B := ball (center n) 1
  let μ : Measure (HX n) := Measure.hausdorffMeasure (n:ℝ)
  have hv : volume (univ.pi fun _ : Fin n => Ioo (-(138/100 : ℝ)) 0) = ENNReal.ofReal (138/100 : ℝ)^n := by
    rw [Real.volume_pi_Ioo]
    simp
  have hlower (s : Fin n → Bool) : volume (chart s '' (orth s ∩ B)) ≤ penalty n * μ (orth s ∩ B) := by
    apply lower_chart
    apply image_small
    · intro x _ y _ i
      exact one_coord_dist x y (i,s i)
    · intro x _ y _ i j
      exact (le_abs_self _).trans (log_dist x y (i,s i) (j,s j))
  calc
    _ = ∑' s : Fin n → Bool, volume (univ.pi fun _ : Fin n => Ioo (-(138/100 : ℝ)) 0) := by
      simp [hv, tsum_fintype, nsmul_eq_mul]
    _ ≤ ∑' s, penalty n * μ (orth s ∩ B) := ENNReal.tsum_le_tsum fun s => (measure_mono (chart_surj s)).trans (hlower s)
    _ = penalty n * μ (⋃ s, orth s ∩ B) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion (fun _ _ h => (orth_pairwise n h).mono inter_subset_left inter_subset_left)
        (fun s => (orth_measurable s).inter measurableSet_ball)]
    _ ≤ _ := mul_le_mul_right (measure_mono (iUnion_subset fun _ => inter_subset_right)) _

lemma hausCover {Z : Type*} [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {S : Set Z} {d : ℝ} {C : ℝ≥0∞}
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∃ (ι : Type) (_ : Countable ι) (T : ι → Set Z),
      S ⊆ ⋃ i, T i ∧ (∀ i, ediam (T i) ≤ δ) ∧ (∑' i, ediam (T i)^d) ≤ C) :
    Measure.hausdorffMeasure d S ≤ C := by
  classical
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun δ hδ => ?_
  obtain ⟨ι, hι, T, hT, hdiam, hsum⟩ := h δ hδ
  let e : ι ↪ ℕ := ⟨_, Classical.choose_spec (exists_injective_nat ι)⟩
  let U : ℕ → Set Z := Function.extend e T (fun _ => ∅)
  have he : ∀ i, U (e i) = T i := e.injective.extend_apply _ _
  have he' (j) (hj : j ∉ range e) : U j = ∅ := Function.extend_apply' _ _ _ hj
  have hSU : S ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hT hx)
    exact mem_iUnion.mpr ⟨e i, he i ▸ hi⟩
  have hU : ∀ j, ediam (U j) ≤ δ := by
    intro j
    by_cases hj : j ∈ range e
    · obtain ⟨i,rfl⟩ := hj
      simpa only [he] using hdiam i
    · simp [he' j hj]
  apply iInf_le_of_le U
  apply iInf_le_of_le hSU
  apply iInf_le_of_le hU
  let f (j : ℕ) := ⨆ (_ : (U j).Nonempty), ediam (U j)^d
  change ∑' j, f j ≤ C
  have hf : Function.support f ⊆ range e := by
    intro j hj
    by_contra! h
    exact hj (by simp [f, he' j h])
  rw [← tsum_subtype_eq_of_support_subset hf, ← (Equiv.ofInjective e e.injective).tsum_eq]
  exact (ENNReal.tsum_le_tsum fun i => by simp only [f, Equiv.ofInjective_apply, he]; exact iSup_le fun _ => le_rfl).trans hsum

lemma hypbound (n : ℕ) : hyperbolicUnitBallVolume n ≤
    euclideanUnitBallVolume n * ENNReal.ofReal ((n : ℝ) * (6/5 : ℝ)^(n-1)) := by
  have h : Real.sinh 1 ≤ (6/5 : ℝ) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_one_lt_d9, Real.exp_neg_one_gt_d9]
  unfold hyperbolicUnitBallVolume
  gcongr
  have hh : Continuous (fun x : ℝ => Real.sinh x ^ (n-1)) := Real.continuous_sinh.pow _
  have hc : Continuous (fun _ : ℝ => (6/5 : ℝ)^(n-1)) := continuous_const
  calc
    (∫ x in (0:ℝ)..1, Real.sinh x ^ (n-1)) ≤ ∫ x in (0:ℝ)..1, (6/5 : ℝ)^(n-1) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hh.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      intro x hx
      apply pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hx.1)
      exact (Real.sinh_le_sinh.mpr hx.2).trans h
    _ = _ := by simp

lemma ediamCB {Z : Type*} [PseudoMetricSpace Z] (x : Z) (s : ℝ) :
    ediam (closedBall x s) ≤ ENNReal.ofReal (2*s) := by
  apply ediam_le_of_forall_dist_le
  intro y hy z hz
  calc
    dist y z ≤ dist y x + dist z x := dist_triangle_right _ _ _
    _ ≤ 2*s := by linarith [mem_closedBall.mp hy, mem_closedBall.mp hz]

lemma euRaw (n : ℕ) : Measure.hausdorffMeasure (n : ℝ) (ball (0 : E n) 1) ≤ (2 : ℝ≥0∞)^n := by
  let μ : Measure (E n) := Measure.hausdorffMeasure (n : ℝ)
  let B : Set (E n) := ball 0 1
  let C := (2 : ℝ≥0∞)^n
  change μ B ≤ C
  by_contra! hlt
  have hC : C ≠ ⊤ := by finiteness
  have hfin : μ B ≠ ⊤ := (measure_ball_lt_top : μ (ball (0 : E n) 1) < ⊤).ne
  have hC₀ : C ≠ 0 := by positivity
  have hB₀ : μ B ≠ 0 := (zero_le.trans_lt hlt).ne'
  have hdiv : C / μ B ≠ ⊤ := ENNReal.div_ne_top hC hB₀
  have hmain : μ B ≤ C / μ B * μ B := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hd₀ : C / μ B ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hC₀,hfin⟩
    let η := (ε : ℝ≥0∞) / (C / μ B)
    have hη : η ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by positivity,hdiv⟩
    have H : μ B ≤ C / μ B * (μ B + η) := by
      apply hausCover
      intro δ hδ
      let a : ℝ := if δ = ⊤ then 1 else δ.toReal / 2
      have ha : 0 < a := by
        dsimp [a]
        split_ifs with h
        · norm_num
        · exact div_pos (ENNReal.toReal_pos hδ.ne' h) (by norm_num)
      obtain ⟨t, rad, ht, -, hh, hs, hsum⟩ := Besicovitch.exists_closedBall_covering_tsum_measure_le μ hη
        (fun _ => Ioo 0 a) B (fun _ _ z hz => ⟨min (a/2) (z/2), ⟨by positivity, by have := min_le_left (a/2) (z/2); linarith⟩, ⟨by positivity, by have := min_le_right (a/2) (z/2); linarith⟩⟩)
      refine ⟨t, ht.to_subtype, fun x => closedBall x.1 (rad x.1), by simpa [iUnion_subtype] using hs, ?_, ?_⟩
      · intro x
        rcases eq_or_ne δ ⊤ with h | h
        · simp [h]
        have hx := (hh x.1 x.2).2
        simp only [a, if_neg h] at hx
        calc
          ediam (closedBall x.1 (rad x.1)) ≤ ENNReal.ofReal (2 * rad x.1) := ediamCB _ _
          _ ≤ δ := (ENNReal.ofReal_le_iff_le_toReal h).mpr (by linarith)
      · calc
          (∑' x : t, ediam (closedBall x.1 (rad x.1)) ^ (n:ℝ)) ≤ ∑' x : t, C / μ B * μ (closedBall x.1 (rad x.1)) := by
            apply ENNReal.tsum_le_tsum
            intro x
            have hr := (hh x.1 x.2).1.le
            have hvol : μ (closedBall x.1 (rad x.1)) = ENNReal.ofReal (rad x.1 ^ n) * μ B := by
              rw [μ.addHaar_closedBall _ hr]
              simp [B]
            rw [hvol, mul_left_comm, ENNReal.div_mul_cancel hB₀ hfin, ENNReal.rpow_natCast]
            calc
              _ ≤ ENNReal.ofReal (2 * rad x.1) ^ n := pow_le_pow_left' (ediamCB _ _) _
              _ = ENNReal.ofReal (rad x.1 ^ n) * C := by
                rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), mul_pow, ENNReal.ofReal_pow hr]
                norm_num [C, mul_comm]
          _ = C / μ B * ∑' x : t, μ (closedBall x.1 (rad x.1)) := ENNReal.tsum_mul_left
          _ ≤ _ := mul_le_mul_right hsum _
    simpa only [mul_add, mul_comm (C / μ B) η, η, ENNReal.div_mul_cancel hd₀ hdiv] using H
  rw [ENNReal.div_mul_cancel hB₀ hfin] at hmain
  exact hlt.not_ge hmain

lemma normal_bound {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] (n : ℕ)
    (S : Set Z) (C : ℝ≥0∞) (H : Measure.euclideanHausdorffMeasure n S ≤ euclideanUnitBallVolume n * C) :
    Measure.hausdorffMeasure (n:ℝ) S ≤ (2:ℝ≥0∞)^n * C := by
  unfold euclideanUnitBallVolume at H
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n] at H
  let c : ℝ≥0∞ := (volume : Measure (E n)).addHaarScalarFactor (Measure.hausdorffMeasure (n:ℝ))
  have hc₀ : c ≠ 0 := by
    simp only [c, ne_eq, ENNReal.coe_eq_zero]
    exact Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
  have hct : c ≠ ⊤ := ENNReal.coe_ne_top
  change c * Measure.hausdorffMeasure (n:ℝ) S ≤
    (c * Measure.hausdorffMeasure (n:ℝ) (ball (0:E n) 1)) * C at H
  rw [mul_assoc] at H
  have hc := mul_le_mul_right H c⁻¹
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc₀ hct, one_mul, one_mul] at hc
  exact hc.trans (mul_le_mul_left (euRaw n) C)

lemma numerical : penalty 100 * ((2:ℝ≥0∞)^100 * ENNReal.ofReal ((100:ℝ) * (6/5:ℝ)^99)) <
    (2:ℝ≥0∞)^100 * ENNReal.ofReal (138/100 : ℝ)^100 := by
  unfold penalty
  have h₂ : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have h₁ : ((100:ℕ):ℝ≥0∞)+1 = ENNReal.ofReal 101 := by norm_num
  rw [h₁, h₂]
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 101/100), ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 138/100),
    ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2
  norm_num

lemma cube_mem_volumes (n : ℕ) : Measure.euclideanHausdorffMeasure n (ball (center n) 1) ∈ hilbertUnitBallVolumes n := by
  exact ⟨cube n, cube_compact n, cube_convex n, raw (center n), cubeMetric n, metric_agrees, rfl⟩
end OMA.Cube

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157915.main) := by
  open OMA.Cube OMA.S_mo_157915 in
  intro h
  have hc := le_sSup (cube_mem_volumes 100)
  rw [(h 100 (by norm_num)).2] at hc
  have hraw := normal_bound 100 _ _ (hc.trans (hypbound 100))
  have hlo := cube_lower 100
  have hu : penalty 100 * Measure.hausdorffMeasure (100:ℝ) (ball (center 100) 1) ≤ _ := mul_le_mul_right hraw _
  exact numerical.not_ge (hlo.trans hu)
