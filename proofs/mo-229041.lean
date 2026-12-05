import OMAStatements.S_mo_229041
open OMA.S_mo_229041 Set InnerProductGeometry Filter
open scoped Topology
namespace Angular
abbrev E := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev L (x y : E) : ℝ → E := AffineMap.lineMap x y
noncomputable abbrev A (x y : E) := dist x y + angle x y
noncomputable abbrev D (x y : E) := min (A x y) (‖x‖ + ‖y‖)
lemma low (x y : E) : dist x y ≤ D x y := le_min (le_add_of_nonneg_right (angle_nonneg ..)) (by simpa using dist_triangle x 0 y)
lemma self (x : E) : D x x = 0 := by
  by_cases hx : x = 0
  · simp [hx, D, A]; positivity
  · simp [D, A, angle_self hx, norm_nonneg]
lemma comm (x y : E) : D x y = D y x := by rw [D, D, A, A, dist_comm x y, angle_comm x y, add_comm ‖x‖]
lemma tri (x y z : E) : D x z ≤ D x y + D y z := by
  have h1 : ‖z‖ ≤ ‖y‖ + dist y z := by simpa using dist_triangle (0:E) y z
  have h2 : ‖x‖ ≤ dist x y + ‖y‖ := by simpa using dist_triangle x y (0:E)
  have ha := angle_le_angle_add_angle x y z
  have hd := dist_triangle x y z
  have hy := norm_nonneg y
  have hxy := angle_nonneg x y
  have hyz := angle_nonneg y z
  unfold D A
  rcases le_total (dist x y + angle x y) (‖x‖ + ‖y‖) with h|h <;> rcases le_total (dist y z + angle y z) (‖y‖ + ‖z‖) with k|k <;> simp only [min_eq_left h, min_eq_right h, min_eq_left k, min_eq_right k] <;> first | exact (min_le_left ..).trans (by linarith) | exact (min_le_right ..).trans (by linarith)
lemma cA {x : E} (hx : x ≠ 0) : ContinuousAt (fun p : E × E => A p.1 p.2) (x,x) := continuous_dist.continuousAt.add (continuousAt_angle hx hx)
lemma tend (x : E) : Tendsto (D x) (𝓝 x) (𝓝 0) := by
  have h : ∀ᶠ y in 𝓝 x, 0 ≤ D x y := Eventually.of_forall fun y => dist_nonneg.trans (low x y)
  by_cases hx : x = 0
  · subst x
    apply squeeze_zero' h (g := fun y => ‖y‖) (Eventually.of_forall fun y => by simpa using min_le_right (A 0 y) (‖(0:E)‖ + ‖y‖))
    simpa using (continuous_norm.continuousAt (x := (0:E))).tendsto
  · apply squeeze_zero' h (g := A x) (Eventually.of_forall fun y => min_le_left ..)
    have hc : ContinuousAt (fun y : E => (x,y)) x := continuousAt_const.prodMk continuousAt_id
    simpa [Function.comp_def, A, angle_self hx] using ((cA hx).comp hc).tendsto
noncomputable def M : MetricSpace E := MetricSpace.ofDistTopology D self comm tri (by
  intro s
  constructor
  · intro hs x hx
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hs x hx
    exact ⟨ε,hε,fun y hy => he (by rw [Metric.mem_ball, dist_comm]; exact (low ..).trans_lt hy)⟩
  · intro h
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨ε,hε,he⟩ := h x hx
    exact Filter.mem_of_superset ((tend x).eventually (gt_mem_nhds hε)) he) (fun x y h => dist_le_zero.mp (h ▸ low x y))
lemma med (x y : E) : M.toPseudoMetricSpace.edist x y = ENNReal.ofReal (D x y) := @edist_dist E M.toPseudoMetricSpace x y
lemma ray (v : E) (a b : ℝ) : D (a • v) (b • v) = dist (a • v) (b • v) := by
  apply le_antisymm _ (low ..)
  by_cases hv : v = 0
  · subst v; simp [D, A]
  rcases lt_trichotomy a 0 with ha|ha|ha <;> rcases lt_trichotomy b 0 with hb|hb|hb
  all_goals first | solve | apply (min_le_left ..).trans; simp [A, angle_smul_left_of_pos, angle_smul_left_of_neg, angle_smul_right_of_pos, angle_smul_right_of_neg, ha, hb, hv]
                  | apply (min_le_right ..).trans; rw [dist_eq_norm, ← sub_smul]; simp only [norm_smul, Real.norm_eq_abs]; rw [← add_mul]; gcongr <;> grind [abs_of_nonneg, abs_of_nonpos]
lemma varupper {X : Type*} (m : MetricSpace X) (f : ℝ → X) {a b : ℝ} (g : ℝ → ℝ) (hg : MonotoneOn g (Icc a b))
    (hf : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → m.dist (f s) (f t) ≤ g t - g s) (hab : a ≤ b) :
    curveLength m f a b ≤ ENNReal.ofReal (g b - g a) := by
  let _ := m
  apply iSup_le
  rintro ⟨n,u,hu,hus⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (g (u (i+1)) - g (u i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_comm, edist_dist]
      exact ENNReal.ofReal_le_ofReal (hf _ (hus _) _ (hus _) (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (g (u n) - g (u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hg (hus _) (hus _) (hu (Nat.le_succ i))))]
      exact congrArg ENNReal.ofReal (Finset.sum_range_sub (fun i => g (u i)) n)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (sub_le_sub (hg (hus _) (right_mem_Icc.mpr hab) (hus _).2) (hg (left_mem_Icc.mpr hab) (hus _) (hus _).1))
lemma varadd {X : Type*} (m : MetricSpace X) (f : ℝ → X) {a b : ℝ} (hab : a ≤ b) (C : X → X → ℝ)
    (hle : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → m.dist (f s) (f t) ≤ C (f s) (f t))
    (hadd : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → C (f a) (f s) + C (f s) (f t) = C (f a) (f t)) :
    curveLength m f a b ≤ ENNReal.ofReal (C (f a) (f b)) := by
  let _ := m
  have h0 := hadd a (left_mem_Icc.mpr hab) a (left_mem_Icc.mpr hab) le_rfl
  have h1 := varupper m f (fun t => C (f a) (f t)) (by intro s hs t ht hst; linarith [hadd s hs t ht hst, hle s hs t ht hst, dist_nonneg (x := f s) (y := f t)]) (by intro s hs t ht hst; linarith [hadd s hs t ht hst, hle s hs t ht hst]) hab
  simpa [show C (f a) (f a) = 0 by linarith] using h1
lemma chordlow {X : Type*} (m : MetricSpace X) (f : ℝ → X) {a b : ℝ} (hab : a ≤ b) : m.toPseudoMetricSpace.edist (f a) (f b) ≤ curveLength m f a b := by
  let _ := m
  exact eVariationOn.edist_le f (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
lemma btw {x y : E} {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) : Wbtw ℝ (L x y a) (L x y b) (L x y c) := (Wbtw.of_le_of_le h k).map (AffineMap.lineMap x y)
lemma aadd {x y z : E} (hx : x ≠ 0) (hz : z ≠ 0) (h : Wbtw ℝ x y z) : A x y + A y z = A x z := by
  have hd := h.dist_add_dist
  have ha := EuclideanGeometry.angle_add_of_ne_of_ne hx.symm hz.symm h
  simp only [EuclideanGeometry.angle, vsub_eq_sub, sub_zero] at ha
  unfold A; linarith
lemma chord (x y : E) {a b : ℝ} (hab : a ≤ b) (h : (∃ c, L x y c = 0) ∨ A (L x y a) (L x y b) ≤ ‖L x y a‖ + ‖L x y b‖) : curveLength M (L x y) a b = M.toPseudoMetricSpace.edist (L x y a) (L x y b) := by
  apply le_antisymm _ (chordlow M (L x y) hab)
  rw [med]
  by_cases hr : ∃ c, L x y c = 0
  · obtain ⟨c,hc⟩ := hr
    have repr (t : ℝ) : L x y t = (t-c) • (y-x) := by
      simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hc ⊢
      rw [sub_smul, sub_eq_add_neg]; exact congrArg _ (eq_neg_of_add_eq_zero_right hc)
    have hD (s t : ℝ) : D (L x y s) (L x y t) = dist (L x y s) (L x y t) := by rw [repr s,repr t,ray]
    rw [hD]; apply varadd M _ hab dist
    · intro s hs t ht hst; exact (hD s t).le
    · intro s hs t ht hst; exact (btw hs.1 hst).dist_add_dist
  · have hh := h.resolve_left hr
    rw [D, min_eq_left hh]; apply varadd M _ hab A
    · intro s hs t ht hst; change D _ _ ≤ _; exact min_le_left ..
    · intro s hs t ht hst; exact aadd (fun hc => hr ⟨a,hc⟩) (fun hc => hr ⟨t,hc⟩) (btw hs.1 hst)
lemma cL (x y : E) : Continuous (L x y) := by unfold L; fun_prop
lemma diag {P : ℝ × ℝ → Prop} {t : ℝ} (h : ∀ᶠ p in 𝓝 (t,t), P p) : ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo (t-ε) (t+ε), ∀ u ∈ Ioo (t-ε) (t+ε), P (s,u) := by
  change {p | P p} ∈ 𝓝 (t,t) at h
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε,hε,fun s hs u hu => he (show (s,u) ∈ Metric.ball (t,t) ε from ?_)⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2], by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hu.1,hu.2]⟩
lemma nearA (f : ℝ → E) (hf : Continuous f) {t : ℝ} (ht : f t ≠ 0) : ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo (t-ε) (t+ε), ∀ u ∈ Ioo (t-ε) (t+ε), A (f s) (f u) < ‖f s‖ + ‖f u‖ := by
  apply diag (P := fun p => A (f p.1) (f p.2) < ‖f p.1‖ + ‖f p.2‖)
  have hp : Continuous (fun p : ℝ × ℝ => (f p.1, f p.2)) := (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
  have hc := (cA ht).tendsto.comp (hp.continuousAt (x := (t,t))).tendsto
  have hn : Continuous (fun p : ℝ × ℝ => ‖f p.1‖ + ‖f p.2‖) := (hf.comp continuous_fst).norm.add (hf.comp continuous_snd).norm
  exact hc.eventually_lt (hn.continuousAt (x := (t,t))).tendsto (by change A (f t) (f t) < ‖f t‖ + ‖f t‖; simp [A,ht])
lemma loc (x y : E) : LocallyLengthMinimizing M (L x y) := by
  intro t
  by_cases ht : L x y t = 0
  · exact ⟨1,zero_lt_one,fun _ _ _ _ hab => chord x y hab (.inl ⟨t,ht⟩)⟩
  · obtain ⟨ε,hε,h⟩ := nearA _ (cL x y) ht
    exact ⟨ε,hε,fun s hs u hu hab => chord x y hab (.inr (h s hs u hu).le)⟩
lemma broken (x y : E) : ∃ f : ℝ → E, Continuous f ∧ f 0 = x ∧ f 1 = y ∧ curveLength M f 0 1 ≤ ENNReal.ofReal (‖x‖ + ‖y‖) := by
  let f : ℝ → E := fun t => if t ≤ 1/2 then (1-2*t) • x else (2*t-1) • y
  let g : ℝ → ℝ := fun t => min (2*t) 1 * ‖x‖ + max 0 (2*t-1) * ‖y‖
  refine ⟨f, ?_, by norm_num [f], by norm_num [f], ?_⟩
  · apply Continuous.if_le <;> try fun_prop
    intro t ht
    simp [show 1-2*t=0 by linarith, show 2*t-1=0 by linarith]
  have hle : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t → M.dist (f s) (f t) ≤ g t - g s := by
    intro s hs t ht hst
    change D (f s) (f t) ≤ _
    by_cases ht' : t ≤ 1/2
    · have hs' : s ≤ 1/2 := hst.trans ht'
      simp only [f,g,if_pos ht',if_pos hs',ray, dist_eq_norm, ← sub_smul, norm_smul, min_eq_left (show 2*t≤1 by linarith), min_eq_left (show 2*s≤1 by linarith), max_eq_left (show 2*t-1≤0 by linarith), max_eq_left (show 2*s-1≤0 by linarith), Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1-2*s)-(1-2*t) by linarith)]
      linarith
    · by_cases hs' : s ≤ 1/2
      · apply (min_le_right (A (f s) (f t)) _).trans
        simp only [f,g,if_neg ht',if_pos hs',norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1-2*s by linarith),abs_of_nonneg (show 0 ≤ 2*t-1 by linarith),min_eq_right (show 1 ≤ 2*t by linarith),min_eq_left (show 2*s≤1 by linarith),max_eq_right (show 0 ≤ 2*t-1 by linarith), max_eq_left (show 2*s-1≤0 by linarith)]
        linarith
      · simp only [f,g,if_neg ht',if_neg hs',ray, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonpos (show 2*s-1-(2*t-1) ≤ 0 by linarith), min_eq_right (show 1≤2*t by linarith),min_eq_right (show 1≤2*s by linarith), max_eq_right (show 0 ≤ 2*t-1 by linarith),max_eq_right (show 0 ≤ 2*s-1 by linarith)]
        linarith
  have hg : Monotone g := by intro s t h; dsimp [g]; gcongr
  exact (varupper M f g (hg.monotoneOn _) hle zero_le_one).trans_eq (by norm_num [g])
lemma mkLength {X : Type*} [T : TopologicalSpace X] (m : MetricSpace X)
    (ht : m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = T)
    (H : ∀ x y : X, ∃ f : ℝ → X, Continuous f ∧ f 0 = x ∧ f 1 = y ∧ curveLength m f 0 1 ≤ m.toPseudoMetricSpace.edist x y) : IsLengthMetric m := by
  subst T
  let _ := m
  intro x y
  apply le_antisymm
  · apply le_iInf; intro γ
    change edist x y ≤ eVariationOn _ _
    exact (by simpa only [Path.extend_zero,Path.extend_one] using eVariationOn.edist_le (fun t => γ.extend t) (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) (right_mem_Icc.mpr zero_le_one) : edist x y ≤ eVariationOn (fun t => γ.extend t) (Icc (0:ℝ) 1))
  · obtain ⟨f,hf,h0,h1,hf'⟩ := H x y
    let p : Path x y := ⟨⟨fun t => f t, hf.comp continuous_subtype_val⟩,h0,h1⟩
    apply (iInf_le _ p).trans
    have he : curveLength m (fun t => p.extend t) 0 1 = curveLength m f 0 1 := eVariationOn.congr (fun t ht => p.extend_apply ht)
    exact he.le.trans hf'
lemma lengthM : IsLengthMetric M := by
  apply mkLength (T := inferInstanceAs (TopologicalSpace E)) M rfl
  intro x y
  by_cases h : A x y ≤ ‖x‖ + ‖y‖
  · refine ⟨L x y,cL x y,by simp [L],by simp [L],?_⟩
    have hh := chord x y (zero_le_one : (0:ℝ) ≤ 1) (.inr (by simpa only [L,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] using h))
    simpa only [L,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] using hh.le
  · rw [med,D,min_eq_right (le_of_not_ge h)]
    exact broken x y
lemma failadd : ∃ x y : E, D x y < D x (L x y (1/2)) + D (L x y (1/2)) y := by
  let a : E := EuclideanSpace.single 0 1
  let b : E := EuclideanSpace.single 1 1
  let c := L a b (1/2)
  have hc0 : c 0 = 1/2 := by norm_num [c,L,a,b,AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  have hc1 : c 1 = 1/2 := by norm_num [c,L,a,b,AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  have hc : c ≠ 0 := by intro h; rw [h] at hc0; norm_num at hc0
  have hA : 0 < angle a c := (angle_nonneg ..).lt_of_ne' (by intro h; obtain ⟨_,k,_,hk⟩ := angle_eq_zero_iff.mp h; have hh := congrArg (fun v : E => v 1) hk; simp [a,hc1,PiLp.smul_apply] at hh)
  have hB : 0 < angle c b := by rw [angle_comm]; apply (angle_nonneg ..).lt_of_ne'; intro h; obtain ⟨_,k,_,hk⟩ := angle_eq_zero_iff.mp h; have hh := congrArg (fun v : E => v 0) hk; simp [b,hc0,PiLp.smul_apply] at hh
  let r := min (angle a c) (angle c b) / (‖a‖ + ‖b‖ + ‖c‖ + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r*(‖a‖+‖b‖+‖c‖+1) = min (angle a c) (angle c b) := by apply div_mul_cancel₀; positivity
  refine ⟨r • a, r • b, ?_⟩
  have hl : L (r • a) (r • b) (1/2) = r • c := by simp only [L,c,AffineMap.lineMap_apply_module,smul_add,smul_smul]; module
  rw [hl]
  apply lt_of_le_of_lt (min_le_right ..)
  have hnorm (v : E) : ‖r • v‖ = r*‖v‖ := by simp [norm_smul, Real.norm_eq_abs,abs_of_pos hr]
  have h' := min_le_left (angle a c) (angle c b)
  have h'' := min_le_right (angle a c) (angle c b)
  simp only [D,A,hnorm, angle_smul_smul hr.ne']
  rw [min_eq_right (by nlinarith [norm_nonneg b,dist_nonneg (x := r • a) (y := r • c)] : r * ‖a‖ + r * ‖c‖ ≤ _), min_eq_right (by nlinarith [norm_nonneg a,dist_nonneg (x := r • c) (y := r • b)] : r * ‖c‖ + r * ‖b‖ ≤ _)]
  nlinarith [mul_pos hr (norm_pos_iff.mpr hc)]
lemma viaMid {X : Type*} (m : MetricSpace X) (f : ℝ → X) (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1) :
    m.toPseudoMetricSpace.edist (f 0) (f c) + m.toPseudoMetricSpace.edist (f c) (f 1) ≤ curveLength m f 0 1 := by
  let _ := m
  have hh := eVariationOn.Icc_add_Icc (f := f) (s := univ) hc.1 hc.2 (mem_univ c)
  simp only [univ_inter] at hh
  exact (add_le_add (eVariationOn.edist_le f (left_mem_Icc.mpr hc.1) (right_mem_Icc.mpr hc.1)) (eVariationOn.edist_le f (left_mem_Icc.mpr hc.2) (right_mem_Icc.mpr hc.2))).trans hh.le
end Angular
open Angular

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229041.main) := by
  intro h
  obtain ⟨x,y,hw⟩ := failadd
  have hg := h 2 M rfl lengthM (fun u v _ => loc u v) x y
  have hm := viaMid M (L x y) (1/2) (by constructor <;> norm_num)
  simp only [L,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,← hg,med] at hm
  have hn (u v : E) : 0 ≤ D u v := dist_nonneg.trans (low u v)
  rw [← ENNReal.ofReal_add (hn ..) (hn ..), ENNReal.ofReal_le_ofReal_iff (hn ..)] at hm
  exact hw.not_ge hm