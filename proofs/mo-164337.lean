import OMAStatements.S_mo_164337

open scoped BigOperators
open Set Filter Topology
open OMA.S_mo_164337

namespace OMA.Aux164337

abbrev E (n : ℕ) := Fin n → ℝ
abbrev L (n : ℕ) := Module.Dual ℝ (E n)
variable {n p : ℕ}

noncomputable def form (D : Matrix (Fin n) (Fin p) ℝ) (i : Fin p) : L n :=
  (LinearMap.proj i).comp D.transpose.mulVecLin

noncomputable def g (f : Fin p → L n) (x : E n) : ℝ := ∑ i, |f i x|
def ball (f : Fin p → L n) : Set (E n) := {x | g f x ≤ 1}

lemma norm_form (D : Matrix (Fin n) (Fin p) ℝ) (x : E n) :
    oneNorm (D.transpose.mulVec x) = g (form D) x := by
  rw [oneNorm, PiLp.norm_eq_of_L1]
  change (∑ i, ‖D.transpose.mulVec x i‖) = _
  simp only [Real.norm_eq_abs]
  rfl

lemma poly_form (D : Matrix (Fin n) (Fin p) ℝ) : unitPolytope D = ball (form D) := by
  ext x
  change oneNorm (D.transpose.mulVec x) ≤ 1 ↔ _
  rw [norm_form]
  rfl

lemma g_nonneg (f : Fin p → L n) (x : E n) : 0 ≤ g f x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp] lemma g_zero (f : Fin p → L n) : g f 0 = 0 := by simp [g]
@[simp] lemma g_neg (f : Fin p → L n) (x : E n) : g f (-x) = g f x := by simp [g]

lemma g_smul (f : Fin p → L n) (a : ℝ) (x : E n) : g f (a • x) = |a| * g f x := by
  simp [g, abs_mul, Finset.mul_sum]

lemma g_cont (f : Fin p → L n) : Continuous (g f) := by
  unfold g
  exact continuous_finsetSum _ fun i _ => (f i).continuous_of_finiteDimensional.abs

lemma rank_iff (D : Matrix (Fin n) (Fin p) ℝ) : D.rank = n ↔ Function.Injective D.transpose.mulVec := by
  rw [← Matrix.rank_transpose]
  change Module.finrank ℝ ↥D.transpose.mulVecLin.range = n ↔ Function.Injective D.transpose.mulVecLin
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have h := D.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

lemma separating (D : Matrix (Fin n) (Fin p) ℝ) (hD : D.rank = n) :
    ∀ x : E n, x ≠ 0 → 0 < g (form D) x := by
  intro x hx
  apply lt_of_le_of_ne (g_nonneg _ _)
  intro he
  apply hx
  apply (rank_iff D).mp hD
  ext i
  have h := Finset.single_le_sum (f := fun i => |form D i x|)
    (fun j _ => abs_nonneg (form D j x)) (Finset.mem_univ i)
  change |form D i x| ≤ g (form D) x at h
  rw [← he, abs_le, neg_zero] at h
  have H := le_antisymm h.2 h.1
  simpa only [form, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply, Matrix.mulVec_zero, Pi.zero_apply] using H

lemma exists_nonzero_form (D : Matrix (Fin n) (Fin p) ℝ) (hD : D.rank = n) (hn : 0 < n) :
    ∃ i, form D i ≠ 0 := by
  classical
  by_contra! h
  let x : E n := fun _ => 1
  have hx : x ≠ 0 := by intro he; have H := congrFun he ⟨0, hn⟩; norm_num [x] at H
  have H := separating D hD x hx
  simp [g, h] at H

noncomputable def sgn (s : Finset (Fin p)) (i : Fin p) : ℝ := if i ∈ s then 1 else -1
noncomputable def support (f : Fin p → L n) (s : Finset (Fin p)) : L n := ∑ i, sgn s i • f i

lemma support_apply (f : Fin p → L n) (s : Finset (Fin p)) (x : E n) :
    support f s x = ∑ i, sgn s i * f i x := by simp [support]

def goodAt (f : Fin p → L n) (s : Finset (Fin p)) (x : E n) : Prop :=
  ∀ i, (i ∈ s ↔ 0 < f i x) ∧ (f i x = 0 → f i = 0)
def Good (f : Fin p → L n) (s : Finset (Fin p)) : Prop := ∃ x, goodAt f s x

lemma term_le (s : Finset (Fin p)) (i : Fin p) (a : ℝ) : sgn s i * a ≤ |a| := by
  by_cases h : i ∈ s
  · simpa [sgn, h] using le_abs_self a
  · simpa [sgn, h] using neg_le_abs a

lemma term_eq (s : Finset (Fin p)) (i : Fin p) (a : ℝ)
    (h : 0 < a → i ∈ s) (h' : a < 0 → i ∉ s) : sgn s i * a = |a| := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [sgn, h' ha, abs_of_neg ha]
  · simp
  · simp [sgn, h ha, abs_of_pos ha]

lemma support_le (f : Fin p → L n) (s : Finset (Fin p)) (x : E n) : support f s x ≤ g f x := by
  rw [support_apply, g]
  exact Finset.sum_le_sum fun i _ => term_le s i _

lemma support_eq (f : Fin p → L n) (s : Finset (Fin p)) (x : E n) (h : goodAt f s x) :
    support f s x = g f x := by
  rw [support_apply, g]
  exact Finset.sum_congr rfl fun i _ => term_eq s i _ (h i).1.mpr
    (fun hi hm => hi.not_gt ((h i).1.mp hm))

lemma goodAt_smul {f : Fin p → L n} {s : Finset (Fin p)} {x : E n}
    (h : goodAt f s x) {a : ℝ} (ha : 0 < a) : goodAt f s (a • x) := by
  intro i
  simpa [map_smul, smul_eq_mul, ha.ne', mul_pos_iff_of_pos_left ha] using h i

lemma goodAt_eventually {f : Fin p → L n} {s : Finset (Fin p)} {x : E n}
    (h : goodAt f s x) : ∀ᶠ z in 𝓝 x, goodAt f s z := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases hi : f i = 0
  · have hs : i ∉ s := by simpa [hi] using (h i).1
    filter_upwards [] with z using by simp [hi, hs]
  have hc : Continuous (f i) := (f i).continuous_of_finiteDimensional
  rcases lt_or_gt_of_ne (show f i x ≠ 0 from (h i).2.mt hi) with hneg | hpos
  · have hh : ∀ᶠ z in 𝓝 x, f i z < 0 := hc.continuousAt.eventually (Iio_mem_nhds hneg)
    have hs : i ∉ s := fun hs => hneg.not_gt ((h i).1.mp hs)
    filter_upwards [hh] with z hz using by simp [hs, hz.not_gt, hz.ne]
  · have hh : ∀ᶠ z in 𝓝 x, 0 < f i z := hc.continuousAt.eventually (Ioi_mem_nhds hpos)
    filter_upwards [hh] with z hz using by simp [(h i).1.mpr hpos, hz, hz.ne']

lemma eventually_line {x : E n} (v : E n) {P : E n → Prop} (h : ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), P (x + t • v) := by
  have hc : Continuous fun t : ℝ => x + t • v := continuous_const.add (continuous_id.smul continuous_const)
  have ht := hc.continuousAt (x := (0 : ℝ))
  rw [ContinuousAt, show x + (0 : ℝ) • v = x by simp] at ht
  exact (ht.eventually h).filter_mono nhdsWithin_le_nhds

lemma exists_line {x : E n} (v : E n) {P : E n → Prop} (h : ∀ᶠ z in 𝓝 x, P z) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P (x + t • v) := by
  have ha : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hb : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  exact (ha.and (hb.and (eventually_line v h))).exists

lemma exists_support_eq (f : Fin p → L n) (x : E n) :
    ∃ s, Good f s ∧ support f s x = g f x := by
  classical
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : {i // f i ≠ 0} => (f i).ker) (fun i => by simpa using i.2)
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i, (f i (x + t • v) = 0 → f i = 0) ∧
      (0 < f i x → 0 < f i (x + t • v)) ∧ (f i x < 0 → f i (x + t • v) < 0) := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (f i) := (f i).continuous_of_finiteDimensional
    rcases lt_trichotomy (f i x) 0 with hneg | hz | hpos
    · filter_upwards [eventually_line v (hc.continuousAt.eventually (Iio_mem_nhds hneg))] with t ht
      exact ⟨fun h => (ht.ne h).elim, fun h => (hneg.not_gt h).elim, fun _ => ht⟩
    · filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin] with t ht
      simp only [hz, lt_self_iff_false, false_implies, and_true, map_add, map_smul, smul_eq_mul, zero_add]
      intro hz'
      by_contra hi
      exact hv ⟨i, hi⟩ (LinearMap.mem_ker.mpr ((mul_eq_zero.mp hz').resolve_left ht.ne'))
    · filter_upwards [eventually_line v (hc.continuousAt.eventually (Ioi_mem_nhds hpos))] with t ht
      exact ⟨fun h => (ht.ne' h).elim, fun _ => ht, fun h => (hpos.not_gt h).elim⟩
  obtain ⟨t, ht⟩ := he.exists
  let s := Finset.univ.filter fun i => 0 < f i (x + t • v)
  refine ⟨s, ⟨x + t • v, fun i => ⟨by simp [s], (ht i).1⟩⟩, ?_⟩
  rw [support_apply, g]
  apply Finset.sum_congr rfl
  intro i _
  exact term_eq s i _ (fun hi => by simpa [s] using (ht i).2.1 hi)
    (fun hi => by simpa [s] using ((ht i).2.2 hi).not_gt)

lemma hyper_mem (l : L n) (x y : E n) : y ∈ AffineSubspace.mk' x l.ker ↔ l y = l x := by
  rw [AffineSubspace.mem_mk']
  change l (y - x) = 0 ↔ _
  rw [map_sub, sub_eq_zero]

lemma hyper_finrank {l : L n} (h : l ≠ 0) (x : E n) :
    Module.finrank ℝ ↥(AffineSubspace.mk' x l.ker).direction = n - 1 := by
  have hh := Module.Dual.finrank_ker_add_one_of_ne_zero h
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hh
  rw [AffineSubspace.direction_mk']
  omega

lemma affine_eq_of_le {A B : AffineSubspace ℝ (E n)} (h : A ≤ B) (hx : (A : Set (E n)).Nonempty)
    (hd : Module.finrank ℝ ↥A.direction = Module.finrank ℝ ↥B.direction) : A = B := by
  obtain ⟨x, hx⟩ := hx
  have hdir := Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le h) hd.ge
  rw [← AffineSubspace.mk'_eq hx, ← AffineSubspace.mk'_eq (h hx), hdir]

lemma span_face_le {F : Set (E n)} {l : L n} {x : E n} (h : ∀ y ∈ F, l y = l x) :
    affineSpan ℝ F ≤ AffineSubspace.mk' x l.ker :=
  affineSpan_le.mpr fun y hy => (hyper_mem l x y).2 (h y hy)

lemma norm_goodAt {f : Fin p → L n} (hf : ∀ x : E n, x ≠ 0 → 0 < g f x)
    {i : Fin p} (hi : f i ≠ 0) {s : Finset (Fin p)} (hs : Good f s) :
    ∃ x, goodAt f s x ∧ g f x = 1 ∧ support f s x = 1 := by
  obtain ⟨x, hx⟩ := hs
  have hx0 : x ≠ 0 := by rintro rfl; exact hi ((hx i).2 (map_zero _))
  have hpos := hf x hx0
  let y := (g f x)⁻¹ • x
  have hy := goodAt_smul hx (inv_pos.mpr hpos)
  have hy' : g f y = 1 := by rw [g_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  exact ⟨y, hy, hy', (support_eq f s y hy).trans hy'⟩

def face (f : Fin p → L n) (s : Finset (Fin p)) : Set (E n) := {x | x ∈ ball f ∧ support f s x = 1}

lemma face_span {f : Fin p → L n} {s : Finset (Fin p)} {x : E n}
    (hx : goodAt f s x) (hx' : support f s x = 1) :
    affineSpan ℝ (face f s) = AffineSubspace.mk' x (support f s).ker := by
  have hxf : x ∈ face f s := ⟨by change g f x ≤ 1; rw [← support_eq f s x hx, hx'], hx'⟩
  have hxa := subset_affineSpan ℝ (face f s) hxf
  apply le_antisymm (span_face_le fun y hy => hy.2.trans hx'.symm)
  rw [← AffineSubspace.mk'_eq hxa, AffineSubspace.mk'_le_mk'_iff]
  intro v hv
  obtain ⟨t, ht, -, ht'⟩ := exists_line v (goodAt_eventually hx)
  have hl : support f s (x + t • v) = 1 := by
    rw [map_add, map_smul, LinearMap.mem_ker.mp hv, smul_zero, add_zero, hx']
  have hmem : x + t • v ∈ face f s := ⟨by change g f (x + t • v) ≤ 1; rw [← support_eq f s _ ht', hl], hl⟩
  have hd := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hmem) hxa
  change x + t • v - x ∈ _ at hd
  rw [add_sub_cancel_left] at hd
  simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using (affineSpan ℝ (face f s)).direction.smul_mem t⁻¹ hd

lemma good_facet {f : Fin p → L n} (hf : ∀ x : E n, x ≠ 0 → 0 < g f x)
    {i : Fin p} (hi : f i ≠ 0) {s : Finset (Fin p)} (hs : Good f s) : face f s ∈ facets (ball f) := by
  obtain ⟨x, hx, hg, hl⟩ := norm_goodAt hf hi hs
  have hne : support f s ≠ 0 := by intro h; rw [h] at hl; simp at hl
  refine ⟨⟨x, hg.le, hl⟩, ?_, support f s, 1, hne, fun z hz => (support_le f s z).trans hz, rfl⟩
  rw [face_span hx hl, hyper_finrank hne]

lemma ball_convex (f : Fin p → L n) : Convex ℝ (ball f) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨s, -, hs⟩ := exists_support_eq f (a • x + b • y)
  change g f (a • x + b • y) ≤ 1
  rw [← hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hab]
  exact add_le_add (mul_le_of_le_one_right ha ((support_le f s x).trans hx))
    (mul_le_of_le_one_right hb ((support_le f s y).trans hy))

lemma surface (f : Fin p → L n) (l : L n) (c : ℝ) (hl : l ≠ 0)
    (hb : ∀ x ∈ ball f, l x ≤ c) {x : E n} (hx : x ∈ ball f) (he : l x = c) : g f x = 1 := by
  apply le_antisymm hx
  by_contra! h
  have hsur := LinearMap.range_eq_top.mp (Module.Dual.range_eq_top_of_ne_zero hl)
  obtain ⟨v, hv⟩ := hsur 1
  have hn : ∀ᶠ z in 𝓝 x, g f z < 1 := (g_cont f).continuousAt.eventually (Iio_mem_nhds h)
  obtain ⟨t, ht, -, htx⟩ := exists_line v hn
  have h' := hb _ htx.le
  rw [map_add, map_smul, he, hv, smul_eq_mul, mul_one] at h'
  linarith

lemma regular_convex (f : Fin p → L n) (F : Set (E n)) (hF : Convex ℝ F) (hne : F.Nonempty)
    (h : ∀ i, f i ≠ 0 → ∃ x ∈ F, f i x ≠ 0) :
    ∃ x ∈ F, ∀ i, f i x = 0 → f i = 0 := by
  classical
  suffices hh : ∀ S : Finset (Fin p), ∃ x ∈ F, ∀ i ∈ S, f i x = 0 → f i = 0 by
    obtain ⟨x, hx, hh⟩ := hh Finset.univ
    exact ⟨x, hx, fun i => hh i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x, hx, hS⟩ := ih
    by_cases hz : f i x = 0 ∧ f i ≠ 0
    · obtain ⟨y, hy, hyv⟩ := h i hz.2
      have he : ∀ᶠ z in 𝓝 x, ∀ j ∈ S, f j z = 0 → f j = 0 := by
        apply Filter.eventually_all.mpr
        intro j
        by_cases hj : j ∈ S ∧ f j ≠ 0
        · have hc : Continuous (f j) := (f j).continuous_of_finiteDimensional
          have ha : ∀ᶠ z in 𝓝 x, f j z ≠ 0 := hc.continuousAt.eventually
            (IsOpen.mem_nhds isOpen_compl_singleton ((hS j hj.1).mt hj.2))
          filter_upwards [ha] with z hz using fun _ h0 => (hz h0).elim
        · filter_upwards [] with z using fun hj' _ => not_ne_iff.mp (fun h' => hj ⟨hj', h'⟩)
      obtain ⟨t, ht, ht', hz'⟩ := exists_line (y - x) he
      refine ⟨x + t • (y - x), ?_, ?_⟩
      · rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
        exact hF hx hy (sub_nonneg.mpr ht'.le) ht.le (by ring)
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [map_add, map_smul, map_sub, hz.1, sub_zero, zero_add, smul_eq_mul]
          exact fun h0 => (mul_ne_zero ht.ne' hyv h0).elim
        · exact hz' j hj
    · exact ⟨x, hx, fun j hj => (Finset.mem_insert.mp hj).elim
        (fun e => e ▸ fun h0 => not_ne_iff.mp fun hn => hz ⟨h0, hn⟩) (hS j)⟩

lemma local_unique {f : Fin p → L n} {s : Finset (Fin p)} {x : E n} (hx : goodAt f s x)
    (l : L n) (hle : ∀ z, l z ≤ g f z) (he : l x = g f x) : l = support f s := by
  have h0 := (support_eq f s x hx).trans he.symm
  have hh : ∀ v, l v ≤ support f s v := by
    intro v
    obtain ⟨t, ht, -, hv⟩ := exists_line v (goodAt_eventually hx)
    have h := (hle _).trans_eq (support_eq f s _ hv).symm
    simp only [map_add, map_smul, smul_eq_mul, h0] at h
    exact (mul_le_mul_iff_of_pos_left ht).mp (by linarith)
  apply LinearMap.ext
  intro v
  exact le_antisymm (hh v) (by simpa using hh (-v))

lemma facet_good {f : Fin p → L n} (hf : ∀ x : E n, x ≠ 0 → 0 < g f x)
    {F : Set (E n)} (hF : F ∈ facets (ball f)) : ∃ s, Good f s ∧ face f s = F := by
  classical
  obtain ⟨hne, hdim, l, c, hl, hb, rfl⟩ := hF
  let F : Set (E n) := {x | x ∈ ball f ∧ l x = c}
  have hgne : g f 0 ≠ 1 := by simp
  have h0 : (0 : E n) ∈ ball f := by simp [ball]
  have hc : 0 < c := by
    have h := hb 0 h0
    rw [map_zero] at h
    refine lt_of_le_of_ne h fun he => hgne ?_
    exact surface f l c hl hb h0 (by simp [← he])
  have hcv : Convex ℝ F := by
    intro x hx y hy a b ha hbn hab
    refine ⟨ball_convex f hx.1 hy.1 ha hbn hab, ?_⟩
    simp only [map_add, map_smul, hx.2, hy.2, smul_eq_mul, ← add_mul, hab, one_mul]
  have hex : ∀ i, f i ≠ 0 → ∃ x ∈ F, f i x ≠ 0 := by
    intro i hi
    by_contra! Hz
    have H := span_face_le (x := (0 : E n)) (l := f i) (fun y hy => (Hz y hy).trans (map_zero _).symm)
    have he := affine_eq_of_le H (hne.affineSpan ℝ) (hdim.trans (hyper_finrank hi 0).symm)
    have hz : (0 : E n) ∈ affineSpan ℝ F := by rw [he]; simp
    obtain ⟨x, hx⟩ := hne
    have hlt : affineSpan ℝ F ≤ AffineSubspace.mk' x l.ker :=
      span_face_le fun y (hy : y ∈ F) => hy.2.trans hx.2.symm
    have hh := AffineSubspace.mem_mk'.mp (hlt hz)
    change l (0 - x) = 0 at hh
    simp [hx.2, hc.ne'] at hh
  obtain ⟨x, hx, hreg⟩ := regular_convex f F hcv hne hex
  let s := Finset.univ.filter fun i => 0 < f i x
  have hs : goodAt f s x := fun i => ⟨by simp [s], hreg i⟩
  have hg := surface f l c hl hb hx.1 hx.2
  let k : L n := c⁻¹ • l
  have hle : ∀ z, k z ≤ g f z := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    have hp := hf z hz
    have hz' : (g f z)⁻¹ • z ∈ ball f := by
      change g f ((g f z)⁻¹ • z) ≤ 1
      rw [g_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hh := hb _ hz'
    simp only [map_smul, smul_eq_mul, inv_mul_eq_div] at hh
    change c⁻¹ * l z ≤ g f z
    rw [inv_mul_eq_div, div_le_iff₀ hc, mul_comm (g f z)]
    exact (div_le_iff₀ hp).mp hh
  have he : k x = g f x := by change c⁻¹ * l x = _; rw [hx.2, hg, inv_mul_cancel₀ hc.ne']
  have hk := local_unique hs k hle he
  refine ⟨s, ⟨x, hs⟩, ?_⟩
  ext z
  change (_ ∧ support f s z = 1) ↔ (_ ∧ l z = c)
  rw [← hk, show k z = 1 ↔ l z = c by
    change c⁻¹ * l z = 1 ↔ _
    rw [inv_mul_eq_div, div_eq_iff hc.ne', one_mul]]

lemma same_support {f : Fin p → L n} {s t : Finset (Fin p)} {x : E n}
    (hx : goodAt f s x) (ht : Good f t) (he : support f t x = g f x) : s = t := by
  classical
  have hterm : ∀ i, sgn t i * f i x = |f i x| := by
    intro i
    by_contra hh
    have hlt := Finset.sum_lt_sum (fun j _ => term_le t j (f j x))
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (term_le t i _) hh⟩
    rw [support_apply, g] at he
    exact hlt.ne he
  ext i
  obtain ⟨y, hy⟩ := ht
  by_cases hi : f i = 0
  · simp [(hx i).1, (hy i).1, hi]
  rcases lt_or_gt_of_ne (show f i x ≠ 0 from (hx i).2.mt hi) with hn | hp
  · rw [(hx i).1]
    have h : i ∉ t := by
      intro ht'
      have hh := hterm i
      simp [sgn, ht', abs_of_neg hn] at hh
      linarith
    simp [hn.not_gt, h]
  · rw [(hx i).1]
    have h : i ∈ t := by
      by_contra ht'
      have hh := hterm i
      simp [sgn, ht', abs_of_pos hp] at hh
      linarith
    simp [hp, h]

abbrev Plus (f : Fin p → L n) (i : Fin p) := {s : Finset (Fin p) // Good f s ∧ i ∈ s}
noncomputable instance (f : Fin p → L n) (i : Fin p) : Fintype (Plus f i) := Fintype.ofFinite _

noncomputable def opp (f : Fin p → L n) (s : Finset (Fin p)) : Finset (Fin p) := by
  classical exact Finset.univ.filter fun j => f j ≠ 0 ∧ j ∉ s

@[simp] lemma mem_opp (f : Fin p → L n) (s : Finset (Fin p)) (j : Fin p) :
    j ∈ opp f s ↔ f j ≠ 0 ∧ j ∉ s := by classical simp [opp]

lemma good_neg {f : Fin p → L n} {s x} (h : goodAt f s x) : goodAt f (opp f s) (-x) := by
  intro j
  simp only [mem_opp, map_neg, Left.neg_pos_iff, neg_eq_zero]
  refine ⟨?_, (h j).2⟩
  constructor
  · rintro ⟨h0, hj⟩
    exact lt_of_le_of_ne (le_of_not_gt (fun hv => hj ((h j).1.mpr hv))) ((h j).2.mt h0)
  · exact fun hj => ⟨fun he => by simp [he] at hj, fun hm => hj.not_gt ((h j).1.mp hm)⟩

lemma opp_good {f : Fin p → L n} {s} (h : Good f s) : Good f (opp f s) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨-x, good_neg hx⟩

lemma opp_opp {f : Fin p → L n} {s} (h : Good f s) : opp f (opp f s) = s := by
  obtain ⟨x, hx⟩ := h
  ext i
  by_cases hi : f i = 0 <;> simp [hi, (hx i).1]

lemma support_opp (f : Fin p → L n) (s : Finset (Fin p)) : support f (opp f s) = -support f s := by
  rw [support, support, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply LinearMap.ext
  intro x
  by_cases hj : f j = 0
  · simp [hj]
  by_cases hs : j ∈ s <;> simp [sgn, hj, hs]

lemma pair_bijective (f : Fin p → L n) {i : Fin p} (hi : f i ≠ 0) :
    ∃ h : Bool × Plus f i → {s // Good f s}, Function.Bijective h := by
  classical
  let h : Bool × Plus f i → {s // Good f s} := fun ⟨b,s⟩ =>
    if b then ⟨s, s.2.1⟩ else ⟨opp f s, opp_good s.2.1⟩
  refine ⟨h, ?_, ?_⟩
  · rintro ⟨a,s⟩ ⟨b,t⟩ he
    have he' := congrArg Subtype.val he
    cases a <;> cases b
    · change opp f s.val = opp f t.val at he'
      have hh := congrArg (opp f) he'
      rw [opp_opp s.2.1, opp_opp t.2.1] at hh
      rw [show s = t from Subtype.ext hh]
    · change opp f s.val = t.val at he'
      have hh := (mem_opp f s.val i).mp (he'.symm ▸ t.2.2)
      exact (hh.2 s.2.2).elim
    · change s.val = opp f t.val at he'
      have hh := (mem_opp f t.val i).mp (he' ▸ s.2.2)
      exact (hh.2 t.2.2).elim
    · change s.val = t.val at he'
      rw [show s = t from Subtype.ext he']
  · intro s
    by_cases hs : i ∈ s.val
    · exact ⟨(true, ⟨s, s.2, hs⟩), rfl⟩
    · refine ⟨(false, ⟨opp f s, opp_good s.2, (mem_opp f s i).mpr ⟨hi, hs⟩⟩), Subtype.ext ?_⟩
      exact opp_opp s.2

lemma facet_eq_card {f : Fin p → L n} (hf : ∀ x : E n, x ≠ 0 → 0 < g f x) {i : Fin p} (hi : f i ≠ 0) :
    (facets (ball f)).encard = ((2 * Fintype.card (Plus f i) : ℕ) : ENat) := by
  classical
  let F : {s // Good f s} → ↥(facets (ball f)) := fun s => ⟨face f s, good_facet hf hi s.2⟩
  have hF : Function.Bijective F := by
    constructor
    · intro s t h
      obtain ⟨x, hx, hg, hs⟩ := norm_goodAt hf hi s.2
      have hm : x ∈ face f s := ⟨hg.le, hs⟩
      have hh : face f s = face f t := congrArg Subtype.val h
      rw [hh] at hm
      exact Subtype.ext (same_support hx t.2 (hm.2.trans hg.symm))
    · intro F
      obtain ⟨s, hs, h⟩ := facet_good hf F.2
      exact ⟨⟨s, hs⟩, Subtype.ext h⟩
  obtain ⟨S, hS⟩ := pair_bijective f hi
  change ENat.card ↥(facets (ball f)) = _
  rw [← ENat.card_congr (Equiv.ofBijective (F ∘ S) (hF.comp hS))]
  simp [ENat.card_eq_coe_fintype_card]

noncomputable def fromForms {r : ℕ} (l : Fin r → L n) : Matrix (Fin n) (Fin r) ℝ :=
  fun j i => l i (Pi.single j 1)

lemma fromForms_spec {r : ℕ} (l : Fin r → L n) (i : Fin r) (x : E n) :
    (fromForms l).transpose.mulVec x i = l i x := by
  classical
  have he : (∑ j : Fin n, x j • Pi.single j (1 : ℝ)) = x := by
    funext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  change (∑ j, l i (Pi.single j 1) * x j) = _
  conv_rhs => rw [← he]
  simp [map_sum, mul_comm]

lemma least_repr {f : Fin p → L n} (hf : ∀ x : E n, x ≠ 0 → 0 < g f x) {i : Fin p} (hi : f i ≠ 0) (r : ℕ) :
    (∃ B : Matrix (Fin n) (Fin r) ℝ, ∀ x : E n, g f x = ‖B.transpose.mulVec x‖) ↔ Fintype.card (Plus f i) ≤ r := by
  classical
  constructor
  · rintro ⟨B, hB⟩
    have h (s : Plus f i) : ∃ j : Fin r, support f s.val = form B j ∨ support f s.val = -form B j := by
      obtain ⟨x, hx, hg, hx'⟩ := norm_goodAt hf hi s.2.1
      have hle (z : E n) (j : Fin r) : |form B j z| ≤ g f z := by
        rw [hB]
        exact norm_le_pi_norm (B.transpose.mulVec z) j
      have hE : ∃ j : Fin r, |form B j x| = 1 := by
        by_contra! hh
        have hlt : ‖B.transpose.mulVec x‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun j =>
          lt_of_le_of_ne ((hle x j).trans_eq hg) (hh j)
        rw [← hB, hg] at hlt
        exact (lt_irrefl _ hlt)
      obtain ⟨j, hj⟩ := hE
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hj with hp | hn
      · exact ⟨j, Or.inl (local_unique hx _ (fun z => (le_abs_self _).trans (hle z j)) (hp.trans hg.symm)).symm⟩
      · exact ⟨j, Or.inr (local_unique hx (-form B j) (fun z => (neg_le_abs _).trans (hle z j))
          (by simp [hn, hg])).symm⟩
    choose j hj using h
    rw [← Fintype.card_fin r]
    apply Fintype.card_le_of_injective j
    intro s t he
    have hq : support f s.val = support f t.val ∨ support f s.val = -support f t.val := by
      rcases hj s with hs | hs <;> rcases hj t with ht | ht <;> rw [hs, ht, he] <;> simp
    obtain ⟨x, hx, hg, hs⟩ := norm_goodAt hf hi s.2.1
    rcases hq with hh | hh
    · exact Subtype.ext (same_support hx t.2.1 (by rw [← hh, hs, hg]))
    · rw [← support_opp] at hh
      have ht := same_support hx (opp_good t.2.1) (by rw [← hh, hs, hg])
      exact ((mem_opp f t.val i).mp (ht ▸ s.2.2)).2 t.2.2 |>.elim
  · intro hr
    let e : Plus f i ↪ Fin r := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hr)
    let l : Fin r → L n := Function.extend e (fun s => support f s.val) 0
    refine ⟨fromForms l, fun x => ?_⟩
    have he (s : Plus f i) : l (e s) = support f s.val := e.injective.extend_apply _ _ _
    have hs (s : Finset (Fin p)) : |support f s x| ≤ g f x := by
      apply abs_le.mpr
      have hh := support_le f s (-x)
      rw [map_neg, g_neg] at hh
      exact ⟨neg_le.mp hh, support_le f s x⟩
    apply le_antisymm _ ((pi_norm_le_iff_of_nonneg (g_nonneg f x)).mpr ?_)
    · obtain ⟨s, hsg, hse⟩ := exists_support_eq f x
      have H (s : Plus f i) : |support f s.val x| ≤ ‖(fromForms l).transpose.mulVec x‖ := by
        have hh := norm_le_pi_norm ((fromForms l).transpose.mulVec x) (e s)
        rwa [fromForms_spec, he, Real.norm_eq_abs] at hh
      by_cases hsi : i ∈ s
      · exact hse.symm.le.trans ((le_abs_self _).trans (H ⟨s, hsg, hsi⟩))
      · have hh := H ⟨opp f s, opp_good hsg, (mem_opp _ _ _).mpr ⟨hi, hsi⟩⟩
        simpa [support_opp, hse, abs_of_nonneg (g_nonneg f x)] using hh
    · intro j
      rw [fromForms_spec, Real.norm_eq_abs]
      by_cases hj : j ∈ Set.range e
      · obtain ⟨s, rfl⟩ := hj
        rw [he]
        exact hs s.val
      · rw [show l j = 0 from Function.extend_apply' _ _ _ hj, LinearMap.zero_apply, abs_zero]
        exact g_nonneg f x

open Finset in
lemma bound_card_plus (f : Fin p → L n) (i : Fin p) (hn : 0 < n) :
    Fintype.card (Plus f i) ≤ ∑ k ∈ Finset.range n, Nat.choose (p - 1) k := by
  classical
  let A : Finset (Finset {j : Fin p // j ≠ i}) := Finset.univ.image (fun s : Plus f i => Finset.univ.filter fun j => j.val ∈ s.val)
  have hA : A.card = Fintype.card (Plus f i) := by
    unfold A
    rw [Finset.card_image_of_injective, Finset.card_univ]
    intro s t h
    apply Subtype.ext
    ext j
    by_cases hj : j = i
    · subst j; simp [s.2.2, t.2.2]
    · simpa using Finset.ext_iff.mp h ⟨j, hj⟩
  have hdim : ∀ t ∈ A.shatterer, t.card < n := by
    intro t ht
    have hs := Finset.mem_shatterer.mp ht
    let v : Option ↥t → L n := fun j => j.elim (f i) (fun k => f k.val.val)
    have hlin : LinearIndependent ℝ v := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc j
      by_contra hne
      let c' := if 0 ≤ c none then c else fun k => -c k
      have hc' : ∑ k, c' k • v k = 0 := by
        unfold c'
        split
        · exact hc
        · have he : (∑ k, -c k • v k) = -(∑ k, c k • v k) := by
            apply LinearMap.ext
            intro z
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, neg_mul,
              Finset.sum_neg_distrib, LinearMap.neg_apply]
          rw [he, hc, neg_zero]
      have hnone : 0 ≤ c' none := by dsimp [c']; split_ifs <;> linarith
      have hj' : c' j ≠ 0 := by dsimp [c']; split_ifs <;> simpa using hne
      let u := (t.attach.filter fun k => 0 < c' (some k)).image Subtype.val
      have hu : u ⊆ t := by intro k hk; obtain ⟨a, -, rfl⟩ := mem_image.mp hk; exact a.2
      obtain ⟨w, hw, hw'⟩ := hs hu
      obtain ⟨s, -, rfl⟩ := mem_image.mp hw
      obtain ⟨x, hx⟩ := s.2.1
      have hv₀ : 0 < v none x := (hx i).1.mp s.2.2
      have hs0 : ∀ k : ↥t, f k.val.val ≠ 0 := by
        intro k hz
        obtain ⟨w', hw1, hw2⟩ := hs.exists_inter_eq_singleton k.2
        obtain ⟨s', -, rfl⟩ := mem_image.mp hw1
        have hh : k.val ∈ (Finset.univ.filter fun j : {j : Fin p // j ≠ i} => j.val ∈ s'.val) :=
          (mem_inter.mp (show k.val ∈ _ from hw2.symm ▸ mem_singleton_self _)).2
        obtain ⟨y, hy⟩ := s'.2.1
        have hy' := (hy k.val.val).1.mp (mem_filter.mp hh).2
        simp [hz] at hy'
      have hsign : ∀ k : ↥t, 0 < c' (some k) ↔ 0 < v (some k) x := by
        intro k
        change 0 < c' (some k) ↔ 0 < f k.val.val x
        rw [← (hx k.val.val).1]
        have hr := Finset.ext_iff.mp hw' k.val
        simpa [k.2, u] using hr.symm
      have hpos : ∀ k, c' k ≠ 0 → 0 < c' k * v k x := by
        intro k hk
        cases k with
        | none => exact mul_pos (lt_of_le_of_ne hnone hk.symm) hv₀
        | some k =>
          rcases lt_or_gt_of_ne hk with hneg | hpos
          · have hfne : v (some k) x ≠ 0 := (hx _).2.mt (hs0 k)
            have hfneg := lt_of_le_of_ne (le_of_not_gt (fun h => hneg.not_gt ((hsign k).mpr h))) hfne
            exact mul_pos_of_neg_of_neg hneg hfneg
          · exact mul_pos hpos ((hsign k).mp hpos)
      have hsum := Finset.sum_pos' (s := (Finset.univ : Finset (Option ↥t))) (f := fun k => c' k * v k x)
        (fun k _ => by
          by_cases hk : c' k = 0
          · rw [hk, zero_mul]
          · exact (hpos k hk).le)
        ⟨j, mem_univ _, hpos j hj'⟩
      have hz := congrArg (fun l : L n => l x) hc'
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hz
      linarith
    have hl := hlin.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_option, Fintype.card_coe] at hl
    omega
  have hd : A.vcDim < n := Finset.sup_lt_iff hn |>.mpr hdim
  rw [← hA]
  refine (card_le_card_shatterer A).trans (card_shatterer_le_sum_vcDim.trans ?_)
  have hc : Fintype.card {j : Fin p // j ≠ i} = p - 1 := by
    simpa using Fintype.card_subtype_compl (p := fun j : Fin p => j = i)
  rw [hc]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_Iic, Finset.mem_range] at *
    omega
  · intros; positivity

noncomputable def zset (f : Fin p → L n) (x : E n) : Finset (Fin p) := by
  classical exact Finset.univ.filter fun i => f i x = 0
abbrev W (f : Fin p → L n) (s : Finset (Fin p)) := Submodule.span ℝ (f '' (s : Set (Fin p)))
abbrev K (f : Fin p → L n) (s : Finset (Fin p)) : Submodule ℝ (E n) := (W f s).dualCoannihilator

lemma mem_K (f : Fin p → L n) (s : Finset (Fin p)) (x : E n) :
    x ∈ K f s ↔ ∀ i ∈ s, f i x = 0 := by
  change x ∈ (W f s).dualCoannihilator ↔ _
  rw [Submodule.dualCoannihilator, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  simp only [Module.Dual.eval_apply]
  constructor
  · intro h i hi
    exact h (f i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro h l hl
    induction hl using Submodule.span_induction with
    | mem l hl => obtain ⟨i, hi, rfl⟩ := hl; exact h i hi
    | zero => rfl
    | add l k _ _ hl hk => simp [hl, hk]
    | smul a l _ hl => simp [hl]

lemma dimensions (f : Fin p → L n) (s : Finset (Fin p)) :
    Module.finrank ℝ ↥(W f s) + Module.finrank ℝ ↥(K f s) = n := by
  simpa using Subspace.finrank_add_finrank_dualCoannihilator_eq (W f s)

lemma midpoint_in {x v : E n} : x ∈ openSegment ℝ (x + v) (x - v) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  module

lemma vertex_forward (f : Fin p → L n) (hn : 0 < n) {x : E n} (hx : x ∈ extremePoints ℝ (ball f)) :
    g f x = 1 ∧ Module.finrank ℝ ↥(K f (zset f x)) = 1 := by
  classical
  rw [mem_extremePoints_iff_left] at hx
  have hc : Continuous fun z : E n => x + x - z := continuous_const.sub continuous_id
  have ht := hc.continuousAt (x := x)
  rw [ContinuousAt, add_sub_cancel_right] at ht
  have hg : g f x = 1 := by
    apply le_antisymm hx.1
    by_contra! hh
    let v : E n := fun _ => 1
    have hv : v ≠ 0 := by intro h; have h' := congrFun h ⟨0, hn⟩; norm_num [v] at h'
    have h : ∀ᶠ z in 𝓝 x, z ∈ ball f := ((g_cont f).continuousAt.eventually (Iio_mem_nhds hh)).mono fun z hz => hz.le
    obtain ⟨t, ht0, -, hh⟩ := exists_line v (h.and (ht.eventually h))
    have hz : x + x - (x + t • v) = x - t • v := by abel
    rw [hz] at hh
    have heq := hx.2 _ hh.1 _ hh.2 midpoint_in
    exact (smul_ne_zero ht0.ne' hv) (by simpa using heq)
  let s := Finset.univ.filter fun i => 0 < f i x
  let l := support f s
  have hloc : ∀ᶠ z in 𝓝 x, ∀ i, (0 < f i x → 0 < f i z) ∧ (f i x < 0 → f i z < 0) := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (f i) := (f i).continuous_of_finiteDimensional
    rcases lt_trichotomy (f i x) 0 with h | h | h
    · filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds h)] with z hz
      exact ⟨fun h' => (h.not_gt h').elim, fun _ => hz⟩
    · filter_upwards [] with z using by simp [h]
    · filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds h)] with z hz
      exact ⟨fun _ => hz, fun h' => (h.not_gt h').elim⟩
  have hpoint : ∀ z : E n,
      (∀ i, (0 < f i x → 0 < f i z) ∧ (f i x < 0 → f i z < 0)) →
      (∀ i, f i x = 0 → f i z = 0) → l z = g f z := by
    intro z hz hz0
    rw [show l = support f s from rfl, support_apply, g]
    apply Finset.sum_congr rfl
    intro i _
    apply term_eq
    · intro h
      change i ∈ Finset.univ.filter (fun j => 0 < f j x)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy (f i x) 0 with hh | hh | hh
      · exact ((hz i).2 hh |>.not_gt h).elim
      · simp [hz0 i hh] at h
      · exact hh
    · intro h hm
      have hh : 0 < f i x := (Finset.mem_filter.mp hm).2
      exact h.not_gt ((hz i).1 hh)
  have hl : l x = 1 := (hpoint x (fun _ => ⟨id, id⟩) (fun _ => id)).trans hg
  have hK : ∀ v ∈ K f (zset f x), l v = 0 → v = 0 := by
    intro v hv hv0
    by_contra hne
    obtain ⟨t, ht0, -, hh⟩ := exists_line v (hloc.and (ht.eventually hloc))
    have hzero : ∀ i, f i x = 0 → f i v = 0 := fun i hi => (mem_K f _ _).mp hv i (by simp [zset, hi])
    have H : ∀ a : ℝ, (∀ i, (0 < f i x → 0 < f i (x + a • v)) ∧ (f i x < 0 → f i (x + a • v) < 0)) →
        x + a • v ∈ ball f := by
      intro a ha
      change g f (x + a • v) ≤ 1
      rw [← hpoint _ ha (fun i hi => by simp [hi, hzero i hi]), map_add, map_smul, hv0, smul_zero, add_zero, hl]
    have hz : x + x - (x + t • v) = x + (-t) • v := by rw [neg_smul]; abel
    rw [hz] at hh
    have hseg : x ∈ openSegment ℝ (x + t • v) (x + (-t) • v) := by
      rw [neg_smul, ← sub_eq_add_neg]; exact midpoint_in
    have heq := hx.2 _ (H t hh.1) _ (H (-t) hh.2) hseg
    exact smul_ne_zero ht0.ne' hne (by simpa using heq)
  have hxK : x ∈ K f (zset f x) := (mem_K f _ _).mpr (fun i hi => (Finset.mem_filter.mp hi).2)
  let x' : K f (zset f x) := ⟨x, hxK⟩
  have hx' : x' ≠ 0 := by
    intro h
    have h' := congrArg Subtype.val h
    change x = 0 at h'
    simp [h'] at hg
  refine ⟨hg, (finrank_eq_one_iff_of_nonzero' x' hx').mpr ?_⟩
  intro w
  refine ⟨l w, Subtype.ext ?_⟩
  change l w • x = w.val
  have hh : w.val - l w • x = 0 := hK _ (Submodule.sub_mem _ w.2 (Submodule.smul_mem _ _ hxK)) (by simp [hl])
  exact (sub_eq_zero.mp hh).symm

lemma vertex_backward (f : Fin p → L n) {x : E n}
    (hg : g f x = 1) (hk : Module.finrank ℝ ↥(K f (zset f x)) = 1) :
    x ∈ extremePoints ℝ (ball f) := by
  classical
  rw [mem_extremePoints_iff_left]
  refine ⟨hg.le, ?_⟩
  intro y hy z hz hs
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs
  let x := a • y + b • z
  change g f x = 1 at hg
  have htri (i : Fin p) : |f i x| ≤ a * |f i y| + b * |f i z| := by
    simpa [x, abs_mul, abs_of_pos ha, abs_of_pos hb] using abs_add_le (a * f i y) (b * f i z)
  have hle : ∑ i, (a * |f i y| + b * |f i z|) ≤ 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hab]
    exact add_le_add (mul_le_of_le_one_right ha.le (show g f y ≤ 1 from hy))
      (mul_le_of_le_one_right hb.le (show g f z ≤ 1 from hz))
  have hE (i : Fin p) : |f i x| = a * |f i y| + b * |f i z| := by
    by_contra h
    have hlt := Finset.sum_lt_sum (fun j _ => htri j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (htri i) h⟩
    exact (not_lt_of_ge hg.ge) (hlt.trans_le hle)
  have hZ : ∀ i ∈ zset f x, f i y = 0 ∧ f i z = 0 := by
    intro i hi
    have hh := hE i
    rw [(Finset.mem_filter.mp hi).2, abs_zero] at hh
    have hy' := abs_nonneg (f i y)
    have hz' := abs_nonneg (f i z)
    constructor <;> apply abs_eq_zero.mp <;> nlinarith
  have hxK : x ∈ K f (zset f x) := (mem_K f _ _).mpr fun i hi => (Finset.mem_filter.mp hi).2
  let x' : K f (zset f x) := ⟨x, hxK⟩
  have hx' : x' ≠ 0 := by
    intro h
    have hh := congrArg Subtype.val h
    change x = 0 at hh
    simp [hh] at hg
  have hh := (finrank_eq_one_iff_of_nonzero' x' hx').mp hk
  obtain ⟨c, hc⟩ := hh ⟨y, (mem_K f _ _).mpr fun i hi => (hZ i hi).1⟩
  obtain ⟨d, hd⟩ := hh ⟨z, (mem_K f _ _).mpr fun i hi => (hZ i hi).2⟩
  have hce : c • x = y := congrArg Subtype.val hc
  have hde : d • x = z := congrArg Subtype.val hd
  change g f y ≤ 1 at hy
  change g f z ≤ 1 at hz
  rw [← hce, g_smul, hg, mul_one, abs_le] at hy
  rw [← hde, g_smul, hg, mul_one, abs_le] at hz
  have he : (a * c + b * d) • x = (1 : ℝ) • x := by
    rw [add_smul, ← smul_smul, ← smul_smul, hce, hde, one_smul]
  have h1 : a * c + b * d = 1 := (smul_left_injective ℝ (show x ≠ 0 from fun h => hx' (Subtype.ext h))) he
  have hc1 : c = 1 := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hz.2)]
  simpa [hc1] using hce.symm

lemma small_spanning (f : Fin p → L n) (s : Finset (Fin p)) :
    ∃ t ⊆ s, t.card = Module.finrank ℝ ↥(W f s) ∧ W f t = W f s := by
  classical
  obtain ⟨v, hv, he, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (f '' (s : Set (Fin p)))
  choose u hus hue using hv
  let t := Finset.univ.image u
  have hu : Function.Injective u := by
    intro a b hab
    exact hi.injective ((hue a).symm.trans ((congrArg f hab).trans (hue b)))
  refine ⟨t, ?_, by simp [t, Finset.card_image_of_injective _ hu], ?_⟩
  · intro j hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hj
    exact hus a
  change Submodule.span ℝ (f '' ↑t) = Submodule.span ℝ (f '' ↑s)
  rw [← he]
  congr 1
  ext l
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨a, (hue a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨u a, Finset.mem_image_of_mem _ (Finset.mem_univ a), hue a⟩

lemma line_pair (f : Fin p → L n) (S : Submodule ℝ (E n)) (hs : Module.finrank ℝ ↥S = 1)
    (hf : ∀ x : E n, x ≠ 0 → 0 < g f x) :
    ∃ x : E n, x ∈ S ∧ g f x = 1 ∧ ∀ y : E n, y ∈ S → g f y = 1 → y = x ∨ y = -x := by
  have hex : ∃ v ∈ S, v ≠ 0 := by
    by_contra! hh
    have hS : S = ⊥ := bot_unique fun v hv => by simpa using hh v hv
    subst S
    simp at hs
  obtain ⟨v, hv, hv0⟩ := hex
  have hp := hf v hv0
  let x := (g f v)⁻¹ • v
  have hx : x ∈ S := S.smul_mem _ hv
  have hg : g f x = 1 := by rw [g_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hx0 : (⟨x, hx⟩ : S) ≠ 0 := by
    intro h
    have h' : x = 0 := congrArg Subtype.val h
    simp [h'] at hg
  refine ⟨x, hx, hg, ?_⟩
  intro y hy hy'
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hx0).mp hs ⟨y, hy⟩
  have hh : a • x = y := congrArg Subtype.val ha
  rw [← hh, g_smul, hg, mul_one, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hy'
  rcases hy' with h | h <;> simp [← hh, h]

abbrev Sizes (n p : ℕ) := ↥((Finset.univ : Finset (Fin p)).powersetCard (n - 1))
abbrev Lines (f : Fin p → L n) := {t : Sizes n p // Module.finrank ℝ ↥(K f t.val) = 1}
noncomputable instance (f : Fin p → L n) : Fintype (Lines f) := Fintype.ofFinite _

lemma upper_vertices (f : Fin p → L n) (hf : ∀ x : E n, x ≠ 0 → 0 < g f x) (hn : 0 < n) :
    (extremePoints ℝ (ball f)).encard ≤ ((2 * p.choose (n - 1) : ℕ) : ENat) := by
  classical
  choose x hx hg hpair using fun t : Lines f => line_pair f (K f t.val.val) t.2 hf
  let F : Lines f × Bool → E n := fun b => if b.2 then x b.1 else -x b.1
  have h : extremePoints ℝ (ball f) ⊆ Set.range F := by
    intro y hy
    obtain ⟨hyg, hyK⟩ := vertex_forward f hn hy
    obtain ⟨t, ht, hcard, hW⟩ := small_spanning f (zset f y)
    have hK : K f t = K f (zset f y) := congrArg Submodule.dualCoannihilator hW
    have hh := dimensions f (zset f y)
    let t' : Lines f := ⟨⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩⟩, hK.symm ▸ hyK⟩
    have hy' : y ∈ K f (zset f y) := (mem_K f _ _).mpr (fun i hi => (Finset.mem_filter.mp hi).2)
    rcases hpair t' y (hK.symm ▸ hy') hyg with he | he
    · exact ⟨(t', true), he.symm⟩
    · exact ⟨(t', false), he.symm⟩
  have hcard : Fintype.card (Lines f) ≤ p.choose (n - 1) := by
    simpa using Fintype.card_le_of_injective (f := fun t : Lines f => t.val) Subtype.val_injective
  calc
    _ ≤ (Set.range F).encard := Set.encard_le_encard h
    _ ≤ ENat.card (Lines f × Bool) := by
      rw [← Set.image_univ]
      exact (Set.encard_image_le F Set.univ).trans_eq (Set.encard_univ _)
    _ ≤ _ := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool, mul_comm]
      exact_mod_cast Nat.mul_le_mul_left 2 hcard

lemma dim_W (f : Fin p → L n) (s : Finset (Fin p)) (hI : LinearIndependent ℝ (fun i : ↥s => f i.val)) :
    Module.finrank ℝ ↥(W f s) = s.card := by
  have he : Set.range (fun i : ↥s => f i.val) = f '' (s : Set (Fin p)) := by ext l; simp
  change Module.finrank ℝ ↥(Submodule.span ℝ (f '' (s : Set (Fin p)))) = s.card
  rw [← he, finrank_span_eq_card hI, Fintype.card_coe]

lemma lower_vertices (f : Fin p → L n) (hf : ∀ x : E n, x ≠ 0 → 0 < g f x) (hn : 0 < n)
    (hI : ∀ s : Finset (Fin p), s.card ≤ n → LinearIndependent ℝ (fun i : ↥s => f i.val)) :
    ((2 * p.choose (n - 1) : ℕ) : ENat) ≤ (extremePoints ℝ (ball f)).encard := by
  classical
  have hd (s : Finset (Fin p)) (hs : s.card ≤ n) : Module.finrank ℝ ↥(W f s) = s.card := dim_W f s (hI s hs)
  have hd' (s : Sizes n p) : Module.finrank ℝ ↥(K f s.val) = 1 := by
    have h := (Finset.mem_powersetCard.mp s.2).2
    have hh := dimensions f s.val
    rw [hd _ (by omega), h] at hh
    omega
  choose x hx hg hpair using fun s : Sizes n p => line_pair f (K f s.val) (hd' s) hf
  have hzset (s : Sizes n p) : zset f (x s) = s.val := by
    apply Finset.Subset.antisymm _ (fun i hi => by
      have hh := (mem_K f _ _).mp (hx s) i hi
      simp [zset, hh])
    intro i hi
    by_contra hne
    let t := insert i s.val
    have hc : t.card = n := by
      change (insert i s.val).card = _
      rw [Finset.card_insert_of_notMem hne, (Finset.mem_powersetCard.mp s.2).2]
      omega
    have hh := dimensions f t
    rw [hd _ hc.le, hc] at hh
    have ht : K f t = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hv : x s ∈ K f t := (mem_K f _ _).mpr (fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (Finset.mem_filter.mp hi).2
      · exact (mem_K f _ _).mp (hx s) j hj)
    have hv0 : x s = 0 := by simpa [ht] using hv
    have hgs := hg s
    simp [hv0] at hgs
  have hgneg (s : Sizes n p) : g f (-x s) = 1 := by simpa using hg s
  have hzneg (s : Sizes n p) : zset f (-x s) = s.val := by simpa [zset] using hzset s
  have hv (a : Sizes n p × Bool) : (if a.2 then x a.1 else -x a.1) ∈ extremePoints ℝ (ball f) := by
    split
    · exact vertex_backward f (hg _) (by rw [hzset]; exact hd' _)
    · exact vertex_backward f (hgneg _) (by rw [hzneg]; exact hd' _)
  let F : Sizes n p × Bool → ↥(extremePoints ℝ (ball f)) := fun a => ⟨_, hv a⟩
  have hF : Function.Injective F := by
    rintro ⟨s,a⟩ ⟨t,b⟩ he
    have he' := congrArg Subtype.val he
    change (if a then x s else -x s) = (if b then x t else -x t) at he'
    have hh := congrArg (zset f) he'
    have heq : s = t := Subtype.ext (by cases a <;> cases b <;> simpa [hzset, hzneg] using hh)
    subst t
    have hne : x s ≠ -x s := by
      intro h
      have hz : x s = 0 := by
        funext i
        have this : x s i = -(x s i) := congrFun h i
        change x s i = 0
        linarith
      have hgs := hg s
      simp [hz] at hgs
    cases a <;> cases b <;> simp [hne, Ne.symm hne] at he' ⊢
  have hh := ENat.card_le_card_of_injective hF
  simpa [ENat.card_eq_coe_fintype_card (α := Sizes n p × Bool), mul_comm] using hh

open Polynomial

noncomputable def model (n p : ℕ) : Matrix (Fin n) (Fin p) ℝ := fun j i => (i.val : ℝ) ^ j.val

lemma eval_model (q : Polynomial ℝ) (hq : q ∈ degreeLT ℝ n) (i : Fin p) :
    form (model n p) i (degreeLTEquiv ℝ n ⟨q, hq⟩) = q.eval (i.val : ℝ) := by
  rw [Polynomial.eval_eq_sum_degreeLTEquiv hq]
  change ∑ j : Fin n, (i.val : ℝ) ^ j.val * (degreeLTEquiv ℝ n ⟨q, hq⟩) j = _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

noncomputable def qprod (s : Finset (Fin p)) (c : ℝ) : Polynomial ℝ := ∏ i ∈ s, (X - C ((i.val : ℝ) + c))

lemma qprod_degree (s : Finset (Fin p)) (c : ℝ) (hs : s.card < n) : qprod s c ∈ degreeLT ℝ n := by
  apply Polynomial.mem_degreeLT.mpr
  apply lt_of_le_of_lt Polynomial.degree_le_natDegree
  have h := Polynomial.natDegree_prod_le (s := s) (f := fun i => X - C ((i.val : ℝ) + c))
  have hh : (qprod s c).natDegree ≤ s.card := by
    simpa only [qprod, Polynomial.natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using h
  exact_mod_cast hh.trans_lt hs

lemma qprod_eval (s : Finset (Fin p)) (c : ℝ) (i : Fin p) :
    (qprod s c).eval (i.val : ℝ) = ∏ j ∈ s, ((i.val : ℝ) - (j.val + c)) := by
  rw [qprod, Polynomial.eval_prod]
  simp only [eval_sub, eval_X, eval_C]

lemma qprod_zero (s : Finset (Fin p)) (i : Fin p) : (qprod s 0).eval (i.val : ℝ) = 0 ↔ i ∈ s := by
  rw [qprod_eval, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    have h' : i.val = j.val := by exact_mod_cast (sub_eq_zero.mp (by simpa using h : (i.val : ℝ) - j.val = 0))
    rwa [Fin.ext h']
  · exact fun h => ⟨i, h, by simp⟩

lemma model_indep (s : Finset (Fin p)) (hs : s.card ≤ n) :
    LinearIndependent ℝ (fun i : ↥s => form (model n p) i.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let t := s.erase i.val
  have hlt : t.card < n := (Finset.card_erase_lt_of_mem i.2).trans_le hs
  let q := qprod t 0
  let x := degreeLTEquiv ℝ n ⟨q, qprod_degree t 0 hlt⟩
  have hx (j : Fin p) : form (model n p) j x = 0 ↔ j ∈ t := by rw [eval_model, qprod_zero]
  have hi : form (model n p) i.val x ≠ 0 := by simp [hx, t]
  have hv := congrArg (fun l : L n => l x) ha
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at hv
  rw [Finset.sum_eq_single i] at hv
  · exact (mul_eq_zero.mp hv).resolve_right hi
  · intro j _ hj
    have hji : j.val ≠ i.val := fun h => hj (Subtype.ext h)
    simp [(hx j.val).mpr (Finset.mem_erase.mpr ⟨hji, j.2⟩)]
  · simp

lemma model_rank (hp : n ≤ p) : (model n p).rank = n := by
  classical
  let t : Finset (Fin p) := Finset.univ.map (Fin.castLEEmb hp)
  have ht : t.card = n := by simp [t]
  have h := dimensions (form (model n p)) t
  rw [dim_W _ _ (model_indep t ht.le), ht] at h
  have hK : K (form (model n p)) t = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  apply (rank_iff _).mpr
  intro x y hxy
  have H : x - y ∈ K (form (model n p)) t := (mem_K _ _ _).mpr fun i _ => by
    rw [map_sub, sub_eq_zero]
    exact congrFun hxy i
  rw [hK] at H
  apply sub_eq_zero.mp
  simpa using H

lemma model_factor_left (i j : Fin p) (h : i.val ≤ j.val) : (i.val : ℝ) - (j.val + 1/2) < 0 := by
  have h' : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
  linarith

lemma model_factor_right (i j : Fin p) (h : j.val < i.val) : 0 < (i.val : ℝ) - (j.val + 1/2) := by
  have h' : ((j.val + 1 : ℕ) : ℝ) ≤ i.val := by exact_mod_cast h
  push_cast at h'
  linarith

lemma qprod_half_ne (s : Finset (Fin p)) (i : Fin p) : (qprod s (1/2)).eval (i.val : ℝ) ≠ 0 := by
  rw [qprod_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rcases le_or_gt i.val j.val with h | h
  · exact (model_factor_left i j h).ne
  · exact (model_factor_right i j h).ne'

lemma qprod_flip (s : Finset (Fin p)) (i i' : Fin p) (h : i'.val = i.val + 1) :
    (qprod s (1/2)).eval (i.val : ℝ) * (qprod s (1/2)).eval (i'.val : ℝ) < 0 ↔ i ∈ s := by
  rw [qprod_eval, qprod_eval, ← Finset.prod_mul_distrib]
  let a := fun j : Fin p => ((i.val : ℝ) - (j.val + 1/2)) * ((i'.val : ℝ) - (j.val + 1/2))
  change (∏ j ∈ s, a j) < 0 ↔ _
  have ha (j : Fin p) (hj : j ≠ i) : 0 < a j := by
    have hji : j.val ≠ i.val := fun h => hj (Fin.ext h)
    rcases lt_or_gt_of_ne hji with hj' | hj'
    · exact mul_pos (model_factor_right i j hj') (model_factor_right i' j (by omega))
    · exact mul_pos_of_neg_of_neg (model_factor_left i j hj'.le) (model_factor_left i' j (by omega))
  by_cases hi : i ∈ s
  · rw [← Finset.insert_erase hi, Finset.prod_insert (Finset.notMem_erase _ _)]
    exact iff_of_true (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (model_factor_left i i le_rfl)
      (model_factor_right i' i (by omega))) (Finset.prod_pos fun j hj => ha j (Finset.mem_erase.mp hj).1))
      (Finset.mem_insert_self _ _)
  · exact iff_of_false ((Finset.prod_pos (fun j hj => ha j (fun h => hi (h ▸ hj)))).not_gt) hi

lemma card_small {α : Type} [DecidableEq α] (T : Finset α) (n : ℕ) :
    (T.powerset.filter fun s => s.card < n).card = ∑ k ∈ Finset.range n, T.card.choose k := by
  classical
  let A := (Finset.range n).biUnion fun k => T.powersetCard k
  have he : (T.powerset.filter fun s => s.card < n) = A := by
    ext s
    simp [A, Finset.mem_powersetCard, and_comm]
  rw [he, Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun s hs ht => hab ?_
    exact (Finset.mem_powersetCard.mp hs).2.symm.trans (Finset.mem_powersetCard.mp ht).2

lemma mul_neg_iff_sign (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : a * b < 0 ↔ ¬ (0 < a ↔ 0 < b) := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · simp [ha.not_gt, hb.not_gt, (mul_pos_of_neg_of_neg ha hb).not_gt]
  · simp [ha.not_gt, hb, mul_neg_of_neg_of_pos ha hb]
  · simp [ha, hb.not_gt, mul_neg_of_pos_of_neg ha hb]
  · simp [ha, hb, (mul_pos ha hb).not_gt]

lemma model_plus (i₀ : Fin p) :
    (∑ k ∈ Finset.range n, (p - 1).choose k) ≤ Fintype.card (Plus (form (model n p)) i₀) := by
  classical
  let last : Fin p := ⟨p - 1, by have := i₀.isLt; omega⟩
  let T := (Finset.univ : Finset (Fin p)).erase last
  let A := T.powerset.filter fun s => s.card < n
  have hc : A.card = ∑ k ∈ Finset.range n, (p - 1).choose k := by
    rw [show A.card = ∑ k ∈ Finset.range n, T.card.choose k from card_small T n]
    simp [T]
  have h (s : ↥A) : ∃ x : E n, (∀ i, form (model n p) i x ≠ 0) ∧ 0 < form (model n p) i₀ x ∧
      ∀ i i' : Fin p, i'.val = i.val + 1 → (form (model n p) i x * form (model n p) i' x < 0 ↔ i ∈ s.val) := by
    let q := qprod s.val (1/2)
    let x := degreeLTEquiv ℝ n ⟨q, qprod_degree s.val (1/2) (Finset.mem_filter.mp s.2).2⟩
    let a : ℝ := if 0 < q.eval (i₀.val : ℝ) then 1 else -1
    refine ⟨a • x, ?_, ?_, ?_⟩
    · intro i
      rw [map_smul, smul_eq_mul, eval_model]
      exact mul_ne_zero (by dsimp [a]; split_ifs <;> norm_num) (qprod_half_ne _ _)
    · rw [map_smul, smul_eq_mul, eval_model]
      dsimp [a]
      split_ifs with h
      · simpa using h
      · have hh := lt_of_le_of_ne (le_of_not_gt h) (qprod_half_ne s.val i₀)
        simpa using hh
    · intro i i' hi
      simp only [map_smul, smul_eq_mul]
      rw [eval_model, eval_model]
      dsimp [a]
      split_ifs <;> simpa [q] using qprod_flip s.val i i' hi
  choose x hnz hpos hflip using h
  let F : ↥A → Plus (form (model n p)) i₀ := fun s =>
    ⟨Finset.univ.filter (fun i => 0 < form (model n p) i (x s)),
      ⟨x s, fun i => ⟨by simp, fun h => (hnz s i h).elim⟩⟩, by simpa using hpos s⟩
  have hF : Function.Injective F := by
    intro s t he
    apply Subtype.ext
    ext i
    by_cases hi : i = last
    · subst i
      have H (u : ↥A) : last ∉ u.val := fun hu => Finset.notMem_erase _ _
        ((Finset.mem_powerset.mp (Finset.mem_filter.mp u.2).1) hu)
      simp [H]
    have hil : i.val + 1 < p := by
      have hne : i.val ≠ p - 1 := fun h => hi (Fin.ext h)
      have := i.isLt
      omega
    let i' : Fin p := ⟨i.val + 1, hil⟩
    rw [← hflip s i i' rfl, ← hflip t i i' rfl, mul_neg_iff_sign _ _ (hnz s i) (hnz s i'),
      mul_neg_iff_sign _ _ (hnz t i) (hnz t i')]
    have H (j : Fin p) : (0 < form (model n p) j (x s) ↔ 0 < form (model n p) j (x t)) := by
      have hh := Finset.ext_iff.mp (congrArg Subtype.val he) j
      simpa [F] using hh
    rw [H i, H i']
  rw [← hc, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective F hF

end OMA.Aux164337

open OMA.Aux164337 in
theorem OMA.solution : type_of% @OMA.S_mo_164337.main := by
  intro n p hn hp
  dsimp only
  constructor
  · intro D hD
    obtain ⟨i, hi⟩ := exists_nonzero_form D hD hn
    have hf := separating D hD
    rw [poly_form, facet_eq_card hf hi]
    refine ⟨?_, upper_vertices _ hf hn, Fintype.card (Plus (form D) i), rfl, ?_⟩
    · exact_mod_cast Nat.mul_le_mul_left 2 (bound_card_plus (form D) i hn)
    · intro r
      simp only [norm_form]
      exact least_repr hf hi r
  · have hD := model_rank hp
    have hf := separating (model n p) hD
    obtain ⟨i, hi⟩ := exists_nonzero_form (model n p) hD hn
    constructor
    · refine ⟨model n p, hD, ?_⟩
      rw [poly_form, facet_eq_card hf hi, le_antisymm (bound_card_plus (form (model n p)) i hn) (model_plus i)]
    · refine ⟨model n p, hD, ?_⟩
      rw [poly_form]
      exact le_antisymm (upper_vertices _ hf hn) (lower_vertices _ hf hn model_indep)
