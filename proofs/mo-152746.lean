import OMAStatements.S_mo_152746
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set OMA.S_mo_152746
open scoped ENNReal
namespace OMA.Disk
abbrev J := Set.Icc (0 : ℝ) 1
lemma j0 : (0 : ℝ) ∈ J := by norm_num [J]
lemma j1 : (1 : ℝ) ∈ J := by norm_num [J]
lemma add_var (f : ℝ → Point) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) = eVariationOn f (Icc a c) := by
  simpa only [univ_inter] using eVariationOn.Icc_add_Icc f (s := univ) hab hbc (mem_univ b)
lemma var_le {f : ℝ → Point} {K : NNReal} (h : LipschitzOnWith K f J) :
    eVariationOn f J ≤ (K : ENNReal) := by
  simpa [Function.comp_def, J, eVariationOn_id_Icc] using h.comp_eVariationOn_le (g := id) (mapsTo_id J)

lemma vac {f : ℝ → Point} (hc : ContinuousOn f J) (hf : BoundedVariationOn f J) :
    ContinuousOn (variationOnFromTo f J 0) J := by
  let A := fun x : ℝ => eVariationOn (fun t : ℝ => f (x*t)) J
  let B := fun x : ℝ => eVariationOn (fun t : ℝ => f (x+(1-x)*t)) J
  have lowerA (x : ℝ) (hx : x ∈ J) (r : ENNReal) (hr : r < A x) : ∀ᶠ y in nhdsWithin x J, r < A y := by
    apply eVariationOn.lowerSemicontinuous_aux _ hr
    intro t ht
    have hm : MapsTo (fun y : ℝ => y*t) J J := fun y hy => ⟨mul_nonneg hy.1 ht.1, (mul_le_mul_of_nonneg_right hy.2 ht.1).trans (by simpa using ht.2)⟩
    exact ((hc.comp (continuous_id.mul continuous_const).continuousOn hm) x hx)
  have lowerB (x : ℝ) (hx : x ∈ J) (r : ENNReal) (hr : r < B x) : ∀ᶠ y in nhdsWithin x J, r < B y := by
    apply eVariationOn.lowerSemicontinuous_aux _ hr
    intro t ht
    have hm : MapsTo (fun y : ℝ => y+(1-y)*t) J J := by
      intro y hy
      exact ⟨by linarith [hy.1, mul_nonneg (sub_nonneg.mpr hy.2) ht.1], by linarith [mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hy.2)]⟩
    exact ((hc.comp (continuous_id.add ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn hm) x hx)
  have ae (x : ℝ) (hx : x ∈ J) : A x = eVariationOn f (Icc 0 x) := by
    change eVariationOn (f ∘ (fun t : ℝ => x*t)) J = _
    have hm : Monotone (fun t : ℝ => x*t) := fun _ _ hab => mul_le_mul_of_nonneg_left hab hx.1
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ (hm.monotoneOn J)]
    congr 1
    have C : Continuous (fun t : ℝ => x*t) := continuous_const.mul continuous_id
    simpa using C.continuousOn.image_Icc_of_monotoneOn zero_le_one (hm.monotoneOn J)
  have be (x : ℝ) (hx : x ∈ J) : B x = eVariationOn f (Icc x 1) := by
    have hm : Monotone (fun t : ℝ => x+(1-x)*t) := fun _ _ h =>
      add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx.2)) _
    change eVariationOn (f ∘ (fun t : ℝ => x+(1-x)*t)) J = _
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ (hm.monotoneOn J)]
    congr 1
    have C : Continuous (fun t : ℝ => x+(1-x)*t) := continuous_const.add (continuous_const.mul continuous_id)
    simpa using C.continuousOn.image_Icc_of_monotoneOn zero_le_one (hm.monotoneOn J)
  have sumAB (x : ℝ) (hx : x ∈ J) : A x + B x = eVariationOn f J := by
    rw [ae x hx, be x hx, add_var f hx.1 hx.2]
  have vat (x : ℝ) (hx : x ∈ J) : variationOnFromTo f J 0 x = (A x).toReal := by
    rw [ae x hx, variationOnFromTo.eq_of_le _ _ hx.1, inter_eq_right.mpr (Icc_subset_Icc le_rfl hx.2)]
  have afin (x : ℝ) (hx : x ∈ J) : A x ≠ ⊤ := by
    intro h
    exact hf (by simpa [h] using (sumAB x hx).symm)
  have bfin (x : ℝ) (hx : x ∈ J) : B x ≠ ⊤ := by
    intro h
    exact hf (by simpa [h] using (sumAB x hx).symm)
  have sumR (x : ℝ) (hx : x ∈ J) : (A x).toReal + (B x).toReal = (eVariationOn f J).toReal := by
    rw [← ENNReal.toReal_add (afin x hx) (bfin x hx), sumAB x hx]
  have lowR (C : ℝ → ENNReal) (hfin : ∀ y ∈ J, C y ≠ ⊤)
      (hlow : ∀ x ∈ J, ∀ r, r < C x → ∀ᶠ y in nhdsWithin x J, r < C y)
      (x : ℝ) (hx : x ∈ J) (r : ℝ) (hr : r < (C x).toReal) : ∀ᶠ y in nhdsWithin x J, r < (C y).toReal := by
    by_cases hn : 0 ≤ r
    · have hr' : ENNReal.ofReal r < C x := by
        rw [← ENNReal.ofReal_toReal (hfin x hx), ENNReal.ofReal_lt_ofReal_iff_of_nonneg hn]
        exact hr
      filter_upwards [hlow x hx _ hr', self_mem_nhdsWithin] with y hy hyJ
      simpa [ENNReal.toReal_ofReal hn] using (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hfin y hyJ)).2 hy
    · exact Filter.Eventually.of_forall fun y => lt_of_lt_of_le (lt_of_not_ge hn) ENNReal.toReal_nonneg
  intro x hx
  apply tendsto_order.2
  constructor
  · intro r hr
    rw [vat x hx] at hr
    filter_upwards [lowR A afin lowerA x hx r hr, self_mem_nhdsWithin] with y hy hyJ
    rwa [vat y hyJ]
  · intro r hr
    rw [vat x hx] at hr
    let T := (eVariationOn f J).toReal
    have ht : T - r < (B x).toReal := by linarith [sumR x hx]
    filter_upwards [lowR B bfin lowerB x hx (T-r) ht, self_mem_nhdsWithin] with y hy hyJ
    rw [vat y hyJ]
    linarith [sumR y hyJ]

lemma arcLip {g : ℝ → Point} {L : ℝ} (h : HasUnitSpeedOn g (Icc 0 L)) :
    LipschitzOnWith 1 g (Icc 0 L) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have aux : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, u ≤ v → dist (g u) (g v) ≤ v - u := by
    intro u hu v hv huv
    have H := eVariationOn.edist_le g (s := Icc 0 L ∩ Icc u v) ⟨hu, le_rfl, huv⟩ ⟨hv, huv, le_rfl⟩
    rw [h hu hv] at H
    simpa [edist_dist, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr huv)] using H
  rcases le_total x y with hxy | hyx
  · simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] using aux x hx y hy hxy
  · simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx), dist_comm (g y) (g x)] using aux y hy x hx hyx

lemma reparam {a b : Point} {p : ℝ → Point} (hp : AllowedPath a b p) (R : NNReal)
    (hR : pathLength p ≤ (R : ENNReal)) :
    ∃ f : ℝ → Point, (∀ t, Free (f t) ∧ f t ∈ Metric.closedBall a R) ∧ f 0 = a ∧ f 1 = b ∧
      LipschitzOnWith R f J ∧ eVariationOn f J ≤ pathLength p := by
  obtain ⟨hc,h0,h1,hfree⟩ := hp
  let L := (pathLength p).toReal
  let V := variationOnFromTo p J 0
  let g := naturalParameterization p J 0
  let φ := fun t : ℝ => t * L
  let f := g ∘ φ
  have hfin' : pathLength p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hR
  have hfin : BoundedVariationOn p J := hfin'
  have hm : MonotoneOn V J := variationOnFromTo.monotoneOn hfin.locallyBoundedVariationOn j0
  have hz : V 0 = 0 := variationOnFromTo.self ..
  have ho : V 1 = L := by simp [V, L, pathLength, variationOnFromTo.eq_of_le, zero_le_one, interval, J]
  have hi : V '' J = Icc 0 L := by
    rw [← hz, ← ho]
    exact (vac hc hfin).image_Icc_of_monotoneOn zero_le_one hm
  have he (x : ℝ) (hx : x ∈ J) : g (V x) = p x :=
    edist_eq_zero.mp (edist_naturalParameterization_eq_zero hfin.locallyBoundedVariationOn j0 hx)
  have hunit : HasUnitSpeedOn g (Icc 0 L) := by
    rw [← hi]
    exact has_unit_speed_naturalParameterization p hfin.locallyBoundedVariationOn j0
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hLR : L ≤ (R : ℝ) := by simpa [L] using ENNReal.toReal_mono ENNReal.coe_ne_top hR
  have g0 : g 0 = a := by simpa only [hz, h0] using he 0 j0
  have gL : g L = b := by simpa only [ho, h1] using he 1 j1
  have hφ : MapsTo φ J (Icc 0 L) := fun t ht => ⟨mul_nonneg ht.1 hL, by simpa using mul_le_mul_of_nonneg_right ht.2 hL⟩
  have hLip : LipschitzOnWith 1 g (Icc 0 L) := arcLip hunit
  let r := fun t : ℝ => ((Set.projIcc 0 1 zero_le_one t : J) : ℝ)
  have rJ (t : ℝ) : r t ∈ J := (Set.projIcc 0 1 zero_le_one t).2
  have rEq {t : ℝ} (ht : t ∈ J) : r t = t := by
    change (Set.projIcc 0 1 zero_le_one t : ℝ) = t
    simp [Set.projIcc, max_eq_right ht.1, min_eq_right ht.2]
  have f0 : f 0 = a := by simpa [f,φ] using g0
  have f1 : f 1 = b := by simpa [f,φ] using gL
  refine ⟨f ∘ r, ?_, by simpa only [Function.comp_apply,rEq j0] using f0,
    by simpa only [Function.comp_apply,rEq j1] using f1, ?_, ?_⟩
  · intro t
    have H : φ (r t) ∈ Icc 0 L := hφ (rJ t)
    obtain ⟨u, hu, heq⟩ : φ (r t) ∈ V '' J := hi.symm ▸ H
    refine ⟨?_, ?_⟩
    · change Free (g (φ (r t)))
      rw [← heq, he u hu]
      exact hfree u hu
    · change dist (g (φ (r t))) a ≤ (R:ℝ)
      rw [←g0]
      have HH := hLip.dist_le_mul (φ (r t)) H 0 (show (0:ℝ) ∈ Icc 0 L from ⟨le_rfl,hL⟩)
      exact (by simpa [Real.dist_eq, abs_of_nonneg H.1] using HH : dist (g (φ (r t))) (g 0) ≤ φ (r t)).trans (H.2.trans hLR)
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [Function.comp_apply,rEq hx,rEq hy]
    have HH := hLip.dist_le_mul (φ x) (hφ hx) (φ y) (hφ hy)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, φ] at HH
    rw [← sub_mul,abs_mul,abs_of_nonneg hL] at HH
    exact HH.trans (by simpa [Real.dist_eq,mul_comm] using mul_le_mul_of_nonneg_left hLR (abs_nonneg (x-y)))
  · calc
      _ = eVariationOn f J := by
        apply eVariationOn.eq_of_eqOn
        intro t ht
        simp [rEq ht]
      _ = eVariationOn g (φ '' J) := eVariationOn.comp_eq_of_monotoneOn _ _ (fun a _ b _ h => mul_le_mul_of_nonneg_right h hL)
      _ ≤ eVariationOn g (Icc 0 L) := eVariationOn.mono _ (image_subset_iff.mpr hφ)
      _ = pathLength p := by
        have H := hunit (show (0:ℝ) ∈ Icc 0 L from ⟨le_rfl,hL⟩) (show L ∈ Icc 0 L from ⟨hL,le_rfl⟩)
        change eVariationOn g (Icc 0 L ∩ Icc 0 L) = ENNReal.ofReal ((↑(1:NNReal):ℝ)*(L-0)) at H
        simpa only [inter_self, NNReal.coe_one, sub_zero, one_mul, L, ENNReal.ofReal_toReal hfin'] using H

lemma low : LowerSemicontinuous (fun f : ℝ → Point => eVariationOn f J) := by
  intro f y hy
  exact eVariationOn.lowerSemicontinuous_aux (fun x _ => (continuous_apply x).continuousAt) hy
lemma free_closed : IsClosed {x | Free x} := by
  have h : {x | Free x} = ⋂ i : ℤ, ⋂ j : ℤ, {x | 1 ≤ dist x (center i j)} := by ext; simp [Free]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
lemma shortest {a b : Point} (R : NNReal) {q : ℝ → Point} (hq : AllowedPath a b q) (hqR : pathLength q ≤ (R : ENNReal)) :
    ∃ p, Shortest a b p := by
  let S := {f : ℝ → Point | (∀ t, Free (f t) ∧ f t ∈ Metric.closedBall a R) ∧ f 0 = a ∧ f 1 = b ∧ LipschitzOnWith R f J}
  have hS : IsCompact S := by
    have hc : IsCompact {f : ℝ → Point | ∀ t, Free (f t) ∧ f t ∈ Metric.closedBall a R} :=
      isCompact_pi_infinite (fun _ => (isCompact_closedBall a (R : ℝ)).inter_left free_closed)
    have h0 : IsClosed {f : ℝ → Point | f 0 = a} := isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed {f : ℝ → Point | f 1 = b} := isClosed_eq (continuous_apply 1) continuous_const
    have hL : IsClosed {f : ℝ → Point | LipschitzOnWith R f J} := isClosed_setOfPred_lipschitzOnWith R J
    exact hc.inter_right (h0.inter (h1.inter hL))
  have hn : S.Nonempty := by
    obtain ⟨f, hf, h0, h1, hl, _⟩ := reparam hq R hqR
    exact ⟨f,hf,h0,h1,hl⟩
  obtain ⟨f, hf, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hn hS (low.lowerSemicontinuousOn S)
  obtain ⟨hfF, h0, h1, hL⟩ := (show _ ∧ _ ∧ _ ∧ _ from hf)
  have hlen : pathLength f ≤ (R : ENNReal) := var_le hL
  refine ⟨f, ⟨hL.continuousOn,h0,h1,fun t _ => (hfF t).1⟩, hlen.trans_lt ENNReal.coe_lt_top, ?_⟩
  intro q' hq'
  by_cases hq'' : pathLength q' ≤ (R : ENNReal)
  · obtain ⟨g, hgF, g0, g1, gL, hlen'⟩ := reparam hq' R hq''
    have hg : g ∈ S := ⟨hgF,g0,g1,gL⟩
    exact (hmin hg).trans hlen'
  · exact hlen.trans (le_of_not_ge hq'')

@[simp] lemma px (x y : ℝ) : point x y 0 = x := rfl
@[simp] lemma py (x y : ℝ) : point x y 1 = y := rfl
@[simp] lemma cx (i j : ℤ) : center i j 0 = 2*(i:ℝ)+j := rfl
@[simp] lemma cy (i j : ℤ) : center i j 1 = Real.sqrt 3*(j:ℝ) := rfl
lemma dsq (x y : Point) : dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]
noncomputable abbrev H : ℝ := Real.sqrt 3
lemma Hsq : H ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma Hlo : (1732/1000 : ℝ) < H := by nlinarith [Hsq, Real.sqrt_nonneg 3]
lemma Hhi : H < (1733/1000 : ℝ) := by nlinarith [Hsq, Real.sqrt_nonneg 3]
lemma Hpos : 0 < H := by linarith [Hlo]
noncomputable abbrev Z (x : ℝ) : Point := point x (H/2)
noncomputable abbrev A : Point := Z (1/2)
noncomputable abbrev B : Point := point (6+12/13) (-5/13)
noncomputable abbrev G : Point := point 7 0

lemma int_abs_one (n : ℤ) (h : n ≠ 0) : (1:ℝ) ≤ |(n:ℝ)| := by
  rcases lt_or_gt_of_ne h with h|h
  · have E : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith)]; linarith
  · have E : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [abs_of_nonneg (by linarith)]; linarith
lemma center_sep (i j r s : ℤ) (hne : i ≠ r ∨ j ≠ s) : 2 ≤ dist (center i j) (center r s) := by
  apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
  rw [dsq,cx,cx,cy,cy,← mul_sub,mul_pow,Hsq]
  have bound (n : ℤ) (h : n ≠ 0) : (1:ℝ) ≤ (n:ℝ)^2 := by
    rw [← sq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num) (int_abs_one n h) 2
  by_cases e : j = s
  · subst s
    have h : i ≠ r := hne.resolve_right (fun h => h rfl)
    have D := bound (i-r) (sub_ne_zero.mpr h)
    push_cast at D
    nlinarith
  · have D := bound (j-s) (sub_ne_zero.mpr e)
    push_cast at D
    by_cases ex : 2*i+j = 2*r+s
    · have E : (4:ℝ) ≤ ((j:ℝ)-s)^2 := by
        have he : j-s = 2*(r-i) := by omega
        have ne : r-i ≠ 0 := by omega
        have B := bound (r-i) ne
        rw [← Int.cast_sub, he]
        push_cast at B ⊢
        nlinarith
      nlinarith [sq_nonneg (2*(i:ℝ)+j-(2*(r:ℝ)+s))]
    · have E := bound (2*i+j-(2*r+s)) (sub_ne_zero.mpr ex)
      push_cast at E
      nlinarith
lemma free_circle (p : Point) (i j : ℤ) (hp : dist p (center i j) = 1) : Free p := by
  intro r s
  by_cases h : i ≠ r ∨ j ≠ s
  · have T := dist_triangle_left (center i j) (center r s) p
    rw [hp] at T
    linarith [center_sep i j r s h]
  · have ei : i = r := by by_contra e; exact h (Or.inl e)
    have ej : j = s := by by_contra e; exact h (Or.inr e)
    rw [← ei, ← ej, hp]

lemma join {a b c : Point} {K L : ENNReal}
    (hf : ∃ f, AllowedPath a b f ∧ pathLength f ≤ K)
    (hg : ∃ g, AllowedPath b c g ∧ pathLength g ≤ L) :
    ∃ q, AllowedPath a c q ∧ pathLength q ≤ K+L := by
  obtain ⟨f, ⟨cf,f0,f1,ff⟩,lf⟩ := hf
  obtain ⟨g, ⟨cg,g0,g1,fg⟩,lg⟩ := hg
  let q := fun t : ℝ => if t ≤ 1/2 then f (2*t) else g (2*t-1)
  let l := fun t : ℝ => 2*t
  let r := fun t : ℝ => 2*t-1
  have hl : MapsTo l (Icc 0 (1/2)) J := fun t ht => ⟨by dsimp [l]; linarith [ht.1],by dsimp [l]; linarith [ht.2]⟩
  have hr : MapsTo r (Icc (1/2) 1) J := fun t ht => ⟨by dsimp [r]; linarith [ht.1],by dsimp [r]; linarith [ht.2]⟩
  have el : EqOn q (f ∘ l) (Icc 0 (1/2)) := fun t ht => if_pos ht.2
  have er : EqOn q (g ∘ r) (Icc (1/2) 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h|h
    · subst t
      norm_num [q,r,f1,g0]
    · exact if_neg (not_le.mpr h)
  have U : Icc 0 (1/2:ℝ) ∪ Icc (1/2) 1 = J := Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  refine ⟨q, ⟨?_, by norm_num [q,f0], by norm_num [q,g1], ?_⟩, ?_⟩
  · change ContinuousOn q J
    rw [← U]
    exact ((cf.comp (by dsimp [l]; fun_prop) hl).congr el).union_of_isClosed
      ((cg.comp (by dsimp [r]; fun_prop) hr).congr er) isClosed_Icc isClosed_Icc
  · intro t ht
    have ht' : t ∈ Icc 0 (1/2:ℝ) ∪ Icc (1/2) 1 := U.symm ▸ ht
    rcases ht' with h|h
    · exact el h ▸ ff _ (hl h)
    · exact er h ▸ fg _ (hr h)
  · change eVariationOn q J ≤ _
    rw [← add_var q (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1),
        eVariationOn.eq_of_eqOn el, eVariationOn.eq_of_eqOn er]
    exact add_le_add ((eVariationOn.comp_le_of_monotoneOn _ _ (fun x _ y _ h => by dsimp [l]; linarith) hl).trans lf)
      ((eVariationOn.comp_le_of_monotoneOn _ _ (fun x _ y _ h => by dsimp [r]; linarith) hr).trans lg)

noncomputable def sweep (i j : ℤ) (a b t : ℝ) : Point :=
  point (center i j 0 + Real.cos (a+(b-a)*t)) (center i j 1 + Real.sin (a+(b-a)*t))
lemma sweepLip (i j : ℤ) (a b : ℝ) (K : NNReal) (hk : |b-a| ≤ K) : LipschitzOnWith K (sweep i j a b) J := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq]
  let u := a+(b-a)*s
  let v := a+(b-a)*t
  have E : dist (sweep i j a b s) (sweep i j a b t)^2 = (2*Real.sin ((u-v)/2))^2 := by
    rw [dsq]
    simp only [sweep,px,py]
    change (_ + Real.cos u - (_ + Real.cos v))^2 + (_ + Real.sin u - (_ + Real.sin v))^2 = _
    rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,Real.cos_sub_cos,Real.sin_sub_sin]
    nlinarith only [congrArg (fun z : ℝ => (4*Real.sin ((u-v)/2)^2)*z) (Real.sin_sq_add_cos_sq ((u+v)/2))]
  have D : dist (sweep i j a b s) (sweep i j a b t) ≤ |u-v| := by
    have L : |2*Real.sin ((u-v)/2)| ≤ |u-v| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have h : |Real.sin ((u-v)/2)| ≤ |(u-v)/2| := Real.abs_sin_le_abs
      rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
      linarith
    apply (sq_le_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [E, ← sq_abs (2*Real.sin _)]
    exact pow_le_pow_left₀ (abs_nonneg _) L 2
  apply D.trans
  rw [show u-v = (b-a)*(s-t) by dsimp [u,v]; ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
lemma sweep_path (i j : ℤ) (a b : ℝ) (K : NNReal) (hk : |b-a| ≤ K) :
    ∃ f, AllowedPath (point (center i j 0 + Real.cos a) (center i j 1 + Real.sin a))
       (point (center i j 0 + Real.cos b) (center i j 1 + Real.sin b)) f ∧ pathLength f ≤ (K:ENNReal) := by
  have L := sweepLip i j a b K hk
  refine ⟨_, ⟨L.continuousOn, by simp [sweep], by simp [sweep], ?_⟩, var_le L⟩
  intro t _
  apply free_circle _ i j
  have E : dist (sweep i j a b t) (center i j)^2 = 1 := by
    rw [dsq]
    simp only [sweep,px,py,add_sub_cancel_left,Real.cos_sq_add_sin_sq]
  nlinarith [dist_nonneg (x := sweep i j a b t) (y := center i j)]

noncomputable def ratArc (t : ℝ) : Point := point (6+(1-(t/5)^2)/(1+(t/5)^2)) (-2*(t/5)/(1+(t/5)^2))
lemma ratSq (s t : ℝ) : dist (ratArc s) (ratArc t)^2 =
    4*((s-t)/5)^2 / ((1+(s/5)^2)*(1+(t/5)^2)) := by
  rw [dsq]
  simp only [ratArc,px,py]
  have hs : 0 < 1+(s/5)^2 := by positivity
  have ht : 0 < 1+(t/5)^2 := by positivity
  field_simp
  ring
lemma ratLip : LipschitzOnWith (5/12) ratArc J := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq]
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [ratSq,mul_pow,sq_abs]
  have hd : (1:ℝ) ≤ (1+(s/5)^2)*(1+(t/5)^2) := by nlinarith [mul_nonneg (sq_nonneg (s/5)) (sq_nonneg (t/5))]
  calc
    _ ≤ 4*((s-t)/5)^2/1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hd
    _ ≤ _ := by norm_num; nlinarith [sq_nonneg (s-t)]
lemma upper_last : ∃ f, AllowedPath G B f ∧ pathLength f ≤ ((5/12:NNReal):ENNReal) := by
  refine ⟨ratArc, ⟨ratLip.continuousOn, by norm_num [ratArc,G], by norm_num [ratArc,B], ?_⟩, var_le ratLip⟩
  intro t _
  apply free_circle _ 3 0
  have E : dist (ratArc t) (center 3 0)^2 = 1 := by
    rw [dsq]
    norm_num [ratArc]
    have h : 0 < 1+(t/5)^2 := by positivity
    field_simp
    ring
  nlinarith [dist_nonneg (x := ratArc t) (y := center 3 0)]
lemma sin_two : Real.sin (2*(Real.pi/3)) = H/2 := by
  rw [show 2*(Real.pi/3) = Real.pi-Real.pi/3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
lemma cos_two : Real.cos (2*(Real.pi/3)) = -(1/2) := by
  rw [show 2*(Real.pi/3) = Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
lemma pi_bound : Real.pi/3 ≤ (22/21:ℝ) := by linarith [Real.pi_lt_d4]
lemma upper_odd (i : ℤ) : ∃ f, AllowedPath (Z (2*(i:ℝ)+1/2)) (Z (2*(i:ℝ)+3/2)) f ∧ pathLength f ≤ ((22/21:NNReal):ENNReal) := by
  have h : |-(Real.pi/3) - -(2*(Real.pi/3))| ≤ ((22/21:NNReal):ℝ) := by
    rw [show -(Real.pi/3) - -(2*(Real.pi/3)) = Real.pi/3 by ring, abs_of_nonneg (by positivity)]
    exact pi_bound
  convert sweep_path i 1 _ _ _ h using 3 <;>
    simp [Z,Real.sin_neg,Real.cos_neg,sin_two,cos_two,Real.sin_pi_div_three,Real.cos_pi_div_three] <;> ring_nf
lemma upper_even (i : ℤ) : ∃ f, AllowedPath (Z (2*(i:ℝ)-1/2)) (Z (2*(i:ℝ)+1/2)) f ∧ pathLength f ≤ ((22/21:NNReal):ENNReal) := by
  have h : |Real.pi/3 - 2*(Real.pi/3)| ≤ ((22/21:NNReal):ℝ) := by
    rw [show Real.pi/3 - 2*(Real.pi/3) = -(Real.pi/3) by ring, abs_neg, abs_of_nonneg (by positivity)]
    exact pi_bound
  simpa [Z,sin_two,cos_two,Real.sin_pi_div_three,Real.cos_pi_div_three, sub_eq_add_neg] using sweep_path i 0 _ _ _ h
lemma upper_next : ∃ f, AllowedPath (Z (13/2)) G f ∧ pathLength f ≤ ((22/21:NNReal):ENNReal) := by
  have h : |0 - Real.pi/3| ≤ ((22/21:NNReal):ℝ) := by
    rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    exact pi_bound
  convert sweep_path 3 0 (Real.pi/3) 0 _ h using 3 <;>
    norm_num [Z,G,Real.sin_pi_div_three,Real.cos_pi_div_three]
lemma upper : ∃ f, AllowedPath A B f ∧ pathLength f ≤ ((31/4:NNReal):ENNReal) := by
  have h0 : ∃ f, AllowedPath A (Z (3/2)) f ∧ pathLength f ≤ ((22/21:NNReal):ENNReal) := by
    simpa [A] using upper_odd 0
  have h1 : ∃ f, AllowedPath (Z (3/2)) (Z (5/2)) f ∧ pathLength f ≤ ((22/21:NNReal):ENNReal) := by
    convert upper_even 1 using 3 <;> norm_num [Z]
  have h2 : ∃ f, AllowedPath (Z (5/2)) (Z (7/2)) f ∧ pathLength f ≤ ((22/21:NNReal):ENNReal) := by
    convert upper_odd 1 using 3 <;> norm_num [Z]
  have h3 : ∃ f, AllowedPath (Z (7/2)) (Z (9/2)) f ∧ pathLength f ≤ ((22/21:NNReal):ENNReal) := by
    convert upper_even 2 using 3 <;> norm_num [Z]
  have h4 : ∃ f, AllowedPath (Z (9/2)) (Z (11/2)) f ∧ pathLength f ≤ ((22/21:NNReal):ENNReal) := by
    convert upper_odd 2 using 3 <;> norm_num [Z]
  have h5 : ∃ f, AllowedPath (Z (11/2)) (Z (13/2)) f ∧ pathLength f ≤ ((22/21:NNReal):ENNReal) := by
    convert upper_even 3 using 3 <;> norm_num [Z]
  obtain ⟨f,hf,hl⟩ := join h0 (join h1 (join h2 (join h3 (join h4 (join h5 (join upper_next upper_last))))))
  refine ⟨f,hf,hl.trans ?_⟩
  simp only [← ENNReal.coe_add, ENNReal.coe_le_coe]
  exact_mod_cast (show (22/21:ℝ)+(22/21+(22/21+(22/21+(22/21+(22/21+(22/21+5/12)))))) ≤ 31/4 by norm_num)

lemma alsq {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ |y|) : x^2 ≤ y^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ hx h 2
lemma dx (p q : Point) : |p 0 - q 0| ≤ dist p q := by
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs, dsq]
  exact le_add_of_nonneg_right (sq_nonneg _)
lemma parity (k j : ℤ) : (∃ i : ℤ, k = 2*i+j) ∨ (∃ i : ℤ, k+1 = 2*i+j) := by
  by_cases h : (k-j)%2 = 0
  · exact Or.inl ⟨(k-j)/2, by omega⟩
  · exact Or.inr ⟨(k+1-j)/2, by omega⟩
lemma even_center (k j : ℤ) : (∃ i : ℤ, k = 2*i+j) ∨ (∃ i : ℤ, k = 2*i+(j+1)) := by
  rcases parity k j with ⟨i,hi⟩|⟨i,hi⟩
  · exact Or.inl ⟨i,hi⟩
  · exact Or.inr ⟨i-1,by omega⟩
lemma gate (p : Point) (hp : Free p) (k : ℤ) (hx : p 0 = (k:ℝ)+1/2) :
    ∃ j : ℤ, p 1 = H*((j:ℝ)+1/2) := by
  let j := ⌊p 1 / H⌋
  have hl : H*(j:ℝ) ≤ p 1 := by
    have := (le_div_iff₀ Hpos).mp (Int.floor_le (p 1 / H))
    simpa [mul_comm, j] using this
  have hu : p 1 < H*((j:ℝ)+1) := by
    have := (div_lt_iff₀ Hpos).mp (Int.lt_floor_add_one (p 1 / H))
    simpa [mul_comm, j] using this
  have bound (r : ℤ) : (H/2)^2 ≤ (p 1-H*(r:ℝ))^2 := by
    have D (i : ℤ) (hd : p 0 - (2*(i:ℝ)+r) = 1/2 ∨ p 0 - (2*(i:ℝ)+r) = -(1/2)) :
        (H/2)^2 ≤ (p 1-H*(r:ℝ))^2 := by
      have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (hp i r) 2
      rw [dsq, cx, cy] at sq
      rcases hd with h|h <;> rw [h] at sq <;> nlinarith [Hsq]
    rcases parity k r with ⟨i, hi⟩|⟨i, hi⟩
    · have h : (k:ℝ) = 2*(i:ℝ)+r := by exact_mod_cast hi
      exact D i (Or.inl (by linarith))
    · have h : (k:ℝ)+1 = 2*(i:ℝ)+r := by exact_mod_cast hi
      exact D i (Or.inr (by linarith))
  have L := (sq_le_sq₀ (by positivity : 0 ≤ H/2) (abs_nonneg (p 1-H*(j:ℝ)))).mp (by rw [sq_abs]; exact bound j)
  have U := (sq_le_sq₀ (by positivity : 0 ≤ H/2) (abs_nonneg (p 1-H*((j+1:ℤ):ℝ)))).mp (by rw [sq_abs]; exact bound (j+1))
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at L
  push_cast at U
  rw [abs_of_nonpos (sub_nonpos.mpr hu.le)] at U
  exact ⟨j, by linarith⟩
lemma row_gate (p : Point) (hp : Free p) (hy : p 1 = 0) : ∃ j : ℤ, p 0 = 2*(j:ℝ)+1 := by
  let j := ⌊p 0 / 2⌋
  have hl : (j:ℝ) ≤ p 0/2 := Int.floor_le _
  have hu : p 0/2 < (j:ℝ)+1 := Int.lt_floor_add_one _
  have D (i : ℤ) : 1 ≤ |p 0-2*(i:ℝ)| := by
    apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
    rw [sq_abs]
    have E := dsq p (center i 0)
    norm_num [hy] at E
    rw [← E]
    exact pow_le_pow_left₀ (by norm_num) (hp i 0) 2
  have L := D j
  have U := D (j+1)
  push_cast at U
  rw [abs_of_nonneg (by linarith)] at L
  rw [abs_of_nonpos (by linarith)] at U
  exact ⟨j, by linarith⟩
lemma step_same (p m q : Point) (hm : Free m) (k j : ℤ)
    (hx : p 0 = (k:ℝ)+1/2) (hmx : m 0 = (k:ℝ)+1) (hq : q 0 = (k:ℝ)+3/2)
    (hy : p 1 = H*((j:ℝ)+1/2)) (hqy : q 1 = p 1) :
    (31/30:ℝ) ≤ dist p m + dist m q := by
  have B (i r : ℤ) (ex : m 0 = 2*(i:ℝ)+r) (ey : |p 1-H*(r:ℝ)| = H/2) : 1-H/2 ≤ |m 1-p 1| := by
    have S : 1 ≤ |m 1-H*(r:ℝ)| := by
      apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
      rw [sq_abs]
      have E := dsq m (center i r)
      simp [ex] at E
      rw [← E]
      exact pow_le_pow_left₀ (by norm_num) (hm i r) 2
    have T := abs_add_le (m 1-p 1) (p 1-H*(r:ℝ))
    rw [show m 1-p 1+(p 1-H*(r:ℝ)) = m 1-H*(r:ℝ) by ring, ey] at T
    linarith
  have L : 1-H/2 ≤ |m 1-p 1| := by
    rcases even_center (k+1) j with ⟨i,hi⟩|⟨i,hi⟩
    · have e : ((k+1:ℤ):ℝ) = 2*(i:ℝ)+j := by exact_mod_cast hi
      apply B i j (by push_cast at e; linarith)
      rw [hy, show H*((j:ℝ)+1/2)-H*(j:ℝ) = H/2 by ring, abs_of_pos (by positivity)]
    · have e : ((k+1:ℤ):ℝ) = 2*(i:ℝ)+(↑(j+1:ℤ):ℝ) := by exact_mod_cast hi
      apply B i (j+1) (by push_cast at e ⊢; linarith)
      push_cast
      rw [hy, show H*((j:ℝ)+1/2)-H*((j:ℝ)+1) = -(H/2) by ring, abs_neg, abs_of_pos (by positivity)]
  have S := alsq (show 0 ≤ 1-H/2 by linarith [Hhi]) L
  have D₁ : (31/60:ℝ) ≤ dist p m := by
    apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
    rw [dsq,hx,hmx]
    nlinarith [Hsq,Hhi]
  have D₂ : (31/60:ℝ) ≤ dist m q := by
    apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
    rw [dsq,hq,hmx,hqy]
    nlinarith [Hsq,Hhi]
  linarith
lemma step_diff (p q : Point) (k j r : ℤ)
    (hx : p 0 = (k:ℝ)+1/2) (hq : q 0 = (k:ℝ)+3/2)
    (hy : p 1 = H*((j:ℝ)+1/2)) (hqy : q 1 = H*((r:ℝ)+1/2)) (hne : q 1 ≠ p 1) :
    (2:ℝ) ≤ dist p q := by
  have e : j ≠ r := by rintro rfl; exact hne (hqy.trans hy.symm)
  have h := int_abs_one (j-r) (sub_ne_zero.mpr e)
  push_cast at h
  have H' : H ≤ |p 1-q 1| := by
    rw [hy,hqy,show H*((j:ℝ)+1/2)-H*((r:ℝ)+1/2) = H*((j:ℝ)-r) by ring,abs_mul,abs_of_pos Hpos]
    simpa using mul_le_mul_of_nonneg_left h Hpos.le
  have HH := alsq Hpos.le H'
  apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
  rw [dsq,hx,hq]
  nlinarith [Hsq]

noncomputable def W (f : ℝ → Point) (s t : ℝ) : ℝ := (eVariationOn f (Icc s t)).toReal
lemma w_add {f : ℝ → Point} (hf : BoundedVariationOn f J) {s u t : ℝ}
    (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ 1) :
    W f s u + W f u t = W f s t := by
  rw [W,W,W, ← ENNReal.toReal_add (hf.mono (Icc_subset_Icc hs (hut.trans ht)))
    (hf.mono (Icc_subset_Icc (hs.trans hsu) ht)), add_var f hsu hut]
lemma w_dist {f : ℝ → Point} (hf : BoundedVariationOn f J) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : dist (f s) (f t) ≤ W f s t :=
  BoundedVariationOn.dist_le (hf.mono (Icc_subset_Icc hs ht)) ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩
lemma crosses (f : ℝ → Point) (hf : ContinuousOn f J) (i : Fin 2) {s t z : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hl : f s i ≤ z) (hr : z ≤ f t i) :
    ∃ u ∈ Icc s t, f u i = z := by
  have h : Continuous (fun x : Point => x i) := (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  exact intermediate_value_Icc hst ((h.comp_continuousOn hf).mono (Icc_subset_Icc hs ht)) ⟨hl, hr⟩
lemma trace {f : ℝ → Point} (hp : AllowedPath A B f) (hf : BoundedVariationOn f J) (k : ℕ) (hk : k ≤ 6) :
    ∃ s ∈ J, f s 0 = (k:ℝ)+1/2 ∧
      (k:ℝ)*(31/30) + (if f s 1 = H/2 then 0 else 29/30) ≤ W f 0 s := by
  obtain ⟨hc,h0,h1,hF⟩ := hp
  induction k with
  | zero =>
    refine ⟨0,j0,by simp [h0],?_⟩
    simp [h0,W]
  | succ k ih =>
    obtain ⟨s, hs, hsx, hsl⟩ := ih (by omega)
    have hfront : (k:ℝ)+3/2 ≤ f 1 0 := by
      have h : (k:ℝ)+1 ≤ 6 := by exact_mod_cast hk
      simp [h1]; linarith
    obtain ⟨t, ht, htx⟩ := crosses f hc 0 hs.1 hs.2 le_rfl (z := (k:ℝ)+3/2) (by linarith) hfront
    have htJ : t ∈ J := ⟨hs.1.trans ht.1,ht.2⟩
    refine ⟨t, htJ, by push_cast; linarith, ?_⟩
    have htk : f t 0 = (↑((k:ℤ)+1):ℝ)+1/2 := by push_cast; linarith
    obtain ⟨j,hj⟩ := gate (f s) (hF s hs) k (by simpa using hsx)
    obtain ⟨r,hr⟩ := gate (f t) (hF t htJ) ((k:ℤ)+1) htk
    have S := w_add hf (s := 0) (u := s) (t := t) le_rfl hs.1 ht.1 ht.2
    by_cases e : f t 1 = f s 1
    · obtain ⟨u,hu,hux⟩ := crosses f hc 0 hs.1 ht.1 ht.2 (z := (k:ℝ)+1) (by linarith) (by linarith)
      have H := step_same (f s) (f u) (f t) (hF u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩) k j
        (by simpa using hsx) (by simpa using hux) (by simpa using htx) hj e
      have E := w_add hf hs.1 hu.1 hu.2 ht.2
      have D := w_dist hf hs.1 hu.1 (hu.2.trans ht.2)
      have D' := w_dist hf (hs.1.trans hu.1) hu.2 ht.2
      rw [e]
      push_cast
      linarith
    · have H := step_diff (f s) (f t) k j r (by simpa using hsx) (by simpa using htx) hj hr e
      have D := w_dist hf hs.1 ht.1 ht.2
      have Hbase : (k:ℝ)*(31/30) ≤ W f 0 s := by split at hsl <;> linarith
      push_cast
      split <;> linarith
lemma last_far (p : Point) (hx : p 0 = 13/2) (j : ℤ) (hy : p 1 = H*((j:ℝ)+1/2)) :
    (3/5:ℝ) ≤ dist p B := by
  have D : (12/25:ℝ) ≤ |p 1 - B 1| := by
    simp only [py]
    by_cases h : 0 ≤ j
    · have E : (0:ℝ) ≤ j := by exact_mod_cast h
      have P : H/2 ≤ p 1 := by rw [hy]; nlinarith [mul_nonneg Hpos.le E]
      rw [abs_of_nonneg (by linarith [Hlo])]; linarith [Hlo]
    · have E : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      have P : p 1 ≤ -(H/2) := by
        rw [hy]
        nlinarith [mul_nonneg Hpos.le (show 0 ≤ -1-(j:ℝ) by linarith)]
      rw [abs_of_nonpos (by linarith [Hlo])]; linarith [Hlo]
  have Q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12/25) D 2
  rw [sq_abs] at Q
  apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
  rw [dsq,hx,px]
  norm_num
  norm_num [py] at Q
  linarith
lemma forced {f : ℝ → Point} (hp : AllowedPath A B f) (hf : BoundedVariationOn f J)
    (hl : W f 0 1 ≤ 31/4) : ∃ u ∈ J, f u = G := by
  obtain ⟨s,hs,hsx,hsl⟩ := trace hp hf 6 (by norm_num)
  obtain ⟨hc,h0,h1,hF⟩ := hp
  norm_num at hsx hsl
  have hsy : f s 1 = H/2 := by
    by_contra e
    rw [if_neg e] at hsl
    obtain ⟨j,hj⟩ := gate (f s) (hF s hs) 6 (by norm_num; linarith)
    have sFar := last_far (f s) (by linarith) j hj
    have D := w_dist hf hs.1 hs.2 le_rfl
    rw [h1] at D
    linarith [w_add hf (s := 0) le_rfl hs.1 hs.2 le_rfl]
  have c : Continuous (fun x : Point => x 1) := (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  obtain ⟨u,hu,huy⟩ := intermediate_value_Icc' hs.2 ((c.comp_continuousOn hc).mono (Icc_subset_Icc hs.1 le_rfl))
    (show (0:ℝ) ∈ Icc (f 1 1) (f s 1) from ⟨by norm_num [h1], by rw [hsy]; positivity⟩)
  have huJ : u ∈ J := ⟨hs.1.trans hu.1,hu.2⟩
  obtain ⟨j,hj⟩ := row_gate (f u) (hF u huJ) huy
  have ex : j = 3 := by
    by_contra hn
    have d₀ := (dx (f 0) (f s)).trans (w_dist hf le_rfl hs.1 hs.2)
    have d₁ := (dx (f s) (f u)).trans (w_dist hf hs.1 hu.1 hu.2)
    have d₂ := (dx (f u) (f 1)).trans (w_dist hf huJ.1 hu.2 le_rfl)
    rw [h0,px,hsx] at d₀
    rw [hsx,hj] at d₁
    rw [hj,h1,px] at d₂
    have E := w_add hf le_rfl hs.1 hu.1 hu.2
    have F := w_add hf le_rfl huJ.1 hu.2 le_rfl
    rcases lt_or_gt_of_ne hn with H'|H'
    · have h : (j:ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
      rw [abs_of_nonneg (by linarith)] at d₁
      rw [abs_of_nonpos (by linarith)] at d₂
      norm_num at d₀
      linarith
    · have h : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
      rw [abs_of_nonpos (by linarith)] at d₁
      rw [abs_of_nonneg (by linarith)] at d₂
      norm_num at d₀
      linarith
  refine ⟨u,huJ,?_⟩
  ext i
  fin_cases i
  · norm_num [ex] at hj
    exact hj
  · exact huy
lemma projection_gt : projection A B B < projection A B G := by
  simp only [projection, px, py]
  nlinarith [Hhi]
end OMA.Disk

open OMA.Disk

theorem OMA.solution : type_of% @OMA.S_mo_152746.main := by
  obtain ⟨q,hq,hql⟩ := upper
  have hne : A ≠ B := by
    intro h
    have e := congrArg (fun x : Point => x 0) h
    norm_num [A,B,Z] at e
  refine ⟨A,B,hne,shortest (31/4) hq hql,?_⟩
  intro f hf
  have Hlen := ENNReal.toReal_mono ENNReal.coe_ne_top ((hf.2.2 q hq).trans hql)
  have Hfin : BoundedVariationOn f J := ne_of_lt hf.2.1
  change W f 0 1 ≤ (((31/4:NNReal):ENNReal).toReal) at Hlen
  norm_num at Hlen
  obtain ⟨u,hu,hfu⟩ := forced hf.1 Hfin Hlen
  have hu' : u < 1 := by
    refine lt_of_le_of_ne hu.2 ?_
    intro e
    rw [e,hf.1.2.2.1] at hfu
    have e' := congrArg (fun x : Point => x 0) hfu
    norm_num [B,G] at e'
  exact ⟨u,hu,1,j1,hu',by rw [hfu,hf.1.2.2.1]; exact projection_gt⟩