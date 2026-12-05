import OMAStatements.S_mo_82442

open Set Function Topology
open scoped Manifold ContDiff

namespace OMA.M82442
universe u

abbrev Q := ℝ × ℝ × ℝ
abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def lin : Q ≃L[ℝ] E := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun p => WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
    invFun := fun p => (p 0, p 1, p 2)
    left_inv := by intro p; rfl
    right_inv := by intro p; ext i; fin_cases i <;> rfl
    map_add' := by intro p q; ext i; fin_cases i <;> rfl
    map_smul' := by intro c p; ext i; fin_cases i <;> rfl }

inductive Surface : Type u
  | core (x t z : ℝ) (ht : t ≠ 0)
  | edge (a w v : ℝ)

noncomputable def shear (t : ℝ) := Real.sqrt |t|
noncomputable def poly (w : ℝ) := w * (w-2) * (w-5) / 4

noncomputable def put (a : ℝ) (p : Q) : Surface.{u} :=
  if ht : p.2.1 = 0 then .edge a p.1 p.2.2 else
    .core (a + p.2.1 * p.1) p.2.1 (p.2.2 + shear p.2.1 * poly p.1) ht

noncomputable def get (a : ℝ) : Surface.{u} → Q
  | .core x t z _ => ((x-a)/t, t, z - shear t * poly ((x-a)/t))
  | .edge _ w v => (w, 0, v)

def src (a : ℝ) : Set Surface.{u} := {m | match m with
  | .core .. => True
  | .edge b .. => b = a }

def label : Surface.{u} → ℝ
  | .core .. => 0
  | .edge a .. => a

lemma memSrc (m : Surface.{u}) : m ∈ src (label m) := by cases m <;> simp [src, label]

noncomputable def part (a : ℝ) : PartialEquiv Surface.{u} E where
  toFun := lin ∘ get a
  invFun := put a ∘ lin.symm
  source := src a
  target := univ
  map_source' := by simp
  map_target' := by intro p hp; simp only [comp_apply, put]; split <;> simp [src]
  left_inv' := by
    intro m hm
    simp only [comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    cases m with
    | core x t z ht =>
      have hx : a + t * ((x-a)/t) = x := by field_simp; ring
      simp [get, put, ht, hx]
    | edge b w v =>
      have h : b = a := hm
      subst b
      simp [get, put]
  right_inv' := by
    intro p hp
    simp only [comp_apply]
    conv_rhs => rw [← lin.apply_symm_apply p]
    congr 1
    generalize lin.symm p = q
    obtain ⟨w,t,v⟩ := q
    by_cases ht : t = 0
    · subst t; simp [put,get]
    · simp [put, get, ht]

lemma sqrtSmooth {t : ℝ} (ht : t ≠ 0) : ContDiffAt ℝ ∞ shear t := by
  exact (contDiffAt_id.abs ht).sqrt (abs_ne_zero.mpr ht)

lemma polySmooth : ContDiff ℝ ∞ poly := by
  unfold poly
  fun_prop

noncomputable def chg (a b : ℝ) (p : Q) : Q :=
  let w' := (a + p.2.1 * p.1 - b) / p.2.1
  (w', p.2.1, p.2.2 + shear p.2.1 * poly p.1 - shear p.2.1 * poly w')

lemma smoothChg (a b : ℝ) (p : Q) (hp : p.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (chg a b) p := by
  have hw : ContDiffAt ℝ ∞ (fun q : Q => q.1) p := contDiffAt_fst
  have ht : ContDiffAt ℝ ∞ (fun q : Q => q.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
  have hv : ContDiffAt ℝ ∞ (fun q : Q => q.2.2) p := contDiffAt_snd.comp p contDiffAt_snd
  have hs := (sqrtSmooth hp).comp p ht
  have hu := ((contDiffAt_const (c := a)).add (ht.mul hw) |>.sub (contDiffAt_const (c := b))).div ht hp
  exact hu.prodMk (ht.prodMk ((hv.add (hs.mul (polySmooth.contDiffAt.comp p hw))).sub
    (hs.mul (polySmooth.contDiffAt.comp p hu))))

lemma transSrc (a b : ℝ) (hab : a ≠ b) :
    ((part.{u} a).symm.trans (part b)).source = {p | (lin.symm p).2.1 ≠ 0} := by
  ext p
  simp only [PartialEquiv.trans_source, mem_inter_iff]
  change (p ∈ (univ : Set E) ∧ put.{u} a (lin.symm p) ∈ src b) ↔ _
  simp only [mem_univ, true_and, mem_ofPred_eq, put]
  split <;> simp_all [src]

lemma transSmooth (a b : ℝ) : ContDiffOn ℝ ∞
    ((part.{u} a).symm.trans (part b)) ((part.{u} a).symm.trans (part b)).source := by
  by_cases hab : a = b
  · subst b
    exact contDiff_id.contDiffOn.congr (fun p _ => (part.{u} a).right_inv (mem_univ p))
  · rw [transSrc a b hab]
    have h : ContDiffOn ℝ ∞ (lin ∘ chg a b ∘ lin.symm) {p | (lin.symm p).2.1 ≠ 0} := by
      intro p hp
      exact (lin.contDiff.contDiffAt.comp p ((smoothChg a b _ hp).comp p lin.symm.contDiff.contDiffAt)).contDiffWithinAt
    refine h.congr ?_
    intro p hp
    change lin (get b (put.{u} a (lin.symm p))) = lin (chg a b (lin.symm p))
    simp [put, get, chg, (show (lin.symm p).2.1 ≠ 0 from hp)]

noncomputable def atlasCore : ChartedSpaceCore E Surface.{u} where
  atlas := range part
  chartAt m := part (label m)
  mem_chart_source := memSrc
  chart_mem_atlas := by intro m; exact mem_range_self _
  open_source := by
    rintro e e' ⟨a,rfl⟩ ⟨b,rfl⟩
    by_cases hab : a = b
    · subst b
      have he : ((part.{u} a).symm.trans (part a)).source = univ := by
        ext p
        exact iff_of_true ⟨mem_univ _, (part.{u} a).map_target (mem_univ _)⟩ (mem_univ _)
      rw [he]; exact isOpen_univ
    · rw [transSrc a b hab]
      exact (isOpen_ne (x := (0 : ℝ))).preimage ((continuous_fst.comp continuous_snd).comp lin.symm.continuous)
  continuousOn_toFun := by
    rintro e e' ⟨a,rfl⟩ ⟨b,rfl⟩
    exact (transSmooth a b).continuousOn

noncomputable instance : TopologicalSpace Surface.{u} := atlasCore.toTopologicalSpace
noncomputable instance : ChartedSpace E Surface.{u} := atlasCore.toChartedSpace

noncomputable def chart (a : ℝ) : OpenPartialHomeomorph Surface.{u} E :=
  atlasCore.openPartialHomeomorph (part a) (mem_range_self a)

lemma chartMem (a : ℝ) : chart.{u} a ∈ atlas E Surface.{u} := by
  change chart a ∈ ⋃ e, ⋃ he : e ∈ atlasCore.atlas, {atlasCore.openPartialHomeomorph e he}
  exact mem_iUnion.mpr ⟨part a, mem_iUnion.mpr ⟨mem_range_self a, rfl⟩⟩

instance : IsManifold (𝓡 3) ∞ Surface.{u} := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ ⋃ j, ⋃ hj : j ∈ atlasCore.atlas, {atlasCore.openPartialHomeomorph j hj} at he
  change e' ∈ ⋃ j, ⋃ hj : j ∈ atlasCore.atlas, {atlasCore.openPartialHomeomorph j hj} at he'
  simp only [mem_iUnion, mem_singleton_iff] at he he'
  obtain ⟨_, ⟨a,rfl⟩, rfl⟩ := he
  obtain ⟨_, ⟨b,rfl⟩, rfl⟩ := he'
  simp only [mfld_simps]
  change ContDiffOn ℝ ∞ ((part.{u} a).symm.trans (part b)) ((part.{u} a).symm.trans (part b)).source
  exact transSmooth a b

lemma contCriterion {f : Surface.{u} → ℝ} (h : ∀ a : ℝ, Continuous (f ∘ put a)) : Continuous f := by
  apply continuous_of_cover_nhds (s := fun a => (chart.{u} a).source)
  · intro m
    exact ⟨label m, (chart (label m)).open_source.mem_nhds (memSrc m)⟩
  · intro a
    refine (((h a).comp lin.symm.continuous).comp_continuousOn (chart a).continuousOn).congr ?_
    intro m hm
    exact congrArg f ((chart a).left_inv hm).symm

def xCoord : Surface.{u} → ℝ
  | .core x .. => x
  | .edge a .. => a

def fCoord : Surface.{u} → ℝ
  | .core _ _ z _ => z
  | .edge _ _ v => v

lemma xFormula (a : ℝ) (p : Q) : xCoord (put.{u} a p) = a + p.2.1 * p.1 := by
  simp only [put]; split <;> simp_all [xCoord]

lemma fFormula (a : ℝ) (p : Q) : fCoord (put.{u} a p) = p.2.2 + shear p.2.1 * poly p.1 := by
  simp only [put]; split <;> simp_all [fCoord, shear]

lemma contX : Continuous xCoord.{u} := by
  apply contCriterion
  intro a
  simp only [comp_def, xFormula]
  fun_prop

lemma contF : Continuous fCoord.{u} := by
  apply contCriterion
  intro a
  simp only [comp_def, fFormula, shear]
  exact (continuous_snd.comp continuous_snd).add ((Real.continuous_sqrt.comp
    ((continuous_fst.comp continuous_snd).abs)).mul (polySmooth.continuous.comp continuous_fst))

lemma eitherChart (m m' : Surface.{u}) : xCoord m ≠ xCoord m' ∨ ∃ a, m ∈ src a ∧ m' ∈ src a := by
  cases m <;> cases m' <;> simp only [xCoord, src, mem_ofPred_eq]
  · exact Or.inr ⟨0, trivial, trivial⟩
  · exact Or.inr ⟨_, trivial, rfl⟩
  · exact Or.inr ⟨_, rfl, trivial⟩
  · rename_i a w v b w' v'
    by_cases h : a = b
    · exact Or.inr ⟨_, h, rfl⟩
    · exact Or.inl h

instance : T2Space Surface.{u} := by
  apply t2Space_iff_nhds.mpr
  intro m m' hne
  rcases eitherChart m m' with h | ⟨a, hm, hm'⟩
  · obtain ⟨U,V,hU,hV,hd⟩ := t2_separation_nhds h
    exact ⟨_, contX.continuousAt.preimage_mem_nhds hU, _,
      contX.continuousAt.preimage_mem_nhds hV, hd.preimage xCoord⟩
  · let e := chart.{u} a
    have h : e m ≠ e m' := fun he => hne (e.injOn hm hm' he)
    obtain ⟨U,V,hU,hV,hd⟩ := t2_separation_nhds h
    have H {x : Surface.{u}} (hx : x ∈ e.source) {W : Set E} (hW : W ∈ 𝓝 (e x)) :
        e.symm '' W ∈ 𝓝 x := by
      rw [← e.symm_map_nhds_eq hx]
      exact Filter.image_mem_map hW
    exact ⟨_, H hm hU, _, H hm' hV,
      hd.image (show InjOn e.symm univ from e.symm.injOn) (subset_univ _) (subset_univ _)⟩

lemma smoothFn {G : Surface.{u} → EuclideanSpace ℝ (Fin 1)}
    (hG : ContMDiff (𝓡 3) (𝓡 1) ∞ G) (a : ℝ) :
    ContDiff ℝ ∞ (fun p => G (put a p) 0) := by
  have ha := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓡 3) (n := ∞) (chartMem.{u} a))
  have hca : ContMDiff (𝓡 3) (𝓡 3) ∞ (chart.{u} a).symm := contMDiffOn_univ.mp ha
  have he := (hG.comp hca).contDiff
  have hL := ((EuclideanSpace.equiv (Fin 1) ℝ).contDiff.comp he).comp lin.contDiff
  have hE : ContDiff ℝ ∞ (fun p : Fin 1 → ℝ => p 0) := by fun_prop
  have hh := hE.comp hL
  change ContDiff ℝ ∞ (fun p : Q => G ((chart.{u} a).symm (lin p)) 0) at hh
  simpa only [show ∀ p : Q, (chart.{u} a).symm (lin p) = put a p from
    fun p => congrArg (put a) (lin.symm_apply_apply p)] using hh

lemma gluePut {a b w w' t v v' : ℝ} (ht : t ≠ 0) (hx : a+t*w = b+t*w')
    (hz : v+shear t*poly w = v'+shear t*poly w') : put.{u} a (w,t,v) = put b (w',t,v') := by
  simp only [put, dif_neg ht]
  rw [hx,hz]

abbrev E1 := EuclideanSpace ℝ (Fin 1)
noncomputable def target : Surface.{u} → E1 := fun x => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => fCoord x)

lemma contTarget : Continuous target.{u} :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi (fun _ => contF))

lemma nearScalar {G : Surface.{u} → E1} (h : ∀ x, ‖G x - target x‖ ≤ 1/8) (a v : ℝ) :
    |G (put a (0,0,v)) 0 - v| ≤ 1/8 := by
  let x : Surface.{u} := put a (0,0,v)
  have hp := (PiLp.norm_apply_le (G x - target x) (0 : Fin 1)).trans (h x)
  change |G x 0 - fCoord x| ≤ 1/8 at hp
  simpa [x, fFormula, shear] using hp

-- A common Lipschitz bound on two overlapping charts controls a circuit of
-- four comparisons. The circuit shifts the vertical coordinate by order
-- sqrt of the label separation while changing the values by order separation.

def box : Set Q := Icc 0 5 ×ˢ (Icc (-1) 1 ×ˢ Icc (-2) 2)

lemma inBox {w t v : ℝ} (hw : 0 ≤ w ∧ w ≤ 5) (ht : |t| ≤ 1) (hv : |v| ≤ 2) :
    (w,t,v) ∈ box := ⟨hw, abs_le.mp ht, abs_le.mp hv⟩

lemma boxLip {f : Q → ℝ} (h : ContDiff ℝ ∞ f) : ∃ n : ℕ, LipschitzOnWith n f box := by
  have hc : Convex ℝ box := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hk : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨K,hK⟩ := h.contDiffOn.exists_lipschitzOnWith (by simp) hc hk
  obtain ⟨n,hn⟩ := exists_nat_ge K
  exact ⟨n, hK.weaken hn⟩

lemma closePair (S : ℕ → Set ℝ) (hS : ∀ a, ∃ n, a ∈ S n) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) : ∃ n a b, a ∈ S n ∧ b ∈ S n ∧ a < b ∧ b-a < r n := by
  classical
  by_contra! hh
  have hc (n : ℕ) : (S n).Countable := by
    have hd : (S n).PairwiseDisjoint (fun a => Ioo a (a+r n)) := by
      intro a ha b hb hab
      apply Set.disjoint_left.mpr
      intro c hc hd
      rcases lt_or_gt_of_ne hab with hab | hba
      · have := hh n a b ha hb hab
        exact (not_lt_of_ge (show a+r n ≤ b by linarith)) (lt_trans hd.1 hc.2)
      · have := hh n b a hb ha hba
        exact (not_lt_of_ge (show b+r n ≤ a by linarith)) (lt_trans hc.1 hd.2)
    exact hd.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun a _ => nonempty_Ioo.mpr (by linarith [hr n]))
  apply (not_countable_univ (α := ℝ))
  exact (countable_iUnion hc).mono (fun a _ => mem_iUnion.mpr (hS a))

lemma err {A B C x y : ℝ} (hA : |A-B| ≤ x) (hB : |B-C| ≤ y) : |A-C| ≤ x+y := by
  calc
    |A-C| = |(A-B)+(B-C)| := by ring_nf
    _ ≤ |A-B| + |B-C| := abs_add_le _ _
    _ ≤ x+y := add_le_add hA hB

lemma normalErr {g : Q → ℝ} {n : ℕ} (hg : LipschitzOnWith n g box)
    {w t v : ℝ} (hw : 0 ≤ w ∧ w ≤ 5) (ht : |t| ≤ 1) (hv : |v| ≤ 2) :
    |g (w,0,v) - g (w,t,v)| ≤ (n : ℝ)*|t| := by
  have h := hg.dist_le_mul _ (inBox hw (t := 0) (by norm_num) hv) _ (inBox hw ht hv)
  simpa [Prod.dist_eq, Real.dist_eq, abs_neg] using h

lemma crossErr {g : ℝ → Q → ℝ} {n : ℕ} {a b : ℝ}
    (ha : LipschitzOnWith n (g a) box) (hb : LipschitzOnWith n (g b) box)
    (glue : ∀ {a b w w' t v v' : ℝ}, t ≠ 0 → a+t*w = b+t*w' →
      v+shear t*poly w = v'+shear t*poly w' → g a (w,t,v) = g b (w',t,v'))
    {w w' t v v' : ℝ} (ht0 : t ≠ 0) (hx : a+t*w = b+t*w')
    (hz : v+shear t*poly w = v'+shear t*poly w')
    (hw : 0 ≤ w ∧ w ≤ 5) (hw' : 0 ≤ w' ∧ w' ≤ 5) (ht : |t| ≤ 1)
    (hv : |v| ≤ 2) (hv' : |v'| ≤ 2) {d : ℝ} (hd : |t| ≤ d) :
    |g a (w,0,v) - g b (w',0,v')| ≤ 2*(n : ℝ)*d := by
  have hA := normalErr ha hw ht hv
  have hB := normalErr hb hw' ht hv'
  rw [← glue ht0 hx hz, abs_sub_comm] at hB
  have h := err hA hB
  have hn : (0 : ℝ) ≤ n := by positivity
  have hnd := mul_le_mul_of_nonneg_left hd hn
  linarith

lemma cycleErr {g : ℝ → Q → ℝ} {n : ℕ} {a b s : ℝ}
    (ha : LipschitzOnWith n (g a) box) (hb : LipschitzOnWith n (g b) box)
    (glue : ∀ {a b w w' t v v' : ℝ}, t ≠ 0 → a+t*w = b+t*w' →
      v+shear t*poly w = v'+shear t*poly w' → g a (w,t,v) = g b (w',t,v'))
    (hs : 0 < s) (hs1 : s < 1) (hd : b-a = s^2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    |g a (0,0,v) - g a (0,0,v-s/2)| ≤ 8*(n : ℝ)*s^2 := by
  have hs2 : s^2 ≤ 1 := by nlinarith
  have cx {w w' t v v' : ℝ} (ht0 : t ≠ 0) (hx : a+t*w = b+t*w')
      (hz : v+shear t*poly w = v'+shear t*poly w')
      (hw : 0 ≤ w ∧ w ≤ 5) (hw' : 0 ≤ w' ∧ w' ≤ 5)
      (hv : |v| ≤ 2) (hv' : |v'| ≤ 2) (ht : |t| ≤ s^2) :=
    crossErr ha hb (@glue) ht0 hx hz hw hw' (ht.trans hs2) hv hv' ht
  have hv1 : 0 ≤ v ∧ v ≤ 1 := hv
  have hv0 : |v| ≤ 2 := abs_le.mpr (by constructor <;> linarith only [hv1.1,hv1.2])
  have hvm : |v-s| ≤ 2 := abs_le.mpr (by constructor <;> linarith only [hv1.1,hv1.2,hs,hs1])
  have hvh : |v-s/2| ≤ 2 := abs_le.mpr (by constructor <;> linarith only [hv1.1,hv1.2,hs,hs1])
  have hp0 : poly 0 = 0 := by norm_num [poly]
  have hp1 : poly 1 = 1 := by norm_num [poly]
  have hp2 : poly 2 = 0 := by norm_num [poly]
  have hp5 : poly 5 = 0 := by norm_num [poly]
  have hspos : 0 < s^2 := by positivity
  have h1 : |g a (0,0,v) - g b (2,0,v)| ≤ 2*(n : ℝ)*s^2 := by
    refine cx (t := -s^2/2) (ne_of_lt (by linarith)) (by linarith) ?_ (by norm_num) (by norm_num) hv0 hv0 ?_
    · simp only [hp0,hp2,mul_zero,add_zero]
    · rw [abs_of_nonpos (by linarith : -s^2/2 ≤ 0)]
      linarith
  have h2 : |g a (1,0,v-s) - g b (2,0,v)| ≤ 2*(n : ℝ)*s^2 := by
    refine cx (t := -s^2) (ne_of_lt (by linarith)) (by linarith) ?_ (by norm_num) (by norm_num) hvm hv0 ?_
    · have hs' : shear (-s^2) = s := by simp [shear, abs_of_nonneg (sq_nonneg s), Real.sqrt_sq hs.le]
      simp only [hs',hp1,hp2,mul_one,mul_zero,add_zero,sub_add_cancel]
    · simp [abs_of_nonneg (sq_nonneg s)]
  have h3 : |g a (1,0,v-s) - g b (5,0,v-s/2)| ≤ 2*(n : ℝ)*s^2 := by
    refine cx (t := -s^2/4) (ne_of_lt (by linarith)) (by linarith) ?_ (by norm_num) (by norm_num) hvm hvh ?_
    · have hs' : shear (-s^2/4) = s/2 := by
        rw [shear, show -s^2/4 = -((s/2)^2) by ring, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]
      simp only [hs',hp1,hp5,mul_one,mul_zero,add_zero]
      ring
    · rw [abs_of_nonpos (by linarith : -s^2/4 ≤ 0)]
      linarith
  have h4 : |g a (0,0,v-s/2) - g b (5,0,v-s/2)| ≤ 2*(n : ℝ)*s^2 := by
    refine cx (t := -s^2/5) (ne_of_lt (by linarith)) (by linarith) ?_ (by norm_num) (by norm_num) hvh hvh ?_
    · simp only [hp0,hp5,mul_zero,add_zero]
    · rw [abs_of_nonpos (by linarith : -s^2/5 ≤ 0)]
      linarith
  rw [abs_sub_comm] at h2 h4
  linarith [err (err (err h1 h2) h3) h4]

lemma obstruction (g : ℝ → Q → ℝ) (hg : ∀ a, ContDiff ℝ ∞ (g a))
    (glue : ∀ {a b w w' t v v' : ℝ}, t ≠ 0 → a+t*w = b+t*w' →
      v+shear t*poly w = v'+shear t*poly w' → g a (w,t,v) = g b (w',t,v'))
    (hnear : ∀ a v : ℝ, |g a (0,0,v)-v| ≤ 1/8) : False := by
  let r (n : ℕ) : ℝ := (1 / (128*((n : ℝ)+1)))^2
  obtain ⟨n,a,b,ha,hb,hab,hr⟩ := closePair
    (fun n => {a | LipschitzOnWith n (g a) box}) (fun a => boxLip (hg a)) r
    (fun n => by dsimp [r]; positivity)
  let s := Real.sqrt (b-a)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr hab)
  have hd : b-a = s^2 := (Real.sq_sqrt (sub_nonneg.mpr hab.le)).symm
  have hC : 0 < 128*((n : ℝ)+1) := by positivity
  have hsmall : s < 1 / (128*((n : ℝ)+1)) := by
    apply lt_of_not_ge
    intro hn
    have hnn : 0 ≤ 1 / (128*((n : ℝ)+1)) := by positivity
    have hsq := pow_le_pow_left₀ hnn hn 2
    exact (not_le_of_gt hr) (by simpa only [r, hd] using hsq)
  have hsmall' := (lt_div_iff₀ hC).mp hsmall
  have hn : (0 : ℝ) ≤ n := by positivity
  have hs1 : s < 1/2 := by nlinarith
  let δ := s/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let m := ⌊1/δ⌋₊
  have hm : (m : ℝ)*δ ≤ 1 := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
  have hm' : 1 < ((m : ℝ)+1)*δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  have H (i : ℕ) (hi : i ≤ m) :
      |g a (0,0,(i : ℝ)*δ) - g a (0,0,0)| ≤ (i : ℝ)*(8*(n : ℝ)*s^2) := by
    induction i with
    | zero => simp
    | succ j ih =>
      have hj : j ≤ m := by omega
      have hv : ((j+1 : ℕ) : ℝ)*δ ∈ Icc 0 1 :=
        ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ.le).trans hm⟩
      have h := cycleErr ha hb (@glue) hs (by linarith) hd hv
      have HE : ((j+1 : ℕ) : ℝ)*δ - s/2 = (j : ℝ)*δ := by push_cast; dsimp [δ]; ring
      rw [HE] at h
      exact (err h (ih hj)).trans_eq (by push_cast; ring)
  have Hm := H m le_rfl
  have HH : (m : ℝ)*(8*(n : ℝ)*s^2) ≤ 16*(n : ℝ)*s := by
    have := mul_le_mul_of_nonneg_right hm (show 0 ≤ 16*(n : ℝ)*s by positivity)
    dsimp [δ] at this
    nlinarith
  have H0 := abs_le.mp (hnear a 0)
  have H1 := abs_le.mp (hnear a ((m : ℝ)*δ))
  have H2 := (abs_le.mp (Hm.trans HH)).2
  have H3 : 16*(n : ℝ)*s < 1/8 := by nlinarith [mul_nonneg hn hs.le]
  have H4 : (3/4 : ℝ) < (m : ℝ)*δ := by
    rw [add_mul, one_mul] at hm'
    have hδ' : δ < 1/4 := by dsimp [δ]; linarith only [hs1]
    linarith only [hm',hδ']
  linarith only [H0.2,H1.1,H2,H3,H4]

end OMA.M82442

open OMA.M82442 in
theorem OMA.solution : type_of% @OMA.S_mo_82442.main := by
  intro h
  obtain ⟨G,hG,hnear⟩ := h 3 1 Surface target (fun _ => 1/8)
    contTarget continuous_const (fun _ => by norm_num)
  exact obstruction (fun a p => G (put a p) 0) (smoothFn hG)
    (fun ht hx hz => congrArg (fun m => G m 0) (gluePut ht hx hz)) (nearScalar hnear)
