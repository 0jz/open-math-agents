import OMAStatements.S_mo_298732

open Set Filter
open OMA.S_mo_298732

namespace OMA.MO298732

lemma poly_ext {N : ℕ} {A : Set (Point N)} (h : IsPolytope A) :
    (A.extremePoints ℝ).Finite ∧ convexHull ℝ (A.extremePoints ℝ) = A := by
  obtain ⟨V, rfl⟩ := h
  have hf : ((convexHull ℝ (V : Set (Point N))).extremePoints ℝ).Finite :=
    V.finite_toSet.subset extremePoints_convexHull_subset
  refine ⟨hf, ?_⟩
  have hc := closure_convexHull_extremePoints (V.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ (V : Set (Point N)))
  rwa [(hf.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at hc

def vertex {N : ℕ} : Option (Fin N) → Point N
  | none => 0
  | some j => Pi.single j 1

def weight {N : ℕ} (x : Point N) : Option (Fin N) → ℝ
  | none => 1 - ∑ j, x j
  | some j => x j

lemma wt_nn {N : ℕ} {x : Point N} (hx : x ∈ simplex N) (i : Option (Fin N)) : 0 ≤ weight x i := by
  cases i with
  | none => exact sub_nonneg.mpr hx.2
  | some i => exact hx.1 i

lemma wt_sum {N : ℕ} (x : Point N) : ∑ i, weight x i = 1 := by
  rw [Fintype.sum_option]
  simp [weight]

lemma wt_repr {N : ℕ} (x : Point N) : ∑ i, weight x i • vertex i = x := by
  ext j
  rw [Fintype.sum_option]
  simp [weight, vertex, Finset.sum_apply, Pi.single_apply, mul_ite]

lemma vertex_mem {N : ℕ} (i : Option (Fin N)) : vertex i ∈ simplex N := by
  cases i with
  | none => simp [vertex, simplex]
  | some i => simp [vertex, simplex, Pi.single_apply, apply_ite (fun t : ℝ => 0 ≤ t)]

lemma simplex_conv (N : ℕ) : Convex ℝ (simplex N) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  change (∑ j, (a * x j + b * y j)) ≤ 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2), mul_nonneg hb (sub_nonneg.mpr hy.2)]

lemma simplex_hull (N : ℕ) : convexHull ℝ (range (@vertex N)) = simplex N := by
  refine Subset.antisymm (convexHull_min ?_ (simplex_conv N)) ?_
  · rintro _ ⟨i, rfl⟩
    exact vertex_mem i
  · intro x hx
    exact mem_convexHull_of_exists_fintype (weight x) vertex (wt_nn hx) (wt_sum x) (fun i => mem_range_self i) (wt_repr x)

lemma simplex_poly (N : ℕ) : IsPolytope (simplex N) :=
  ⟨(finite_range (@vertex N)).toFinset, by rw [Finite.coe_toFinset, simplex_hull]⟩

lemma aff_comb {N : ℕ} (h : AffineMap ℝ (Point N) ℝ) (x y : Point N) (t : ℝ) :
    h (t • x + (1-t) • y) = t * h x + (1-t) * h y := by
  simpa only [AffineMap.lineMap_apply_module, smul_eq_mul, add_comm] using h.apply_lineMap y x t

lemma aff_lt_conv {N : ℕ} (g h : AffineMap ℝ (Point N) ℝ) : Convex ℝ {x | g x < h x} := by
  intro x hx y hy a b ha hb hab
  have hb' : b = 1-a := by linarith
  subst b
  change g (a • x + (1-a) • y) < h (a • x + (1-a) • y)
  rw [aff_comb, aff_comb]
  rcases ha.eq_or_lt with hza | hza
  · simp [← hza, show g y < h y from hy]
  rcases hb.eq_or_lt with hzb | hzb
  · have : a = 1 := by linarith
    simp [this, show g x < h x from hx]
  exact add_lt_add (mul_lt_mul_of_pos_left hx hza) (mul_lt_mul_of_pos_left hy hzb)

lemma aff_le_conv {N : ℕ} (g h : AffineMap ℝ (Point N) ℝ) : Convex ℝ {x | g x ≤ h x} := by
  intro x hx y hy a b ha hb hab
  have hb' : b = 1-a := by linarith
  subst b
  change g (a • x + (1-a) • y) ≤ h (a • x + (1-a) • y)
  rw [aff_comb, aff_comb]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

lemma aff_fiber {N : ℕ} (h : AffineMap ℝ (Point N) ℝ) (d : ℝ) : Convex ℝ {x | h x = d} := by
  intro x hx y hy a b _ _ hab
  have he : b = 1-a := by linarith
  subst b
  change h (a • x + (1-a) • y) = d
  rw [aff_comb, (show h x = d from hx), (show h y = d from hy)]
  ring

lemma on_line {N : ℕ} {x y : Point N} (hx : x ∈ simplex N) (hy : y ∈ simplex N) :
    MapsTo (AffineMap.lineMap x y) (Icc (0:ℝ) 1) (simplex N) := by
  intro t ht
  rw [AffineMap.lineMap_apply_module]
  exact simplex_conv N hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

lemma on_line_cts {N : ℕ} {f : Point N → ℝ} (hf : ContinuousOn f (simplex N)) {x y : Point N}
    (hx : x ∈ simplex N) (hy : y ∈ simplex N) :
    ContinuousOn (fun t : ℝ => f (AffineMap.lineMap x y t)) (Icc 0 1) :=
  hf.comp AffineMap.lineMap_continuous.continuousOn (on_line hx hy)

lemma seg_upper {N : ℕ} {f : Point N → ℝ} (hf : Admissible f) {x y : Point N}
    (hx : x ∈ simplex N) (hy : y ∈ simplex N) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    f (AffineMap.lineMap x y t) ≤ max (f x) (f y) := by
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · rw [max_eq_right h.le, AffineMap.lineMap_apply_module, add_comm]
    exact ((hf.2.1 y hy x hx t ht).2 h).le
  · rw [max_eq_right h.le, AffineMap.lineMap_apply_module, add_comm]
    exact ((hf.2.1 y hy x hx t ht).1 h.symm).ge
  · rw [max_eq_left h.le, AffineMap.lineMap_apply_module]
    have ht' : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using ((hf.2.1 x hx y hy (1-t) ht').2 h).le

lemma seg_lower_of_le {N : ℕ} {f : Point N → ℝ} (hf : Admissible f) {x y : Point N}
    (hx : x ∈ simplex N) (hy : y ∈ simplex N) (hxy : f x ≤ f y) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    f x ≤ f (AffineMap.lineMap x y t) := by
  by_contra! hh
  have hc := (on_line_cts hf.1 hx hy).mono (Icc_subset_Icc_left ht.1.le)
  have hmem : f x ∈ Icc (f (AffineMap.lineMap x y t)) (f (AffineMap.lineMap x y (1:ℝ))) :=
    ⟨hh.le, by simpa using hxy⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc ht.2.le hc hmem
  change f (AffineMap.lineMap x y u) = f x at he
  have htu : t < u := lt_of_le_of_ne hu.1 (fun H => hh.ne (by simpa only [H] using he))
  have hu0 : 0 < u := ht.1.trans htu
  have hv : t/u ∈ Ioo (0:ℝ) 1 := ⟨div_pos ht.1 hu0, (div_lt_one hu0).2 htu⟩
  have heq : AffineMap.lineMap x (AffineMap.lineMap x y u) (t/u) = AffineMap.lineMap x y t := by
    ext j
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have ht_eq := (hf.2.1 _ (on_line hx hy ⟨hu0.le, hu.2⟩) _ hx _ hv).1 he
  rw [he] at ht_eq
  rw [← heq, AffineMap.lineMap_apply_module, add_comm] at hh
  exact hh.ne ht_eq.symm

lemma seg_lower {N : ℕ} {f : Point N → ℝ} (hf : Admissible f) {x y : Point N}
    (hx : x ∈ simplex N) (hy : y ∈ simplex N) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    min (f x) (f y) ≤ f (AffineMap.lineMap x y t) := by
  rcases le_total (f x) (f y) with h | h
  · rw [min_eq_left h]
    exact seg_lower_of_le hf hx hy h ht
  · rw [min_eq_right h]
    have ht' : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [AffineMap.lineMap_apply_module, add_comm] using seg_lower_of_le hf hy hx h ht'

lemma convex_restrict {N : ℕ} {D : Set (Point N)} (cv : Convex ℝ D) (P : Point N → Prop)
    (h : ∀ x ∈ D, ∀ y ∈ D, P x → P y → ∀ t ∈ Ioo (0:ℝ) 1, P (AffineMap.lineMap x y t)) :
    Convex ℝ {x | x ∈ D ∧ P x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨cv hx.1 hy.1 ha hb hab, ?_⟩
  rcases ha.eq_or_lt with h0 | h0
  · have h1 : b = 1 := by linarith
    simpa [← h0, h1] using hy.2
  rcases hb.eq_or_lt with h1 | h1
  · have h2 : a = 1 := by linarith
    simpa [← h1, h2] using hx.2
  have h2 : a = 1-b := by linarith
  subst a
  rw [← AffineMap.lineMap_apply_module]
  exact h x hx.1 y hy.1 hx.2 hy.2 b ⟨h1,by linarith⟩

lemma sublevel {N : ℕ} {f : Point N → ℝ} (hf : Admissible f) (c : ℝ) :
    Convex ℝ {x | x ∈ simplex N ∧ f x ≤ c} :=
  convex_restrict (simplex_conv N) _ (fun _ hx _ hy hl hr _ ht => (seg_upper hf hx hy ht).trans (max_le hl hr))

lemma strict_sublevel {N : ℕ} {f : Point N → ℝ} (hf : Admissible f) (c : ℝ) :
    Convex ℝ {x | x ∈ simplex N ∧ f x < c} :=
  convex_restrict (simplex_conv N) _ (fun _ hx _ hy hl hr _ ht => (seg_upper hf hx hy ht).trans_lt (max_lt hl hr))

lemma superlevel {N : ℕ} {f : Point N → ℝ} (hf : Admissible f) (c : ℝ) :
    Convex ℝ {x | x ∈ simplex N ∧ c ≤ f x} :=
  convex_restrict (simplex_conv N) _ (fun _ hx _ hy hl hr _ ht => (le_min hl hr).trans (seg_lower hf hx hy ht))

lemma near_start {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {c : ℝ}
    (h : g 0 < c) : ∃ t ∈ Ioo (0:ℝ) 1, g t < c := by
  have hm : (0:ℝ) ∈ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  have hne : NeBot (nhdsWithin (0:ℝ) (Ioo 0 1)) := mem_closure_iff_nhdsWithin_neBot.mp hm
  have he : ContinuousWithinAt g (Ioo 0 1) 0 := (hg 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self
  exact ((he.eventually (gt_mem_nhds h)).and self_mem_nhdsWithin).exists.imp fun t ht => ⟨ht.2, ht.1⟩

lemma simplex_int (N : ℕ) : (interior (simplex N)).Nonempty := by
  let U : Set (Point N) := (⋂ j : Fin N, {x | 0 < x j}) ∩ {x | (∑ j, x j) < 1}
  have ho : IsOpen U := (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)).inter
    (isOpen_lt (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
  have hsub : U ⊆ simplex N := by
    rintro x ⟨h1,h2⟩
    exact ⟨fun j => ((mem_iInter.mp h1 j) : 0 < x j).le, (show (∑ j, x j) < 1 from h2).le⟩
  let a : ℝ := (1:ℝ) / (N+1)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨fun _ => a, interior_maximal hsub ho ?_⟩
  refine ⟨mem_iInter.mpr (fun _ => ha), ?_⟩
  change (∑ _ : Fin N, a) < 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a]
  have hn : (0:ℝ) < N+1 := by positivity
  rw [mul_one_div, div_lt_one hn]
  linarith

lemma int_sub {N : ℕ} {f : Point N → ℝ} {c : ℝ} (hf : ContinuousOn f (simplex N))
    {x : Point N} (hx : x ∈ simplex N) (hfx : f x < c) :
    (interior {x | x ∈ simplex N ∧ f x < c}).Nonempty := by
  obtain ⟨y,hy⟩ := simplex_int N
  obtain ⟨t, ht, ht'⟩ := near_start (on_line_cts hf hx (interior_subset hy))
    (by simpa using hfx : f (AffineMap.lineMap x y (0:ℝ)) < c)
  let z := AffineMap.lineMap x y t
  have hzI : z ∈ interior (simplex N) := (simplex_conv N).openSegment_self_interior_subset_interior hx hy
    ⟨1-t, t, by linarith [ht.2], ht.1, by ring, (AffineMap.lineMap_apply_module x y t).symm⟩
  have hcf := (hf.mono interior_subset).continuousAt (isOpen_interior.mem_nhds hzI)
  have hn := inter_mem (isOpen_interior.mem_nhds hzI) (hcf.eventually (gt_mem_nhds ht'))
  exact ⟨z, mem_interior_iff_mem_nhds.mpr (mem_of_superset hn fun v ⟨hv, hv'⟩ => ⟨interior_subset hv,hv'⟩)⟩

def SignAt {N : ℕ} (f : Point N → ℝ) (c : ℝ) (g : AffineMap ℝ (Point N) ℝ) : Prop :=
  ∀ x ∈ simplex N, (f x < c → g x < 0) ∧ (f x = c → g x = 0) ∧ (c < f x → 0 < g x)

lemma mid_sign {N : ℕ} {f : Point N → ℝ} {c : ℝ} (hf : Admissible f)
    (hlo : ∃ x ∈ simplex N, f x < c) (hhi : ∃ x ∈ simplex N, c < f x) :
    ∃ g : AffineMap ℝ (Point N) ℝ, SignAt f c g := by
  let U : Set (Point N) := {x | x ∈ simplex N ∧ f x < c}
  let V : Set (Point N) := {x | x ∈ simplex N ∧ c ≤ f x}
  have hUi : (interior U).Nonempty := by obtain ⟨x,hx,hh⟩ := hlo; exact int_sub hf.1 hx hh
  have hWi : (interior {x | x ∈ simplex N ∧ c < f x}).Nonempty := by
    obtain ⟨x,hx,hh⟩ := hhi
    simpa only [neg_lt_neg_iff] using int_sub (f := fun x => -f x) (c := -c) hf.1.neg hx (neg_lt_neg hh)
  have hd : Disjoint (interior U) V := disjoint_left.mpr fun x hx h => (interior_subset hx).2.not_ge h.2
  obtain ⟨q, hq⟩ := hWi
  have hq' := interior_subset hq
  obtain ⟨l, b, hl, hle, hge⟩ := geometric_hahn_banach_of_nonempty_interior
    (strict_sublevel hf c) (superlevel hf c) hd hUi ⟨q, hq'.1, hq'.2.le⟩
  let g := l.toLinearMap.toAffineMap - AffineMap.const ℝ (Point N) b
  have gg (x : Point N) : g x = l x - b := rfl
  have hg₁ (x : Point N) (hx : x ∈ U) : g x ≤ 0 := by rw [gg]; exact sub_nonpos.mpr (hle _ hx)
  have hg₂ (x : Point N) (hx : x ∈ V) : 0 ≤ g x := by rw [gg]; exact sub_nonneg.mpr (hge _ hx)
  have hgo : IsOpenMap g := (Homeomorph.subRight b).isOpenMap.comp (l.isOpenMap_of_ne_zero hl)
  obtain ⟨p, hp⟩ := hUi
  have hp' : p ∈ U := interior_subset hp
  have hpn : g p < 0 := by
    have hh : g '' interior U ⊆ Iic 0 := by rintro _ ⟨x,hx,rfl⟩; exact hg₁ _ (interior_subset hx)
    have := interior_maximal hh (hgo _ isOpen_interior) (mem_image_of_mem g hp)
    rwa [interior_Iic] at this
  have hqp : 0 < g q := by
    have hh : g '' interior {x | x ∈ simplex N ∧ c < f x} ⊆ Ici 0 := by
      rintro _ ⟨x,hx,rfl⟩
      have hx' := interior_subset hx
      exact hg₂ _ ⟨hx'.1,hx'.2.le⟩
    have := interior_maximal hh (hgo _ isOpen_interior) (mem_image_of_mem g hq)
    rwa [interior_Ici] at this
  have aff (x y : Point N) (t : ℝ) : g (AffineMap.lineMap x y t) = (1-t)*g x+t*g y := by
    rw [g.apply_lineMap, AffineMap.lineMap_apply_ring]
  refine ⟨g, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    by_contra! hh
    obtain ⟨t, ht, hft⟩ := near_start (on_line_cts hf.1 hx hq'.1)
      (by simpa using hn : f (AffineMap.lineMap x q (0:ℝ)) < c)
    have hgt := hg₁ _ ⟨on_line hx hq'.1 (Ioo_subset_Icc_self ht), hft⟩
    rw [aff] at hgt
    exact hgt.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) hh) (mul_pos ht.1 hqp))
  · intro he
    apply le_antisymm _ (hg₂ _ ⟨hx,he.ge⟩)
    have hc : ContinuousOn (fun t : ℝ => -g (AffineMap.lineMap x p t)) (Icc 0 1) :=
      (g.continuous_of_finiteDimensional.comp AffineMap.lineMap_continuous).neg.continuousOn
    by_contra! hn
    obtain ⟨t, ht, hft⟩ := near_start hc (by simpa using neg_neg_of_pos hn : -g (AffineMap.lineMap x p (0:ℝ)) < 0)
    have hft' := (hf.2.1 x hx p hp'.1 (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2 (he ▸ hp'.2)
    rw [sub_sub_cancel] at hft'
    have hh := hg₁ (AffineMap.lineMap x p t) ⟨on_line hx hp'.1 (Ioo_subset_Icc_self ht), by rw [AffineMap.lineMap_apply_module, ← he]; exact hft'⟩
    linarith
  · intro hp0
    by_contra! hh
    have hc : ContinuousOn (fun t : ℝ => -f (AffineMap.lineMap x p t)) (Icc 0 1) := (on_line_cts hf.1 hx hp'.1).neg
    obtain ⟨t, ht, hft⟩ := near_start hc (by simpa using neg_lt_neg hp0 : -f (AffineMap.lineMap x p (0:ℝ)) < -c)
    have hgt := hg₂ _ ⟨on_line hx hp'.1 (Ioo_subset_Icc_self ht), by linarith⟩
    rw [aff] at hgt
    exact hgt.not_gt (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) hh) (mul_neg_of_pos_of_neg ht.1 hpn))

lemma vertex_interp {N : ℕ} (u : Option (Fin N) → ℝ) :
    ∃ h : AffineMap ℝ (Point N) ℝ, ∀ i, h (vertex i) = u i := by
  let l : Point N →ₗ[ℝ] ℝ := ∑ j : Fin N, (u (some j) - u none) • LinearMap.proj j
  refine ⟨l.toAffineMap + AffineMap.const ℝ (Point N) (u none), ?_⟩
  intro i
  change l (vertex i) + u none = u i
  cases i with
  | none => simp [vertex]
  | some i => simp [l, vertex, LinearMap.sum_apply, Pi.single_apply, mul_ite]

lemma top_sign {N : ℕ} {f : Point N → ℝ} {c : ℝ} (hf : Admissible f)
    (hlo : ∃ x ∈ simplex N, f x < c) (heq : ∃ x ∈ simplex N, f x = c)
    (hhi : ∀ x ∈ simplex N, f x ≤ c) :
    ∃ g : AffineMap ℝ (Point N) ℝ, SignAt f c g := by
  classical
  let B : Set (Point N) := range (@vertex N) ∩ {x | f x < c}
  let C : Set (Point N) := range (@vertex N) ∩ {x | c ≤ f x}
  have hBU : convexHull ℝ B ⊆ {x | x ∈ simplex N ∧ f x < c} :=
    convexHull_min (fun x ⟨⟨i, hi⟩, hx⟩ => ⟨hi ▸ vertex_mem i, hx⟩) (strict_sublevel hf c)
  have hCV : convexHull ℝ C ⊆ {x | x ∈ simplex N ∧ c ≤ f x} :=
    convexHull_min (fun x ⟨⟨i, hi⟩, hx⟩ => ⟨hi ▸ vertex_mem i, hx⟩) (superlevel hf c)
  have hBC : B ∪ C = range (@vertex N) := by
    ext x
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      exact (lt_or_ge (f x) c).elim (fun h' => Or.inl ⟨h,h'⟩) (fun h' => Or.inr ⟨h,h'⟩)
  have hBn : B.Nonempty := by
    by_contra h
    have H : convexHull ℝ C = simplex N := by rw [← simplex_hull N, ← hBC, not_nonempty_iff_eq_empty.mp h, empty_union]
    obtain ⟨x,hx,hx'⟩ := hlo
    exact hx'.not_ge (hCV (H.symm ▸ hx)).2
  have hCn : C.Nonempty := by
    by_contra h
    have H : convexHull ℝ B = simplex N := by rw [← simplex_hull N, ← hBC, not_nonempty_iff_eq_empty.mp h, union_empty]
    obtain ⟨x,hx,he⟩ := heq
    exact (hBU (H.symm ▸ hx)).2.ne he
  obtain ⟨g,hg⟩ := vertex_interp (fun i : Option (Fin N) => if f (vertex i) < c then (-1:ℝ) else 0)
  have hgB : convexHull ℝ B ⊆ {x | g x = -1} := by
    apply convexHull_min _ (aff_fiber g (-1))
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    exact (hg i).trans (if_pos hi)
  have hgC : convexHull ℝ C ⊆ {x | g x = 0} := by
    apply convexHull_min _ (aff_fiber g 0)
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    exact (hg i).trans (if_neg (not_lt_of_ge hi))
  refine ⟨g, fun x hx => ?_⟩
  have hx' : x ∈ convexJoin ℝ (convexHull ℝ B) (convexHull ℝ C) := by
    rwa [← convexHull_union hBn hCn, hBC, simplex_hull]
  obtain ⟨p,hp,q,hq,a,b,ha,hb,hab,rfl⟩ := mem_convexJoin.mp hx'
  have hp' := hBU hp
  have hq' := hCV hq
  have hqc : f q = c := le_antisymm (hhi q hq'.1) hq'.2
  have hb' : b = 1-a := by linarith
  subst b
  have hg' : g (a • p + (1-a) • q) = -a := by
    rw [aff_comb, (show g p = -1 from hgB hp), (show g q = 0 from hgC hq)]
    ring
  refine ⟨?_, ?_, fun H => ((hhi _ hx).not_gt H).elim⟩
  · intro H
    rw [hg']
    rcases ha.eq_or_lt with h | h
    · exfalso
      simp [← h, hqc] at H
    · exact neg_neg_of_pos h
  · intro H
    rw [hg']
    rcases ha.eq_or_lt with h | h
    · simp [← h]
    · exfalso
      rcases hb.eq_or_lt with h' | h'
      · have ha1 : a = 1 := by linarith
        exact hp'.2.ne (by simpa [ha1] using H)
      · have hseg := (hf.2.1 q hq'.1 p hp'.1 (1-a) ⟨h', by linarith⟩).2 (hqc ▸ hp'.2)
        rw [sub_sub_cancel, add_comm, H, hqc] at hseg
        exact (lt_irrefl _ hseg)

lemma pair_scale {N : ℕ} {D T : Set (Point N)} (hc : Convex ℝ D) (hTD : T ⊆ D) (hT : T.Finite)
    (g h : AffineMap ℝ (Point N) ℝ)
    (hs : ∀ x ∈ D, (0 ≤ h x → 0 < g x) ∧ (g x ≤ 0 → h x < 0)) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ T, a * h x < g x := by
  let A := insert 0 ((fun x => g x / h x) '' (T ∩ {x | g x ≤ 0}))
  let B := (fun x => g x / h x) '' (T ∩ {x | 0 < h x})
  have hA : A.Finite := ((hT.subset inter_subset_left).image _).insert _
  have hB : B.Finite := (hT.subset inter_subset_left).image _
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a < b := by
    intro a ha _ hb
    rcases hb with ⟨p,⟨hp,hbp⟩,rfl⟩
    have hp0 : 0 < h p := hbp
    have hp1 := (hs p (hTD hp)).1 hp0.le
    rcases (mem_insert_iff.mp ha) with rfl | ⟨q,⟨hq,hgq⟩,rfl⟩
    · exact div_pos hp1 hp0
    have hq0 := (hs q (hTD hq)).2 hgq
    set d := h p - h q with hd
    have hd0 : 0 < d := by rw [hd]; linarith
    let t := -h q/d
    have ht0 : 0 < t := div_pos (neg_pos.mpr hq0) hd0
    have ht1 : t < 1 := (div_lt_one hd0).2 (by rw [hd]; linarith)
    let z := AffineMap.lineMap q p t
    have hz : z ∈ D := by
      rw [show z = (1-t) • q + t • p from AffineMap.lineMap_apply_module _ _ _]
      exact hc (hTD hq) (hTD hp) (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    have ht' : t*d = -h q := (div_mul_cancel₀ _ hd0.ne')
    have hz0 : h z = 0 := by
      dsimp [z]
      rw [h.apply_lineMap, AffineMap.lineMap_apply_ring]
      rw [hd] at ht'
      nlinarith
    have hz1 := (hs z hz).1 hz0.ge
    dsimp [z] at hz1
    rw [g.apply_lineMap, AffineMap.lineMap_apply_ring] at hz1
    change g q / h q < g p / h p
    apply (lt_div_iff₀ hp0).2
    rw [div_mul_eq_mul_div, div_lt_iff_of_neg hq0]
    have hh : 0 < d * ((1-t)*g q+t*g p) := mul_pos hd0 hz1
    have htd : (1-t)*d = h p := by rw [hd] at ht' ⊢; nlinarith
    calc
      g p * h q = -(t*d)*g p := by rw [ht']; ring
      _ < ((1-t)*d)*g q := by nlinarith only [hh]
      _ = g q * h p := by rw [htd]; ring
  obtain ⟨a, ha, hb⟩ := hA.exists_between' hB hAB
  have ha0 : 0 < a := ha 0 (mem_insert _ _)
  refine ⟨a, ha0, fun x hx => ?_⟩
  rcases lt_trichotomy (h x) 0 with hn | he | hp
  · by_cases hg : g x ≤ 0
    · have hl := ha _ (mem_insert_of_mem _ ⟨x, ⟨hx,hg⟩, rfl⟩)
      exact (div_lt_iff_of_neg hn).1 hl
    · exact (mul_neg_of_pos_of_neg ha0 hn).trans (lt_of_not_ge hg)
  · rw [he, mul_zero]
    exact (hs x (hTD hx)).1 he.ge
  · exact (lt_div_iff₀ hp).1 (hb _ ⟨x,⟨hx,hp⟩,rfl⟩)

lemma family_scale {n : ℕ} {X : Type} (T : Set X) (g : Fin (n+1) → X → ℝ)
    (h : ∀ j : Fin n, ∃ a : ℝ, 0 < a ∧ ∀ x ∈ T, a * g j.succ x < g j.castSucc x) :
    ∃ c : Fin (n+1) → ℝ, (∀ j, 0 < c j) ∧ ∀ x ∈ T, StrictAnti (fun j => c j * g j x) := by
  choose d hd0 hd using h
  let c : Fin (n+1) → ℝ := Fin.induction 1 (fun j v => v * d j)
  have hc (j : Fin (n+1)) : 0 < c j := by
    induction j using Fin.induction with
    | zero => simp [c]
    | succ j ih => simpa only [c, Fin.induction_succ] using mul_pos ih (hd0 j)
  refine ⟨c, hc, fun x hx => Fin.strictAnti_iff_succ_lt.mpr (fun j => ?_)⟩
  have H := mul_lt_mul_of_pos_left (hd j x hx) (hc j.castSucc)
  simpa only [c, Fin.induction_succ, mul_assoc] using H

lemma test_facts {N : ℕ} {S : Finset (MarkedSet N)}
    (hs : ∀ p ∈ S, IsPolytope p.2 ∧ p.2 ⊆ simplex N ∧ p.1 ∈ p.2.extremePoints ℝ) :
    (testPoints S).Finite ∧ testPoints S ⊆ simplex N := by
  constructor
  · have H : {z | ∃ p ∈ S, z ∈ p.2.extremePoints ℝ} = ⋃ p ∈ (S : Set (MarkedSet N)), p.2.extremePoints ℝ := by
      ext z
      simp
    unfold testPoints
    rw [H]
    exact (poly_ext (simplex_poly N)).1.union (S.finite_toSet.biUnion (fun p hp => (poly_ext (hs p hp).1).1))
  · rintro z (h | ⟨p,hp,hz⟩)
    · exact h.1
    · exact (hs p hp).2.1 hz.1

lemma test_nonconst {N : ℕ} {f : Point N → ℝ} (hf : Admissible f) {S : Finset (MarkedSet N)} :
    ∃ x ∈ testPoints S, ∃ y ∈ testPoints S, f x ≠ f y := by
  by_contra! H
  obtain ⟨x,hx,y,hy,_,hxy⟩ := hf.2.2
  have hull := (poly_ext (simplex_poly N)).2
  have hne : ((simplex N).extremePoints ℝ).Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh, convexHull_empty] at hull
    exact (show x ∈ (∅ : Set (Point N)) from hull.symm ▸ hx).elim
  obtain ⟨v,hv⟩ := hne
  have HF : ∀ z ∈ simplex N, f z = f v := by
    intro z hz
    have h1 : convexHull ℝ ((simplex N).extremePoints ℝ) ⊆ {x | x ∈ simplex N ∧ f x ≤ f v} :=
      convexHull_min (fun w hw => ⟨hw.1,(H w (Or.inl hw) v (Or.inl hv)).le⟩) (sublevel hf _)
    have h2 : convexHull ℝ ((simplex N).extremePoints ℝ) ⊆ {x | x ∈ simplex N ∧ f v ≤ f x} :=
      convexHull_min (fun w hw => ⟨hw.1,(H w (Or.inl hw) v (Or.inl hv)).ge⟩) (superlevel hf _)
    exact le_antisymm (h1 (hull.symm ▸ hz)).2 (h2 (hull.symm ▸ hz)).2
  exact hxy ((HF x hx).trans (HF y hy).symm)

lemma ranks {N : ℕ} {f : Point N → ℝ} {T : Set (Point N)} (hT : T.Finite)
    (hn : ∃ x ∈ T, ∃ y ∈ T, f x ≠ f y) :
    ∃ (n : ℕ) (r : Point N → Fin (n+1)) (v : Fin (n+1) → ℝ),
      0 < n ∧ StrictMono v ∧ (∀ j, ∃ x ∈ T, r x = j) ∧ ∀ x ∈ T, v (r x) = f x := by
  classical
  let U := (hT.image f).toFinset
  have hU (z : ℝ) : z ∈ U ↔ z ∈ f '' T := (hT.image f).mem_toFinset
  have hm (x : Point N) (hx : x ∈ T) : f x ∈ U := (hU _).2 ⟨x,hx,rfl⟩
  have hc : 2 ≤ U.card := by
    by_contra! hh
    obtain ⟨x,hx,y,hy,hn⟩ := hn
    exact hn (Finset.card_le_one.mp (by omega : U.card ≤ 1) _ (hm x hx) _ (hm y hy))
  let n := U.card-1
  have he : U.card = n+1 := by dsimp [n]; omega
  let e := U.orderIsoOfFin he
  let r (x : Point N) : Fin (n+1) := if hx : x ∈ T then e.symm ⟨f x, hm x hx⟩ else 0
  let v (j : Fin (n+1)) : ℝ := e j
  have hr (x : Point N) (hx : x ∈ T) : v (r x) = f x := by simp [r,v,hx]
  refine ⟨n,r,v, by dsimp [n]; omega, fun i j h => e.strictMono h, ?_, hr⟩
  intro j
  obtain ⟨x,hx,hfx⟩ := (hU _).mp (e j).2
  refine ⟨x,hx,?_⟩
  apply (show StrictMono v from fun a b h => e.strictMono h).injective
  exact (hr x hx).trans hfx

lemma signs_scale {N n : ℕ} {S : Finset (MarkedSet N)}
    {f : Point N → ℝ} {r : Point N → Fin (n+1)} {v : Fin (n+1) → ℝ}
    (hf : Admissible f) (hn : 0 < n) (hv : StrictMono v) (hR : ∀ j, ∃ x ∈ testPoints S, r x = j)
    (hr : ∀ x ∈ testPoints S, v (r x) = f x) (ht : testPoints S ⊆ simplex N) : Feasible S r := by
  classical
  let one : Fin (n+1) := ⟨1, by omega⟩
  have ho : (0 : Fin (n+1)) < one := by change (0:ℕ) < 1; omega
  let c (j : Fin (n+1)) := if j = 0 then (v 0 + v one)/2 else v j
  have hc0 : v 0 < c 0 := by simp [c]; linarith [hv ho]
  have hc1 : c 0 < v one := by simp [c]; linarith [hv ho]
  have hc (j : Fin (n+1)) (hj : j ≠ 0) : c j = v j := if_neg hj
  have hm (j : Fin (n+1)) (hj : j ≠ 0) : one ≤ j := by
    have H : j.val ≠ 0 := fun h => hj (Fin.ext h)
    change 1 ≤ j.val
    omega
  have hmono : StrictMono c := by
    intro i j hij
    have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt hij)
    by_cases hi : i = 0
    · rw [hi, hc _ hj]
      exact hc1.trans_le (hv.monotone (hm _ hj))
    · rw [hc _ hi, hc _ hj]
      exact hv hij
  have het (j : Fin (n+1)) : ∃ x ∈ simplex N, f x = v j := by
    obtain ⟨x,hx,he⟩ := hR j
    exact ⟨x,ht hx, by rw [← he]; exact (hr x hx).symm⟩
  have hgs (j : Fin (n+1)) : ∃ g : AffineMap ℝ (Point N) ℝ, SignAt f (c j) g := by
    obtain ⟨x,hx,hfx⟩ := het 0
    by_cases hj : j = 0
    · subst j
      obtain ⟨y,hy,hfy⟩ := het one
      exact mid_sign hf ⟨x,hx,hfx ▸ hc0⟩ ⟨y,hy,hfy ▸ hc1⟩
    · rw [hc _ hj]
      have hlo : ∃ x ∈ simplex N, f x < v j := ⟨x,hx,hfx ▸ hv (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hj))⟩
      by_cases hhi : ∃ y ∈ simplex N, v j < f y
      · exact mid_sign hf hlo hhi
      · exact top_sign hf hlo (het j) (fun y hy => le_of_not_gt (fun H => hhi ⟨y,hy,H⟩))
  choose g hg using hgs
  have hscale (i j : Fin (n+1)) (hij : i < j) :
      ∃ a : ℝ, 0 < a ∧ ∀ x ∈ (simplex N).extremePoints ℝ, a * g j x < g i x := by
    apply pair_scale (simplex_conv N) (fun _ hx => hx.1) (poly_ext (simplex_poly N)).1
    intro x hx
    have H := hmono hij
    refine ⟨?_,?_⟩
    · intro h
      have hf' : c j ≤ f x := le_of_not_gt fun hh => h.not_gt ((hg j x hx).1 hh)
      exact (hg i x hx).2.2 (H.trans_le hf')
    · intro h
      have hf' : f x ≤ c i := le_of_not_gt fun hh => h.not_gt ((hg i x hx).2.2 hh)
      exact (hg j x hx).1 (hf'.trans_lt H)
  obtain ⟨d,hd0,hd⟩ := family_scale ((simplex N).extremePoints ℝ) (fun j x => g j x)
    (fun j => hscale j.castSucc j.succ (by simp [Fin.lt_def]))
  let h (j : Fin (n+1)) := d j • g j
  refine ⟨by omega, hR, h, ?_, fun x hx i j hij => hd x hx hij⟩
  intro x hx j
  have H := hg j x (ht hx)
  have he (hj : j.val = 0) : j = 0 := Fin.ext hj
  have hl (h : f x < c j) : (d j • g j) x < 0 := mul_neg_of_pos_of_neg (hd0 j) (H.1 h)
  have hp (h : c j < f x) : 0 < (d j • g j) x := mul_pos (hd0 j) (H.2.2 h)
  refine ⟨?_,?_,?_⟩
  · intro hj
    split_ifs with hj0
    · apply hl
      rw [← hr x hx, hj, he hj0]
      exact hc0
    · change d j * g j x = 0
      rw [H.2.1 (by rw [← hr x hx, hj, hc _ (fun h => hj0 (congrArg Fin.val h))]), mul_zero]
  · intro hj
    apply hl
    have hj' : j ≠ 0 := ne_of_gt ((Fin.zero_le (r x)).trans_lt hj)
    rw [← hr x hx, hc _ hj']
    exact hv hj
  · intro hj
    apply hp
    rw [← hr x hx]
    by_cases hj0 : j = 0
    · rw [hj0]
      exact hc1.trans_le (hv.monotone (hm _ (ne_of_gt (hj0 ▸ hj))))
    · rw [hc _ hj0]
      exact hv hj

lemma score_agree {N L : ℕ} {S : Finset (MarkedSet N)} {f : Point N → ℝ} {r : Point N → Fin L}
    (hs : ∀ p ∈ S, IsPolytope p.2 ∧ p.2 ⊆ simplex N ∧ p.1 ∈ p.2.extremePoints ℝ)
    (hf : Admissible f) (hr : ∀ x ∈ testPoints S, ∀ y ∈ testPoints S, r x ≤ r y ↔ f x ≤ f y) :
    score S (fun p => IsMaxOn f p.2 p.1) = score S (fun p => IsMaxOn r (p.2.extremePoints ℝ) p.1) := by
  classical
  unfold score
  congr 2
  apply Finset.filter_congr
  intro p hp
  obtain ⟨hP,hD,hX⟩ := hs p hp
  have ht (y : Point N) (hy : y ∈ p.2.extremePoints ℝ) : y ∈ testPoints S := Or.inr ⟨p,hp,hy⟩
  constructor
  · intro h y hy
    exact (hr y (ht _ hy) p.1 (ht _ hX)).2 (h hy.1)
  · intro h
    have H : convexHull ℝ (p.2.extremePoints ℝ) ⊆ {x | x ∈ simplex N ∧ f x ≤ f p.1} :=
      convexHull_min (fun y hy => ⟨hD hy.1,(hr y (ht _ hy) p.1 (ht _ hX)).1 (h hy)⟩) (sublevel hf _)
    rw [(poly_ext hP).2] at H
    exact fun y hy => (H hy).2

lemma forward {N : ℕ} (S : Finset (MarkedSet N))
    (hs : ∀ p ∈ S, IsPolytope p.2 ∧ p.2 ⊆ simplex N ∧ p.1 ∈ p.2.extremePoints ℝ)
    {f : Point N → ℝ} (hf : Admissible f) :
    ∃ (L : ℕ) (r : Point N → Fin L), Feasible S r ∧
      score S (fun p => IsMaxOn f p.2 p.1) = score S (fun p => IsMaxOn r (p.2.extremePoints ℝ) p.1) := by
  obtain ⟨htf,ht⟩ := test_facts hs
  obtain ⟨n,r,v,hn,hv,hR,hr⟩ := ranks htf (test_nonconst hf)
  refine ⟨n+1,r,signs_scale hf hn hv hR hr ht,score_agree hs hf ?_⟩
  intro x hx y hy
  rw [← hr x hx, ← hr y hy]
  exact hv.le_iff_le.symm

noncomputable def band (a b : ℝ) : ℝ := max 0 (min 1 (a / (a-b)))
lemma band_mem (a b : ℝ) : band a b ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma band_zero {a b : ℝ} (h : b < a) (ha : a ≤ 0) : band a b = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ha (sub_pos.mpr h).le))
lemma band_one {a b : ℝ} (h : b < a) (hb : 0 ≤ b) : band a b = 1 := by
  unfold band
  rw [min_eq_left ((le_div_iff₀ (sub_pos.mpr h)).2 (by linarith)), max_eq_right zero_le_one]
lemma band_cut {a b s : ℝ} (h : b < a) (hs : s ∈ Icc 0 1) :
    ((1-s)*a+s*b < 0 → band a b ≤ s ∧ (0 < s → band a b < s)) ∧
    ((1-s)*a+s*b = 0 → band a b = s) ∧
    (0 < (1-s)*a+s*b → s ≤ band a b ∧ (s < 1 → s < band a b)) := by
  have hd := sub_pos.mpr h
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    have hd' : a/(a-b) < s := (div_lt_iff₀ hd).2 (by nlinarith)
    exact ⟨max_le hs.1 ((min_le_right _ _).trans hd'.le), fun hp => max_lt hp ((min_le_right _ _).trans_lt hd')⟩
  · intro hz
    have he : a/(a-b) = s := (div_eq_iff hd.ne').2 (by nlinarith)
    simp [band, he, min_eq_right hs.2, max_eq_right hs.1]
  · intro hp
    have hd' : s < a/(a-b) := (lt_div_iff₀ hd).2 (by nlinarith)
    exact ⟨(le_min hs.2 hd'.le).trans (le_max_right _ _), fun hs' => (lt_min hs' hd').trans_le (le_max_right _ _)⟩

noncomputable def profile {n : ℕ} (a : Fin (n+1) → ℝ) : ℝ :=
  ∑ j : Fin n, band (a j.castSucc) (a j.succ)
lemma profile_nonneg {n : ℕ} (a : Fin (n+1) → ℝ) : 0 ≤ profile a :=
  Finset.sum_nonneg fun _ _ => (band_mem _ _).1
lemma profile_zero {n : ℕ} {a : Fin (n+1) → ℝ} (ha : StrictAnti a) (h0 : a 0 ≤ 0) : profile a = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact band_zero (ha (by simp [Fin.lt_def])) ((ha.antitone (Fin.zero_le _)).trans h0)

lemma profile_cut {n : ℕ} {a : Fin (n+1) → ℝ} (ha : StrictAnti a) (hl : a (Fin.last n) ≤ 0)
    (i : Fin n) {s : ℝ} (hs : s ∈ Icc 0 1) (hs0 : 0 < s) :
    let q := (1-s)*a i.castSucc+s*a i.succ
    let k := ∑ j : Fin n, if j < i then (1:ℝ) else if j = i then s else 0
    (q < 0 → profile a < k) ∧ (q = 0 → profile a = k) ∧ (0 < q → k < profile a) := by
  classical
  dsimp only
  let q := (1-s)*a i.castSucc+s*a i.succ
  have hb (j : Fin n) : a j.succ < a j.castSucc := ha (by simp [Fin.lt_def])
  have hi := hb i
  have hq₁ : a i.succ ≤ q := by dsimp [q]; nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hi.le)]
  have hq₂ : q ≤ a i.castSucc := by dsimp [q]; nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hi.le)]
  have hbefore (hq : 0 ≤ q) (j : Fin n) (hj : j < i) : band (a j.castSucc) (a j.succ) = 1 := by
    apply band_one (hb j)
    have H : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      have hh : j.val < i.val := hj
      omega
    exact hq.trans (hq₂.trans (ha.antitone H))
  have hafter (hq : q ≤ 0) (j : Fin n) (hj : i < j) : band (a j.castSucc) (a j.succ) = 0 := by
    apply band_zero (hb j)
    have H : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      have hh : i.val < j.val := hj
      omega
    exact (ha.antitone H).trans (hq₁.trans hq)
  have hc := band_cut hi hs
  let w (j : Fin n) : ℝ := if j < i then 1 else if j = i then s else 0
  have wi : w i = s := by simp [w]
  have wb (j : Fin n) (h : j < i) : w j = 1 := if_pos h
  have wa (j : Fin n) (h : i < j) : w j = 0 := by simp only [w, if_neg h.not_gt, if_neg h.ne']
  change (q < 0 → profile a < ∑ j, w j) ∧ (q = 0 → profile a = ∑ j, w j) ∧ (0 < q → (∑ j, w j) < profile a)
  unfold profile
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    apply Finset.sum_lt_sum
    · intro j _
      rcases lt_trichotomy j i with hj | he | hj
      · rw [wb _ hj]; exact (band_mem _ _).2
      · subst j; rw [wi]; exact (hc.1 hn).1
      · rw [wa _ hj, hafter hn.le j hj]
    · exact ⟨i, Finset.mem_univ _, wi.symm ▸ (hc.1 hn).2 hs0⟩
  · intro hz
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy j i with hj | he | hj
    · rw [wb _ hj, hbefore hz.ge j hj]
    · subst j; rw [wi]; exact hc.2.1 hz
    · rw [wa _ hj, hafter hz.le j hj]
  · intro hp
    apply Finset.sum_lt_sum
    · intro j _
      rcases lt_trichotomy j i with hj | he | hj
      · rw [wb _ hj, hbefore hp.le j hj]
      · subst j; rw [wi]; exact (hc.2.2 hp).1
      · rw [wa _ hj]; exact (band_mem _ _).1
    · rcases hs.2.lt_or_eq with hs' | hs'
      · exact ⟨i, Finset.mem_univ _, wi.symm ▸ (hc.2.2 hp).2 hs'⟩
      · have hpos : 0 < a i.succ := by simpa [q, hs'] using hp
        have hil : i.succ ≠ Fin.last n := by
          intro he
          rw [he] at hpos
          exact hl.not_gt hpos
        have hin : i.val + 1 < n := by
          by_contra! hn
          exact hil (Fin.ext (by have hi0 := i.isLt; simp; omega))
        let j : Fin n := ⟨i.val+1, hin⟩
        have hj : i < j := by change i.val < i.val+1; omega
        have hjp : 0 < a j.castSucc := hpos
        refine ⟨j, Finset.mem_univ _, ?_⟩
        rw [wa _ hj]
        exact lt_max_of_lt_right (lt_min zero_lt_one (div_pos hjp (sub_pos.mpr (hb j))))

lemma pred_exists {n : ℕ} {k : Fin (n+1)} (h : k ≠ 0) : ∃ j : Fin n, j.succ = k := by
  have hk : k.val ≠ 0 := fun he => h (Fin.ext he)
  refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩, Fin.ext ?_⟩
  change k.val - 1 + 1 = k.val
  omega
lemma profile_bracket {n : ℕ} {a : Fin (n+1) → ℝ}
    (hl : a (Fin.last n) ≤ 0) (h0 : 0 < a 0) :
    ∃ (i : Fin n) (s : ℝ), s ∈ Icc 0 1 ∧ 0 < s ∧ (1-s)*a i.castSucc+s*a i.succ = 0 := by
  classical
  let P := Finset.univ.filter (fun j : Fin (n+1) => a j ≤ 0)
  have hmem (j : Fin (n+1)) : j ∈ P ↔ a j ≤ 0 := by simp [P]
  let k := P.min' ⟨Fin.last n, (hmem _).2 hl⟩
  have hk : a k ≤ 0 := (hmem _).1 (Finset.min'_mem _ _)
  have hne : k ≠ 0 := by intro he; exact h0.not_ge (he ▸ hk)
  obtain ⟨i, hi⟩ := pred_exists hne
  have hil : i.castSucc < k := by rw [← hi]; simp [Fin.lt_def]
  have hap : 0 < a i.castSucc := by
    by_contra! H
    exact hil.not_ge (Finset.min'_le _ _ ((hmem _).2 H))
  have han : a i.succ ≤ 0 := hi ▸ hk
  let s := a i.castSucc / (a i.castSucc-a i.succ)
  have hd : 0 < a i.castSucc-a i.succ := sub_pos.mpr (han.trans_lt hap)
  have hsp : 0 < s := div_pos hap hd
  have hs1 : s ≤ 1 := (div_le_one hd).2 (by linarith)
  refine ⟨i,s,⟨hsp.le,hs1⟩,hsp,?_⟩
  have H : s*(a i.castSucc-a i.succ) = a i.castSucc := div_mul_cancel₀ _ hd.ne'
  nlinarith

lemma comp_sign {q y k : ℝ} (h : (q < 0 → y < k) ∧ (q = 0 → y = k) ∧ (0 < q → k < y)) :
    (y < k ↔ q < 0) ∧ (y = k ↔ q = 0) ∧ (k < y ↔ 0 < q) := by
  rcases lt_trichotomy q 0 with hn | he | hp
  · simp [hn, hn.ne, not_lt_of_ge hn.le, h.1 hn, (h.1 hn).ne, not_lt_of_ge (h.1 hn).le]
  · simp [he, h.2.1 he]
  · simp [hp, hp.ne', not_lt_of_ge hp.le, h.2.2 hp, (h.2.2 hp).ne', not_lt_of_ge (h.2.2 hp).le]
lemma profile_cont {N n : ℕ} {D : Set (Point N)} (h : Fin (n+1) → AffineMap ℝ (Point N) ℝ)
    (hm : ∀ x ∈ D, StrictAnti (fun j => h j x)) : ContinuousOn (fun x => profile (fun j => h j x)) D := by
  unfold profile
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  have hc (i : Fin (n+1)) := (h i).continuous_of_finiteDimensional.continuousOn (s := D)
  unfold band
  refine ContinuousOn.sup continuousOn_const (ContinuousOn.inf continuousOn_const
      ((hc j.castSucc).div ((hc j.castSucc).sub (hc j.succ)) ?_))
  intro x hx
  exact (sub_pos.mpr (hm x hx (show j.castSucc < j.succ by simp [Fin.lt_def]))).ne'

lemma reconstruct {N n : ℕ} (h : Fin (n+1) → AffineMap ℝ (Point N) ℝ)
    (hm : ∀ x ∈ simplex N, StrictAnti (fun j => h j x)) (hl : ∀ x ∈ simplex N, h (Fin.last n) x ≤ 0)
    (hneg : ∃ x ∈ simplex N, h 0 x ≤ 0) (hpos : ∃ x ∈ simplex N, 0 < h 0 x) :
    ∃ f : Point N → ℝ, Admissible f ∧ (∀ x ∈ simplex N, h 0 x ≤ 0 → f x = 0) ∧
      ∀ i : Fin n, ∃ k : ℝ, ∀ x ∈ simplex N,
        (h i.succ x < 0 → f x < k) ∧ (h i.succ x = 0 → f x = k) ∧ (0 < h i.succ x → k < f x) := by
  let f (x : Point N) := profile (fun j => h j x)
  have hnon (x : Point N) : 0 ≤ f x := profile_nonneg _
  have hzero (x : Point N) (hx : x ∈ simplex N) (h0 : h 0 x ≤ 0) : f x = 0 := profile_zero (hm x hx) h0
  have hroot (x : Point N) (hx : x ∈ simplex N) (h0 : 0 < h 0 x) :
      0 < f x ∧ ∃ g : AffineMap ℝ (Point N) ℝ, g x = 0 ∧
        ∀ y ∈ simplex N, (f y < f x ↔ g y < 0) ∧ (f y = f x ↔ g y = 0) := by
    obtain ⟨i,s,hs,hs0,he⟩ := profile_bracket (a := fun j => h j x) (hl x hx) h0
    let k := ∑ j : Fin n, if j < i then (1:ℝ) else if j = i then s else 0
    have hk : 0 < k := by
      apply Finset.sum_pos'
      · intro j _; split_ifs <;> linarith
      · exact ⟨i, Finset.mem_univ _, by simpa using hs0⟩
    let g := (1-s) • h i.castSucc + s • h i.succ
    have H (y : Point N) (hy : y ∈ simplex N) :
        (g y < 0 → f y < k) ∧ (g y = 0 → f y = k) ∧ (0 < g y → k < f y) := profile_cut (hm y hy) (hl y hy) i hs hs0
    have he' : g x = 0 := he
    have hxk := (H x hx).2.1 he'
    refine ⟨hxk.symm ▸ hk, g, he', fun y hy => ?_⟩
    rw [hxk]
    exact ⟨(comp_sign (H y hy)).1,(comp_sign (H y hy)).2.1⟩
  have hzero' (x : Point N) (hx : x ∈ simplex N) (hh : f x = 0) : h 0 x ≤ 0 :=
    le_of_not_gt fun h0 => ((hroot x hx h0).1).ne' hh
  refine ⟨f, ⟨profile_cont h hm, ?_, ?_⟩, hzero, ?_⟩
  · intro x hx y hy t ht
    let z := t • x + (1-t) • y
    have hT : 0 < 1-t := sub_pos.mpr ht.2
    have hz : z ∈ simplex N := simplex_conv N hx hy ht.1.le hT.le (by ring)
    by_cases h0 : h 0 x ≤ 0
    · have hfx := hzero x hx h0
      constructor
      · intro he
        have hgy := hzero' y hy (he.symm.trans hfx)
        have hgz : h 0 z ≤ 0 := by
          rw [show h 0 z = t*h 0 x+(1-t)*h 0 y from aff_comb _ _ _ _]
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.1.le h0) (mul_nonpos_of_nonneg_of_nonpos hT.le hgy)
        exact hfx.trans (hzero z hz hgz).symm
      · intro HH
        rw [hfx] at HH
        exact ((hnon y).not_gt HH).elim
    · obtain ⟨_,g,hgx,H⟩ := hroot x hx (lt_of_not_ge h0)
      have ha := aff_comb g x y t
      change g z = _ at ha
      rw [hgx, mul_zero, zero_add] at ha
      constructor
      · intro he
        have hgy := (H y hy).2.1 he.symm
        exact ((H z hz).2.2 (by rw [ha,hgy,mul_zero])).symm
      · intro he
        have hgy := (H y hy).1.1 he
        exact (H z hz).1.2 (ha ▸ mul_neg_of_pos_of_neg hT hgy)
  · obtain ⟨x,hx,hx0⟩ := hneg
    obtain ⟨y,hy,hy0⟩ := hpos
    have hh : f x ≠ f y := by rw [hzero x hx hx0]; exact (hroot y hy hy0).1.ne
    exact ⟨x,hx,y,hy,fun he => hh (congrArg f he),hh⟩
  · intro i
    refine ⟨∑ j : Fin n, if j < i then (1:ℝ) else if j = i then 1 else 0, ?_⟩
    intro x hx
    simpa only [sub_self, zero_mul, one_mul, zero_add] using
      profile_cut (hm x hx) (hl x hx) i (s := 1) ⟨zero_le_one, le_rfl⟩ zero_lt_one

lemma backward {N L : ℕ} (S : Finset (MarkedSet N))
    (hs : ∀ p ∈ S, IsPolytope p.2 ∧ p.2 ⊆ simplex N ∧ p.1 ∈ p.2.extremePoints ℝ)
    {r : Point N → Fin L} (hr : Feasible S r) :
    ∃ f : Point N → ℝ, Admissible f ∧
      score S (fun p => IsMaxOn f p.2 p.1) = score S (fun p => IsMaxOn r (p.2.extremePoints ℝ) p.1) := by
  have ht := (test_facts hs).2
  have hull := (poly_ext (simplex_poly N)).2
  obtain ⟨hL,hR,h,hTest,hh⟩ := hr
  cases L with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    have hm (x : Point N) (hx : x ∈ simplex N) : StrictAnti (fun j => h j x) := by
      intro i j hij
      have H : convexHull ℝ ((simplex N).extremePoints ℝ) ⊆ {x | h j x < h i x} :=
        convexHull_min (fun v hv => hh v hv i j hij) (aff_lt_conv _ _)
      exact H (hull.symm ▸ hx)
    have hl (x : Point N) (hx : x ∈ simplex N) : h (Fin.last n) x ≤ 0 := by
      have H : convexHull ℝ ((simplex N).extremePoints ℝ) ⊆ {x | h (Fin.last n) x ≤ (AffineMap.const ℝ (Point N) 0) x} := by
        refine convexHull_min (fun v hv => ?_) (aff_le_conv _ _)
        have hv' := hTest v (Or.inl hv) (Fin.last n)
        rcases (Fin.le_last (r v)).lt_or_eq with hlt | he
        · exact (hv'.2.1 hlt).le
        · have HH : h (Fin.last n) v = 0 := by simpa [show n ≠ 0 by omega] using hv'.1 he
          exact HH.le
      exact H (hull.symm ▸ hx)
    obtain ⟨x,hx,hx0⟩ := hR 0
    obtain ⟨y,hy,hy1⟩ := hR (Fin.last n)
    have hneg (z : Point N) (hz : z ∈ testPoints S) (h0 : r z = 0) : h 0 z ≤ 0 := by
      have HH : h 0 z < 0 := by simpa using (hTest z hz 0).1 h0
      exact HH.le
    have hpos : 0 < h 0 y := (hTest y hy 0).2.2 (by rw [hy1]; change 0 < n; exact hn)
    obtain ⟨f,hf,hf0,hcmp⟩ := reconstruct h hm hl ⟨x,ht hx,hneg x hx hx0⟩ ⟨y,ht hy,hpos⟩
    refine ⟨f,hf,score_agree hs hf (fun a ha b hb => ?_)⟩
    have hlt (x : Point N) (hx : x ∈ testPoints S) (y : Point N) (hy : y ∈ testPoints S) (hxy : r x < r y) : f x < f y := by
      have hn : (r y).val ≠ 0 := by have H : (r x).val < (r y).val := hxy; omega
      obtain ⟨i,hi⟩ := pred_exists (fun he => hn (congrArg Fin.val he))
      obtain ⟨k,H⟩ := hcmp i
      have he : h i.succ y = 0 := by simpa [hi,hn] using (hTest y hy (r y)).1 rfl
      rw [(H y (ht hy)).2.1 he]
      exact (H x (ht hx)).1 ((hTest x hx _).2.1 (hi.symm ▸ hxy))
    have heq (hrab : r a = r b) : f a = f b := by
      by_cases h0 : r b = 0
      · rw [hf0 a (ht ha) (hneg a ha (hrab.trans h0)), hf0 b (ht hb) (hneg b hb h0)]
      · have hn : (r b).val ≠ 0 := fun he => h0 (Fin.ext he)
        obtain ⟨i,hi⟩ := pred_exists h0
        obtain ⟨k,H⟩ := hcmp i
        have hea : h i.succ a = 0 := by simpa [hi,hn] using (hTest a ha (r b)).1 hrab
        have heb : h i.succ b = 0 := by simpa [hi,hn] using (hTest b hb (r b)).1 rfl
        exact ((H a (ht ha)).2.1 hea).trans ((H b (ht hb)).2.1 heb).symm
    rcases lt_trichotomy (r a) (r b) with hab | hab | hab
    · exact iff_of_true hab.le (hlt a ha b hb hab).le
    · exact iff_of_true hab.le (heq hab).le
    · exact iff_of_false hab.not_ge (hlt b hb a ha hab).not_ge

end OMA.MO298732

open OMA.MO298732

theorem OMA.solution : type_of% @OMA.S_mo_298732.main := by
  intro N M S K _ hs _
  have he : {k : ℤ | ∃ f : Point N → ℝ, Admissible f ∧ k = score S (fun p => IsMaxOn f p.2 p.1)} =
        {k : ℤ | ∃ (L : ℕ) (r : Point N → Fin L), Feasible S r ∧ k = score S (fun p => IsMaxOn r (p.2.extremePoints ℝ) p.1)} := by
    ext k
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact forward S hs hf
    · rintro ⟨L,r,hr,rfl⟩
      obtain ⟨f,hf,he⟩ := backward S hs hr
      exact ⟨f,hf,he.symm⟩
  rw [he]
