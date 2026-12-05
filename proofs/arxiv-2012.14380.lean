import OMAStatements.S_arxiv_2012_14380

namespace PolyRef
open OMA.S_arxiv_2012_14380 Classical Set
variable {D : ℕ}
abbrev E (D : ℕ) := Fin D → ℝ

lemma separate_hull {s : Finset (E D)} {x : E D} (h : x ∉ convexHull ℝ (s : Set (E D))) :
    ∃ f : E D →ₗ[ℝ] ℝ, ∀ y ∈ convexHull ℝ (s : Set (E D)), f x < f y := by
  obtain ⟨f, c, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (s.finite_toSet.isClosed_convexHull ℝ) h
  exact ⟨f.toLinearMap, fun y hy => h1.trans (h2 y hy)⟩

lemma separate {s : Finset (E D)} {x : E D} (h : x ∉ convexHull ℝ (s : Set (E D))) :
    ∃ f : E D →ₗ[ℝ] ℝ, ∀ y ∈ s, f x < f y := by
  obtain ⟨f,hf⟩ := separate_hull h
  exact ⟨f,fun y hy => hf y (subset_convexHull ℝ _ hy)⟩

lemma strict_hull {t : Finset (E D)} {v w : E D} {g : E D →ₗ[ℝ] ℝ}
    (hv : v ∈ t) (hg : ∀ z ∈ convexHull ℝ ((t.erase v : Finset (E D)) : Set (E D)), g v < g z)
    (hw : w ∈ convexHull ℝ (t : Set (E D))) (hne : w ≠ v) : g v < g w := by
  have he : (t : Set (E D)) = insert v (↑(t.erase v) : Set (E D)) := by
    rw [← Finset.coe_insert, Finset.insert_erase hv]
  by_cases h : (t.erase v).Nonempty
  · rw [he, convexHull_insert (show (↑(t.erase v) : Set (E D)).Nonempty from h)] at hw
    obtain ⟨x,hx,y,hy,hs⟩ := mem_convexJoin.mp hw
    obtain ⟨a,b,ha,hb,hab,heq⟩ := hs
    have hx' : x = v := hx
    subst x
    have hb' : 0 < b := by
      by_contra! hh
      have hb0 : b = 0 := le_antisymm hh hb
      have ha1 : a = 1 := by linarith
      exact hne (by simpa [hb0,ha1] using heq.symm)
    rw [← heq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hp := mul_pos hb' (sub_pos.mpr (hg y hy))
    linear_combination hp - (g v) * hab
  · rw [Finset.not_nonempty_iff_eq_empty.mp h] at he
    rw [he] at hw
    simp at hw
    exact (hne hw).elim

lemma extract (s : Finset (E D)) : ∃ t ⊆ s, Vertices t ∧
    convexHull ℝ (t : Set (E D)) = convexHull ℝ (s : Set (E D)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : Vertices s
    · exact ⟨s, le_rfl, h, rfl⟩
    · unfold Vertices at h
      push Not at h
      obtain ⟨x,hx,hmem⟩ := h
      obtain ⟨t,ht,hv,heq⟩ := ih (s.erase x) (Finset.erase_ssubset hx)
      refine ⟨t,ht.trans (Finset.erase_subset _ _),hv,heq.trans ?_⟩
      refine le_antisymm (convexHull_mono (by simp)) (convexHull_min ?_ (convex_convexHull ℝ _))
      intro y hy
      by_cases he : y = x
      · rwa [he]
      · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨he,hy⟩)

lemma span_dir {s : Finset (E D)} {x : E D} (hx : x ∈ s) :
    vectorSpan ℝ (s : Set (E D)) = Submodule.span ℝ ((fun y : E D => y - x) '' ((s.erase x : Finset (E D)) : Set (E D))) := by
  rw [vectorSpan_eq_span_vsub_finset_right_ne ℝ hx, Finset.coe_image]
  rfl

lemma diff_mem {s : Finset (E D)} {x y : E D} (hx : x ∈ s) (hy : y ∈ s) :
    y-x ∈ vectorSpan ℝ (s : Set (E D)) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ (s : Set (E D)) from hx)]
  exact Submodule.subset_span ⟨y,hy,rfl⟩

lemma card_dim {s : Finset (E D)} (hs : s.Nonempty) : dimension s + 1 ≤ s.card := by
  obtain ⟨x,hx⟩ := hs
  unfold dimension
  rw [span_dir hx]
  have h := finrank_span_finset_le_card (R := ℝ) ((s.erase x).image (fun y => y - x))
  rw [Set.finrank, Finset.coe_image] at h
  have h' := Finset.card_image_le (s := s.erase x) (f := fun y => y - x)
  rw [Finset.card_erase_of_mem hx] at h'
  have hp := Finset.card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
  omega

lemma pair_edge {s : Finset (E D)} {x y : E D} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (f : E D →ₗ[ℝ] ℝ) (he : f y = f x)
    (hp : ∀ z ∈ s, z ≠ x → z ≠ y → f x < f z) : edge s x y := by
  refine ⟨hne, ?_, f, f x, ?_⟩
  · simpa [Finset.insert_subset_iff] using And.intro hx hy
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton, not_or]
    exact ⟨fun h => h.elim (fun hh => hh.symm ▸ rfl) (fun hh => hh.symm ▸ he),fun h => hp z hz h.1 h.2⟩

noncomputable def nbr (s : Finset (E D)) (x : E D) : Finset (E D) :=
  s.filter (fun y => edge s x y)

set_option maxHeartbeats 1000000 in
lemma degree {s : Finset (E D)} (hs : Vertices s) {x : E D} (hx : x ∈ s) :
    dimension s ≤ (nbr s x).card := by
  obtain ⟨f,hf⟩ := separate (hs x hx)
  let a (y : E D) := f y - f x
  let u (y : E D) := (a y)⁻¹ • (y-x)
  have ha (y) (hy : y ∈ s.erase x) : 0 < a y := sub_pos.mpr (hf y hy)
  have hu (y) (hy : y ∈ s.erase x) : a y • u y = y-x := by
    simp [u, smul_smul, ne_of_gt (ha y hy)]
  have hin (y z) (hy : y ∈ s.erase x) (hz : z ∈ s.erase x) (he : u y = u z)
      (hle : a y ≤ a z) : y = z := by
    by_contra hne
    let r := a y / a z
    have hr0 : 0 ≤ r := div_nonneg (ha y hy).le (ha z hz).le
    have hr1 : r ≤ 1 := (div_le_iff₀ (ha z hz)).mpr (by simpa using hle)
    have hr : r * a z = a y := div_mul_cancel₀ _ (ha z hz).ne'
    have hye : y = (1-r) • x + r • z := by
      calc
        y = x + (y-x) := by abel
        _ = x + a y • u z := by rw [← hu y hy, he]
        _ = x + (r * a z) • u z := by rw [hr]
        _ = x + r • (z-x) := by rw [← smul_smul, hu z hz]
        _ = _ := by module
    apply hs y (Finset.mem_of_mem_erase hy)
    have hxm : x ∈ s.erase y := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hy).symm,hx⟩
    have hzm : z ∈ s.erase y := Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_of_mem_erase hz⟩
    apply (congrArg (fun v => v ∈ convexHull ℝ (↑(s.erase y) : Set (E D))) hye).mpr
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hxm) (subset_convexHull ℝ _ hzm)
      (sub_nonneg.mpr hr1) hr0 (by ring)
  let S := (s.erase x).image u
  obtain ⟨t,ht,hv,hHull⟩ := extract S
  have hedge (y) (hy : y ∈ s.erase x) (hy' : u y ∈ t) : y ∈ nbr s x := by
    obtain ⟨g,hg⟩ := separate_hull (hv _ hy')
    let l := g - (g (u y)) • f
    have hl (z) (hz : z ∈ s.erase x) : l z - l x = a z * (g (u z) - g (u y)) := by
      have hh := congrArg g (hu z hz)
      simp only [map_smul, map_sub, smul_eq_mul] at hh
      have hh' : a z = f z - f x := rfl
      simp only [l, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      nlinarith only [hh, congrArg (fun b => b * g (u y)) hh']
    refine Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy,?_⟩
    apply pair_edge hx (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm l
    · have hh := hl y hy
      linarith
    · intro z hz hzx hzy
      have hz' : z ∈ s.erase x := Finset.mem_erase.mpr ⟨hzx,hz⟩
      have hne : u z ≠ u y := by
        intro he
        rcases le_total (a z) (a y) with hle | hle
        · exact hzy (hin z y hz' hy he hle)
        · exact hzy (hin y z hy hz' he.symm hle).symm
      have hm : u z ∈ convexHull ℝ (t : Set (E D)) := by
        rw [hHull]
        exact subset_convexHull ℝ _ (Finset.mem_image_of_mem _ hz')
      have hg' := strict_hull hy' hg hm hne
      linarith only [hl z hz', mul_pos (ha z hz') (sub_pos.mpr hg')]
  have hcard : t.card ≤ (nbr s x).card := by
    calc
      t.card ≤ ((nbr s x).image u).card := by
        apply Finset.card_le_card
        intro v hvt
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (ht hvt)
        exact Finset.mem_image_of_mem _ (hedge y hy hvt)
      _ ≤ _ := Finset.card_image_le
  have hspan : vectorSpan ℝ (s : Set (E D)) ≤ Submodule.span ℝ (t : Set (E D)) := by
    rw [span_dir hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change y - x ∈ Submodule.span ℝ (t : Set (E D))
    rw [← hu y hy]
    apply Submodule.smul_mem
    have hsub : convexHull ℝ (t : Set (E D)) ⊆ (Submodule.span ℝ (t : Set (E D)) : Set (E D)) :=
      convexHull_min Submodule.subset_span (Submodule.convex _)
    apply hsub
    rw [hHull]
    exact subset_convexHull ℝ _ (Finset.mem_image_of_mem _ hy)
  exact (Submodule.finrank_mono hspan).trans ((finrank_span_finset_le_card (R := ℝ) t).trans hcard)

lemma sep_sub (U : Submodule ℝ (E D)) (z : E D) (h : z ∉ U) :
    ∃ f : E D →ₗ[ℝ] ℝ, U ≤ f.ker ∧ 0 < f z := by
  let b := Module.Free.chooseBasis ℝ (E D ⧸ U)
  have hz : b.repr (U.mkQ z) ≠ 0 := by
    intro he
    have hz' : U.mkQ z = 0 := b.repr.injective (by simpa using he)
    exact h (by simpa using hz')
  have he : ∃ i, b.repr (U.mkQ z) i ≠ 0 := by
    by_contra! hh
    exact hz (Finsupp.ext (by simpa using hh))
  obtain ⟨i,hi⟩ := he
  let l := (Finsupp.lapply i).comp (b.repr.toLinearMap.comp U.mkQ)
  have hl : U ≤ l.ker := by
    intro v hv
    have hq : U.mkQ v = 0 := by simpa using hv
    simp [l,hq]
  rcases lt_or_gt_of_ne (show l z ≠ 0 from hi) with hh | hh
  · exact ⟨-l, fun v hv => by simpa using hl hv, by simpa using hh⟩
  · exact ⟨l,hl,hh⟩

lemma face_dim {s t : Finset (E D)} (h : face s t) (ht : t.Nonempty) (hproper : t ≠ s) :
    dimension t < dimension s := by
  obtain ⟨hst,f,c,hf⟩ := h
  obtain ⟨x,hx⟩ := ht
  have hne : (s \ t).Nonempty := Finset.sdiff_nonempty.mpr (fun hh => hproper (le_antisymm hst hh))
  obtain ⟨y,hy⟩ := hne
  obtain ⟨hys,hyt⟩ := Finset.mem_sdiff.mp hy
  have htker : vectorSpan ℝ (t : Set (E D)) ≤ f.ker := by
    rw [span_dir hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    change f (z-x) = 0
    rw [map_sub,(hf z (hst (Finset.mem_of_mem_erase hz))).1 (Finset.mem_of_mem_erase hz), (hf x (hst hx)).1 hx, sub_self]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (vectorSpan_mono ℝ hst) ?_
  intro he
  have hmem := diff_mem (hst hx) hys
  rw [← he] at hmem
  have heq : f (y-x) = 0 := htker hmem
  rw [map_sub,(hf x (hst hx)).1 hx] at heq
  linarith [(hf y hys).2 hyt]

lemma empty_dim : dimension (∅ : Finset (E D)) = 0 := by
  unfold dimension
  rw [Finset.coe_empty,vectorSpan_empty,finrank_bot]

lemma sing_dim (x : E D) : dimension ({x} : Finset (E D)) = 0 := by
  unfold dimension
  rw [Finset.coe_singleton,vectorSpan_singleton,finrank_bot]

set_option maxHeartbeats 2000000 in
lemma facet {s : Finset (E D)} (hs : Vertices s) (hds : 0 < dimension s) :
    ∃ t : Finset (E D), t.Nonempty ∧ face s t ∧ dimension t + 1 = dimension s := by
  have hsn : s.Nonempty := by
    by_contra! h
    rw [h,empty_dim] at hds
    omega
  obtain ⟨x₀,hx₀⟩ := hsn
  obtain ⟨f₀,hf₀⟩ := separate (hs x₀ hx₀)
  let ts := s.powerset.filter (fun t => t.Nonempty ∧ face s t ∧ dimension t < dimension s)
  have hsingle : {x₀} ∈ ts := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx₀), ?_⟩
    refine ⟨Finset.singleton_nonempty _, ⟨Finset.singleton_subset_iff.mpr hx₀, f₀, f₀ x₀, ?_⟩, ?_⟩
    · intro z hz
      simpa using (show (z = x₀ → f₀ z = f₀ x₀) ∧ (z ≠ x₀ → f₀ x₀ < f₀ z) from
        ⟨fun h => congrArg f₀ h, fun h => hf₀ z (Finset.mem_erase.mpr ⟨h,hz⟩)⟩)
    · rwa [sing_dim]
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image ts Finset.card ⟨_,hsingle⟩
  obtain ⟨_,htn,htf,htd⟩ := Finset.mem_filter.mp ht
  refine ⟨t,htn,htf,?_⟩
  by_contra heq
  obtain ⟨x,hx⟩ := htn
  obtain ⟨hst,f,c,hf⟩ := htf
  have hc := (hf x (hst hx)).1 hx
  have hne : (s \ t).Nonempty := Finset.sdiff_nonempty.mpr (fun hh => by
    have he := le_antisymm hst hh
    simp [he] at htd)
  obtain ⟨y,hy⟩ := hne
  obtain ⟨hys,hyt⟩ := Finset.mem_sdiff.mp hy
  let U := vectorSpan ℝ (t : Set (E D)) ⊔ ℝ ∙ (y-x)
  have hU : Module.finrank ℝ U < dimension s := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ (t : Set (E D))) (ℝ ∙ (y-x))
    have hxy : y ≠ x := fun he => hyt (he.symm ▸ hx)
    rw [finrank_span_singleton (sub_ne_zero.mpr hxy)] at h
    change Module.finrank ℝ U + _ = dimension t + 1 at h
    omega
  have hex : ∃ z ∈ s.erase x, z-x ∉ U := by
    by_contra! hh
    have hle : vectorSpan ℝ (s : Set (E D)) ≤ U := by
      rw [span_dir (hst hx)]
      exact Submodule.span_le.mpr (by rintro _ ⟨z,hz,rfl⟩; exact hh z hz)
    have hh' : dimension s ≤ Module.finrank ℝ U := Submodule.finrank_mono hle
    omega
  obtain ⟨z,hz,hzu⟩ := hex
  obtain ⟨g,hg,hgz⟩ := sep_sub U (z-x) hzu
  let a (v : E D) := f v - c
  let b (v : E D) := g v - g x
  have hbt (v) (hv : v ∈ t) : b v = 0 := by
    change g v - g x = 0
    rw [← map_sub]
    exact hg ((show vectorSpan ℝ (t : Set (E D)) ≤ U from le_sup_left) (diff_mem hx hv))
  have hby : b y = 0 := by
    change g y - g x = 0
    rw [← map_sub]
    exact hg ((show ℝ ∙ (y-x) ≤ U from le_sup_right) (Submodule.mem_span_singleton_self (y-x)))
  let B := s.filter (fun v => 0 < b v)
  have hzB : z ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz,by simpa [b,map_sub] using hgz⟩
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image B (fun v => a v / b v) ⟨z,hzB⟩
  obtain ⟨hws,hwb⟩ := Finset.mem_filter.mp hw
  have hwt : w ∉ t := fun hh => (ne_of_gt hwb) (hbt w hh)
  let r := a w / b w
  have hr : 0 ≤ r := div_nonneg (sub_pos.mpr ((hf w hws).2 hwt)).le hwb.le
  have hew : r * b w = a w := div_mul_cancel₀ _ hwb.ne'
  have hall (v) (hv : v ∈ s) : r * b v ≤ a v := by
    by_cases hh : 0 < b v
    · exact (le_div_iff₀ hh).mp (hmin v (Finset.mem_filter.mpr ⟨hv,hh⟩))
    · by_cases hvt : v ∈ t
      · simp [hbt v hvt, a, (hf v hv).1 hvt]
      · exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hh)).trans (sub_pos.mpr ((hf v hv).2 hvt)).le
  let l := f - r • g
  have hl (v) : l v - l x = a v - r * b v := by
    simp only [l,a,b,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [hc]
    ring
  let T := s.filter (fun v => l v = l x)
  have hTt : t ⊆ T := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hst hv,?_⟩
    have hh := hl v
    simp [a,hbt v hv,(hf v (hst hv)).1 hv] at hh
    linarith
  have hTw : w ∈ T := by
    refine Finset.mem_filter.mpr ⟨hws,?_⟩
    linarith [hl w,hew]
  have hTy : y ∉ T := by
    intro hy'
    have hh := (Finset.mem_filter.mp hy').2
    have hp : 0 < a y := sub_pos.mpr ((hf y hys).2 hyt)
    have he := hl y
    rw [hby,mul_zero,sub_zero] at he
    linarith
  have hTns : T.Nonempty := ⟨x,hTt hx⟩
  have hTface : face s T := by
    refine ⟨Finset.filter_subset _ _,l,l x,?_⟩
    intro v hv
    refine ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => ?_⟩
    have hn : l v ≠ l x := fun hh => hp (Finset.mem_filter.mpr ⟨hv,hh⟩)
    exact lt_of_le_of_ne (by linarith [hl v,hall v hv]) hn.symm
  have hTproper : T ≠ s := fun he => hTy (he ▸ hys)
  have hTT : T ∈ ts := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTface.1,hTns,hTface,face_dim hTface hTns hTproper⟩
  exact (not_lt_of_ge (hmax T hTT)) (Finset.card_lt_card (lt_of_le_of_ne hTt (fun he => hwt (he.symm ▸ hTw))))

lemma nested {s t u : Finset (E D)} (ht : face s t) (hu : face t u) (hs : s.Nonempty) : face s u := by
  obtain ⟨hst,f,a,hf⟩ := ht
  obtain ⟨htu,g,b,hg⟩ := hu
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image s (fun z => (b-g z)/(f z-a)) hs
  let r := (b-g w)/(f w-a)+1
  refine ⟨htu.trans hst,r • f + g,r*a+b,?_⟩
  intro z hz
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  constructor
  · intro h
    rw [(hf z hz).1 (htu h),(hg z (htu h)).1 h]
  · intro h
    by_cases hzt : z ∈ t
    · rw [(hf z hz).1 hzt]
      linarith [(hg z hzt).2 h]
    · have hp : 0 < f z - a := sub_pos.mpr ((hf z hz).2 hzt)
      have hr : (b-g z)/(f z-a) < r := (hmax z hz).trans_lt (lt_add_one _)
      have hr' := (div_lt_iff₀ hp).mp hr
      linarith only [show b - g z < r * f z - r * a by simpa [mul_sub] using hr']

lemma edge_symm {s : Finset (E D)} {x y : E D} : edge s x y ↔ edge s y x := by
  unfold edge
  rw [Finset.pair_comm]
  simp only [ne_comm]

lemma apex {s t : Finset (E D)} (hs : Vertices s) (ht : face s t) {x y : E D}
    (hx : x ∈ t) (hy : y ∈ s) (hy' : y ∉ t) (H : s \ t = {y}) : edge s x y := by
  obtain ⟨hst,f,c,hf⟩ := ht
  have hc := (hf x (hst hx)).1 hx
  obtain ⟨g,hg⟩ := separate (hs x (hst hx))
  let r := (g x - g y)/(f y-c)
  let l := r • f + g
  have hr : r * (f y-c) = g x - g y := div_mul_cancel₀ _ (sub_pos.mpr ((hf y hy).2 hy')).ne'
  apply pair_edge (hst hx) hy (fun he => hy' (he ▸ hx)) l
  · simp only [l,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hc]
    linear_combination hr
  · intro z hz hzx hzy
    have hzt : z ∈ t := by
      by_contra hn
      have hh : z ∈ s \ t := Finset.mem_sdiff.mpr ⟨hz,hn⟩
      rw [H] at hh
      exact hzy (Finset.mem_singleton.mp hh)
    simp only [l,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hc,(hf z hz).1 hzt,add_lt_add_iff_left]
    exact hg z (Finset.mem_erase.mpr ⟨hzx,hz⟩)

noncomputable def row (s : Finset (E D)) (x : E D) : Finset (E D) :=
  (s.erase x).filter (fun y => ¬ edge s x y)
noncomputable def miss (s : Finset (E D)) : Finset (E D × E D) :=
  s.offDiag.filter (fun xy => ¬edge s xy.1 xy.2)

lemma miss_mem {s : Finset (E D)} {x y : E D} : (x,y) ∈ miss s ↔ x ∈ s ∧ y ∈ s ∧ x ≠ y ∧ ¬ edge s x y := by
  simp [miss,Finset.mem_offDiag,and_assoc]

lemma row_count {s : Finset (E D)} {x : E D} (hx : x ∈ s) :
    (row s x).card + (nbr s x).card = s.card-1 := by
  have he : (s.erase x).filter (fun y => edge s x y) = nbr s x := by
    ext y
    simp only [nbr,Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.1.symm,h.1⟩,h.2⟩⟩
  have h := Finset.card_filter_add_card_filter_not (s := s.erase x) (fun y => edge s x y)
  rw [he,Finset.card_erase_of_mem hx] at h
  simpa only [row, Nat.add_comm] using h

lemma miss_total (s : Finset (E D)) : darts s + (miss s).card = s.card*s.card-s.card := by
  have he : (s.offDiag.filter (fun xy => edge s xy.1 xy.2)).card = darts s := by
    unfold darts
    congr 1
    ext ⟨x,y⟩
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_offDiag]
    exact ⟨fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩, fun h => ⟨⟨h.1.1,h.1.2,h.2.1⟩,h.2⟩⟩
  rw [← he, ← Finset.offDiag_card]
  exact Finset.card_filter_add_card_filter_not _

lemma missing_le {s t : Finset (E D)} (ht : face s t) (hs : s.Nonempty)
    (hd : ∀ x ∈ s, dimension s ≤ (nbr s x).card) :
    (miss s).card ≤ (miss t).card + 2*(s.card-t.card)*(s.card-1-dimension s) := by
  let R := (s \ t).biUnion (fun x => (row s x).image (fun y => (x,y)))
  have hR (x y : E D) : (x,y) ∈ R ↔ x ∈ s \ t ∧ y ∈ row s x := by
    simp only [R, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨z,hz,v,hv,rfl,rfl⟩
      exact ⟨hz,hv⟩
    · rintro ⟨hx,hy⟩
      exact ⟨x,hx,y,hy,rfl,rfl⟩
  have hcard : R.card ≤ (s.card-t.card)*(s.card-1-dimension s) := by
    have hdis : (↑(s \ t) : Set (E D)).PairwiseDisjoint (fun x => (row s x).image (fun y => (x,y))) := by
      intro x hx y hy hne
      apply Finset.disjoint_left.mpr
      rintro ⟨a,b⟩ ha hb
      obtain ⟨_,_,he⟩ := Finset.mem_image.mp ha
      obtain ⟨_,_,he'⟩ := Finset.mem_image.mp hb
      exact hne ((congrArg Prod.fst he).trans (congrArg Prod.fst he').symm)
    dsimp only [R]
    rw [Finset.card_biUnion hdis]
    calc
      _ ≤ ∑ _x ∈ s \ t, (s.card-1-dimension s) := by
        apply Finset.sum_le_sum
        intro x hx
        have hm := (Finset.mem_sdiff.mp hx).1
        have hh := row_count hm
        have hh' := hd x hm
        have h' : (row s x).card ≤ s.card-1-dimension s := by omega
        exact Finset.card_image_le.trans h'
      _ = _ := by simp [Finset.card_sdiff_of_subset ht.1]
  have hsub : miss s ⊆ miss t ∪ (R ∪ R.image Prod.swap) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,hne,he⟩ := miss_mem.mp hxy
    by_cases hxt : x ∈ t
    · by_cases hyt : y ∈ t
      · apply Finset.mem_union_left
        refine miss_mem.mpr ⟨hxt,hyt,hne,?_⟩
        rintro ⟨_,h⟩
        exact he ⟨hne,nested ht h hs⟩
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨(y,x),(hR _ _).mpr ⟨Finset.mem_sdiff.mpr ⟨hy,hyt⟩,?_⟩,rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hx⟩,fun h => he (edge_symm.mpr h)⟩
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      exact (hR _ _).mpr ⟨Finset.mem_sdiff.mpr ⟨hx,hxt⟩,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm,hy⟩,he⟩⟩
  have h := Finset.card_le_card hsub
  have h₁ := Finset.card_union_le (miss t) (R ∪ R.image Prod.swap)
  have h₂ := Finset.card_union_le R (R.image Prod.swap)
  have h₃ : (R.image Prod.swap).card ≤ R.card := Finset.card_image_le
  rw [Nat.mul_assoc]
  omega

lemma missing_apex {s t : Finset (E D)} (hs : Vertices s) (ht : face s t) (hsn : s.Nonempty)
    (hc : s.card - t.card = 1) : (miss s).card ≤ (miss t).card := by
  have hm : (s \ t).card = 1 := (Finset.card_sdiff_of_subset ht.1).trans hc
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hm
  apply Finset.card_le_card
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx,hy,hne,he⟩ := miss_mem.mp hxy
  have outside (v : E D) (hv : v ∈ s) (hv' : v ∉ t) : v = a := by
    have h : v ∈ s \ t := Finset.mem_sdiff.mpr ⟨hv,hv'⟩
    rw [ha] at h
    exact Finset.mem_singleton.mp h
  have hxt : x ∈ t := by
    by_contra hn
    have heq := outside x hx hn
    have hyt : y ∈ t := by
      by_contra hyt
      exact hne (heq.trans (outside y hy hyt).symm)
    exact he (edge_symm.mpr (apex hs ht hyt hx hn (heq.symm ▸ ha)))
  have hyt : y ∈ t := by
    by_contra hn
    have heq := outside y hy hn
    exact he (apex hs ht hxt hy hn (heq.symm ▸ ha))
  refine miss_mem.mpr ⟨hxt,hyt,hne,?_⟩
  rintro ⟨_,h⟩
  exact he ⟨hne,nested ht h hsn⟩

lemma arith (k m : ℕ) (h₁ : 2 ≤ m) (h₂ : m ≤ k) :
    2*(k+1-m)*(k-m)+2*m*(k-1) ≤ 2*k*(k-1) := by
  have hk : 1 ≤ k := by omega
  zify [h₂,hk,show m ≤ k+1 by omega]
  nlinarith only [mul_nonneg (show 0 ≤ (m : ℤ)-2 by omega) (show 0 ≤ (k : ℤ)-m by omega)]

lemma vert_sub {s t : Finset (E D)} (hs : Vertices s) (ht : t ⊆ s) : Vertices t := by
  intro x hx h
  apply hs x (ht hx)
  apply convexHull_mono _ h
  intro y hy
  obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hy
  exact Finset.mem_erase.mpr ⟨h₁,ht h₂⟩

set_option maxHeartbeats 1000000 in
lemma bound (d : ℕ) (s : Finset (E D)) (hd : dimension s = d) (hs : Vertices s) (hn : s.Nonempty) :
    (miss s).card ≤ 2*(s.card-d)*(s.card-d-1) := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    by_cases hz : d = 0
    · have hbot : vectorSpan ℝ (s : Set (E D)) = ⊥ := Submodule.finrank_eq_zero.mp (hd.trans hz)
      have hempty : miss s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨x,y⟩ h
        obtain ⟨hx,hy,hne,_⟩ := miss_mem.mp h
        have hh := diff_mem hx hy
        rw [hbot,Submodule.mem_bot] at hh
        exact hne (sub_eq_zero.mp hh).symm
      simp [hempty]
    · obtain ⟨t,htn,ht,htd⟩ := facet hs (by omega : 0 < dimension s)
      have hcds := card_dim hn
      have hcdt := card_dim htn
      have hlt : t.card < s.card := Finset.card_lt_card (lt_of_le_of_ne ht.1 (by
        intro he
        subst t
        omega))
      have hi := ih (dimension t) (by omega) t rfl (vert_sub hs ht.1) htn
      let k := s.card-d
      let m := s.card-t.card
      have hm : 1 ≤ m := by dsimp [m]; omega
      have hmk : m ≤ k := by dsimp [m,k]; omega
      have hk' : t.card-dimension t = k+1-m := by dsimp [k,m]; omega
      rw [hk'] at hi
      change (miss s).card ≤ 2*k*(k-1)
      by_cases he : m = 1
      · have h' := missing_apex hs ht hn he
        exact h'.trans (by simpa [he] using hi)
      · have h' := missing_le ht hn (fun x hx => degree hs hx)
        have he' : s.card-1-dimension s = k-1 := by dsimp [k]; omega
        rw [he'] at h'
        change (miss s).card ≤ (miss t).card + 2*m*(k-1) at h'
        have h'' : k+1-m-1 = k-m := by omega
        rw [h''] at hi
        exact (h'.trans (Nat.add_le_add_right hi _)).trans (arith k m (by omega) hmk)
end PolyRef

open OMA.S_arxiv_2012_14380 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_14380.main) := by
  intro h
  have h' : assertion 4 ∧ assertion 3 := h
  obtain ⟨s,hv,hd,hc,he⟩ := h'.1 20 30 336 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  have hb := PolyRef.bound 20 s hd hv hn
  have ht := PolyRef.miss_total s
  rw [hc] at hb
  rw [he,hc] at ht
  omega
