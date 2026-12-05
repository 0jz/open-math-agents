import OMAStatements.S_mo_207423

open Set AffineSubspace Filter
open scoped Topology
open OMA.S_mo_207423

namespace OMA.MinLines

lemma lines_distinct (p : ℂ × ℂ) : minimalULine p ≠ minimalVLine p := by
  intro h
  have hm : (p.1, p.2 + 1) ∈ minimalULine p := rfl
  rw [h] at hm
  change p.2 + 1 = p.2 at hm
  have h' : p.2 + 1 = p.2 + 0 := hm.trans (add_zero _).symm
  exact one_ne_zero (add_left_cancel h')

lemma mem_line (p d q : ℂ × ℂ) :
    q ∈ affineSpan ℂ ({p, p + d} : Set (ℂ × ℂ)) ↔
      ∃ c : ℂ, c • d + p = q := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp [AffineMap.lineMap_apply, add_comm p d]

lemma line_u (p d : ℂ × ℂ) (hd : d ≠ 0) :
    (↑(affineSpan ℂ ({p, p + d} : Set (ℂ × ℂ))) : Set (ℂ × ℂ)) = minimalULine p ↔ d.1 = 0 := by
  constructor
  · intro h
    have hm : p + d ∈ (↑(affineSpan ℂ ({p, p + d} : Set (ℂ × ℂ))) : Set (ℂ × ℂ)) :=
      right_mem_affineSpan_pair ℂ p (p + d)
    rw [h] at hm
    change p.1 + d.1 = p.1 at hm
    exact add_left_cancel (by simpa only [add_zero] using hm)
  · intro hu
    have hv : d.2 ≠ 0 := fun hv => hd (Prod.ext hu hv)
    apply Set.ext
    intro q
    change q ∈ affineSpan ℂ ({p, p + d} : Set (ℂ × ℂ)) ↔ q.1 = p.1
    rw [mem_line]
    constructor
    · rintro ⟨c, rfl⟩
      change c * d.1 + p.1 = p.1
      simp [hu]
    · intro hq
      refine ⟨(q.2 - p.2) / d.2, Prod.ext ?_ ?_⟩
      · change (q.2 - p.2) / d.2 * d.1 + p.1 = q.1
        simp [hu, hq]
      · change (q.2 - p.2) / d.2 * d.2 + p.2 = q.2
        rw [div_mul_cancel₀ _ hv, sub_add_cancel]

lemma line_v (p d : ℂ × ℂ) (hd : d ≠ 0) :
    (↑(affineSpan ℂ ({p, p + d} : Set (ℂ × ℂ))) : Set (ℂ × ℂ)) = minimalVLine p ↔ d.2 = 0 := by
  constructor
  · intro h
    have hm : p + d ∈ (↑(affineSpan ℂ ({p, p + d} : Set (ℂ × ℂ))) : Set (ℂ × ℂ)) :=
      right_mem_affineSpan_pair ℂ p (p + d)
    rw [h] at hm
    change p.2 + d.2 = p.2 at hm
    exact add_left_cancel (by simpa only [add_zero] using hm)
  · intro hv
    have hu : d.1 ≠ 0 := fun hu => hd (Prod.ext hu hv)
    apply Set.ext
    intro q
    change q ∈ affineSpan ℂ ({p, p + d} : Set (ℂ × ℂ)) ↔ q.2 = p.2
    rw [mem_line]
    constructor
    · rintro ⟨c, rfl⟩
      change c * d.2 + p.2 = p.2
      simp [hv]
    · intro hq
      refine ⟨(q.1 - p.1) / d.1, Prod.ext ?_ ?_⟩
      · change (q.1 - p.1) / d.1 * d.1 + p.1 = q.1
        rw [div_mul_cancel₀ _ hu, sub_add_cancel]
      · change (q.1 - p.1) / d.1 * d.2 + p.2 = q.2
        simp [hv, hq]

lemma cartesian_uv (d : ℂ × ℂ) :
    (cartesian d).1 + Complex.I * (cartesian d).2 = d.1 ∧
    (cartesian d).1 - Complex.I * (cartesian d).2 = d.2 := by
  have h : Complex.I * (cartesian d).2 = (d.1 - d.2) / 2 := by
    change Complex.I * ((d.1 - d.2) / (2 * Complex.I)) = _
    field_simp [Complex.I_ne_zero]
  rw [h]
  change (d.1 + d.2) / 2 + (d.1 - d.2) / 2 = d.1 ∧
    (d.1 + d.2) / 2 - (d.1 - d.2) / 2 = d.2
  constructor <;> ring

lemma null_data (d : ℂ × ℂ) (hd : d ≠ 0) :
    let e := cartesian d
    (e.1 ^ 2 + e.2 ^ 2 = 0 ↔ d.1 = 0 ∨ d.2 = 0) ∧
    (d.1 = 0 ↔ e.1 ≠ 0 ∧ e.2 = Complex.I * e.1) ∧
    (d.2 = 0 ↔ e.1 ≠ 0 ∧ e.2 = -Complex.I * e.1) := by
  let e := cartesian d
  change (e.1 ^ 2 + e.2 ^ 2 = 0 ↔ d.1 = 0 ∨ d.2 = 0) ∧
    (d.1 = 0 ↔ e.1 ≠ 0 ∧ e.2 = Complex.I * e.1) ∧
    (d.2 = 0 ↔ e.1 ≠ 0 ∧ e.2 = -Complex.I * e.1)
  obtain ⟨hu, hv⟩ := cartesian_uv d
  change e.1 + Complex.I * e.2 = d.1 at hu
  change e.1 - Complex.I * e.2 = d.2 at hv
  have hi := Complex.I_sq
  have hu' : Complex.I * e.1 - e.2 = Complex.I * d.1 := by
    linear_combination Complex.I * hu - e.2 * hi
  have hv' : Complex.I * e.1 + e.2 = Complex.I * d.2 := by
    linear_combination Complex.I * hv + e.2 * hi
  have hx : e.2 = 0 → e.1 ≠ 0 := by
    intro hy hx
    apply hd
    apply Prod.ext
    · simpa [hx, hy] using hu.symm
    · simpa [hx, hy] using hv.symm
  have hprod : e.1 ^ 2 + e.2 ^ 2 = d.1 * d.2 := by
    rw [← hu, ← hv]
    linear_combination e.2 ^ 2 * hi
  refine ⟨by rw [hprod, mul_eq_zero], ?_, ?_⟩
  · constructor
    · intro h
      have he : e.2 = Complex.I * e.1 := by linear_combination -hu' - Complex.I * h
      exact ⟨fun hx' => hx (by simp [he, hx']) hx', he⟩
    · rintro ⟨_, he⟩
      linear_combination -hu + Complex.I * he + e.1 * hi
  · constructor
    · intro h
      have he : e.2 = -Complex.I * e.1 := by linear_combination hv' + Complex.I * h
      exact ⟨fun hx' => hx (by simp [he, hx']) hx', he⟩
    · rintro ⟨_, he⟩
      linear_combination -hv - Complex.I * he + e.1 * hi

lemma coord_nhds {A : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ A a) (hn : deriv A a ≠ 0) :
    ∃ g : OpenPartialHomeomorph ℂ ℂ, (g : ℂ → ℂ) = A ∧
      {x | x ∈ g.source ∧ AnalyticAt ℂ (g.symm : ℂ → ℂ) (g x)} ∈ 𝓝 a := by
  have h := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hn
  let g := h.toOpenPartialHomeomorph A
  have hg : (g : ℂ → ℂ) = A := rfl
  have hga : a ∈ g.source := h.mem_toOpenPartialHomeomorph_source
  have hgi : AnalyticAt ℂ (g.symm : ℂ → ℂ) (g a) :=
    g.analyticAt_symm' (i := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv A a) hn))
      hga ha h.hasFDerivAt.fderiv
  have hc : ContinuousAt (g : ℂ → ℂ) a := ha.continuousAt
  have hne : ∀ᶠ x in 𝓝 a, AnalyticAt ℂ (g.symm : ℂ → ℂ) (g x) :=
    hc.tendsto.eventually hgi.eventually_analyticAt
  exact ⟨g, hg, inter_mem (g.open_source.mem_nhds hga) hne⟩

lemma cross_graph (f : OpenPartialHomeomorph ℂ ℂ) (p q : ℂ × ℂ) (hp : p.1 ∈ f.source) :
    ((minimalULine p ∩ minimalVLine q) ∩
      {z : ℂ × ℂ | z.1 ∈ f.source ∧ z.2 = f z.1}).Nonempty ↔ q.2 = f p.1 := by
  constructor
  · rintro ⟨z, ⟨⟨hz₁, hz₂⟩, hz⟩⟩
    change z.1 = p.1 at hz₁
    change z.2 = q.2 at hz₂
    change z.1 ∈ f.source ∧ z.2 = f z.1 at hz
    exact hz₂.symm.trans (hz.2.trans (congrArg (fun u => f u) hz₁))
  · intro he
    exact ⟨(p.1, q.2), ⟨⟨rfl, rfl⟩, ⟨hp, he⟩⟩⟩

lemma chart_data (T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)) (a : ℂ)
    (hT : conformalChartAt T a) :
    ∃ (r : ℝ) (f : OpenPartialHomeomorph ℂ ℂ),
      let D := Metric.ball a r
      let C := (fun z : ℂ => T (z, z)) '' D
      let W := f.source ×ˢ f.target
      0 < r ∧ (D ×ˢ D) ⊆ T.source ∧ (fun z : ℂ × ℂ => T z) '' (D ×ˢ D) = W ∧
      AnalyticOnNhd ℂ (fun z => f z) f.source ∧ AnalyticOnNhd ℂ (fun z => f.symm z) f.target ∧
      C = {p : ℂ × ℂ | p.1 ∈ f.source ∧ p.2 = f p.1} ∧
      ∀ p ∈ W, T (Prod.swap (T.symm p)) = (f.symm p.2, f p.1) ∧
        ∀ q ∈ W, (q = T (Prod.swap (T.symm p)) ↔
          ((minimalULine p ∩ minimalVLine q) ∩ C).Nonempty ∧
          ((minimalULine q ∩ minimalVLine p) ∩ C).Nonempty) := by
  obtain ⟨s, A, B, hs, ha, hsub, hA, hB, hnA, hnB, hTab⟩ := hT
  obtain ⟨g, hg, hgN⟩ := coord_nhds (hA a ha) hnA
  obtain ⟨k, hk, hkN⟩ := coord_nhds (hB a ha) hnB
  obtain ⟨r, hr, hD⟩ := Metric.mem_nhds_iff.mp (inter_mem (hs.mem_nhds ha) (inter_mem hgN hkN))
  let D := Metric.ball a r
  have hDs : D ⊆ s := fun _ hx => (hD hx).1
  have hDg : D ⊆ g.source := fun _ hx => (hD hx).2.1.1
  have hDk : D ⊆ k.source := fun _ hx => (hD hx).2.2.1
  let G := g.restrOpen D Metric.isOpen_ball
  let K := k.restrOpen D Metric.isOpen_ball
  have hG : G.source = D := inter_eq_right.mpr hDg
  have hK : K.source = D := inter_eq_right.mpr hDk
  have hGi : AnalyticOnNhd ℂ (G.symm : ℂ → ℂ) G.target := by
    intro x hx
    have hz : G.symm x ∈ D := hG ▸ G.map_target hx
    have han := (hD hz).2.1.2
    change AnalyticAt ℂ (G.symm : ℂ → ℂ) (G (G.symm x)) at han
    simpa only [G.right_inv hx] using han
  have hKi : AnalyticOnNhd ℂ (K.symm : ℂ → ℂ) K.target := by
    intro x hx
    have hz : K.symm x ∈ D := hK ▸ K.map_target hx
    have han := (hD hz).2.2.2
    change AnalyticAt ℂ (K.symm : ℂ → ℂ) (K (K.symm x)) at han
    simpa only [K.right_inv hx] using han
  let f := G.symm.trans' K (show G.source = K.source from hG.trans hK.symm)
  have hTf (z : ℂ × ℂ) (hz : z ∈ D ×ˢ D) : T z = (G z.1, K z.2) := by
    rw [hTab z ⟨hDs hz.1, hDs hz.2⟩]
    change (A z.1, B z.2) = (g z.1, k z.2)
    rw [hg, hk]
  have hDT : D ×ˢ D ⊆ T.source := fun _ hz => hsub ⟨hDs hz.1, hDs hz.2⟩
  have Gsrc {z : ℂ} (hz : z ∈ D) : z ∈ G.source := hG.symm ▸ hz
  have Ksrc {z : ℂ} (hz : z ∈ D) : z ∈ K.source := hK.symm ▸ hz
  have Ginv {x : ℂ} (hx : x ∈ G.target) : G.symm x ∈ D := hG ▸ G.map_target hx
  have Kinv {x : ℂ} (hx : x ∈ K.target) : K.symm x ∈ D := hK ▸ K.map_target hx
  have hW : (fun z : ℂ × ℂ => T z) '' (D ×ˢ D) = G.target ×ˢ K.target := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨z, hz, rfl⟩
      change T z ∈ G.target ×ˢ K.target
      rw [hTf z hz]
      exact ⟨G.map_source (Gsrc hz.1), K.map_source (Ksrc hz.2)⟩
    · intro hp
      have hz : (G.symm p.1, K.symm p.2) ∈ D ×ˢ D := ⟨Ginv hp.1, Kinv hp.2⟩
      exact ⟨_, hz, (hTf _ hz).trans (Prod.ext (G.right_inv hp.1) (K.right_inv hp.2))⟩
  have hfA : AnalyticOnNhd ℂ (fun z => f z) f.source := by
    intro x hx
    have hx' : x ∈ G.target := hx
    have han := hB (G.symm x) (hDs (Ginv hx'))
    have han' : AnalyticAt ℂ (K : ℂ → ℂ) (G.symm x) := by
      change AnalyticAt ℂ (k : ℂ → ℂ) (G.symm x)
      rw [hk]
      exact han
    exact han'.comp (hGi x hx')
  have hfI : AnalyticOnNhd ℂ (fun z => f.symm z) f.target := by
    intro x hx
    have hx' : x ∈ K.target := hx
    have han := hA (K.symm x) (hDs (Kinv hx'))
    have han' : AnalyticAt ℂ (G : ℂ → ℂ) (K.symm x) := by
      change AnalyticAt ℂ (g : ℂ → ℂ) (K.symm x)
      rw [hg]
      exact han
    exact han'.comp (hKi x hx')
  have hC : (fun z : ℂ => T (z,z)) '' D = {p : ℂ × ℂ | p.1 ∈ f.source ∧ p.2 = f p.1} := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨z, hz, rfl⟩
      change (T (z,z)).1 ∈ G.target ∧ (T (z,z)).2 = K (G.symm (T (z,z)).1)
      rw [hTf (z,z) ⟨hz,hz⟩]
      exact ⟨G.map_source (Gsrc hz), (congrArg (fun w => K w) (G.left_inv (Gsrc hz))).symm⟩
    · rintro ⟨hp₁, hp₂⟩
      change p.1 ∈ G.target at hp₁
      change p.2 = K (G.symm p.1) at hp₂
      have hz := Ginv hp₁
      exact ⟨_, hz, (hTf _ ⟨hz,hz⟩).trans (Prod.ext (G.right_inv hp₁) hp₂.symm)⟩
  refine ⟨r, f, hr, hDT, hW, hfA, hfI, hC, ?_⟩
  intro p hp
  have hp' : p ∈ G.target ×ˢ K.target := hp
  have hz : (G.symm p.1, K.symm p.2) ∈ D ×ˢ D := ⟨Ginv hp'.1, Kinv hp'.2⟩
  have hTp : T (G.symm p.1, K.symm p.2) = p :=
    (hTf _ hz).trans (Prod.ext (G.right_inv hp'.1) (K.right_inv hp'.2))
  have hR : T (Prod.swap (T.symm p)) = (f.symm p.2, f p.1) := by
    have he := T.left_inv (hDT hz)
    rw [hTp] at he
    rw [he]
    exact hTf _ ⟨hz.2, hz.1⟩
  refine ⟨hR, ?_⟩
  intro q hq
  have hp₁ : p.1 ∈ f.source := hp.1
  have hp₂ : p.2 ∈ f.target := hp.2
  have hq₁ : q.1 ∈ f.source := hq.1
  rw [hR, hC, cross_graph f p q hp₁, cross_graph f q p hq₁]
  constructor
  · intro h
    have he₁ := congrArg Prod.fst h
    have he₂ := congrArg Prod.snd h
    exact ⟨he₂, (congrArg (fun w => f w) he₁).trans (f.right_inv hp₂) |>.symm⟩
  · rintro ⟨he₂, he₁⟩
    refine Prod.ext ?_ he₂
    exact (f.left_inv hq₁).symm.trans (congrArg (fun w => f.symm w) he₁.symm)

end OMA.MinLines

theorem OMA.solution : type_of% @OMA.S_mo_207423.main := by
  refine ⟨OMA.MinLines.lines_distinct, ?_, OMA.MinLines.chart_data⟩
  intro p d hd
  dsimp only
  rw [OMA.MinLines.line_u p d hd, OMA.MinLines.line_v p d hd]
  exact OMA.MinLines.null_data d hd
