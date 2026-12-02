import OMAStatements.S_mo_194272

open OMA.S_mo_194272 MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.Arrangement

variable {n : ℕ}

lemma signed_cont (h : Space n × ℝ) : Continuous (signedValue h) := by
  unfold signedValue
  fun_prop

lemma signed_step (h : Space n × ℝ) (x d : Space n) (t : ℝ) :
    signedValue h (x + t • d) = signedValue h x + t * inner ℝ h.1 d := by
  simp only [signedValue, inner_add_right, real_inner_smul_right]
  ring

def chamber (H : Set (Space n × ℝ)) (x : Space n) : Set (Space n) :=
  {y | ∀ h ∈ H, 0 < signedValue h x * signedValue h y}

lemma chamber_convex (H : Set (Space n × ℝ)) (x : Space n) : Convex ℝ (chamber H x) := by
  intro y hy z hz a b ha hb hab h hh
  have hy' := hy h hh
  have hz' := hz h hh
  have he : signedValue h (a • y + b • z) = a * signedValue h y + b * signedValue h z := by
    simp only [signedValue, inner_add_right, real_inner_smul_right]
    linarith [congrArg (fun t : ℝ => t * h.2) hab]
  rw [he, mul_add, mul_left_comm (signedValue h x) a, mul_left_comm (signedValue h x) b]
  rcases lt_or_eq_of_le ha with ha' | ha'
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hy') (mul_nonneg hb hz'.le)
  · have hb' : 0 < b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hy'.le) (mul_pos hb' hz')

lemma chamber_comp {H : Set (Space n × ℝ)} {x : Space n} (hx : x ∈ offPlanes H) :
    chamber H x = connectedComponentIn (offPlanes H) x := by
  apply Subset.antisymm
  · apply (chamber_convex H x).isPreconnected.subset_connectedComponentIn
    · intro h hh
      exact mul_self_pos.mpr (hx h hh)
    · intro y hy h hh hy0
      have hp := hy h hh
      rw [hy0, mul_zero] at hp
      exact (lt_irrefl 0 hp)
  · intro y hy h hh
    have hx' := mem_connectedComponentIn hx
    rcases isPreconnected_connectedComponentIn.mapsTo_Ioi_or_Iio
        (signed_cont h).continuousOn
        (fun z hz => connectedComponentIn_subset (x := x) (F := offPlanes H) hz h hh) with hp | hp
    · exact mul_pos (hp hx') (hp hy)
    · exact mul_pos_of_neg_of_neg (hp hx') (hp hy)

lemma normalized {d : Space n} (hd : d ≠ 0) : ‖(‖d‖⁻¹ : ℝ) • d‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg d)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]

def directions (H : Set (Space n × ℝ)) (x : Space n) : Set (Space n) :=
  {d | ∃ h ∈ H, signedValue h x * inner ℝ h.1 d < 0}

lemma isOpen_directions (H : Set (Space n × ℝ)) (x : Space n) : IsOpen (directions H x) := by
  have he : directions H x = ⋃ h : H, {d | signedValue h.val x * inner ℝ h.val.1 d < 0} := by
    ext d
    simp [directions]
  rw [he]
  refine isOpen_iUnion fun h => isOpen_lt ?_ continuous_const
  fun_prop

lemma criterion_unit {H : Set (Space n × ℝ)} {x : Space n} :
    x ∈ criterionSet H ↔ x ∈ offPlanes H ∧ Metric.sphere 0 1 ⊆ directions H x := by
  constructor
  · intro h
    refine ⟨h.1, fun d hd => h.2 d ?_⟩
    have hn : ‖d‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hd
    exact fun hd0 => by simp [hd0] at hn
  · rintro ⟨hx, hu⟩
    refine ⟨hx, fun d hd => ?_⟩
    have hmem : (‖d‖⁻¹ : ℝ) • d ∈ Metric.sphere (0 : Space n) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using normalized hd
    rcases hu hmem with ⟨h, hh, hneg⟩
    rw [real_inner_smul_right, mul_left_comm] at hneg
    exact ⟨h, hh, neg_of_mul_neg_right hneg (inv_nonneg.mpr (norm_nonneg d))⟩

lemma criterion_bounded {H : Set (Space n × ℝ)} {x : Space n} (hx : x ∈ offPlanes H) :
    x ∈ criterionSet H ↔ Bornology.IsBounded (chamber H x) := by
  constructor
  · intro hc
    let U : ℕ → Set (Space n) := fun k =>
      {d | ∃ h ∈ H, signedValue h x ^ 2 + (k : ℝ) * (signedValue h x * inner ℝ h.1 d) < 0}
    have ho (k : ℕ) : IsOpen (U k) := by
      have he : U k = ⋃ h : H,
          {d | signedValue h.val x ^ 2 + (k : ℝ) * (signedValue h.val x * inner ℝ h.val.1 d) < 0} := by
        ext d
        simp [U]
      rw [he]
      refine isOpen_iUnion fun h => isOpen_lt ?_ continuous_const
      fun_prop
    have hneg_of (k : ℕ) (h : Space n × ℝ) (d : Space n)
        (hk : signedValue h x ^ 2 + (k : ℝ) * (signedValue h x * inner ℝ h.1 d) < 0) :
        signedValue h x * inner ℝ h.1 d ≤ 0 := by
      by_contra! hp
      have := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hp.le
      linarith [sq_nonneg (signedValue h x)]
    have hmono : Monotone U := by
      intro k l hkl d hd
      rcases hd with ⟨h, hh, hk⟩
      have hlk : (k : ℝ) ≤ l := by exact_mod_cast hkl
      exact ⟨h, hh, (add_le_add_right (mul_le_mul_of_nonpos_right hlk (hneg_of k h d hk)) _).trans_lt hk⟩
    have hcover : Metric.sphere (0 : Space n) 1 ⊆ ⋃ k, U k := by
      intro d hd
      rcases (criterion_unit.mp hc).2 hd with ⟨h, hh, hneg⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (signedValue h x ^ 2 / -(signedValue h x * inner ℝ h.1 d))
      have hk' := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hk
      exact mem_iUnion.mpr ⟨k, h, hh, by linarith only [hk']⟩
    obtain ⟨k, hk⟩ := (isCompact_sphere (0 : Space n) 1).elim_directed_cover U ho hcover hmono.directed_le
    apply Metric.isBounded_closedBall (x := x) (r := (k : ℝ)) |>.subset
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra! hgt
    have hpos : 0 < ‖y - x‖ := (Nat.cast_nonneg k).trans_lt hgt
    let d : Space n := (‖y - x‖⁻¹ : ℝ) • (y - x)
    have hds : d ∈ Metric.sphere (0 : Space n) 1 := by
      simpa [d, Metric.mem_sphere, dist_zero_right] using normalized (norm_pos_iff.mp hpos)
    rcases hk hds with ⟨h, hh, hneg⟩
    have hd : x + ‖y - x‖ • d = y := by
      simp only [d, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      abel
    have hp := hy h hh
    rw [← hd, signed_step, mul_add, ← pow_two,
      mul_left_comm (signedValue h x) ‖y - x‖] at hp
    have hle := mul_le_mul_of_nonpos_right hgt.le (hneg_of k h d hneg)
    linarith only [hp, hle, hneg]
  · intro hb
    refine ⟨hx, fun d hd => ?_⟩
    by_contra! hn
    have hmem (t : ℝ) (ht : 0 ≤ t) : x + t • d ∈ chamber H x := by
      intro h hh
      rw [signed_step, mul_add, mul_left_comm (signedValue h x) t]
      exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (hx h hh)) (mul_nonneg ht (hn h hh))
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hb
    let t : ℝ := (max R 0 + 1) / ‖d‖
    have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have ht : 0 ≤ t := div_nonneg (by linarith [le_max_right R (0 : ℝ)]) hd'.le
    have hz := hR (hmem t ht)
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht] at hz
    have he : t * ‖d‖ = max R 0 + 1 := div_mul_cancel₀ _ hd'.ne'
    linarith [le_max_left R (0 : ℝ)]

lemma open_off {H : Set (Space n × ℝ)} (hfin : H.Finite) : IsOpen (offPlanes H) := by
  have he : offPlanes H = ⋂ h ∈ H, {x | signedValue h x ≠ 0} := by
    ext x
    simp [offPlanes]
  rw [he]
  exact hfin.isOpen_biInter fun h _ => isOpen_ne_fun (signed_cont h) continuous_const

lemma sum_eq {H : Set (Space n × ℝ)} (hfin : H.Finite) :
    boundedVolumeSum H = volume (criterionSet H) := by
  have hc (x : Space n) (hx : x ∈ offPlanes H) : x ∈ criterionSet H ↔
      Bornology.IsBounded (connectedComponentIn (offPlanes H) x) := chamber_comp hx ▸ criterion_bounded hx
  let T := {s : Set (Space n) // Bornology.IsBounded s ∧
      ∃ x ∈ offPlanes H, s = connectedComponentIn (offPlanes H) x}
  let S : T → Set (Space n) := Subtype.val
  have ho (C : T) : IsOpen (S C) := by
    obtain ⟨x, hx, he⟩ := C.prop.2
    change IsOpen C.val
    rw [he]
    exact (open_off hfin).connectedComponentIn
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro C D hne
    apply Set.disjoint_left.mpr
    intro z hzC hzD
    obtain ⟨x, hx, he⟩ := C.prop.2
    obtain ⟨y, hy, hf⟩ := D.prop.2
    have hzx : z ∈ connectedComponentIn (offPlanes H) x := he ▸ hzC
    have hzy : z ∈ connectedComponentIn (offPlanes H) y := hf ▸ hzD
    apply hne
    apply Subtype.ext
    exact he.trans ((connectedComponentIn_eq hzx).trans ((connectedComponentIn_eq hzy).symm.trans hf.symm))
  have hn (C : T) : (S C).Nonempty := by
    obtain ⟨x, hx, he⟩ := C.prop.2
    refine ⟨x, ?_⟩
    change x ∈ C.val
    rw [he]
    exact mem_connectedComponentIn hx
  haveI : Countable T := hd.countable_of_isOpen_disjoint ho hn
  have he : (⋃ C, S C) = criterionSet H := by
    ext z
    constructor
    · intro hz
      obtain ⟨C, hzC⟩ := mem_iUnion.mp hz
      obtain ⟨x, hx, he⟩ := C.prop.2
      have hzx : z ∈ connectedComponentIn (offPlanes H) x := he ▸ hzC
      apply (hc z (connectedComponentIn_subset (offPlanes H) x hzx)).mpr
      rw [← connectedComponentIn_eq hzx, ← he]
      exact C.prop.1
    · intro hz
      exact mem_iUnion.mpr ⟨⟨_, (hc z hz.1).mp hz, z, hz.1, rfl⟩, mem_connectedComponentIn hz.1⟩
  change (∑' C, volume (S C)) = _
  rw [← he, measure_iUnion hd (fun C => (ho C).measurableSet)]

lemma plane_null (h : Space n × ℝ) (hn : h.1 ≠ 0) :
    volume {x | signedValue h x = 0} = 0 := by
  let f : Space n →ᵃ[ℝ] ℝ := ((innerSL ℝ h.1).toLinearMap).toAffineMap
  let A := (affineSpan ℝ ({h.2} : Set ℝ)).comap f
  have hA (x : Space n) : x ∈ A ↔ signedValue h x = 0 := by
    change x ∈ (affineSpan ℝ ({h.2} : Set ℝ)).comap f ↔ _
    rw [AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton]
    exact sub_eq_zero.symm
  have hnA : A ≠ ⊤ := by
    intro he
    have ht (x : Space n) : x ∈ A := by rw [he]; simp
    have hzero := (hA 0).mp (ht 0)
    have hself := (hA h.1).mp (ht h.1)
    simp [signedValue] at hzero
    have hii : inner ℝ h.1 h.1 = 0 := (sub_eq_zero.mp hself).trans hzero
    exact hn (inner_self_eq_zero.mp hii)
  convert (volume : Measure (Space n)).addHaar_affineSubspace A hnA using 2
  exact Set.ext fun x => (hA x).symm

lemma off_conull {H : Set (Space n × ℝ)} (hc : H.Countable) (hn : ∀ h ∈ H, h.1 ≠ 0) :
    volume (offPlanes H)ᶜ = 0 := by
  haveI : Countable H := hc
  have he : (offPlanes H)ᶜ = ⋃ h : H, {x | signedValue h.val x = 0} := by
    ext x
    simp [offPlanes]
  rw [he, measure_iUnion_null_iff]
  exact fun h => plane_null h.val (hn h.val h.prop)

lemma primitive_ne_zero (v : Primitive n) : realVector v ≠ 0 := by
  intro he
  have hzero (j : Fin n) : (v.val j).natAbs = 0 := by
    have hj := congrArg (fun w : Space n => w j) he
    change (v.val j : ℝ) = 0 at hj
    have hj' : v.val j = 0 := by exact_mod_cast hj
    simp [hj']
  have hg := Finset.gcd_eq_zero_iff.mpr (fun j (_ : j ∈ Finset.univ) => hzero j)
  exact Nat.one_ne_zero (v.prop.symm.trans hg)

lemma increasing_limit (H : ℕ → Set (Space n × ℝ)) (hm : Monotone H)
    (hf : ∀ i, (H i).Finite) (hn : ∀ i h, h ∈ H i → h.1 ≠ 0) :
    Filter.Tendsto (fun i => boundedVolumeSum (H i)) Filter.atTop
      (𝓝 (volume (criterionSet (⋃ i, H i)))) := by
  let G := ⋃ i, H i
  let S : ℕ → Set (Space n) := fun i => criterionSet (H i) ∩ offPlanes G
  have hnG : volume (offPlanes G)ᶜ = 0 := by
    apply off_conull (countable_iUnion fun i => (hf i).countable)
    intro h hh
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    exact hn i h hi
  have hs (i : ℕ) : H i ⊆ G := subset_iUnion H i
  have hd (x : Space n) : Monotone (fun i => directions (H i) x) := by
    intro i j hij d hd
    obtain ⟨h, hh, hc⟩ := hd
    exact ⟨h, hm hij hh, hc⟩
  have hmono : Monotone S := by
    intro i j hij x hx
    have hxG : x ∈ offPlanes G := hx.2
    exact ⟨criterion_unit.mpr ⟨fun h hh => hxG h (hs j hh),
      ((criterion_unit.mp hx.1).2).trans (hd x hij)⟩, hxG⟩
  have he : (⋃ i, S i) = criterionSet G := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine ⟨hi.2, fun d hd => ?_⟩
      obtain ⟨h, hh, hh'⟩ := hi.1.2 d hd
      exact ⟨h, hs i hh, hh'⟩
    · intro hx
      have hxG := hx.1
      have hcover : Metric.sphere (0 : Space n) 1 ⊆ ⋃ i, directions (H i) x := by
        intro d hd
        obtain ⟨h, hh, hc⟩ := (criterion_unit.mp hx).2 hd
        obtain ⟨i, hi⟩ := mem_iUnion.mp hh
        exact mem_iUnion.mpr ⟨i, h, hi, hc⟩
      obtain ⟨i, hi⟩ := (isCompact_sphere (0 : Space n) 1).elim_directed_cover _
        (fun j => isOpen_directions (H j) x) hcover (hd x).directed_le
      exact mem_iUnion.mpr ⟨i, criterion_unit.mpr ⟨fun h hh => hxG h (hs i hh), hi⟩, hxG⟩
  have hvol (i : ℕ) : volume (S i) = boundedVolumeSum (H i) :=
    (measure_inter_conull hnG).trans (sum_eq (hf i)).symm
  have ht := tendsto_atTop_iSup (f := fun i => volume (S i)) (fun i j hij => measure_mono (hmono hij))
  rw [← hmono.directed_le.measure_iUnion, he] at ht
  simpa only [hvol] using ht

lemma stage_limit (H₀ : Finset (Space n × ℝ)) (h₀ : ∀ h ∈ H₀, h.1 ≠ 0)
    (φ : Space n → ℚ) (e : ℕ ≃ Primitive n) :
    Filter.Tendsto (fun i => boundedVolumeSum (stage H₀ φ e i)) Filter.atTop
      (𝓝 (volume (criterionSet ((H₀ : Set (Space n × ℝ)) ∪ range (addedPlane φ))))) := by
  have he : (⋃ i, stage H₀ φ e i) = (H₀ : Set (Space n × ℝ)) ∪ range (addedPlane φ) := by
    ext h
    constructor
    · intro hh
      obtain ⟨i, hi⟩ := mem_iUnion.mp hh
      rcases hi with hi | ⟨k, rfl⟩
      · exact Or.inl hi
      · exact Or.inr ⟨e k.val, rfl⟩
    · rintro (hh | ⟨v, rfl⟩)
      · exact mem_iUnion.mpr ⟨0, Or.inl hh⟩
      · refine mem_iUnion.mpr ⟨e.symm v + 1, Or.inr ⟨⟨e.symm v, Nat.lt_succ_self _⟩, ?_⟩⟩
        simp
  rw [← he]
  apply increasing_limit
  · intro i j hij h hh
    rcases hh with hh | ⟨k, rfl⟩
    · exact Or.inl hh
    · exact Or.inr ⟨⟨k.val, k.isLt.trans_le hij⟩, rfl⟩
  · intro i
    exact H₀.finite_toSet.union (finite_range _)
  · intro i h hh
    rcases hh with hh | ⟨k, rfl⟩
    · exact h₀ h hh
    · exact primitive_ne_zero (e k.val)

end OMA.Arrangement

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  intro n H₀ h₀ φ e
  have ht := OMA.Arrangement.stage_limit H₀ h₀ φ e
  constructor
  · rintro ⟨L, hL, hlim⟩
    rwa [tendsto_nhds_unique ht hlim]
  · intro h
    exact ⟨_, h, ht⟩