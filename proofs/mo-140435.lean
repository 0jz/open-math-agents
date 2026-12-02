import OMAStatements.S_mo_140435

namespace CircleCross
open OMA.S_mo_140435

noncomputable def axis (i : Fin 2) : Plane := EuclideanSpace.basisFun (Fin 2) ℝ i

noncomputable def known (i : Fin 2) : ProbeLine :=
  ⟨(axis i, 0), (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i⟩

theorem axis_inner (i j : Fin 2) : inner ℝ (axis i) (axis j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    have hn : ‖axis i‖ = 1 := (known i).property
    rw [if_pos rfl, real_inner_self_eq_norm_sq, hn, one_pow]
  · rw [if_neg h]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 h

theorem known_ne : linePoints (known 0) ≠ linePoints (known 1) := by
  intro h
  have hm : axis 1 ∈ linePoints (known 0) := by
    change inner ℝ (axis 0) (axis 1) = 0
    rw [axis_inner, if_neg (by decide : (0 : Fin 2) ≠ 1)]
  rw [h] at hm
  change inner ℝ (axis 1) (axis 1) = 0 at hm
  rw [axis_inner, if_pos rfl] at hm
  norm_num at hm

noncomputable def crossDir (k : Bool) : Plane := axis 0 + (if k then (1 : ℝ) else -1) • axis 1

noncomputable def disk (k : Bool) (u : ℝ) : EuclideanGeometry.Sphere Plane :=
  ⟨u • crossDir k, Real.sqrt (1/4 + u^2)⟩

theorem coord0 (k : Bool) (u : ℝ) : inner ℝ (axis 0) (disk k u).center = u := by
  simp only [disk, crossDir, inner_add_right, real_inner_smul_right, axis_inner,
    if_true, if_neg (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero, mul_one]

theorem coord1 (k : Bool) (u : ℝ) : inner ℝ (axis 1) (disk k u).center = (if k then (1 : ℝ) else -1) * u := by
  simp only [disk, crossDir, inner_add_right, real_inner_smul_right, axis_inner,
    if_true, if_neg (by decide : (1 : Fin 2) ≠ 0), mul_one, zero_add]
  exact mul_comm u _

theorem disk_sq (k : Bool) (u : ℝ) : (disk k u).radius ^ 2 = 1/4 + u^2 :=
  Real.sq_sqrt (by positivity)

theorem disk_compatible (k : Bool) {u : ℝ} (hu : |u| ≤ 1/2) :
    Compatible (known 0) (known 1) 1 1 (disk k u) := by
  have hp : 0 < (disk k u).radius := by
    change 0 < Real.sqrt (1/4 + u^2)
    positivity
  have hus : u^2 ≤ (1/2 : ℝ)^2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  refine ⟨hp, ?_, ?_, ?_⟩
  · nlinarith [disk_sq k u]
  · change (disk k u).radius ^ 2 - (inner ℝ (axis 0) (disk k u).center - 0)^2 = _
    rw [disk_sq, coord0]
    ring
  · change (disk k u).radius ^ 2 - (inner ℝ (axis 1) (disk k u).center - 0)^2 = _
    rw [disk_sq, coord1]
    cases k <;> simp <;> ring

noncomputable def intercept (l : ProbeLine) : ℝ := 1/4 - l.val.2^2

theorem probe_formula (l : ProbeLine) (k : Bool) (u : ℝ) :
    halfChordSq l (disk k u) = intercept l +
      (1 - (inner ℝ l.val.1 (crossDir k))^2)*u^2 +
      2*l.val.2*(inner ℝ l.val.1 (crossDir k))*u := by
  unfold halfChordSq signedDistance intercept
  rw [disk_sq]
  change 1/4 + u^2 - (inner ℝ l.val.1 (u • crossDir k) - l.val.2)^2 = _
  rw [real_inner_smul_right]
  ring

@[simp] theorem probe_zero (l : ProbeLine) (k : Bool) : halfChordSq l (disk k 0) = intercept l := by
  rw [probe_formula]
  ring

theorem probe_cont (l : ProbeLine) (k : Bool) : Continuous (fun u : ℝ => halfChordSq l (disk k u)) := by
  simp only [probe_formula]
  fun_prop

theorem near_zero {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : f 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| ≤ δ → f u < a := by
  have hopen : IsOpen {u : ℝ | f u < a} := isOpen_lt hf continuous_const
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 ha
  refine ⟨ε/2, by positivity, ?_⟩
  intro u hu
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  linarith

theorem misses (l : ProbeLine) (h : intercept l < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : Bool) (u : ℝ), |u| ≤ δ → reply l (disk k u) = none := by
  obtain ⟨d, hd, h₀⟩ := near_zero (probe_cont l false) (by simpa using h)
  obtain ⟨e, he, h₁⟩ := near_zero (probe_cont l true) (by simpa using h)
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro k u hu
  have hn : halfChordSq l (disk k u) < 0 := by
    cases k
    · exact h₀ u (hu.trans (min_le_left ..))
    · exact h₁ u (hu.trans (min_le_right ..))
  simp [reply, not_lt_of_ge hn.le, ne_of_lt hn]

theorem rise {c a b δ : ℝ} (hc : c ≠ 0) (hδ : 0 < δ) :
    ∃ u : ℝ, |u| ≤ δ ∧ b < b + (1-a^2)*u^2 + 2*c*a*u := by
  by_cases ha : a = 0
  · refine ⟨δ, by rw [abs_of_pos hδ], ?_⟩
    simpa [ha] using (show b < b + δ^2 by linarith [sq_pos_of_pos hδ])
  let L := |2*c*a|
  have hL : 0 < L := abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hc) ha)
  have hA : 0 < a^2+1 := by positivity
  let w := min δ (L/(a^2+1))
  have hw : 0 < w := lt_min hδ (div_pos hL hA)
  have hwδ : w ≤ δ := min_le_left ..
  have hwl : w*(a^2+1) ≤ L := (le_div_iff₀ hA).mp (min_le_right ..)
  have hineq : 0 < (1-a^2)*w^2 + L*w := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hwl) hw.le, sq_pos_of_pos hw]
  rcases le_total 0 (2*c*a) with hp|hn
  · refine ⟨w, by simpa [abs_of_pos hw], ?_⟩
    dsimp [L] at hineq
    rw [abs_of_nonneg hp] at hineq
    linarith
  · refine ⟨-w, by simpa [abs_of_pos hw], ?_⟩
    dsimp [L] at hineq
    rw [abs_of_nonpos hn] at hineq
    nlinarith only [hineq]

theorem all_between (l : ProbeLine) (k : Bool) {δ v z : ℝ} (hδ : 0 < δ)
    (hv : |v| ≤ δ) (hz₀ : intercept l < z) (hz₁ : z ≤ halfChordSq l (disk k v)) :
    ∃ u : ℝ, |u| ≤ δ ∧ u ≠ 0 ∧ halfChordSq l (disk k u) = z := by
  have hz : z ∈ Set.uIcc (halfChordSq l (disk k 0)) (halfChordSq l (disk k v)) :=
    Set.mem_uIcc_of_le (by simpa using hz₀.le) hz₁
  obtain ⟨u, hu, huz⟩ := intermediate_value_uIcc (probe_cont l k).continuousOn hz
  have hu' : u ∈ Set.Icc (-δ) δ :=
    Set.uIcc_subset_Icc ⟨by linarith, hδ.le⟩ (abs_le.mp hv) hu
  refine ⟨u, abs_le.mpr hu', ?_, huz⟩
  rintro rfl
  have := probe_zero l k
  change halfChordSq l (disk k 0) = z at huz
  linarith

theorem secant_pair (l : ProbeLine) {δ : ℝ} (hδ : 0 < δ) (h : 0 ≤ intercept l) :
    ∃ (k j : Bool) (u v z : ℝ), |u| ≤ δ ∧ |v| ≤ δ ∧
      (disk k u).center ≠ (disk j v).center ∧
      reply l (disk k u) = some (Sum.inr z) ∧ reply l (disk j v) = some (Sum.inr z) := by
  by_cases hc : l.val.2 = 0
  · have hp : 0 < halfChordSq l (disk false 0) := by rw [probe_zero]; norm_num [intercept, hc]
    have hp' : (fun u : ℝ => -halfChordSq l (disk false u)) 0 < 0 := neg_lt_zero.mpr hp
    have Hc : Continuous (fun u : ℝ => -halfChordSq l (disk false u)) := (probe_cont l false).neg
    obtain ⟨e, he, hsmall⟩ := near_zero Hc hp'
    let u := min δ e
    have hu : 0 < u := lt_min hδ he
    have hud : |u| ≤ δ := by rw [abs_of_pos hu]; exact min_le_left ..
    have hue : |u| ≤ e := by rw [abs_of_pos hu]; exact min_le_right ..
    have hpos : 0 < halfChordSq l (disk false u) := neg_lt_zero.mp (hsmall u hue)
    have heq : halfChordSq l (disk false (-u)) = halfChordSq l (disk false u) := by
      rw [probe_formula, probe_formula, hc]
      ring
    refine ⟨false, false, u, -u, halfChordSq l (disk false u), hud,
      by simpa only [abs_neg], ?_, ?_, ?_⟩
    · intro heq'
      have H := congrArg (inner ℝ (axis 0)) heq'
      rw [coord0, coord0] at H
      linarith
    · simp [reply, hpos]
    · simp [reply, heq, hpos]
  · have hg (k : Bool) : ∃ v : ℝ, |v| ≤ δ ∧ intercept l < halfChordSq l (disk k v) := by
      simp only [probe_formula]
      exact rise hc hδ
    obtain ⟨a, ha, hqa⟩ := hg false
    obtain ⟨b, hb, hqb⟩ := hg true
    let z := min (halfChordSq l (disk false a)) (halfChordSq l (disk true b))
    have hz : intercept l < z := lt_min hqa hqb
    have hzp : 0 < z := h.trans_lt hz
    obtain ⟨u, hu, hun, hqu⟩ := all_between l false hδ ha hz (min_le_left ..)
    obtain ⟨v, hv, _, hqv⟩ := all_between l true hδ hb hz (min_le_right ..)
    refine ⟨false, true, u, v, z, hu, hv, ?_, ?_, ?_⟩
    · intro heq
      have h₀ := congrArg (inner ℝ (axis 0)) heq
      have h₁ := congrArg (inner ℝ (axis 1)) heq
      rw [coord0, coord0] at h₀
      simp only [coord1, Bool.false_eq_true, if_false, if_true, one_mul, neg_mul] at h₁
      exact hun (by linarith)
    · simp [reply, hqu, hzp]
    · simp [reply, hqv, hzp]

theorem collision (l m : ProbeLine) :
    ∃ s t : EuclideanGeometry.Sphere Plane,
      Compatible (known 0) (known 1) 1 1 s ∧ Compatible (known 0) (known 1) 1 1 t ∧
      s.center ≠ t.center ∧ transcript l m s = transcript l m t := by
  by_cases h : 0 ≤ intercept l
  · obtain ⟨k, j, u, v, z, hu, hv, hn, hs, ht⟩ := secant_pair l (by norm_num : (0 : ℝ) < 1/2) h
    exact ⟨disk k u, disk j v, disk_compatible k hu, disk_compatible j hv, hn, by simp [transcript, hs, ht]⟩
  · obtain ⟨δ, hδ, hl⟩ := misses l (lt_of_not_ge h)
    by_cases h' : 0 ≤ intercept m
    · obtain ⟨k, j, u, v, z, hu, hv, hn, hs, ht⟩ := secant_pair m (lt_min hδ (by norm_num : (0 : ℝ) < 1/2)) h'
      have huδ := hu.trans (min_le_left δ (1/2))
      have hvδ := hv.trans (min_le_left δ (1/2))
      exact ⟨disk k u, disk j v, disk_compatible k (hu.trans (min_le_right ..)),
        disk_compatible j (hv.trans (min_le_right ..)), hn,
        by simp [transcript, hl k u huδ, hl j v hvδ, hs, ht]⟩
    · obtain ⟨ε, hε, hm⟩ := misses m (lt_of_not_ge h')
      let u : ℝ := min δ (min ε (1/2))
      have hu : 0 < u := lt_min hδ (lt_min hε (by norm_num))
      have hδ' : |u| ≤ δ := by rw [abs_of_pos hu]; exact min_le_left ..
      have hε' : |u| ≤ ε := by rw [abs_of_pos hu]; exact (min_le_right ..).trans (min_le_left ε (1/2))
      have hhalf : |u| ≤ 1/2 := by rw [abs_of_pos hu]; exact (min_le_right ..).trans (min_le_right ε (1/2))
      have h0δ : |(0 : ℝ)| ≤ δ := by simpa using hδ.le
      have h0ε : |(0 : ℝ)| ≤ ε := by simpa using hε.le
      refine ⟨disk false 0, disk false u, disk_compatible false (by norm_num), disk_compatible false hhalf, ?_, ?_⟩
      · intro heq
        have H := congrArg (inner ℝ (axis 0)) heq
        rw [coord0, coord0] at H
        linarith
      · simp [transcript, hl false 0 h0δ, hl false u hδ', hm false 0 h0ε, hm false u hε']

end CircleCross

open OMA.S_mo_140435 CircleCross

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140435.main) := by
  intro h
  obtain ⟨l, m, _, _, _, _, _, hinj⟩ := h (known 0) (known 1) 1 1 known_ne
    (by norm_num) (by norm_num) (by norm_num) ⟨disk false 0, disk_compatible false (by norm_num)⟩
  obtain ⟨s, t, hs, ht, hn, he⟩ := collision l m
  exact hn (hinj s t hs ht he)
