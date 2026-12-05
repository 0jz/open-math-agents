import OMAStatements.S_mo_485305

namespace OMA.Pillow
open Set Function Metric Real
open OMA.S_mo_485305 (Plane COD)
abbrev V := EuclideanSpace ℝ (Fin 3)
noncomputable def vec (x y z : ℝ) : V := WithLp.toLp 2 ![x,y,z]
@[simp] theorem vec0 (x y z : ℝ) : vec x y z 0 = x := rfl
@[simp] theorem vec1 (x y z : ℝ) : vec x y z 1 = y := rfl
@[simp] theorem vec2 (x y z : ℝ) : vec x y z 2 = z := rfl

theorem vext {p q : V} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i <;> assumption

theorem cvec {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => vec (f x) (g x) (h x) := by
  unfold vec
  apply (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp
  apply continuous_pi
  intro i
  fin_cases i <;> assumption

def surface : Set V := {p | |p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧ p 2 ^ 2 = (1 - p 0 ^ 2) * (1 - p 1 ^ 2)}
abbrev S := ↥surface
noncomputable def raw (a b : ℝ) : V := vec (cos a) (cos b) (sin a * sin b)
theorem raw_mem (a b : ℝ) : raw a b ∈ surface := by
  refine ⟨abs_cos_le_one a, abs_cos_le_one b, ?_⟩
  simp [raw, mul_pow, sin_sq]
noncomputable def p (a b : ℝ) : S := ⟨raw a b, raw_mem a b⟩
@[simp] theorem p0 (a b : ℝ) : (p a b).val 0 = cos a := rfl
@[simp] theorem p1 (a b : ℝ) : (p a b).val 1 = cos b := rfl
@[simp] theorem p2 (a b : ℝ) : (p a b).val 2 = sin a * sin b := rfl

theorem cp {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous (fun x => p (a x) (b x)) := by
  exact (cvec (continuous_cos.comp ha) (continuous_cos.comp hb)
    ((continuous_sin.comp ha).mul (continuous_sin.comp hb))).subtype_mk _
noncomputable def A (q : S) : ℝ := arccos (q.val 0)
noncomputable def B (q : S) : ℝ := arccos (q.val 1)
noncomputable def C (q : S) : ℝ := if 0 ≤ q.val 2 then B q else -B q

theorem represent (q : S) : p (A q) (C q) = q := by
  obtain ⟨hx, hy, he⟩ := q.property
  have ha : cos (A q) = q.val 0 := cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  have hb : cos (B q) = q.val 1 := cos_arccos (abs_le.mp hy).1 (abs_le.mp hy).2
  apply Subtype.ext
  apply vext
  · exact ha
  · change cos (C q) = _
    unfold C
    split <;> simp_all
  · change sin (A q) * sin (C q) = q.val 2
    have hsa : 0 ≤ sin (A q) := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
    have hsb : 0 ≤ sin (B q) := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
    have hh : (sin (A q) * sin (B q)) ^ 2 = q.val 2 ^ 2 := by
      rw [mul_pow, sin_sq, sin_sq, ha, hb, he]
    have hp := mul_nonneg hsa hsb
    unfold C
    split
    · nlinarith
    · rw [sin_neg, mul_neg]
      have := lt_of_not_ge ‹¬ 0 ≤ q.val 2›
      nlinarith

theorem compactS : IsCompact surface := by
  let T : Set (ℝ × ℝ) := Icc 0 π ×ˢ Icc (-π) π
  let f : ℝ × ℝ → V := fun x => raw x.1 x.2
  have hf : Continuous f := continuous_subtype_val.comp (cp continuous_fst continuous_snd)
  have h : f '' T = surface := by
    ext v
    constructor
    · rintro ⟨⟨a,b⟩, _, rfl⟩
      exact raw_mem a b
    · intro hv
      let q : S := ⟨v,hv⟩
      have hb0 : 0 ≤ B q := arccos_nonneg _
      have hb1 : B q ≤ π := arccos_le_pi _
      have hc : C q ∈ Icc (-π) π := by
        unfold C
        split <;> exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      exact ⟨(A q,C q), ⟨⟨arccos_nonneg _, arccos_le_pi _⟩, hc⟩, congrArg Subtype.val (represent q)⟩
  rw [← h]
  exact (isCompact_Icc.prod isCompact_Icc).image hf

instance : CompactSpace S := isCompact_iff_compactSpace.mp compactS

theorem p_period (a b : ℝ) (m n : ℤ) : p (a + (m : ℝ) * (2 * π)) (b + (n : ℝ) * (2 * π)) = p a b := by
  apply Subtype.ext
  apply vext <;> simp [p, raw]
theorem p_neg (a b : ℝ) : p (-a) (-b) = p a b := by
  apply Subtype.ext
  apply vext <;> simp [p, raw]

theorem signed {a b c d : ℝ} (h : p a b = p c d) :
    ((↑a : Angle) = ↑c ∧ (↑b : Angle) = ↑d) ∨
    ((↑a : Angle) = -↑c ∧ (↑b : Angle) = -↑d) := by
  have h0 : cos a = cos c := congrArg (fun q : S => q.val 0) h
  have h1 : cos b = cos d := congrArg (fun q : S => q.val 1) h
  have h2 : sin a * sin b = sin c * sin d := congrArg (fun q : S => q.val 2) h
  rcases Angle.cos_eq_iff_coe_eq_or_eq_neg.mp h0 with e | e <;>
    rcases Angle.cos_eq_iff_coe_eq_or_eq_neg.mp h1 with f | f
  · exact Or.inl ⟨e, f⟩
  · have es := congrArg Angle.sin e
    have fs := congrArg Angle.sin f
    simp at es fs
    have hz : sin c * sin d = 0 := by rw [es, fs, mul_neg] at h2; linarith
    rcases mul_eq_zero.mp hz with hc | hd
    · exact Or.inr ⟨e.trans (Angle.eq_neg_self_iff.mpr (Angle.sin_eq_zero_iff.mp (by simpa using hc))), f⟩
    · exact Or.inl ⟨e, f.trans (Angle.neg_eq_self_iff.mpr (Angle.sin_eq_zero_iff.mp (by simpa using hd)))⟩
  · have es := congrArg Angle.sin e
    have fs := congrArg Angle.sin f
    simp at es fs
    have hz : sin c * sin d = 0 := by rw [es, fs, neg_mul] at h2; linarith
    rcases mul_eq_zero.mp hz with hc | hd
    · exact Or.inl ⟨e.trans (Angle.neg_eq_self_iff.mpr (Angle.sin_eq_zero_iff.mp (by simpa using hc))), f⟩
    · exact Or.inr ⟨e, f.trans (Angle.eq_neg_self_iff.mpr (Angle.sin_eq_zero_iff.mp (by simpa using hd)))⟩
  · exact Or.inr ⟨e, f⟩
noncomputable abbrev P : ℝ := 2 * π
noncomputable abbrev α : ℝ := √2

theorem angdiff {a b : ℝ} (h : (↑a : Angle) = ↑b) : ∃ n : ℤ, a - b = (n : ℝ) * P := by
  have hh : (↑(a-b) : Angle) = 0 := by simp [Angle.coe_sub, h]
  obtain ⟨n, hn⟩ := Angle.coe_eq_zero_iff.mp hh
  exact ⟨n, by simpa [zsmul_eq_mul, mul_comm] using hn.symm⟩

noncomputable def run (t : ℝ) : S := p t (α*t)
noncomputable def corner : S := p 0 0
noncomputable def pole : S := p 0 π

theorem run_zero : run 0 = corner := by simp [run, corner]
theorem run_neg (t : ℝ) : run (-t) = run t := by simpa [run] using p_neg t (α*t)
theorem crun : Continuous run := cp continuous_id (continuous_const.mul continuous_id)

theorem irr_int {m n : ℤ} (h : α * (m : ℝ) = (n : ℝ)) : m = 0 := by
  by_contra hm
  exact (irrational_sqrt_two.mul_intCast hm).ne_rat (n : ℚ) (by simpa using h)

theorem run_eq {s t : ℝ} (h : run s = run t) : s = t ∨ s = -t := by
  have aux (u v : ℝ) (e : (↑u : Angle) = ↑v) (f : (↑(α*u) : Angle) = ↑(α*v)) : u = v := by
    obtain ⟨m, hm⟩ := angdiff e
    obtain ⟨n, hn⟩ := angdiff f
    have ht : (α * (m : ℝ) - (n : ℝ)) * P = 0 := by linear_combination -α * hm + hn
    have hz := irr_int (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (by positivity)))
    simpa [hz, sub_eq_zero] using hm
  rcases signed h with h | h
  · exact Or.inl (aux s t h.1 h.2)
  · exact Or.inr (aux s (-t) (by simpa only [Angle.coe_neg] using h.1)
      (by simpa only [mul_neg, Angle.coe_neg] using h.2))

noncomputable def groupL : AddSubgroup ℝ := AddSubgroup.closure {P, -(α*P)}
theorem inL {x : ℝ} : x ∈ groupL ↔ ∃ n m : ℤ, (n : ℝ) * P - (m : ℝ) * (α * P) = x := by
  unfold groupL
  rw [AddSubgroup.mem_closure_pair]
  simp [zsmul_eq_mul, sub_eq_add_neg]

theorem denseL : Dense (groupL : Set ℝ) := by
  have h : Dense (AddSubgroup.closure {-(α*P), P} : Set ℝ) := dense_addSubgroupClosure_pair_iff.mpr (by
    have hP : P ≠ 0 := by positivity
    rw [neg_div, mul_div_cancel_right₀ _ hP]
    exact irrational_sqrt_two.neg)
  simpa [groupL, pair_comm] using h

theorem orbit (a b : ℝ) : p a b ∈ range run ↔ b - α*a ∈ groupL := by
  constructor
  · rintro ⟨t, h⟩
    have aux (u : ℝ) (e : (↑a : Angle) = ↑u) (f : (↑b : Angle) = ↑(α*u)) : b - α*a ∈ groupL := by
      obtain ⟨m, hm⟩ := angdiff e
      obtain ⟨n, hn⟩ := angdiff f
      exact inL.mpr ⟨n,m, by linear_combination α * hm - hn⟩
    rcases signed h.symm with ⟨e,f⟩ | ⟨e,f⟩
    · exact aux t e f
    · exact aux (-t) (by simpa only [Angle.coe_neg] using e) (by simpa only [mul_neg, Angle.coe_neg] using f)
  · intro h
    obtain ⟨n,m,hm⟩ := inL.mp h
    refine ⟨a - (m : ℝ)*P, ?_⟩
    have hb : b = α*(a - (m : ℝ)*P) + (n : ℝ)*P := by linarith [show α * (a - (m : ℝ)*P) = α*a - (m : ℝ)*(α*P) by ring]
    have he := p_period (a - (m : ℝ)*P) (α*(a - (m : ℝ)*P)) m n
    rw [sub_add_cancel, ← hb] at he
    exact he.symm

theorem pole_not : pole ∉ range run := by
  intro h
  have ht := (orbit 0 π).mp h
  obtain ⟨n,m,hm⟩ := inL.mp ht
  have hh : ((2*(n : ℝ) - 2*(m : ℝ)*α)-1)*π = 0 := by linarith [show ((2*(n : ℝ) - 2*(m : ℝ)*α)-1)*π = (n : ℝ)*P - (m : ℝ)*(α*P) - π by ring]
  have hr : α * ((2*m : ℤ) : ℝ) = ((2*n-1 : ℤ) : ℝ) := by
    push_cast
    linarith [sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right pi_ne_zero)]
  have hz := irr_int hr
  have hm0 : m = 0 := by omega
  have hn : ((2*n-1 : ℤ) : ℝ) = 0 := by simpa [hm0] using hr.symm
  exact (show (2*n-1 : ℤ) ≠ 0 by omega) (by exact_mod_cast hn)

noncomputable def pa (a : ℝ) (b : Angle) : S :=
  ⟨vec (cos a) b.cos (sin a * b.sin), by
    induction b using Angle.induction_on with
    | h b => simpa [raw] using raw_mem a b⟩

theorem pa_coe (a b : ℝ) : pa a (↑b : Angle) = p a b := by
  apply Subtype.ext
  apply vext <;> simp [pa]

theorem cpa (a : ℝ) : Continuous (pa a) := by
  apply Continuous.subtype_mk
  exact cvec continuous_const Angle.continuous_cos (continuous_const.mul Angle.continuous_sin)

theorem tail_dense {c : ℝ} (hc : c ≤ 1) : Dense (run '' Ioi c) := by
  intro q
  let a := A q
  let b := C q
  have hα : Irrational ((α*P)/P) := by rw [mul_div_cancel_right₀ _ (by positivity : P ≠ 0)]; exact irrational_sqrt_two
  letI : Fact (0 < P) := ⟨by positivity⟩
  have hd' : DenseRange (fun n : ℕ => n • (↑(α*P) : AddCircle P)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr hα)
  have hd : DenseRange (fun n : ℕ => n • (↑(α*P) : Angle)) := hd'
  let d : Angle := ↑(α*(a+P))
  let f : Angle → S := fun x => pa a (d+x)
  have hf : Continuous f := (cpa a).comp (show Continuous (fun x : Angle => d+x) by fun_prop)
  apply closure_mono (t := run '' Ioi c) (s := f '' range (fun n : ℕ => n • (↑(α*P) : Angle)))
  · rintro _ ⟨_, ⟨n,rfl⟩,rfl⟩
    let t := a + ((n+1 : ℕ) : ℝ)*P
    have hnp : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have ht : c < t := by
      have ha : 0 ≤ a := arccos_nonneg _
      dsimp [t]
      nlinarith [mul_le_mul_of_nonneg_right hnp (show 0 ≤ P by positivity), pi_gt_three]
    refine ⟨t, ht, ?_⟩
    have hangle : d + n • (↑(α*P) : Angle) = (↑(α*t) : Angle) := by
      rw [← Angle.natCast_mul_eq_nsmul, ← Angle.coe_add]
      congr 1
      dsimp [t, d]
      push_cast
      ring
    change run t = pa a (d + n • (↑(α*P) : Angle))
    rw [hangle, pa_coe]
    change p t (α*t) = p a (α*t)
    simpa [t] using (p_period a (α*t) (n+1 : ℕ) 0)
  · apply image_closure_subset_closure_image hf
    refine ⟨(↑b : Angle)-d, hd _, ?_⟩
    change pa a (d + ((↑b : Angle)-d)) = q
    rw [add_sub_cancel, pa_coe]
    exact represent q

noncomputable def AA (q : S) : ℝ := arccos |q.val 0|
noncomputable def BB (q : S) : ℝ := arccos |q.val 1|
noncomputable def D (q : S) : ℝ := if 0 ≤ q.val 2 then |BB q - α * AA q| else |-(BB q) - α * AA q|

theorem CD : Continuous D := by
  have hx (i : Fin 3) : Continuous (fun q : S => q.val i) := by fun_prop
  have ha : Continuous AA := continuous_arccos.comp (hx 0).abs
  have hb : Continuous BB := continuous_arccos.comp (hx 1).abs
  apply Continuous.if _ (by fun_prop : Continuous fun q => |BB q - α * AA q|)
    (by fun_prop : Continuous fun q => |-(BB q) - α * AA q|)
  intro q hq
  have hz : 0 = q.val 2 := frontier_le_subset_eq continuous_const (hx 2) hq
  have he := q.property.2.2
  rw [← hz, zero_pow (by norm_num : 2 ≠ 0)] at he
  rcases mul_eq_zero.mp he.symm with h | h
  · have h0 : AA q = 0 := by
      apply arccos_eq_zero.mpr
      have ht : |q.val 0| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (q.val 0)]
    simp [h0]
  · have h0 : BB q = 0 := by
      apply arccos_eq_zero.mpr
      have ht : |q.val 1| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (q.val 1)]
    simp [h0]

def nearCorner : Set S := {q | 0 < q.val 0 ∧ 0 < q.val 1}
theorem nearOpen : IsOpen nearCorner := by
  have hx (i : Fin 3) : Continuous (fun q : S => q.val i) := by fun_prop
  exact (isOpen_lt continuous_const (hx 0)).inter (isOpen_lt continuous_const (hx 1))

theorem D_local {q : S} (hq : q ∈ nearCorner) : D q = |C q - α * A q| := by
  have h0 : 0 ≤ q.val 0 := hq.1.le
  have h1 : 0 ≤ q.val 1 := hq.2.le
  simp [D, C, AA, BB, A, B, abs_of_nonneg h0, abs_of_nonneg h1]
  split <;> rfl

theorem zeroD (q : S) (hq : q ∈ nearCorner) (hd : D q ∈ groupL)
    (hn : q ∉ run '' Ioi 0) : q = corner := by
  rw [D_local hq] at hd
  have hh : C q - α*A q ∈ groupL := by
    rcases le_or_gt 0 (C q - α*A q) with h | h
    · rwa [abs_of_nonneg h] at hd
    · rw [abs_of_neg h] at hd
      exact groupL.neg_mem_iff.mp hd
  obtain ⟨s, hs⟩ := (orbit _ _).mpr hh
  rw [represent] at hs
  rcases lt_trichotomy s 0 with h | rfl | h
  · exact (hn ⟨-s, neg_pos.mpr h, (run_neg s).trans hs⟩).elim
  · exact hs.symm.trans run_zero
  · exact (hn ⟨s, h, hs⟩).elim

theorem isolated_path (γ : ℝ → S) (hc : Continuous γ)
    (h0 : γ 0 = corner) (ha : ∀ t, γ t ∉ run '' Ioi 0) : ∀ t, γ t = corner := by
  let K : Set ℝ := γ ⁻¹' {corner}
  have hk : IsClosed K := isClosed_singleton.preimage hc
  have ho : IsOpen K := by
    rw [Metric.isOpen_iff]
    intro t ht
    have ht' : γ t = corner := ht
    have hp : corner ∈ nearCorner := by
      change 0 < (p 0 0).val 0 ∧ 0 < (p 0 0).val 1
      simp
    obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp (nearOpen.preimage hc) t (show γ t ∈ nearCorner by rwa [ht'])
    refine ⟨ε, he, ?_⟩
    intro u hu
    have heq : D (γ t) = 0 := by
      rw [ht', D_local hp]
      simp [corner, A, B, C]
    have hzero : D (γ u) = 0 := by
      by_contra hne
      have hpos : 0 < D (γ u) := lt_of_le_of_ne (by rw [D_local (hb hu)]; exact abs_nonneg _) (Ne.symm hne)
      obtain ⟨d, hdI, hdL⟩ := denseL.inter_open_nonempty (Ioo 0 (D (γ u))) isOpen_Ioo (nonempty_Ioo.mpr hpos)
      have hpc : IsPreconnected (ball t ε) := (convex_ball t ε).isPreconnected
      have hct : t ∈ ball t ε := mem_ball_self he
      have hIV := hpc.intermediate_value hct hu (CD.comp hc).continuousOn
      obtain ⟨v, hv, hfv⟩ := hIV (show d ∈ Icc (D (γ t)) (D (γ u)) from ⟨by rw [heq]; exact hdI.1.le, hdI.2.le⟩)
      have hdv : D (γ v) ∈ groupL := by change D (γ v) = d at hfv; rwa [hfv]
      have hv' := zeroD _ (hb hv) hdv (ha v)
      have hsame : D (γ v) = D (γ t) := congrArg D (hv'.trans ht'.symm)
      change D (γ v) = d at hfv
      rw [heq, hfv] at hsame
      exact hdI.1.ne' hsame
    exact zeroD _ (hb hu) (hzero ▸ groupL.zero_mem) (ha u)
  have hK : K = univ := IsClopen.eq_univ ⟨hk,ho⟩ ⟨0,h0⟩
  intro t
  have ht : t ∈ K := hK.symm ▸ mem_univ _
  exact ht

noncomputable def clamp (e x : ℝ) : ℝ := max (-e) (min e x)
theorem clamp_bounds {e : ℝ} (he : 0 ≤ e) (x : ℝ) : clamp e x ∈ Icc (-e) e :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem cos_two {a e : ℝ} (he : 0 < e) (he' : e < π) : cos (a+e) ≠ cos a ∨ cos (a-e) ≠ cos a := by
  by_contra! h
  rw [cos_add] at h
  rcases h with ⟨hx, hy⟩
  rw [cos_sub] at hy
  have hs : sin a * sin e = 0 := by linarith
  have hc : cos a * (cos e - 1) = 0 := by linarith
  have hsin := (mul_eq_zero.mp hs).resolve_right (sin_pos_of_pos_of_lt_pi he he').ne'
  have hcos := (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr (show cos e ≠ 1 from
    (show cos e < cos 0 from strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨he.le, he'.le⟩ he).ne.trans_eq cos_zero))
  have := sin_sq_add_cos_sq a
  rw [hsin, hcos] at this
  norm_num at this

def Good (c : ℝ) : Set S := {q | q ≠ pole ∧ q ∉ run '' Ioi c}

theorem cornerGood : corner ∈ Good 0 := by
  refine ⟨fun h => pole_not ⟨0,run_zero.trans h⟩, ?_⟩
  rintro ⟨t,ht,he⟩
  change 0 < t at ht
  rcases run_eq (he.trans run_zero.symm) with h | h <;> linarith

theorem nonconstant_paths (q : S) (hq : q ∈ Good 1) :
    ∃ γ : ℝ → S, Continuous γ ∧ γ 0 = q ∧ (∀ x, γ x ∈ Good 1) ∧ ∃ x, γ x ≠ q := by
  by_cases horb : q ∈ range run
  · obtain ⟨s, hs⟩ := horb
    have ht : run |s| = q := by
      rcases le_or_gt 0 s with h | h
      · simpa [abs_of_nonneg h] using hs
      · rw [abs_of_neg h, run_neg, hs]
    have hts : |s| ≤ 1 := le_of_not_gt fun h => hq.2 ⟨|s|, h, ht⟩
    let d : ℝ := if |s| = 0 then 1 else 0
    have hd0 : 0 ≤ d := by dsimp [d]; split <;> norm_num
    have hd1 : d ≤ 1 := by dsimp [d]; split <;> norm_num
    have hd : d ≠ |s| := by
      dsimp [d]
      split
      · rename_i h; rw [h]; norm_num
      · exact Ne.symm (by assumption)
    let w (x : ℝ) := min 1 (max 0 x)
    let v (x : ℝ) := (1 - w x) * |s| + w x * d
    have hw (x : ℝ) : w x ∈ Icc 0 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hv (x : ℝ) : v x ∈ Icc 0 1 := by
      refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr (hw x).2) (abs_nonneg _)) (mul_nonneg (hw x).1 hd0), ?_⟩
      have h1 := mul_le_mul_of_nonneg_left hts (sub_nonneg.mpr (hw x).2)
      have h2 := mul_le_mul_of_nonneg_left hd1 (hw x).1
      dsimp [v]
      linarith
    have cv : Continuous v := by dsimp [v,w]; fun_prop
    have hzero : v 0 = |s| := by dsimp [v,w]; norm_num
    have hone : v 1 = d := by dsimp [v,w]; norm_num
    refine ⟨run ∘ v, crun.comp cv, by simp [hzero, ht], ?_, ?_⟩
    · intro x
      refine ⟨fun e => pole_not ⟨v x,e⟩, ?_⟩
      rintro ⟨y, hy, hxy⟩
      change 1 < y at hy
      rcases run_eq hxy with h | h <;> linarith [(hv x).1, (hv x).2]
    · refine ⟨1, ?_⟩
      change run (v 1) ≠ q
      rw [hone, ← ht]
      intro heq
      rcases run_eq heq with h | h
      · exact hd h
      · exact hd (by linarith [abs_nonneg s])
  · let a := A q
    let b := C q
    let f (t : ℝ) := p (a+t) (b+α*t)
    have hf : Continuous f := cp (by fun_prop) (by fun_prop)
    have hzero : f 0 = q := by simpa [f,a,b] using represent q
    have hs : IsOpen (f ⁻¹' ({pole}ᶜ : Set S)) := isClosed_singleton.isOpen_compl.preimage hf
    obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hs 0 (by simpa [hzero] using hq.1)
    let e := min (ε/2) (π/2)
    have he0 : 0 < e := lt_min (by linarith) (by positivity)
    have he1 : e < ε := (min_le_left _ _).trans_lt (by linarith)
    have he2 : e < π := (min_le_right _ _).trans_lt (by linarith [pi_pos])
    have hc : Continuous (clamp e) := by unfold clamp; fun_prop
    have hcl0 : clamp e 0 = 0 := by simp [clamp, min_eq_right he0.le, max_eq_right (by linarith : -e ≤ 0)]
    refine ⟨f ∘ clamp e, hf.comp hc, by simp [hcl0,hzero], ?_, ?_⟩
    · intro x
      have hh := clamp_bounds he0.le x
      refine ⟨?_, ?_⟩
      · have hm : clamp e x ∈ ball (0:ℝ) ε := by
          rw [mem_ball, Real.dist_eq, sub_zero]
          exact (abs_le.mpr hh).trans_lt he1
        exact hb hm
      · intro h
        apply horb
        rw [← represent q, orbit]
        have h' : f (clamp e x) ∈ range run := image_subset_range _ _ h
        have heq : b+α*clamp e x - α*(a+clamp e x) = C q - α*A q := by dsimp [a,b]; ring
        rw [← heq, ← orbit]
        exact h'
    · have hcoord : q.val 0 = cos a := (congrArg (fun r : S => r.val 0) (represent q)).symm
      rcases cos_two (a := a) he0 he2 with h | h
      · refine ⟨e, ?_⟩
        intro heq
        have hcl : clamp e e = e := by simp [clamp, max_eq_right (by linarith : -e ≤ e)]
        apply h
        simpa [hcl, f, hcoord] using congrArg (fun r : S => r.val 0) heq
      · refine ⟨-e, ?_⟩
        intro heq
        have hcl : clamp e (-e) = -e := by simp [clamp, min_eq_right (by linarith : -e ≤ e)]
        apply h
        simpa [hcl, f, hcoord, sub_eq_add_neg] using congrArg (fun r : S => r.val 0) heq

theorem incompatible : ¬ Nonempty (↥(Good 0) ≃ₜ ↥(Good 1)) := by
  rintro ⟨e⟩
  let o : ↥(Good 0) := ⟨corner, cornerGood⟩
  let q := e o
  obtain ⟨γ,hc,h0,hg,x,hx⟩ := nonconstant_paths q.val q.property
  let γ' (t : ℝ) : ↥(Good 1) := ⟨γ t, hg t⟩
  let ψ (t : ℝ) : S := (e.symm (γ' t)).val
  have hcc : Continuous ψ := continuous_subtype_val.comp (e.symm.continuous.comp (hc.subtype_mk _))
  have hs : γ' 0 = q := Subtype.ext h0
  have hψ0 : ψ 0 = corner := by change (e.symm (γ' 0)).val = _; rw [hs]; simp [q,o]
  have ht := isolated_path ψ hcc hψ0 (fun t => (e.symm (γ' t)).property.2) x
  apply hx
  have hh : e.symm (γ' x) = o := Subtype.ext ht
  have he := e.symm.injective (hh.trans (e.symm_apply_apply o).symm)
  exact congrArg Subtype.val he

abbrev Sp := ↥(sphere (0 : V) 1)

theorem sne (p : S) : (p : V) ≠ 0 := by
  intro hp
  have h := p.property.2.2
  rw [hp] at h
  norm_num at h

noncomputable def rad (p : S) : Sp := ⟨ ‖(p : V)‖⁻¹ • (p : V), by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sne p))]⟩

theorem rad_cont : Continuous rad := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.norm.inv₀ fun p => norm_ne_zero_iff.mpr (sne p)).smul continuous_subtype_val

theorem sq_le {x y : ℝ} (h : |x| ≤ |y|) : x ^ 2 ≤ y ^ 2 := by
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2

theorem surf_order {p q : S} {r : ℝ} (hr : 1 < r) (he : (q : V) = r • (p : V)) : False := by
  have eqc (i : Fin 3) : (q : V) i = r * (p : V) i := by rw [he]; rfl
  have leq (i : Fin 3) : |(p : V) i| ≤ |(q : V) i| := by
    rw [eqc, abs_mul, abs_of_pos (by linarith : 0 < r)]
    nlinarith [abs_nonneg ((p : V) i)]
  have hstrict (i : Fin 3) (hi : (p : V) i ≠ 0) : (p : V) i ^ 2 < (q : V) i ^ 2 := by
    have hl : |(p : V) i| < |(q : V) i| := by
      rw [eqc, abs_mul, abs_of_pos (by linarith : 0 < r)]
      nlinarith [abs_pos.mpr hi]
    simpa [sq_abs] using pow_lt_pow_left₀ hl (abs_nonneg ((p : V) i)) (by decide : 2 ≠ 0)
  obtain ⟨hqx, hqy, hqe⟩ := q.property
  obtain ⟨hpx, hpy, hpe⟩ := p.property
  have hx : 0 ≤ 1 - (q : V) 0 ^ 2 := by nlinarith [(abs_le.mp hqx).1, (abs_le.mp hqx).2]
  have hy : 0 ≤ 1 - (q : V) 1 ^ 2 := by nlinarith [(abs_le.mp hqy).1, (abs_le.mp hqy).2]
  have hx' : 1 - (q : V) 0 ^ 2 ≤ 1 - (p : V) 0 ^ 2 := by linarith [sq_le (leq 0)]
  have hy' : 1 - (q : V) 1 ^ 2 ≤ 1 - (p : V) 1 ^ 2 := by linarith [sq_le (leq 1)]
  by_cases hz : (p : V) 2 = 0
  · have hh : (1 - (p : V) 0 ^ 2) * (1 - (p : V) 1 ^ 2) = 0 := by rw [← hpe, hz]; norm_num
    rcases mul_eq_zero.mp hh with h | h
    · have ht := hstrict 0 (by intro hh; rw [hh] at h; norm_num at h)
      linarith
    · have ht := hstrict 1 (by intro hh; rw [hh] at h; norm_num at h)
      linarith
  · have hh := mul_le_mul hx' hy' hy (hx.trans hx')
    rw [← hpe, ← hqe] at hh
    exact (not_lt_of_ge hh) (hstrict 2 hz)

theorem rad_inj : Injective rad := by
  intro p q h
  have ht := congrArg Subtype.val h
  change ‖(p : V)‖⁻¹ • (p : V) = ‖(q : V)‖⁻¹ • (q : V) at ht
  have hp := norm_pos_iff.mpr (sne p)
  have hq := norm_pos_iff.mpr (sne q)
  have aux {p q : S} (ht : ‖(p : V)‖⁻¹ • (p : V) = ‖(q : V)‖⁻¹ • (q : V)) :
      (q : V) = (‖(q : V)‖ / ‖(p : V)‖) • (p : V) := by
    have h' := congrArg (fun z : V => ‖(q : V)‖ • z) ht
    simpa [smul_smul, div_eq_mul_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sne q))] using h'.symm
  rcases lt_trichotomy ‖(p : V)‖ ‖(q : V)‖ with hl | he | hg
  · exact (surf_order ((lt_div_iff₀ hp).mpr (by simpa using hl)) (aux ht)).elim
  · apply Subtype.ext
    simpa [← he, div_self hp.ne'] using (aux ht).symm
  · exact (surf_order ((lt_div_iff₀ hq).mpr (by simpa using hg)) (aux ht.symm)).elim

theorem rad_surj : Surjective rad := by
  intro u
  let v : V := u.val
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  let M : ℝ := max (|v 0|) (max (|v 1|) (|v 2|))
  have hi (i : Fin 3) : |v i| ≤ M := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0 < M := by
    by_contra! hn
    have hh (i : Fin 3) : v i = 0 := abs_eq_zero.mp (le_antisymm ((hi i).trans hn) (abs_nonneg _))
    have hz : v = 0 := by ext i; exact hh i
    simp [hz] at hv
  obtain ⟨i, hMi⟩ : ∃ i : Fin 3, |v i| = M := by
    dsimp [M]
    rcases max_cases (|v 0|) (max (|v 1|) (|v 2|)) with h | h
    · exact ⟨0, h.1.symm⟩
    · rcases max_cases (|v 1|) (|v 2|) with h' | h'
      · exact ⟨1, (h.1.trans h'.1).symm⟩
      · exact ⟨2, (h.1.trans h'.1).symm⟩
  let f (r : ℝ) := (r * v 2) ^ 2 - (1 - (r * v 0) ^ 2) * (1 - (r * v 1) ^ 2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hlim {r : ℝ} (hr : r ∈ Icc 0 M⁻¹) (j : Fin 3) : |r * v j| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hr.1]
    calc
      r * |v j| ≤ M⁻¹ * M := mul_le_mul hr.2 (hi j) (abs_nonneg _) (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hex : |M⁻¹ * v i| = 1 := by rw [abs_mul, abs_of_pos (inv_pos.mpr hM), hMi, inv_mul_cancel₀ hM.ne']
  have hsq : (M⁻¹ * v i) ^ 2 = 1 := by
    calc
      (M⁻¹ * v i) ^ 2 = |M⁻¹ * v i| ^ 2 := (sq_abs _).symm
      _ = 1 := by rw [hex]; norm_num
  have he : 0 ≤ f M⁻¹ := by
    have hbound (j : Fin 3) : (M⁻¹ * v j) ^ 2 ≤ 1 := by
      have hj := hlim ⟨(inv_pos.mpr hM).le, le_rfl⟩ j
      have hh : |M⁻¹ * v j| ≤ |(1 : ℝ)| := by rwa [abs_one]
      convert sq_le hh using 1 <;> norm_num
    fin_cases i
    · change (M⁻¹ * v 0) ^ 2 = 1 at hsq
      dsimp [f]; rw [hsq]; simp; positivity
    · change (M⁻¹ * v 1) ^ 2 = 1 at hsq
      dsimp [f]; rw [hsq]; simp; positivity
    · change (M⁻¹ * v 2) ^ 2 = 1 at hsq
      dsimp [f]; rw [hsq]
      have hprod := mul_le_mul (show 1 - (M⁻¹ * v 0) ^ 2 ≤ 1 by nlinarith) (show 1 - (M⁻¹ * v 1) ^ 2 ≤ 1 by nlinarith) (sub_nonneg.mpr (hbound 1)) (by norm_num : (0:ℝ) ≤ 1)
      linarith
  have hzero : f 0 = -1 := by norm_num [f]
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc (inv_pos.mpr hM).le hf.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f M⁻¹) from ⟨by rw [hzero]; norm_num, he⟩)
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; rw [hzero] at hfr; norm_num at hfr)
  let q : S := ⟨r • v, hlim hr 0, hlim hr 1, sub_eq_zero.mp hfr⟩
  refine ⟨q, Subtype.ext ?_⟩
  change ‖r • v‖⁻¹ • (r • v) = v
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp, hv, mul_one, smul_smul, inv_mul_cancel₀ hrp.ne', one_smul]

noncomputable def radHome : S ≃ₜ Sp :=
  rad_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective rad ⟨rad_inj, rad_surj⟩)

abbrev Punct := ↥({pole}ᶜ : Set S)
noncomputable def project : Punct ≃ₜ Plane := by
  letI : Fact (Module.finrank ℝ V = 2 + 1) := ⟨by simp⟩
  let e := stereographic' 2 (radHome pole)
  let i : Punct ≃ₜ ↥({radHome pole}ᶜ : Set Sp) := radHome.subtype (fun q => not_congr radHome.injective.eq_iff.symm)
  exact i.trans ((Homeomorph.setCongr (stereographic'_source (radHome pole)).symm).trans
    (e.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr (stereographic'_target (radHome pole))).trans (Homeomorph.Set.univ Plane))))

noncomputable def tail (c x : ℝ) : Punct :=
  ⟨run (c+exp x), fun h => pole_not ⟨_, h⟩⟩
noncomputable def curve (c : ℝ) : ℝ → Plane := project ∘ tail c

theorem range_iff (c : ℝ) (x : Punct) :
    project x ∈ range (curve c) ↔ x.val ∈ run '' Ioi c := by
  constructor
  · rintro ⟨s, hs⟩
    have he := project.injective hs
    exact ⟨c+exp s, by simp [exp_pos], congrArg Subtype.val he⟩
  · rintro ⟨t, ht, he⟩
    refine ⟨log (t-c), project.injective.eq_iff.mpr ?_⟩
    apply Subtype.ext
    change run (c + exp (log (t-c))) = x.val
    rw [exp_log (sub_pos.mpr ht), show c + (t-c) = t by ring, he]

theorem curveCOD (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : COD 0 (curve c) := by
  have hcv : Continuous (tail c) :=
    (crun.comp (continuous_const.add continuous_exp)).subtype_mk _
  refine ⟨contDiff_zero.mpr (project.continuous.comp hcv), ?_, ?_⟩
  · intro x y h
    have hh : run (c+exp x) = run (c+exp y) := congrArg Subtype.val (project.injective h)
    rcases run_eq hh with hh | hh
    · exact exp_injective (by linarith)
    · linarith [exp_pos x, exp_pos y]
  · have hv : IsOpenMap ((↑) : Punct → S) := isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap
    have hdd := (tail_dense hc1).preimage hv
    have hde : DenseRange (tail c) := by
      apply hdd.mono
      rintro x ⟨t, ht, h⟩
      refine ⟨log (t-c), Subtype.ext ?_⟩
      change run (c + exp (log (t-c))) = x.val
      rw [exp_log (sub_pos.mpr ht), show c + (t-c) = t by ring, h]
    exact project.surjective.denseRange.comp hde project.continuous

noncomputable def identify (c : ℝ) : ↥(Good c) ≃ₜ ↥((range (curve c))ᶜ) where
  toFun q := ⟨project ⟨q.val,q.property.1⟩, fun h => q.property.2 ((range_iff c _).mp h)⟩
  invFun y := ⟨(project.symm y.val).val, (project.symm y.val).property, by
    intro h
    have hz := (range_iff c _).mpr h
    rw [project.apply_symm_apply] at hz
    exact y.property hz⟩
  left_inv q := by apply Subtype.ext; change (project.symm (project ⟨q.val,q.property.1⟩)).val = q.val; simp
  right_inv y := by apply Subtype.ext; exact project.apply_symm_apply y.val
  continuous_toFun := (project.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp (project.symm.continuous.comp continuous_subtype_val)).subtype_mk _

end OMA.Pillow

open OMA.Pillow

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485305.main) := by
  intro h
  have hh : OMA.S_mo_485305.ComplementsHomeomorphic 0 := h 0 0
  obtain ⟨e⟩ := hh (curve 0) (curve 1) (curveCOD 0 (by norm_num) (by norm_num))
    (curveCOD 1 (by norm_num) (by norm_num))
  exact incompatible ⟨(identify 0).trans (e.trans (identify 1).symm)⟩
