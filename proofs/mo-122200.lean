import OMAStatements.S_mo_122200
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

open Cardinal Set
namespace OMAAux

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := ↥(Metric.sphere (0 : E n) 1)
abbrev Good (n : ℕ) : Set (Fin n → S n) :=
  {f | ∀ j k, j ≠ k → inner ℝ (f j).val (f k).val = 0}

-- Select one point in each required fiber of a Cantor surjection.
lemma parametrization {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (m : ℕ) (k : Fin m) (A : Set X) :
    ∃ V : Set (E m), ∃ f : ↥V → X, Continuous f ∧ Function.Injective f ∧ Set.range f = A := by
  classical
  obtain ⟨q, hqc, hqs⟩ := exists_nat_bool_continuous_surjective_of_compact X
  let g : ↥cantorSet → X := q ∘ cantorSetHomeomorphNatToBool
  have hgc : Continuous g := hqc.comp cantorSetHomeomorphNatToBool.continuous
  have hgs : Function.Surjective g := hqs.comp cantorSetHomeomorphNatToBool.surjective
  choose r hr using hgs
  let e : X → E m := fun x => EuclideanSpace.single k (r x).val
  have he (x : X) : (e x).ofLp k = (r x).val := by simp [e]
  let V := e '' A
  let d : ↥V → ↥cantorSet := fun z => ⟨z.val.ofLp k, by
    obtain ⟨x, hx, h⟩ := z.property
    rw [← h, he]
    exact (r x).property⟩
  have hd : Continuous d := ((EuclideanSpace.proj k : E m →L[ℝ] ℝ).continuous.comp continuous_subtype_val).subtype_mk _
  have hde (x : X) (hx : x ∈ A) : d ⟨e x, ⟨x, hx, rfl⟩⟩ = r x := Subtype.ext (he x)
  refine ⟨V, g ∘ d, hgc.comp hd, ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ h
    change g (d ⟨e x, _⟩) = g (d ⟨e y, _⟩) at h
    rw [hde x hx, hde y hy, hr, hr] at h
    exact Subtype.ext (congrArg e h)
  · ext x
    constructor
    · rintro ⟨⟨_, y, hy, rfl⟩, h⟩
      change g (d ⟨e y, _⟩) = x at h
      rw [hde y hy, hr] at h
      exact h ▸ hy
    · intro hx
      refine ⟨⟨e x, x, hx, rfl⟩, ?_⟩
      change g (d ⟨e x, _⟩) = x
      rw [hde x hx, hr]

lemma sphere_nonempty {n : ℕ} (k : Fin n) : Nonempty (S n) := by
  exact ⟨⟨EuclideanSpace.single k 1, by simp⟩⟩

lemma size {n : ℕ} (k : Fin n) : Cardinal.mk (Fin n × S n) ≤ Cardinal.mk ℝ := by
  letI := sphere_nonempty k
  obtain ⟨f,_,hf⟩ := exists_nat_bool_continuous_surjective_of_compact (S n)
  have hs : Cardinal.mk (S n) ≤ Cardinal.continuum := by
    simpa only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.two_power_aleph0] using Cardinal.mk_le_of_surjective hf
  simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real]
  exact Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum
    ((Cardinal.lt_aleph0_of_finite (Fin n)).le.trans Cardinal.aleph0_le_continuum) hs

lemma avoid {I B X Y : Type} [Finite I] {p : I → Y → X} {u : B → Option Y}
    (hb : Cardinal.mk B < Cardinal.mk ℝ) (i : I) (F : ℝ → Y)
    (hinj : ∀ j, j ≠ i → Function.Injective (fun t => p j (F t))) :
    ∃ t, ∀ (b : B) (y : Y), u b = some y → ∀ j, j ≠ i → p j (F t) ≠ p j y := by
  classical
  by_contra H
  push Not at H
  choose b y hu j hj h using H
  have hi : Function.Injective (fun t => (j t, b t)) := by
    intro s t he
    have h1 : j s = j t := congrArg Prod.fst he
    have h2 : b s = b t := congrArg Prod.snd he
    have h3 : y s = y t := Option.some.inj ((hu s).symm.trans (h2 ▸ hu t))
    apply hinj (j s) (hj s)
    change p (j s) (F s) = p (j s) (F t)
    exact (h s).trans (by rw [h1, h3, h t])
  have hc : Cardinal.mk (I × B) < Cardinal.mk ℝ := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_mk ℝ)
      ((Cardinal.lt_aleph0_of_finite I).trans (Cardinal.aleph0_lt_mk (α := ℝ))) hb
  exact (not_le_of_gt hc) (Cardinal.mk_le_of_injective hi)

-- Go through all requested coordinate values in a cardinal well-order.
lemma matching {I X Y : Type} [Finite I] (p : I → Y → X)
    (hsize : Cardinal.mk (I × X) ≤ Cardinal.mk ℝ)
    (hsupply : ∀ i x, ∃ F : ℝ → Y, (∀ t, p i (F t) = x) ∧
      ∀ j, j ≠ i → Function.Injective (fun t => p j (F t))) :
    ∃ A : Set Y, ∀ i, Function.Bijective (fun y : ↥A => p i y.val) := by
  classical
  obtain ⟨lo, wf, hord⟩ := Cardinal.exists_ord_eq_type_lt (I × X)
  letI : LinearOrder (I × X) := lo
  letI : WellFoundedLT (I × X) := wf
  let Old (a : I × X) (f : ∀ b : I × X, b < a → Option Y) (i : I) (x : X) :=
    ∃ (b : I × X) (h : b < a) (y : Y), f b h = some y ∧ p i y = x
  have step (a : I × X) (f : ∀ b : I × X, b < a → Option Y) :
      ∃ o : Option Y, (∀ y, o = some y → ∀ j, ¬ Old a f j (p j y)) ∧
        (Old a f a.1 a.2 ∨ ∃ y, o = some y ∧ p a.1 y = a.2) := by
    by_cases h : Old a f a.1 a.2
    · exact ⟨none, by simp, Or.inl h⟩
    obtain ⟨F,hF,hi⟩ := hsupply a.1 a.2
    have hb : Cardinal.mk ↥(Set.Iio a) < Cardinal.mk ℝ :=
      (Cardinal.mk_Iio_lt a hord).trans_le hsize
    obtain ⟨t,ht⟩ := avoid (p := p) (u := fun b : ↥(Set.Iio a) => f b.val b.property) hb a.1 F hi
    refine ⟨some (F t), ?_, Or.inr ⟨F t, rfl, hF t⟩⟩
    rintro y ⟨rfl⟩ j ⟨b, hba, z, hbf, hp⟩
    by_cases hj : j = a.1
    · subst j
      exact h ⟨b, hba, z, hbf, hp.trans (hF t)⟩
    · exact ht ⟨b, hba⟩ z hbf j hj hp.symm
  let g : I × X → Option Y := wellFounded_lt.fix (fun a f => (step a f).choose)
  have hg (a : I × X) :
      (∀ y, g a = some y → ∀ j, ¬ Old a (fun b _ => g b) j (p j y)) ∧
      (Old a (fun b _ => g b) a.1 a.2 ∨ ∃ y, g a = some y ∧ p a.1 y = a.2) := by
    have he : g a = (step a (fun b _ => g b)).choose :=
      wellFounded_lt.fix_eq (fun a f => (step a f).choose) a
    rw [he]
    exact (step a (fun b _ => g b)).choose_spec
  let A : Set Y := {y | ∃ a, g a = some y}
  refine ⟨A, fun j => ⟨?_, ?_⟩⟩
  · rintro ⟨y,a,ha⟩ ⟨z,b,hb⟩ h
    change p j y = p j z at h
    apply Subtype.ext
    rcases lt_trichotomy a b with hab | hab | hab
    · exact False.elim ((hg b).1 z hb j ⟨a, hab, y, ha, h⟩)
    · exact Option.some.inj (ha.symm.trans (hab ▸ hb))
    · exact False.elim ((hg a).1 y ha j ⟨b, hab, z, hb, h.symm⟩)
  · intro x
    rcases (hg (j,x)).2 with ⟨b, hb, y, hby, hy⟩ | ⟨y, hby, hy⟩
    · exact ⟨⟨y, b, hby⟩, hy⟩
    · exact ⟨⟨y, (j,x), hby⟩, hy⟩

noncomputable def basisVec {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i 1

lemma basisVec_norm {n : ℕ} (i : Fin n) : ‖basisVec i‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).norm_eq_one i

-- The reflecting line stays orthogonal to the fixed column and varies
-- injectively in projective direction, as seen by every other column.
lemma supply {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (x : S n) :
    ∃ F : ℝ → ↥(Good n), (∀ t, (F t).val i = x) ∧
      ∀ j, j ≠ i → Function.Injective (fun t => (F t).val j) := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have hac : a ≠ c := by intro h; exact Nat.zero_ne_add_one _ (congrArg Fin.val h)
  have hbc : b ≠ c := by intro h; have hh := congrArg Fin.val h; simp [b, c] at hh
  obtain ⟨k,l,hki,hli,hlk⟩ : ∃ k l : Fin n, k ≠ i ∧ l ≠ i ∧ l ≠ k := by
    by_cases hia : i = a
    · exact ⟨b,c,hia ▸ hab.symm,hia ▸ hac.symm,hbc.symm⟩
    by_cases hib : i = b
    · exact ⟨a,c,hib ▸ hab,hib ▸ hbc.symm,hac.symm⟩
    exact ⟨a,b,Ne.symm hia,Ne.symm hib,hab.symm⟩
  let u := -basisVec i
  let L : E n ≃ₗᵢ[ℝ] E n := (ℝ ∙ (u - x.val))ᗮ.reflection
  have hL : L (-basisVec i) = x.val := by
    have hx : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    apply Submodule.reflection_sub
    simp [u, basisVec_norm, hx]
  let v : ℝ → E n := fun t => WithLp.toLp 2 (fun j => if j = i then 0 else if j = k then Real.exp t else 1)
  have hv (t : ℝ) (j : Fin n) : (v t).ofLp j = (if j = i then 0 else if j = k then Real.exp t else 1) := rfl
  have hvn (t : ℝ) (j : Fin n) (hj : j ≠ i) : (v t).ofLp j ≠ 0 := by
    rw [hv, if_neg hj]
    split_ifs <;> simp [Real.exp_ne_zero]
  let R : ℝ → E n ≃ₗᵢ[ℝ] E n := fun t => (ℝ ∙ v t).reflection
  let C : ℝ → Fin n → ℝ := fun t j => 2 * ((v t).ofLp j / ‖v t‖ ^ 2)
  have hR (t : ℝ) (j : Fin n) : R t (basisVec j) = C t j • v t - basisVec j := by
    dsimp [R, C, basisVec]
    rw [Submodule.reflection_singleton_apply, EuclideanSpace.inner_single_right, ← smul_assoc]
    simp
  let F : ℝ → Fin n → S n := fun t j => ⟨L (R t (basisVec j)), by simp [basisVec_norm]⟩
  have hF (t : ℝ) : F t ∈ Good n := by
    intro j k hjk
    change inner ℝ (L (R t (basisVec j))) (L (R t (basisVec k))) = 0
    rw [L.inner_map_map, (R t).inner_map_map]
    exact (orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)) j k).trans (if_neg hjk)
  refine ⟨fun t => ⟨F t, hF t⟩, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    change L (R t (basisVec i)) = x.val
    rw [hR, show C t i = 0 by simp [C, hv], zero_smul, zero_sub, hL]
  · intro j hj s t h
    have hh : R s (basisVec j) = R t (basisVec j) := L.injective (congrArg Subtype.val h)
    rw [hR, hR] at hh
    have hvec : C s j • v s = C t j • v t := by
      simpa only [sub_add_cancel] using congrArg (fun z : E n => z + basisVec j) hh
    have hc : C s j = C t j := by
      have h' := congrArg (fun z : E n => z.ofLp l) hvec
      simpa [PiLp.smul_apply, hv, hli, hlk] using h'
    have hnC : C t j ≠ 0 := by
      apply mul_ne_zero (by norm_num)
      apply div_ne_zero (hvn t j hj)
      apply pow_ne_zero _ (norm_ne_zero_iff.mpr _)
      intro h0
      apply hvn t j hj
      simp [h0]
    have h' := congrArg (fun z : E n => z.ofLp k) hvec
    have h'' : C t j * Real.exp s = C t j * Real.exp t := by
      simpa [PiLp.smul_apply, hv, hki, hc] using h'
    exact Real.exp_injective (mul_left_cancel₀ hnC h'')

noncomputable def turn (x : E 2) : E 2 := WithLp.toLp 2 ![-x.ofLp 1, x.ofLp 0]

lemma turn_orth (x : E 2) : inner ℝ x (turn x) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [turn, RCLike.inner_apply]
  ring

lemma turn_norm (x : E 2) : ‖turn x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [turn, sq_abs, add_comm]

lemma turn_twice (x : E 2) : turn (turn x) = -x := by
  ext i
  fin_cases i <;> simp [turn]

lemma two : ∃ A : Set (Fin 2 → S 2), A ⊆ Good 2 ∧
    ∀ i, Function.Bijective (fun y : ↥A => y.val i) := by
  classical
  let r : S 2 → S 2 := fun x => ⟨turn x.val, by simpa [turn_norm] using x.property⟩
  have hr : Function.Bijective r := by
    constructor
    · intro x y h
      have h' : turn x.val = turn y.val := congrArg Subtype.val h
      have hh := congrArg turn h'
      rw [turn_twice, turn_twice] at hh
      exact Subtype.ext (neg_injective hh)
    · intro x
      let y : S 2 := ⟨-((r x).val), by simpa using (r x).property⟩
      use y
      apply Subtype.ext
      change turn (-turn x.val) = x.val
      ext i
      fin_cases i <;> simp [turn]
  let g : S 2 → Fin 2 → S 2 := fun x => ![x, r x]
  refine ⟨Set.range g, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩ j k hjk
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · exact turn_orth x.val
    · rw [real_inner_comm]
      exact turn_orth x.val
    · exact (hjk rfl).elim
  · intro i
    have h : Function.Bijective (fun x => g x i) := by
      fin_cases i
      · exact Function.bijective_id
      · exact hr
    constructor
    · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ hh
      exact Subtype.ext (congrArg g (h.1 hh))
    · intro z
      obtain ⟨x,hx⟩ := h.2 z
      exact ⟨⟨g x, x, rfl⟩, hx⟩

lemma frames (n : ℕ) (hn : 2 ≤ n) : ∃ A : Set (Fin n → S n), A ⊆ Good n ∧
    ∀ i, Function.Bijective (fun y : ↥A => y.val i) := by
  by_cases h : n = 2
  · subst n
    exact two
  have h3 : 3 ≤ n := by omega
  obtain ⟨B, hB⟩ := matching (fun (i : Fin n) (y : ↥(Good n)) => y.val i)
    (size ⟨0, by omega⟩) (supply h3)
  refine ⟨Subtype.val '' B, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact y.property
  · intro i
    constructor
    · rintro ⟨_,y,hy,rfl⟩ ⟨_,z,hz,rfl⟩ h
      have he : (⟨y,hy⟩ : ↥B) = ⟨z,hz⟩ := (hB i).1 h
      exact Subtype.ext (congrArg (fun b : ↥B => b.val.val) he)
    · intro x
      obtain ⟨⟨y,hy⟩,he⟩ := (hB i).2 x
      exact ⟨⟨y.val, y, hy, rfl⟩, he⟩

end OMAAux

theorem OMA.solution : type_of% @OMA.S_mo_122200.main := by
  intro n hn
  haveI : Nonempty (OMAAux.S n) := OMAAux.sphere_nonempty ⟨0, by omega⟩
  obtain ⟨A, hAG, hA⟩ := OMAAux.frames n hn
  obtain ⟨V, f, hfc, hfi, hfr⟩ := OMAAux.parametrization (n - 1) ⟨0, by omega⟩ A
  have hf (z : ↥V) : f z ∈ A := hfr ▸ Set.mem_range_self z
  refine ⟨V, fun i z => f z i, ?_, ?_⟩
  · intro i
    refine ⟨(continuous_apply i).comp hfc, ?_, ?_⟩
    · intro z w h
      exact hfi (congrArg Subtype.val ((hA i).1 (a₁ := ⟨f z, hf z⟩) (a₂ := ⟨f w, hf w⟩) h))
    · intro x
      obtain ⟨a, ha⟩ := (hA i).2 x
      have hr : a.val ∈ Set.range f := hfr.symm ▸ a.property
      obtain ⟨z,hz⟩ := hr
      exact ⟨z, (congrFun hz i).trans ha⟩
  · intro z i j hij
    exact hAG (hf z) i j hij