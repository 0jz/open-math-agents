import OMAStatements.S_mo_122056

open scoped BigOperators Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace OMA

noncomputable abbrev av {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := univ.expect f

lemma av_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    av (fun a => f a + g a) = av f + av g := by apply Finset.expect_add_distrib

lemma av_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    av (fun a => f a - g a) = av f - av g := by apply Finset.expect_sub_distrib

lemma av_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    av (fun a => c * f a) = c * av f := (Finset.mul_expect _ _ _).symm

@[simp] lemma av_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    av (fun _ : α => c) = c := Fintype.expect_const c

lemma av_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : av f ≤ av g := by
  simp only [av, Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

lemma av_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → ℝ) (g : β → ℝ)
    (h : ∀ a, f a = g (e a)) : av f = av g := Fintype.expect_equiv e f g h

lemma av_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    av f = av (fun a => av (fun b => f (a,b))) := by
  simpa only [av, univ_product_univ] using Finset.expect_product (univ : Finset α) (univ : Finset β) f

lemma av_center {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    av (fun a => (f a - av f)^2) = av (fun a => f a ^ 2) - av f ^ 2 := by
  have hh : (fun a => (f a - av f)^2) = fun a => f a^2 - (2 * av f) * f a + av f ^ 2 := by
    funext a; ring
  rw [hh, av_add, av_sub, av_mul, av_const]
  ring

lemma av_jensen {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    av f ^ 2 ≤ av (fun a => f a ^ 2) := by
  have h := av_mono (f := fun _ => 0) (g := fun a => (f a - av f) ^ 2) (fun _ => sq_nonneg _)
  rw [av_center, av_const] at h
  linarith

lemma av_nonneg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ av f := by simpa only [av_const] using av_mono (f := fun _ => 0) hf

lemma av_odd {α : Type*} [Fintype α] (e : α ≃ α) (f : α → ℝ) (he : ∀ a, f (e a) = -f a) :
    av f = 0 := by
  have h := av_equiv e (fun a => -f a) f (fun a => (he a).symm)
  have hn : (fun a => -f a) = fun a => (-1) * f a := by funext a; ring
  rw [hn, av_mul] at h
  linarith

noncomputable def walk {α : Type*} (r : α → ℝ) {n : ℕ} (x : Fin n → α) : ℝ := ∑ i, r (x i)

lemma walk_sq {α : Type*} [Fintype α] [Nonempty α] (r : α → ℝ)
    (hr : ∀ a, r a ^ 2 = 1) (hz : av r = 0) (n : ℕ) :
    av (fun x : Fin n → α => walk r x ^ 2) = (n : ℝ) := by
  classical
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => α)).symm
    calc
      av (fun x : Fin (n+1) → α => walk r x ^ 2) =
          av (fun p : α × (Fin n → α) => (r p.1 + walk r p.2) ^ 2) := by
        apply av_equiv e
        intro x
        rw [walk, Fin.sum_univ_succ]
        rfl
      _ = (n+1 : ℕ) := by
        rw [av_prod]
        have h (a : α) : av (fun x : Fin n → α => (r a + walk r x)^2) =
            r a ^ 2 + (2 * r a) * av (fun x : Fin n → α => walk r x) + n := by
          have hh : (fun x : Fin n → α => (r a + walk r x)^2) =
              fun x => r a ^ 2 + (2 * r a) * walk r x + walk r x ^ 2 := by funext x; ring
          rw [hh, av_add, av_add, av_const, av_mul, ih]
        simp_rw [h, hr]
        rw [av_add, av_add, av_const, av_const]
        have hm : (fun a : α => (2 * r a) * av (fun x : Fin n → α => walk r x)) =
            fun a => (2 * av (fun x : Fin n → α => walk r x)) * r a := by funext a; ring
        rw [hm, av_mul, hz, mul_zero, add_zero, Nat.cast_succ, add_comm]

lemma abs_pair (a b : ℝ) : |a + b| + |a - b| = |a| + |b| + abs (|a| - |b|) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    rcases le_total 0 (a + b) with hs | hs <;> rcases le_total 0 (a - b) with ht | ht <;>
    simp only [abs_of_nonneg, abs_of_nonpos, ha, hb, hs, ht] <;>
    first | linarith | (rw [abs_of_nonneg (by linarith)]; linarith) | (rw [abs_of_nonpos (by linarith)]; linarith)

lemma pair_gap {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (e : α ≃ α)
    (he : ∀ a, f (e a) = -f a) :
    (av (fun p : α × α => |f p.1 + f p.2|)) ^ 2 ≤ (3/2) * av (fun a => f a ^ 2) := by
  let u : α → ℝ := fun a => |f a|
  let D : α × α → ℝ := fun p => |u p.1 - u p.2|
  let G : α × α → ℝ := fun p => |f p.1 + f p.2|
  have h₁ : av G = av (fun p : α × α => |f p.1 - f p.2|) := by
    apply av_equiv ((Equiv.refl α).prodCongr e)
    intro p
    simp [G, he]
  have h₂ : 2 * av G = 2 * av u + av D := by
    have hh : (fun p : α × α => G p + |f p.1 - f p.2|) = fun p => u p.1 + u p.2 + D p := by
      funext p
      exact abs_pair _ _
    have hh := congrArg (fun g : α × α → ℝ => av g) hh
    rw [av_add, av_add, av_add, ← h₁, av_prod (fun p : α × α => u p.1), av_prod (fun p : α × α => u p.2)] at hh
    simp only [av_const] at hh
    linarith
  have h₃ : av (fun p => D p ^ 2) = 2 * av (fun a => f a ^ 2) - 2 * av u ^ 2 := by
    have hh : (fun p => D p ^ 2) = fun p : α × α =>
        u p.1 ^ 2 + u p.2 ^ 2 - 2 * (u p.1 * u p.2) := by
      funext p
      dsimp [D]
      rw [sq_abs]
      ring
    have hm : av (fun p : α × α => u p.1 * u p.2) = av u * av u :=
      (av_prod _).trans (Fintype.expect_mul_expect u u).symm
    rw [hh, av_sub, av_add, av_mul, hm, av_prod (fun p : α × α => u p.1 ^ 2),
      av_prod (fun p : α × α => u p.2 ^ 2)]
    simp only [av_const, u, sq_abs]
    ring
  have hj := av_jensen D
  rw [h₃] at hj
  change av G ^ 2 ≤ _
  have hg : av G = av u + av D / 2 := by linarith
  rw [hg]
  nlinarith [sq_nonneg (av u - av D)]

lemma walk_gap {α : Type*} [Fintype α] [Nonempty α] (r : α → ℝ) (e : α ≃ α)
    (hr : ∀ a, r a ^ 2 = 1) (he : ∀ a, r (e a) = -r a) (s : ℕ) :
    av (fun x : Fin (s+s) → α => |walk r x|) ≤ (9/10) * Real.sqrt (↑(s+s)) := by
  classical
  let split : (Fin (s+s) → α) ≃ (Fin s → α) × (Fin s → α) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have h : av (fun x : Fin (s+s) → α => |walk r x|) =
      av (fun p : (Fin s → α) × (Fin s → α) => |walk r p.1 + walk r p.2|) := by
    apply av_equiv split
    intro x
    unfold walk
    rw [Fin.sum_univ_add]
    rfl
  have hg := pair_gap (fun x : Fin s → α => walk r x) (Equiv.arrowCongr (Equiv.refl _) e)
    (by intro x; simp [walk, he, sum_neg_distrib])
  rw [← h, walk_sq r hr (av_odd e r he) s] at hg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add]
  nlinarith [show 0 ≤ (s : ℝ) by positivity]

abbrev Cube (n : ℕ) := Fin n → Bool

noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
@[simp] lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]
lemma sgn_inj : Function.Injective sgn := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (exfalso; norm_num [sgn] at h)

def cubeFlip (k : ℕ) : Cube k ≃ Cube k where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv := by intro w; funext i; simp
  right_inv := by intro w; funext i; simp

noncomputable def tailCoeff (d : ℕ) : ℝ := (1 / 100) / Real.sqrt (d : ℝ)
noncomputable def headCoeff : ℝ := Real.sqrt (1 - (1 / 100 : ℝ) ^ 2)

lemma tailCoeff_pos {d : ℕ} (hd : 0 < d) : 0 < tailCoeff d := by
  have : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold tailCoeff
  positivity

lemma tailCoeff_sq {d : ℕ} (hd : 0 < d) : (d : ℝ) * tailCoeff d ^ 2 = (1 / 100 : ℝ) ^ 2 := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [tailCoeff, div_pow, Real.sq_sqrt (by positivity)]
  field_simp

lemma headCoeff_sq : headCoeff ^ 2 = 1 - (1 / 100 : ℝ) ^ 2 := by
  apply Real.sq_sqrt
  norm_num

lemma headCoeff_pos : 0 < headCoeff := by
  apply Real.sqrt_pos.2
  norm_num

noncomputable def cubeVec (d : ℕ) (w : Cube (d + 1)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons (headCoeff * sgn (w 0)) (fun i : Fin d => tailCoeff d * sgn (w i.succ)))

lemma cubeVec_inj {d : ℕ} (hd : 0 < d) : Function.Injective (cubeVec d) := by
  intro x y h
  funext i
  have hh := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v.ofLp i) h
  refine Fin.cases ?_ (fun j => ?_) i hh
  · intro hh
    exact sgn_inj (by simpa [cubeVec, headCoeff_pos.ne'] using hh)
  · intro hh
    exact sgn_inj (by simpa [cubeVec, (tailCoeff_pos hd).ne'] using hh)

lemma cubeVec_unit {d : ℕ} (hd : 0 < d) (w : Cube (d + 1)) : ‖cubeVec d w‖ = 1 := by
  have h : ‖cubeVec d w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp [cubeVec, mul_pow, headCoeff_sq, tailCoeff_sq hd]
  nlinarith [norm_nonneg (cubeVec d w)]

noncomputable def cubeA (d : ℕ) : Finset (EuclideanSpace ℝ (Fin (d + 1))) := by
  classical
  exact univ.image (cubeVec d)

lemma cubeA_card {d : ℕ} (hd : 0 < d) : (cubeA d).card = 2 ^ (d + 1) := by
  classical
  rw [cubeA, card_image_of_injective _ (cubeVec_inj hd)]
  simp

lemma cubeA_unit {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin (d + 1))) (hv : v ∈ cubeA d) : ‖v‖ = 1 := by
  classical
  obtain ⟨w, _, rfl⟩ := mem_image.mp hv
  exact cubeVec_unit hd w

lemma cubeA_zero {d : ℕ} (hd : 0 < d) : ∑ v ∈ cubeA d, v = 0 := by
  classical
  rw [cubeA, sum_image (cubeVec_inj hd).injOn]
  have he (w : Cube (d + 1)) : cubeVec d (cubeFlip _ w) = -cubeVec d w := by
    apply WithLp.ofLp_injective
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [cubeVec, cubeFlip]
    · simp [cubeVec, cubeFlip]
  have h := Fintype.sum_equiv (cubeFlip _) (fun w => -cubeVec d w) (cubeVec d) (fun w => (he w).symm)
  rw [sum_neg_distrib] at h
  apply WithLp.ofLp_injective
  funext i
  have hh := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v.ofLp i) h
  simp at hh ⊢
  linarith

noncomputable def cubeEquiv {d : ℕ} (hd : 0 < d) : Cube (d + 1) ≃ ↥(cubeA d) := by
  classical
  apply Equiv.ofBijective (fun w => ⟨cubeVec d w, mem_image.mpr ⟨w, mem_univ _, rfl⟩⟩)
  constructor
  · intro x y h
    exact cubeVec_inj hd (congrArg Subtype.val h)
  · rintro ⟨v,hv⟩
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact ⟨w,rfl⟩

lemma uniform_av {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    letI : MeasurableSpace α := ⊤
    (∫ a, f a ∂(uniformOn (Set.univ : Set α))) = av f := by
  classical
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  let μ := uniformOn (Set.univ : Set α)
  change (∫ a, f a ∂μ) = av f
  have hf : Measurable f := by intro s hs; trivial
  have hb (a : α) : ‖f a‖ ≤ ∑ b, ‖f b‖ := single_le_sum (fun b _ => norm_nonneg (f b)) (mem_univ a)
  have hi : Integrable f μ := (MemLp.of_bound (p := 1) hf.aestronglyMeasurable _ (Filter.Eventually.of_forall hb)).integrable le_rfl
  rw [integral_fintype hi]
  simp [av, Fintype.expect_eq_sum_div_card, μ, Measure.real, uniformOn_univ, div_eq_inv_mul, ← mul_sum]

lemma uniform_var {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    letI : MeasurableSpace α := ⊤
    variance f (uniformOn Set.univ) = av (fun a => f a ^ 2) - av f ^ 2 := by
  let : MeasurableSpace α := ⊤
  have hf : Measurable f := by intro s hs; trivial
  rw [variance_eq_integral hf.aemeasurable, uniform_av, uniform_av, av_center]

noncomputable def cubeLen {d m : ℕ} (x : Fin m → Cube (d+1)) : ℝ := ‖∑ i, cubeVec d (x i)‖

lemma cube_variance_eq {d : ℕ} (hd : 0 < d) (m : ℕ) :
    S_mo_122056.sumLengthVariance m (cubeA d) =
      av (fun x : Fin m → Cube (d+1) => cubeLen x ^ 2) -
      (av (fun x : Fin m → Cube (d+1) => cubeLen x)) ^ 2 := by
  classical
  have : Nonempty ↥(cubeA d) := ⟨cubeEquiv hd (fun _ => false)⟩
  let e := Equiv.arrowCongr (Equiv.refl (Fin m)) (cubeEquiv hd)
  let L := fun y : Fin m → ↥(cubeA d) => ‖∑ i, (y i).val‖
  unfold S_mo_122056.sumLengthVariance
  rw [uniform_var]
  have h (x : Fin m → Cube (d+1)) : cubeLen x = L (e x) := rfl
  rw [av_equiv e (fun x => cubeLen x ^ 2) (fun y => L y ^ 2) (fun x => congrArg (fun t : ℝ => t^2) (h x)),
    av_equiv e _ L h]

noncomputable def coordWalk {d m : ℕ} (i : Fin (d+1)) (x : Fin m → Cube (d+1)) : ℝ :=
  walk (fun w : Cube (d+1) => sgn (w i)) x

lemma coordWalk_sq {d m : ℕ} (i : Fin (d+1)) :
    av (fun x : Fin m → Cube (d+1) => coordWalk i x ^ 2) = (m : ℝ) := by
  apply walk_sq _ (fun _ => sgn_sq _) _
  exact av_odd (cubeFlip _) _ (fun w => sgn_not (w i))

noncomputable def cubeTail {d m : ℕ} (x : Fin m → Cube (d+1)) : ℝ :=
  Real.sqrt (∑ i : Fin d, tailCoeff d ^ 2 * coordWalk i.succ x ^ 2)

lemma cubeTail_sqs {d m : ℕ} (x : Fin m → Cube (d+1)) :
    cubeTail x ^ 2 = ∑ i : Fin d, tailCoeff d ^ 2 * coordWalk i.succ x ^ 2 := by
  apply Real.sq_sqrt
  positivity

lemma cubeLen_sqs {d m : ℕ} (x : Fin m → Cube (d+1)) :
    cubeLen x ^ 2 = headCoeff ^ 2 * coordWalk 0 x ^ 2 + cubeTail x ^ 2 := by
  have hc (i : Fin (d+1)) : (∑ j, cubeVec d (x j)).ofLp i =
      Fin.cons (α := fun _ => ℝ) (headCoeff * coordWalk 0 x) (fun k : Fin d => tailCoeff d * coordWalk k.succ x) i := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [cubeVec, coordWalk, walk, mul_sum]
    · simp [cubeVec, coordWalk, walk, mul_sum]
  rw [cubeLen, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, cubeTail_sqs]
  simp [hc, mul_pow]

lemma cubeTail_second {d m : ℕ} (hd : 0 < d) :
    av (fun x : Fin m → Cube (d+1) => cubeTail x ^ 2) = (1 / 100 : ℝ) ^ 2 * m := by
  simp_rw [cubeTail_sqs]
  rw [show av (fun x : Fin m → Cube (d+1) => ∑ i : Fin d, tailCoeff d ^ 2 * coordWalk i.succ x ^ 2) =
      ∑ i : Fin d, av (fun x : Fin m → Cube (d+1) => tailCoeff d ^ 2 * coordWalk i.succ x ^ 2) by
    apply Finset.expect_sum_comm]
  simp only [av_mul, coordWalk_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, tailCoeff_sq hd]

lemma cube_variance_lb {d : ℕ} (hd : 0 < d) (s : ℕ) :
    ((s+s : ℕ) : ℝ) / 10 ≤ S_mo_122056.sumLengthVariance (s+s) (cubeA d) := by
  rw [cube_variance_eq hd]
  let X := fun x : Fin (s+s) → Cube (d+1) => cubeLen x
  let Y := fun x : Fin (s+s) → Cube (d+1) => |coordWalk 0 x|
  let Z := fun x : Fin (s+s) → Cube (d+1) => cubeTail x
  let M : ℝ := ↑(s+s)
  have hZ0 (x) : 0 ≤ Z x := Real.sqrt_nonneg _
  have hX0 (x) : 0 ≤ X x := norm_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hZ2 : av (fun x => Z x ^ 2) = (1/100 : ℝ)^2 * M := cubeTail_second hd
  have hX2 : av (fun x => X x ^ 2) = M := by
    simp_rw [X, cubeLen_sqs]
    rw [av_add, av_mul, coordWalk_sq, ← show av (fun x => Z x ^ 2) = _ from rfl, hZ2, headCoeff_sq]
    change (1 - (1/100 : ℝ)^2) * M + (1/100 : ℝ)^2 * M = M
    ring
  have hXY (x) : X x ≤ Y x + Z x := by
    have h := cubeLen_sqs x
    change X x ^ 2 = headCoeff ^ 2 * coordWalk 0 x ^ 2 + Z x ^ 2 at h
    rw [headCoeff_sq, ← sq_abs (coordWalk 0 x)] at h
    have hY0 : 0 ≤ Y x := abs_nonneg _
    change X x ^ 2 = (1 - (1/100 : ℝ)^2) * Y x ^ 2 + Z x ^ 2 at h
    apply le_of_sq_le_sq _ (add_nonneg hY0 (hZ0 x))
    nlinarith [mul_nonneg hY0 (hZ0 x), sq_nonneg (Y x)]
  have hY : av Y ≤ (9/10 : ℝ) * Real.sqrt M :=
    walk_gap _ (cubeFlip _) (fun _ => sgn_sq _) (fun w => sgn_not (w 0)) s
  have hZ : av Z ≤ (1/100 : ℝ) * Real.sqrt M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hM, ← hZ2]
    exact av_jensen Z
  have hX := av_mono hXY
  rw [av_add] at hX
  have hXb : av X ≤ (91/100 : ℝ) * Real.sqrt M := by linarith
  have hb := pow_le_pow_left₀ (av_nonneg X hX0) hXb 2
  rw [mul_pow, Real.sq_sqrt hM] at hb
  change M / 10 ≤ av (fun x => X x ^ 2) - av X ^ 2
  rw [hX2]
  nlinarith

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_122056.main) := by
  intro h
  let d : ℕ → ℕ := fun j => j+1
  let m : ℕ → ℕ := fun j => d j+d j
  let n : ℕ → ℕ := fun j => d j+1
  have hd (j) : 0 < d j := Nat.succ_pos j
  have td : Tendsto d atTop atTop := tendsto_atTop_mono (fun j => by dsimp [d]; omega) tendsto_id
  have tm : Tendsto m atTop atTop := tendsto_atTop_mono (fun j => by dsimp [m]; omega) td
  have tn : Tendsto n atTop atTop := tendsto_atTop_mono (fun j => by dsimp [n]; omega) td
  have hcard (j) : ((cubeA (d j)).card : ℝ) = Real.exp (Real.log 2 * (n j : ℝ)) := by
    rw [cubeA_card (hd j), Nat.cast_pow, Nat.cast_ofNat, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hratio : Tendsto (fun j => (m j : ℝ) / ((cubeA (d j)).card : ℝ)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).comp td
    convert ht using 1
    funext j
    simp [m, cubeA_card (hd j), pow_succ]
    ring
  have ho := h.1
  dsimp only at ho
  have hh := ho (Real.log 2) (Real.log_pos (by norm_num)) m n (fun j => cubeA (d j)) tm tn hcard hratio
    (fun j => cubeA_unit (hd j)) (fun j => cubeA_zero (hd j))
  obtain ⟨j, hj⟩ := (hh.bound (show (0 : ℝ) < 1/20 by norm_num)).exists
  have hb := cube_variance_lb (hd j) (d j)
  change (m j : ℝ) / 10 ≤ _ at hb
  have hm : (1 : ℝ) ≤ (m j : ℝ) := by exact_mod_cast (show 1 ≤ m j by dsimp [m, d]; omega)
  have hs : Real.sqrt (m j : ℝ) ≤ (m j : ℝ) := by
    have hm0 : 0 ≤ (m j : ℝ) := by positivity
    apply le_of_sq_le_sq _ hm0
    rw [Real.sq_sqrt hm0]
    nlinarith [mul_nonneg hm0 (sub_nonneg.2 hm)]
  rw [Real.norm_of_nonneg (by linarith [hb]), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hj
  linarith
