import OMAStatements.S_mo_164934

open OMA.S_mo_164934
open Set Filter
open scoped Topology
namespace OMA.DenseIdeal
variable {A : Type*} [NonUnitalCStarAlgebra A] {n m : ℕ}

abbrev ComplexClosed (I : TwoSidedIdeal A) := ∀ (c : ℂ) (a : A), a ∈ I → c • a ∈ I
abbrev StarClosed (I : TwoSidedIdeal A) := ∀ a : A, a ∈ I → star a ∈ I

noncomputable def scal : UMatrix A n →+* UMatrix A n where
  toFun p := p.map (fun t => Unitization.inl t.fst)
  map_zero' := by apply CStarMatrix.ext; intro i j; rfl
  map_one' := by
    classical
    apply CStarMatrix.ext
    intro i j
    simp only [CStarMatrix.map_apply, CStarMatrix.one_apply]
    split <;> rfl
  map_add' p q := by
    apply CStarMatrix.ext
    intro i j
    apply Unitization.ext <;> simp
  map_mul' p q := by
    apply CStarMatrix.ext
    intro i j
    simp only [CStarMatrix.mul_apply, CStarMatrix.map_apply]
    let f := (Unitization.inlRingHom ℂ A).comp (Unitization.fstHom ℂ A).toRingHom
    exact (map_sum f _ _).trans (Finset.sum_congr rfl fun k _ => map_mul f _ _)

lemma zeroFst {p : UMatrix A n} (hp : scal p = 0) (i j : Fin n) : (p i j).fst = 0 :=
  congrArg (fun x : UMatrix A n => (x i j).fst) hp

lemma entriesProduct (I : TwoSidedIdeal A) (hc : ComplexClosed I) {p q : UMatrix A n}
    (hp : entriesIn (I : Set A) p ∨ scal q = 0)
    (hq : entriesIn (I : Set A) q ∨ scal p = 0)
    (hm : entriesIn (I : Set A) q ∨ entriesIn (I : Set A) p) : entriesIn (I : Set A) (p * q) := by
  intro i j
  rw [CStarMatrix.mul_apply, show (∑ k : Fin n, p i k * q k j).snd = ∑ k : Fin n, (p i k * q k j).snd from map_sum (Unitization.sndHom ℂ ℂ A) _ _]
  have each (k : Fin n) : (p i k * q k j).snd ∈ I := by
    rw [Unitization.snd_mul]
    apply I.add_mem
    · apply I.add_mem
      · rcases hq with hq | hz
        · exact hc _ _ (hq k j)
        · simp [zeroFst hz, I.zero_mem]
      · rcases hp with hp | hz
        · exact hc _ _ (hp i k)
        · simp [zeroFst hz, I.zero_mem]
    · rcases hm with hq | hp
      · exact I.mul_mem_left _ _ (hq k j)
      · exact I.mul_mem_right _ _ (hp i k)
  classical
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simpa using I.zero_mem
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact I.add_mem (each a) ih

noncomputable def base (I : TwoSidedIdeal A) (hc : ComplexClosed I) : Subring (UMatrix A n) where
  carrier := {p | entriesIn (I : Set A) p}
  zero_mem' := fun i j => by simpa using I.zero_mem
  one_mem' := by
    classical
    show entriesIn (I : Set A) (1 : UMatrix A n)
    intro i j
    rw [CStarMatrix.one_apply]
    split <;> exact I.zero_mem
  add_mem' := fun hp hq i j => by simpa using I.add_mem (hp i j) (hq i j)
  neg_mem' := fun hp i j => by simpa using I.neg_mem (hp i j)
  mul_mem' hp hq := entriesProduct I hc (Or.inl hp) (Or.inl hq) (Or.inl hq)

lemma scalBase (I : TwoSidedIdeal A) (hc : ComplexClosed I) (p : UMatrix A n) : scal p ∈ base I hc :=
  fun _ _ => I.zero_mem

lemma invBase (I : TwoSidedIdeal A) (hc : ComplexClosed I) (u : (UMatrix A n)ˣ)
    (h : (u : UMatrix A n) ∈ base I hc) : ((↑u⁻¹ : UMatrix A n)) ∈ base I hc := by
  let v : (UMatrix A n)ˣ := Units.map (scal (A := A) (n := n)).toMonoidHom u
  have hh : (↑u⁻¹ : UMatrix A n) - (↑v⁻¹ : UMatrix A n) =
      (↑u⁻¹ : UMatrix A n) * (scal (u : UMatrix A n) - (u : UMatrix A n)) * (↑v⁻¹ : UMatrix A n) := by
    rw [show scal (↑u : UMatrix A n) = (v : UMatrix A n) from rfl]
    simp [mul_sub, sub_mul, mul_assoc]
  have hm := (base I hc).sub_mem (scalBase I hc (u : UMatrix A n)) h
  have hz : scal (scal (u : UMatrix A n) - (u : UMatrix A n)) = 0 := by
    rw [map_sub]
    exact sub_self _
  have hl := entriesProduct I hc (Or.inr hz) (Or.inl hm) (Or.inl hm) (p := (↑u⁻¹ : UMatrix A n))
  have hmem : (↑u⁻¹ : UMatrix A n) - (↑v⁻¹ : UMatrix A n) ∈ base I hc := by
    rw [hh]
    apply entriesProduct I hc (Or.inl hl) (Or.inr ?_) (Or.inr hl)
    simp [hz]
  have hv : (↑v⁻¹ : UMatrix A n) ∈ base I hc := scalBase I hc (↑u⁻¹ : UMatrix A n)
  simpa using (base I hc).add_mem hmem hv

abbrev good {B : Type*} [Ring B] (odd : Bool) (K : Subring B) (p : B) :=
  p ∈ K ∧ if odd then IsUnit p else IsIdempotentElem p

lemma admGood {S : Set A} {K : Subring (UMatrix A n)} (hK : ∀ p, p ∈ K ↔ entriesIn S p)
    (hInv : ∀ u : (UMatrix A n)ˣ, (u : UMatrix A n) ∈ K → (↑u⁻¹ : UMatrix A n) ∈ K)
    (odd : Bool) (p : UMatrix A n) : admissible odd S p ↔ good odd K p := by
  cases odd
  · exact and_congr (hK p).symm Iff.rfl
  · constructor
    · rintro ⟨hp,q,hq,h₁,h₂⟩
      exact ⟨(hK p).mpr hp, ⟨⟨p,q,h₁,h₂⟩,rfl⟩⟩
    · rintro ⟨hp,u,rfl⟩
      exact ⟨(hK _).mp hp, (↑u⁻¹ : UMatrix A n), (hK _).mp (hInv u hp), u.mul_inv, u.inv_mul⟩

lemma baseGood (I : TwoSidedIdeal A) (hc : ComplexClosed I) (odd : Bool) (p : UMatrix A n) :
    admissible odd (I : Set A) p ↔ good odd (base I hc) p := admGood (fun _ => Iff.rfl) (invBase I hc) odd p
lemma univGood (odd : Bool) (p : UMatrix A n) :
    admissible odd Set.univ p ↔ good odd (⊤ : Subring (UMatrix A n)) p :=
  admGood (fun _ => iff_of_true (Subring.mem_top _) (fun _ _ => Set.mem_univ _))
    (fun _ _ => Subring.mem_top _) odd p

lemma localPath {B : Type*} [NormedRing B] [CompleteSpace B] [NormedSpace ℝ B]
    (K : Subring B) (hK : ∀ (r : ℝ) {p : B}, p ∈ K → r • p ∈ K)
    (hInv : ∀ u : Bˣ, (u : B) ∈ K → (↑u⁻¹ : B) ∈ K)
    (odd : Bool) {a : B} (ha : if odd then IsUnit a else IsIdempotentElem a) :
    ∃ U, IsOpen U ∧ a ∈ U ∧ ∀ p ∈ U, good odd K p → ∀ q ∈ U, good odd K q →
      ∃ γ : Path p q, ∀ t, good odd K (γ t) := by
  have hs (x y : B) (hx : x ∈ K) (hy : y ∈ K) (t : unitInterval) : Path.segment x y t ∈ K := by
    rw [Path.segment_apply, AffineMap.lineMap_apply_module]
    exact K.add_mem (hK _ hx) (hK _ hy)
  cases odd
  · have haa : a * a = a := ha
    let w : B × B → B := fun z => z.2 * z.1 + (1 - z.2) * (1 - z.1)
    have hw : Continuous w := by dsimp [w]; fun_prop
    have wself : w (a,a) = 1 := by dsimp [w]; rw [mul_sub, sub_mul, sub_mul, haa]; noncomm_ring
    have ho : IsOpen (w ⁻¹' Metric.ball 1 1) := Metric.isOpen_ball.preimage hw
    have hm : (a,a) ∈ w ⁻¹' Metric.ball 1 1 := by simp [wself]
    obtain ⟨U,V,hoU,hoV,haU,haV,hUV⟩ := isOpen_prod_iff.mp ho a a hm
    refine ⟨U ∩ V, hoU.inter hoV, ⟨haU,haV⟩, ?_⟩
    intro p hp hp' q hq hq'
    let v : Path (1 : B) (w (p,q)) := Path.segment 1 _
    have vv (t : unitInterval) : IsUnit (v t) := by
      have hwB : w (p,q) ∈ Metric.ball (1 : B) 1 := hUV ⟨hp.1,hq.2⟩
      have hb := (convex_ball (1 : B) 1).segment_subset (Metric.mem_ball_self zero_lt_one) hwB
        (show v t ∈ segment ℝ 1 (w (p,q)) by exact lineMap_mem_segment ℝ (1 : B) (w (p,q)) t.2)
      have hb' : ‖1 - v t‖ < 1 := by simpa [Metric.mem_ball, dist_comm (v t), dist_eq_norm] using hb
      exact ⟨Units.oneSub (1 - v t) hb', by simp⟩
    have hv (t : unitInterval) : v t ∈ K := hs 1 _ K.one_mem
      (K.add_mem (K.mul_mem hq'.1 hp'.1) (K.mul_mem (K.sub_mem K.one_mem hq'.1) (K.sub_mem K.one_mem hp'.1))) t
    have hc : Continuous (fun t => Ring.inverse (v t)) := by
      rw [continuous_iff_continuousAt]
      intro t
      obtain ⟨u, hu⟩ := vv t
      exact ((hu ▸ NormedRing.inverse_continuousAt u)).comp v.continuous.continuousAt
    have hp2 : p*p=p := hp'.2
    have hq2 : q*q=q := hq'.2
    have he : w (p,q) * p = q * w (p,q) := by
      have h₁ : (1-p)*p=0 := by rw [sub_mul, one_mul, hp2, sub_self]
      have h₂ : q*(1-q)=0 := by rw [mul_sub, mul_one, hq2, sub_self]
      dsimp [w]
      simp only [add_mul, mul_add, mul_assoc, hp2, h₁, mul_zero, add_zero]
      rw [← mul_assoc q q, hq2, ← mul_assoc q (1-q), h₂, zero_mul, add_zero]
    refine ⟨⟨⟨fun t => v t * p * Ring.inverse (v t), (v.continuous.mul continuous_const).mul hc⟩, ?_, ?_⟩, ?_⟩
    · simp
    · change v 1 * p * Ring.inverse (v 1) = q
      have hf := congrArg (fun x : B => x * Ring.inverse (w (p,q))) he
      have hu : IsUnit (w (p,q)) := by simpa [v] using vv 1
      simpa [mul_assoc, Ring.mul_inverse_cancel _ hu] using hf
    · intro t
      obtain ⟨u, hu⟩ := vv t
      change good false K (v t * p * Ring.inverse (v t))
      rw [← hu, Ring.inverse_unit]
      refine ⟨K.mul_mem (K.mul_mem (hu ▸ hv t) hp'.1) (hInv u (hu ▸ hv t)), ?_⟩
      change (↑u * p * (↑u⁻¹ : B)) * (↑u * p * (↑u⁻¹ : B)) = ↑u * p * (↑u⁻¹ : B)
      simp [mul_assoc, ← mul_assoc (↑u⁻¹ : B) (↑u : B), ← mul_assoc p p, hp2]
  · obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (Units.isOpen (R := B)) a ha
    refine ⟨Metric.ball a r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
    intro p hp hp' q hq hq'
    refine ⟨Path.segment p q, fun t => ⟨hs p q hp'.1 hq'.1 t, hsub ?_⟩⟩
    exact (convex_ball a r).segment_subset hp hq (by
      rw [Path.segment_apply]
      exact lineMap_mem_segment ℝ p q t.2)

lemma projectionSimilar {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {p : B} (hp : IsIdempotentElem p) : ∃ q, IsStarProjection q ∧ ∃ u : Bˣ,
      p = (u : B) * q * (↑u⁻¹ : B) := by
  have hpp : p*p=p := hp
  have hps : star p * star p = star p := by simpa [star_mul] using congrArg star hpp
  let a := p * star p
  let d := star (p - star p) * (p - star p)
  have hd : 0 ≤ d := star_mul_self_nonneg _
  obtain ⟨v,hv⟩ := CStarAlgebra.isUnit_of_le (1 : B) (b := 1+d) (by simpa using add_le_add_left hd (1:B))
  have hv' : (v : B) = a + (1 - star p)*(1-p) := by
    rw [hv]
    simp only [d, a, star_sub, star_star, mul_sub, sub_mul, one_mul, mul_one, hps, hpp]
    abel
  have hav : Commute a (v : B) := by
    have h₁ : star p * (1-star p)=0 := by rw [mul_sub, mul_one, hps, sub_self]
    have h₂ : (1-p)*p=0 := by rw [sub_mul, one_mul, hpp, sub_self]
    rw [hv']
    change a * (a + (1-star p)*(1-p)) = (a + (1-star p)*(1-p))*a
    simp only [mul_add, add_mul]
    congr 1
    simp only [a, mul_assoc, ← mul_assoc (star p) (1-star p), h₁, zero_mul, mul_zero]
    rw [← mul_assoc (1-p) p, h₂, zero_mul, mul_zero]
  let q := a * (↑v⁻¹ : B)
  have hq₁ : q*p=p := by
    have hvp : (v : B)*p = a*p := by
      have h₂ : (1-p)*p=0 := by rw [sub_mul, one_mul, hpp, sub_self]
      rw [hv', add_mul, mul_assoc (1-star p), h₂, mul_zero, add_zero]
    change a*(↑v⁻¹ : B)*p=p
    rw [hav.units_inv_right.eq, mul_assoc, ← hvp, ← mul_assoc]
    simp
  have hq₂ : p*q=q := by
    change p*(a*(↑v⁻¹ : B))=a*(↑v⁻¹ : B)
    rw [← mul_assoc]
    simp [a, ← mul_assoc, hpp]
  have hqa : IsSelfAdjoint a := by simp [IsSelfAdjoint, a, star_mul]
  have hq : IsSelfAdjoint q := by
    have hvsa : IsSelfAdjoint (v : B) := by rw [hv]; simp [IsSelfAdjoint, d, star_add, star_mul]
    have hvi : IsSelfAdjoint (↑v⁻¹ : B) := by
      change (star v⁻¹ : Bˣ).val = _
      rw [star_inv, show star v = v from Units.ext hvsa.star_eq]
    change star (a * (↑v⁻¹ : B)) = _
    rw [star_mul, hqa.star_eq, hvi.star_eq]
    exact hav.units_inv_right.eq.symm
  have hqi : IsIdempotentElem q := by
    change q*q=q
    calc
      q*q = q*(p*q) := by rw [hq₂]
      _ = q := by rw [← mul_assoc, hq₁, hq₂]
  have hd' : (p-q)*(p-q)=0 := by
    have hqq : q*q=q := hqi
    simp [mul_sub, sub_mul, hpp, hq₁,hq₂,hqq]
  let x := p-q
  have hx : x*x=0 := hd'
  let u : Bˣ := ⟨1-x, 1+x, by simp only [sub_mul, mul_add, one_mul, mul_one, hx]; abel,
    by simp only [add_mul, mul_sub, one_mul, mul_one, hx]; abel⟩
  refine ⟨q, ⟨hqi,hq⟩, u, ?_⟩
  change p = (1-(p-q))*q*(1+(p-q))
  have hqq : q*q=q := hqi
  simp [sub_mul, mul_add, mul_sub, hq₁, hq₂,hqq]

noncomputable def clip (t : ℝ) : ℝ := min 1 (max 0 (2 * t - 1/2))
noncomputable def factor (t : ℝ) : ℝ :=
  (1 - clip t) / max (1/2) (1 - t) - clip t / max (1/2) t
lemma clipCont : Continuous clip := by unfold clip; fun_prop
lemma factorCont : Continuous factor := by
  unfold factor
  exact ((continuous_const.sub clipCont).div (continuous_const.max (continuous_const.sub continuous_id))
    (fun t => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))).sub
    (clipCont.div (continuous_const.max continuous_id)
    (fun t => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))))
lemma cutoffFacts {B : Type*} [CStarAlgebra B] [NormOneClass B] {b : B}
    (hb : IsSelfAdjoint b) (hd : ‖b * b - b‖ < 1/8) :
    (1/2 : ℝ) ∉ spectrum ℝ b ∧ IsStarProjection (spectralCutoff b) ∧
    spectralCutoff b - b = (b * b - b) * cfc factor b ∧
    ‖spectralCutoff b - b‖ ≤ 2 * ‖b * b - b‖ := by
  have hfun : cfc (fun t : ℝ => t * t - t) b = b * b - b := by
    rw [cfc_sub (fun t : ℝ => t*t) (fun t : ℝ => t) b (by fun_prop), cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) b, cfc_id' ℝ b]
  have hs (t : ℝ) (ht : t ∈ spectrum ℝ b) : |t*t-t| ≤ ‖b*b-b‖ := by
    have hmem : t*t-t ∈ spectrum ℝ (b*b-b) := by
      rw [← hfun, cfc_map_spectrum _ _ hb (by fun_prop)]
      exact ⟨t, ht, rfl⟩
    simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hmem
  have hfar (t : ℝ) (ht : t ∈ spectrum ℝ b) : t ≤ 1/4 ∨ 3/4 ≤ t := by
    have hh : -(1/8 : ℝ) < t*t-t := by linarith [hs t ht, neg_abs_le (t*t-t)]
    by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.1.le) (sub_nonneg.mpr hc.2.le)]
  have hclip (t : ℝ) (ht : t ∈ spectrum ℝ b) : clip t = (if 1/2 < t then 1 else 0) := by
    unfold clip
    rcases hfar t ht with h | h
    · rw [max_eq_left (show 2*t-1/2 ≤ 0 by linarith), if_neg (show ¬ 1/2 < t by linarith)]
      norm_num
    · rw [max_eq_right (show 0 ≤ 2*t-1/2 by linarith), min_eq_left (show 1 ≤ 2*t-1/2 by linarith), if_pos (show 1/2 < t by linarith)]
  have hcut : spectralCutoff b = cfc clip b := cfc_congr (fun t ht => (hclip t ht).symm)
  have heq : spectralCutoff b - b = cfc (fun t : ℝ => clip t - t) b := by
    rw [hcut, cfc_sub clip (fun t : ℝ => t) b clipCont.continuousOn continuous_id.continuousOn, cfc_id' ℝ b]
  refine ⟨fun ht => ?_, ?_, ?_, ?_⟩
  · rcases hfar _ ht with h | h <;> norm_num at h
  · rw [hcut]
    refine ⟨?_, cfc_predicate _ _⟩
    change cfc clip b * cfc clip b = cfc clip b
    rw [← cfc_mul clip clip b clipCont.continuousOn clipCont.continuousOn]
    apply cfc_congr
    intro t ht
    change clip t * clip t = clip t
    rw [hclip t ht]
    split <;> norm_num
  · rw [heq, ← hfun, ← cfc_mul _ factor b (by fun_prop) factorCont.continuousOn]
    apply cfc_congr
    intro t ht
    change clip t - t = (t*t-t) * factor t
    unfold factor
    rw [hclip t ht]
    rcases hfar t ht with h | h
    · rw [if_neg (show ¬ 1/2 < t by linarith), max_eq_right (show 1/2 ≤ 1-t by linarith), max_eq_left (show t ≤ 1/2 by linarith)]
      field_simp [show 1-t ≠ 0 by linarith]
      ring
    · rw [if_pos (show 1/2 < t by linarith), max_eq_left (show 1-t ≤ 1/2 by linarith), max_eq_right (show 1/2 ≤ t by linarith)]
      field_simp [show t ≠ 0 by linarith]
      ring
  · rw [heq]
    apply norm_cfc_le (by positivity)
    intro t ht
    have hn := hs t ht
    rw [Real.norm_eq_abs, hclip t ht]
    rcases hfar t ht with h | h
    · rw [if_neg (show ¬ 1/2 < t by linarith), zero_sub, abs_neg]
      rw [show t*t-t = -(t*(1-t)) by ring, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ 1-t by linarith)] at hn
      nlinarith [mul_nonneg (abs_nonneg t) (show 0 ≤ (1-t)-1/2 by linarith)]
    · rw [if_pos (show 1/2 < t by linarith)]
      rw [show t*t-t = -(t*(1-t)) by ring, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ t by linarith)] at hn
      nlinarith [mul_nonneg (abs_nonneg (1-t)) (show 0 ≤ t-1/2 by linarith)]

noncomputable def overlay (p : UMatrix A n) (a : Fin n → Fin n → A) : UMatrix A n :=
  CStarMatrix.ofMatrix fun i j => Unitization.inl (p i j).fst + (a i j : Unitization ℂ A)
lemma approxEntries (I : TwoSidedIdeal A) (hd : Dense (I : Set A)) (p : UMatrix A n) :
    p ∈ closure {q | entriesIn (I : Set A) q ∧ ∀ i j, (q i j).fst = (p i j).fst} := by
  have hh : Dense {a : Fin n → Fin n → A | ∀ i j, a i j ∈ (I : Set A)} := by
    simpa only [Set.pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq] using (dense_pi Set.univ (s := fun (_ : Fin n) =>
      Set.pi Set.univ (fun (_ : Fin n) => (I : Set A))) (fun _ _ => dense_pi Set.univ (fun _ _ => hd)))
  have hcont : Continuous (overlay p) := by
    apply (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := Unitization ℂ A)).continuous.comp
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    apply continuous_const.add
    apply Unitization.isometry_inr.continuous.comp
    exact (continuous_apply j).comp (continuous_apply i)
  have hp : overlay p (fun i j => (p i j).snd) = p := by
    apply CStarMatrix.ext
    intro i j
    change Unitization.inl (p i j).fst + ((p i j).snd : Unitization ℂ A) = p i j
    exact Unitization.ext (add_zero _) (zero_add _)
  have hm : Set.MapsTo (overlay p) {a : Fin n → Fin n → A | ∀ i j, a i j ∈ (I : Set A)}
      {q | entriesIn (I : Set A) q ∧ ∀ i j, (q i j).fst = (p i j).fst} := by
    intro a ha
    exact ⟨fun i j => by change 0 + a i j ∈ I; rw [zero_add]; exact ha i j, fun i j => add_zero _⟩
  have hl := (hm.closure hcont) (hh (fun i j => (p i j).snd))
  rwa [hp] at hl

noncomputable def symm (p : UMatrix A n) : UMatrix A n := (1/2 : ℂ) • (p + star p)
lemma symmCont : Continuous (symm (A := A) (n := n)) := by unfold symm; fun_prop
lemma symmSelf (p : UMatrix A n) : IsSelfAdjoint (symm p) := by
  unfold IsSelfAdjoint symm
  rw [star_smul, star_add, star_star, add_comm (star p)]
  norm_num
lemma symmFix {p : UMatrix A n} (h : IsSelfAdjoint p) : symm p = p := by
  rw [symm, h.star_eq, ← two_smul ℂ, smul_smul]
  norm_num
lemma symmEntries (I : TwoSidedIdeal A) (hc : ComplexClosed I) (hs : StarClosed I)
    {p : UMatrix A n} (hp : entriesIn (I : Set A) p) : entriesIn (I : Set A) (symm p) := by
  intro i j
  exact hc _ _ (I.add_mem (hp i j) (hs _ (hp j i)))
lemma symmFst {p q : UMatrix A n} (h : ∀ i j, (q i j).fst = (p i j).fst)
    (hp : IsSelfAdjoint p) (i j : Fin n) : ((symm q) i j).fst = (p i j).fst := by
  have he : ((symm q) i j).fst = ((symm p) i j).fst := by
    change (1/2 : ℂ) • ((q i j).fst + star (q j i).fst) =
      (1/2 : ℂ) • ((p i j).fst + star (p j i).fst)
    rw [h, h]
  simpa only [symmFix hp] using he

set_option maxHeartbeats 500000 in
lemma projectApprox [Nonempty (Fin n)] (I : TwoSidedIdeal A) (hd : Dense (I : Set A))
    (hc : ComplexClosed I) (hs : StarClosed I) (e : UMatrix A n) (he : IsStarProjection e)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : UMatrix A n, IsSelfAdjoint b ∧ entriesIn (I : Set A) b ∧
      (∀ i j, (b i j).fst = (e i j).fst) ∧ dist b e < ε ∧ (1/2 : ℝ) ∉ spectrum ℝ b ∧
      IsStarProjection (spectralCutoff b) ∧ entriesIn (I : Set A) (spectralCutoff b) ∧ dist (spectralCutoff b) e < ε := by
  let U : Set (UMatrix A n) := {b | dist b e < ε/2 ∧ ‖b*b-b‖ < min (1/8) (ε/4)}
  have hU : IsOpen U := by
    have h₁ : Continuous (fun b : UMatrix A n => dist b e) := by fun_prop
    have h₂ : Continuous (fun b : UMatrix A n => ‖b*b-b‖) := by fun_prop
    exact (isOpen_lt h₁ (continuous_const (y := ε/2))).inter
      (isOpen_lt h₂ (continuous_const (y := min (1/8) (ε/4))))
  have hei : e*e=e := he.isIdempotentElem
  have heU : e ∈ U := by
    change dist e e < ε/2 ∧ ‖e*e-e‖ < min (1/8) (ε/4)
    rw [hei, sub_self, norm_zero, dist_self, lt_min_iff]
    exact ⟨by positivity, by norm_num, by positivity⟩
  obtain ⟨x, hx, hxmem, hxf⟩ := mem_closure_iff.mp (approxEntries I hd e) (symm ⁻¹' U)
    (hU.preimage symmCont) (by simpa only [Set.mem_preimage, symmFix he.isSelfAdjoint] using heU)
  let b := symm x
  have hb := symmSelf x
  have hbm : b ∈ base I hc := symmEntries I hc hs hxmem
  have hbf := symmFst hxf he.isSelfAdjoint
  have hx' : dist b e < ε/2 ∧ ‖b*b-b‖ < min (1/8) (ε/4) := hx
  have hzero : scal (b*b-b) = 0 := by
    have hsame : scal b = scal e := CStarMatrix.ext fun i j => congrArg Unitization.inl (hbf i j)
    rw [map_sub, map_mul, hsame, ← map_mul, hei, sub_self]
  obtain ⟨hgap,hproj,heq,hnorm⟩ := cutoffFacts hb (lt_of_lt_of_le hx'.2 (min_le_left _ _))
  have hdiff : spectralCutoff b - b ∈ base I hc := by
    rw [heq]
    have hm := (base I hc).sub_mem ((base I hc).mul_mem hbm hbm) hbm
    exact entriesProduct I hc (Or.inl hm) (Or.inr hzero) (Or.inr hm)
  have hm' : spectralCutoff b ∈ base I hc := by simpa using (base I hc).add_mem hdiff hbm
  refine ⟨b,hb,hbm,hbf,by linarith [hx'.1],hgap,hproj,hm',?_⟩
  have htriangle := dist_triangle (spectralCutoff b) b e
  rw [dist_eq_norm (spectralCutoff b) b] at htriangle
  linarith [hx'.1, lt_of_lt_of_le hx'.2 (min_le_right (1/8 : ℝ) (ε/4))]

set_option maxHeartbeats 500000 in
lemma denseAdm (I : TwoSidedIdeal A) (hd : Dense (I : Set A)) (hc : ComplexClosed I) (hs : StarClosed I)
    (odd : Bool) (n : ℕ) (p : UMatrix A n) (hp : admissible odd Set.univ p) :
    p ∈ closure {q | admissible odd (I : Set A) q} := by
  have ha := (univGood odd p).mp hp
  cases odd
  · cases n with
    | zero => exact subset_closure ⟨fun i => Fin.elim0 i, hp.2⟩
    | succ n =>
      letI : Nonempty (Fin (n+1)) := ⟨0⟩
      letI := CStarAlgebra.spectralOrder (UMatrix A (n+1))
      letI := CStarAlgebra.spectralOrderedRing (UMatrix A (n+1))
      obtain ⟨q,hq,u,he⟩ := projectionSimilar ha.2
      let B := UMatrix A (n+1)
      let w (z : B × B) := z.1 * z.2 * Ring.inverse z.1
      let x : B × B := ((u : B),q)
      have hf : ContinuousAt (Prod.fst : B × B → B) x := continuous_fst.continuousAt
      have hg : ContinuousAt (Prod.snd : B × B → B) x := continuous_snd.continuousAt
      have hi : ContinuousAt (Ring.inverse ∘ (Prod.fst : B × B → B)) x :=
        ContinuousAt.comp (x := x) (show ContinuousAt Ring.inverse x.1 from NormedRing.inverse_continuousAt u) hf
      have hw : ContinuousAt w x := (hf.mul hg).mul hi
      have hwe : w x = p := by
        change (u : B) * q * Ring.inverse (u : B) = p
        rw [Ring.inverse_unit]
        exact he.symm
      rw [mem_closure_iff]
      intro O hO hpO
      have hh : w ⁻¹' O ∈ 𝓝 x := hw (hO.mem_nhds (hwe ▸ hpO))
      obtain ⟨W,hWO,hW,hWuq⟩ := mem_nhds_iff.mp hh
      obtain ⟨V,T,hV,hT,hVu,hTq,hVT⟩ := isOpen_prod_iff.mp hW (u : B) q hWuq
      let L := V ∩ {x : B | IsUnit x}
      obtain ⟨v, hv, hvm, _⟩ := mem_closure_iff.mp (approxEntries I hd (u : B)) L
        (hV.inter Units.isOpen) ⟨hVu,u.isUnit⟩
      obtain ⟨tol,htol,hsmall⟩ := Metric.isOpen_iff.mp hT q hTq
      obtain ⟨b,_,_,_,_,_,hb,hbm,hbd⟩ := projectApprox I hd hc hs q hq tol htol
      let c := spectralCutoff b
      have hcT : c ∈ T := hsmall hbd
      obtain ⟨k,hk⟩ := hv.2
      have hvk : (k : B) ∈ base I hc := hk ▸ hvm
      refine ⟨w (v,c), hWO (hVT (show (v,c) ∈ V ×ˢ T from ⟨hv.1,hcT⟩)), ?_⟩
      apply (baseGood I hc false _).2
      change good false (base I hc) (v * c * Ring.inverse v)
      rw [← hk, Ring.inverse_unit]
      refine ⟨(base I hc).mul_mem ((base I hc).mul_mem hvk hbm) (invBase I hc k hvk), ?_⟩
      have hh : c*c=c := hb.isIdempotentElem
      change (↑k * c * (↑k⁻¹ : B)) * (↑k * c * (↑k⁻¹ : B)) = _
      simp [mul_assoc, ← mul_assoc (↑k⁻¹ : B) (↑k : B), ← mul_assoc c c, hh]
  · rw [mem_closure_iff]
    intro O hO hpO
    obtain ⟨q,hq,hqm,_⟩ := mem_closure_iff.mp (approxEntries I hd p) (O ∩ {x | IsUnit x})
      (hO.inter Units.isOpen) ⟨hpO,ha.2⟩
    exact ⟨q,hq.1,(baseGood I hc true q).mpr ⟨hqm,hq.2⟩⟩

abbrev Adm (odd : Bool) (S : Set A) (n : ℕ) := {p : UMatrix A n // admissible odd S p}
def Neigh (odd : Bool) (S : Set A) {n : ℕ} (U : Set (UMatrix A n)) : Prop :=
  ∀ p ∈ U, admissible odd S p → ∀ q ∈ U, admissible odd S q →
    ∃ γ : Path p q, ∀ t, admissible odd S (γ t)

lemma neighAdm (I : TwoSidedIdeal A) (hc : ComplexClosed I) (odd : Bool) (n : ℕ) (p : Adm odd Set.univ n) :
    ∃ U, IsOpen U ∧ p.val ∈ U ∧ Neigh odd (I : Set A) U ∧ Neigh odd Set.univ U := by
  have hsmul (r : ℝ) {q : UMatrix A n} (hq : q ∈ base I hc) : r • q ∈ base I hc := by
    intro i j
    change ((r : ℂ) • (q i j).snd) ∈ I
    exact hc _ _ (hq i j)
  have hp := ((univGood odd p.val).mp p.property).2
  obtain ⟨U,hU,hpU,h₁⟩ := localPath (base I hc) hsmul (invBase I hc) odd hp
  obtain ⟨V,hV,hpV,h₂⟩ := localPath (⊤ : Subring (UMatrix A n)) (by intro r x hx; exact Subring.mem_top _) (fun _ _ => Subring.mem_top _) odd hp
  refine ⟨U ∩ V,hU.inter hV,⟨hpU,hpV⟩,?_,?_⟩
  · intro x hx hx' y hy hy'
    obtain ⟨γ,hγ⟩ := h₁ x hx.1 ((baseGood I hc odd x).mp hx') y hy.1 ((baseGood I hc odd y).mp hy')
    exact ⟨γ,fun t => (baseGood I hc odd _).mpr (hγ t)⟩
  · intro x hx hx' y hy hy'
    obtain ⟨γ,hγ⟩ := h₂ x hx.2 ((univGood odd x).mp hx') y hy.2 ((univGood odd y).mp hy')
    exact ⟨γ,fun t => (univGood odd _).mpr (hγ t)⟩

lemma blockMul (p r : UMatrix A m) (q s : UMatrix A n) :
    blockSum p q * blockSum r s = blockSum (p*r) (q*s) := by
  let f := Matrix.reindexAlgEquiv ℂ (Unitization ℂ A) (finSumFinEquiv (m := m) (n := n))
  apply CStarMatrix.ofMatrix.symm.injective
  change f (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm p) 0 0 (CStarMatrix.ofMatrix.symm q)) *
    f (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm r) 0 0 (CStarMatrix.ofMatrix.symm s)) =
    f (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (p*r)) 0 0 (CStarMatrix.ofMatrix.symm (q*s)))
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp
  exact ⟨rfl,rfl⟩
lemma blockOne : blockSum (1 : UMatrix A m) (1 : UMatrix A n) = 1 := by
  let f := Matrix.reindexAlgEquiv ℂ (Unitization ℂ A) (finSumFinEquiv (m := m) (n := n))
  apply CStarMatrix.ofMatrix.symm.injective
  change f (Matrix.fromBlocks 1 0 0 1) = 1
  rw [Matrix.fromBlocks_one, map_one]
lemma blockEntries {S : Set A} (hS : 0 ∈ S) {p : UMatrix A m} {q : UMatrix A n}
    (hp : entriesIn S p) (hq : entriesIn S q) : entriesIn S (blockSum p q) := by
  intro i j
  unfold blockSum
  simp only [CStarMatrix.ofMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  · exact hp a b
  · exact hS
  · exact hS
  · exact hq a b
lemma blockAdm {odd : Bool} {S : Set A} (hS : 0 ∈ S) {p : UMatrix A m} {q : UMatrix A n}
    (hp : admissible odd S p) (hq : admissible odd S q) : admissible odd S (blockSum p q) := by
  refine ⟨blockEntries hS hp.1 hq.1, ?_⟩
  cases odd
  · have hpp : p*p=p := hp.2
    have hqq : q*q=q := hq.2
    change blockSum p q * blockSum p q = blockSum p q
    rw [blockMul, hpp, hqq]
  · obtain ⟨r, hr, hpr, hrp⟩ := hp.2
    obtain ⟨s, hs, hqs, hsq⟩ := hq.2
    exact ⟨blockSum r s, blockEntries hS hr hs, by rw [blockMul, hpr, hqs, blockOne], by rw [blockMul, hrp, hsq, blockOne]⟩
lemma blockCont : Continuous (fun z : UMatrix A m × UMatrix A n => blockSum z.1 z.2) := by
  apply (CStarMatrix.ofMatrixL (m := Fin (m+n)) (n := Fin (m+n)) (A := Unitization ℂ A)).continuous.comp
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun z : UMatrix A m × UMatrix A n =>
    Matrix.fromBlocks (CStarMatrix.ofMatrix.symm z.1) 0 0 (CStarMatrix.ofMatrix.symm z.2)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  · exact (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply b).comp ((continuous_apply a).comp continuous_snd)

variable {odd reduced : Bool} {S T : Set A}
abbrev Q (odd reduced : Bool) (S : Set A) := KFree A ⧸ kRelations odd reduced S
noncomputable def mk (odd reduced : Bool) (S : Set A) : KFree A →+ Q odd reduced S := QuotientAddGroup.mk' _
lemma symMem {p : UMatrix A n} (hp : admissible odd S p) : kSymbol p ∈ kSupport odd S :=
  AddSubgroup.subset_closure ⟨n, p, hp, rfl⟩
lemma admMono (h : S ⊆ T) {p : UMatrix A n} (hp : admissible odd S p) : admissible odd T p := by
  refine ⟨fun i j => h (hp.1 i j), ?_⟩
  cases odd
  · exact hp.2
  · obtain ⟨q, hq, h₁, h₂⟩ := hp.2
    exact ⟨q, fun i j => h (hq i j), h₁, h₂⟩
lemma supportMono (h : S ⊆ T) : kSupport odd S ≤ kSupport odd T := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨n, p, hp, rfl⟩
  exact symMem (admMono h hp)
lemma relMono (h : S ⊆ T) : kRelations odd reduced S ≤ kRelations odd reduced T := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  apply AddSubgroup.subset_closure
  rcases hz with ⟨n, p, q, γ, hγ, rfl⟩ | ⟨m, n, p, q, hp, hq, rfl⟩ | hz | hz
  · exact Or.inl ⟨n, p, q, γ, fun t => admMono h (hγ t), rfl⟩
  · exact Or.inr (Or.inl ⟨m, n, p, q, admMono h hp, admMono h hq, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl hz))
  · exact Or.inr (Or.inr (Or.inr hz))
noncomputable def forward (h : S ⊆ T) : kGroup odd reduced S →+ kGroup odd reduced T := by
  let l : Q odd reduced S →+ Q odd reduced T := QuotientAddGroup.lift _ (mk odd reduced T) (by
    rw [mk, QuotientAddGroup.ker_mk']
    exact relMono h)
  refine ((l.comp (kGroup odd reduced S).subtype).codRestrict _ fun x => ?_)
  obtain ⟨z, hz, he⟩ := AddSubgroup.mem_map.mp x.property
  exact AddSubgroup.mem_map.mpr ⟨z, supportMono h hz, by change (mk odd reduced T) z = l x.val; rw [← he]; rfl⟩
lemma forwardClass (h : S ⊆ T) (z : KFree A) (hz : z ∈ kSupport odd S) :
    forward (odd := odd) (reduced := reduced) h (kClass odd reduced S z hz) =
      kClass odd reduced T z (supportMono h hz) := rfl
lemma supportExt {G : Type*} [AddCommGroup G] {f g : KFree A →+ G}
    (h : ∀ n (p : UMatrix A n), admissible odd S p → f (kSymbol p) = g (kSymbol p))
    {z : KFree A} (hz : z ∈ kSupport odd S) : f z = g z := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨n, p, hp, rfl⟩ := hx; exact h n p hp
  | zero => simp
  | add x y hx hy h₁ h₂ => simp [h₁, h₂]
  | neg x hx h₁ => simp [h₁]
lemma presented (h : S ⊆ T) (F : KFree A →+ kGroup odd reduced S)
    (hF : kRelations odd reduced T ≤ F.ker)
    (hS : ∀ n (p : UMatrix A n) (hp : admissible odd S p), F (kSymbol p) = kClass odd reduced S _ (symMem hp))
    (hT : ∀ n (p : UMatrix A n) (hp : admissible odd T p),
      forward (odd := odd) (reduced := reduced) h (F (kSymbol p)) = kClass odd reduced T _ (symMem hp)) :
    inclusionIsIso odd reduced S T := by
  let g : kGroup odd reduced T →+ kGroup odd reduced S := (QuotientAddGroup.lift _ F hF).comp (kGroup odd reduced T).subtype
  let f := forward (odd := odd) (reduced := reduced) h
  have gl (z : KFree A) (hz : z ∈ kSupport odd T) : g (kClass odd reduced T z hz) = F z := rfl
  have ofClass (U : Set A) (x : kGroup odd reduced U) : ∃ z hz, kClass odd reduced U z hz = x := by
    obtain ⟨z, hz, he⟩ := AddSubgroup.mem_map.mp x.property
    exact ⟨z, hz, Subtype.ext he⟩
  have l : Function.LeftInverse g f := by
    intro x
    obtain ⟨z, hz, rfl⟩ := ofClass S x
    rw [show f (kClass odd reduced S z hz) = _ from forwardClass h z hz, gl]
    apply Subtype.ext
    exact supportExt (f := (kGroup odd reduced S).subtype.comp F) (g := mk odd reduced S)
      (fun n p hp => congrArg Subtype.val (hS n p hp)) hz
  have r : Function.RightInverse g f := by
    intro x
    obtain ⟨z, hz, rfl⟩ := ofClass T x
    rw [gl]
    apply Subtype.ext
    exact supportExt (f := (kGroup odd reduced T).subtype.comp (f.comp F)) (g := mk odd reduced T)
      (fun n p hp => congrArg Subtype.val (hT n p hp)) hz
  exact ⟨AddEquiv.ofBijective f ⟨l.injective, r.surjective⟩, fun z hz => rfl⟩
noncomputable def label (S : Set A) (odd reduced : Bool) (p : UMatrix A n) (hp : admissible odd S p) :
    kGroup odd reduced S := kClass odd reduced S (kSymbol p) (symMem hp)
lemma zeroOfRel {z : KFree A} (hz : z ∈ kRelations odd reduced S) : mk odd reduced S z = 0 := by
  apply AddMonoidHom.mem_ker.mp
  rwa [mk, QuotientAddGroup.ker_mk']
lemma labelZero {p : UMatrix A n} (hp : admissible odd S p) (h : kSymbol p ∈ kRelations odd reduced S) :
    label S odd reduced p hp = 0 := Subtype.ext (zeroOfRel h)
lemma pathEq (S : Set A) {p q : UMatrix A n} (γ : Path p q) (hγ : ∀ t, admissible odd S (γ t)) :
    label S odd reduced p (by simpa using hγ 0) = label S odd reduced q (by simpa using hγ 1) := by
  apply Subtype.ext
  change mk odd reduced S (kSymbol p) = mk odd reduced S (kSymbol q)
  have hz : kSymbol p - kSymbol q ∈ kRelations odd reduced S := AddSubgroup.subset_closure (Or.inl ⟨n,p,q,γ,hγ,rfl⟩)
  exact sub_eq_zero.mp (by simpa only [map_sub] using zeroOfRel hz)
lemma blockEq (S : Set A) {p : UMatrix A m} {q : UMatrix A n}
    (hp : admissible odd S p) (hq : admissible odd S q) (hb : admissible odd S (blockSum p q)) :
    label S odd reduced (blockSum p q) hb = label S odd reduced p hp + label S odd reduced q hq := by
  apply Subtype.ext
  have hz : kSymbol (blockSum p q) - kSymbol p - kSymbol q ∈ kRelations odd reduced S :=
    AddSubgroup.subset_closure (Or.inr (Or.inl ⟨m,n,p,q,hp,hq,rfl⟩))
  have h := zeroOfRel hz
  simp only [map_sub, sub_sub] at h
  exact sub_eq_zero.mp h

set_option maxHeartbeats 500000 in
lemma labels (hST : S ⊆ T) (h₀ : 0 ∈ S)
    (d : ∀ n (p : Adm odd T n), p.val ∈ closure {q | admissible odd S q})
    (loc : ∀ n (p : Adm odd T n), ∃ U, IsOpen U ∧ p.val ∈ U ∧ Neigh odd S U ∧ Neigh odd T U) :
    ∃ f : ∀ n, Adm odd T n → kGroup odd reduced S,
      (∀ n (p : Adm odd S n), f n ⟨p.val,admMono hST p.property⟩ = label S odd reduced p.val p.property) ∧
      (∀ n (p : Adm odd T n), forward hST (f n p) = label T odd reduced p.val p.property) ∧
      (∀ n (p q : Adm odd T n) (γ : Path p.val q.val), (∀ t, admissible odd T (γ t)) → f n p = f n q) ∧
      (∀ m n (p : Adm odd T m) (q : Adm odd T n),
        f (m+n) ⟨blockSum p.val q.val, blockAdm (hST h₀) p.property q.property⟩ = f m p + f n q) := by
  classical
  choose U ho hx hl ht using loc
  have pick {n} (p : Adm odd T n) {V : Set (UMatrix A n)} (hV : IsOpen V) (hpV : p.val ∈ V) :
      ∃ r : Adm odd S n, r.val ∈ V := by
    obtain ⟨q,hq,hqa⟩ := mem_closure_iff.mp (d n p) V hV hpV
    exact ⟨⟨q,hqa⟩,hq⟩
  choose r hr using fun n (p : Adm odd T n) => pick p (ho n p) (hx n p)
  let f (n) (p : Adm odd T n) := label S odd reduced (r n p).val (r n p).property
  have eqf {n} (p : Adm odd T n) (q : Adm odd S n) (hq : q.val ∈ U n p) :
      f n p = label S odd reduced q.val q.property := by
    obtain ⟨γ,hγ⟩ := hl n p _ (hr n p) (r n p).property _ hq q.property
    exact pathEq S γ hγ
  refine ⟨f, fun n p => eqf _ p (hx _ _), ?_, ?_, ?_⟩
  · intro n p
    change forward hST (kClass odd reduced S _ _) = _
    rw [forwardClass]
    obtain ⟨γ,hγ⟩ := ht n p _ (hr n p) (admMono hST (r n p).property) _ (hx n p) p.property
    exact pathEq T γ hγ
  · intro n p q γ hγ
    let e (t : unitInterval) : Adm odd T n := ⟨γ t, hγ t⟩
    have hloc : IsLocallyConstant (fun t => f n (e t)) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro t
      have hn : ∀ᶠ t' in 𝓝 t, γ t' ∈ U n (e t) :=
        ((ho n (e t)).preimage γ.continuous).mem_nhds (hx n (e t))
      filter_upwards [hn] with t' ht'
      obtain ⟨a,ha,hb⟩ := pick (e t') ((ho n (e t')).inter (ho n (e t))) ⟨hx n (e t'),ht'⟩
      exact (eqf _ a ha).trans (eqf _ a hb).symm
    have ep : e 0 = p := Subtype.ext γ.source
    have eq : e 1 = q := Subtype.ext γ.target
    simpa only [ep, eq] using hloc.apply_eq_of_preconnectedSpace 0 1
  · intro m n p q
    let b : Adm odd T (m+n) := ⟨blockSum p.val q.val,blockAdm (hST h₀) p.property q.property⟩
    let w := (fun z : UMatrix A m × UMatrix A n => blockSum z.1 z.2)
    have hw : IsOpen (w ⁻¹' U (m+n) b) := (ho _ b).preimage blockCont
    obtain ⟨V,W,hV,hW,hp,hq,hVW⟩ := isOpen_prod_iff.mp hw p.val q.val (hx _ b)
    obtain ⟨a,ha,hau⟩ := pick p (hV.inter (ho _ p)) ⟨hp,hx _ p⟩
    obtain ⟨c,hc,hcu⟩ := pick q (hW.inter (ho _ q)) ⟨hq,hx _ q⟩
    let ac : Adm odd S (m+n) := ⟨blockSum a.val c.val, blockAdm h₀ a.property c.property⟩
    have hac : ac.val ∈ U (m+n) b := hVW (show (a.val,c.val) ∈ V ×ˢ W from ⟨ha,hc⟩)
    change f (m+n) b = f m p + f n q
    rw [eqf b ac hac, eqf p a hau, eqf q c hcu]
    exact blockEq S a.property c.property ac.property

lemma neutralAdm (h₀ : 0 ∈ S) (odd : Bool) (n : ℕ) :
    admissible odd S (if odd then (1 : UMatrix A n) else 0) := by
  cases odd
  · exact ⟨fun i j => h₀, by change (0 : UMatrix A n) * 0 = 0; simp⟩
  · classical
    have h₁ : entriesIn S (1 : UMatrix A n) := by
      intro i j
      rw [CStarMatrix.one_apply]
      split <;> exact h₀
    exact ⟨h₁,1,h₁,mul_one _,one_mul _⟩

set_option maxHeartbeats 500000 in
lemma kIso (hST : S ⊆ T) (h₀ : 0 ∈ S)
    (d : ∀ n (p : Adm odd T n), p.val ∈ closure {q | admissible odd S q})
    (loc : ∀ n (p : Adm odd T n), ∃ U, IsOpen U ∧ p.val ∈ U ∧ Neigh odd S U ∧ Neigh odd T U) :
    inclusionIsIso odd reduced S T := by
  classical
  obtain ⟨f, hfS, hfT, hfP, hfB⟩ := labels (reduced := reduced) hST h₀ d loc
  let ψ (z : Σ n : ℕ, UMatrix A n) : kGroup odd reduced S :=
    if h : admissible odd T z.2 then f z.1 ⟨z.2,h⟩ else 0
  let F : KFree A →+ kGroup odd reduced S := FreeAbelianGroup.lift ψ
  have fEval {n} (p : UMatrix A n) (hp : admissible odd T p) : F (kSymbol p) = f n ⟨p,hp⟩ := by
    simp [F, kSymbol, ψ, hp]
  have fSelf {n} (p : UMatrix A n) (hp : admissible odd S p) : F (kSymbol p) = label S odd reduced p hp :=
    (fEval p (admMono hST hp)).trans (hfS n ⟨p,hp⟩)
  refine presented hST F ?_ (fun _ p hp => fSelf p hp) (fun n p hp => ?_)
  · apply (AddSubgroup.closure_le _).mpr
    intro z hz
    apply AddMonoidHom.mem_ker.mpr
    rcases hz with ⟨n,p,q,γ,hγ,rfl⟩ | ⟨m,n,p,q,hp,hq,rfl⟩ | ⟨n,rfl⟩ | ⟨hred,n,p,hp,rfl⟩
    · have hp : admissible odd T p := by simpa using hγ 0
      have hq : admissible odd T q := by simpa using hγ 1
      rw [map_sub, fEval p hp, fEval q hq, hfP n ⟨p,hp⟩ ⟨q,hq⟩ γ hγ, sub_self]
    · rw [map_sub, map_sub, fEval _ (blockAdm (hST h₀) hp hq), hfB m n ⟨p,hp⟩ ⟨q,hq⟩, fEval p hp, fEval q hq]
      abel
    · rw [fSelf _ (neutralAdm h₀ odd n)]
      exact labelZero _ (AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inl ⟨n,rfl⟩))))
    · have hps := admMono (Set.singleton_subset_iff.mpr h₀) hp
      rw [fSelf p hps]
      exact labelZero _ (AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr ⟨hred,n,p,hp,rfl⟩))))
  · rw [fEval p hp]
    exact hfT n ⟨p,hp⟩
end OMA.DenseIdeal

theorem OMA.solution : type_of% @OMA.S_mo_164934.main := by
  intro A inst hn I hd hc hs
  constructor
  · intro odd reduced
    exact OMA.DenseIdeal.kIso (Set.subset_univ _) I.zero_mem
      (fun n p => OMA.DenseIdeal.denseAdm I hd hc hs odd n p.val p.property)
      (OMA.DenseIdeal.neighAdm I hc odd)
  · intro n hn e he ε hε
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    exact OMA.DenseIdeal.projectApprox I hd hc hs e he ε hε
