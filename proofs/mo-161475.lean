import OMAStatements.S_mo_161475

namespace OMA.GAux
open Filter Set MeasureTheory
open scoped ENNReal

structure Charge (α : Type*) where
  val : Set α → ℝ
  nonneg : ∀ s, 0 ≤ val s
  add : ∀ s t, Disjoint s t → val (s ∪ t) = val s + val t

lemma Charge.mono {α : Type*} (p : Charge α) : Monotone p.val := by
  intro a b h
  have e : a ∪ (b \ a) = b := by
    ext z
    by_cases hz : z ∈ a
    · simp [hz, h hz]
    · simp [hz]
  have := p.add a (b \ a) disjoint_sdiff_right
  rw [e] at this
  linarith [p.nonneg (b \ a)]

lemma small_infinite (p : Charge ℕ) {S : Set ℕ} (hS : S.Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ⊆ S, T.Infinite ∧ p.val T < ε := by
  classical
  let e := hS.natEmbedding S
  let T (k : ℕ) : Set ℕ := range (fun i : ℕ => (e (Nat.pair k i)).val)
  have hinj (k : ℕ) : Function.Injective (fun i : ℕ => (e (Nat.pair k i)).val) := by
    intro i j h
    exact (Nat.pair_eq_pair.mp (e.injective (Subtype.ext h))).2
  have hd : Pairwise fun i j => Disjoint (T i) (T j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨a,rfl⟩ ⟨b,h⟩
    exact hij (Nat.pair_eq_pair.mp (e.injective (Subtype.ext h.symm))).1
  by_contra! hn
  have hge (k : ℕ) : ε ≤ p.val (T k) :=
    hn (T k) (by rintro _ ⟨i,rfl⟩; exact (e _).property) (infinite_range_of_injective (hinj k))
  have hb (n : ℕ) : n * ε ≤ p.val (⋃ k ∈ Iio n, T k) := by
    induction n with
    | zero => simpa using p.nonneg ∅
    | succ n ih =>
      change ((n+1 : ℕ) : ℝ) * ε ≤ p.val (⋃ k ∈ Iio (n+1), T k)
      have hu : (⋃ k ∈ Iio (n+1), T k) = T n ∪ (⋃ k ∈ Iio n, T k) := by
        ext a
        simp only [mem_iUnion, mem_Iio, mem_union]
        constructor
        · rintro ⟨k,hk,ha⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk'|rfl
          · exact Or.inr ⟨k,hk',ha⟩
          · exact Or.inl ha
        · rintro (ha|⟨k,hk,ha⟩)
          · exact ⟨n,Nat.lt_succ_self _,ha⟩
          · exact ⟨k,hk.trans (Nat.lt_succ_self _),ha⟩
      rw [hu, p.add]
      · push_cast; linarith [hge n]
      · rw [Set.disjoint_left]
        intro a ha hb
        simp only [mem_iUnion, mem_Iio] at hb
        obtain ⟨i,hi,hai⟩ := hb
        exact Set.disjoint_left.mp (hd (Nat.ne_of_gt hi)) ha hai
  obtain ⟨n, hn⟩ := exists_nat_gt (p.val univ / ε)
  have H := (div_lt_iff₀ hε).mp hn
  have H' := (hb n).trans (p.mono (subset_univ _))
  linarith

lemma img_Iio (r : ℕ → ℕ) (k : ℕ) : insert (r k) (r '' Iio k) = r '' Iio (k+1) := by
  have he : Iio (k+1) = insert k (Iio k) := by ext j; simp
  rw [he]
  ext a
  simp only [Set.mem_insert_iff, Set.mem_image]
  aesop

lemma phillips_diag (p : ℕ → Charge ℕ) (v : ℕ → Set ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hv : ∀ n s, |v n s| ≤ (p n).val s)
    (ha : ∀ n s t, Disjoint s t → v n (s ∪ t) = v n s + v n t)
    (h0 : ∀ s, Tendsto (fun n => v n s) atTop (nhds 0))
    (hb : ∀ n, 3*ε ≤ v n {n}) : False := by
  classical
  let P := {t : Finset ℕ × Set ℕ // t.2.Infinite}
  have step (t : P) : ∃ u : P, ∃ n : ℕ,
      n ∈ t.val.2 ∧ (∀ i ∈ t.val.1, i < n) ∧ |v n t.val.1| < ε ∧
      u.val.1 = insert n t.val.1 ∧ u.val.2 ⊆ t.val.2 \ Set.Iic n ∧
      (p n).val u.val.2 < ε := by
    have ht := (h0 (↑t.val.1 : Set ℕ)).abs.eventually_lt_const (show |(0 : ℝ)| < ε by simpa)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ht
    let M := max N (t.val.1.sup id)
    obtain ⟨n,hn,hn'⟩ := t.property.exists_notMem_finite (Set.finite_Iic M)
    have hmn : M < n := Nat.lt_of_not_ge hn'
    obtain ⟨U,hU,hUi,hUp⟩ := small_infinite (p n) (t.property.sdiff (Set.finite_Iic n)) hε
    refine ⟨⟨(insert n t.val.1,U), hUi⟩, n, hn, ?_, hN n ((le_max_left _ _).trans hmn.le), rfl, hU, hUp⟩
    intro i hi
    exact ((Finset.le_sup (f := id) hi).trans (le_max_right N _)).trans_lt hmn
  choose next n hnt hlt hsmall hnext hsub hp using step
  let t (k : ℕ) : P := Nat.rec ⟨(∅, univ), infinite_univ⟩ (fun _ t => next t) k
  let r (k : ℕ) := n (t k)
  have ht (k : ℕ) : t (k+1) = next (t k) := rfl
  have hanti : Antitone (fun k => (t k).val.2) :=
    antitone_nat_of_succ_le (fun k => by rw [ht]; exact (hsub (t k)).trans sdiff_subset)
  have hlt' {i j : ℕ} (hij : i < j) : r i < r j := by
    have hmem : r j ∈ (t (i+1)).val.2 := hanti (Nat.succ_le_of_lt hij) (hnt (t j))
    rw [ht] at hmem
    exact Nat.lt_of_not_ge ((hsub (t i) hmem).2)
  have hpast (k : ℕ) : (↑(t k).val.1 : Set ℕ) = r '' Iio k := by
    induction k with
    | zero => simp [t]
    | succ k ih =>
      rw [ht, hnext, Finset.coe_insert, ih]
      exact img_Iio r k
  have hpart (k : ℕ) : range r = ((↑(t k).val.1 : Set ℕ) ∪ {r k}) ∪ (r '' Ioi k) := by
    rw [hpast]
    ext a
    simp only [mem_range, mem_union, mem_image, mem_Iio, mem_Ioi, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rcases lt_trichotomy i k with hi|rfl|hi
      · exact Or.inl (Or.inl ⟨i,hi,rfl⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨i,hi,rfl⟩
    · rintro ((⟨i,hi,rfl⟩ | rfl) | ⟨i,hi,rfl⟩) <;> exact ⟨_,rfl⟩
  have hpos (k : ℕ) : ε < v (r k) (range r) := by
    have h₁ : Disjoint (↑(t k).val.1 : Set ℕ) {r k} := by
      rw [Set.disjoint_left]
      intro a ha h
      have h' := hlt (t k) a ha
      simp only [mem_singleton_iff] at h
      rw [h] at h'
      exact lt_irrefl _ h'
    have h₂ : Disjoint ((↑(t k).val.1 : Set ℕ) ∪ {r k}) (r '' Ioi k) := by
      rw [Set.disjoint_left, hpast]
      rintro a (⟨j,hj,rfl⟩ | ha) ⟨i,hi,heq⟩
      · exact (hlt' (hj.trans hi)).ne heq.symm
      · rw [mem_singleton_iff.mp ha] at heq
        exact (hlt' hi).ne heq.symm
    have htail : r '' Ioi k ⊆ (t (k+1)).val.2 := by
      rintro _ ⟨i,hi,rfl⟩
      exact hanti (Nat.succ_le_of_lt hi) (hnt (t i))
    have H := (hv (r k) (r '' Ioi k)).trans ((p (r k)).mono htail)
    rw [ht] at H
    rw [hpart k, ha _ _ _ h₂, ha _ _ _ h₁]
    have := neg_abs_le (v (r k) (t k).val.1)
    have := neg_abs_le (v (r k) (r '' Ioi k))
    linarith [hb (r k), hsmall (t k), hp (t k)]
  have hm : StrictMono r := fun _ _ h => hlt' h
  have hc := ((h0 (range r)).comp hm.tendsto_atTop).eventually_lt_const hε
  exact (hc.and (Eventually.of_forall hpos)).exists.elim fun _ h => lt_asymm h.1 h.2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
abbrev B (μ : Measure Ω) := Lp ℝ ⊤ μ

lemma ae_bound (x : B μ) : ∀ᵐ a ∂μ, ‖x a‖ ≤ ‖x‖ := by
  simpa only [lpNorm, if_pos (Lp.aestronglyMeasurable x), Lp.norm_def] using
    ae_le_lpNorm_exponent_top (Lp.memLp x)

lemma bound_norm (x : B μ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ a ∂μ, ‖x a‖ ≤ C) : ‖x‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)

def Alg (Ω : Type*) [MeasurableSpace Ω] : Subalgebra ℝ (Ω → ℝ) where
  carrier := {u | Measurable u ∧ ∃ C : ℝ, ∀ a, ‖u a‖ ≤ C}
  add_mem' := by
    rintro u v ⟨hu, C, hC⟩ ⟨hv, D, hD⟩
    exact ⟨hu.add hv, C+D, fun a => (norm_add_le _ _).trans (add_le_add (hC a) (hD a))⟩
  mul_mem' := by
    rintro u v ⟨hu, C, hC⟩ ⟨hv, D, hD⟩
    refine ⟨hu.mul hv, C*D, fun a => ?_⟩
    change ‖u a * v a‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hC a) (hD a) (norm_nonneg _) ((norm_nonneg _).trans (hC a))
  algebraMap_mem' := fun r => ⟨measurable_const, ‖r‖, fun _ => le_rfl⟩
  zero_mem' := ⟨measurable_const, 0, by simp⟩
  one_mem' := ⟨measurable_const, 1, by simp⟩

abbrev A (Ω : Type*) [MeasurableSpace Ω] := ↥(Alg Ω)

lemma pack_mem (u : A Ω) : MemLp u.val ⊤ μ := by
  obtain ⟨hu,C,hC⟩ := u.property
  exact memLp_top_of_bound hu.aestronglyMeasurable C (Eventually.of_forall hC)

noncomputable def pack₀ (μ : Measure Ω) (u : A Ω) : B μ :=
  (pack_mem (μ := μ) u).toLp u.val

lemma ae_pack₀ (μ : Measure Ω) (u : A Ω) : (pack₀ μ u : Ω → ℝ) =ᵐ[μ] u.val :=
  MemLp.coeFn_toLp (pack_mem u)

noncomputable def pack (μ : Measure Ω) : A Ω →ₗ[ℝ] B μ where
  toFun := pack₀ μ
  map_add' u v := by
    apply Lp.ext
    filter_upwards [ae_pack₀ μ (u+v), ae_pack₀ μ u, ae_pack₀ μ v,
      Lp.coeFn_add (pack₀ μ u) (pack₀ μ v)] with a ha hb hc hd
    change (pack₀ μ (u+v)) a = (pack₀ μ u + pack₀ μ v) a
    rw [ha,hd]
    change u.val a + v.val a = (pack₀ μ u) a + (pack₀ μ v) a
    rw [hb,hc]
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [ae_pack₀ μ (r • u), ae_pack₀ μ u, Lp.coeFn_smul r (pack₀ μ u)] with a ha hb hc
    change (pack₀ μ (r • u)) a = (r • pack₀ μ u) a
    rw [ha,hc]
    change r * u.val a = r * (pack₀ μ u) a
    rw [hb]

lemma ae_pack (u : A Ω) : (pack μ u : Ω → ℝ) =ᵐ[μ] u.val := ae_pack₀ μ u

lemma pack_bound (u : A Ω) {C : ℝ} (hC : 0 ≤ C) (h : ∀ a, ‖u.val a‖ ≤ C) : ‖pack μ u‖ ≤ C := by
  apply bound_norm _ hC
  filter_upwards [ae_pack (μ := μ) u] with a ha
  rw [ha]
  exact h a

lemma lift_ball (x : B μ) {C : ℝ} (h : ‖x‖ ≤ C) :
    ∃ u : A Ω, (∀ a, ‖u.val a‖ ≤ C) ∧ pack μ u = x := by
  have hC : 0 ≤ C := (norm_nonneg _).trans h
  have hm : Measurable (fun a => max (-C) (min C (x a))) :=
    measurable_const.max (measurable_const.min (Lp.stronglyMeasurable x).measurable)
  have hb : ∀ a, ‖max (-C) (min C (x a))‖ ≤ C := by
    intro a
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [norm_nonneg x]) (min_le_left _ _)⟩
  let u : A Ω := ⟨_, hm, C, hb⟩
  refine ⟨u,hb,Lp.ext ?_⟩
  filter_upwards [ae_bound x, ae_pack (μ := μ) u] with a ha hu
  rw [hu]
  change max (-C) (min C (x a)) = _
  rcases abs_le.mp (show |x a| ≤ C by simpa using ha.trans h) with ⟨hl,hr⟩
  rw [min_eq_right hr, max_eq_right hl]

lemma finite_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (f : ι → StrongDual ℝ E) (Φ : StrongDual ℝ (StrongDual ℝ E))
    (ε : ℝ) (hε : 0 < ε) : ∃ x : E, ‖x‖ ≤ ‖Φ‖+1 ∧ ∀ i, |f i x - Φ (f i)| < ε := by
  classical
  let C := ‖Φ‖ + 1
  have hC : 0 < C := by dsimp [C]; linarith [ContinuousLinearMap.opNorm_nonneg Φ]
  let T : E →ₗ[ℝ] (ι → ℝ) := LinearMap.pi (fun i => (f i).toLinearMap)
  let p : ι → ℝ := fun i => Φ (f i)
  let S := T '' Metric.closedBall (0 : E) C
  have hc : Convex ℝ (closure S) := ((convex_closedBall (0 : E) C).linear_image T).closure
  have hp : p ∈ closure S := by
    by_contra hn
    obtain ⟨L, r, hL, hr⟩ := geometric_hahn_banach_closed_point hc isClosed_closure hn
    let F : StrongDual ℝ E := ∑ i, L (Pi.single i 1) • f i
    have rep (v : ι → ℝ) : L v = ∑ i, v i * L (Pi.single i 1) := by
      have h : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
        ext j
        simp [Pi.single_apply, mul_ite]
      calc
        L v = L (∑ i, v i • Pi.single i (1 : ℝ)) := congrArg L h.symm
        _ = _ := by simp [smul_eq_mul]
    have hF (x : E) : F x = L (T x) := by
      rw [rep]
      simp [F,T,smul_eq_mul,mul_comm]
    have hΦ : Φ F = L p := by
      rw [rep]
      simp [F,p,smul_eq_mul,mul_comm]
    have h0 : 0 ≤ r := by
      have hz : T 0 ∈ closure S := subset_closure ⟨0, by simpa using hC.le, rfl⟩
      simpa using (hL (T 0) hz).le
    have hb (x : E) (hx : ‖x‖ ≤ C) : ‖F x‖ ≤ r := by
      have aux (y : E) (hy : ‖y‖ ≤ C) : F y ≤ r :=
        (hF y).trans_le (hL (T y) (subset_closure ⟨y, by simpa using hy, rfl⟩)).le
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by simpa using (neg_le_neg (aux (-x) (by simpa using hx))), aux x hx⟩
    have hf : ‖F‖ ≤ r / C := by
      apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg h0 hC.le)
      intro x
      by_cases hx : x = 0
      · simp [hx]
      have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsc : 0 < C / ‖x‖ := div_pos hC hx'
      have hbound : ‖(C / ‖x‖) • x‖ ≤ C := by
        rw [norm_smul, Real.norm_of_nonneg hsc.le, div_mul_cancel₀ _ hx'.ne']
      have h := hb _ hbound
      rw [map_smul, norm_smul, Real.norm_of_nonneg hsc.le, div_mul_eq_mul_div] at h
      have h' := (div_le_iff₀ hx').mp h
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hC).mpr (by linarith)
    have hφ := Φ.le_opNorm F
    rw [hΦ, Real.norm_eq_abs] at hφ
    have hle : ‖Φ‖ * ‖F‖ ≤ C * ‖F‖ := by
      apply mul_le_mul_of_nonneg_right _ (ContinuousLinearMap.opNorm_nonneg F)
      dsimp [C]; linarith
    have hh' := (le_div_iff₀ hC).mp hf
    rw [mul_comm] at hh'
    linarith [le_abs_self (L p)]
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hp ε hε
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨x, by simpa using hx, fun i => ?_⟩
  have h := (dist_pi_le_iff dist_nonneg).mp (le_rfl : dist p (T x) ≤ _) i
  rw [Real.dist_eq, abs_sub_comm] at h
  exact h.trans_lt hdist

def Pos (u : A Ω) : Prop := ∀ a, 0 ≤ u.val a
def Dom (y u : A Ω) : Prop := ∀ a, ‖y.val a‖ ≤ u.val a

lemma pos_add {u v : A Ω} (hu : Pos u) (hv : Pos v) : Pos (u + v) :=
  fun a => add_nonneg (hu a) (hv a)
lemma pos_smul {u : A Ω} (hu : Pos u) {r : ℝ} (hr : 0 ≤ r) : Pos (r • u) :=
  fun a => mul_nonneg hr (hu a)
lemma pos_sq (u : A Ω) : Pos (u^2) := fun a => sq_nonneg (u.val a)
lemma dom_zero (u : A Ω) (hu : Pos u) : Dom 0 u := fun a => by simpa using hu a
lemma dom_neg {y u : A Ω} (h : Dom y u) : Dom (-y) u := fun a => by
  change ‖-y.val a‖ ≤ _
  rw [norm_neg]
  exact h a
lemma dom_add {y z u v : A Ω} (hy : Dom y u) (hz : Dom z v) : Dom (y+z) (u+v) :=
  fun a => (norm_add_le _ _).trans (add_le_add (hy a) (hz a))
lemma dom_smul {y u : A Ω} (h : Dom y u) {r : ℝ} (hr : 0 ≤ r) : Dom (r • y) (r • u) := by
  intro a
  change ‖r * y.val a‖ ≤ r * u.val a
  rw [norm_mul, Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (h a) hr

noncomputable def Var (f : A Ω →ₗ[ℝ] ℝ) (u : A Ω) := sSup (f '' {y | Dom y u})
def Bnd (f : A Ω →ₗ[ℝ] ℝ) (M : ℝ) : Prop :=
  ∀ (y : A Ω) (C : ℝ), 0 ≤ C → (∀ a, ‖y.val a‖ ≤ C) → ‖f y‖ ≤ M*C

lemma var_bdd (f : A Ω →ₗ[ℝ] ℝ) {M : ℝ} (hf : Bnd f M) (u : A Ω) :
    BddAbove (f '' {y | Dom y u}) := by
  obtain ⟨_, C, hC⟩ := u.property
  refine ⟨M * max C 0, ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (le_abs_self _).trans (hf y _ (le_max_right _ _) fun a =>
    (hy a).trans ((le_abs_self _).trans ((hC a).trans (le_max_left _ _))))

lemma var_ge (f : A Ω →ₗ[ℝ] ℝ) {M : ℝ} (hf : Bnd f M) {u y : A Ω} (hy : Dom y u) : f y ≤ Var f u :=
  le_csSup (var_bdd f hf _) ⟨y,hy,rfl⟩
lemma var_nonneg (f : A Ω →ₗ[ℝ] ℝ) {M : ℝ} (hf : Bnd f M) {u : A Ω} (hu : Pos u) : 0 ≤ Var f u := by
  simpa using var_ge f hf (dom_zero u hu)
lemma var_le (f : A Ω →ₗ[ℝ] ℝ) {u : A Ω} (hu : Pos u) {t : ℝ}
    (h : ∀ y, Dom y u → f y ≤ t) : Var f u ≤ t :=
  csSup_le ⟨_, 0, dom_zero u hu, rfl⟩ (by rintro _ ⟨y,hy,rfl⟩; exact h y hy)
lemma var_mono (f : A Ω →ₗ[ℝ] ℝ) {M : ℝ} (hf : Bnd f M) {u v : A Ω} (hu : Pos u)
    (h : ∀ a, u.val a ≤ v.val a) : Var f u ≤ Var f v :=
  var_le f hu fun _ hy => var_ge f hf (fun a => (hy a).trans (h a))
lemma var_abs (f : A Ω →ₗ[ℝ] ℝ) {M : ℝ} (hf : Bnd f M) {u y : A Ω} (hy : Dom y u) :
    |f y| ≤ Var f u := by
  refine abs_le.mpr ⟨?_,var_ge f hf hy⟩
  have h := var_ge f hf (dom_neg hy)
  rw [map_neg] at h
  linarith

lemma dom_split {u v y : A Ω} (hu : Pos u) (hv : Pos v) (h : Dom y (u+v)) :
    ∃ z : A Ω, Dom z u ∧ Dom (y-z) v := by
  let z₀ (a : Ω) := max (-u.val a) (min (u.val a) (y.val a))
  have hm : Measurable z₀ := u.property.1.neg.max (u.property.1.min y.property.1)
  have hz (a : Ω) : ‖z₀ a‖ ≤ u.val a := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [hu a]) (min_le_left _ _)⟩
  obtain ⟨_, C, hc⟩ := u.property
  let z : A Ω := ⟨z₀,hm,C,fun a => (hz a).trans ((le_abs_self _).trans (hc a))⟩
  refine ⟨z,hz,fun a => ?_⟩
  change ‖y.val a - z₀ a‖ ≤ v.val a
  rw [Real.norm_eq_abs, abs_le]
  have hy : - (u.val a + v.val a) ≤ y.val a ∧ y.val a ≤ u.val a + v.val a := abs_le.mp (h a)
  dsimp only [z₀]
  by_cases h₁ : y.val a ≤ u.val a
  · rw [min_eq_right h₁]
    rcases le_total (-u.val a) (y.val a) with h₂|h₂
    · rw [max_eq_right h₂, sub_self]
      exact ⟨by linarith [hv a],hv a⟩
    · rw [max_eq_left h₂]
      constructor <;> linarith [hv a,hy.1]
  · rw [min_eq_left (le_of_not_ge h₁), max_eq_right (by linarith [hu a])]
    constructor <;> linarith [hv a,hy.2]

lemma var_add (f : A Ω →ₗ[ℝ] ℝ) {M : ℝ} (hf : Bnd f M) {u v : A Ω} (hu : Pos u) (hv : Pos v) :
    Var f (u+v) = Var f u + Var f v := by
  apply le_antisymm
  · apply var_le f (pos_add hu hv)
    intro y hy
    obtain ⟨z,h₁,h₂⟩ := dom_split hu hv hy
    have h := add_le_add (var_ge f hf h₁) (var_ge f hf h₂)
    rw [map_sub] at h
    linarith
  · have hu' : Var f u ≤ Var f (u + v) - Var f v := by
      apply var_le f hu
      intro y hy
      have hv' : Var f v ≤ Var f (u + v) - f y := by
        apply var_le f hv
        intro z hz
        have h := var_ge f hf (dom_add hy hz)
        rw [map_add] at h
        linarith
      linarith
    linarith

lemma var_smul (f : A Ω →ₗ[ℝ] ℝ) {M : ℝ} (hf : Bnd f M) {u : A Ω} (hu : Pos u) {r : ℝ} (hr : 0 < r) :
    Var f (r • u) = r * Var f u := by
  apply le_antisymm
  · apply var_le f (pos_smul hu hr.le)
    intro y hy
    have h := dom_smul hy (inv_nonneg.mpr hr.le)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h
    have hh := var_ge f hf h
    rw [map_smul, smul_eq_mul, ← div_eq_inv_mul] at hh
    exact (div_le_iff₀ hr).mp hh |>.trans_eq (mul_comm _ _)
  · rw [← le_div_iff₀' hr]
    apply var_le f hu
    intro y hy
    have h := var_ge f hf (dom_smul hy hr.le)
    rw [map_smul, smul_eq_mul] at h
    exact (le_div_iff₀' hr).mpr h

lemma var_bound (f : A Ω →ₗ[ℝ] ℝ) {M : ℝ} (hf : Bnd f M) {u : A Ω} (hu : Pos u)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ a, u.val a ≤ C) : Var f u ≤ M * C :=
  var_le f hu fun y hy => (le_abs_self _).trans (hf y C hC (fun a => (hy a).trans (h a)))

noncomputable def ind (s : Set Ω) (hs : MeasurableSet s) : A Ω := by
  classical
  refine ⟨s.indicator (fun _ => 1), measurable_const.indicator hs, 1, ?_⟩
  intro a
  by_cases h : a ∈ s <;> simp [h]
lemma ind_pos {s : Set Ω} (hs : MeasurableSet s) : Pos (ind s hs) := by
  intro a
  by_cases h : a ∈ s <;> simp [ind,h]
lemma ind_union {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    ind (s ∪ t) (hs.union ht) = ind s hs + ind t ht := by
  classical
  apply Subtype.ext
  exact Set.indicator_union_of_disjoint hd (fun _ => (1 : ℝ))

lemma glue {D : ℕ → Set Ω} (hm : ∀ i, MeasurableSet (D i)) (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (y : ℕ → A Ω) (hy : ∀ i, Dom (y i) (ind (D i) (hm i))) :
    ∃ Y : Set ℕ → A Ω, (∀ s, Dom (Y s) (ind (⋃ i ∈ s, D i) (MeasurableSet.biUnion s.to_countable fun i _ => hm i))) ∧
      (∀ i, Y {i} = y i) ∧ ∀ s t, Disjoint s t → Y (s ∪ t) = Y s + Y t := by
  classical
  let d : Option ℕ → Set Ω := fun i => i.elim (⋃ n, D n)ᶜ D
  let z : Option ℕ → Ω → ℝ := fun i => i.elim 0 (fun n => (y n).val)
  have hdm : ∀ i, MeasurableSet (d i) := fun i => by cases i; exact (MeasurableSet.iUnion hm).compl; exact hm _
  have hzm : ∀ i, Measurable (z i) := fun i => by cases i; exact measurable_const; exact (y _).property.1
  have hdd : Pairwise fun i j => Disjoint (d i) (d j) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · apply disjoint_compl_left_iff.mpr
      exact subset_iUnion D _
    · apply disjoint_compl_right_iff.mpr
      exact subset_iUnion D _
    · exact hd (fun he => hij (congrArg some he))
  obtain ⟨g,hg,he⟩ := exists_measurable_piecewise d hdm z hzm
    (fun i j hij a ha => ((Set.disjoint_left.mp (hdd hij)) ha.1 ha.2).elim)
  let U (s : Set ℕ) := ⋃ i ∈ s, D i
  have hU (s : Set ℕ) : MeasurableSet (U s) := MeasurableSet.biUnion s.to_countable fun i _ => hm i
  have hb : ∀ a, ‖g a‖ ≤ 1 := by
    intro a
    by_cases ha : a ∈ ⋃ i, D i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      rw [he (some i) hi]
      simpa [z,ind,hi] using hy i a
    · rw [he none ha]
      simp [z]
  let Y (s : Set ℕ) : A Ω := ⟨(U s).indicator g, hg.indicator (hU s), 1, fun a => by
    by_cases h : a ∈ U s <;> simp [h, Real.norm_eq_abs, show |g a| ≤ 1 by simpa using hb a]⟩
  refine ⟨Y,?_,?_,?_⟩
  · intro s a
    change ‖(U s).indicator g a‖ ≤ (U s).indicator (fun _ => (1 : ℝ)) a
    by_cases h : a ∈ U s
    · simpa [h] using hb a
    · simp [h]
  · intro i
    apply Subtype.ext
    funext a
    have hUi : U {i} = D i := by ext b; simp [U]
    change (U {i}).indicator g a = (y i).val a
    rw [hUi]
    by_cases ha : a ∈ D i
    · simpa [ha,z] using he (some i) ha
    · have h := hy i a
      change ‖(y i).val a‖ ≤ (D i).indicator (fun _ => (1 : ℝ)) a at h
      simp [ha] at h ⊢
      exact h.symm
  · intro s t hst
    apply Subtype.ext
    change (U (s ∪ t)).indicator g = (U s).indicator g + (U t).indicator g
    have h₁ : U (s ∪ t) = U s ∪ U t := by ext a; simp [U]; aesop
    have h₂ : Disjoint (U s) (U t) := by
      rw [Set.disjoint_left]
      intro a ha hb
      simp only [U, mem_iUnion] at ha hb
      obtain ⟨i,hi,hai⟩ := ha
      obtain ⟨j,hj,haj⟩ := hb
      have hne : i ≠ j := fun h => Set.disjoint_left.mp hst (h ▸ hi) hj
      exact Set.disjoint_left.mp (hd hne) hai haj
    rw [h₁]
    exact Set.indicator_union_of_disjoint h₂ g

structure PosEval (Ω : Type*) [MeasurableSpace Ω] (M : ℝ) where
  app : A Ω → ℝ
  mono : ∀ {u v : A Ω}, Pos u → (∀ a, u.val a ≤ v.val a) → app u ≤ app v
  add : ∀ {u v : A Ω}, Pos u → Pos v → app (u+v) = app u + app v
  smul : ∀ {u : A Ω} {r : ℝ}, Pos u → 0 < r → app (r • u) = r * app u
  bnd : ∀ {u : A Ω} {c : ℝ}, Pos u → 0 ≤ c → (∀ a, u.val a ≤ c) → 0 ≤ app u ∧ app u ≤ M * c

lemma sq_mid_id {M : ℝ} (L : PosEval Ω M) (x y : A Ω) :
    4 * L.app (((1/2 : ℝ) • (x+y))^2) + L.app ((y-x)^2) = 2 * L.app (x^2) + 2 * L.app (y^2) := by
  have hh : (4 : ℝ) • (((1/2 : ℝ) • (x+y))^2) + (y-x)^2 = (2 : ℝ) • (x^2) + (2 : ℝ) • (y^2) := by
    apply Subtype.ext
    funext a
    change 4 * ((1/2) * (x.val a + y.val a))^2 + (y.val a - x.val a)^2 = 2 * (x.val a)^2 + 2 * (y.val a)^2
    ring
  have he := congrArg L.app hh
  rw [L.add (pos_smul (pos_sq _) (by norm_num : (0 : ℝ) ≤ 4)) (pos_sq _),
    L.add (pos_smul (pos_sq _) (by norm_num : (0 : ℝ) ≤ 2)) (pos_smul (pos_sq _) (by norm_num : (0 : ℝ) ≤ 2)),
    L.smul (pos_sq _) (by norm_num : (0 : ℝ) < 4), L.smul (pos_sq _) (by norm_num : (0 : ℝ) < 2),
    L.smul (pos_sq _) (by norm_num : (0 : ℝ) < 2)] at he
  exact he

lemma small_diffs {M : ℝ} (L : PosEval Ω M) (F : ℕ → A Ω →ₗ[ℝ] ℝ) {C d : ℝ} (hd : 0 < d)
    (h0 : ∀ x, Tendsto (fun n => F n x) atTop (nhds 0))
    (hK : ∀ N : ℕ, ∃ x : A Ω, (∀ a, ‖x.val a‖ ≤ C) ∧ ∀ i ≤ N, d ≤ F i x)
    {I : Set ℕ} (hI : I.Infinite) {k : ℝ} (hk : 0 < k) :
    ∃ n ∈ I, ∃ w : A Ω, (∀ a, ‖w.val a‖ ≤ 2*C) ∧ d/2 < F n w ∧ L.app (w^2) < k := by
  let K (N : ℕ) : Set (A Ω) := {x | (∀ a, ‖x.val a‖ ≤ C) ∧ ∀ i ≤ N, d ≤ F i x}
  let E (x : A Ω) := L.app (x^2)
  let b (N : ℕ) := sInf (E '' K N)
  let B := sSup (range b)
  have ene (N : ℕ) : (E '' K N).Nonempty := by
    obtain ⟨x,hx⟩ := hK N
    exact ⟨E x,x,hx,rfl⟩
  have ebd (N : ℕ) {x : A Ω} (hx : x ∈ K N) : 0 ≤ E x ∧ E x ≤ M * C^2 := by
    apply L.bnd (pos_sq _) (sq_nonneg _)
    intro a
    change x.val a ^ 2 ≤ C^2
    have h := hx.1 a
    rw [Real.norm_eq_abs] at h
    nlinarith [(abs_le.mp h).1,(abs_le.mp h).2, sq_abs (x.val a)]
  have eb (N : ℕ) : BddBelow (E '' K N) := ⟨0, by rintro _ ⟨x,hx,rfl⟩; exact (ebd N hx).1⟩
  have bb : BddAbove (range b) := ⟨M * C^2, by
    rintro _ ⟨N,rfl⟩
    obtain ⟨x,hx⟩ := hK N
    exact (csInf_le (eb N) (mem_image_of_mem E hx)).trans (ebd N hx).2⟩
  have hB (N : ℕ) : b N ≤ B := le_csSup bb (mem_range_self N)
  obtain ⟨_, ⟨N,rfl⟩, hN⟩ := exists_lt_of_lt_csSup (range_nonempty b) (show B-k/8 < B by linarith)
  have choose_x (i : ℕ) : ∃ x ∈ K i, E x < B + k/8 := by
    obtain ⟨_, ⟨x,hx,rfl⟩, hx'⟩ := exists_lt_of_csInf_lt (ene i) (show b i < B+k/8 by linarith [hB i])
    exact ⟨x,hx,hx'⟩
  obtain ⟨x,hx,hxe⟩ := choose_x N
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((h0 x).eventually_lt_const (show (0 : ℝ) < d/2 by linarith))
  obtain ⟨n,hn,hn'⟩ := hI.exists_notMem_finite (Set.finite_Iic (max J N))
  have hJN : max J N ≤ n := (Nat.lt_of_not_ge hn').le
  obtain ⟨y,hy,hye⟩ := choose_x n
  let z := (1/2 : ℝ) • (x+y)
  have hz : z ∈ K N := by
    constructor
    · intro a
      change ‖(1/2 : ℝ) * (x.val a + y.val a)‖ ≤ C
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
      linarith [norm_add_le (x.val a) (y.val a),hx.1 a,hy.1 a]
    · intro i hi
      change d ≤ F i ((1/2 : ℝ) • (x+y))
      rw [map_smul, smul_eq_mul, map_add]
      linarith [hx.2 i hi,hy.2 i (hi.trans ((le_max_right J N).trans hJN))]
  have hzb : b N ≤ E z := csInf_le (eb N) (mem_image_of_mem E hz)
  refine ⟨n,hn,y-x,fun a => ?_, ?_, ?_⟩
  · exact (norm_sub_le _ _).trans (by linarith [hx.1 a,hy.1 a])
  · rw [map_sub]
    linarith [hy.2 n le_rfl,hJ n ((le_max_left J N).trans hJN)]
  · change E (y-x) < k
    have hh : 4 * E z + E (y-x) = 2 * E x + 2 * E y := sq_mid_id L x y
    linarith

lemma ultraVal (u : Ultrafilter ℕ) (f : ℕ → ℝ) (C : ℝ)
    (hf : ∀ n, f n ∈ Icc 0 C) : ∃ r, Tendsto f u (nhds r) := by
  have hm : Icc 0 C ∈ (u.map f : Filter ℝ) := by
    change f ⁻¹' Icc 0 C ∈ (u : Filter ℕ)
    exact Eventually.of_forall hf
  obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map f) hm
  exact ⟨r,hr⟩

lemma inf_event {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) {s : Set ℕ}
    (hs : s ∈ (u : Filter ℕ)) : s.Infinite := by
  intro hfin
  obtain ⟨N,hN⟩ := hfin.bddAbove
  have hS : ∀ᶠ n in (u : Filter ℕ), n ∈ s ∧ N+1 ≤ n := (show ∀ᶠ n in (u : Filter ℕ), n ∈ s from hs).and
    ((eventually_ge_atTop _).filter_mono hu)
  obtain ⟨n,hns,hn⟩ := hS.exists
  have := hN hns
  omega

lemma mkPosEval (p : Ultrafilter ℕ) (F : ℕ → A Ω →ₗ[ℝ] ℝ) {M : ℝ} (hF : ∀ n, Bnd (F n) M) :
    ∃ L : PosEval Ω M, ∀ u, Pos u → Tendsto (fun n => Var (F n) u) p (nhds (L.app u)) := by
  classical
  have ex (u : A Ω) (hu : Pos u) : ∃ r, Tendsto (fun n => Var (F n) u) p (nhds r) := by
    obtain ⟨_,C,hC⟩ := u.property
    apply ultraVal p _ (M * max C 0)
    intro n
    exact ⟨var_nonneg _ (hF n) hu, var_bound _ (hF n) hu (le_max_right _ _) fun a =>
      (le_abs_self _).trans ((hC a).trans (le_max_left _ _))⟩
  let v (u : A Ω) : ℝ := if h : Pos u then (ex u h).choose else 0
  have hv (u : A Ω) (hu : Pos u) : Tendsto (fun n => Var (F n) u) p (nhds (v u)) := by
    simpa only [v,dif_pos hu] using (ex u hu).choose_spec
  refine ⟨⟨v,?_,?_,?_,?_⟩,hv⟩
  · intro u w hu h
    have hw : Pos w := fun a => (hu a).trans (h a)
    exact le_of_tendsto_of_tendsto (hv u hu) (hv w hw) (Eventually.of_forall fun n => var_mono _ (hF n) hu h)
  · intro u w hu hw
    apply tendsto_nhds_unique (hv (u+w) (pos_add hu hw))
    simpa only [var_add _ (hF _) hu hw] using (hv u hu).add (hv w hw)
  · intro u r hu hr
    apply tendsto_nhds_unique (hv (r • u) (pos_smul hu hr.le))
    have he : (fun n => Var (F n) (r • u)) = fun n => r * Var (F n) u := funext fun n => var_smul _ (hF n) hu hr
    rw [he]
    exact tendsto_const_nhds.mul (hv u hu)
  · intro u c hu hc h
    exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (hv u hu) (Eventually.of_forall fun n => var_nonneg _ (hF n) hu),
      le_of_tendsto_of_tendsto (hv u hu) tendsto_const_nhds (Eventually.of_forall fun n => var_bound _ (hF n) hu hc h)⟩

lemma large_on_small {M C d : ℝ} (hM : 0 < M) (hC : 0 < C) (hd : 0 < d)
    (F : ℕ → A Ω →ₗ[ℝ] ℝ) (hF : ∀ n, Bnd (F n) M) (L : PosEval Ω M)
    (h0 : ∀ x, Tendsto (fun n => F n x) atTop (nhds 0))
    (hK : ∀ N : ℕ, ∃ x : A Ω, (∀ a, ‖x.val a‖ ≤ C) ∧ ∀ i ≤ N, d ≤ F i x)
    {I : Set ℕ} (hI : I.Infinite) {b : ℝ} (hb : 0 < b) :
    ∃ n ∈ I, ∃ T : Set Ω, ∃ hm : MeasurableSet T,
      L.app (ind T hm) < b ∧ 4 * (d/(32*C)) < Var (F n) (ind T hm) := by
  classical
  let t := d/(4*M)
  have ht : 0 < t := div_pos hd (by positivity)
  obtain ⟨n,hn,w,hw,hv,he⟩ := small_diffs L F hd h0 hK hI (show 0 < t^2*b by positivity)
  let T : Set Ω := {a | t < ‖w.val a‖}
  have hm : MeasurableSet T := measurableSet_lt measurable_const w.property.1.norm
  let q := ind T hm
  have hq := ind_pos hm
  refine ⟨n,hn,T,hm,?_,?_⟩
  · have hh : L.app ((t^2) • q) ≤ L.app (w^2) := by
      apply L.mono (pos_smul hq (sq_nonneg _))
      intro a
      change t^2 * q.val a ≤ w.val a ^ 2
      by_cases ha : a ∈ T
      · have h : t < |w.val a| := by simpa [T,Real.norm_eq_abs] using ha
        have hs : t^2 ≤ w.val a ^ 2 := by nlinarith [sq_abs (w.val a)]
        simpa [q,ind,ha] using hs
      · simpa [q,ind,ha] using sq_nonneg (w.val a)
    rw [L.smul hq (by positivity : 0 < t^2)] at hh
    exact lt_of_mul_lt_mul_left (hh.trans_lt he) (sq_nonneg _)
  · by_contra! h
    have hpos : 0 < 2*C := by positivity
    have hcut : Dom (q*w) ((2*C) • q) := by
      intro a
      change ‖q.val a * w.val a‖ ≤ (2*C) * q.val a
      by_cases ha : a ∈ T
      · simpa [q,ind,ha] using hw a
      · simp [q,ind,ha]
    have hva := var_ge _ (hF n) hcut
    rw [var_smul _ (hF n) hq hpos] at hva
    have hca := hva.trans (mul_le_mul_of_nonneg_left h hpos.le)
    have hrest : ∀ a, ‖(w-q*w).val a‖ ≤ t := by
      intro a
      change ‖w.val a - q.val a * w.val a‖ ≤ t
      by_cases ha : a ∈ T
      · simpa [q,ind,ha] using ht.le
      · have hh : ‖w.val a‖ ≤ t := le_of_not_gt ha
        simpa [q,ind,ha] using hh
    have hcb := (le_abs_self _).trans (hF n (w-q*w) t ht.le hrest)
    rw [map_sub] at hcb
    have ea : (2*C) * (4 * (d/(32*C))) = d/4 := by
      field_simp [hC.ne'] <;> ring_nf <;> norm_num
    have eb : M*t = d/4 := by
      dsimp [t]
      field_simp [hM.ne'] <;> ring_nf
    rw [ea] at hca
    rw [eb] at hcb
    linarith

lemma disjoint_test (F : ℕ → A Ω →ₗ[ℝ] ℝ) {M ε : ℝ} (hF : ∀ n, Bnd (F n) M) (hε : 0 < ε)
    (h0 : ∀ x, Tendsto (fun n => F n x) atTop (nhds 0)) (r : ℕ → ℕ) (hr : StrictMono r)
    (D : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (D i)) (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (y : ℕ → A Ω) (hy : ∀ i, Dom (y i) (ind (D i) (hm i))) (hb : ∀ i, 3*ε ≤ F (r i) (y i)) : False := by
  classical
  obtain ⟨Y,hY,hsing,hadd⟩ := glue hm hd y hy
  let U (s : Set ℕ) := ⋃ i ∈ s, D i
  have hU (s : Set ℕ) : MeasurableSet (U s) := MeasurableSet.biUnion s.to_countable fun i _ => hm i
  let p (n : ℕ) : Charge ℕ := {
    val := fun s => Var (F (r n)) (ind (U s) (hU s))
    nonneg := fun s => var_nonneg _ (hF _) (ind_pos (hU s))
    add := by
      intro s t hst
      have he : U (s ∪ t) = U s ∪ U t := by ext a; simp [U]; aesop
      have H : Disjoint (U s) (U t) := by
        rw [Set.disjoint_left]
        intro a ha hb
        simp only [U, mem_iUnion] at ha hb
        obtain ⟨i,hi,hai⟩ := ha
        obtain ⟨j,hj,haj⟩ := hb
        have hne : i ≠ j := fun h => Set.disjoint_left.mp hst (h ▸ hi) hj
        exact Set.disjoint_left.mp (hd hne) hai haj
      have hEq : ind (U (s ∪ t)) (hU _) = ind (U s) (hU s) + ind (U t) (hU t) := by
        have hA := ind_union (hU s) (hU t) H
        have hB : ind (U (s ∪ t)) (hU _) = ind (U s ∪ U t) ((hU s).union (hU t)) := by
          apply Subtype.ext
          simp only [ind,he]
        exact hB.trans hA
      rw [hEq,var_add _ (hF _) (ind_pos (hU s)) (ind_pos (hU t))] }
  exact phillips_diag p (fun n s => F (r n) (Y s)) ε hε
    (fun n s => var_abs _ (hF _) (hY s))
    (fun n s t hst => by rw [hadd s t hst,map_add])
    (fun s => (h0 (Y s)).comp hr.tendsto_atTop)
    (fun n => by rw [hsing]; exact hb n)

set_option maxHeartbeats 1600000 in
lemma no_witnesses {M C d : ℝ} (hM : 0 < M) (hC : 0 < C) (hd : 0 < d)
    (F : ℕ → A Ω →ₗ[ℝ] ℝ) (hF : ∀ n, Bnd (F n) M)
    (h0 : ∀ x, Tendsto (fun n => F n x) atTop (nhds 0))
    (hK : ∀ N : ℕ, ∃ x : A Ω, (∀ a, ‖x.val a‖ ≤ C) ∧ ∀ i ≤ N, d ≤ F i x) : False := by
  classical
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨L,hL⟩ := mkPosEval p F hF
  let e := d/(32*C)
  have he : 0 < e := div_pos hd (by positivity)
  let P := {t : {s : Set Ω // MeasurableSet s} × ℕ // L.app (ind t.1.val t.1.property) < e}
  have hstart : L.app (ind (∅ : Set Ω) MeasurableSet.empty) < e := by
    have hh := L.bnd (ind_pos (MeasurableSet.empty : MeasurableSet (∅ : Set Ω))) (le_refl (0 : ℝ)) (fun a => by simp [ind])
    linarith [hh.2]
  have step (t : P) : ∃ t' : P, ∃ n : ℕ, ∃ D : Set Ω, ∃ hm : MeasurableSet D, ∃ y : A Ω,
      Dom y (ind D hm) ∧ 3*e ≤ F n y ∧ t.val.2 ≤ n ∧ t'.val.2 = n+1 ∧
      t.val.1.val ⊆ t'.val.1.val ∧ D ⊆ t'.val.1.val ∧ Disjoint D t.val.1.val := by
    let S := t.val.1.val
    have hS : MeasurableSet S := t.val.1.property
    let q := ind S hS
    have hq : L.app q < e := t.property
    let I := {n : ℕ | Var (F n) q < e ∧ t.val.2 ≤ n}
    have hI : I ∈ (p : Filter ℕ) := ((hL q (ind_pos hS)).eventually_lt_const hq).and
      ((eventually_ge_atTop t.val.2).filter_mono hp)
    obtain ⟨n,hn,T,hT,htsmall,htbig⟩ := large_on_small hM hC hd F hF L h0 hK (inf_event hp hI) (sub_pos.mpr hq)
    have hnext : L.app (ind (S ∪ T) (hS.union hT)) < e := by
      have HH : L.app (ind (S ∪ T) (hS.union hT)) ≤ L.app (q + ind T hT) := by
        apply L.mono (ind_pos _)
        intro a
        change (ind (S ∪ T) (hS.union hT)).val a ≤ q.val a + (ind T hT).val a
        by_cases hs : a ∈ S <;> by_cases ht : a ∈ T <;> simp [q,ind,hs,ht]
      rw [L.add (ind_pos hS) (ind_pos hT)] at HH
      linarith
    let D := T \ S
    have hD := hT.diff hS
    have hbig : 3*e < Var (F n) (ind D hD) := by
      have HH : Var (F n) (ind T hT) ≤ Var (F n) (q + ind D hD) := by
        apply var_mono _ (hF n) (ind_pos hT)
        intro a
        change (ind T hT).val a ≤ q.val a + (ind D hD).val a
        by_cases hs : a ∈ S <;> by_cases ht : a ∈ T <;> simp [q,D,ind,hs,ht]
      rw [var_add _ (hF _) (ind_pos hS) (ind_pos hD)] at HH
      have hn' : Var (F n) q < e := hn.1
      change 4*e < Var (F n) (ind T hT) at htbig
      linarith
    obtain ⟨_, ⟨y,hy,rfl⟩, hyl⟩ := exists_lt_of_lt_csSup
      (show ((F n) '' {z | Dom z (ind D hD)}).Nonempty from ⟨_,0,dom_zero _ (ind_pos hD),rfl⟩) hbig
    exact ⟨⟨(⟨S ∪ T,hS.union hT⟩,n+1),hnext⟩, n,D,hD,y,hy,hyl.le,hn.2,rfl,
      subset_union_left, sdiff_subset.trans subset_union_right, disjoint_sdiff_left⟩
  choose next n D hm y hy hb hn hcut hs hsub hdis using step
  let t (k : ℕ) : P := Nat.rec ⟨(⟨∅,MeasurableSet.empty⟩,0),hstart⟩ (fun _ t => next t) k
  have ht (k : ℕ) : t (k+1) = next (t k) := rfl
  let r (k : ℕ) := n (t k)
  have hr : StrictMono r := strictMono_nat_of_lt_succ fun k => by
    have hh := hn (t (k+1))
    rw [ht k,hcut] at hh
    exact hh
  have hmono : Monotone (fun k => (t k).val.1.val) :=
    monotone_nat_of_le_succ fun k => by rw [ht]; exact hs (t k)
  have H : Pairwise fun i j => Disjoint (D (t i)) (D (t j)) := by
    have hh {i j : ℕ} (hij : i < j) : Disjoint (D (t i)) (D (t j)) := by
      apply (hdis (t j)).symm.mono_left
      have h := hsub (t i)
      rw [← ht] at h
      exact h.trans (hmono (Nat.succ_le_of_lt hij))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hh h
    · exact (hh h).symm
  exact disjoint_test F hF he h0 r hr (fun k => D (t k)) (fun k => hm (t k)) H
    (fun k => y (t k)) (fun k => hy (t k)) (fun k => hb (t k))

lemma uniform_limit_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → StrongDual ℝ E) (h : ∀ x : E, Tendsto (fun n => f n x) atTop (nhds 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, ‖f i‖ ≤ M := by
  have hb : ∀ x : E, ∃ C : ℝ, ∀ n, ‖f n x‖ ≤ C := by
    intro x
    have he := (h x).norm.eventually_lt_const (show ‖(0 : ℝ)‖ < 1 by norm_num)
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖f n x‖) := ⟨1, he.mono fun _ hn => hn.le⟩
    obtain ⟨C,hC⟩ := hb.bddAbove_range
    exact ⟨C,fun n => hC (mem_range_self n)⟩
  obtain ⟨M,hM⟩ := banach_steinhaus hb
  exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun i => (hM i).trans (le_max_left _ _)⟩

lemma failure_pos {v : ℕ → ℝ} (h : ¬ Tendsto v atTop (nhds 0)) :
    ∃ (r : ℕ → ℕ) (s : ℝ) (e : ℝ), StrictMono r ∧ 0 < e ∧ ∀ n, e ≤ s * v (r n) := by
  classical
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨e,he,H⟩ := h
  have H' (N : ℕ) : ∃ n ≥ N, e ≤ |v n| := by simpa [Real.dist_eq] using H N
  let P := {n : ℕ | e ≤ v n}
  let Q := {n : ℕ | e ≤ -v n}
  have inf : (P ∪ Q).Infinite := by
    by_contra! hfin
    obtain ⟨N,hN⟩ := hfin.bddAbove
    obtain ⟨n,hn,hv⟩ := H' (N+1)
    have hm : n ∈ P ∪ Q := by
      change e ≤ v n ∨ e ≤ -v n
      rwa [abs_eq_max_neg, le_max_iff] at hv
    have := hN hm
    omega
  have select {S : Set ℕ} (hi : S.Infinite) : ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ n, r n ∈ S := by
    let : Infinite S := Set.infinite_coe_iff.mpr hi
    let j := Nat.Subtype.orderIsoOfNat S
    exact ⟨fun n => (j n).val, fun _ _ h => j.strictMono h, fun n => (j n).property⟩
  by_cases hP : P.Infinite
  · obtain ⟨r,hr,h⟩ := select hP
    exact ⟨r,1,e,hr,he,fun n => by simpa [P] using h n⟩
  · have hQ : Q.Infinite := by
      by_contra! hQ
      exact inf ((not_infinite.mp hP).union hQ)
    obtain ⟨r,hr,h⟩ := select hQ
    exact ⟨r,-1,e,hr,he,fun n => by simpa [Q] using h n⟩

lemma weak_null (μ : Measure Ω) (f : ℕ → StrongDual ℝ (B μ))
    (h : ∀ x : B μ, Tendsto (fun n => f n x) atTop (nhds 0)) (Φ : StrongDual ℝ (StrongDual ℝ (B μ))) :
    Tendsto (fun n => Φ (f n)) atTop (nhds 0) := by
  by_contra hn
  obtain ⟨r,s,e,hr,he,hR⟩ := failure_pos hn
  let g (n : ℕ) := f (r n)
  let Ψ := s • Φ
  have hg (x : B μ) : Tendsto (fun n => g n x) atTop (nhds 0) := (h x).comp hr.tendsto_atTop
  have hΨ (n : ℕ) : e ≤ Ψ (g n) := hR n
  obtain ⟨M,hM,hgM⟩ := uniform_limit_norm g hg
  let F (n : ℕ) : A Ω →ₗ[ℝ] ℝ := (g n).toLinearMap.comp (pack μ)
  have hF (n : ℕ) : Bnd (F n) M := by
    intro y C hC hy
    change ‖g n (pack μ y)‖ ≤ M*C
    exact ((g n).le_opNorm _).trans (mul_le_mul (hgM n) (pack_bound y hC hy) (norm_nonneg _) hM.le)
  let C := ‖Ψ‖+1
  have hC : 0 < C := by dsimp [C]; linarith [ContinuousLinearMap.opNorm_nonneg Ψ]
  apply no_witnesses hM hC (show 0 < e/2 by linarith) F hF (fun x => hg (pack μ x))
  intro N
  obtain ⟨x,hx,ha⟩ := finite_approx (fun i : Fin (N+1) => g i.val) Ψ (e/2) (by linarith)
  obtain ⟨u,hu,hu'⟩ := lift_ball x hx
  refine ⟨u,hu,fun i hi => ?_⟩
  have hh := (abs_lt.mp (ha ⟨i, Nat.lt_succ_of_le hi⟩)).1
  change e/2 ≤ g i (pack μ u)
  rw [hu']
  linarith [hΨ i]

end OMA.GAux

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_161475.main := by
  intro Ω m μ f g h Φ
  let F n := f n - g
  have hF x : Tendsto (fun n => F n x) atTop (nhds 0) := by
    simpa [F] using (h x).sub (tendsto_const_nhds (x := g x))
  have hw := OMA.GAux.weak_null μ F hF Φ
  simpa [F] using hw.add (tendsto_const_nhds (x := Φ g))
