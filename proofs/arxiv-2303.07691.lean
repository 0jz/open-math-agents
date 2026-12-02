import OMAStatements.S_arxiv_2303_07691
import Mathlib.Topology.Sion

open Set Filter Topology
open scoped BigOperators
namespace OMA.EnvelopeAux

lemma candidate {E W : Type*} (P : W → E → ℕ → Prop) {D : Set E} (T : Finset W) {I : Set ℕ}
    (hI : ∃ᶠ n in atTop, n ∈ I)
    (h : ∀ F : Finset E, (↑F : Set E) ⊆ D → ∀ᶠ n in atTop, ∃ w ∈ T, ∀ x ∈ F, P w x n) :
    ∃ J ⊆ I, (∃ᶠ n in atTop, n ∈ J) ∧ ∃ w ∈ T, ∀ x ∈ D, ∀ᶠ n in atTop, n ∈ J → P w x n := by
  classical
  by_contra! hn
  have hex : ∀ (T' : Finset W), T' ⊆ T → ∀ J ⊆ I, (∃ᶠ n in atTop, n ∈ J) →
      ∃ F : Finset E, (↑F : Set E) ⊆ D ∧ ∃ K ⊆ J, (∃ᶠ n in atTop, n ∈ K) ∧
        ∀ w ∈ T', ∃ x ∈ F, ∀ n ∈ K, ¬ P w x n := by
    intro T'
    induction T' using Finset.induction_on with
    | empty =>
      intro _ J hJ hj
      exact ⟨∅, by simp, J, Subset.rfl, hj, by simp⟩
    | @insert w U hw ih =>
      intro hsub J hJ hj
      have hwt : w ∈ T := hsub (Finset.mem_insert_self _ _)
      obtain ⟨F, hF, K, hKJ, hk, hgood⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)) J hJ hj
      obtain ⟨x, hx, hbad⟩ := hn K (hKJ.trans hJ) hk w hwt
      let K' := {n ∈ K | ¬ P w x n}
      have hk' : ∃ᶠ n in atTop, n ∈ K' := by
        apply hbad.mono
        intro n hn
        simpa [K'] using hn
      refine ⟨insert x F, ?_, K', fun _ hm => hKJ hm.1, hk', ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hx
        · exact hF hy
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ⟨x, Finset.mem_insert_self _ _, fun _ hm => hm.2⟩
        · obtain ⟨y, hy, hy'⟩ := hgood v hv
          exact ⟨y, Finset.mem_insert_of_mem hy, fun n hm => hy' n hm.1⟩
  obtain ⟨F,hF,K,_,hk,hbad⟩ := hex T (fun _ hb => hb) I Subset.rfl hI
  obtain ⟨n, hn, w, hw, hgood⟩ := (hk.and_eventually (h F hF)).exists
  obtain ⟨x, hx, hb⟩ := hbad w hw
  exact hb n hn (hgood x hx)

lemma diagonal {E W : Type*} [MetricSpace W] [CompactSpace W]
    (P : W → E → ℕ → ℝ) (B : E → ℝ) (hB : ∀ x, 0 ≤ B x)
    (hP : ∀ w v x n, |P w x n - P v x n| ≤ B x * dist w v)
    (D : ℕ → Set E) (hD : Monotone D) {r s : ℝ} (hrs : s < r)
    (step : ∀ m (I : Set ℕ), (∃ᶠ n in atTop, n ∈ I) →
      ∃ J ⊆ I, (∃ᶠ n in atTop, n ∈ J) ∧ ∃ w : W, ∀ x ∈ D m,
        ∀ᶠ n in atTop, n ∈ J → r ≤ P w x n) :
    ∃ w : W, ∃ g : ℕ → ℕ, ∀ x ∈ ⋃ m, D m, ∀ᶠ n in atTop, s ≤ P w x (g n) := by
  classical
  have initial : ∃ (I : Set ℕ) (w : W), (∃ᶠ n in atTop, n ∈ I) ∧
      ∀ x ∈ D 0, ∀ᶠ n in atTop, n ∈ I → r ≤ P w x n := by
    obtain ⟨J,_,hj,w,hw⟩ := step 0 univ ((Eventually.of_forall fun _ => mem_univ _).frequently)
    exact ⟨J,w,hj,hw⟩
  let Q (m : ℕ) := {p : Set ℕ × W // (∃ᶠ n in atTop, n ∈ p.1) ∧
    ∀ x ∈ D m, ∀ᶠ n in atTop, n ∈ p.1 → r ≤ P p.2 x n}
  let first : Q 0 := ⟨(initial.choose,initial.choose_spec.choose),initial.choose_spec.choose_spec⟩
  have nxt (m : ℕ) (p : Q m) : ∃ q : Q (m+1), q.val.1 ⊆ p.val.1 := by
    obtain ⟨J,hJ,hj,w,hw⟩ := step (m+1) p.val.1 p.prop.1
    exact ⟨⟨(J,w),hj,hw⟩,hJ⟩
  let seq : (m : ℕ) → Q m := Nat.rec first (fun m p => (nxt m p).choose)
  have ha : Antitone (fun m => (seq m).val.1) := antitone_nat_of_succ_le (fun m => (nxt m (seq m)).choose_spec)
  have hg (m : ℕ) : ∃ n, n ∈ (seq m).val.1 ∧ m ≤ n :=
    ((seq m).prop.1.and_eventually (eventually_ge_atTop m)).exists
  let g (m : ℕ) := (hg m).choose
  obtain ⟨w,_,φ,hφ,hlim⟩ := isSeqCompact_univ (x := fun m => (seq m).val.2) (fun _ => mem_univ _)
  refine ⟨w,g,?_⟩
  intro x hx
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  have hp : 0 < B x + 1 := by linarith [hB x]
  have hh := hlim.eventually (Metric.ball_mem_nhds w (div_pos (sub_pos.mpr hrs) hp))
  obtain ⟨j,hj,hjm⟩ := (hh.and (hφ.tendsto_atTop.eventually (eventually_ge_atTop m))).exists
  have hj' : dist (seq (φ j)).val.2 w < (r-s)/(B x+1) := Metric.mem_ball.mp hj
  have hdiff : B x * dist (seq (φ j)).val.2 w < r - s := by
    rw [lt_div_iff₀ hp] at hj'
    nlinarith [dist_nonneg (x := (seq (φ j)).val.2) (y := w)]
  have hev := (seq (φ j)).prop.2 x (hD hjm hm)
  have hgt : Tendsto g atTop atTop := tendsto_atTop_atTop.mpr (fun n => ⟨n, fun m hnm => hnm.trans (hg m).choose_spec.2⟩)
  filter_upwards [hgt.eventually hev, eventually_ge_atTop (φ j)] with n hn hnj
  have hgood := hn (ha hnj (hg n).choose_spec.1)
  have hbound := hP (seq (φ j)).val.2 w x (g n)
  linarith [le_abs_self (P (seq (φ j)).val.2 x (g n) - P w x (g n))]

lemma compact_net {V : Type*} [PseudoMetricSpace V] {K : Set V} (hK : IsCompact K)
    {d : ℝ} (hd : 0 < d) : ∃ T : Finset V, (↑T : Set V) ⊆ K ∧
      ∀ x ∈ K, ∃ y ∈ T, dist x y < d := by
  classical
  obtain ⟨T,hT,hU⟩ := hK.elim_nhds_subcover (fun y => Metric.ball y d) (fun x _ => Metric.ball_mem_nhds x hd)
  exact ⟨T, fun _ hx => hT _ hx, fun x hx => by simpa [Metric.mem_ball] using hU hx⟩

section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

noncomputable def blend (L : ι → StrongDual ℝ E) (w : ι → ℝ) : StrongDual ℝ E := ∑ i, w i • L i

@[simp] lemma blend_apply (L : ι → StrongDual ℝ E) (w : ι → ℝ) (x : E) :
    blend L w x = ∑ i, w i * L i x := by simp [blend]

lemma blend_unit (L : ι → StrongDual ℝ E) (hL : ∀ i, ‖L i‖ ≤ 1)
    {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι) : ‖blend L w‖ ≤ 1 := by
  rw [blend]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i := Finset.sum_le_sum (fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw.1 i)]
      simpa using mul_le_mul_of_nonneg_left (hL i) (hw.1 i))
    _ = _ := hw.2

lemma blend_bound (L : ι → StrongDual ℝ E) (hL : ∀ i, ‖L i‖ ≤ 1)
    (w v : ι → ℝ) (x : E) :
    |blend L w x - blend L v x| ≤ ((Fintype.card ι : ℝ) * ‖x‖) * dist w v := by
  have he : blend L w - blend L v = blend L (w-v) := by
    ext x
    simp only [sub_apply, blend_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hnorm : ‖blend L (w-v)‖ ≤ (Fintype.card ι : ℝ) * ‖w - v‖ := by
    rw [blend]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i : ι, ‖w-v‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (hL i) (norm_nonneg _)).trans (by
          rw [mul_one]
          exact norm_le_pi_norm (w-v) i)
      _ = _ := by simp [nsmul_eq_mul]
  have hop := (blend L w - blend L v).le_opNorm x
  rw [Real.norm_eq_abs, sub_apply, he] at hop
  calc
    _ ≤ ((Fintype.card ι : ℝ) * ‖w-v‖) * ‖x‖ := hop.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    _ = _ := by rw [dist_eq_norm]; ring

lemma local_margin (L : ι → ℕ → StrongDual ℝ E) (hL : ∀ i n, ‖L i n‖ ≤ 1)
    {C : Set E} {r s : ℝ} (hs : s < r)
    (h : ∀ x ∈ C, ∀ᶠ n in atTop, ∃ i, r ≤ L i n x)
    {K : Set E} (hK : IsCompact K) (hKC : K ⊆ C) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ∃ i, s < L i n x := by
  obtain ⟨t, htK, ht⟩ := compact_net hK (sub_pos.mpr hs)
  have hev : ∀ᶠ n in atTop, ∀ y ∈ t, ∃ i, r ≤ L i n y :=
    (Filter.eventually_all_finset t).2 (fun y hy => h y (hKC (htK hy)))
  filter_upwards [hev] with n hn x hx
  obtain ⟨y,hyt,hxy⟩ := ht x hx
  obtain ⟨i, hi⟩ := hn y hyt
  refine ⟨i, ?_⟩
  have hb := (L i n).le_opNorm (x - y)
  have hp : ‖L i n‖ * ‖x - y‖ ≤ ‖x - y‖ := by
    simpa using mul_le_mul_of_nonneg_right (hL i n) (norm_nonneg (x-y))
  rw [dist_eq_norm] at hxy
  rw [map_sub, Real.norm_eq_abs] at hb
  linarith [neg_abs_le (L i n x - L i n y)]

lemma pointwise_blend [Nonempty ι] (L : ι → StrongDual ℝ E) {K : Set E}
    (hK : IsCompact K) (hK' : Convex ℝ K) {s : ℝ}
    (h : ∀ x ∈ K, ∃ i, s < L i x) :
    ∃ w ∈ stdSimplex ℝ ι, ∀ x ∈ K, s < blend L w x := by
  classical
  by_cases hn : K.Nonempty
  · refine Sion.exists_lt_iInf_of_lt_iInf_of_finite (f := fun x w => blend L w x)
      hn hK (fun w _ => (blend L w).continuous.continuousOn.lowerSemicontinuousOn)
      (fun w _ => ?_) (convex_stdSimplex ℝ ι) (fun x _ => ?_) (fun x _ => ?_) hK'
      (finite_range (fun i : ι => Pi.single i (1 : ℝ))) (by rintro _ ⟨i, rfl⟩; exact single_mem_stdSimplex ℝ i) ?_
    · exact ((blend L w).toLinearMap.convexOn hK').quasiconvexOn
    · have hc : Continuous (fun w : ι → ℝ => blend L w x) := by
        simp only [blend_apply]
        fun_prop
      exact hc.continuousOn.upperSemicontinuousOn
    · let f : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, (L i x) • LinearMap.proj i
      have hf : (f : (ι → ℝ) → ℝ) = fun w => blend L w x := by
        funext w
        simp [f, LinearMap.sum_apply, mul_comm]
      rw [← hf]
      exact (f.concaveOn (convex_stdSimplex ℝ ι)).quasiconcaveOn
    · intro x hx
      obtain ⟨i, hi⟩ := h x hx
      refine ⟨Pi.single i 1, mem_range_self i, ?_⟩
      rw [blend_apply, Finset.sum_eq_single i]
      · simpa using hi
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, fun x hx => (hn ⟨x,hx⟩).elim⟩

set_option maxHeartbeats 1000000 in
lemma mix_step [Nonempty ι] {C : Set E} (hC : Convex ℝ C) {r : ℝ} (hr : 0 < r)
    (L : ι → ℕ → StrongDual ℝ E) (hL : ∀ i n, ‖L i n‖ ≤ 1)
    (h : ∀ x ∈ C, ∀ᶠ n in atTop, ∃ i, r ≤ L i n x)
    (m : ℕ) (I : Set ℕ) (hI : ∃ᶠ n in atTop, n ∈ I) :
    ∃ J ⊆ I, (∃ᶠ n in atTop, n ∈ J) ∧ ∃ w : stdSimplex ℝ ι,
      ∀ x ∈ C ∩ Metric.closedBall (0:E) m,
        ∀ᶠ n in atTop, n ∈ J → r/4 ≤ blend (fun i => L i n) (w : ι → ℝ) x := by
  classical
  let D := C ∩ Metric.closedBall (0:E) m
  let B : ℝ := (Fintype.card ι : ℝ) * m
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨T,hT,hcover⟩ := compact_net (isCompact_stdSimplex ℝ ι) (d := (r/4)/(B+1)) (by positivity)
  let P (w : ι → ℝ) (x : E) (n : ℕ) := r/4 ≤ blend (fun i => L i n) w x
  have hfin (F : Finset E) (hF : (↑F : Set E) ⊆ D) :
      ∀ᶠ n in atTop, ∃ w ∈ T, ∀ x ∈ F, P w x n := by
    let K := convexHull ℝ (↑F : Set E)
    have hk : IsCompact K := F.finite_toSet.isCompact_convexHull ℝ
    have hkv : Convex ℝ K := convex_convexHull ℝ _
    have hkc : K ⊆ D := convexHull_min hF (hC.inter (convex_closedBall _ _))
    filter_upwards [local_margin L hL (show r/2 < r by linarith) h hk (hkc.trans inter_subset_left)] with n hn
    obtain ⟨w,hw,hwx⟩ := pointwise_blend (fun i => L i n) hk hkv hn
    obtain ⟨v,hv,hd⟩ := hcover w hw
    refine ⟨v,hv,?_⟩
    intro x hx
    have hxK : x ∈ K := subset_convexHull ℝ _ hx
    have hnx : ‖x‖ ≤ m := by simpa [Metric.mem_closedBall, dist_zero_right] using (hkc hxK).2
    have hab := blend_bound (fun i => L i n) (fun i => hL i n) w v x
    have hcoef : (Fintype.card ι : ℝ) * ‖x‖ ≤ B := mul_le_mul_of_nonneg_left hnx (by positivity)
    have hdist : B * dist w v < r/4 := by
      rw [lt_div_iff₀ (by positivity : 0 < B+1)] at hd
      nlinarith [dist_nonneg (x := w) (y := v)]
    have hmul := mul_le_mul_of_nonneg_right hcoef (dist_nonneg (x := w) (y := v))
    have hneg := le_abs_self (blend (fun i => L i n) w x - blend (fun i => L i n) v x)
    dsimp [P]
    linarith [hwx x hxK]
  obtain ⟨J,hJ,hJi,w,hw,hwx⟩ := candidate P T hI hfin
  exact ⟨J,hJ,hJi,⟨w,hT hw⟩,hwx⟩

set_option maxHeartbeats 2000000 in
lemma mix [Nonempty ι] {C : Set E} (hC : Convex ℝ C) {r : ℝ} (hr : 0 < r)
    (L : ι → ℕ → StrongDual ℝ E) (hL : ∀ i n, ‖L i n‖ ≤ 1)
    (h : ∀ x ∈ C, ∀ᶠ n in atTop, ∃ i, r ≤ L i n x) :
    ∃ w ∈ stdSimplex ℝ ι, ∃ g : ℕ → ℕ, ∀ x ∈ C, ∀ᶠ n in atTop, r/8 ≤ blend (fun i => L i (g n)) w x := by
  classical
  let D m := C ∩ Metric.closedBall (0:E) (m:ℕ)
  have hD : Monotone D := fun a b hab => inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (by exact_mod_cast hab))
  letI sc : CompactSpace (stdSimplex ℝ ι) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ ι)
  let P : stdSimplex ℝ ι → E → ℕ → ℝ := fun w x n => blend (fun i => L i n) w.val x
  let B : E → ℝ := fun x => (Fintype.card ι : ℝ) * ‖x‖
  have hB (x : E) : 0 ≤ B x := by dsimp [B]; positivity
  have hP (w v : stdSimplex ℝ ι) (x : E) (n : ℕ) : |P w x n - P v x n| ≤ B x * dist w v := by
    change |blend (fun i => L i n) w.val x - blend (fun i => L i n) v.val x| ≤ ((Fintype.card ι : ℝ) * ‖x‖) * dist w.val v.val
    exact blend_bound _ (fun i => hL i n) w.val v.val x
  have ht : r/8 < r/4 := by linarith
  obtain ⟨w,g,hw⟩ := diagonal (W := ↑(stdSimplex ℝ ι)) P B hB hP D hD ht (mix_step hC hr L hL h)
  refine ⟨w.val,w.prop,g,?_⟩
  intro x hx
  obtain ⟨m,hm⟩ := exists_nat_ge ‖x‖
  have hmem : x ∈ ⋃ m, D m := mem_iUnion.mpr ⟨m,hx,by simpa [Metric.mem_closedBall, dist_zero_right] using hm⟩
  exact hw x hmem
end

lemma compact_convex_union {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {A B : Set E} (ha : IsCompact A) (hb : IsCompact B)
    (hA : Convex ℝ A) (hB : Convex ℝ B) : IsCompact (convexHull ℝ (A ∪ B)) := by
  by_cases hA' : A.Nonempty
  · by_cases hB' : B.Nonempty
    · rw [convexHull_union hA' hB', hA.convexHull_eq, hB.convexHull_eq]
      have he : convexJoin ℝ A B = (fun p : ℝ × (E × E) => p.1 • p.2.1 + (1-p.1) • p.2.2) '' (Icc (0:ℝ) 1 ×ˢ (A ×ˢ B)) := by
        ext x
        constructor
        · intro hx
          obtain ⟨a, ha, b, hb, u,v,hu,hv,hs,he⟩ := mem_convexJoin.mp hx
          refine ⟨(u,a,b),⟨⟨hu, by linarith⟩,ha,hb⟩,?_⟩
          change u • a + (1-u) • b = x
          rwa [show 1-u=v by linarith]
        · rintro ⟨⟨u,a,b⟩,⟨hu,ha,hb⟩,rfl⟩
          exact mem_convexJoin.mpr ⟨a,ha,b,hb,u,1-u,hu.1,sub_nonneg.mpr hu.2,by ring,rfl⟩
      rw [he]
      exact (isCompact_Icc.prod (ha.prod hb)).image (by fun_prop)
    · rw [Set.not_nonempty_iff_eq_empty.mp hB', union_empty, hA.convexHull_eq]
      exact ha
  · rw [Set.not_nonempty_iff_eq_empty.mp hA', empty_union, hB.convexHull_eq]
    exact hb

lemma compact_finite_hull {W ι : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [ContinuousAdd W] [ContinuousSMul ℝ W] (K : ι → Set W) (T : Finset ι)
    (hc : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i)) :
    IsCompact (convexHull ℝ (⋃ i ∈ T, K i)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.set_biUnion_insert, ← convexHull_convexHull_union_right]
    exact compact_convex_union (hc i) ih (hv i) (convex_convexHull ℝ _)

section
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W] (e : E ≃ₗ[ℝ] W)

abbrev Pos := {n : ℕ // 0 < n}

noncomputable def Env (A : Set E) : Set E :=
  ⋂ C : {C : Pos → Set E // (⋃ n, C n) = A},
    closure (convexHull ℝ (⋃ n, e ⁻¹' closure (e '' convexHull ℝ (C.val n))))

def Sep (A : Set E) (η : E) : Prop :=
  ∃ δ > (0 : ℝ), ∃ L : ℕ → StrongDual ℝ E,
    (∀ n, ‖L n‖ ≤ 1) ∧ (∀ n, Continuous (fun y => L n (e.symm y))) ∧
    ∀ x ∈ A, ∀ᶠ n in atTop, δ ≤ L n (x-η)

lemma convex_cut (L : StrongDual ℝ E) (η : E) (δ : ℝ) : Convex ℝ {x | δ ≤ L (x-η)} := by
  intro x hx y hy a b ha hb hab
  change δ ≤ L (x-η) at hx
  change δ ≤ L (y-η) at hy
  change δ ≤ L (a • x + b • y - η)
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at *
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb, congrArg (fun t => t * (L η + δ)) hab]

def tail (L : ℕ → StrongDual ℝ E) (η : E) (δ : ℝ) (m : ℕ) : Set E :=
  ⋂ i, ⋂ (_ : m ≤ i), {x | δ ≤ L i (x-η)}

lemma tail_spec (L : ℕ → StrongDual ℝ E) (η : E) (δ : ℝ) (m : ℕ) (x : E) :
    x ∈ tail L η δ m ↔ ∀ i ≥ m, δ ≤ L i (x-η) := by simp [tail]

lemma envelope_tail {A : Set E} {η : E} {δ : ℝ} (L : ℕ → StrongDual ℝ E)
    (hL : ∀ n, Continuous (fun y => L n (e.symm y)))
    (hA : ∀ x ∈ A, ∀ᶠ n in atTop, δ ≤ L n (x-η)) : Env e A ⊆ closure (⋃ m, tail L η δ m) := by
  let C (n : Pos) := A ∩ tail L η δ n.val
  have hC : (⋃ n, C n) = A := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hi.1
    · intro hx
      obtain ⟨m,hm⟩ := eventually_atTop.mp (hA x hx)
      exact mem_iUnion.mpr ⟨⟨m+1, by omega⟩,hx,(tail_spec ..).mpr (fun i hi => hm i ((Nat.le_succ m).trans hi))⟩
  let T := ⋃ m, tail L η δ m
  have hv : ∀ m, Convex ℝ (tail L η δ m) := fun m => convex_iInter (fun i => convex_iInter (fun _ => convex_cut _ _ _))
  have hT : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    apply mem_iUnion.mpr
    refine ⟨max m n, hv _ ?_ ?_ ha hb hab⟩
    · exact (tail_spec ..).mpr (fun i hi => (tail_spec ..).mp hm i ((le_max_left m n).trans hi))
    · exact (tail_spec ..).mpr (fun i hi => (tail_spec ..).mp hn i ((le_max_right m n).trans hi))
  have hclosed (m : ℕ) : IsClosed (e.symm ⁻¹' tail L η δ m) := by
    simp only [tail, preimage_iInter]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    change IsClosed {y : W | δ ≤ L i (e.symm y - η)}
    have hc : Continuous (fun y : W => L i (e.symm y) - L i η) := (hL i).sub continuous_const
    simpa only [map_sub] using (isClosed_le (f := fun _ : W => δ) continuous_const hc)
  intro x hx
  apply closure_mono (convexHull_min ?_ hT) (mem_iInter.mp hx ⟨C,hC⟩)
  intro y hy
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  apply mem_iUnion.mpr
  refine ⟨n.val, ?_⟩
  have he : e '' convexHull ℝ (C n) ⊆ e.symm ⁻¹' tail L η δ n.val := by
    rintro _ ⟨z,hz,rfl⟩
    have ht : C n ⊆ tail L η δ n.val := inter_subset_right
    simpa using convexHull_min ht (hv n.val) hz
  have hh : e y ∈ e.symm ⁻¹' tail L η δ n.val := closure_minimal he (hclosed _) hn
  simpa using hh

lemma extend_sep {A : Set E} {η : E} (h : Sep e A η) : Sep e (Env e A) η := by
  obtain ⟨δ,hδ,L,hL,hw,hA⟩ := h
  refine ⟨δ/2, by positivity,L,hL,hw,?_⟩
  intro x hx
  have hxc := envelope_tail e L hw hA hx
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hxc (δ/2) (by positivity)
  obtain ⟨m,hm⟩ := mem_iUnion.mp hy
  filter_upwards [eventually_ge_atTop m] with n hn
  have h1 := (tail_spec ..).mp hm n hn
  have h2 := (L n).le_opNorm (y-x)
  have h3 : ‖L n‖ * ‖y-x‖ ≤ ‖y-x‖ := by simpa using mul_le_mul_of_nonneg_right (hL n) (norm_nonneg (y-x))
  have h4 : ‖y-x‖ < δ/2 := by
    change dist x y < δ/2 at hxy
    rwa [← dist_eq_norm, dist_comm]
  simp only [map_sub, Real.norm_eq_abs] at h1 h2 ⊢
  linarith [le_abs_self (L n y - L n x)]

lemma sep_excludes {A : Set E} {η : E} (h : Sep e A η) : η ∉ Env e A := by
  intro hm
  obtain ⟨δ,hδ,L,_,_,hA⟩ := extend_sep e h
  obtain ⟨n,hn⟩ := (hA η hm).exists
  simpa [not_le.mpr hδ] using hn

lemma hull_subset_env (A : Set E) : convexHull ℝ A ⊆ Env e A := by
  intro x hx
  apply mem_iInter.mpr
  intro C
  apply subset_closure
  refine convexHull_mono ?_ hx
  intro y hy
  rw [← C.prop] at hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨i,subset_closure ⟨y,subset_convexHull ℝ _ hi,rfl⟩⟩

section
variable [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]

lemma ball_sep (he : Continuous e) (hcompact : ∀ η r, IsCompact (e '' Metric.closedBall η r))
    {C : Set W} (hC : Convex ℝ C) (hclosed : IsClosed C)
    (η : E) {δ : ℝ} (hδ : 0 < δ) (hd : Disjoint (e '' Metric.closedBall η δ) C) :
    ∃ L : StrongDual ℝ E, ‖L‖ ≤ 1 ∧ Continuous (fun y => L (e.symm y)) ∧
      ∀ x ∈ C, δ ≤ L (e.symm x - η) := by
  by_cases hn : C.Nonempty
  · let K := e '' Metric.closedBall η δ
    have hK : Convex ℝ K := (convex_closedBall η δ).linear_image e.toLinearMap
    obtain ⟨f,a,b,ha,hab,hb⟩ := geometric_hahn_banach_compact_closed hK (hcompact η δ) hC hclosed hd
    let F : StrongDual ℝ E := f.comp ⟨e.toLinearMap,he⟩
    have hFη : F η < a := ha (e η) ⟨η,Metric.mem_closedBall_self hδ.le,rfl⟩
    have hbx (x : W) (hx : x ∈ C) : b < F (e.symm x) := by
      change b < f (e (e.symm x))
      simpa using hb x hx
    have hp (x : W) (hx : x ∈ C) : 0 < F (e.symm x) - F η := by linarith [hbx x hx]
    have hF : 0 < ‖F‖ := by
      obtain ⟨x,hx⟩ := hn
      by_contra! h
      have heq : F = 0 := norm_le_zero_iff.mp h
      simpa [heq] using hp x hx
    refine ⟨‖F‖⁻¹ • F, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hF), inv_mul_cancel₀ hF.ne']
    · have hf : Continuous (fun x => F (e.symm x)) := by
        change Continuous (fun x => f (e (e.symm x)))
        simpa using f.continuous
      exact continuous_const.mul hf
    · intro x hx
      have hbound : ‖F‖ ≤ (F (e.symm x) - F η) / δ := by
        apply F.opNorm_le_bound (div_nonneg (hp x hx).le hδ.le)
        intro z
        by_cases hz : z = 0
        · simp [hz]
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        let c := δ / ‖z‖
        have hc : 0 < c := div_pos hδ hzn
        have hu (v : E) (hv : ‖v‖ = ‖z‖) : c * F v < F (e.symm x) - F η := by
          have hm : η + c • v ∈ Metric.closedBall η δ := by
            change dist (η + c • v) η ≤ δ
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hv]
            simp [c, hzn.ne']
          have hle : F (η + c • v) < a := ha _ ⟨_,hm,rfl⟩
          rw [map_add, map_smul, smul_eq_mul] at hle
          linarith [hbx x hx]
        have hplus := hu z rfl
        have hminus := hu (-z) (norm_neg _)
        rw [map_neg] at hminus
        rw [Real.norm_eq_abs]
        have hh : c * |F z| ≤ F (e.symm x) - F η := by
          rcases abs_choice (F z) with h | h <;> rw [h]
          · exact hplus.le
          · linarith
        have hh' : δ * |F z| ≤ (F (e.symm x) - F η) * ‖z‖ :=
          (div_le_iff₀ hzn).mp (by simpa [c, div_mul_eq_mul_div] using hh)
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith
      change δ ≤ ‖F‖⁻¹ * F (e.symm x - η)
      rw [map_sub, inv_mul_eq_div, le_div_iff₀ hF]
      have := (le_div_iff₀ hδ).mp hbound
      linarith
  · exact ⟨0, by simp, by simpa using (continuous_const : Continuous fun _ : W => (0:ℝ)), fun x hx => (hn ⟨x,hx⟩).elim⟩

lemma excludes_sep [T2Space W] (he : Continuous e) (hcompact : ∀ η r, IsCompact (e '' Metric.closedBall η r))
    {A : Set E} {η : E} (h : η ∉ Env e A) : Sep e A η := by
  classical
  simp only [Env, mem_iInter, not_forall] at h
  obtain ⟨C,hC⟩ := h
  let V (i : Pos) := closure (e '' convexHull ℝ (C.val i))
  let H := convexHull ℝ (⋃ i, e ⁻¹' V i)
  have hh : η ∉ closure H := hC
  have hne : ¬ ∀ δ > (0:ℝ), ∃ x ∈ H, dist η x < δ := by
    simpa [Metric.mem_closure_iff, Metric.mem_ball] using hh
  push Not at hne
  obtain ⟨r,hr,hd⟩ := hne
  let δ := r/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let T (n : ℕ) := (Finset.range (n+1)).image (fun i => (⟨i+1,Nat.zero_lt_succ i⟩ : Pos))
  have hT (n : ℕ) (i : Pos) (hi : i.val ≤ n) : i ∈ T n := by
    have hip := i.prop
    apply Finset.mem_image.mpr
    refine ⟨i.val-1,Finset.mem_range.mpr (by omega),Subtype.ext ?_⟩
    change i.val - 1 + 1 = i.val
    omega
  let K (n : ℕ) (i : Pos) := V i ∩ e '' Metric.closedBall 0 n
  have hV (i : Pos) : Convex ℝ (V i) := ((convex_convexHull ℝ _).linear_image e.toLinearMap).closure
  let D n := convexHull ℝ (⋃ i ∈ T n, K n i)
  have hD (n : ℕ) : IsCompact (D n) := compact_finite_hull _ _
    (fun i => (hcompact 0 n).inter_left isClosed_closure)
    (fun i => (hV i).inter ((convex_closedBall (0:E) n).linear_image e.toLinearMap))
  have hDH (n : ℕ) : D n ⊆ e '' H := by
    apply convexHull_min ?_ ((convex_convexHull ℝ _).linear_image e.toLinearMap)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨_,hi'⟩ := mem_iUnion.mp hi
    refine ⟨e.symm x, subset_convexHull ℝ _ (mem_iUnion.mpr ⟨i,?_⟩),e.apply_symm_apply x⟩
    simpa using hi'.1
  have hdis (n : ℕ) : Disjoint (e '' Metric.closedBall η δ) (D n) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ hxn
    obtain ⟨y,hy,hyx⟩ := hDH n hxn
    have hhx := e.injective hyx
    subst y
    have hb := Metric.mem_closedBall.mp hx
    rw [dist_comm] at hb
    dsimp [δ] at hb
    linarith [hd x hy]
  have hs (n : ℕ) := ball_sep e he hcompact (convex_convexHull ℝ _) (hD n).isClosed η hδ (hdis n)
  choose L hL hw hsep using hs
  refine ⟨δ,hδ,L,hL,hw,?_⟩
  intro x hx
  have hm : x ∈ ⋃ i, C.val i := by rwa [C.prop]
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  obtain ⟨N,hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop (max N i.val)] with n hn
  have hni : i.val ≤ n := (le_max_right _ _).trans hn
  have hnn : (N:ℝ) ≤ n := by exact_mod_cast (le_max_left N i.val).trans hn
  have hxn : e x ∈ K n i := ⟨subset_closure ⟨x, subset_convexHull ℝ _ hi,rfl⟩,
    ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hN.trans hnn, rfl⟩⟩
  simpa using hsep n (e x) (subset_convexHull ℝ _ (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hT n i hni,hxn⟩⟩))
end

def Multi (A : Set E) (η : E) : Prop :=
  ∃ T : Finset (Set E), A ⊆ ⋃ t ∈ T, t ∧ ∀ t ∈ T, Sep e t η

lemma single_multi {A : Set E} {η : E} (h : Sep e A η) : Multi e A η := by
  classical
  exact ⟨{A},by simp,by simpa using h⟩

lemma multi_mono {A B : Set E} {η : E} (h : Multi e B η) (hAB : A ⊆ B) : Multi e A η := by
  obtain ⟨T,hT,hs⟩ := h
  exact ⟨T,hAB.trans hT,hs⟩

lemma multi_collapse {A : Set E} {η : E} (hA : Convex ℝ A) (h : Multi e A η) : Sep e A η := by
  classical
  obtain ⟨T,hT,hs⟩ := h
  by_cases hne : T.Nonempty
  · letI : Nonempty (↑T : Type _) := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    have hcert (i : T) := hs i i.prop
    choose δ hδ L hL hw hgap using hcert
    have hdn : (Finset.univ.image δ).Nonempty := Finset.univ_nonempty.image δ
    let d := (Finset.univ.image δ).min' hdn
    have hd : 0 < d := by
      have hmem : d ∈ Finset.univ.image δ := Finset.min'_mem _ _
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
      rw [← hi]
      exact hδ i
    have hd' (i : T) : d ≤ δ i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    let B := (fun x => x - η) '' A
    have hB : Convex ℝ B := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, hA hx hy ha hb hab, ?_⟩
      change a • x + b • y - η = a • (x-η) + b • (y-η)
      rw [smul_sub, smul_sub]
      have he : a • η + b • η = η := by rw [← add_smul,hab,one_smul]
      calc
        _ = a • x + b • y - (a • η + b • η) := by rw [he]
        _ = _ := by abel
    have hmin : ∀ x ∈ B, ∀ᶠ n in atTop, ∃ i, d ≤ L i n x := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨t,ht⟩ := mem_iUnion.mp (hT hx)
      obtain ⟨htT,hxt⟩ := mem_iUnion.mp ht
      exact (hgap ⟨t,htT⟩ x hxt).mono (fun _ hn => ⟨_,(hd' ⟨t,htT⟩).trans hn⟩)
    obtain ⟨w,hwm,g,hg⟩ := mix hB hd L hL hmin
    refine ⟨d/8,by positivity,fun n => blend (fun i => L i (g n)) w,fun n => blend_unit _ (fun i => hL i _) hwm,?_,?_⟩
    · intro n
      simp only [blend_apply]
      exact continuous_finsetSum _ (fun i _ => continuous_const.mul (hw i (g n)))
    · exact fun x hx => hg (x-η) ⟨x,hx,rfl⟩
  · have h0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    exact ⟨1,zero_lt_one,fun _ => 0,by simp,fun _ => by simpa using (continuous_const : Continuous fun _ : W => (0:ℝ)),
      fun x hx => False.elim (by simpa [h0] using hT hx)⟩

noncomputable def tau : TopologicalSpace E := by
  classical
  apply TopologicalSpace.ofClosed {A | ∀ η ∉ A, Multi e A η}
  · intro η _
    exact ⟨∅,by simp,by simp⟩
  · intro S hS η hη
    simp only [mem_sInter, not_forall] at hη
    obtain ⟨A,hA,hηA⟩ := hη
    exact multi_mono e (hS hA η hηA) (sInter_subset_of_mem hA)
  · intro A hA B hB η hη
    have hηA : η ∉ A := fun h => hη (Or.inl h)
    have hηB : η ∉ B := fun h => hη (Or.inr h)
    obtain ⟨T,hT,ht⟩ := hA η hηA
    obtain ⟨U,hU,hu⟩ := hB η hηB
    refine ⟨T ∪ U,?_,?_⟩
    · intro x hx
      rcases hx with hx | hx
      · obtain ⟨t,ht'⟩ := mem_iUnion.mp (hT hx)
        obtain ⟨htT,hxt⟩ := mem_iUnion.mp ht'
        exact mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨Finset.mem_union_left _ htT,hxt⟩⟩
      · obtain ⟨t,ht'⟩ := mem_iUnion.mp (hU hx)
        obtain ⟨htU,hxt⟩ := mem_iUnion.mp ht'
        exact mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨Finset.mem_union_right _ htU,hxt⟩⟩
    · intro t htu
      exact (Finset.mem_union.mp htu).elim (ht t) (hu t)

lemma tau_closed (A : Set E) : @IsClosed E (tau e) A ↔ ∀ η ∉ A, Multi e A η := by
  have h : @IsOpen E (tau e) Aᶜ ↔ ∀ η ∉ A, Multi e A η := by
    change (∀ η ∉ Aᶜᶜ, Multi e (Aᶜᶜ) η) ↔ _
    rw [compl_compl]
  exact (@isOpen_compl_iff E A (tau e)).symm.trans h

lemma generic [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W] [T2Space W]
    (he : Continuous e) (hb : ∀ η r, IsCompact (e '' Metric.closedBall η r)) :
    ∃ τ : TopologicalSpace E, ∀ A, Env e A = @closure E τ (convexHull ℝ A) := by
  classical
  refine ⟨tau e,fun A => Subset.antisymm ?_ ?_⟩
  · intro η hη
    by_contra hn
    have hh : @IsClosed E (tau e) (@closure E (tau e) (convexHull ℝ A)) := @isClosed_closure E (tau e) _
    have hm := (tau_closed e _).mp hh η hn
    have hc : Multi e (convexHull ℝ A) η := multi_mono e hm (@subset_closure E (tau e) _)
    have hs := multi_collapse e (convex_convexHull ℝ A) hc
    have hsa : Sep e A η := by
      obtain ⟨δ,hδ,L,hL,hw,hh⟩ := hs
      exact ⟨δ,hδ,L,hL,hw,fun x hx => hh x (subset_convexHull ℝ A hx)⟩
    exact sep_excludes e hsa hη
  · apply @closure_minimal E (tau e) _ _ (hull_subset_env e A)
    apply (tau_closed e _).mpr
    intro η hη
    exact single_multi e (extend_sep e (excludes_sep e he hb hη))
end
end OMA.EnvelopeAux

open OMA.EnvelopeAux OMA.S_arxiv_2303_07691

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_07691.main := by
  intro k hk X hX hs hc
  have hsmul (r : ℝ) (x : StrongDual k X) : r • x = (algebraMap ℝ k r) • x := by
    ext v
    change r • x v = (algebraMap ℝ k r) * x v
    exact Algebra.smul_def _ _
  letI hns : NormedSpace ℝ (StrongDual k X) :=
    { toModule := inferInstance
      norm_smul_le := by
        intro r x
        rw [hsmul, norm_smul]
        simp }
  haveI : IsScalarTower ℝ k (WeakDual k X) := by
    constructor
    intro a b x
    apply (WeakDual.toStrongDual (𝕜 := k) (E := X)).injective
    ext v
    change (a • b) * (x : StrongDual k X) v = a • (b * (x : StrongDual k X) v)
    rw [smul_mul_assoc]
  haveI : LocallyConvexSpace ℝ (WeakDual k X) := (WeakDual.withSeminorms k X).toLocallyConvexSpace
  let sw : StrongDual k X ≃ₗ[ℝ] WeakDual k X :=
    { toFun := StrongDual.toWeakDual
      invFun := WeakDual.toStrongDual
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r x
        apply (WeakDual.toStrongDual (𝕜 := k) (E := X)).injective
        ext v
        change (r • x) v = r • x v
        rfl }
  have hh : Continuous sw := NormedSpace.Dual.toWeakDual_continuous
  have hb (η : StrongDual k X) (r : ℝ) : IsCompact (sw '' Metric.closedBall η r) := by
    rw [LinearEquiv.image_eq_preimage_symm]
    exact WeakDual.isCompact_closedBall η r
  have hull (A : Set (StrongDual k X)) : dualConvexHull A = convexHull ℝ A := by
    have hmod : Module.compHom (StrongDual k X) (algebraMap ℝ k) = (inferInstance : Module ℝ (StrongDual k X)) := by
      apply Module.ext
      funext a x
      exact (hsmul a x).symm
    unfold dualConvexHull
    exact congrArg (fun m => @convexHull ℝ (StrongDual k X) _ _ _ m A) hmod
  have himage (S : Set (StrongDual k X)) : sw '' S = S := by
    ext x
    exact ⟨fun ⟨y,hy,hyx⟩ => (show y = x from hyx) ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩
  have hpre (S : Set (WeakDual k X)) : sw ⁻¹' S = S := rfl
  have heq (A : Set (StrongDual k X)) : iEnvelope A = Env (W := WeakDual k X) sw A := by
    unfold iEnvelope Env
    simp only [hull, himage, hpre]
  obtain ⟨τ,hτ⟩ := generic (E := StrongDual k X) (W := WeakDual k X) sw hh hb
  exact ⟨τ, fun A => (heq A).trans (by rw [hull]; exact hτ A)⟩
