import OMAStatements.S_mo_101589

open OMA.S_mo_101589 Set Filter MeasureTheory Metric TopologicalSpace
open scoped Pointwise
namespace OMA

lemma lc_fold {α : Type*} (c : α → ℝ) (l : List α) (a : α) :
    let z := l.foldl (fun a b => if c b < c a then b else a) a
    (z = a ∨ z ∈ l) ∧ c z ≤ c a ∧ ∀ b ∈ l, c z ≤ c b := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    let d := if c b < c a then b else a
    have hd : (d = a ∨ d = b) ∧ c d ≤ c a ∧ c d ≤ c b := by
      dsimp [d]
      split_ifs <;> grind
    obtain ⟨hmem, hle, hall⟩ := ih d
    refine ⟨?_, hle.trans hd.2.1, ?_⟩
    · rcases hmem with h | h
      · rcases hd.1 with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr h)
    · rintro x (rfl | hx)
      · exact hle.trans hd.2.2
      · exact hall x hx

lemma lc_spec {α : Type*} (c : α → ℝ) (s : Finset α) {a : α} (ha : a ∈ s) :
    leastCost c a s ∈ s ∧ ∀ b ∈ s, c (leastCost c a s) ≤ c b := by
  obtain ⟨hm, _, hle⟩ := lc_fold c s.toList a
  exact ⟨hm.elim (fun h => by simpa only [leastCost, h] using ha)
    (fun h => Finset.mem_toList.mp h), fun b hb => hle b (Finset.mem_toList.mpr hb)⟩

@[simp] lemma px (a b : ℝ) : (point a b).ofLp 0 = a := by simp [point]
@[simp] lemma py (a b : ℝ) : (point a b).ofLp 1 = b := by simp [point]

lemma plane_ext {x y : Plane} (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> assumption

lemma coord_cont (i : Fin 2) : Continuous (fun x : Plane => x.ofLp i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

lemma plane_norm (x : Plane) : ‖x‖ ≤ |x.ofLp 0| + |x.ofLp 1| := by
  have hx := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_two] at hx
  simp only [Real.norm_eq_abs] at hx
  nlinarith [norm_nonneg x, abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]

lemma hull_compact (V : Finset Plane) : IsCompact (convexHull ℝ (V : Set Plane)) :=
  Set.Finite.isCompact_convexHull ℝ V.finite_toSet

lemma hull_nonempty {V : Finset Plane} (h : V.Nonempty) : (convexHull ℝ (V : Set Plane)).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x, subset_convexHull ℝ _ hx⟩

def box (R : ℝ) : Set Plane := {x | ∀ i, |x.ofLp i| ≤ 1 + |R|}

lemma box_closed (R : ℝ) : IsClosed (box R) := by
  have he : box R = ⋂ i : Fin 2, {x : Plane | |x.ofLp i| ≤ 1 + |R|} := by ext x; simp [box]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le (coord_cont i).abs continuous_const

lemma box_convex (R : ℝ) : Convex ℝ (box R) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    _ ≤ |a * x.ofLp i| + |b * y.ofLp i| := abs_add_le ..
    _ = a * |x.ofLp i| + b * |y.ofLp i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (1+|R|) + b * (1+|R|) := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

lemma box_compact (R : ℝ) : IsCompact (box R) := by
  apply (isCompact_closedBall (0 : Plane) (2*(1+|R|))).of_isClosed_subset (box_closed R)
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  linarith [plane_norm x, hx 0, hx 1]

lemma disk_in_box (R : ℝ) : disk R ⊆ box R := by
  intro x hx i
  change ‖x‖ ^ 2 < R at hx
  have hb : ‖x‖ ≤ 1 + |R| := by
    have h := le_abs_self R
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  exact (PiLp.norm_apply_le x i).trans hb

lemma grid_coord {R : ℝ} {n i j : ℕ} (hi : i ≤ 2 * 2 ^ n) (hj : j ≤ 2 * 2 ^ n) :
    point ((1+|R|)*((i:ℝ)/2^n-1)) ((1+|R|)*((j:ℝ)/2^n-1)) ∈ squareGrid R n := by
  classical
  unfold squareGrid
  apply Finset.mem_image.mpr
  refine ⟨(i,j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
  push_cast
  rfl

lemma grid_zero (R : ℝ) (n : ℕ) : (0 : Plane) ∈ squareGrid R n := by
  have h := grid_coord (R := R) (n := n) (i := 2^n) (j := 2^n) (by omega) (by omega)
  push_cast at h
  have h0 : point 0 0 = 0 := plane_ext (by simp) (by simp)
  simpa [div_self (show (2:ℝ)^n ≠ 0 by positivity), h0] using h

lemma grid_in_box (R : ℝ) (n : ℕ) : (squareGrid R n : Set Plane) ⊆ box R := by
  classical
  intro x hx
  change x ∈ squareGrid R n at hx
  unfold squareGrid at hx
  obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have hc (k : ℕ) (hk : k ∈ Finset.range (2 * 2 ^ n + 1)) :
      |(1+|R|)*((k:ℝ)/((2^n : ℕ) : ℝ) - 1)| ≤ 1+|R| := by
    have hkn : k ≤ 2 * 2 ^ n := by have := Finset.mem_range.mp hk; omega
    have hkr : (k:ℝ) ≤ 2*2^n := by exact_mod_cast hkn
    push_cast
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1+|R|)]
    have hlo : 0 ≤ (k:ℝ)/2^n := by positivity
    have hhi : (k:ℝ)/2^n ≤ 2 := (div_le_iff₀ (by positivity)).2 hkr
    have hm : |(k:ℝ)/2^n - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+|R| by positivity)
  intro k
  fin_cases k
  · change |(point _ _).ofLp 0| ≤ _
    rw [px]
    exact hc i hi
  · change |(point _ _).ofLp 1| ≤ _
    rw [py]
    exact hc j hj

lemma round_coord {R u : ℝ} (hu : |u| ≤ 1+|R|) (n : ℕ) :
    ∃ i : ℕ, i ≤ 2 * 2 ^ n ∧ |u - (1+|R|)*((i:ℝ)/2^n-1)| ≤ (1+|R|)/2^n := by
  let c := 1+|R|
  let m : ℝ := 2^n
  have hc : 0 < c := by dsimp [c]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  let s := (u/c + 1)*m
  have h0 : 0 ≤ s := by
    have hl : -1 ≤ u/c := (le_div_iff₀ hc).2 (by have := (abs_le.mp hu).1; dsimp [c]; linarith)
    exact mul_nonneg (by linarith) hm.le
  have h2 : s ≤ 2*m := by
    have hl : u/c ≤ 1 := (div_le_iff₀ hc).2 (by simpa [c] using (abs_le.mp hu).2)
    exact mul_le_mul_of_nonneg_right (by linarith) hm.le
  let i := ⌊s⌋₊
  have hlow := Nat.floor_le h0
  have hhigh := Nat.lt_floor_add_one s
  have hib : (i:ℝ) ≤ 2*m := hlow.trans h2
  refine ⟨i, by dsimp [m] at hib; exact_mod_cast hib, ?_⟩
  have hsl : (i:ℝ)/m ≤ u/c + 1 := (div_le_iff₀ hm).2 hlow
  have hsh : u/c + 1 ≤ ((i:ℝ)+1)/m := (le_div_iff₀ hm).2 hhigh.le
  have huc : (u/c)*c = u := div_mul_cancel₀ _ hc.ne'
  have hl := mul_le_mul_of_nonneg_right hsl hc.le
  have hh := mul_le_mul_of_nonneg_right hsh hc.le
  simp only [add_div, add_mul, huc, one_mul] at hl hh
  have hδ : 0 ≤ c/m := div_nonneg hc.le hm.le
  change |u - c*((i:ℝ)/m-1)| ≤ c/m
  rw [abs_le]
  constructor
  · ring_nf at hl hδ ⊢
    linarith only [hl, hδ]
  · ring_nf at hh ⊢
    linarith only [hh]

lemma grid_dense {R : ℝ} {x : Plane} (hx : x ∈ box R) (n : ℕ) :
    ∃ y ∈ squareGrid R n, dist x y ≤ 2*(1+|R|)/2^n := by
  obtain ⟨i, hi, hdi⟩ := round_coord (hx 0) n
  obtain ⟨j, hj, hdj⟩ := round_coord (hx 1) n
  refine ⟨_, grid_coord hi hj, ?_⟩
  rw [dist_eq_norm]
  apply (plane_norm _).trans
  simp only [PiLp.sub_apply, px, py]
  rw [mul_div_assoc]
  linarith

lemma dyad_zero : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (nhds 0) := by
  simp only [one_div, ← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma retained_antitone (A : ℕ → Set Plane) : Antitone (retainedIndices A) := by
  apply antitone_nat_of_succ_le
  intro n j hj
  rw [retainedIndices] at hj
  exact hj.1.1

lemma retain_infinite {X : Type*} [MetricSpace X] [CompactSpace X]
    (A : ℕ → Set Plane) (B : ℕ → X)
    (hB : ∀ i j, dist (B i) (B j) = hausdorffDist (A i) (A j)) :
    ∀ n, (retainedIndices A n).Infinite := by
  intro n
  induction n with
  | zero => simpa [retainedIndices] using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
  | succ n ih =>
    let I : Set ℕ := {j ∈ retainedIndices A n | n+1 ≤ j}
    let r : ℝ := 1 / 2 ^ (n+1)
    let near : ℕ → Set ℕ := fun k => {j ∈ I | hausdorffDist (A j) (A k) ≤ r}
    have hr : 0 < r := by dsimp [r]; positivity
    have hI : I.Infinite := by
      apply (ih.sdiff (Set.finite_lt_nat (n+1))).mono
      exact fun j hj => ⟨hj.1, Nat.le_of_not_gt hj.2⟩
    have he : {k ∈ I | (near k).Infinite}.Nonempty := by
      obtain ⟨t, _, htf, htc⟩ := (isCompact_univ : IsCompact (univ : Set X)).finite_cover_balls (by linarith : 0 < r/2)
      have hh : ∃ x ∈ t, ({j ∈ I | B j ∈ ball x (r/2)} : Set ℕ).Infinite := by
        by_contra! hn
        apply hI
        apply (Set.Finite.biUnion htf hn).subset
        intro j hj
        obtain ⟨x, hx, hd⟩ := mem_iUnion₂.mp (htc (mem_univ (B j)))
        exact mem_iUnion₂.mpr ⟨x, hx, hj, hd⟩
      obtain ⟨x, hx, hinf⟩ := hh
      obtain ⟨k, hk, hkx⟩ := hinf.nonempty
      refine ⟨k, hk, hinf.mono ?_⟩
      rintro j ⟨hj, hjx⟩
      refine ⟨hj, ?_⟩
      rw [← hB]
      have ht := dist_triangle (B j) x (B k)
      rw [dist_comm x (B k)] at ht
      simp only [mem_ball] at hjx hkx
      linarith
    rw [retainedIndices]
    exact (Nat.sInf_mem he).2

lemma retained_cauchy {X : Type*} [MetricSpace X] (A : ℕ → Set Plane) (B : ℕ → X)
    (hB : ∀ i j, dist (B i) (B j) = hausdorffDist (A i) (A j))
    (hi : ∀ n, (retainedIndices A n).Infinite) :
    CauchySeq (fun n => B (sInf (retainedIndices A n))) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (dyad_zero.eventually (gt_mem_nhds (show 0 < ε/2 by linarith)))
  refine ⟨N+1, ?_⟩
  intro i hi' j hj'
  let I : Set ℕ := {j ∈ retainedIndices A N | N+1 ≤ j}
  let r : ℝ := 1 / 2 ^ (N+1)
  let near : ℕ → Set ℕ := fun k => {j ∈ I | hausdorffDist (A j) (A k) ≤ r}
  let k := sInf {k ∈ I | (near k).Infinite}
  have hmem (l : ℕ) (hl : N+1 ≤ l) : dist (B (sInf (retainedIndices A l))) (B k) ≤ r := by
    have h := retained_antitone A hl (Nat.sInf_mem (hi l).nonempty)
    rw [retainedIndices] at h
    rw [hB]
    exact h.2
  have ht := dist_triangle (B (sInf (retainedIndices A i))) (B k) (B (sInf (retainedIndices A j)))
  rw [dist_comm (B k) (B (sInf (retainedIndices A j)))] at ht
  have hr : r < ε/2 := hN (N+1) (by omega)
  linarith [hmem i hi', hmem j hj']

lemma subseq_index (A : ℕ → Set Plane) (hi : ∀ n, (retainedIndices A n).Infinite) :
    Tendsto (fun n => sInf (retainedIndices A n)) atTop atTop := by
  refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k+1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    apply (show k ≤ n+1 by omega).trans
    have hm := Nat.sInf_mem (hi (n+1)).nonempty
    rw [retainedIndices] at hm
    exact hm.1.2

lemma compact_retained (A : ℕ → Set Plane) (D : Set Plane) (hD : IsCompact D)
    (hA : ∀ n, IsCompact (A n) ∧ (A n).Nonempty ∧ A n ⊆ D) :
    (∀ n, (retainedIndices A n).Infinite) ∧
    ∃ K : Set Plane, IsCompact K ∧ K.Nonempty ∧
      Tendsto (fun n => hausdorffDist (A (sInf (retainedIndices A n))) K) atTop (nhds 0) := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let B : ℕ → NonemptyCompacts D := fun n =>
    ⟨⟨Subtype.val ⁻¹' A n, ((hA n).1.isClosed.preimage continuous_subtype_val).isCompact⟩,
      by obtain ⟨x,hx⟩ := (hA n).2.1; exact ⟨⟨x,(hA n).2.2 hx⟩, hx⟩⟩
  have hBA (i : ℕ) : Subtype.val '' (B i : Set D) = A i := by
    change Subtype.val '' (Subtype.val ⁻¹' A i) = A i
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr (hA i).2.2]
  have hd (i j : ℕ) : dist (B i) (B j) = hausdorffDist (A i) (A j) := by
    rw [← hBA i, ← hBA j, hausdorffDist_image isometry_subtype_coe]
    rfl
  have hi := retain_infinite A B hd
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete (retained_cauchy A B hd hi)
  refine ⟨hi, Subtype.val '' (K : Set D), K.isCompact.image continuous_subtype_val,
    K.nonempty.image _, ?_⟩
  have he (n : ℕ) : hausdorffDist (A (sInf (retainedIndices A n))) (Subtype.val '' (K : Set D)) =
    dist (B (sInf (retainedIndices A n))) K := by
    rw [← hBA (sInf (retainedIndices A n)), hausdorffDist_image isometry_subtype_coe]
    rfl
  simpa only [he] using (tendsto_iff_dist_tendsto_zero.mp hK)

lemma near_haus {S T : Set Plane} (hs : IsCompact S) (hn : S.Nonempty)
    (ht : IsCompact T) (hm : T.Nonempty) {x : Plane} (hx : x ∈ S) :
    ∃ y ∈ T, dist x y ≤ hausdorffDist S T := by
  obtain ⟨y, hy, he⟩ := ht.exists_infDist_eq_dist hm x
  exact ⟨y, hy, he ▸ infDist_le_hausdorffDist_of_mem hx
    (hausdorffEDist_ne_top_of_nonempty_of_bounded hn hm hs.isBounded ht.isBounded)⟩

lemma local_opnorm (l : Plane →L[ℝ] ℝ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (habs : ∀ y ∈ ball (0 : Plane) r, ‖l y‖ ≤ M) : ‖l‖ ≤ M / (r/2) := by
  apply l.opNorm_le_bound (by positivity)
  intro y
  by_cases hy : y = 0
  · simp [hy]
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let t := (r/2)/‖y‖
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : t * ‖y‖ = r/2 := div_mul_cancel₀ _ hy'.ne'
  have hm : t • y ∈ ball (0 : Plane) r := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le, htr]
    linarith
  have hh := habs _ hm
  rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le] at hh
  calc
    ‖l y‖ ≤ M * ‖y‖ / (r/2) := by
      apply (le_div_iff₀ (show 0 < r/2 by linarith)).2
      calc
        ‖l y‖ * (r/2) = (t * ‖l y‖) * ‖y‖ := by rw [← htr]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh hy'.le
    _ = _ := by ring

lemma close_ball_mem {S T : Set Plane} (hs : IsCompact S) (hn : S.Nonempty)
    (ht : IsCompact T) (hm : T.Nonempty) (hc : Convex ℝ T) {x : Plane} {r : ℝ}
    (hr : 0 < r) (hb : ball x r ⊆ S) (hd : hausdorffDist S T < r/2) : x ∈ T := by
  by_contra hx
  obtain ⟨l, u, hlt, hxu⟩ := geometric_hahn_banach_closed_point hc ht.isClosed hx
  have hnz : l ≠ 0 := by
    obtain ⟨y, hy⟩ := hm
    intro h
    have h' := hlt y hy
    simp [h] at hxu h'
    linarith
  let d := hausdorffDist S T
  have hbound (y : Plane) (hy : y ∈ ball 0 r) : l y ≤ ‖l‖ * d := by
    have hz : x+y ∈ S := hb (by simpa [mem_ball, dist_eq_norm, add_sub_cancel_left] using hy)
    obtain ⟨z, hz, hdist⟩ := near_haus hs hn ht hm hz
    have h1 := l.dist_le_opNorm (x+y) z
    rw [Real.dist_eq] at h1
    have h2 := (abs_le.mp h1).2
    rw [map_add] at h2
    have h3 := mul_le_mul_of_nonneg_left hdist (norm_nonneg l)
    have h4 := hlt z hz
    change ‖l‖ * dist (x+y) z ≤ ‖l‖ * d at h3
    linarith
  have habs (y : Plane) (hy : y ∈ ball 0 r) : ‖l y‖ ≤ ‖l‖ * d := by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hbound y hy⟩
    have hb' := hbound (-y) (by simpa [mem_ball, dist_zero_right] using hy)
    rw [map_neg] at hb'
    linarith
  have hle : ‖l‖ ≤ (‖l‖ * d) / (r/2) :=
    local_opnorm l hr (mul_nonneg (norm_nonneg l) hausdorffDist_nonneg) habs
  have hp : 0 < ‖l‖ := norm_pos_iff.mpr hnz
  have hle' := (le_div_iff₀ (show 0 < r/2 by linarith)).mp hle
  change d < r/2 at hd
  nlinarith [mul_pos hp (sub_pos.mpr hd)]

lemma haus_membership {A : ℕ → Set Plane} {K : Set Plane}
    (hK : IsCompact K) (hn : K.Nonempty)
    (hA : ∀ n, IsCompact (A n) ∧ (A n).Nonempty ∧ Convex ℝ (A n))
    (h : Tendsto (fun n => hausdorffDist (A n) K) atTop (nhds 0))
    {x : Plane} (hx : x ∉ frontier K) : ∀ᶠ n in atTop, (x ∈ A n ↔ x ∈ K) := by
  by_cases hxK : x ∈ K
  · have hxI : x ∈ interior K := by
      by_contra hi
      exact hx ⟨subset_closure hxK, hi⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxI
    filter_upwards [h.eventually (gt_mem_nhds (show 0 < r/2 by linarith))] with n hn'
    rw [hausdorffDist_comm] at hn'
    exact iff_of_true (close_ball_mem hK hn (hA n).1 (hA n).2.1 (hA n).2.2 hr
      (hball.trans interior_subset) hn') hxK
  · have hp : 0 < infDist x K := (hK.isClosed.notMem_iff_infDist_pos hn).mp hxK
    filter_upwards [h.eventually (gt_mem_nhds hp)] with n hn'
    refine iff_of_false (fun hxA => ?_) hxK
    obtain ⟨y, hy, hd⟩ := near_haus (hA n).1 (hA n).2.1 hK hn hxA
    exact (not_lt_of_ge ((infDist_le_dist_of_mem hy).trans hd)) hn'

lemma haus_convex {A : ℕ → Set Plane} {K : Set Plane}
    (hK : IsCompact K) (hn : K.Nonempty)
    (hA : ∀ n, IsCompact (A n) ∧ (A n).Nonempty ∧ Convex ℝ (A n))
    (h : Tendsto (fun n => hausdorffDist (A n) K) atTop (nhds 0)) : Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  by_contra hnmem
  have hp : 0 < infDist (a • x + b • y) K := (hK.isClosed.notMem_iff_infDist_pos hn).mp hnmem
  obtain ⟨n, hd⟩ := (h.eventually (gt_mem_nhds (show 0 < infDist (a • x + b • y) K / 2 by linarith))).exists
  let d := hausdorffDist (A n) K
  obtain ⟨x', hx', hxd⟩ := near_haus hK hn (hA n).1 (hA n).2.1 hx
  obtain ⟨y', hy', hyd⟩ := near_haus hK hn (hA n).1 (hA n).2.1 hy
  rw [hausdorffDist_comm] at hxd hyd
  have hxy : dist (a • x + b • y) (a • x' + b • y') ≤ d := by
    calc
      _ ≤ dist (a • x) (a • x') + dist (b • y) (b • y') := dist_add_add_le ..
      _ = a * dist x x' + b * dist y y' := by simp [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a*d + b*d := add_le_add (mul_le_mul_of_nonneg_left hxd ha) (mul_le_mul_of_nonneg_left hyd hb)
      _ = d := by rw [← add_mul, hab, one_mul]
  obtain ⟨z, hz, hzd⟩ := near_haus (hA n).1 (hA n).2.1 hK hn ((hA n).2.2 hx' hy' ha hb hab)
  have htri := dist_triangle (a • x + b • y) (a • x' + b • y') z
  have hi := infDist_le_dist_of_mem (x := a • x + b • y) hz
  change d < _ at hd
  change _ ≤ d at hzd
  linarith

lemma grid_approx_core {G : Finset Plane} {K : Set Plane} (hn : K.Nonempty)
    (hc : Convex ℝ K) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ x ∈ K, ∃ y ∈ G, dist x y ≤ r) :
    ∃ V : Finset Plane, V ⊆ G ∧ V.Nonempty ∧ hausdorffDist (convexHull ℝ (V : Set Plane)) K ≤ r := by
  classical
  let F := K + closedBall (0 : Plane) r
  let V := G.filter (fun x => x ∈ F)
  have hclose (x : Plane) (hx : x ∈ K) : ∃ y ∈ V, dist x y ≤ r := by
    obtain ⟨y, hy, hd⟩ := hd x hx
    refine ⟨y, Finset.mem_filter.mpr ⟨hy, ?_⟩, hd⟩
    refine ⟨x, hx, y-x, ?_, by abel⟩
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hd
  have hV : V.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy,_⟩ := hclose x hx
    exact ⟨y,hy⟩
  refine ⟨V, Finset.filter_subset _ _, hV, ?_⟩
  apply hausdorffDist_le_of_mem_dist hr
  · intro x hx
    have hsub : (V : Set Plane) ⊆ F := fun y hy => (Finset.mem_filter.mp hy).2
    obtain ⟨y,hy,z,hz,rfl⟩ := convexHull_min hsub (hc.add (convex_closedBall _ _)) hx
    refine ⟨y,hy,?_⟩
    simpa [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hz
  · intro x hx
    obtain ⟨y, hy, hd⟩ := hclose x hx
    exact ⟨y, subset_convexHull ℝ _ hy, hd⟩

lemma distance_set_eq (R : ℝ) (f : Plane → ℝ) (K : Set Plane) (hK : IsCompact K) (hn : K.Nonempty)
    (hA : ∀ n, IsCompact (gridMinimizer R f n) ∧ (gridMinimizer R f n).Nonempty)
    (h : Tendsto (fun n => hausdorffDist (gridMinimizer R f (sInf (retainedIndices (gridMinimizer R f) n))) K)
      atTop (nhds 0)) : continuousThreshold R f = K := by
  let A := gridMinimizer R f
  let a : ℕ → ℕ := fun n => sInf (retainedIndices A n)
  ext x
  change Tendsto (fun n => infDist x (A (a n))) atTop (nhds 0) ↔ x ∈ K
  have h1 (n : ℕ) := hausdorffEDist_ne_top_of_nonempty_of_bounded (hA (a n)).2 hn (hA (a n)).1.isBounded hK.isBounded
  have hx : Tendsto (fun n => infDist x (A (a n))) atTop (nhds (infDist x K)) := by
    have hc : Tendsto (fun _ : ℕ => infDist x K) atTop (nhds (infDist x K)) := tendsto_const_nhds
    have hlow := hc.sub h
    have hhigh := hc.add h
    rw [sub_zero] at hlow
    rw [add_zero] at hhigh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    · intro n
      have hh := infDist_le_infDist_add_hausdorffDist (x := x) (h1 n)
      linarith
    · intro n
      have hh := infDist_le_infDist_add_hausdorffDist (x := x) (hausdorffEDist_ne_top_of_nonempty_of_bounded hn (hA (a n)).2 hK.isBounded (hA (a n)).1.isBounded)
      rwa [hausdorffDist_comm] at hh
  rw [hK.isClosed.mem_iff_infDist_zero hn]
  exact ⟨fun h0 => tendsto_nhds_unique hx h0, fun he => he ▸ hx⟩

lemma disk_finite (R : ℝ) : IsFiniteMeasure (volume.restrict (disk R)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  apply lt_of_le_of_lt (measure_mono (disk_in_box R)) (box_compact R).measure_lt_top

lemma loss_limit {R : ℝ} {f : Plane → ℝ} (hf : Integrable f volume)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {A : ℕ → Set Plane} {K : Set Plane}
    (hA : ∀ n, IsClosed (A n))
    (h : ∀ᵐ x ∂(volume.restrict (disk R)), ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ K) :
    Tendsto (fun n => thresholdLoss R f (A n)) atTop (nhds (thresholdLoss R f K)) := by
  letI := disk_finite R
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    have hi : AEStronglyMeasurable ((A n).indicator (fun _ => (1 : ℝ))) (volume.restrict (disk R)) :=
      (measurable_const.indicator (hA n).measurableSet).aestronglyMeasurable
    have ha := (hf.restrict.aestronglyMeasurable.sub hi).norm
    change AEStronglyMeasurable (fun x => ‖f x - (A n).indicator (fun _ => (1 : ℝ)) x‖) _ at ha
    simpa only [Real.norm_eq_abs] using ha
  · exact integrable_const 1
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs]
    by_cases hx : x ∈ A n
    · rw [indicator_of_mem hx]
      exact abs_le.mpr ⟨by linarith [(hb x).1], by linarith [(hb x).2]⟩
    · simp only [indicator_of_notMem hx, sub_zero, abs_of_nonneg (hb x).1]; exact (hb x).2
  · filter_upwards [h] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    by_cases hz : x ∈ K
    · simp [indicator_of_mem hz, indicator_of_mem (hn.mpr hz)]
    · simp [indicator_of_notMem hz, indicator_of_notMem (mt hn.mp hz)]

lemma ae_off_frontier {K : Set Plane} (hc : Convex ℝ K) (R : ℝ) :
    ∀ᵐ x ∂(volume.restrict (disk R)), x ∉ frontier K := by
  apply ae_mono Measure.restrict_le_self
  exact ae_iff.mpr (by simpa using hc.addHaar_frontier (μ := (volume : Measure Plane)))

lemma loss_closure_clip {R : ℝ} {D T : Set Plane} (hd : disk R ⊆ D)
    (hc : Convex ℝ (T ∩ D)) (f : Plane → ℝ) :
    thresholdLoss R f (closure (T ∩ D)) = thresholdLoss R f T := by
  have hD : MeasurableSet (disk R) := (isOpen_lt (continuous_norm.pow 2) continuous_const).measurableSet
  apply integral_congr_ae
  filter_upwards [ae_off_frontier hc R, ae_restrict_mem hD] with x hx hxd
  have hiff : x ∈ closure (T ∩ D) ↔ x ∈ T := by
    refine ⟨fun h => ?_, fun h => subset_closure ⟨h, hd hxd⟩⟩
    have hi : x ∈ interior (T ∩ D) := by by_contra hn; exact hx ⟨h, hn⟩
    exact (interior_subset hi).1
  by_cases ht : x ∈ T
  · simp [indicator_of_mem ht, indicator_of_mem (hiff.mpr ht)]
  · simp [indicator_of_notMem ht, indicator_of_notMem (mt hiff.mp ht)]

lemma loss_empty_single (R : ℝ) (f : Plane → ℝ) :
    thresholdLoss R f ({0} : Set Plane) = thresholdLoss R f ∅ := by
  apply integral_congr_ae
  have h : ∀ᵐ x ∂(volume : Measure Plane), x ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [ae_mono Measure.restrict_le_self h] with x hx
  simp [indicator_of_notMem (show x ∉ ({0} : Set Plane) by simpa)]

lemma grid_spec (R : ℝ) (f : Plane → ℝ) (n : ℕ) :
    (IsCompact (gridMinimizer R f n) ∧ (gridMinimizer R f n).Nonempty ∧ Convex ℝ (gridMinimizer R f n)) ∧
    gridMinimizer R f n ⊆ box R ∧
    ∀ V : Finset Plane, V ⊆ squareGrid R n → V.Nonempty →
      thresholdLoss R f (gridMinimizer R f n) ≤ thresholdLoss R f (convexHull ℝ (V : Set Plane)) := by
  classical
  let G := (squareGrid R n).powerset.filter (fun V => V.Nonempty)
  let c := fun V : Finset Plane => thresholdLoss R f (convexHull ℝ (V : Set Plane))
  have h0 : ({0} : Finset Plane) ∈ G := by simp [G, Finset.singleton_subset_iff, grid_zero]
  let V := leastCost c {0} G
  have hV : V ⊆ squareGrid R n ∧ V.Nonempty := by simpa [G] using (lc_spec c G h0).1
  refine ⟨⟨hull_compact V, hull_nonempty hV.2, convex_convexHull ℝ _⟩,
    convexHull_min ((Finset.coe_subset.mpr hV.1).trans (grid_in_box R n)) (box_convex R), ?_⟩
  intro W hW hn
  exact (lc_spec c G h0).2 W (by simpa [G] using And.intro hW hn)

set_option maxHeartbeats 1000000 in
lemma continuous_result (R : ℝ) (f : Plane → ℝ) (hf : Integrable f volume)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Convex ℝ (continuousThreshold R f) ∧ IsCompact (continuousThreshold R f) ∧
      ∀ T, Convex ℝ T → thresholdLoss R f (continuousThreshold R f) ≤ thresholdLoss R f T := by
  classical
  let A := gridMinimizer R f
  let a : ℕ → ℕ := fun n => sInf (retainedIndices A n)
  have hs (n : ℕ) := grid_spec R f n
  have hA (n : ℕ) : IsCompact (A n) ∧ (A n).Nonempty ∧ A n ⊆ box R := ⟨(hs n).1.1, (hs n).1.2.1, (hs n).2.1⟩
  obtain ⟨hi,K,hK,hn,hd⟩ := compact_retained A (box R) (box_compact R) hA
  have ha : Tendsto a atTop atTop := subseq_index A hi
  have hkcv : Convex ℝ K := haus_convex hK hn (fun n => (hs (a n)).1) hd
  have hlim : Tendsto (fun n => thresholdLoss R f (A (a n))) atTop (nhds (thresholdLoss R f K)) := by
    apply loss_limit hf hb (fun n => (hA (a n)).1.isClosed)
    filter_upwards [ae_off_frontier hkcv R] with x hx
    exact haus_membership hK hn (fun n => (hs (a n)).1) hd hx
  rw [distance_set_eq R f K hK hn (fun n => ⟨(hA n).1,(hA n).2.1⟩) hd]
  refine ⟨hkcv,hK,?_⟩
  intro T hc
  let L := closure (T ∩ box R)
  have hloss : thresholdLoss R f L = thresholdLoss R f T := loss_closure_clip (disk_in_box R) (hc.inter (box_convex R)) f
  rw [← hloss]
  by_cases hL : L.Nonempty
  · have hsub : L ⊆ box R := closure_minimal inter_subset_right (box_closed R)
    have hLc : IsCompact L := (box_compact R).of_isClosed_subset isClosed_closure hsub
    have hLcv : Convex ℝ L := (hc.inter (box_convex R)).closure
    let r : ℕ → ℝ := fun n => 2*(1+|R|)/2^n
    have hv (n : ℕ) := grid_approx_core hL hLcv (show 0 ≤ r n by dsimp [r]; positivity)
      (fun x hx => grid_dense (hsub hx) n)
    choose V hV hVn hVd using hv
    let B : ℕ → Set Plane := fun n => convexHull ℝ (V n : Set Plane)
    have hBs (n : ℕ) : IsCompact (B n) ∧ (B n).Nonempty ∧ Convex ℝ (B n) :=
      ⟨hull_compact _, hull_nonempty (hVn n), convex_convexHull ℝ _⟩
    have hr : Tendsto r atTop (nhds 0) := by
      simpa only [r, div_eq_mul_inv, one_mul, mul_zero] using (tendsto_const_nhds (x := 2*(1+|R|))).mul dyad_zero
    have hdB : Tendsto (fun n => hausdorffDist (B n) L) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => hausdorffDist_nonneg) hVd
    have hlimB : Tendsto (fun n => thresholdLoss R f (B n)) atTop (nhds (thresholdLoss R f L)) := by
      apply loss_limit hf hb (fun n => (hBs n).1.isClosed)
      filter_upwards [ae_off_frontier hLcv R] with x hx
      exact haus_membership hLc hL hBs hdB hx
    exact le_of_tendsto_of_tendsto' hlim (hlimB.comp ha) (fun n => (hs (a n)).2.2 _ (hV _) (hVn _))
  · rw [Set.not_nonempty_iff_eq_empty.mp hL, ← loss_empty_single R f]
    apply le_of_tendsto' hlim
    intro n
    have ht := (hs (a n)).2.2 {0} (Finset.singleton_subset_iff.mpr (grid_zero R (a n))) (by simp)
    simpa using ht

lemma triangle_interior (z : Plane) {r : ℝ} (hr : 0 < r) :
    (interior (convexHull ℝ ({z, z + point r 0, z + point 0 r} : Set Plane))).Nonempty := by
  let W : Set Plane := {x | z.ofLp 0 < x.ofLp 0 ∧ z.ofLp 1 < x.ofLp 1 ∧
    x.ofLp 0 + x.ofLp 1 < z.ofLp 0 + z.ofLp 1 + r}
  have ho : IsOpen W := (isOpen_lt continuous_const (coord_cont 0)).inter
    ((isOpen_lt continuous_const (coord_cont 1)).inter
     (isOpen_lt ((coord_cont 0).add (coord_cont 1)) continuous_const))
  have hc := convex_convexHull ℝ ({z, z + point r 0, z + point 0 r} : Set Plane)
  have hsub : W ⊆ convexHull ℝ ({z, z + point r 0, z + point 0 r} : Set Plane) := by
    intro x hx
    change _ < _ ∧ _ < _ ∧ _ < _ at hx
    let a : ℝ := (x.ofLp 0 - z.ofLp 0) / r
    let b : ℝ := (x.ofLp 1 - z.ofLp 1) / r
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.1.le) hr.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx.2.1.le) hr.le
    have ar : a * r = x.ofLp 0 - z.ofLp 0 := div_mul_cancel₀ _ hr.ne'
    have br : b * r = x.ofLp 1 - z.ofLp 1 := div_mul_cancel₀ _ hr.ne'
    have hsum : a + b < 1 := (lt_of_mul_lt_mul_right (by nlinarith [hx.2.2] : (a+b)*r < 1*r) hr.le)
    have hb' : b < 1 := by linarith
    let t := a / (1-b)
    have ht : 0 ≤ t := div_nonneg ha (by linarith)
    have ht' : t ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
    have htr : t * (1-b) = a := div_mul_cancel₀ _ (by linarith)
    have hz : z ∈ convexHull ℝ ({z, z + point r 0, z + point 0 r} : Set Plane) := subset_convexHull ℝ _ (by simp)
    have hzx : z + point r 0 ∈ convexHull ℝ ({z, z + point r 0, z + point 0 r} : Set Plane) := subset_convexHull ℝ _ (by simp)
    have hzy : z + point 0 r ∈ convexHull ℝ ({z, z + point r 0, z + point 0 r} : Set Plane) := subset_convexHull ℝ _ (by simp)
    have h := hc (hc hz hzx (show 0 ≤ 1-t by linarith) ht (by ring)) hzy
      (show 0 ≤ 1-b by linarith) hb (by ring)
    convert h using 1
    apply plane_ext <;> simp [PiLp.add_apply, PiLp.smul_apply]
    · linear_combination -ar - r*htr
    · linear_combination -br
  refine ⟨z + point (r/4) (r/4), interior_maximal hsub ho ?_⟩
  change _ < _ ∧ _ < _ ∧ _ < _
  simp only [PiLp.add_apply, px, py]
  exact ⟨by linarith, by linarith, by linarith⟩

lemma fat_miss {K : Set Plane} {x : Plane} {r : ℝ} (hr : r < infDist x K) :
    x ∉ K + closedBall (0 : Plane) r := by
  rintro ⟨y, hy, z, hz, rfl⟩
  apply (not_le_of_gt hr)
  refine (infDist_le_dist_of_mem hy).trans ?_
  simpa [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hz

lemma polygon_pattern {N : ℕ} (p : Fin N → Plane) (I : Finset (Fin N)) :
    IsConvexPolygon (polygonForPattern p I) ∧
      ∀ j, p j ∈ polygonForPattern p I ↔ p j ∈ sampleHull p I := by
  classical
  unfold polygonForPattern
  split
  · rename_i he
    have hI : I = ∅ := by
      apply Finset.toList_eq_nil.mp
      exact List.head?_eq_none_iff.mp he
    subst I
    let b := 1 + Finset.sum Finset.univ (fun i => ‖p i‖)
    let z := point b 0
    have hx : z + point 1 0 = point (b+1) 0 := by
      apply plane_ext <;> simp [z, PiLp.add_apply]
    have hy : z + point 0 1 = point b 1 := by
      apply plane_ext <;> simp [z, PiLp.add_apply]
    refine ⟨⟨?_, ⟨{point b 0, point (b+1) 0, point b 1}, by simp [b]⟩⟩, ?_⟩
    · simpa only [hx, hy] using triangle_interior z (by norm_num : (0:ℝ) < 1)
    · intro j
      simp only [sampleHull, Finset.coe_empty, image_empty, convexHull_empty, mem_empty_iff_false, iff_false]
      have hs : Convex ℝ {x : Plane | b ≤ x.ofLp 0} := by
        intro x hx y hy a c ha hc hab
        change b ≤ x.ofLp 0 at hx
        change b ≤ y.ofLp 0 at hy
        change b ≤ (a • x + c • y).ofLp 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc
          b = a*b+c*b := by rw [← add_mul, hab, one_mul]
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
      have ht : ({point b 0, point (b+1) 0, point b 1} : Set Plane) ⊆ {x : Plane | b ≤ x.ofLp 0} := by
        intro x hx
        simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      have hsum : ‖p j‖ ≤ Finset.sum Finset.univ (fun i => ‖p i‖) :=
        Finset.single_le_sum (fun i _ => norm_nonneg (p i)) (Finset.mem_univ j)
      have hnorm : (p j).ofLp 0 ≤ ‖p j‖ := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p j) 0)
      intro hj
      have hh := convexHull_min ht hs hj
      change b ≤ (p j).ofLp 0 at hh
      dsimp [b] at hh
      linarith
  · rename_i i hi
    have hiI : i ∈ I := Finset.mem_toList.mp (List.mem_of_head? hi)
    let K := sampleHull p I
    have hK : IsCompact K := Set.Finite.isCompact_convexHull ℝ ((I.finite_toSet).image p)
    have hcv : Convex ℝ K := convex_convexHull ℝ _
    have hiK : p i ∈ K := subset_convexHull ℝ _ ⟨i, hiI, rfl⟩
    let r : ℕ → ℝ := fun k => 1 / 2 ^ k
    let V : ℕ → Set Plane := fun k => (p '' (I : Set (Fin N))) ∪ {p i + point (r k) 0, p i + point 0 (r k)}
    let E : ℕ → Set Plane := fun k => convexHull ℝ (V k)
    have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
    have hKE k : K ⊆ E k := convexHull_mono subset_union_left
    have hfat k : E k ⊆ K + closedBall 0 (r k) := by
      apply convexHull_min _ (hcv.add (convex_closedBall _ _))
      intro x hx
      rcases hx with hx | hx
      · exact ⟨x, subset_convexHull ℝ _ hx, 0, mem_closedBall_self (hr k).le, add_zero x⟩
      · simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · refine ⟨p i, hiK, _, ?_, rfl⟩
          rw [mem_closedBall, dist_zero_right]
          simpa [abs_of_nonneg (hr k).le] using plane_norm (point (r k) 0)
        · refine ⟨p i, hiK, _, ?_, rfl⟩
          rw [mem_closedBall, dist_zero_right]
          simpa [abs_of_nonneg (hr k).le] using plane_norm (point 0 (r k))
    have hev (j : Fin N) : ∀ᶠ k in atTop, p j ∈ E k ↔ p j ∈ K := by
      by_cases hj : p j ∈ K
      · exact Eventually.of_forall (fun k => iff_of_true (hKE k hj) hj)
      · have hd := (hK.isClosed.notMem_iff_infDist_pos ⟨p i, hiK⟩).mp hj
        filter_upwards [dyad_zero.eventually (gt_mem_nhds hd)] with k hk
        exact iff_of_false (fun he => fat_miss hk (hfat k he)) hj
    have hex : {k | ∀ j : Fin N, p j ∈ E k ↔ p j ∈ K}.Nonempty :=
      (eventually_all.2 hev).exists
    let k := sInf {k | ∀ j : Fin N, p j ∈ E k ↔ p j ∈ K}
    have hVk : (V k).Finite := (I.finite_toSet.image _).union (by simp)
    change IsConvexPolygon (E k) ∧ _
    refine ⟨⟨?_, ⟨hVk.toFinset, by rw [Set.Finite.coe_toFinset]⟩⟩, Nat.sInf_mem hex⟩
    have htri : ({p i, p i + point (r k) 0, p i + point 0 (r k)} : Set Plane) ⊆ V k := by
      intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl ⟨i, hiI, rfl⟩
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
    exact (triangle_interior (p i) (hr k)).mono (interior_mono (convexHull_mono htri))

lemma discrete_result {N : ℕ} (p : Fin N → Plane) (v : Fin N → ℝ) :
    IsConvexPolygon (discreteThreshold p v) ∧ ∀ Q, IsConvexPolygon Q →
      polygonLoss p v (discreteThreshold p v) ≤ polygonLoss p v Q := by
  classical
  let patterns := (Finset.univ : Finset (Fin N)).powerset.filter
    (fun I => ∀ j : Fin N, p j ∈ sampleHull p I ↔ j ∈ I)
  have h0 : ∅ ∈ patterns := by simp [patterns, sampleHull]
  let I := leastCost (patternLoss v) ∅ patterns
  have hI : ∀ j, p j ∈ sampleHull p I ↔ j ∈ I := (Finset.mem_filter.mp (lc_spec _ _ h0).1).2
  obtain ⟨hP, hm⟩ := polygon_pattern p I
  refine ⟨hP, ?_⟩
  intro Q hQ
  let J := Finset.univ.filter (fun j => p j ∈ Q)
  have hJ (j : Fin N) : j ∈ J ↔ p j ∈ Q := by simp [J]
  have hc : Convex ℝ Q := by obtain ⟨V,rfl⟩ := hQ.2; exact convex_convexHull ℝ _
  have hjp : J ∈ patterns := by
    simp only [patterns, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    intro j
    refine ⟨fun hj => (hJ j).mpr ((convexHull_min ?_ hc) hj), fun hj => subset_convexHull ℝ _ ⟨j,hj,rfl⟩⟩
    rintro x ⟨i,hi,rfl⟩
    exact (hJ i).mp hi
  have he : Finset.univ.filter (fun j => p j ∈ polygonForPattern p I) = I := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hm j).trans (hI j)
  change patternLoss v (Finset.univ.filter (fun j => p j ∈ polygonForPattern p I)) ≤ patternLoss v J
  rw [he]
  exact (lc_spec _ _ h0).2 J hjp
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_101589.main := by
  constructor
  · intro R f hf hb hs
    exact OMA.continuous_result R f hf hb
  · intro N p v hp hv
    exact OMA.discrete_result p v
