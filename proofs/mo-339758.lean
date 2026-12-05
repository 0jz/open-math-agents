import OMAStatements.S_mo_339758

open OMA.S_mo_339758 Set

namespace OMADisks

lemma fold_preserve {α β : Type*} (f : β → α → β) (P : β → Prop)
    (l : List α) (b : β) (hb : P b)
    (h : ∀ x ∈ l, ∀ y, P y → P (f y x)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    exact ih _ (h x (by simp) b hb) (fun z hz => h z (by simp [hz]))

lemma fold_at {α β : Type*} (f : β → α → β) (P Q : β → Prop)
    (l : List α) (b : β) (hb : P b) (j : α) (hj : j ∈ l)
    (hp : ∀ x ∈ l, ∀ y, P y → P (f y x))
    (hq : ∀ x ∈ l, ∀ y, P y → Q y → Q (f y x))
    (h : ∀ y, P y → Q (f y j)) : Q (l.foldl f b) := by
  induction l generalizing b with
  | nil => simp at hj
  | cons x xs ih =>
    change Q (xs.foldl f (f b x))
    rcases List.mem_cons.mp hj with rfl | hj
    · exact fold_preserve f (fun y => P y ∧ Q y) xs _
        ⟨hp _ (by simp) _ hb, h _ hb⟩ (fun z hz y hy =>
          ⟨hp z (by simp [hz]) y hy.1, hq z (by simp [hz]) y hy.1 hy.2⟩) |>.2
    · exact ih _ (hp _ (by simp) _ hb) hj
        (fun z hz => hp z (by simp [hz])) (fun z hz => hq z (by simp [hz]))

def Hits {n : ℕ} (ms : List (Finset (Fin n))) (s : Finset (Fin n)) : Prop :=
  ∀ M ∈ ms, ∃ j ∈ M, j ∈ s

lemma noHit {n : ℕ} {s M : Finset (Fin n)} :
    (s ∩ M).card = 0 ↔ ¬ ∃ j ∈ M, j ∈ s := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp [and_comm]

lemma search_spec {n : ℕ} (ms : List (Finset (Fin n))) (k : ℕ)
    (s best : Finset (Fin n)) (hb : Hits ms best) (hk : n < k + s.card) :
    let out := searchHittingSet ms k s best
    Hits ms out ∧ out.card ≤ best.card ∧
      ∀ t, s ⊆ t → Hits ms t → out.card ≤ t.card := by
  induction k generalizing s best with
  | zero =>
    have hs : s.card ≤ n := by simpa using (Finset.card_le_univ s)
    omega
  | succ k ih =>
    dsimp only
    rw [searchHittingSet]
    split
    · rename_i h
      exact ⟨hb, le_rfl, fun t hst _ => h.trans (Finset.card_le_card hst)⟩
    · rename_i h
      cases hm : ms.find? (fun M => decide ((s ∩ M).card = 0)) with
      | none =>
        change Hits ms s ∧ s.card ≤ best.card ∧ _
        refine ⟨?_, by omega, fun t hst _ => Finset.card_le_card hst⟩
        intro M hM
        have hh := List.find?_eq_none.mp hm M hM
        exact not_not.mp fun hn => hh (by simp [noHit.mpr hn])
      | some M =>
        have hM : M ∈ ms := List.mem_of_find?_eq_some hm
        have hh := List.find?_some hm
        have hzero : (s ∩ M).card = 0 := of_decide_eq_true hh
        have hmiss := noHit.mp hzero
        let l := M.sort (fun j k => j ≤ k)
        let f := fun acc j => searchHittingSet ms k (insert j s) acc
        have hstep : ∀ j ∈ l, ∀ acc, Hits ms acc →
            Hits ms (f acc j) ∧ (f acc j).card ≤ acc.card ∧
              ∀ t, insert j s ⊆ t → Hits ms t → (f acc j).card ≤ t.card := by
          intro j hj acc ha
          have hjM : j ∈ M := by simpa [l] using hj
          have hjs : j ∉ s := fun hh => hmiss ⟨j, hjM, hh⟩
          apply ih _ _ ha
          rw [Finset.card_insert_of_notMem hjs]
          omega
        have hp : ∀ j ∈ l, ∀ acc, (Hits ms acc ∧ acc.card ≤ best.card) →
            Hits ms (f acc j) ∧ (f acc j).card ≤ best.card := by
          intro j hj acc ha
          obtain ⟨h₁, h₂, _⟩ := hstep j hj acc ha.1
          exact ⟨h₁, h₂.trans ha.2⟩
        change Hits ms (l.foldl f best) ∧ (l.foldl f best).card ≤ best.card ∧ _
        obtain ⟨h₁, h₂⟩ := fold_preserve f _ l best ⟨hb, le_rfl⟩ hp
        refine ⟨h₁, h₂, ?_⟩
        intro t hst ht
        obtain ⟨j, hjM, hjt⟩ := ht M hM
        have hj : j ∈ l := by simpa [l] using hjM
        apply fold_at f (fun acc => Hits ms acc ∧ acc.card ≤ best.card)
          (fun acc => acc.card ≤ t.card) l best ⟨hb, le_rfl⟩ j hj hp
        · exact fun x hx acc ha hq => (hstep x hx acc ha.1).2.1.trans hq
        · exact fun acc ha => (hstep j hj acc ha.1).2.2 t (Finset.insert_subset_iff.mpr ⟨hjt, hst⟩) ht

lemma boundary_range {p q c : Plane} {r t : ℝ}
    (ht : t ∈ boundaryParameters p q c r) : t ∈ Icc (0 : ℝ) 1 := by
  unfold boundaryParameters at ht
  dsimp only at ht
  split at ht
  · simp at ht
  · exact (Finset.mem_filter.mp ht).2

lemma dist_poly (p q c : Plane) (t : ℝ) :
    dist (AffineMap.lineMap p q t) c ^ 2 =
      inner ℝ (q - p) (q - p) * t ^ 2 +
      2 * inner ℝ (q - p) (p - c) * t + inner ℝ (p - c) (p - c) := by
  have hv : AffineMap.lineMap p q t - c = t • (q - p) + (p - c) := by
    rw [AffineMap.lineMap_apply]
    change (t • (q - p) + p) - c = _
    exact add_sub_assoc _ _ _
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, hv]
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (p - c) (q - p)]
  ring

lemma boundary_root {p q c : Plane} {r t : ℝ} (hpq : p ≠ q)
    (ht : t ∈ Icc (0 : ℝ) 1) (he : dist (AffineMap.lineMap p q t) c = r) :
    t ∈ boundaryParameters p q c r := by
  let A := inner ℝ (q - p) (q - p)
  let B := inner ℝ (q - p) (p - c)
  let C := inner ℝ (p - c) (p - c) - r ^ 2
  let D := B ^ 2 - A * C
  have hA : A ≠ 0 := by
    dsimp only [A]
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))
  have hp : A * t ^ 2 + 2 * B * t + C = 0 := by
    have h := dist_poly p q c t
    rw [he] at h
    dsimp only [A, B, C]
    linarith
  have hD : (A * t + B) ^ 2 = D := by
    dsimp only [D]
    linear_combination A * hp
  have hD' : 0 ≤ D := hD ▸ sq_nonneg _
  have hs := Real.sq_sqrt hD'
  have hf : (A * t + B - Real.sqrt D) * (A * t + B + Real.sqrt D) = 0 := by
    linear_combination hD - hs
  unfold boundaryParameters
  change t ∈ (if A = 0 ∨ D < 0 then ∅ else
    ({(-B - Real.sqrt D) / A, (-B + Real.sqrt D) / A} : Finset ℝ).filter
      (fun u => 0 ≤ u ∧ u ≤ 1))
  rw [if_neg (not_or_intro hA (not_lt.mpr hD'))]
  refine Finset.mem_filter.mpr ⟨?_, ht⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases mul_eq_zero.mp hf with h | h
  · right
    apply (eq_div_iff hA).mpr
    linarith
  · left
    apply (eq_div_iff hA).mpr
    linarith

lemma constant_coverage (p q c : Plane) (r x y : ℝ)
    (h : ∀ z ∈ uIcc x y, dist (AffineMap.lineMap p q z) c ≠ r) :
    dist (AffineMap.lineMap p q x) c ≤ r ↔ dist (AffineMap.lineMap p q y) c ≤ r := by
  let f := fun z : ℝ => dist (AffineMap.lineMap p q z) c
  have hv (z : ℝ) : AffineMap.lineMap p q z = z • (q - p) + p := by
    rw [AffineMap.lineMap_apply]
    rfl
  have hc : Continuous f := by
    dsimp only [f]
    simp only [hv]
    fun_prop
  have hn : ∀ z ∈ uIcc x y, f z ≠ r := h
  have same (s t : ℝ) (hs : f s ≤ r) (ht : ¬ f t ≤ r) (hst : uIcc s t = uIcc x y) : False := by
    have hr : r ∈ uIcc (f s) (f t) := by
      rw [uIcc_of_le (le_trans hs (le_of_not_ge ht))]
      exact ⟨hs, le_of_not_ge ht⟩
    obtain ⟨z, hz, he⟩ := intermediate_value_uIcc hc.continuousOn hr
    rw [hst] at hz
    exact hn z hz he
  change f x ≤ r ↔ f y ≤ r
  constructor
  · intro hx
    by_contra hy
    exact same x y hx hy rfl
  · intro hy
    by_contra hx
    exact same y x hy hx (uIcc_comm _ _)

lemma adjacent_gap (t : ℝ) (l : List ℝ) (a : ℝ)
    (hs : (a :: l).Pairwise (· ≤ ·)) (ha : a < t) (ht : t ∉ a :: l)
    (hb : ∃ b ∈ l, t < b) :
    ∃ x y, (x,y) ∈ (a :: l).zip l ∧ x < t ∧ t < y ∧
      ∀ z ∈ a :: l, ¬ (x < z ∧ z < y) := by
  induction l generalizing a with
  | nil => simp at hb
  | cons b l ih =>
    by_cases htb : t < b
    · refine ⟨a, b, by simp, ha, htb, ?_⟩
      intro z hz hz'
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (lt_irrefl _) hz'.1
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (lt_irrefl _) hz'.2
      have hh := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 z hz
      exact (not_lt_of_ge hh) hz'.2
    · have hbt : b < t := lt_of_le_of_ne (le_of_not_gt htb) (by
        intro h
        apply ht
        simp [h])
      have hbb : ∃ c ∈ l, t < c := by
        obtain ⟨c, hc, htc⟩ := hb
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (htb htc).elim
        · exact ⟨c, hc, htc⟩
      obtain ⟨x, y, hxy, hxt, hty, hg⟩ := ih b (List.pairwise_cons.mp hs).2 hbt
        (fun hh => ht (List.mem_cons_of_mem _ hh)) hbb
      refine ⟨x, y, by simp [hxy], hxt, hty, ?_⟩
      intro z hz hz'
      rcases List.mem_cons.mp hz with rfl | hz
      · have hx := (List.of_mem_zip hxy).1
        exact (not_lt_of_ge ((List.pairwise_cons.mp hs).1 x hx)) hz'.1
      · exact hg z hz hz'

lemma sample_spec {n : ℕ} (p q : Plane) (c : Fin n → Plane) (r : Fin n → ℝ) :
    (∀ t ∈ sampleParameters p q c r, t ∈ Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ sampleParameters p q c r, ∀ j,
      dist (AffineMap.lineMap p q t) (c j) ≤ r j ↔
        dist (AffineMap.lineMap p q u) (c j) ≤ r j := by
  let K := (Finset.univ : Finset (Fin n)).biUnion (fun j => boundaryParameters p q (c j) (r j))
  let F := insert (0 : ℝ) (insert 1 K)
  let ts := F.sort (fun x y => x ≤ y)
  let S := ts ++ (ts.zip (ts.drop 1)).map (fun uv => midpoint ℝ uv.1 uv.2)
  change (∀ t ∈ S, t ∈ Icc (0 : ℝ) 1) ∧ _
  have hmem (x : ℝ) : x ∈ ts ↔ x ∈ F := by simp [ts]
  have h0 : (0 : ℝ) ∈ ts := (hmem _).mpr (by simp [F])
  have h1 : (1 : ℝ) ∈ ts := (hmem _).mpr (by simp [F])
  have hrange (x : ℝ) (hx : x ∈ ts) : x ∈ Icc (0 : ℝ) 1 := by
    have hx' := (hmem _).mp hx
    change x ∈ insert 0 (insert 1 K) at hx'
    rcases Finset.mem_insert.mp hx' with rfl | hx'
    · simp
    rcases Finset.mem_insert.mp hx' with rfl | hx'
    · simp
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx'
    exact boundary_range hj
  have hbmem (z : ℝ) (j : Fin n) (h : z ∈ boundaryParameters p q (c j) (r j)) : z ∈ ts :=
    (hmem _).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)))
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hrange t ht
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hx, hy⟩ := List.of_mem_zip hxy
    obtain ⟨hx0, hx1⟩ := hrange x hx
    obtain ⟨hy0, hy1⟩ := hrange y (List.mem_of_mem_drop hy)
    have he := midpoint_add_self ℝ x y
    exact ⟨by linarith, by linarith⟩
  · intro t ht
    change ∃ u ∈ S, _
    by_cases hpq : p = q
    · refine ⟨0, List.mem_append.mpr (Or.inl h0), ?_⟩
      subst q
      simp
    by_cases hts : t ∈ ts
    · exact ⟨t, List.mem_append.mpr (Or.inl hts), fun _ => Iff.rfl⟩
    have hs : ts.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    obtain ⟨x,y,hxy,hxt,hty,hgap⟩ : ∃ x y, (x,y) ∈ ts.zip (ts.drop 1) ∧ x < t ∧ t < y ∧
        ∀ z ∈ ts, ¬ (x < z ∧ z < y) := by
      cases e : ts with
      | nil => simp [e] at h0
      | cons a l =>
        rw [e] at h0 h1 hs hts
        have ha0 : a ≤ 0 := by
          rcases List.mem_cons.mp h0 with rfl | h
          · exact le_rfl
          · exact (List.pairwise_cons.mp hs).1 _ h
        have ha : a < t := lt_of_le_of_ne (ha0.trans ht.1) (by
          intro h
          exact hts (by simp [h]))
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
          intro h
          exact hts (h.symm ▸ h1))
        have h1' : (1 : ℝ) ∈ l := by
          rcases List.mem_cons.mp h1 with h | h
          · linarith
          · exact h
        exact adjacent_gap t l a hs ha hts ⟨1, h1', ht1⟩
    let u := midpoint ℝ x y
    refine ⟨u, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(x,y),hxy,rfl⟩)), ?_⟩
    have he : u + u = x + y := midpoint_add_self ℝ x y
    have hxu : x < u := by linarith
    have huy : u < y := by linarith
    obtain ⟨hx,hy⟩ := List.of_mem_zip hxy
    have hx0 := (hrange x hx).1
    have hy1 := (hrange y (List.mem_of_mem_drop hy)).2
    intro j
    apply constant_coverage
    intro z hz hz'
    change z ∈ Icc (min t u) (max t u) at hz
    have hxz : x < z := (lt_min hxt hxu).trans_le hz.1
    have hzy : z < y := hz.2.trans_lt (max_lt hty huy)
    have hz01 : z ∈ Icc (0 : ℝ) 1 := ⟨hx0.trans hxz.le, hzy.le.trans hy1⟩
    exact hgap z (hbmem z j (boundary_root hpq hz01 hz')) ⟨hxz, hzy⟩

end OMADisks

open OMADisks

theorem OMA.solution : type_of% @OMA.S_mo_339758.main := by
  intro m n a b c r hr
  let xs := (List.ofFn (fun i : Fin m => i)).flatMap (fun i =>
    (sampleParameters (a i) (b i) c r).map (fun t => AffineMap.lineMap (a i) (b i) t))
  let mask := fun x : Plane => (Finset.univ : Finset (Fin n)).filter (fun j => dist x (c j) ≤ r j)
  let ms := (xs.map mask).filter (fun M => decide (0 < M.card))
  let C := fun s : Finset (Fin n) => (⋃ i, segment ℝ (a i) (b i)) ∩ (⋃ j ∈ s, Metric.closedBall (c j) (r j))
  let U : Finset (Fin n) := Finset.univ
  have hmask (x : Plane) (j : Fin n) : j ∈ mask x ↔ dist x (c j) ≤ r j := by simp [mask]
  have hms (M : Finset (Fin n)) : M ∈ ms ↔ ∃ x ∈ xs, mask x = M ∧ M.Nonempty := by
    simp only [ms, List.mem_filter, List.mem_map, decide_eq_true_eq, Finset.card_pos]
    aesop
  have hxs (x : Plane) : x ∈ xs ↔ ∃ i t, t ∈ sampleParameters (a i) (b i) c r ∧
      AffineMap.lineMap (a i) (b i) t = x := by simp [xs]
  have hC (s : Finset (Fin n)) (x : Plane) : x ∈ C s ↔
      (∃ i, x ∈ segment ℝ (a i) (b i)) ∧ ∃ j ∈ s, dist x (c j) ≤ r j := by simp [C]
  have hU : Hits ms U := by
    intro M hM
    obtain ⟨x, hx, he, j, hj⟩ := (hms M).mp hM
    exact ⟨j, hj, Finset.mem_univ _⟩
  have hcover (s : Finset (Fin n)) : Hits ms s ↔ C s = C U := by
    constructor
    · intro h
      ext x
      rw [hC, hC]
      constructor
      · rintro ⟨hx, j, _, hj⟩
        exact ⟨hx, j, Finset.mem_univ _, hj⟩
      · rintro ⟨⟨i, hi⟩, j, _, hj⟩
        rw [segment_eq_image_lineMap] at hi
        obtain ⟨t, ht, rfl⟩ := hi
        obtain ⟨u, hu, hrs⟩ := (sample_spec (a i) (b i) c r).2 t ht
        let y := AffineMap.lineMap (a i) (b i) u
        have hym : j ∈ mask y := (hmask y j).mpr ((hrs j).mp hj)
        have hyxs : y ∈ xs := (hxs y).mpr ⟨i, u, hu, rfl⟩
        obtain ⟨k, hkm, hks⟩ := h (mask y) ((hms _).mpr ⟨y, hyxs, rfl, j, hym⟩)
        exact ⟨⟨i, lineMap_mem_segment ℝ _ _ ht⟩, k, hks, (hrs k).mpr ((hmask y k).mp hkm)⟩
    · intro h M hM
      obtain ⟨x, hx, rfl, j, hj⟩ := (hms M).mp hM
      obtain ⟨i, t, ht, rfl⟩ := (hxs x).mp hx
      have ht01 := (sample_spec (a i) (b i) c r).1 t ht
      have hxU := (hC U _).mpr ⟨⟨i, lineMap_mem_segment ℝ _ _ ht01⟩, j,
        Finset.mem_univ _, (hmask _ _).mp hj⟩
      rw [← h] at hxU
      obtain ⟨_, k, hks, hk⟩ := (hC s _).mp hxU
      exact ⟨k, (hmask _ _).mpr hk, hks⟩
  obtain ⟨hf, _, ho⟩ := search_spec ms (n + 1) ∅ U hU (by simp)
  change C (searchHittingSet ms (n + 1) ∅ U) = C U ∧
    ∀ t, C t = C U → (searchHittingSet ms (n + 1) ∅ U).card ≤ t.card
  exact ⟨(hcover _).mp hf, fun t ht => ho t (Finset.empty_subset _) ((hcover t).mpr ht)⟩
