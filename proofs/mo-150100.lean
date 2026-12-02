import OMAStatements.S_mo_150100

open Set Filter Function MeasureTheory
open scoped Topology NNReal BigOperators
namespace OMA
abbrev P150 := EuclideanSpace ℝ (Fin 2)
abbrev B150 := ℕ → Bool
abbrev D150 := Set.Icc (-1 : ℝ) 1

lemma geo150 : HasSum (fun n : ℕ => (1/2 : ℝ)^n) 2 := by
  have h := hasSum_geometric_of_norm_lt_one (ξ := (1/2 : ℝ)) (by norm_num)
  norm_num at h
  exact h

lemma sumabs150 {f b : ℕ → ℝ} (hb : Summable b) (hf : ∀ n, |f n| ≤ b n) :
    Summable f ∧ |∑' n, f n| ≤ ∑' n, b n := by
  have hs : Summable (fun n => ‖f n‖) := hb.of_nonneg_of_le (fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hf)
  exact ⟨hs.of_norm, (by simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (by simpa only [Real.norm_eq_abs] using hf) hb))⟩

lemma choose150 {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ Summable w ∧ (∑' j, w j) ≤ 1 ∧
      ∀ n, (∑' j, w (j+n)) ≤ a n := by
  let m : ℕ → ℝ := Nat.rec (min 1 (a 0)) (fun n x => min x (a (n+1)))
  have hm0 : ∀ n, 0 < m n := by
    intro n
    induction n with
    | zero => exact lt_min (by norm_num) (ha 0)
    | succ n ih => exact lt_min ih (ha _)
  have hm : Antitone m := antitone_nat_of_succ_le fun n => min_le_left _ _
  have hma (n : ℕ) : m n ≤ a n := by cases n <;> exact min_le_right _ _
  have hm1 (n : ℕ) : m n ≤ 1 := (hm (Nat.zero_le _)).trans (min_le_left _ _)
  let w := fun n => m n * (1/2 : ℝ) ^ (n+1)
  have hgeom : HasSum (fun n : ℕ => (1/2 : ℝ) ^ (n+1)) 1 := by
    simpa only [← pow_succ', show (1/2 : ℝ)*2 = 1 by norm_num] using geo150.mul_left (1/2 : ℝ)
  have hwpos (n : ℕ) : 0 < w n := mul_pos (hm0 _) (by positivity)
  have hwb (n : ℕ) : w n ≤ (1/2 : ℝ) ^ (n+1) := by
    simpa [w] using mul_le_mul_of_nonneg_right (hm1 n) (show (0:ℝ) ≤ (1/2)^(n+1) by positivity)
  have hws : Summable w := hgeom.summable.of_nonneg_of_le (fun n => (hwpos n).le) hwb
  refine ⟨w, hwpos, hws, ?_, ?_⟩
  · rw [← hgeom.tsum_eq]
    exact hws.tsum_le_tsum hwb hgeom.summable
  · intro n
    have H := (hgeom.mul_left (a n)).summable
    have hb (j : ℕ) : w (j+n) ≤ a n * (1/2 : ℝ) ^ (j+1) := by
      have hbase : m (j+n) ≤ a n := (hm (by omega)).trans (hma n)
      have hp : (1/2 : ℝ) ^ (j+n+1) ≤ (1/2 : ℝ) ^ (j+1) := by
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
        omega
      exact mul_le_mul hbase hp (by positivity) (ha n).le
    have hs := H.of_nonneg_of_le (fun j => (hwpos (j+n)).le) hb
    exact (hs.tsum_le_tsum hb H).trans (by rw [(hgeom.mul_left (a n)).tsum_eq, mul_one])

lemma grids150 (a : ℝ) (ha : 0 < a) : ∃ G : Finset ℝ,
    ∀ x ∈ Icc (-3 : ℝ) 3, ∃ c ∈ G, |x-c| ≤ a := by
  classical
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).elim_finite_subcover
    (fun x : ℝ => Metric.ball x a) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self ha⟩)
  refine ⟨G, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hG hx)
  obtain ⟨hG', hc'⟩ := mem_iUnion.1 hc
  exact ⟨c, hG', (by simpa only [Metric.mem_ball, Real.dist_eq] using hc' : |x-c| < a).le⟩

noncomputable def eps150 (m : ℕ → ℕ) (k : ℕ) : ℝ := (1/2)^m k
lemma epsbound150 {m : ℕ → ℕ} (hm : StrictMono m) (k l : ℕ) :
    eps150 m (l+k) ≤ eps150 m k * (1/2 : ℝ)^l := by
  rw [eps150, eps150, ← pow_add]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  induction l with
  | zero => simp
  | succ l ih => have hh := hm (show l+k < l+1+k by omega); omega

noncomputable def term150 (q : ℕ → D150 → ℝ) (mask : ℕ → B150)
    (j : ℕ) (b : Bool) (r : D150) (k : ℕ) : ℝ :=
  if b = mask k j then 0 else (if b then 1 else -1) * (q (k+1) r - q k r)
noncomputable def split150 (q : ℕ → D150 → ℝ) (mask : ℕ → B150)
    (j : ℕ) (b : Bool) (r : D150) : ℝ := ∑' k, term150 q mask j b r k

lemma term_bound150 {m : ℕ → ℕ} (hm : StrictMono m) {q : ℕ → D150 → ℝ}
    (hq : ∀ k r, |q k r - r| ≤ eps150 m k) (mask : ℕ → B150)
    (j : ℕ) (b : Bool) (r : D150) (k : ℕ) : |term150 q mask j b r k| ≤ 2 * eps150 m k := by
  have hpos : 0 ≤ eps150 m k := by unfold eps150; positivity
  have he : eps150 m (k+1) ≤ eps150 m k := by
    unfold eps150
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm (by omega : k < k+1)).le
  have hd : |q (k+1) r - q k r| ≤ 2 * eps150 m k := by
    rw [show q (k+1) r - q k r = (q (k+1) r - r) + -(q k r - r) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith [hq (k+1) r, hq k r]
  unfold term150
  split_ifs <;> simp only [abs_zero, one_mul, neg_one_mul, abs_neg] <;> linarith

lemma split_tail150 {m : ℕ → ℕ} (hm : StrictMono m) {q : ℕ → D150 → ℝ}
    (hq : ∀ k r, |q k r - r| ≤ eps150 m k) (mask : ℕ → B150)
    (j : ℕ) (b : Bool) (r : D150) (k : ℕ) :
    Summable (fun l => term150 q mask j b r (l+k)) ∧
    |∑' l, term150 q mask j b r (l+k)| ≤ 4 * eps150 m k := by
  have hgeom := geo150.mul_left (2 * eps150 m k)
  have hh : ∀ l, |term150 q mask j b r (l+k)| ≤ (2 * eps150 m k) * (1/2 : ℝ)^l := by
    intro l
    exact (term_bound150 hm hq _ _ _ _ _).trans (by linarith [epsbound150 hm k l])
  rw [← show (2 * eps150 m k) * 2 = 4 * eps150 m k by ring, ← hgeom.tsum_eq]
  exact sumabs150 hgeom.summable hh

lemma split_eq150 {m : ℕ → ℕ} (hm : StrictMono m) {q : ℕ → D150 → ℝ}
    (hq : ∀ k r, |q k r - r| ≤ eps150 m k) (hqzero : ∀ r, q 0 r = 0)
    (mask : ℕ → B150) (j : ℕ) (r : D150) : split150 q mask j true r - split150 q mask j false r = r := by
  have hT (b : Bool) : Summable (term150 q mask j b r) := (split_tail150 hm hq mask j b r 0).1
  have hlim : Tendsto (fun k => q k r) atTop (𝓝 (r : ℝ)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (h.comp hm.tendsto_atTop)
    simpa only [Real.dist_eq, eps150, Function.comp_apply] using hq k r
  rw [split150, split150, ← (hT true).tsum_sub (hT false)]
  have he : ∀ k, term150 q mask j true r k - term150 q mask j false r k = q (k+1) r - q k r := by
    intro k
    cases hk : mask k j <;> simp [term150, hk]
  simp_rw [he]
  have hs := ((hT true).sub (hT false)).congr he
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  have htel (n : ℕ) : (∑ k ∈ Finset.range n, (q (k+1) r - q k r)) = q n r := by
    induction n with
    | zero => simp [hqzero]
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  simpa only [htel] using hlim

lemma split_freeze150 {m : ℕ → ℕ} (hm : StrictMono m) {q : ℕ → D150 → ℝ}
    (hq : ∀ k r, |q k r - r| ≤ eps150 m k) (mask : ℕ → B150)
    (j k : ℕ) (r : D150) :
    |split150 q mask j (mask k j) r - ∑ l ∈ Finset.range k, term150 q mask j (mask k j) r l| ≤
      4 * eps150 m (k+1) := by
  let f := term150 q mask j (mask k j) r
  have hs : Summable f := (split_tail150 hm hq mask j (mask k j) r 0).1
  have hf : f k = 0 := by simp [f, term150]
  change |(∑' l, f l) - ∑ l ∈ Finset.range k, f l| ≤ _
  rw [← hs.sum_add_tsum_nat_add (k+1), Finset.sum_range_succ, hf, add_zero, add_sub_cancel_left]
  exact (split_tail150 hm hq mask j (mask k j) r (k+1)).2

def word150 (k : ℕ) : List Bool := (Encodable.decode (α := List Bool) k).getD []
def mask150 (k j : ℕ) : Bool := (word150 k).getD j false
def code150 {n : ℕ} (p : Fin n → Bool) : ℕ := Encodable.encode (List.ofFn p)
@[simp] lemma word_code150 {n : ℕ} (p : Fin n → Bool) : word150 (code150 p) = List.ofFn p := by simp [word150, code150]
lemma mask_code150 {n : ℕ} (p : Fin n → Bool) (j : Fin n) : mask150 (code150 p) j = p j := by
  rw [mask150, word_code150, List.getD_eq_getElem _ _ (by simpa using j.isLt)]
  simp

lemma schedule150 (T : ℕ → ℕ → ℝ) (hT : ∀ k l, 0 < T k l) :
    ∃ m : ℕ → ℕ, m 0 = 0 ∧ StrictMono m ∧ ∀ k, (1/2 : ℝ)^(m (k+1)) ≤ T k (m k) := by
  have h : ∀ k l, ∃ d, l < d ∧ (1/2 : ℝ)^d ≤ T k l := by
    intro k l
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (hT k l) (by norm_num : (1/2:ℝ) < 1)
    refine ⟨max n (l+1), by omega, ?_⟩
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left n (l+1))).trans hn.le
  choose d hdl hdp using h
  let m : ℕ → ℕ := Nat.rec 0 (fun k l => d k l)
  exact ⟨m, rfl, strictMono_nat_of_lt_succ fun k => hdl k (m k), fun k => hdp k (m k)⟩

lemma finite_centers150 (J : Finset ℝ) (n k : ℕ) (C : (ℕ → ℕ → ℝ) → ℝ)
    (hC : ∀ u v, (∀ j < n, ∀ l ≤ k, u j l = v j l) → C u = C v) :
    ∃ G : Finset ℝ, G.card ≤ (J.card ^ (k+1)) ^ n ∧
      ∀ u, (∀ j < n, ∀ l ≤ k, u j l ∈ J) → C u ∈ G := by
  classical
  let D := Fin n → Fin (k+1) → ↥J
  let ext : D → ℕ → ℕ → ℝ := fun f j l => if hj : j < n then
    if hl : l < k+1 then (f ⟨j,hj⟩ ⟨l,hl⟩ : ℝ) else 0 else 0
  refine ⟨Finset.univ.image (fun f : D => C (ext f)), ?_, ?_⟩
  · apply Finset.card_image_le.trans
    simp [D]
  · intro u hu
    let f : D := fun j l => ⟨u j l, hu j j.isLt l (by omega)⟩
    apply Finset.mem_image.2
    refine ⟨f, Finset.mem_univ _, hC _ _ ?_⟩
    intro j hj l hl
    simp [ext, f, hj, hl]

noncomputable def H150 (w : ℕ → ℝ) (F : ℕ → Bool → D150 → ℝ) (x : B150) (r : ℕ → D150) : ℝ :=
  ∑' j, w j * F j (x j) (r j)

lemma horizontal150 (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hws : Summable w) (hw1 : (∑' j, w j) ≤ 1)
    (F : ℕ → Bool → D150 → ℝ) (hF : ∀ j b r, |F j b r| ≤ 4) :
    ∀ x : B150, ∀ r : ℕ → D150, Summable (fun j => w j * F j (x j) (r j)) ∧ |H150 w F x r| ≤ 4 := by
  intro x r
  have h := sumabs150 (f := fun j => w j * F j (x j) (r j)) (b := fun j => w j * 4) (hws.mul_right 4)
    (fun j => by rw [abs_mul, abs_of_nonneg (hw j)]; exact mul_le_mul_of_nonneg_left (hF _ _ _) (hw j))
  exact ⟨h.1, h.2.trans (by rw [hws.tsum_mul_right]; linarith)⟩

lemma apr150 : ∃ (J : ℕ → Finset ℝ) (Q : ℕ → D150 → ℝ), Monotone J ∧
    (∀ m r, Q m r ∈ J m ∧ |Q m r - r| ≤ (1/2 : ℝ)^m) ∧ (∀ r, Q 0 r = 0) := by
  classical
  choose G hG using fun m : ℕ => grids150 ((1/2)^m) (by positivity)
  let J (m : ℕ) := insert 0 ((Finset.range (m+1)).biUnion G)
  have hJ : Monotone J := by
    intro n m h j hj
    simp only [J, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range] at hj ⊢
    rcases hj with h' | ⟨k,hk,hm⟩
    · exact Or.inl h'
    · exact Or.inr ⟨k, by omega, hm⟩
  have h : ∀ m (r : D150), ∃ c ∈ J m, |c-r| ≤ (1/2 : ℝ)^m ∧ (m=0 → c=0) := by
    intro m r
    by_cases hm : m=0
    · subst m
      refine ⟨0, by simp [J], ?_, by simp⟩
      rw [pow_zero, zero_sub, abs_neg, abs_le]
      exact r.property
    · obtain ⟨c,hc,hcr⟩ := hG m r (by have hr := r.property; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      refine ⟨c, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨m, by simp, hc⟩), ?_, by simp [hm]⟩
      simpa only [abs_sub_comm] using hcr
  choose Q hQ hQa hQ0 using h
  exact ⟨J,Q,hJ,fun m r => ⟨hQ m r, hQa m r⟩, fun r => hQ0 0 r rfl⟩

lemma min150 (q : ∀ n, (Fin n → Bool) → ℝ) (hq : ∀ n p, 0 < q n p) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ n p, a n ≤ q n p := by
  classical
  have h (n : ℕ) : ∃ b, 0 < b ∧ ∀ p, b ≤ q n p := by
    obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ (q n) Finset.univ_nonempty
    exact ⟨q n p, hq _ _, fun t => hp _ (Finset.mem_univ _)⟩
  choose a ha hb using h
  exact ⟨a,ha,hb⟩

set_option maxHeartbeats 800000 in
lemma carrier150 : ∃ (w : ℕ → ℝ) (F : ℕ → Bool → D150 → ℝ)
    (R : ∀ n, (Fin n → Bool) → ℝ) (G : ∀ n, (Fin n → Bool) → Finset ℝ),
    (∀ j, 0 < w j) ∧ Summable w ∧ (∑' j, w j) ≤ 1 ∧
    (∀ j b r, |F j b r| ≤ 4) ∧ (∀ j r, F j true r - F j false r = r) ∧
    (∀ n p, 0 < R n p) ∧ (∀ n, (∑ p, ((G n p).card : ℝ) * R n p) ≤ (1/2 : ℝ)^n) ∧
    ∀ n x r, ∃ c ∈ G n (fun j => x j), |H150 w F x r - c| ≤ R n (fun j => x j) := by
  classical
  obtain ⟨J,Q,hJ,hQ,hQ0⟩ := apr150
  let N (k : ℕ) := (word150 k).length
  let M (k l : ℕ) := ((J l).card^(k+1))^(N k)
  let T (k l : ℕ) := (1/2 : ℝ)^(N k) / (8 * (Fintype.card (Fin (N k) → Bool) : ℝ) * ((M k l : ℝ)+1))
  obtain ⟨m,hm0,hm,hmT⟩ := schedule150 T (fun k l => by dsimp [T]; positivity)
  let q := fun k => Q (m k)
  have hq (k : ℕ) (r : D150) : |q k r - r| ≤ eps150 m k := (hQ _ _).2
  have hq0 (r : D150) : q 0 r = 0 := by simp [q,hm0,hQ0]
  let E (n : ℕ) (p : Fin n → Bool) := eps150 m (code150 p+1)
  have hE (n : ℕ) (p : Fin n → Bool) : 0 < E n p := by dsimp [E,eps150]; positivity
  obtain ⟨a,ha,haE⟩ := min150 E hE
  obtain ⟨w,hw,hws,hw1,hwt⟩ := choose150 ha
  let F := split150 q mask150
  have hF (j : ℕ) (b : Bool) (r : D150) : |F j b r| ≤ 4 := by
    simpa [F, split150, eps150, hm0] using (split_tail150 hm hq mask150 j b r 0).2
  let C (n k : ℕ) (u : ℕ → ℕ → ℝ) := ∑ j ∈ Finset.range n,
    w j * ∑ l ∈ Finset.range k, term150 (fun i _ => u j i) mask150 j (mask150 k j) ⟨0,by norm_num,by norm_num⟩ l
  have hC (n k : ℕ) (u v : ℕ → ℕ → ℝ) (h : ∀ j < n, ∀ l ≤ k, u j l = v j l) : C n k u = C n k v := by
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    simp only [Finset.mem_range] at hj hl
    simp only [term150, h j hj l hl.le, h j hj (l+1) (by omega)]
  choose GG hGc hGm using fun n k => finite_centers150 (J (m k)) n k (C n k) (hC n k)
  let G (n : ℕ) (p : Fin n → Bool) := GG n (code150 p)
  let R (n : ℕ) (p : Fin n → Bool) := 8 * E n p
  refine ⟨w,F,R,G,hw,hws,hw1,hF,split_eq150 hm hq hq0 mask150,fun n p => mul_pos (by norm_num) (hE n p),?_,?_⟩
  · intro n
    have hb (p : Fin n → Bool) : ((G n p).card : ℝ) * R n p ≤ (1/2 : ℝ)^n / (Fintype.card (Fin n → Bool) : ℝ) := by
      let k := code150 p
      have hk : N k = n := by simp [N,k]
      have hcard : (G n p).card ≤ M k (m k) := by dsimp [G,M]; rw [hk]; exact hGc n k
      have hpri : E n p ≤ T k (m k) := hmT k
      have hb : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := by positivity
      calc
        ((G n p).card : ℝ) * R n p ≤ ((M k (m k) : ℝ)+1) * (8*T k (m k)) := by
          have hc : ((G n p).card : ℝ) ≤ (M k (m k) : ℝ)+1 := by exact_mod_cast hcard.trans (Nat.le_succ _)
          exact mul_le_mul hc (mul_le_mul_of_nonneg_left hpri (by norm_num)) (mul_nonneg (by norm_num) (hE n p).le) (by positivity)
        _ = _ := by dsimp [T]; rw [hk]; field_simp
    refine (Finset.sum_le_sum (fun p _ => hb p)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp <;> norm_num
  · intro n x r
    let p : Fin n → Bool := fun j => x j
    let k := code150 p
    let u : ℕ → ℕ → ℝ := fun j l => q l (r j)
    refine ⟨C n k u, hGm n k u (fun j _ l hl => hJ (hm.monotone hl) (hQ _ _).1), ?_⟩
    change |H150 w F x r - C n k u| ≤ 8 * E n p
    have hxe : ∀ j < n, x j = mask150 k j := fun j hj => (mask_code150 p ⟨j,hj⟩).symm
    let f : ℕ → ℝ := fun j => w j * F j (x j) (r j)
    let g : ℕ → ℝ := fun j => w j * ∑ l ∈ Finset.range k, term150 q mask150 j (mask150 k j) (r j) l
    have hs : Summable f := (horizontal150 w (fun j => (hw j).le) hws hw1 F hF x r).1
    have hwts : Summable (fun j => w (j+n)) := (summable_nat_add_iff n).2 hws
    have heq : C n k u = ∑ j ∈ Finset.range n, g j := rfl
    have hpref : |∑ j ∈ Finset.range n, (f j - g j)| ≤ 4 * E n p := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ Finset.range n, w j * (4 * E n p) := by
          apply Finset.sum_le_sum
          intro j hj
          have hxj := hxe j (Finset.mem_range.1 hj)
          dsimp [f,g]
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw j).le]
          apply mul_le_mul_of_nonneg_left _ (hw j).le
          rw [hxj]
          exact split_freeze150 hm hq mask150 j k (r j)
        _ = (∑ j ∈ Finset.range n, w j) * (4 * E n p) := by rw [Finset.sum_mul]
        _ ≤ _ := by
          have hb := (hws.sum_le_tsum (Finset.range n) (fun j _ => (hw j).le)).trans hw1
          nlinarith [mul_nonneg (sub_nonneg.2 hb) (hE n p).le]
    have htail : |∑' j, f (j+n)| ≤ 4 * E n p := by
      have hb := (sumabs150 (hwts.mul_right 4) (f := fun j => f (j+n)) (fun j => by
        dsimp [f]; rw [abs_mul, abs_of_nonneg (hw _).le]; exact mul_le_mul_of_nonneg_left (hF _ _ _) (hw _).le)).2
      rw [hwts.tsum_mul_right] at hb
      linarith [(hwt n).trans (haE n p)]
    change |(∑' j, f j) - C n k u| ≤ _
    rw [← hs.sum_add_tsum_nat_add n, heq, add_sub_right_comm, ← Finset.sum_sub_distrib]
    exact (abs_add_le _ _).trans (by linarith)

noncomputable def pt150 (x y : ℝ) : P150 := WithLp.toLp 2 ![x,y]
@[simp] lemma pt150_zero (x y : ℝ) : pt150 x y 0 = x := rfl
@[simp] lemma pt150_one (x y : ℝ) : pt150 x y 1 = y := rfl
lemma pt150_dist (x y a b : ℝ) : dist (pt150 x y) (pt150 a b) ≤ |x-a| + |y-b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [pt150_zero, pt150_one, Real.dist_eq]
  apply Real.sqrt_le_iff.2
  exact ⟨by positivity, by nlinarith [mul_nonneg (abs_nonneg (x-a)) (abs_nonneg (y-b))]⟩

lemma pt150_segment {a x b y : ℝ} (h : x ∈ Icc a b) : pt150 x y ∈ segment ℝ (pt150 a y) (pt150 b y) := by
  rw [segment_eq_image_lineMap]
  rcases lt_or_eq_of_le (h.1.trans h.2) with hab | hab
  · refine ⟨(x-a)/(b-a), ⟨div_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 hab.le), ?_⟩, ?_⟩
    · exact (div_le_iff₀ (sub_pos.2 hab)).2 (by linarith [h.2])
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module, pt150] <;> field_simp <;> ring
  · have hx : x = a := by linarith [h.1,h.2]
    exact ⟨0, by simp, by simp [hx]⟩

lemma continuous_pair150 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => pt150 (f x) (g x)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg

lemma glue150 {E : Type*} [MetricSpace E] {f g : ℝ → E} (hf : LipschitzWith 1 f)
    (hg : LipschitzWith 1 g) (t : ℝ) (ht : f t = g t) :
    LipschitzWith 1 (fun x => if x ≤ t then f x else g x) := by
  apply LipschitzWith.of_dist_le_mul
  simp only [NNReal.coe_one, one_mul]
  suffices h : ∀ x y : ℝ, x ≤ y →
      dist (if x ≤ t then f x else g x) (if y ≤ t then f y else g y) ≤ dist x y by
    intro x y
    rcases le_total x y with hxy | hyx
    · exact h x y hxy
    · rw [dist_comm x y, dist_comm (if x ≤ t then f x else g x)]
      exact h y x hyx
  intro x y hxy
  by_cases hy : y ≤ t
  · simpa [hy, hxy.trans hy] using hf.dist_le_mul x y
  by_cases hx : x ≤ t
  · simp only [hx, hy, if_true, if_false]
    apply (dist_triangle (f x) (f t) (g y)).trans
    have h1 := hf.dist_le_mul x t
    have h2 := hg.dist_le_mul t y
    rw [ht] at h1 ⊢
    simp only [NNReal.coe_one, one_mul] at h1 h2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxy)]
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hx)] at h1
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (le_of_not_ge hy))] at h2
    linarith
  · simpa [hx, hy] using hg.dist_le_mul x y

lemma lcomp150 {E : Type*} [MetricSpace E] {f : ℝ → E} {g : ℝ → ℝ}
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) : LipschitzWith 1 (fun x => f (g x)) := by
  apply LipschitzWith.mk_one
  intro x y
  have hx : dist (f (g x)) (f (g y)) ≤ dist (g x) (g y) := by simpa using hf.dist_le_mul (g x) (g y)
  exact hx.trans (by simpa using hg.dist_le_mul x y)

lemma addseg150 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : LipschitzWith 1 f) {L t : ℝ} (ht : t ∈ Icc 0 L) (b : E) :
    ∃ g : ℝ → E, LipschitzWith 1 g ∧ f '' Icc 0 L ∪ segment ℝ (f t) b ⊆
      g '' Icc 0 (L + 2 * dist (f t) b) := by
  let a := f t
  let d := dist a b
  have hd : 0 ≤ d := dist_nonneg
  rcases eq_or_lt_of_le hd with he | hp
  · have hb : a = b := dist_eq_zero.mp he.symm
    refine ⟨f, hf, ?_⟩
    have hds : dist (f t) b = 0 := he.symm
    rw [hds, mul_zero, add_zero]
    refine union_subset Subset.rfl ?_
    change segment ℝ a b ⊆ _
    rw [← hb, segment_same]
    exact singleton_subset_iff.2 (mem_image_of_mem f ht)
  let m : ℝ → E := fun s => a + ((s - t) / d) • (b - a)
  have hm : LipschitzWith 1 m := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hd' : ‖b - a‖ = d := by rw [← dist_eq_norm, dist_comm]
    simp only [m, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, hd', NNReal.coe_one, one_mul]
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hp, div_mul_cancel₀ _ hp.ne']
  have hmt : m t = a := by simp [m]
  have href : LipschitzWith 1 (fun s => 2 * (t + d) - s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
  let g₁ : ℝ → E := fun s => if s ≤ t then f s else m s
  have hg₁ : LipschitzWith 1 g₁ := glue150 hf hm t hmt.symm
  let g₂ : ℝ → E := fun s => if s ≤ t + d then g₁ s else m (2 * (t + d) - s)
  have hg₂ : LipschitzWith 1 g₂ := by
    apply glue150 hg₁ (lcomp150 hm href)
    have ht' : ¬ t + d ≤ t := by linarith
    simp only [g₁, ht', if_false]
    congr 1 <;> ring
  let g : ℝ → E := fun s => if s ≤ t + 2*d then g₂ s else f (s - 2*d)
  have hg : LipschitzWith 1 g := by
    have hshift : LipschitzWith 1 (fun s : ℝ => s - 2*d) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp [Real.dist_eq]
    apply glue150 hg₂ (lcomp150 hf hshift)
    have ht' : ¬ t + 2*d ≤ t + d := by linarith
    simp only [g₂, ht', if_false, add_sub_cancel_right]
    have heq : 2*(t+d) - (t + 2*d) = t := by ring
    rw [heq, hmt]
  refine ⟨g, hg, union_subset ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    by_cases hst : s ≤ t
    · refine ⟨s, ⟨hs.1, by dsimp [d,a] at *; linarith [hs.2]⟩, ?_⟩
      have h1 : s ≤ t + 2*d := by linarith
      have h2 : s ≤ t + d := by linarith
      simp [g, g₂, g₁, hst, h1, h2]
    · refine ⟨s + 2*d, ⟨by linarith [hs.1], ?_⟩, ?_⟩
      · change s + 2*d ≤ L + 2*d
        linarith [hs.2]
      have h1 : ¬ s + 2*d ≤ t + 2*d := by simpa using hst
      simp [g, h1]
  · intro x hx
    have hx' : x ∈ segment ℝ a b := hx
    rw [segment_eq_image_lineMap] at hx'
    obtain ⟨s, hs, rfl⟩ := hx'
    have h0 := hs.1
    have h1 := hs.2
    have hsd : 0 ≤ s*d := mul_nonneg h0 hd
    have hsD : s*d ≤ d := by nlinarith
    refine ⟨t+s*d, ⟨by linarith [ht.1], ?_⟩, ?_⟩
    · change t+s*d ≤ L+2*d
      linarith [ht.2]
    have h₂ : t+s*d ≤ t+2*d := by linarith
    have h₁ : t+s*d ≤ t+d := by linarith
    have heq : m (t+s*d) = AffineMap.lineMap a b s := by
      simp [m, hp.ne', AffineMap.lineMap_apply_module, smul_sub, sub_smul]
      abel
    change g (t+s*d) = AffineMap.lineMap a b s
    rw [show g (t+s*d) = g₁ (t+s*d) by simp [g,g₂,h₂,h₁]]
    by_cases h₀ : t+s*d ≤ t
    · have hs0 : s = 0 := by nlinarith
      simp [hs0, g₁, a]
    · simpa only [g₁, h₀, if_false] using heq

lemma tour_fin150 {ι : Type*} (I : Finset ι) (A : ι → Set P150) (c : ι → ℝ) (S : Set P150)
    (h : ∀ i ∈ I, ∀ (L : ℝ) (f : ℝ → P150), LipschitzWith 1 f → S ⊆ f '' Icc 0 L →
        ∃ g : ℝ → P150, LipschitzWith 1 g ∧ (f '' Icc 0 L ∪ A i) ⊆ g '' Icc 0 (L+c i))
    (L : ℝ) (f : ℝ → P150) (hf : LipschitzWith 1 f) (hSf : S ⊆ f '' Icc 0 L) :
    ∃ g : ℝ → P150, LipschitzWith 1 g ∧ (f '' Icc 0 L ∪ ⋃ i ∈ I, A i) ⊆ g '' Icc 0 (L+∑ i ∈ I, c i) := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨f,hf,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨g,hg,hfg⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨g',hg',hgg'⟩ := h i (Finset.mem_insert_self i I) _ g hg (hSf.trans (subset_union_left.trans hfg))
    refine ⟨g', hg', ?_⟩
    rw [Finset.sum_insert hi, show L + (c i + ∑ j ∈ I, c j) = L + (∑ j ∈ I, c j) + c i by ring]
    intro x hx
    apply hgg'
    rcases hx with hx | hx
    · exact Or.inl (hfg (Or.inl hx))
    · obtain ⟨j,hj⟩ := mem_iUnion.1 hx
      obtain ⟨hji,hjx⟩ := mem_iUnion.1 hj
      rcases Finset.mem_insert.1 hji with rfl | hj'
      · exact Or.inr hjx
      · exact Or.inl (hfg (Or.inr (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hj',hjx⟩⟩)))

noncomputable def Y150 (b : ℕ → ℝ) (n : ℕ) (x : B150) : ℝ := ∑ j ∈ Finset.range n, if x j then b j else 0
noncomputable def V150 (b : ℕ → ℝ) (x : B150) : ℝ := ∑' j, if x j then b j else 0
abbrev Idx150 (G : ∀ n, (Fin n → Bool) → Finset ℝ) (n : ℕ) := Σ p : Fin n → Bool, ↥(G n p)

noncomputable def row150 (H : B150 → (ℕ → D150) → ℝ) (R : ∀ n, (Fin n → Bool) → ℝ)
    (G : ∀ n, (Fin n → Bool) → Finset ℝ) (b : ℕ → ℝ) (n : ℕ) (i : Idx150 G n) : Set P150 :=
  {z | ∃ x r, (fun j : Fin n => x j) = i.1 ∧ |H x r - i.2| ≤ R n i.1 ∧
    ∃ t ∈ Icc ((i.2 : ℝ)-R n i.1) ((i.2 : ℝ)+R n i.1), z = pt150 t (Y150 b n x)}

lemma Ypref150 (b : ℕ → ℝ) (n : ℕ) (x y : B150) (h : (fun j : Fin n => x j) = (fun j : Fin n => y j)) :
    Y150 b n x = Y150 b n y := by
  unfold Y150
  apply Finset.sum_congr rfl
  intro j hj
  rw [show x j = y j from congrFun h (⟨j,Finset.mem_range.1 hj⟩ : Fin n)]

set_option maxHeartbeats 800000 in
lemma layer_tour150 (H : B150 → (ℕ → D150) → ℝ) (hH : ∀ x r, |H x r| ≤ 4)
    (R : ∀ n, (Fin n → Bool) → ℝ) (G : ∀ n, (Fin n → Bool) → Finset ℝ)
    (hR : ∀ n p, 0 ≤ R n p)
    (hC : ∀ n x r, ∃ c ∈ G n (fun j => x j), |H x r - c| ≤ R n (fun j => x j))
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hL : ∀ n, (∑ i : Idx150 G (n+1), (8*R (n+1) i.1 + 2*b n)) ≤ 10*(1/2 : ℝ)^n) :
    ∀ n, ∃ f : ℝ → P150, LipschitzWith 1 f ∧
      (∀ m ≤ n, ∀ x r, pt150 (H x r) (Y150 b m x) ∈ f '' Icc 0 (8 + ∑ j ∈ Finset.range n, 10*(1/2 : ℝ)^j)) := by
  classical
  intro n
  induction n with
  | zero =>
    refine ⟨fun t => pt150 (t-4) 0, ?_, ?_⟩
    · apply LipschitzWith.of_dist_le_mul
      intro a d
      simpa [Real.dist_eq] using pt150_dist (a-4) 0 (d-4) 0
    · intro m hm x r
      have hm' : m=0 := by omega
      subst m
      refine ⟨H x r + 4, ?_, by simp [Y150]⟩
      rw [Finset.sum_range_zero, add_zero]
      exact ⟨by linarith [(abs_le.1 (hH x r)).1], by linarith [(abs_le.1 (hH x r)).2]⟩
  | succ n ih =>
    obtain ⟨f,hf,hfmem⟩ := ih
    let A := row150 H R G b (n+1)
    let S := range fun p : B150 × (ℕ → D150) => pt150 (H p.1 p.2) (Y150 b n p.1)
    let c : Idx150 G (n+1) → ℝ := fun i => 8*R (n+1) i.1 + 2*b n
    let L : ℝ := 8 + ∑ j ∈ Finset.range n, 10*(1/2 : ℝ)^j
    have hins (i : Idx150 G (n+1)) (L₀ : ℝ) (f₀ : ℝ → P150) (hf₀ : LipschitzWith 1 f₀)
        (hs : S ⊆ f₀ '' Icc 0 L₀) : ∃ g : ℝ → P150, LipschitzWith 1 g ∧
          f₀ '' Icc 0 L₀ ∪ A i ⊆ g '' Icc 0 (L₀+c i) := by
      by_cases hne : (A i).Nonempty
      · obtain ⟨z,x,r,hx,hxr,t,ht,hz⟩ := hne
        let left := pt150 ((i.2 : ℝ)-R (n+1) i.1) (Y150 b (n+1) x)
        let right := pt150 ((i.2 : ℝ)+R (n+1) i.1) (Y150 b (n+1) x)
        obtain ⟨s,hs0,he⟩ := hs (mem_range_self (x,r))
        change f₀ s = pt150 (H x r) (Y150 b n x) at he
        obtain ⟨g,hg,hgmem⟩ := addseg150 f₀ hf₀ hs0 left
        obtain ⟨s',hs',he'⟩ := hgmem (Or.inr (right_mem_segment ℝ _ _))
        obtain ⟨g',hg',hg'mem⟩ := addseg150 g hg hs' right
        have hdist1 : dist (f₀ s) left ≤ 2*R (n+1) i.1 + b n := by
          rw [he]
          apply (pt150_dist _ _ _ _).trans
          change |H x r - ((i.2:ℝ)-R (n+1) i.1)| + |Y150 b n x-Y150 b (n+1) x| ≤ _
          have hyy : |Y150 b n x-Y150 b (n+1) x| ≤ b n := by
            simp only [Y150, Finset.sum_range_succ, sub_add_cancel_left, abs_neg]
            split_ifs <;> simp [abs_of_nonneg (hb n), hb n]
          have hxx : |H x r - ((i.2:ℝ)-R (n+1) i.1)| ≤ 2*R (n+1) i.1 := by
            rw [abs_le]
            have hs := abs_le.1 hxr
            constructor <;> linarith [hs.1,hs.2,hR (n+1) i.1]
          linarith
        have hdist2 : dist (g s') right ≤ 2*R (n+1) i.1 := by
          rw [he']
          apply (pt150_dist _ _ _ _).trans
          simp [left,right, abs_le, hR (n+1) i.1] <;> constructor <;> linarith [hR (n+1) i.1]
        have hbd : L₀ + 2*dist (f₀ s) left + 2*dist (g s') right ≤ L₀+c i := by dsimp [c]; linarith
        refine ⟨g',hg', (union_subset ?_ ?_).trans (image_mono (Icc_subset_Icc_right hbd))⟩
        · intro z hz
          exact hg'mem (Or.inl (hgmem (Or.inl hz)))
        · intro z hz
          apply hg'mem
          right
          rw [he']
          obtain ⟨y,r',hy,hyr,u,hu,rfl⟩ := hz
          rw [Ypref150 b (n+1) y x (hy.trans hx.symm)]
          exact pt150_segment hu
      · refine ⟨f₀,hf₀,?_⟩
        have hc : 0 ≤ c i := by dsimp [c]; linarith [hR (n+1) i.1,hb n]
        rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, union_empty]
        exact image_mono (Icc_subset_Icc_right (by linarith))
    obtain ⟨g,hg,hgg⟩ := tour_fin150 Finset.univ A c S (fun i _ => hins i) L f hf
      (by rintro _ ⟨p,rfl⟩; exact hfmem n le_rfl p.1 p.2)
    have hbd : L + ∑ i ∈ (Finset.univ : Finset (Idx150 G (n+1))), c i ≤
      8 + ∑ j ∈ Finset.range (n+1), 10*(1/2 : ℝ)^j := by
      rw [Finset.sum_range_succ]
      have hh := hL n
      change (∑ i : Idx150 G (n+1), c i) ≤ _ at hh
      dsimp [L]
      linarith
    refine ⟨g,hg,fun m hm x r => image_mono (Icc_subset_Icc_right hbd) (hgg ?_)⟩
    by_cases hm' : m ≤ n
    · exact Or.inl (hfmem m hm' x r)
    · have hme : m = n+1 := by omega
      subst m
      obtain ⟨a,ha,har⟩ := hC (n+1) x r
      right
      apply mem_iUnion.2
      refine ⟨⟨fun j => x j,⟨a,ha⟩⟩, mem_iUnion.2 ⟨Finset.mem_univ _, ?_⟩⟩
      refine ⟨x,r,rfl,har,H x r,?_,rfl⟩
      exact ⟨by linarith [(abs_le.1 har).1], by linarith [(abs_le.1 har).2]⟩

lemma compact_curves150 (S : ℕ → Set P150) (hmono : Monotone S) (L : ℝ) (hL : 0 ≤ L)
    (hne : (⋃ n, S n).Nonempty)
    (hex : ∀ n, ∃ f : ℝ → P150, LipschitzWith 1 f ∧ S n ⊆ f '' Icc 0 L) :
    ∃ f : ℝ → P150, (∃ K : ℝ≥0, LipschitzWith K f) ∧ (⋃ n, S n) ⊆ f '' Icc 0 L := by
  classical
  let X := ↥(⋃ n, S n)
  have : Nonempty X := hne.to_subtype
  have : CompactSpace ↥(Icc 0 L) := isCompact_iff_compactSpace.1 isCompact_Icc
  let F : (X × X) → Set (X → ↥(Icc 0 L)) := fun (x,y) => {g | dist (x : P150) y ≤ dist (g x : ℝ) (g y : ℝ)}
  have hc (p : X × X) : IsClosed (F p) := isClosed_le continuous_const (by fun_prop)
  have hn (s : Finset (X × X)) : (univ ∩ ⋂ p ∈ s, F p).Nonempty := by
    have hbound : ∃ n, ∀ p ∈ s, (p.1 : P150) ∈ S n ∧ (p.2 : P150) ∈ S n := by
      induction s using Finset.induction with
      | empty => exact ⟨0, by simp⟩
      | @insert p s hp ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨a, ha⟩ := mem_iUnion.1 p.1.property
        obtain ⟨b, hb⟩ := mem_iUnion.1 p.2.property
        refine ⟨max (max a b) n, ?_⟩
        intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact ⟨hmono (by omega) ha, hmono (by omega) hb⟩
        · exact ⟨hmono (by omega) (hn q hq).1, hmono (by omega) (hn q hq).2⟩
    obtain ⟨n, hn⟩ := hbound
    obtain ⟨f, hf, hSf⟩ := hex n
    have hchoose : ∀ x : X, ∃ t : ↥(Icc 0 L), (x : P150) ∈ S n → f t = x := by
      intro x
      by_cases hx : (x : P150) ∈ S n
      · obtain ⟨t, ht, he⟩ := hSf hx
        exact ⟨⟨t, ht⟩, fun _ => he⟩
      · exact ⟨⟨0, le_rfl, hL⟩, fun h => (hx h).elim⟩
    choose g hg using hchoose
    refine ⟨g, mem_univ _, mem_iInter.2 fun p => mem_iInter.2 fun hp => ?_⟩
    change dist (p.1 : P150) p.2 ≤ dist (g p.1 : ℝ) (g p.2 : ℝ)
    rw [← hg _ (hn p hp).1, ← hg _ (hn p hp).2]
    simpa using hf.dist_le_mul (g p.1 : ℝ) (g p.2 : ℝ)
  obtain ⟨g, -, hg⟩ := isCompact_univ.inter_iInter_nonempty F hc hn
  let r : X → ℝ := fun x => g x
  have hr (x y : X) : dist (x : P150) y ≤ dist (r x) (r y) := mem_iInter.1 hg (x,y)
  have hi : Injective r := by
    intro a b hab
    have h := hr a b
    rw [hab, dist_self, dist_le_zero] at h
    exact Subtype.ext h
  have hLips : LipschitzOnWith 1 (fun t => ((invFun r t : X) : P150)) (range r) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change dist ((invFun r (r x) : X) : P150) (invFun r (r y) : X) ≤ _
    rw [leftInverse_invFun hi x, leftInverse_invFun hi y]
    simpa using hr x y
  obtain ⟨f, hf, he⟩ := hLips.extend_finite_dimension
  refine ⟨f, ⟨_, hf⟩, ?_⟩
  intro x hx
  let u : X := ⟨x,hx⟩
  exact ⟨r u, (g u).property, (he (mem_range_self u)).symm.trans (congrArg Subtype.val (leftInverse_invFun hi u))⟩

lemma choose_b150 (w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (G : ∀ n, (Fin n → Bool) → Finset ℝ) (R : ∀ n, (Fin n → Bool) → ℝ)
    (hL : ∀ n, (∑ p, ((G n p).card : ℝ) * R n p) ≤ (1/2 : ℝ)^n) :
    ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ Summable b ∧ (∀ j, j%2=0 → b j=0) ∧
      (∀ j, j%2=1 → 0 < b j) ∧ (∀ j, b j ≤ w j * (1/2 : ℝ)^j) ∧
      ∀ n, (∑ i : Idx150 G (n+1), (8*R (n+1) i.1 + 2*b n)) ≤ 10*(1/2 : ℝ)^n := by
  classical
  let C (j : ℕ) := (Fintype.card (Idx150 G (j+1)) : ℝ)
  let b (j : ℕ) := if j%2=0 then 0 else min (w j * (1/2 : ℝ)^j) ((1/2 : ℝ)^j / (C j+1))
  have hCp (j : ℕ) : 0 ≤ C j := by dsimp [C]; positivity
  have hC1 (j : ℕ) : 0 < C j+1 := by linarith [hCp j]
  have hw1 (j : ℕ) : 0 < w j * (1/2 : ℝ)^j := mul_pos (hw j) (by positivity)
  have hb (j : ℕ) : 0 ≤ b j := by
    dsimp [b]; split_ifs
    · exact le_rfl
    · exact le_min (hw1 j).le (div_nonneg (by positivity) (hC1 j).le)
  have hbc (j : ℕ) : b j ≤ (1/2 : ℝ)^j / (C j+1) := by
    dsimp [b]; split_ifs
    · exact div_nonneg (by positivity) (hC1 j).le
    · exact min_le_right _ _
  have hb' (j : ℕ) : b j ≤ (1/2 : ℝ)^j := (hbc j).trans (div_le_self (by positivity) (by linarith [hCp j]))
  refine ⟨b,hb,geo150.summable.of_nonneg_of_le hb hb', ?_, ?_, ?_, ?_⟩
  · intro j hj; simp [b,hj]
  · intro j hj
    have hj' : j % 2 ≠ 0 := by omega
    dsimp [b]; rw [if_neg hj']; exact lt_min (hw1 j) (div_pos (by positivity) (hC1 j))
  · intro j; dsimp [b]; split_ifs
    · exact (hw1 j).le
    · exact min_le_left _ _
  · intro n
    have hcn : C n * b n ≤ (1/2 : ℝ)^n := by
      have h := (le_div_iff₀ (hC1 n)).1 (hbc n)
      nlinarith [hb n]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha : ∑ i : Idx150 G (n+1), R (n+1) i.1 = ∑ p, ((G (n+1) p).card : ℝ) * R (n+1) p := by
      rw [Fintype.sum_sigma]
      simp
    rw [ha]
    have hc : ∑ _ : Idx150 G (n+1), 2*b n = C n * (2*b n) := by simp [C]
    rw [hc, show C n * (2*b n) = 2*(C n*b n) by ring]
    have h := hL (n+1)
    rw [pow_succ] at h
    calc
      _ ≤ 8 * ((1/2 : ℝ)^n * (1/2)) + 2 * (1/2 : ℝ)^n :=
        add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) (mul_le_mul_of_nonneg_left hcn (by norm_num))
      _ ≤ _ := by linarith [show 0 ≤ (1/2 : ℝ)^n by positivity]

lemma summableV150 (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (hbs : Summable b) (x : B150) :
    Summable (fun j => if x j then b j else 0) := by
  apply hbs.of_nonneg_of_le <;> intro j <;> split_ifs <;> simp [hb]

lemma trace150 (H : B150 → (ℕ → D150) → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (hbs : Summable b)
    (h : ∀ n, ∃ f : ℝ → P150, LipschitzWith 1 f ∧
      ∀ m ≤ n, ∀ x r, pt150 (H x r) (Y150 b m x) ∈ f '' Icc 0 (8 + ∑ j ∈ Finset.range n, 10*(1/2 : ℝ)^j)) :
    ∃ γ : Icc (0 : ℝ) 1 → P150, (∃ K : ℝ≥0, LipschitzWith K γ) ∧
      ∀ x r, pt150 (H x r) (V150 b x) ∈ range γ := by
  let S (n : ℕ) : Set P150 := {p | ∃ m ≤ n, ∃ x r, p = pt150 (H x r) (Y150 b m x)}
  have hS : Monotone S := by
    intro m n hmn p hp
    obtain ⟨i,hi,x,r,rfl⟩ := hp
    exact ⟨i,hi.trans hmn,x,r,rfl⟩
  have hne : (⋃ n, S n).Nonempty := by
    let r : ℕ → D150 := fun _ => ⟨0,by norm_num,by norm_num⟩
    let x : B150 := fun _ => false
    exact ⟨_, mem_iUnion.2 ⟨0,0,le_rfl,x,r,rfl⟩⟩
  obtain ⟨f,⟨K,hK⟩,hf⟩ := compact_curves150 S hS 28 (by norm_num) hne (fun n => by
    obtain ⟨f,hf,ht⟩ := h n
    refine ⟨f,hf,?_⟩
    rintro p ⟨m,hm,x,r,rfl⟩
    refine image_mono (Icc_subset_Icc_right ?_) (ht m hm x r)
    have Hgeom := geo150.mul_left 10
    have hbd := Hgeom.summable.sum_le_tsum (Finset.range n) (fun j _ => by positivity)
    rw [Hgeom.tsum_eq] at hbd
    linarith)
  let γ := fun t : Icc (0 : ℝ) 1 => f (28*(t:ℝ))
  have hstep : LipschitzWith 28 (fun t : Icc (0 : ℝ) 1 => 28*(t:ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a d
    change dist (28*(a:ℝ)) (28*(d:ℝ)) ≤ 28*dist (a:ℝ) (d:ℝ)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 28)]
  have hrange : f '' Icc 0 28 ⊆ range γ := by
    rintro p ⟨t,ht,rfl⟩
    exact ⟨⟨t/28, by constructor <;> linarith [ht.1,ht.2]⟩, by dsimp [γ]; congr 1; ring⟩
  refine ⟨γ,⟨_,hK.comp hstep⟩, fun x r => hrange ?_⟩
  have hc : IsClosed (f '' Icc 0 28) := (isCompact_Icc.image hK.continuous).isClosed
  have hmem (n : ℕ) : pt150 (H x r) (Y150 b n x) ∈ f '' Icc 0 28 := hf (mem_iUnion.2 ⟨n,n,le_rfl,x,r,rfl⟩)
  have hY : Tendsto (fun n => Y150 b n x) atTop (𝓝 (V150 b x)) := (summableV150 b hb hbs x).hasSum.tendsto_sum_nat
  exact hc.mem_of_tendsto (((continuous_pair150 (f := fun _ : ℝ => H x r) (g := id) continuous_const continuous_id).continuousAt).tendsto.comp hY) (Eventually.of_forall hmem)

lemma inner150 (x y : ℝ) (v : P150) : inner ℝ (pt150 x y) v = v 0*x + v 1*y := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

def targ150 (j : ℕ) : ℕ := (Nat.unpair (j/2)).1
lemma dir150 (w b : ℕ → ℝ) (hw : ∀ j, 0 < w j) (hb : ∀ j, 0 ≤ b j)
    (hbe : ∀ j, j%2=0 → b j=0) (hbo : ∀ j, j%2=1 → 0 < b j)
    (hsmall : ∀ j, b j ≤ w j * (1/2 : ℝ)^j) (v : ℕ → P150) :
    ∃ r : ℕ → D150, ∀ i N : ℕ, ∃ j ≥ N, (w j * (r j : ℝ) ≠ 0 ∨ b j ≠ 0) ∧
      v i 0 * (w j * (r j : ℝ)) + v i 1 * b j = 0 := by
  let z (j : ℕ) := if v (targ150 j) 0 = 0 then 1 else -(v (targ150 j) 1 / v (targ150 j) 0) * (b j / w j)
  let r (j : ℕ) : D150 := if h : |z j| ≤ 1 then ⟨z j, abs_le.1 h⟩ else ⟨0, by norm_num, by norm_num⟩
  refine ⟨r, fun i N => ?_⟩
  by_cases h : v i 0 = 0
  · let j := 2 * Nat.pair i N
    have hj : N ≤ j := by have h := Nat.right_le_pair i N; dsimp [j]; omega
    have he : j%2=0 := by dsimp [j]; omega
    have ht : targ150 j=i := by simp [targ150,j]
    have hz : z j=1 := by simp [z,ht,h]
    have hr : (r j : ℝ)=1 := by simp [r,hz]
    refine ⟨j,hj, Or.inl (by simpa [hr] using (hw j).ne'), ?_⟩
    simp [h,hbe j he]
  · let A := |v i 1 / v i 0|
    have hA : 0 ≤ A := abs_nonneg _
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1/(A+1)) (by norm_num : (1/2:ℝ) < 1)
    let j := 2*Nat.pair i (max M N) + 1
    have hj : max M N ≤ j := by have hh := Nat.right_le_pair i (max M N); dsimp [j]; omega
    have he : j%2=1 := by dsimp [j]; omega
    have ht : targ150 j=i := by
      have hd : j/2 = Nat.pair i (max M N) := by dsimp [j]; omega
      simp [targ150, hd]
    have hz : z j = -(v i 1 / v i 0) * (b j / w j) := by simp [z,ht,h]
    have hjM : M ≤ j := (le_max_left _ _).trans hj
    have hgeom : (1/2 : ℝ)^j < 1/(A+1) := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjM).trans_lt hM
    have hbw : b j / w j ≤ (1/2 : ℝ)^j := (div_le_iff₀ (hw j)).2 (by simpa [mul_comm] using hsmall j)
    have hzle : |z j| ≤ 1 := by
      rw [hz, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (hb j) (hw j).le)]
      change A * (b j / w j) ≤ 1
      have H := (lt_div_iff₀ (by positivity : 0 < A+1)).1 hgeom
      calc
        _ ≤ A * (1/2 : ℝ)^j := mul_le_mul_of_nonneg_left hbw hA
        _ ≤ _ := by nlinarith [show 0 ≤ (1/2 : ℝ)^j by positivity]
    have hr : (r j : ℝ) = z j := by simp [r,hzle]
    refine ⟨j, (le_max_right _ _).trans hj, Or.inr (hbo j he).ne', ?_⟩
    rw [hr,hz]
    field_simp [(hw j).ne',h] <;> ring

lemma change_series150 (f : ℕ → Bool → ℝ) (x : B150) (j : ℕ)
    (h : ∀ y : B150, Summable (fun k => f k (y k))) :
    (∑' k, f k (update x j true k)) - (∑' k, f k (update x j false k)) = f j true - f j false := by
  rw [← (h _).tsum_sub (h _), tsum_eq_single j]
  · simp
  · intro k hk; simp [update_of_ne hk]

lemma continuousHV150 (w b : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hws : Summable w)
    (hb : ∀ j, 0 ≤ b j) (hbs : Summable b) (F : ℕ → Bool → D150 → ℝ)
    (hF : ∀ j z r, |F j z r| ≤ 4) (r : ℕ → D150) :
    Continuous (fun x => pt150 (H150 w F x r) (V150 b x)) := by
  apply continuous_pair150
  · refine continuous_tsum (f := fun j (x : B150) => w j * F j (x j) (r j)) ?_ (hws.mul_right 4) ?_
    · intro j
      exact (continuous_of_discreteTopology (f := fun z : Bool => w j * F j z (r j))).comp (continuous_apply j : Continuous fun x : B150 => x j)
    · intro j x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (hF _ _ _) (hw j)
  · refine continuous_tsum (f := fun j (x : B150) => if x j then b j else 0) ?_ hbs ?_
    · intro j
      exact (continuous_of_discreteTopology (f := fun z : Bool => if z then b j else 0)).comp (continuous_apply j : Continuous fun x : B150 => x j)
    · intro j x
      rw [Real.norm_eq_abs]
      split_ifs <;> simp [abs_of_nonneg (hb j), hb j]

lemma flip_cover150 (j : ℕ) : ∃ e : B150 ≃ₜ B150,
    Involutive e ∧ ∀ x, e x = update x j (!(x j)) := by
  let f : B150 → B150 := fun x => update x j (!(x j))
  have h : Involutive f := by
    intro x
    funext k
    by_cases hj : k = j
    · subst k; simp [f]
    · simp [f, update_of_ne hj]
  have hc : Continuous f := by
    apply continuous_pi
    intro k
    by_cases hj : k = j
    · subst k
      conv => congr; ext x; rw [show f x j = !(x j) by simp [f]]
      exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply j)
    · simpa [f, update_of_ne hj] using (continuous_apply k : Continuous fun x : B150 => x k)
  exact ⟨⟨h.toPerm f, hc, hc⟩, h, fun _ => rfl⟩

lemma flip_late150 {U : Set B150} (hU : IsOpen U) {x : B150} (hx : x ∈ U) :
    ∃ n, ∀ j ≥ n, update x j (!(x j)) ∈ U := by
  have hb := (PiNat.isTopologicalBasis_cylinders (E := fun _ : ℕ => Bool)).mem_nhds_iff.1 (hU.mem_nhds hx)
  rcases hb with ⟨C, ⟨y,n,rfl⟩, hxc, hC⟩
  refine ⟨n, fun j hj => hC ?_⟩
  rw [PiNat.mem_cylinder_iff] at hxc ⊢
  intro i hi
  rw [update_of_ne (by omega : i ≠ j)]
  exact hxc i hi

lemma make_flips150 (w b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (hbs : Summable b)
    (F : ℕ → Bool → D150 → ℝ) (hF : ∀ j r, F j true r - F j false r = r)
    (r : ℕ → D150) (hs : ∀ x : B150, Summable (fun j => w j * F j (x j) (r j)))
    (v : P150) (hdir : ∀ N, ∃ j ≥ N, (w j * (r j : ℝ) ≠ 0 ∨ b j ≠ 0) ∧
      v 0 * (w j * (r j : ℝ)) + v 1 * b j = 0) :
    ∃ e : ℕ → B150 ≃ₜ B150, (∀ j, Involutive (e j)) ∧
      (∀ U : Set B150, IsOpen U → U.Nonempty → ∃ j, (U ∩ (e j) ⁻¹' U).Nonempty) ∧
      ∀ j x, let f := fun x => pt150 (H150 w F x r) (V150 b x)
        f (e j x) ≠ f x ∧ inner ℝ (f (e j x)) v = inner ℝ (f x) v := by
  classical
  choose J hJ hne hv using hdir
  choose e hei he using fun n => flip_cover150 (J n)
  refine ⟨e,hei,?_,?_⟩
  · rintro U ho ⟨x,hx⟩
    obtain ⟨n,hn⟩ := flip_late150 ho hx
    exact ⟨n,x,hx,by change e n x ∈ U; rw [he n]; exact hn _ (hJ n)⟩
  · intro n x
    dsimp only
    let j := J n
    let xt : B150 := update x j true
    let xf : B150 := update x j false
    have hX : H150 w F xt r - H150 w F xf r = w j * (r j : ℝ) := by
      change (∑' k, w k * F k (xt k) (r k)) - (∑' k, w k * F k (xf k) (r k)) = _
      rw [change_series150 (fun k z => w k * F k z (r k)) x j hs, ← mul_sub, hF]
    have hY : V150 b xt - V150 b xf = b j := by
      change (∑' k, if xt k then b k else 0) - (∑' k, if xf k then b k else 0) = _
      rw [change_series150 (fun k z => if z then b k else 0) x j (summableV150 b hb hbs)]
      simp
    let f := fun x => pt150 (H150 w F x r) (V150 b x)
    change f (e n x) ≠ f x ∧ inner ℝ (f (e n x)) v = inner ℝ (f x) v
    have hneq : f xt ≠ f xf := by
      intro h
      have h0 := congrArg (fun p : P150 => p 0) h
      have h1 := congrArg (fun p : P150 => p 1) h
      simp only [f, pt150_zero, pt150_one] at h0 h1
      exact (hne n).elim (fun h => h (by linarith)) (fun h => h (by linarith))
    have heq : inner ℝ (f xt) v = inner ℝ (f xf) v := by
      dsimp [f]
      rw [inner150, inner150]
      have hcoord := hv n
      change v 0 * (w j * (r j : ℝ)) + v 1 * b j = 0 at hcoord
      rw [← hX, ← hY] at hcoord
      linarith
    have ht : update x j (x j) = x := update_eq_self j x
    rw [he n x]
    cases hj : x j
    · have hx : xf = x := by simpa only [hj] using ht
      change f xt ≠ f x ∧ inner ℝ (f xt) v = inner ℝ (f x) v
      rw [← hx]
      exact ⟨hneq,heq⟩
    · have hx : xt = x := by simpa only [hj] using ht
      change f xf ≠ f x ∧ inner ℝ (f xf) v = inner ℝ (f x) v
      rw [← hx]
      exact ⟨hneq.symm,heq.symm⟩

lemma avoid_aux {X : Type*} [TopologicalSpace X] [BaireSpace X] {S : Set X}
    (hS : BaireMeasurableSet S) (e : ℕ → X ≃ₜ X)
    (hfix : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ j, (U ∩ (e j) ⁻¹' U).Nonempty)
    (hd : ∀ j, Disjoint S ((e j) ⁻¹' S)) : IsMeagre S := by
  obtain ⟨U, hU, hSU⟩ := BaireMeasurableSet.iff_residualEq_isOpen.1 hS
  by_cases hE : U.Nonempty
  · obtain ⟨j, hj⟩ := hfix U hU hE
    have ht := tendsto_residual_of_isOpenMap (e j).continuous (e j).isOpenMap
    have hgood : {x : X | (x ∈ S ↔ x ∈ U) ∧ (e j x ∈ S ↔ e j x ∈ U)} ∈ residual X := by
      filter_upwards [hSU, ht.eventually hSU] with x hx hy
      exact ⟨iff_of_eq hx, iff_of_eq hy⟩
    have hdense := dense_of_mem_residual hgood
    obtain ⟨x, hx, hg⟩ := hdense.inter_open_nonempty _ (hU.inter (hU.preimage (e j).continuous)) hj
    exact False.elim (Set.disjoint_left.1 (hd j) (hg.1.mpr hx.1) (hg.2.mpr hx.2))
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    subst U
    change ∀ᶠ x in residual X, x ∉ S
    filter_upwards [hSU] with x hx
    intro hx'
    exact (iff_of_eq hx).mp hx'

lemma avoid_analytic {X : Type*} [TopologicalSpace X] [BaireSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X}
    (hS : AnalyticSet S) (e : ℕ → X ≃ₜ X) (hi : ∀ j, Involutive (e j))
    (hfix : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ j, (U ∩ (e j) ⁻¹' U).Nonempty)
    (hd : ∀ j, Disjoint S ((e j) ⁻¹' S)) : IsMeagre S := by
  classical
  choose B hSB hDB hMB using fun j => hS.measurablySeparable (hS.preimage (e j).continuous) (hd j)
  let C := ⋂ j, B j \ (e j) ⁻¹' B j
  have hSC : S ⊆ C := by
    intro x hx
    refine mem_iInter.2 fun j => ⟨hSB j hx, ?_⟩
    intro he
    exact Set.disjoint_left.1 (hDB j) (by simpa only [mem_preimage, hi j x] using hx) he
  have hMC : MeasurableSet C := MeasurableSet.iInter fun j => (hMB j).diff ((e j).continuous.measurable (hMB j))
  have hDC (j : ℕ) : Disjoint C ((e j) ⁻¹' C) := by
    refine Set.disjoint_left.2 fun x hx he => ?_
    exact (mem_iInter.1 hx j).2 (mem_iInter.1 he j).1
  exact (avoid_aux hMC.baireMeasurableSet e hfix hDC).mono hSC

lemma obstruct150 (f : B150 → P150) (hf : Continuous f) (A : ℕ → Set P150) (v : ℕ → P150)
    (hcov : range f ⊆ ⋃ i, A i) (hA : ∀ i, AnalyticSet (A i))
    (hInj : ∀ i, InjOn (fun x => inner ℝ x (v i)) (A i))
    (he : ∀ i, ∃ e : ℕ → B150 ≃ₜ B150, (∀ j, Involutive (e j)) ∧
      (∀ U : Set B150, IsOpen U → U.Nonempty → ∃ j, (U ∩ (e j) ⁻¹' U).Nonempty) ∧
      ∀ j x, f (e j x) ≠ f x ∧ inner ℝ (f (e j x)) (v i) = inner ℝ (f x) (v i)) : False := by
  have : SecondCountableTopology B150 := inferInstance
  have : TopologicalSpace.IsCompletelyMetrizableSpace B150 := inferInstance
  have : PolishSpace B150 := {}
  borelize B150
  have hM (i : ℕ) : IsMeagre (f ⁻¹' A i) := by
    obtain ⟨e,hei,hefix,hef⟩ := he i
    refine avoid_analytic ((hA i).preimage hf) e hei hefix fun j => Set.disjoint_left.2 ?_
    intro x hx hx'
    exact (hef j x).1 (hInj i hx' hx (hef j x).2)
  have hU : (⋃ i, f ⁻¹' A i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_range_self x))
    exact mem_iUnion.2 ⟨i,hi⟩
  have hm := isMeagre_iUnion hM
  rw [hU] at hm
  exact not_isMeagre_of_isOpen isOpen_univ ⟨fun _ => false, mem_univ _⟩ hm

lemma borel150 {s : Set P150} (hs : @MeasurableSet _ (borel _) s) : AnalyticSet s := by
  have h : MeasurableSet s := by
    rw [BorelSpace.measurable_eq (α := P150)]
    exact hs
  exact h.analyticSet
end OMA

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150100.main) := by
  intro h
  obtain ⟨w,F,R,G,hw,hws,hw1,hF,hD,hR,hL,hC⟩ := OMA.carrier150
  obtain ⟨b,hb,hbs,hbe,hbo,hsmall,hL'⟩ := OMA.choose_b150 w hw G R hL
  have hHor := OMA.horizontal150 w (fun j => (hw j).le) hws hw1 F hF
  obtain ⟨γ,hγ,hmem⟩ := OMA.trace150 (OMA.H150 w F) b hb hbs
    (OMA.layer_tour150 _ (fun x r => (hHor x r).2) R G (fun n p => (hR n p).le) hC b hb hL')
  obtain ⟨A,v,hcov,hA⟩ := h γ hγ
  obtain ⟨r,hr⟩ := OMA.dir150 w b hw hb hbe hbo hsmall v
  let f := fun x => OMA.pt150 (OMA.H150 w F x r) (OMA.V150 b x)
  have hf := OMA.continuousHV150 w b (fun j => (hw j).le) hws hb hbs F hF r
  apply OMA.obstruct150 f hf A v
  · rintro _ ⟨x,rfl⟩
    rw [← hcov]
    exact hmem x r
  · intro i
    rcases (hA i).1 with hi | hi
    · exact OMA.borel150 hi
    · exact hi
  · exact fun i => (hA i).2
  · intro i
    exact OMA.make_flips150 w b hb hbs F hD r (fun x => (hHor x r).1) (v i) (hr i)
