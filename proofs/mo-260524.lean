import OMAStatements.S_mo_260524

open OMA.S_mo_260524 Filter TopologicalSpace Set
open scoped Topology

namespace OMALaver

def idx (N k : ℕ) (h : 0 < N) : Fin N := ⟨k % N, Nat.mod_lt _ h⟩

def bop {n : ℕ} (A : Shelf (TableIndex n)) (p q : ℕ) : ℕ :=
  (@Shelf.act _ A (idx _ p (by positivity)).rev (idx _ q (by positivity)).rev).rev.val

lemma bop_lt {n : ℕ} (A : Shelf (TableIndex n)) (p q : ℕ) : bop A p q < 2 ^ n :=
  Fin.isLt _

lemma bop_ld {n : ℕ} (A : Shelf (TableIndex n)) (p q r : ℕ) :
    bop A p (bop A q r) = bop A (bop A p q) (bop A p r) := by
  have hi (x : TableIndex n) : idx _ x.val (by positivity) = x :=
    Fin.ext (Nat.mod_eq_of_lt x.isLt)
  unfold bop
  simpa only [hi, Fin.rev_rev] using congrArg (fun x : TableIndex n => x.rev.val)
    (@Shelf.self_distrib _ A (idx _ p (by positivity)).rev (idx _ q (by positivity)).rev
      (idx _ r (by positivity)).rev)

def prev (N p : ℕ) : ℕ := if p = 0 then N - 1 else p - 1

lemma prev_mod {M N p : ℕ} (hM : 0 < M) (hp : p < N) (hd : M ∣ N) :
    prev N p % M = prev M (p % M) := by
  have aux (a : ℕ) (ha : a < M) : prev M ((a + 1) % M) = a := by
    by_cases he : a+1 = M
    · simp [he, prev]; omega
    · rw [Nat.mod_eq_of_lt (by omega), prev, if_neg (by omega)]; omega
  symm
  rw [← aux (prev N p % M) (Nat.mod_lt _ hM), Nat.mod_add_mod]
  by_cases he : p = 0
  · subst p
    simp [prev, show N-1+1=N by omega, Nat.mod_eq_zero_of_dvd hd]
  · simp [prev, he, show p-1+1=p by omega]

lemma bop_top {n : ℕ} (A : Shelf (TableIndex n)) (hA : HasLaverSuccessor A)
    (p : ℕ) (hp : p < 2 ^ n) : bop A p (2 ^ n - 1) = prev (2 ^ n) p := by
  have hn : 0 < (2 : ℕ)^n := by positivity
  have hz : (idx (2 ^ n) (2 ^ n - 1) hn).rev = ⟨0, hn⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev, idx, Nat.mod_eq_of_lt (show 2 ^ n - 1 < (2 : ℕ)^n by omega)]
    omega
  unfold bop prev
  rw [hz, Fin.val_rev, hA]
  simp only [Fin.val_rev, idx, Nat.mod_eq_of_lt hp]
  by_cases hc : p = 0
  · subst p
    have ht : (2 : ℕ)^n - (0 + 1) + 1 = 2 ^ n := by omega
    rw [if_pos rfl, ht, Nat.mod_self]
  · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
    omega

lemma bop_rec {n : ℕ} (A : Shelf (TableIndex n)) (hA : HasLaverSuccessor A)
    (p q : ℕ) (hq : q < 2 ^ n) :
    bop A p (prev (2 ^ n) q) = bop A (bop A p q) (bop A p (2 ^ n - 1)) := by
  rw [← bop_top A hA q hq, bop_ld]

lemma down (N : ℕ) (P : ℕ → Prop) (h0 : P (N - 1))
    (hs : ∀ q < N, 0 < q → P q → P (q - 1)) : ∀ q < N, P q := by
  have H (k : ℕ) (hk : k < N) : P (N - 1 - k) := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have e := hs (N - 1 - k) (by omega) (by omega) (ih (by omega))
      rwa [show N - 1 - k - 1 = N - 1 - (k+1) by omega] at e
  intro q hq
  simpa only [show N - 1 - (N - 1 - q) = q by omega] using H (N - 1 - q) (by omega)

lemma bop_bounds {n : ℕ} (A : Shelf (TableIndex n)) (hA : HasLaverSuccessor A) :
    (∀ q < 2 ^ n, bop A 0 q = q) ∧
    (∀ p < 2 ^ n, 0 < p → ∀ q < 2 ^ n, bop A p q < p) := by
  have hn : 0 < (2 : ℕ)^n := by positivity
  have h0 : ∀ q < 2 ^ n, bop A 0 q = q := by
    refine down _ (fun q => bop A 0 q = q) ?_ ?_
    · simpa [prev] using bop_top A hA 0 hn
    · intro q hq hq0 ih
      have e := bop_rec A hA 0 q hq
      rw [bop_top A hA 0 hn, show prev (2^n) 0 = 2^n - 1 by simp [prev], ih,
        bop_top A hA q hq] at e
      simpa [prev, show q ≠ 0 by omega] using e
  refine ⟨h0, ?_⟩
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hp0
    have hp' : p ≠ 0 := by omega
    refine down _ (fun q => bop A p q < p) ?_ ?_
    · rw [bop_top A hA p hp, prev, if_neg hp']; omega
    · intro q hq hq0 hlt
      have e := bop_rec A hA p q hq
      rw [show prev (2 ^ n) q = q-1 by simp [prev, show q ≠ 0 by omega],
        bop_top A hA p hp, prev, if_neg hp'] at e
      rw [e]
      by_cases he : bop A p q = 0
      · rw [he, h0 _ (by omega)]; omega
      · exact lt_trans (ih _ hlt (by omega) (by omega) _ (by omega)) hlt

lemma bop_proj {n m : ℕ} (A : Shelf (TableIndex n)) (B : Shelf (TableIndex m))
    (hA : HasLaverSuccessor A) (hB : HasLaverSuccessor B) (hmn : m ≤ n) :
    ∀ p < 2^n, ∀ q < 2^n, bop A p q % 2^m = bop B (p % 2^m) (q % 2^m) := by
  have hd : (2 : ℕ)^m ∣ 2^n := pow_dvd_pow _ hmn
  have hm : 0 < (2 : ℕ)^m := by positivity
  have hn : 0 < (2 : ℕ)^n := by positivity
  have ht : (2 ^ n - 1) % (2 : ℕ)^m = 2^m - 1 := by
    simpa [prev] using prev_mod hm (p := 0) hn hd
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases hp0 : p = 0
    · subst p
      intro q hq
      rw [(bop_bounds A hA).1 _ hq, Nat.zero_mod, (bop_bounds B hB).1 _ (Nat.mod_lt _ hm)]
    refine down _ (fun q => bop A p q % 2^m = bop B (p % 2^m) (q % 2^m)) ?_ ?_
    · rw [ht, bop_top A hA _ hp, bop_top B hB _ (Nat.mod_lt _ hm), prev_mod hm hp hd]
    · intro q hq hq0 hqih
      have hlt := (bop_bounds A hA).2 p hp (by omega) q hq
      have e := bop_rec A hA p q hq
      rw [show prev (2^n) q = q-1 by simp [prev, show q ≠ 0 by omega]] at e
      have he := prev_mod hm hq hd
      rw [show prev (2^n) q = q-1 by simp [prev, show q ≠ 0 by omega]] at he
      rw [e, ih _ hlt (by omega) _ (bop_lt A _ _), hqih, bop_top A hA p hp, prev_mod hm hp hd,
        ← bop_top B hB (p % 2^m) (Nat.mod_lt _ hm), he,
        bop_rec B hB (p % 2^m) (q % 2^m) (Nat.mod_lt _ hm)]

def rv (n k : ℕ) : ℕ := (BitVec.ofNat n k).reverse.toNat

lemma rv_lt (n k : ℕ) : rv n k < 2^n := BitVec.isLt _

lemma rv_bit (n k i : ℕ) (hi : i < n) : (rv n k).testBit i = k.testBit (n - 1 - i) := by
  change (BitVec.ofNat n k).reverse.getLsbD i = _
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD, BitVec.getLsbD_ofNat]
  simp [hi, show n - 1 - i < n by omega]

lemma rv_zero (n : ℕ) : rv n 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n
  · rw [rv_bit _ _ _ h]; simp
  · have e : (2 : ℕ)^n ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
    simp [Nat.testBit_eq_false_of_lt ((rv_lt n 0).trans_le e)]

lemma rv_inv (n k : ℕ) (hk : k < 2^n) : rv n (rv n k) = k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n
  · rw [rv_bit _ _ _ h, rv_bit _ _ _ (by omega)]
    congr 1
    omega
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (rv_lt n _) (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (by omega)))]

lemma rv_high (m d p : ℕ) : rv (m+d) p / 2^d = rv m (p % 2^m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases hh : i < m
  · rw [rv_bit _ _ _ (by omega), rv_bit _ _ _ hh, Nat.testBit_mod_two_pow]
    simp [show m-1-i < m by omega, show m+d-1-(d+i) = m-1-i by omega]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (rv_lt (m+d) _) (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (rv_lt m _) (Nat.pow_le_pow_right (by omega) (by omega)))]

lemma rv_shift (m d p : ℕ) (hp : p < 2^m) : rv (m+d) p = rv m p * 2^d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases h : i < m+d
  · rw [rv_bit _ _ _ h]
    by_cases hd : d ≤ i
    · rw [rv_bit _ _ _ (by omega : i-d < m)]
      simp [hd, show m+d-1-i = m-1-(i-d) by omega]
    · simp [hd, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) (by omega : m ≤ m+d-1-i)))]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (rv_lt (m+d) _) (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (rv_lt m _) (Nat.pow_le_pow_right (by omega) (by omega : m ≤ i-d)))]

lemma rv_half (m k : ℕ) (hk : k % 2 = 0) : rv (m+1) k < 2^m := by
  have h := rv_high 1 m k
  rw [pow_one, hk, rv_zero, Nat.add_comm 1 m] at h
  exact (Nat.div_eq_zero_iff.mp h).resolve_left (by positivity)

lemma rv_fin (n : ℕ) (x : TableIndex n) : rv n x.val = (reverseBits x).val := by
  have hh : BitVec.ofNat n x.val = BitVec.ofFin x := by
    apply BitVec.eq_of_toNat_eq
    simp
  simp [rv, reverseBits, hh]

lemma rev_invol {n : ℕ} (x : TableIndex n) : reverseBits (reverseBits x) = x := by
  apply Fin.ext
  rw [← rv_fin, ← rv_fin, rv_inv _ _ x.isLt]

lemma rev_compl {n : ℕ} (x : TableIndex n) : reverseBits x.rev = (reverseBits x).rev := by
  have hb (x : BitVec n) : (~~~x).reverse = ~~~x.reverse := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD_not, BitVec.getLsbD_not, BitVec.getLsbD_reverse]
  unfold reverseBits
  rw [← BitVec.toFin_not, ← BitVec.toFin_not, BitVec.ofFin_toFin, hb]

noncomputable def grid (n k : ℕ) : ℝ := (k : ℝ) / (2 : ℝ)^n
noncomputable def step (n : ℕ) : ℝ := 1 / (2 : ℝ)^n

lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

lemma step_tendsto : Tendsto step atTop (𝓝 0) := by
  change Tendsto (fun n => 1 / (2 : ℝ)^n) atTop (𝓝 0)
  simpa only [one_div, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1))

lemma grid_strict (n : ℕ) : StrictMono (grid n) := by
  intro a b hab
  exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by positivity)

lemma grid_succ (n k : ℕ) : grid n (k+1) = grid n k + step n := by
  simp [grid, step, add_div]

lemma grid_scale (m d k : ℕ) : grid (m+d) (k*2^d) = grid m k := by
  simp [grid, pow_add, mul_div_mul_right]

noncomputable def cell (n k : ℕ) : Set ℝ := Icc (grid n k) (grid n (k+1))

lemma cell_div (m d k : ℕ) : cell (m+d) k ⊆ cell m (k/2^d) := by
  intro x hx
  have hd : 0 < (2 : ℕ)^d := by positivity
  have e := Nat.mod_add_div k (2^d)
  have e' := Nat.mod_lt k hd
  have hl : k / 2^d * 2^d ≤ k := by rw [Nat.mul_comm]; omega
  have hr : k+1 ≤ (k / 2^d+1)*2^d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k/2^d)]; omega
  exact ⟨by rw [← grid_scale m d]; exact ((grid_strict _).monotone hl).trans hx.1,
    by rw [← grid_scale m d]; exact hx.2.trans ((grid_strict _).monotone hr)⟩

lemma cell_unique {n j k : ℕ} {u : ℝ} (hj₁ : grid n j < u) (hj₂ : u < grid n (j+1))
    (hk : u ∈ cell n k) : k = j := by
  rcases lt_trichotomy k j with hl | he | hr
  · exact False.elim ((not_lt_of_ge (hk.2.trans ((grid_strict n).monotone (by omega)))) hj₁)
  · exact he
  · exact False.elim ((not_lt_of_ge (((grid_strict n).monotone (by omega : j+1 ≤ k)).trans hk.1)) hj₂)

def Dy (u : ℝ) : Prop := ∃ n k : ℕ, u = grid n k

lemma dy_dense {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ n k : ℕ, a < grid n k ∧ grid n k < b := by
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp step_tendsto (b-a) (by linarith)
  have he := hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (step_pos _)] at he
  let k := ⌊a * (2 : ℝ)^n⌋₊
  have h0 : 0 ≤ a * (2 : ℝ)^n := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (a * (2 : ℝ)^n)
  have hpos : 0 < (2 : ℝ)^n := by positivity
  refine ⟨n, k+1, ?_, ?_⟩
  · simpa [grid, k, lt_div_iff₀ hpos] using h2
  · have h3 : grid n k ≤ a := (div_le_iff₀ hpos).2 h1
    rw [grid_succ]; linarith

lemma cell_scale_unique {n j : ℕ} {x : ℝ} (hn : ¬ Dy x)
    (hj : x ∈ cell n j) : ∀ k, x ∈ cell n k → k = j := by
  intro k hk
  exact cell_unique (lt_of_le_of_ne hj.1 (fun e => hn ⟨n,j,e.symm⟩))
    (lt_of_le_of_ne hj.2 (fun e => hn ⟨n,j+1,e⟩)) hk

lemma cell_even_often {x : ℝ} (hx : ¬ Dy x) (k : ℕ → ℕ) (hk : ∀ n, x ∈ cell n (k n))
    (N : ℕ) : ∃ n ≥ N, k n % 2 = 0 := by
  by_contra! H
  have hdiv (n : ℕ) : k (n+1) / 2 = k n :=
    cell_scale_unique hx (hk n) _ (by simpa using cell_div n 1 (k (n+1)) (hk (n+1)))
  have he (n : ℕ) (hn : N ≤ n) : grid (n+1) (k (n+1)+1) = grid n (k n+1) := by
    have e := hdiv n
    have e' := H (n+1) (by omega)
    rw [show k (n+1)+1 = (k n+1)*2^1 by norm_num; omega, grid_scale]
  have hh (d : ℕ) : grid (N+d) (k (N+d)+1) = grid N (k N+1) := by
    induction d with
    | zero => simp
    | succ d ih => exact (he (N+d) (by omega)).trans ih
  apply hx
  refine ⟨N, k N+1, le_antisymm (hk N).2 ?_⟩
  by_contra! hc
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp step_tendsto _ (sub_pos.mpr hc)
  have e := hM (N+M) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_pos (step_pos _)] at e
  have e' := (hk (N+M)).1
  have h := hh M
  rw [grid_succ] at h
  linarith

lemma odd_cell_between {a b : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n)
    (hab : 4 * step n < b-a) : ∃ j : ℕ, j % 2 = 1 ∧ a < grid n j ∧ grid n (j+1) < b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let k := ⌊a * (2 : ℝ)^m⌋₊
  have h0 : 0 ≤ a * (2 : ℝ)^m := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (a * (2 : ℝ)^m)
  have hpos : 0 < (2 : ℝ)^m := by positivity
  have h3 : grid m k ≤ a := (div_le_iff₀ hpos).2 h1
  have h4 : a < grid m (k+1) := by simpa [grid, k, lt_div_iff₀ hpos] using h2
  have hs : step m = 2 * step (m+1) := by unfold step; rw [pow_succ]; field_simp
  refine ⟨(k+1)*2+1, by omega, ?_, ?_⟩
  · exact h4.trans (by rw [← grid_scale m 1 (k+1)]; exact grid_strict _ (by omega))
  · change grid (m+1) ((k+1)*2+1+1) < b
    rw [show (k+1)*2+1+1=(k+2)*2^1 by omega, grid_scale m 1]
    rw [show k+2=k+1+1 by omega, grid_succ m (k+1), grid_succ m k, hs]
    linarith

noncomputable def fx (z : Square) : ℝ := 1 - (z.1 : ℝ)
noncomputable def gy (z : Square) : ℝ := 1 - (z.2 : ℝ)

lemma reco {n : ℕ} (x : TableIndex n) :
    1 - (plotCoord (reverseBits x) : ℝ) = grid n (rv n x.rev.val) := by
  rw [rv_fin, rev_compl]
  change 1 - (↑((reverseBits x).val+1 : ℕ) : ℝ)/_ = _
  have hp := (reverseBits x).isLt
  have he : (reverseBits x).rev.val + ((reverseBits x).val+1) = 2^n := by
    rw [Fin.val_rev]; omega
  have he' : ((reverseBits x).rev.val : ℝ) + ((reverseBits x).val + 1 : ℝ) = 2^n := by
    exact_mod_cast he
  unfold grid
  rw [Nat.cast_add, Nat.cast_one]
  field_simp
  linarith

lemma plot_reflected {n : ℕ} (A : Shelf (TableIndex n)) (z : Square)
    (hz : z ∈ (plot A : Set Square)) :
    ∃ p q : TableIndex n, fx z = grid n (rv n p.val) ∧ gy z = grid n (rv n (bop A p.val q.val)) := by
  change z ∈ range (fun t : TableIndex n × TableIndex n => (plotCoord t.1, plotCoord (reorderedOp A t.1 t.2))) at hz
  obtain ⟨⟨a,b⟩,rfl⟩ := hz
  refine ⟨(reverseBits a).rev, (reverseBits b).rev, ?_, ?_⟩
  · simpa only [fx, rev_invol] using reco (reverseBits a)
  · have hi (x : TableIndex n) : idx _ x.val (by positivity) = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    simpa only [gy, reorderedOp, bop, hi, Fin.rev_rev] using reco (@Shelf.act _ A (reverseBits a) (reverseBits b))

lemma closed_limit {Y : Type*} [MetricSpace Y] {F : ℕ → NonemptyCompacts Y}
    {C : NonemptyCompacts Y} (hC : Tendsto F atTop (𝓝 C)) {s : Set Y} (hs : IsClosed s)
    (m : ℕ) (hsub : ∀ n ≥ m, (F n : Set Y) ⊆ s) : (C : Set Y) ⊆ s := by
  intro z hz
  have hne : s.Nonempty := (F m).nonempty.mono (hsub m le_rfl)
  by_contra hn
  have hp := (hs.notMem_iff_infDist_pos hne).mp hn
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hC _ hp
  let n := max N m
  have hd : Metric.hausdorffDist (F n : Set Y) (C : Set Y) < Metric.infDist z s := by
    change dist (F n) C < _
    exact hN n (le_max_left ..)
  obtain ⟨x,hx,hx'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hz hd
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (F n).nonempty C.nonempty
      (F n).isCompact.isBounded C.isCompact.isBounded)
  rw [dist_comm] at hx'
  exact (not_lt_of_ge (Metric.infDist_le_dist_of_mem (hsub n (le_max_right ..) hx))) hx'

lemma limit_cells (A : ∀ n, Shelf (TableIndex n)) (hA : ∀ n, HasLaverSuccessor (A n))
    {C : NonemptyCompacts Square} (hC : Tendsto (fun n => plot (A n)) atTop (𝓝 C))
    (m : ℕ) (z : Square) (hz : z ∈ (C : Set Square)) :
    ∃ p q : TableIndex m, fx z ∈ cell m (rv m p.val) ∧ gy z ∈ cell m (rv m (bop (A m) p.val q.val)) := by
  let K : Set Square := ⋃ p : TableIndex m, ⋃ q : TableIndex m,
    fx ⁻¹' (cell m (rv m p.val)) ∩ gy ⁻¹' (cell m (rv m (bop (A m) p.val q.val)))
  have hK : IsClosed K := by
    apply isClosed_iUnion_of_finite
    intro p
    apply isClosed_iUnion_of_finite
    intro q
    exact (isClosed_Icc.preimage (by unfold fx; fun_prop)).inter
      (isClosed_Icc.preimage (by unfold gy; fun_prop))
  have H := closed_limit hC hK m (fun n hmn => by
    intro w hw
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨p,q,hp,hq⟩ := plot_reflected (A (m+d)) w hw
    have he := bop_proj (A (m+d)) (A m) (hA _) (hA _) hmn p.val p.isLt q.val q.isLt
    have hp' : fx w ∈ cell (m+d) (rv (m+d) p.val) := by
      rw [hp]; exact ⟨le_rfl, (grid_strict _).monotone (by omega)⟩
    have hq' : gy w ∈ cell (m+d) (rv (m+d) (bop (A (m+d)) p.val q.val)) := by
      rw [hq]; exact ⟨le_rfl, (grid_strict _).monotone (by omega)⟩
    have pp := cell_div m d _ hp'
    have qq := cell_div m d _ hq'
    rw [rv_high] at pp
    rw [rv_high, he] at qq
    exact mem_iUnion.mpr ⟨idx _ p.val (by positivity), mem_iUnion.mpr ⟨idx _ q.val (by positivity),pp,qq⟩⟩)
  simpa only [K, mem_iUnion, mem_inter_iff, mem_preimage] using H hz

lemma right_bound (A : ∀ n, Shelf (TableIndex n)) (hA : ∀ n, HasLaverSuccessor (A n))
    {C : NonemptyCompacts Square} (hC : Tendsto (fun n => plot (A n)) atTop (𝓝 C))
    {m k : ℕ} (hk : k < 2^m) (hk0 : 0 < k) (d : ℕ) {z : Square} (hz : z ∈ (C : Set Square))
    (hl : grid m k < fx z) (hr : fx z < grid m k + step (m+d)) :
    ∃ j : Fin (2^m), grid m j.val ≤ gy z ∧ gy z ≤ grid m j.val + step (m+d) := by
  obtain ⟨p,q,hp,hq⟩ := limit_cells A hA hC (m+d) z hz
  have e : rv (m+d) p.val = k * 2^d :=
    cell_unique (by rwa [grid_scale]) (by rwa [grid_succ, grid_scale]) hp
  let p₀ := rv m k
  have hp₀ : p₀ < 2^m := rv_lt _ _
  have hp₁ : p₀ < 2^(m+d) := hp₀.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hs : rv (m+d) p₀ = rv (m+d) p.val := by
    rw [e, rv_shift m d _ hp₀]
    dsimp [p₀]
    rw [rv_inv _ _ hk]
  have hpp : p.val = p₀ := by
    have h := congrArg (rv (m+d)) hs
    rwa [rv_inv _ _ hp₁, rv_inv _ _ p.isLt, eq_comm] at h
  have hp0 : 0 < p.val := by
    by_contra! hh
    have hh' : rv m p₀ = 0 := by rw [← hpp, show p.val = 0 by omega, rv_zero]
    rw [show rv m p₀ = k from rv_inv _ _ hk] at hh'
    omega
  have hb : bop (A (m+d)) p.val q.val < 2^m :=
    ((bop_bounds (A (m+d)) (hA _)).2 p.val p.isLt hp0 q.val q.isLt).trans (hpp ▸ hp₀)
  refine ⟨⟨rv m (bop (A (m+d)) p.val q.val),rv_lt _ _⟩, ?_, ?_⟩
  · have hh := hq.1
    rwa [rv_shift m d _ hb, grid_scale] at hh
  · have hh := hq.2
    rwa [grid_succ, rv_shift m d _ hb, grid_scale] at hh

lemma right_hit {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) {S : Set X} (hs : IsCompact S)
    (hc : IsPreconnected S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    {m k : ℕ} (hx' : f x < grid m k) (hy' : grid m k < f y)
    (hnear : ∀ d z, grid m k < f z → f z < grid m k + step (m+d) →
      ∃ j : Fin (2^m), grid m j.val ≤ g z ∧ g z ≤ grid m j.val + step (m+d)) :
    ∃ z ∈ S, Dy (f z) ∧ Dy (g z) := by
  let t := grid m k
  let V : Set ℝ := range (fun j : Fin (2^m) => grid m j.val)
  have hV : IsClosed V := (finite_range _).isClosed
  have hVne : V.Nonempty := ⟨grid m 0, ⟨⟨0, by positivity⟩, rfl⟩⟩
  let F (z : X) := max |f z - t| (Metric.infDist (g z) V)
  have hF : Continuous F := (hf.sub continuous_const).abs.max
    ((Metric.continuous_infDist_pt V).comp hg)
  obtain ⟨z, hz, hmin⟩ := hs.exists_isMinOn ⟨x,hx⟩ hF.continuousOn
  have H (d : ℕ) : F z ≤ step (m+d) := by
    let a := min (f y) (t + step (m+d))
    have ha : t < a := lt_min hy' (by linarith [step_pos (m+d)])
    have hu : t < (t+a)/2 := by linarith
    have hv : (t+a)/2 < a := by linarith
    have hab : (t+a)/2 ∈ Icc (f x) (f y) :=
      ⟨(hx'.trans hu).le, (hv.trans_le (min_le_left _ _)).le⟩
    obtain ⟨w,hw,hw'⟩ := (hc.image f hf.continuousOn).ordConnected.out
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hab
    have hwt : t < f w := hw' ▸ hu
    have hws : f w < t + step (m+d) := hw' ▸ hv.trans_le (min_le_right _ _)
    obtain ⟨j,hj,hj'⟩ := hnear d w hwt hws
    apply (hmin hw).trans
    apply max_le
    · rw [abs_of_nonneg (sub_nonneg.mpr hwt.le)]; linarith
    · apply (Metric.infDist_le_dist_of_mem (show grid m j.val ∈ V from ⟨j,rfl⟩)).trans
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj)]
      linarith
  have hZ : F z ≤ 0 := by
    by_contra! h
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp step_tendsto _ h
    have e := hN (m+N) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_pos (step_pos _)] at e
    exact (not_lt_of_ge (H N)) e
  have h1 : |f z - t| ≤ 0 := (le_max_left _ _).trans hZ
  have h2 : Metric.infDist (g z) V = 0 := le_antisymm ((le_max_right _ _).trans hZ) Metric.infDist_nonneg
  obtain ⟨j,hj⟩ := (hV.mem_iff_infDist_zero hVne).mpr h2
  exact ⟨z,hz,⟨m,k,sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))⟩,⟨m,j.val,hj.symm⟩⟩

lemma vertical_dy (A : ∀ n, Shelf (TableIndex n)) (hA : ∀ n, HasLaverSuccessor (A n))
    {C : NonemptyCompacts Square} (hC : Tendsto (fun n => plot (A n)) atTop (𝓝 C))
    {u a b : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hab : a < b)
    (hseg : ∀ v ∈ Icc a b, ∃ w : Square, w ∈ (C : Set Square) ∧ fx w = u ∧ gy w = v) : Dy u := by
  classical
  by_contra hnd
  obtain ⟨w,hw,hwu,hwv⟩ := hseg a ⟨le_rfl,hab.le⟩
  have H (n : ℕ) : ∃ k, u ∈ cell n k := by
    obtain ⟨p,q,hp,hq⟩ := limit_cells A hA hC n w hw
    exact ⟨_,hwu ▸ hp⟩
  choose k hk using H
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp step_tendsto (min u ((b-a)/4)) (lt_min hu (by linarith))
  obtain ⟨n,hn,heven⟩ := cell_even_often hnd k hk (N+1)
  have htight := hN n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_pos (step_pos _)] at htight
  have hsx := htight.trans_le (min_le_left _ _)
  have hsy := htight.trans_le (min_le_right _ _)
  have hkpos : 0 < k n := by
    by_contra! H
    have hh := (hk n).2
    rw [show k n = 0 by omega, grid_succ] at hh
    have hzero : grid n 0 = 0 := by simp [grid]
    linarith
  obtain ⟨j,hjo,hja,hjb⟩ := odd_cell_between ha (by omega : 0 < n) (by linarith : 4 * step n < b-a)
  let v := grid n j + step n/2
  have hvl : grid n j < v := by dsimp [v]; linarith [step_pos n]
  have hvr : v < grid n (j+1) := by rw [grid_succ]; dsimp [v]; linarith [step_pos n]
  obtain ⟨z,hz,hzu,hzv⟩ := hseg v ⟨(hja.trans hvl).le,(hvr.trans hjb).le⟩
  obtain ⟨p,q,hp,hq⟩ := limit_cells A hA hC n z hz
  have hpk : rv n p.val = k n := cell_scale_unique hnd (hk n) _ (hzu ▸ hp)
  have hqj : rv n (bop (A n) p.val q.val) = j := cell_unique hvl hvr (hzv ▸ hq)
  have hp0 : 0 < p.val := by
    by_contra! H
    rw [show p.val = 0 by omega, rv_zero] at hpk
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hh : p.val < 2^m := by
    have hh := rv_half m (k (m+1)) heven
    rwa [← hpk, rv_inv _ _ p.isLt] at hh
  have hb := ((bop_bounds (A (m+1)) (hA _)).2 p.val p.isLt hp0 q.val q.isLt).trans hh
  have eq := rv_shift m 1 _ hb
  rw [hqj, pow_one] at eq
  omega

lemma baire_contra {X : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    (f g : X → ℝ) (hi : Function.Injective (fun x => (f x,g x)))
    (hit : ∀ x : X, ∃ z ∈ connectedComponent x, Dy (f z) ∧ Dy (g z))
    (hn : ¬ ∃ x : X, (interior (connectedComponent x)).Nonempty) : False := by
  let D : Set ℝ := range (fun p : ℕ × ℕ => grid p.1 p.2)
  have hD : D.Countable := countable_range _
  let I : Set X := (fun x => (f x, g x)) ⁻¹' (D ×ˢ D)
  have hI : I.Countable := (hD.prod hD).preimage hi
  have : Countable I := hI.to_subtype
  have H : Dense (⋂ x : I, (connectedComponent x.val)ᶜ) := by
    apply dense_iInter_of_isOpen
    · intro i; exact isClosed_connectedComponent.isOpen_compl
    · intro i
      rw [← interior_eq_empty_iff_dense_compl]
      exact not_nonempty_iff_eq_empty.mp (fun h => hn ⟨i.val,h⟩)
  obtain ⟨x,hx⟩ := H.nonempty
  obtain ⟨z,hz,⟨n,k,hnk⟩,⟨m,j,hmj⟩⟩ := hit x
  have hz' : z ∈ I := ⟨⟨(n,k),hnk.symm⟩,⟨(m,j),hmj.symm⟩⟩
  exact (mem_iInter.mp hx ⟨z,hz'⟩) ((connectedComponent_eq hz) ▸ mem_connectedComponent (x := x))

end OMALaver

open OMALaver

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260524.main) := by
  classical
  rintro ⟨A, hA, C, hC, _, _, hint, _, hsingle, _⟩
  have hA' (n : ℕ) := (hA n).1
  let X := ↥(C : Set Square)
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.isCompact
  have : Nonempty X := by obtain ⟨w,hw⟩ := C.nonempty; exact ⟨⟨w,hw⟩⟩
  let f (z : X) := fx z.val
  let g (z : X) := gy z.val
  have hf : Continuous f := by unfold f fx; fun_prop
  have hg : Continuous g := by unfold g gy; fun_prop
  have f0 (z : X) : 0 ≤ f z := sub_nonneg.mpr z.val.1.property.2
  have f1 (z : X) : f z ≤ 1 := sub_le_self _ z.val.1.property.1
  have g0 (z : X) : 0 ≤ g z := sub_nonneg.mpr z.val.2.property.2
  have hi : Function.Injective (fun z : X => (f z,g z)) := by
    intro x y h
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · have h' := congrArg Prod.fst h
      change (1 : ℝ) - (x.val.1 : ℝ) = 1 - (y.val.1 : ℝ) at h'
      linarith
    · have h' := congrArg Prod.snd h
      change (1 : ℝ) - (x.val.2 : ℝ) = 1 - (y.val.2 : ℝ) at h'
      linarith
  apply baire_contra f g hi _ hint
  intro x
  let S : Set X := connectedComponent x
  have hx : x ∈ S := mem_connectedComponent
  have hs : IsCompact S := isClosed_connectedComponent.isCompact
  have hc : IsPreconnected S := isPreconnected_connectedComponent
  have hcross (y z : X) (hy : y ∈ S) (hz : z ∈ S) (hlt : f y < f z) :
      ∃ w ∈ S, Dy (f w) ∧ Dy (g w) := by
    obtain ⟨m,k,hl,hr⟩ := dy_dense (f0 y) hlt
    have hk0 : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega, grid, Nat.cast_zero, zero_div] at hl
      exact (not_lt_of_ge (f0 y)) hl
    have hk : k < 2^m := by
      by_contra! h
      have hh := (grid_strict m).monotone h
      have e : grid m (2^m) = 1 := by simp [grid]
      rw [e] at hh
      linarith [f1 z]
    exact right_hit hf hg hs hc hy hz hl hr (fun d w h₁ h₂ => right_bound A hA' hC hk hk0 d w.property h₁ h₂)
  by_cases hflat : ∀ z ∈ S, f z = f x
  · have hne : ∃ z ∈ S, z ≠ x := by
      by_contra! hh
      apply hsingle
      refine ⟨x, ?_⟩
      ext y
      exact ⟨fun hy => mem_singleton_iff.mpr (hh y hy), fun hy => (mem_singleton_iff.mp hy).symm ▸ hx⟩
    obtain ⟨z,hz,hne⟩ := hne
    have hgy : g x ≠ g z := by
      intro h
      exact hne (hi (Prod.ext (hflat z hz) h.symm))
    have H (y z : X) (hy : y ∈ S) (hz : z ∈ S) (hlt : g y < g z) :
        ∃ w ∈ S, Dy (f w) ∧ Dy (g w) := by
      have hseg (v : ℝ) (hv : v ∈ Icc (g y) (g z)) : ∃ w ∈ S, g w = v :=
        (hc.image g hg.continuousOn).ordConnected.out (mem_image_of_mem _ hy) (mem_image_of_mem _ hz) hv
      have hd : Dy (f x) := by
        by_cases hh : 0 < f x
        · exact vertical_dy A hA' hC hh (g0 y) hlt (fun v hv => by
            obtain ⟨w,hw,hwv⟩ := hseg v hv
            exact ⟨w.val,w.property,hflat w hw,hwv⟩)
        · exact ⟨0,0,by have he : f x = 0 := le_antisymm (le_of_not_gt hh) (f0 x); simp [he,grid]⟩
      obtain ⟨n,k,h₁,h₂⟩ := dy_dense (g0 y) hlt
      obtain ⟨w,hw,hwg⟩ := hseg _ ⟨h₁.le,h₂.le⟩
      exact ⟨w,hw,(hflat w hw).symm ▸ hd,⟨n,k,hwg⟩⟩
    rcases lt_or_gt_of_ne hgy with hh | hh
    · exact H x z hx hz hh
    · exact H z x hz hx hh
  · push Not at hflat
    obtain ⟨z,hz,hne⟩ := hflat
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact hcross z x hz hx hh
    · exact hcross x z hx hz hh
