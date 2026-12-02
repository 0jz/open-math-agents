import OMAStatements.S_mo_134498

open Set Filter MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.S_mo_134498

structure Block (n : ℕ) (r : ℝ) where
  grid : ℕ
  pos : 0 < grid
  support : Finset ℕ+
  large : ∀ q ∈ support, n + 1 < (q : ℕ)
  divides : ∀ q ∈ support, (q : ℕ) ∣ grid
  mass : (n : ℝ) ≤ ∑ q ∈ support, r * ((q : ℕ) : ℝ) / grid

lemma block_exists (n : ℕ) {r : ℝ} (hr : 0 < r) : Nonempty (Block n r) := by
  obtain ⟨k, hk⟩ := (eventually_atTop.mp
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop ((n : ℝ) / r)))
  have hsum := hk k le_rfl
  let B := (n + 2) * k.factorial
  have hB : 0 < B := Nat.mul_pos (by omega) (Nat.factorial_pos k)
  have hd (i : Fin k) : (i.val + 1) ∣ k.factorial :=
    Nat.dvd_factorial (by omega) (by have := i.isLt; omega)
  have he (i : Fin k) : B / (i.val + 1) * (i.val + 1) = B :=
    Nat.div_mul_cancel (dvd_mul_of_dvd_right (hd i) _)
  have hl (i : Fin k) : n + 1 < B / (i.val + 1) := by
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (by omega)).2
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.factorial_pos k) (hd i))
  let f : Fin k ↪ ℕ+ := ⟨fun i => ⟨B / (i.val + 1), by have := hl i; omega⟩, by
    intro i j hij
    have hh := congrArg (fun q : ℕ+ => (q : ℕ)) hij
    change B / (i.val + 1) = B / (j.val + 1) at hh
    have hm : B / (i.val + 1) * (i.val + 1) = B / (i.val + 1) * (j.val + 1) := by
      rw [he i, hh, he j]
    have hn := Nat.eq_of_mul_eq_mul_left (by have := hl i; omega) hm
    exact Fin.ext (by omega)⟩
  refine ⟨⟨B, hB, Finset.univ.map f, ?_, ?_, ?_⟩⟩
  · intro q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hq
    exact hl i
  · intro q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨i.val + 1, (he i).symm⟩
  · rw [Finset.sum_map]
    have hv (i : Fin k) : r * (((f i : ℕ+) : ℕ) : ℝ) / B = r * (1 / ((i.val : ℝ) + 1)) := by
      have hcast : (((f i : ℕ+) : ℕ) : ℝ) * ((i.val : ℝ) + 1) = (B : ℝ) := by
        exact_mod_cast he i
      have hi : 0 < (i.val : ℝ) + 1 := by positivity
      have hb : 0 < (B : ℝ) := by exact_mod_cast hB
      rw [mul_div_assoc]
      congr 1
      exact (div_eq_div_iff hb.ne' hi.ne').2 (by simpa using hcast)
    simp_rw [hv, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 1 / ((i : ℝ) + 1))]
    simpa [mul_comm] using (div_le_iff₀ hr).mp hsum

def gridSet (B : ℕ) (r : ℝ) : Set ℝ :=
  ⋃ j : Fin (B + 1), Ioo ((((j : ℕ) : ℝ) - r) / B) ((((j : ℕ) : ℝ) + r) / B)

lemma grid_measure (B : ℕ) (hB : 0 < B) (r : ℝ) (hr : 0 ≤ r) :
    volume (gridSet B r) ≤ ENNReal.ofReal (4 * r) := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  unfold gridSet
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  simp only [Real.volume_Ioo]
  have hw (j : Fin (B + 1)) : (((j : ℕ) : ℝ) + r) / B - (((j : ℕ) : ℝ) - r) / B = 2 * r / B := by ring
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc]
  apply (div_le_iff₀ hb).2
  have hb1 : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  nlinarith [mul_nonneg (sub_nonneg.mpr hb1) hr]

lemma mem_grid (B : ℕ) (hB : 0 < B) {q : ℕ+} (hd : (q : ℕ) ∣ B)
    {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hr : r ≤ 1) (p : ℤ)
    (hp : |((q : ℕ) : ℝ) * x - (p : ℝ)| < r * ((q : ℕ) : ℝ) / B) : x ∈ gridSet B r := by
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! hn
    have hz : k = 0 := by omega
    simp [hz] at hk
    omega
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hkpos
  have he : (B : ℝ) = ((q : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
  let j : ℤ := p * (k : ℤ)
  have hj : (B : ℝ) * x - (j : ℝ) = (k : ℝ) * (((q : ℕ) : ℝ) * x - (p : ℝ)) := by
    dsimp [j]
    push_cast
    rw [he]
    ring
  have ht : |(B : ℝ) * x - (j : ℝ)| < r := by
    rw [hj, abs_mul, abs_of_pos hk']
    have hh := (lt_div_iff₀ hb).1 hp
    rw [he] at hh
    have hq : 0 < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
    apply (lt_of_mul_lt_mul_right ?_ hq.le)
    linear_combination hh
  have hl := (abs_lt.mp ht).1
  have hu := (abs_lt.mp ht).2
  have hx₀ := mul_nonneg hb.le hx.1
  have hx₁ := mul_le_mul_of_nonneg_left hx.2 hb.le
  have hlow : (-1 : ℝ) < (j : ℝ) := by linarith
  have hhigh : (j : ℝ) < (B : ℝ) + 1 := by linarith
  have hlow' : (-1 : ℤ) < j := by exact_mod_cast hlow
  have hhigh' : j < (B : ℤ) + 1 := by exact_mod_cast hhigh
  have hjn : 0 ≤ j := by omega
  have hcoe : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hjn
  refine mem_iUnion.2 ⟨⟨j.toNat, by omega⟩, ?_⟩
  change ((j.toNat : ℝ) - r) / B < x ∧ x < ((j.toNat : ℝ) + r) / B
  rw [hcoe, div_lt_iff₀ hb, lt_div_iff₀ hb]
  constructor <;> linarith

end OMA.S_mo_134498

open OMA.S_mo_134498

theorem OMA.solution : type_of% @OMA.S_mo_134498.main := by
  classical
  let r (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr1 (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let b (n : ℕ) : Block n (r n) := Classical.choice (block_exists n (hr n))
  let w (n : ℕ) (q : ℕ+) : ℝ := r n * ((q : ℕ) : ℝ) / (b n).grid
  let v (q : ℕ+) : Finset ℝ := insert 0 ((Finset.range (q : ℕ)).image
    (fun n => if q ∈ (b n).support then w n q else 0))
  let ψ (q : ℕ+) : ℝ := (v q).max' (by simp [v])
  have h0 (q : ℕ+) : 0 ≤ ψ q := Finset.le_max' _ _ (by simp [v])
  have hval (n : ℕ) (q : ℕ+) (hq : q ∈ (b n).support) : w n q ≤ ψ q := by
    apply Finset.le_max'
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨n, Finset.mem_range.mpr (by have := (b n).large q hq; omega), if_pos hq⟩
  have hchoose (q : ℕ+) (hq : 0 < ψ q) : ∃ n, q ∈ (b n).support ∧ ψ q = w n q := by
    have hm : ψ q ∈ v q := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hm with he | he
    · exact (hq.ne' he).elim
    obtain ⟨n, -, hn⟩ := Finset.mem_image.mp he
    by_cases hs : q ∈ (b n).support
    · exact ⟨n, hs, by simpa only [if_pos hs] using hn.symm⟩
    · exact (hq.ne' (by simpa only [if_neg hs] using hn.symm)).elim
  have hdiv : ¬ Summable ψ := by
    intro hs
    obtain ⟨n, hn⟩ := exists_nat_gt (∑' q, ψ q)
    apply hn.not_ge
    calc
      (n : ℝ) ≤ ∑ q ∈ (b n).support, w n q := (b n).mass
      _ ≤ ∑ q ∈ (b n).support, ψ q := Finset.sum_le_sum (hval n)
      _ ≤ ∑' q, ψ q := hs.sum_le_tsum _ (fun q _ => h0 q)
  refine ⟨ψ, h0, ?_, hdiv, ?_⟩
  · intro ha
    have hz : ψ 1 = 0 := by
      apply le_antisymm _ (h0 1)
      by_contra! hp
      obtain ⟨n, hn, -⟩ := hchoose 1 hp
      have hl := (b n).large 1 hn
      change n + 1 < 1 at hl
      omega
    have hzall : ψ = 0 := by
      funext q
      change ψ q = 0
      refine le_antisymm ?_ (h0 q)
      have hq : (1 : ℕ+) ≤ q := by change 1 ≤ (q : ℕ); exact q.pos
      simpa only [hz] using ha hq
    exact hdiv (hzall ▸ summable_zero)
  let U (n : ℕ) : Set ℝ := gridSet (b n).grid (r n)
  have hfinite : (∑' n, volume (U n)) ≠ ⊤ := by
    have hs : Summable (fun n => 4 * r n) := summable_geometric_two.mul_left 4
    apply ne_of_lt
    calc
      (∑' n, volume (U n)) ≤ ∑' n, ENNReal.ofReal (4 * r n) :=
        ENNReal.tsum_le_tsum (fun n => grid_measure (b n).grid (b n).pos (r n) (hr n).le)
      _ < ⊤ := hs.tsum_ofReal_lt_top
  have hnull : volume {x : ℝ | ∃ᶠ n in atTop, x ∈ U n} = 0 := by
    exact measure_setOfPred_frequently_eq_zero (μ := volume) (p := fun n x => x ∈ U n) hfinite
  apply le_antisymm _ bot_le
  change volume (approximationSet ψ) ≤ (0 : ℝ≥0∞)
  rw [← hnull]
  apply measure_mono
  rintro x ⟨hx, happrox⟩
  apply frequently_atTop.mpr
  intro K
  obtain ⟨q, hq, p, hp⟩ := happrox (∑ i ∈ Finset.range K, (b i).grid)
  obtain ⟨n, hn, he⟩ := hchoose q ((abs_nonneg _).trans_lt hp)
  have hd := (b n).divides q hn
  have hKn : K ≤ n := by
    by_contra! hlt
    have hg := Nat.le_of_dvd (b n).pos hd
    have hsum : (b n).grid ≤ ∑ i ∈ Finset.range K, (b i).grid :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (b i).grid) (Finset.mem_range.mpr hlt)
    omega
  rw [he] at hp
  exact ⟨n, hKn, mem_grid (b n).grid (b n).pos hd hx (hr1 n) p hp⟩
