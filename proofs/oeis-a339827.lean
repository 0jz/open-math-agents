import OMAStatements.S_oeis_a339827

namespace OMA.S_oeis_a339827

noncomputable abbrev phi : ℝ := Real.goldenRatio
noncomputable abbrev step : ℝ := 2 * phi

lemma rotation_hit (b l u : ℝ) (hlu : l < u) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ ∃ z : ℤ, b + (k : ℝ) * step - z ∈ Set.Ioo l u := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let q : ℝ → AddCircle (1 : ℝ) := fun x => x
  have hstep : Irrational step := by
    simpa only [Int.cast_ofNat] using Real.goldenRatio_irrational.intCast_mul (m := 2) (by norm_num)
  have hd : DenseRange (fun n : ℕ => n • q step) := by
    apply denseRange_zsmul_iff_nsmul.mp
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa only [div_one] using hstep
  have hq : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  let s := Set.Ioo (l - (b + (K : ℝ) * step)) (u - (b + (K : ℝ) * step))
  have hne : s.Nonempty := Set.nonempty_Ioo.mpr (sub_lt_sub_right hlu _)
  obtain ⟨n, r, hr, he⟩ := hd.exists_mem_open (hq s isOpen_Ioo) (hne.image q)
  have hn : q ((n : ℝ) * step) = n • q step := by
    rw [← nsmul_eq_mul]
    exact AddCircle.coe_nsmul 1
  have heq : q ((n : ℝ) * step - r) = 0 := by
    rw [show q ((n : ℝ) * step - r) = q ((n : ℝ) * step) - q r from AddCircle.coe_sub 1 _ _,
      he, hn, sub_self]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp heq
  rw [zsmul_eq_mul, mul_one] at hz
  refine ⟨n + K, by omega, z, ?_⟩
  rw [Nat.cast_add, add_mul, hz]
  rcases hr with ⟨hrl, hru⟩
  exact ⟨by linarith, by linarith⟩

noncomputable def symbol (x : ℝ) : ℤ := 2 - ⌊x + phi⌋ + ⌊x⌋

lemma symbol_int_add (x : ℝ) (z : ℤ) : symbol (x + z) = symbol x := by
  unfold symbol
  rw [show x + (z : ℝ) + phi = (x + phi) + z by ring]
  simp only [Int.floor_add_intCast]
  omega

lemma floor_local (x : ℝ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ d : ℝ, 0 ≤ d → d < ε → ⌊x + d⌋ = ⌊x⌋ := by
  refine ⟨(⌊x⌋ : ℝ) + 1 - x, sub_pos.mpr (Int.lt_floor_add_one x), ?_⟩
  intro d hd hlt
  exact Int.floor_eq_iff.mpr ⟨le_trans (Int.floor_le x) (by linarith), by linarith⟩

lemma word_local (x : ℝ) (n : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ d : ℝ, 0 ≤ d → d < ε → ∀ j : ℕ, j < n →
      symbol (x + (j : ℝ) * step + d) = symbol (x + (j : ℝ) * step) := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, by intros; omega⟩
  | succ n ih =>
    obtain ⟨ε, hε, h⟩ := ih
    obtain ⟨a, ha, h₁⟩ := floor_local (x + (n : ℝ) * step)
    obtain ⟨b, hb, h₂⟩ := floor_local (x + (n : ℝ) * step + phi)
    refine ⟨min ε (min a b), lt_min hε (lt_min ha hb), ?_⟩
    intro d hd hde j hj
    obtain hj | rfl : j < n ∨ j = n := by omega
    · exact h d hd (hde.trans_le (min_le_left _ _)) j hj
    · have hdm := hde.trans_le (min_le_right ε (min a b))
      unfold symbol
      rw [h₁ d hd (hdm.trans_le (min_le_left _ _)),
        show x + (j : ℝ) * step + d + phi = x + (j : ℝ) * step + phi + d by ring,
        h₂ d hd (hdm.trans_le (min_le_right _ _))]

lemma both_languages (b x : ℝ) (n K : ℕ) : ∃ k : ℕ, K ≤ k ∧
    ∀ j : ℕ, j < n → symbol (b + (k : ℝ) * step + (j : ℝ) * step) =
      symbol (x + (j : ℝ) * step) := by
  obtain ⟨ε, hε, h⟩ := word_local x n
  obtain ⟨k, hk, z, hz⟩ := rotation_hit b x (x + ε) (by linarith) K
  let d := b + (k : ℝ) * step - (z : ℝ) - x
  have hdl : 0 ≤ d := by dsimp [d]; linarith [hz.1]
  have hdu : d < ε := by dsimp [d]; linarith [hz.2]
  refine ⟨k, hk, fun j hj => ?_⟩
  rw [show b + (k : ℝ) * step + (j : ℝ) * step = x + (j : ℝ) * step + d + z by dsimp [d]; ring,
    symbol_int_add, h d hdl hdu j hj]

lemma even_formula (i j : ℕ) : a339824 (i + j) = symbol (phi + (i : ℝ) * step + (j : ℝ) * step) := by
  unfold a339824 symbol
  push_cast
  congr 2 <;> ring

lemma odd_formula (i j : ℕ) : a339825 (i + j) = symbol (step + (i : ℝ) * step + (j : ℝ) * step) := by
  unfold a339825 symbol
  push_cast
  congr 2 <;> ring

lemma symbol_one {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 2 - phi) : symbol r = 1 := by
  have hlo : 1 < phi := Real.one_lt_goldenRatio
  have hf : ⌊r⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h₀, by linarith⟩
  have hg : ⌊r + phi⌋ = 1 := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  simp [symbol, hf, hg]

lemma symbol_zero {r : ℝ} (h₀ : 2 - phi < r) (h₁ : r < 1) : symbol r = 0 := by
  have hhi : phi < 2 := Real.goldenRatio_lt_two
  have hf : ⌊r⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, h₁⟩
  have hg : ⌊r + phi⌋ = 2 := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  simp [symbol, hf, hg]

lemma no_identical (k : ℕ) : ∃ j : ℕ, a339824 (k + j) ≠ a339825 j := by
  let x := phi + (k : ℝ) * step
  let y := step
  let t := 2 - phi
  let δ := Int.fract (x - y)
  have ht₀ : 0 < t := sub_pos.mpr Real.goldenRatio_lt_two
  have ht₁ : t < 1 := by dsimp [t]; linarith [Real.one_lt_goldenRatio]
  have hirr : Irrational (x - y) := by
    have hm : (2 * (k : ℤ) - 1) ≠ 0 := by omega
    have H := Real.goldenRatio_irrational.intCast_mul hm
    convert H using 1
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    dsimp [x, y]
    ring
  have hd₀ : 0 < δ := Int.fract_pos.mpr (hirr.ne_int _)
  have hd₁ : δ < 1 := Int.fract_lt_one _
  have hlu : max 0 (t - δ) < min t (1 - δ) := by
    exact lt_min (max_lt ht₀ (by linarith)) (max_lt (by linarith) (by linarith))
  obtain ⟨j, _, z, hz⟩ := rotation_hit y _ _ hlu 0
  let r := y + (j : ℝ) * step - (z : ℝ)
  have hrl : max 0 (t - δ) < r := hz.1
  have hru : r < min t (1 - δ) := hz.2
  have h₁ : symbol r = 1 := symbol_one ((le_max_left _ _).trans hrl.le) (hru.trans_le (min_le_left _ _))
  have h₀ : symbol (r + δ) = 0 := by
    apply symbol_zero
    · change t < r + δ
      linarith [(le_max_right 0 (t - δ)).trans_lt hrl]
    · linarith [hru.trans_le (min_le_right t (1 - δ))]
  have he : x + (j : ℝ) * step = r + δ + (↑(z + ⌊x - y⌋) : ℝ) := by
    change x + (j : ℝ) * step = (y + (j : ℝ) * step - z) +
      ((x - y) - (⌊x - y⌋ : ℝ)) + (↑(z + ⌊x - y⌋) : ℝ)
    rw [Int.cast_add]
    ring
  have ho := odd_formula 0 j
  rw [zero_add] at ho
  simp only [Nat.cast_zero, zero_mul, add_zero] at ho
  refine ⟨j, ?_⟩
  rw [even_formula, ho]
  change symbol (x + (j : ℝ) * step) ≠ symbol (y + (j : ℝ) * step)
  rw [he, show y + (j : ℝ) * step = r + z by dsimp only [r]; ring,
    symbol_int_add, symbol_int_add, h₀, h₁]
  norm_num

lemma no_bounded_prefix (B : ℕ) : ∃ n : ℕ, ∀ k ≤ B, ¬ blockMatches k 0 n := by
  induction B with
  | zero =>
    obtain ⟨j, hj⟩ := no_identical 0
    refine ⟨j + 1, fun k hk hm => ?_⟩
    obtain rfl : k = 0 := by omega
    exact hj (by simpa only [zero_add] using hm j (by omega))
  | succ B ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨j, hj⟩ := no_identical (B + 1)
    refine ⟨n + j + 1, fun k hk hm => ?_⟩
    obtain hk | rfl : k ≤ B ∨ k = B + 1 := by omega
    · exact hn k hk (fun i hi => hm i (by omega))
    · exact hj (by simpa only [zero_add] using hm j (by omega))

end OMA.S_oeis_a339827

open OMA.S_oeis_a339827

theorem OMA.solution : type_of% @OMA.S_oeis_a339827.main := by
  classical
  have h : ∀ n : ℕ+, ∃ k : ℕ, blockMatches k 0 (n : ℕ) := by
    intro n
    obtain ⟨k, _, hk⟩ := both_languages phi step (n : ℕ) 0
    refine ⟨k, fun j hj => ?_⟩
    simpa only [even_formula, odd_formula, Nat.cast_zero, zero_mul, add_zero] using hk j hj
  refine ⟨h, ?_, ?_⟩
  · intro hf
    obtain ⟨B, hB⟩ := hf.bddAbove
    obtain ⟨n, hn⟩ := no_bounded_prefix B
    let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    have hle : a339827 h m ≤ B := hB (Set.mem_range_self m)
    change Nat.find (h m) + 1 ≤ B at hle
    exact hn (Nat.find (h m)) (by omega) (fun j hj => Nat.find_spec (h m) j (by change j < n + 1; omega))
  · intro _ i n hf
    obtain ⟨B, hB⟩ := hf.bddAbove
    obtain ⟨k, hk, hm⟩ := both_languages step (phi + (i : ℝ) * step) (n : ℕ) (B + 1)
    have hm' : blockMatches i k (n : ℕ) := by
      intro j hj
      rw [even_formula, odd_formula]
      exact (hm j hj).symm
    have : k ≤ B := hB hm'
    omega
