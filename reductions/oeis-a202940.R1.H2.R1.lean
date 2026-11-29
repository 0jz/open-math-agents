import OMAReductions.R_oeis_a202940_R1
import Mathlib

namespace OMA.R_oeis_a202940_R1_H2_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_block_candidates : ∀ a : Fin 1000, 0 < a.val →
    ((Nat.digits 10 (a.val ^ 3)).toFinset.erase 0).card ≤ 2 →
    a.val ∈ ({1, 2, 3, 4, 7, 10, 11, 20, 30, 40, 70, 100, 101, 110,
      192, 200, 300, 400, 700, 888} : Finset ℕ) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem compatible_block_pairs :
    ∀ a b : ({1, 2, 3, 4, 7, 10, 11, 20, 30, 40, 70, 100, 101, 110,
      192, 200, 300, 400, 700, 888} : Finset ℕ),
      ¬ 10 ∣ b.val →
      (((Nat.digits 10 (b.val ^ 3) ++ Nat.digits 10 (3 * a.val * b.val ^ 2) ++
         Nat.digits 10 (3 * a.val ^ 2 * b.val) ++ Nat.digits 10 (a.val ^ 3)).toFinset).erase 0).card ≤ 2 →
      (a.val = 1 ∨ a.val = 10 ∨ a.val = 100) ∧ b.val = 1 := by decide

private theorem digits_padded_block (x y k : ℕ) (hlen : (Nat.digits 10 x).length ≤ k)
    (hy : 0 < y) : Nat.digits 10 (x + 10 ^ k * y) =
      Nat.digits 10 x ++ List.replicate (k - (Nat.digits 10 x).length) 0 ++ Nat.digits 10 y := by
  have e : (Nat.digits 10 x).length + (k - (Nat.digits 10 x).length) = k := by omega
  simpa only [e] using
    (Nat.digits_append_zeroes_append_digits (k := k - (Nat.digits 10 x).length)
      (n := x) (by decide : 1 < 10) hy).symm

/-- For widely separated blocks of at most three root digits, the only roots
whose cubes use three or fewer digits are powers of ten plus one. -/
theorem two_block_family (a b k : ℕ) (ha : 0 < a) (ha' : a < 1000)
    (hb : 0 < b) (hb' : b < 1000) (hk : 11 ≤ k) (h10 : ¬ 10 ∣ b)
    (hcard : (Nat.digits 10 ((a * 10 ^ k + b) ^ 3)).toFinset.card ≤ 3) :
    ∃ j : ℕ, a * 10 ^ k + b = 10 ^ j + 1 := by
  let c0 := b ^ 3
  let c1 := 3 * a * b ^ 2
  let c2 := 3 * a ^ 2 * b
  let c3 := a ^ 3
  have ba : a ≤ 1000 := by omega
  have bb : b ≤ 1000 := by omega
  have ten_digits (x : ℕ) (hx : x ≤ 9999999999) : (Nat.digits 10 x).length ≤ 10 :=
    (Nat.le_length_digits_le 10 _ _ hx).trans (by decide)
  have len0 : (Nat.digits 10 c0).length ≤ 10 := ten_digits _ <|
    (Nat.pow_le_pow_left bb 3).trans (by decide)
  have len1 : (Nat.digits 10 c1).length ≤ 10 := ten_digits _ <|
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 ba) (Nat.pow_le_pow_left bb 2)).trans (by decide)
  have len2 : (Nat.digits 10 c2).length ≤ 10 := ten_digits _ <|
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ba 2)) bb).trans (by decide)
  have hcubed : (a * 10 ^ k + b) ^ 3 = c0 + 10 ^ k * (c1 + 10 ^ k * (c2 + 10 ^ k * c3)) := by
    dsimp [c0, c1, c2, c3]
    ring
  have top : 0 < c3 := by dsimp [c3]; positivity
  let cubeDigits := (Nat.digits 10 ((a * 10 ^ k + b) ^ 3)).toFinset
  let blocks := Nat.digits 10 c0 ++ Nat.digits 10 c1 ++ Nat.digits 10 c2 ++ Nat.digits 10 c3
  have raw_sub : blocks.toFinset ⊆ cubeDigits := by
    intro d hd
    simp only [blocks, List.mem_toFinset, List.mem_append] at hd
    dsimp [cubeDigits]
    rw [hcubed, digits_padded_block _ _ _ (by omega) (by positivity),
      digits_padded_block c1 _ _ (by omega) (by positivity),
      digits_padded_block c2 _ _ (by omega) (by positivity)]
    simp only [List.mem_toFinset, List.mem_append]
    rcases hd with ((h0 | h1) | h2) | h3
    · exact Or.inl (Or.inl h0)
    · exact Or.inr (Or.inl (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h2)))
    · exact Or.inr (Or.inr (Or.inr h3))
  have zero_mem : 0 ∈ cubeDigits := by
    dsimp [cubeDigits]
    rw [hcubed, digits_padded_block _ _ _ (by omega) (by positivity)]
    have pad : 0 < k - (Nat.digits 10 c0).length := by omega
    simp [List.mem_replicate, Nat.ne_of_gt pad]
  have cube_nozero_card : (cubeDigits.erase 0).card ≤ 2 := by
    rw [Finset.card_erase_of_mem zero_mem]
    change cubeDigits.card ≤ 3 at hcard
    omega
  let nonzeroBlocks := blocks.toFinset.erase 0
  have block_sub : nonzeroBlocks ⊆ cubeDigits.erase 0 := by
    intro d hd
    obtain ⟨hnz, hm⟩ := Finset.mem_erase.mp hd
    exact Finset.mem_erase.mpr ⟨hnz, raw_sub hm⟩
  have block_small : nonzeroBlocks.card ≤ 2 := (Finset.card_le_card block_sub).trans cube_nozero_card
  have sub_a : ((Nat.digits 10 (a ^ 3)).toFinset.erase 0) ⊆ nonzeroBlocks := by
    intro d hd
    simp only [Finset.mem_erase, List.mem_toFinset] at hd
    simp only [nonzeroBlocks, blocks, Finset.mem_erase, List.mem_toFinset, List.mem_append]
    exact ⟨hd.1, Or.inr hd.2⟩
  have sub_b : ((Nat.digits 10 (b ^ 3)).toFinset.erase 0) ⊆ nonzeroBlocks := by
    intro d hd
    simp only [Finset.mem_erase, List.mem_toFinset] at hd
    simp only [nonzeroBlocks, blocks, Finset.mem_erase, List.mem_toFinset, List.mem_append]
    exact ⟨hd.1, Or.inl (Or.inl (Or.inl hd.2))⟩
  have a_mem := small_block_candidates ⟨a, ha'⟩ ha ((Finset.card_le_card sub_a).trans block_small)
  have b_mem := small_block_candidates ⟨b, hb'⟩ hb ((Finset.card_le_card sub_b).trans block_small)
  obtain ⟨ha_cases, heq⟩ := compatible_block_pairs ⟨a, a_mem⟩ ⟨b, b_mem⟩ h10 block_small
  change b = 1 at heq
  change a = 1 ∨ a = 10 ∨ a = 100 at ha_cases
  rcases ha_cases with h1 | h10' | h100
  · exact ⟨k, by simp [h1, heq]⟩
  · exact ⟨k + 1, by rw [h10', heq, pow_succ]; ring⟩
  · exact ⟨k + 2, by rw [h100, heq, pow_add]; norm_num; ring⟩

/-- With zero present, only the roots outside the proven two-block family remain. -/
def H1 : Prop := ∀ n : ℕ, 3000000 < n → ¬ 10 ∣ n →
  (Nat.digits 10 (n ^ 3)).toFinset.card ≤ 3 → 0 ∈ Nat.digits 10 (n ^ 3) →
  (¬ ∃ a b k : ℕ, 0 < a ∧ a < 1000 ∧ 0 < b ∧ b < 1000 ∧ 11 ≤ k ∧ n = a * 10 ^ k + b) →
  ∃ k : ℕ, n = 10 ^ k + 1

/-- Cubes with three nonzero digits and no zero form a separate tail. -/
def H2 : Prop := ∀ n : ℕ, 3000000 < n → ¬ 10 ∣ n →
  (Nat.digits 10 (n ^ 3)).toFinset.card ≤ 3 → 0 ∉ Nat.digits 10 (n ^ 3) → False

theorem main : H1 → H2 → OMA.R_oeis_a202940_R1.H2 := by
  intro h1 h2 n hn h10 hd
  apply Or.inr
  by_cases two : ∃ a b k : ℕ, 0 < a ∧ a < 1000 ∧ 0 < b ∧ b < 1000 ∧ 11 ≤ k ∧
      n = a * 10 ^ k + b
  · obtain ⟨a, b, k, ha, ha', hb, hb', hk, rfl⟩ := two
    have base : 10 ∣ (10 : ℕ) ^ k := dvd_pow_self _ (by omega)
    have hb10 : ¬ 10 ∣ b := by
      intro hbd
      exact h10 (dvd_add (dvd_mul_of_dvd_right base a) hbd)
    exact two_block_family a b k ha ha' hb hb' hk hb10 hd
  · by_cases hz : 0 ∈ Nat.digits 10 (n ^ 3)
    · exact h1 n hn h10 hd hz two
    · exact (h2 n hn h10 hd hz).elim

end OMA.R_oeis_a202940_R1_H2_R1
