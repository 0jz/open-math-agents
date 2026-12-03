import OMAReductions.R_oeis_a280683_R1

/-!
Finite certificate for sums of two distinct-prime products.
The candidate first summands cover the entire required interval.
The proof uses explicit prime-factor witnesses.
-/

open OMA.S_oeis_a280683

private def candidates : List ℕ :=
  [6, 65, 55, 86, 85, 51, 10, 221,
   94, 111, 262, 259, 57, 194, 21, 161]

private def good (m : ℕ) : Bool :=
  decide (
    m.minFac < m / m.minFac ∧
    Nat.Prime m.minFac ∧
    Nat.Prime (m / m.minFac) ∧
    m.minFac * (m / m.minFac) = m)

private def covered (n : ℕ) : Bool :=
  candidates.any fun a =>
    decide (a < n) && (good a && good (n - a))

private theorem good_data {m : ℕ} (h : good m = true) :
    m.minFac < m / m.minFac ∧
    Nat.Prime m.minFac ∧
    Nat.Prime (m / m.minFac) ∧
    m.minFac * (m / m.minFac) = m := by
  unfold good at h
  exact of_decide_eq_true h

private theorem good_positive {m : ℕ} (h : good m = true) :
    0 < m := by
  obtain ⟨_, hp, hq, he⟩ := good_data h
  rw [← he]
  exact Nat.mul_pos hp.pos hq.pos

private theorem good_factors {m : ℕ} (h : good m = true) :
    m.primeFactorsList = [m.minFac, m / m.minFac] := by
  obtain ⟨_, hp, hq, he⟩ := good_data h
  have hq1 : 1 ≤ m / m.minFac := hq.pos
  have hle := Nat.mul_le_mul_left m.minFac hq1
  simp only [Nat.mul_one] at hle
  have hp2 := hp.two_le
  have hm : 2 ≤ m := by omega
  have hm' : m - 2 + 2 = m := by omega
  have hrec := Nat.primeFactorsList_add_two (m - 2)
  rw [hm'] at hrec
  rw [hrec, Nat.primeFactorsList_prime hq]

private theorem good_length {m : ℕ} (h : good m = true) :
    m.primeFactorsList.length = 2 := by
  simp [good_factors h]

private theorem good_nodup {m : ℕ} (h : good m = true) :
    m.primeFactorsList.Nodup := by
  have hne :
      m.minFac ≠ m / m.minFac :=
    ne_of_lt (good_data h).1
  simp [good_factors h, hne]

private theorem covered_sound {n : ℕ}
    (h : covered n = true) :
    ∃ a : ℕ, a < n ∧
      good a = true ∧ good (n - a) = true := by
  unfold covered at h
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
  refine ⟨a, ?_⟩
  simpa using ha

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
private theorem covered_block (q : ℕ) (hq : q ≤ 58) :
    ∀ r : Fin 50,
      83 + 50 * q + r.val ≤ 3000 →
      covered (83 + 50 * q + r.val) = true := by
  interval_cases q <;> decide +kernel

private theorem covered_interval (n : ℕ)
    (hn : 82 < n) (hN : n ≤ 3000) :
    covered n = true := by
  let q := (n - 83) / 50
  let r := (n - 83) % 50
  have hq : q ≤ 58 := by
    dsimp [q]
    omega
  have hr : r < 50 := by
    dsimp [r]
    exact Nat.mod_lt _ (by decide)
  have he : 83 + 50 * q + r = n := by
    dsimp [q, r]
    omega
  have hb : 83 + 50 * q + r ≤ 3000 := by
    rw [he]
    exact hN
  have hc := covered_block q hq ⟨r, hr⟩ hb
  change covered (83 + 50 * q + r) = true at hc
  rwa [he] at hc

private theorem witness_count (n a : ℕ)
    (han : a < n)
    (ha : good a = true)
    (hb : good (n - a) = true) :
    0 < count n := by
  have ha0 := good_positive ha
  have hb0 := good_positive hb

  obtain ⟨hal, hap, haq, hae⟩ := good_data ha
  obtain ⟨hbl, hbp, hbq, hbe⟩ := good_data hb

  have hla := good_factors ha
  have hlb := good_factors hb
  have hla2 := good_length ha
  have hlb2 := good_length hb
  have hna := good_nodup ha
  have hnb := good_nodup hb

  have hane : a.minFac ≠ a / a.minFac :=
    ne_of_lt hal
  have hbne :
      (n - a).minFac ≠
        (n - a) / (n - a).minFac :=
    ne_of_lt hbl

  have hsum : a + (n - a) = n := by omega

  have hpa_le : a.minFac ≤ a := by
    have hq1 : 1 ≤ a / a.minFac := haq.pos
    have hh := Nat.mul_le_mul_left a.minFac hq1
    simp only [Nat.mul_one] at hh
    omega

  have hqa_le : a / a.minFac ≤ a := by
    exact Nat.div_le_self _ _

  have hpb_le : (n - a).minFac ≤ n - a := by
    have hq1 : 1 ≤ (n - a) / (n - a).minFac :=
      hbq.pos
    have hh :=
      Nat.mul_le_mul_left (n - a).minFac hq1
    simp only [Nat.mul_one] at hh
    omega

  have hqb_le :
      (n - a) / (n - a).minFac ≤ n - a := by
    exact Nat.div_le_self _ _

  unfold count
  refine Finset.card_pos.mpr ⟨a, ?_⟩

  simp only [
    Finset.mem_filter,
    Finset.mem_range]

  repeat' first
    | assumption
    | omega
    | apply And.intro

  all_goals
    first
    | solve_by_elim
    | (refine ⟨a.minFac, a / a.minFac, ?_⟩
       repeat' first
         | assumption
         | omega
         | apply And.intro
       done)
    | (refine ⟨(n - a).minFac,
          (n - a) / (n - a).minFac, ?_⟩
       repeat' first
         | assumption
         | omega
         | apply And.intro
       done)
    | (solve | simp_all)

theorem OMA.solution : OMA.R_oeis_a280683_R1.H1 := by
  intro n hn hN
  obtain ⟨a, han, ha, hb⟩ :=
    covered_sound (covered_interval n hn hN)
  exact witness_count n a han ha hb
