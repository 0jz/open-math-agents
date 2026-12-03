import OMAStatements.S_arxiv_2404_19556
import Mathlib

namespace OMA.W294

noncomputable def tv (m a : ℝ) : ℝ := Real.logb 2 (|a| / m)

noncomputable def col (m a : ℝ) : ℕ :=
  if 0 < a then 2 * ⌊(tv m a + 1) / 2⌋₊ else 2 * ⌊tv m a / 2⌋₊ + 1

theorem tv_nonneg {m a : ℝ} (hm : 0 < m) (ha : m ≤ |a|) : 0 ≤ tv m a :=
  Real.logb_nonneg one_lt_two ((one_le_div hm).2 ha)

theorem col_le {m a : ℝ} (h0 : 0 ≤ tv m a) : (col m a : ℝ) ≤ tv m a + 1 := by
  unfold col
  split_ifs
  · have := Nat.floor_le (a := (tv m a + 1) / 2) (by linarith)
    push_cast
    linarith
  · have := Nat.floor_le (a := tv m a / 2) (by linarith)
    push_cast
    linarith

theorem lt_col {m a : ℝ} : tv m a < col m a + 1 := by
  unfold col
  split_ifs
  · have := Nat.lt_floor_add_one ((tv m a + 1) / 2)
    push_cast
    linarith
  · have := Nat.lt_floor_add_one (tv m a / 2)
    push_cast
    linarith

theorem col_mod (m a : ℝ) : col m a % 2 = if 0 < a then 0 else 1 := by
  unfold col
  split_ifs <;> omega

theorem tv_two {m a b : ℝ} (hm : 0 < m) (hb : 0 < |b|) (h : 2 * |b| ≤ |a|) :
    tv m b + 1 ≤ tv m a := by
  unfold tv
  have e : Real.logb 2 (|b| / m) + 1 = Real.logb 2 (2 * (|b| / m)) := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two]
    ring
  rw [e]
  apply Real.logb_le_logb_of_le one_lt_two (by positivity)
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right h hm.le

theorem key {m a b c : ℝ} (hm : 0 < m) (ha : m ≤ |a|) (hb : m ≤ |b|) (_hc : m ≤ |c|)
    (hs : a + b + c = 0) (he : col m a = col m b) : col m b < col m c := by
  have pa := col_mod m a
  have pb := col_mod m b
  have pc := col_mod m c
  have ha0 : 0 < |a| := lt_of_lt_of_le hm ha
  have hb0 : 0 < |b| := lt_of_lt_of_le hm hb
  have ha' : a ≠ 0 := abs_pos.mp ha0
  have hb' : b ≠ 0 := abs_pos.mp hb0
  have hsign : (0 < a ↔ 0 < b) := by
    by_cases h1 : 0 < a <;> by_cases h2 : 0 < b <;> simp only [h1, h2, if_true, if_false] at pa pb <;>
      first | exact Iff.rfl | (exfalso; omega) | simp [h1, h2]
  have hcabs : |c| = |a| + |b| ∧ (0 < c ↔ ¬ 0 < a) := by
    rcases lt_or_gt_of_ne ha' with h1 | h1
    · have h2 : b < 0 := by
        rcases lt_or_gt_of_ne hb' with h2 | h2
        · exact h2
        · exact absurd (hsign.mpr h2) (not_lt.mpr h1.le)
      have h3 : 0 < c := by linarith
      refine ⟨?_, ?_⟩
      · rw [abs_of_pos h3, abs_of_neg h1, abs_of_neg h2]
        linarith
      · constructor
        · intro _; exact not_lt.mpr h1.le
        · intro _; exact h3
    · have h2 : 0 < b := hsign.mp h1
      have h3 : c < 0 := by linarith
      refine ⟨?_, ?_⟩
      · rw [abs_of_neg h3, abs_of_pos h1, abs_of_pos h2]
        linarith
      · constructor
        · intro h; exact absurd h (not_lt.mpr h3.le)
        · intro h; exact absurd h1 h
  obtain ⟨hcab, hcs⟩ := hcabs
  have hta := col_le (tv_nonneg hm ha)
  have htb := col_le (tv_nonneg hm hb)
  have htc := lt_col (m := m) (a := c)
  have hge : (col m a : ℝ) ≤ tv m c := by
    rcases le_total |a| |b| with h | h
    · have := tv_two (m := m) (a := c) hm ha0 (by rw [hcab]; linarith)
      linarith
    · have := tv_two (m := m) (a := c) hm hb0 (by rw [hcab]; linarith)
      have e2 : (col m a : ℝ) = col m b := by exact_mod_cast he
      linarith
  have hle : col m a ≤ col m c := by
    have : (col m a : ℝ) < col m c + 1 := lt_of_le_of_lt hge htc
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hne : col m a ≠ col m c := by
    intro h
    rw [h] at pa
    by_cases h1 : 0 < a
    · have : ¬ 0 < c := fun h' => (hcs.mp h') h1
      simp only [h1, this, if_true, if_false] at pa pc
      omega
    · have : 0 < c := hcs.mpr h1
      simp only [h1, this, if_true, if_false] at pa pc
      omega
  omega

end OMA.W294

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_19556.main := by
  classical
  intro V E u m M hcard hsum hm hb
  refine ⟨fun x => OMA.W294.col m (u x), ?_, ?_⟩
  · intro x
    have h1 := OMA.W294.col_le (OMA.W294.tv_nonneg hm (hb x).1)
    have h2 : OMA.W294.tv m (u x) ≤ Real.logb 2 (M / m) := by
      unfold OMA.W294.tv
      have hpos : 0 < |u x| := lt_of_lt_of_le hm (hb x).1
      exact Real.logb_le_logb_of_le one_lt_two (by positivity)
        (div_le_div_of_nonneg_right (hb x).2 hm.le)
    simp only
    linarith
  · intro e he
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hcard e he)
    have hs := hsum _ he
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] at hs
    have K1 := @OMA.W294.key m (u a) (u b) (u c) hm (hb a).1 (hb b).1 (hb c).1 (by linarith)
    have K2 := @OMA.W294.key m (u a) (u c) (u b) hm (hb a).1 (hb c).1 (hb b).1 (by linarith)
    have K3 := @OMA.W294.key m (u b) (u c) (u a) hm (hb b).1 (hb c).1 (hb a).1 (by linarith)
    have H : (OMA.W294.col m (u b) < OMA.W294.col m (u a) ∧
          OMA.W294.col m (u c) < OMA.W294.col m (u a)) ∨
        (OMA.W294.col m (u a) < OMA.W294.col m (u b) ∧
          OMA.W294.col m (u c) < OMA.W294.col m (u b)) ∨
        (OMA.W294.col m (u a) < OMA.W294.col m (u c) ∧
          OMA.W294.col m (u b) < OMA.W294.col m (u c)) := by
      omega
    rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨a, by simp, ?_⟩
      intro y hy hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact h1
      · exact h2
    · refine ⟨b, by simp, ?_⟩
      intro y hy hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact h1
      · exact absurd rfl hne
      · exact h2
    · refine ⟨c, by simp, ?_⟩
      intro y hy hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact absurd rfl hne
