import OMAReductions.R_oeis_a326406_R1

-- Step oeis-a326406.R1.H1: hypothesis H1 of reduction oeis-a326406.R1
-- Credit: @edward

open OMA.S_oeis_a326406

private lemma val_adj_opp_diag (r c : ℕ) :
    val r (c + 1) % 2 ≠ val (r + 1) c % 2 := by
  unfold val
  have h1 : r + (c + 1) = r + c + 1 := by omega
  have h2 : r + 1 + c = r + c + 1 := by omega
  rw [h1, h2]
  split_ifs <;> omega

private lemma val_step_two_col (r c : ℕ) :
    val r c % 2 ≠ val r (c + 2) % 2 := by
  unfold val
  set d := r + c
  have h1 : r + (c + 2) = d + 2 := by omega
  have h2 : (d + 2) * (d + 3) / 2 = d * (d + 1) / 2 + (2 * d + 3) := by
    have hmul : (d + 2) * (d + 3) = d * (d + 1) + 2 * (2 * d + 3) := by ring
    omega
  rw [h1, show d + 2 + 1 = d + 3 by omega, h2]
  have hmod : (d + 2) % 2 = d % 2 := by omega
  rw [hmod]
  split_ifs <;> omega

private lemma filter_pair_card_le_one {α : Type*} [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (x y : α) (h : ¬ (P x ∧ P y)) :
    (({x, y} : Finset α).filter P).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ⟨rfl | rfl, hPa⟩ <;> rcases hb with ⟨rfl | rfl, hPb⟩
  · rfl
  · exact absurd ⟨hPa, hPb⟩ h
  · exact absurd ⟨hPb, hPa⟩ h
  · rfl

private lemma card_odd_neighbors_le_four (r c : ℕ) :
    ((Finset.Icc (r - 1) (r + 1) ×ˢ Finset.Icc (c - 1) (c + 1)).filter
      (fun p => p ≠ (r, c) ∧ val p.1 p.2 % 2 = 1)).card ≤ 4 := by
  let P : ℕ × ℕ → Prop := fun p => p ≠ (r, c) ∧ val p.1 p.2 % 2 = 1
  let A1 : Finset (ℕ × ℕ) := {(r - 1, c), (r, c - 1)}
  let A2 : Finset (ℕ × ℕ) := {(r + 1, c), (r, c + 1)}
  let A3 : Finset (ℕ × ℕ) := if c = 0 then {(r - 1, c + 1)} else {(r - 1, c - 1), (r - 1, c + 1)}
  let A4 : Finset (ℕ × ℕ) := if c = 0 then {(r + 1, c + 1)} else {(r + 1, c - 1), (r + 1, c + 1)}
  have hsub : (Finset.Icc (r - 1) (r + 1) ×ˢ Finset.Icc (c - 1) (c + 1)).filter P ⊆
      A1.filter P ∪ A2.filter P ∪ A3.filter P ∪ A4.filter P := by
    intro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hP⟩
    have hx : x = r - 1 ∨ x = r ∨ x = r + 1 := by omega
    have hy : y = c - 1 ∨ y = c ∨ y = c + 1 := by omega
    simp only [Finset.mem_union, Finset.mem_filter, A1, A2, A3, A4]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · by_cases hc : c = 0
      · left; left; left; subst hc; exact ⟨by simp, by simpa using hP⟩
      · left; right; simp [hc, hP]
    · left; left; left; simp [hP]
    · left; right; split_ifs <;> simp [hP]
    · left; left; left; simp [hP]
    · exact absurd rfl hP.1
    · left; left; right; simp [hP]
    · by_cases hc : c = 0
      · left; left; right; subst hc; exact ⟨by simp, by simpa using hP⟩
      · right; simp [hc, hP]
    · left; left; right; simp [hP]
    · right; split_ifs <;> simp [hP]
  have h1 : (A1.filter P).card ≤ 1 := by
    apply filter_pair_card_le_one
    rintro ⟨⟨hne1, hodd1⟩, ⟨hne2, hodd2⟩⟩
    dsimp only at hodd1 hodd2
    have hr : 1 ≤ r := by
      by_contra h
      apply hne1
      ext <;> omega
    have hc : 1 ≤ c := by
      by_contra h
      apply hne2
      ext <;> omega
    have hopp := val_adj_opp_diag (r - 1) (c - 1)
    rw [show r - 1 + 1 = r by omega, show c - 1 + 1 = c by omega] at hopp
    omega
  have h2 : (A2.filter P).card ≤ 1 := by
    apply filter_pair_card_le_one
    rintro ⟨⟨_, hodd1⟩, ⟨_, hodd2⟩⟩
    dsimp only at hodd1 hodd2
    have hopp := val_adj_opp_diag r c
    omega
  have h3 : (A3.filter P).card ≤ 1 := by
    dsimp [A3]
    split_ifs with hc
    · exact Finset.card_le_one.mpr fun a ha b hb => by simp_all
    · apply filter_pair_card_le_one
      rintro ⟨⟨_, hodd1⟩, ⟨_, hodd2⟩⟩
      dsimp only at hodd1 hodd2
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc
      have hopp := val_step_two_col (r - 1) (c - 1)
      rw [show c - 1 + 2 = c + 1 by omega] at hopp
      omega
  have h4 : (A4.filter P).card ≤ 1 := by
    dsimp [A4]
    split_ifs with hc
    · exact Finset.card_le_one.mpr fun a ha b hb => by simp_all
    · apply filter_pair_card_le_one
      rintro ⟨⟨_, hodd1⟩, ⟨_, hodd2⟩⟩
      dsimp only at hodd1 hodd2
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc
      have hopp := val_step_two_col (r + 1) (c - 1)
      rw [show c - 1 + 2 = c + 1 by omega] at hopp
      omega
  have hcard := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (A1.filter P ∪ A2.filter P ∪ A3.filter P) (A4.filter P)
  have hu2 := Finset.card_union_le (A1.filter P ∪ A2.filter P) (A3.filter P)
  have hu3 := Finset.card_union_le (A1.filter P) (A2.filter P)
  change ((Finset.Icc (r - 1) (r + 1) ×ˢ Finset.Icc (c - 1) (c + 1)).filter P).card ≤ 4
  omega

theorem OMA.solution : OMA.R_oeis_a326406_R1.H1 := by
  intro n hn
  by_cases h10 : n ≤ 10
  · interval_cases n <;> decide
  · unfold a
    split_ifs with hnp
    · omega
    · have hd : 4 ≤ diag n := by
        unfold diag
        exact Nat.le_findGreatest (by omega) (by norm_num; omega)
      have hrc : 4 ≤ row n + col n := by
        unfold col
        omega
      have hsub : (Finset.Icc (row n - 1) (row n + 1) ×ˢ Finset.Icc (col n - 1) (col n + 1)).filter
          (fun p => p ≠ (row n, col n) ∧ (val p.1 p.2).Prime) ⊆
          (Finset.Icc (row n - 1) (row n + 1) ×ˢ Finset.Icc (col n - 1) (col n + 1)).filter
          (fun p => p ≠ (row n, col n) ∧ val p.1 p.2 % 2 = 1) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hne, hprime⟩
        refine ⟨⟨by omega, by omega⟩, hne, ?_⟩
        have hsum : 2 ≤ p.1 + p.2 := by omega
        have hval_ge : 4 ≤ val p.1 p.2 := by
          unfold val
          set d := p.1 + p.2
          have hd2 : 3 ≤ d * (d + 1) / 2 := by
            have : 6 ≤ d * (d + 1) := by nlinarith
            omega
          omega
        rcases hprime.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      have hle := (Finset.card_le_card hsub).trans (card_odd_neighbors_le_four (row n) (col n))
      omega
