import OMAStatements.S_arxiv_2209_13571

private lemma pow_ge_one {q : ℕ} (hq : 5 ≤ q) (n : ℕ) : 1 ≤ q ^ n :=
  Nat.one_le_pow n q (by omega)

private lemma pow_le_pow_of_le {q : ℕ} (hq : 5 ≤ q) {m n : ℕ} (h : m ≤ n) :
    q ^ m ≤ q ^ n :=
  Nat.pow_le_pow_right (by omega) h

private lemma pow_succ_ge_five {q : ℕ} (hq : 5 ≤ q) {m n : ℕ} (h : m < n) :
    5 * q ^ m ≤ q ^ n := by
  have h1 : q ^ (m + 1) ≤ q ^ n := pow_le_pow_of_le hq h
  have h2 : q ^ (m + 1) = q ^ m * q := Nat.pow_succ q m
  have h3 : 5 * q ^ m ≤ q ^ m * q := by
    rw [mul_comm 5 (q ^ m)]
    exact Nat.mul_le_mul_left (q ^ m) hq
  omega

private lemma max_eq_of_sum_eq {q : ℕ} (hq : 5 ≤ q) {a b c d : ℕ}
    (h : q ^ a + q ^ b = q ^ c + q ^ d) : max a b = max c d := by
  have h1 : q ^ max a b ≤ q ^ a + q ^ b := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; omega
    · rw [max_eq_left hba]; omega
  have h2 : q ^ a + q ^ b ≤ 2 * q ^ max a b := by
    have ha : q ^ a ≤ q ^ max a b := pow_le_pow_of_le hq (le_max_left a b)
    have hb : q ^ b ≤ q ^ max a b := pow_le_pow_of_le hq (le_max_right a b)
    omega
  have h3 : q ^ max c d ≤ q ^ c + q ^ d := by
    rcases le_total c d with hcd | hdc
    · rw [max_eq_right hcd]; omega
    · rw [max_eq_left hdc]; omega
  have h4 : q ^ c + q ^ d ≤ 2 * q ^ max c d := by
    have hc : q ^ c ≤ q ^ max c d := pow_le_pow_of_le hq (le_max_left c d)
    have hd : q ^ d ≤ q ^ max c d := pow_le_pow_of_le hq (le_max_right c d)
    omega
  rcases lt_trichotomy (max a b) (max c d) with hlt | heq | hgt
  · have h5 := pow_succ_ge_five hq hlt
    have hp := pow_ge_one hq (max a b)
    omega
  · exact heq
  · have h5 := pow_succ_ge_five hq hgt
    have hp := pow_ge_one hq (max c d)
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_13571.main := by
  intro q hq a b c d
  have hinj : Function.Injective (fun n : ℕ => q ^ n) :=
    Nat.pow_right_injective (by omega : 1 < q)
  constructor
  · constructor
    · intro h
      have hmax := max_eq_of_sum_eq hq h
      rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
      · rw [max_eq_right hab, max_eq_right hcd] at hmax
        have hbd : b = d := hmax
        subst hbd
        have hac : q ^ a = q ^ c := by omega
        exact Or.inl ⟨hinj hac, rfl⟩
      · rw [max_eq_right hab, max_eq_left hdc] at hmax
        have hbc : b = c := hmax
        subst hbc
        have had : q ^ a = q ^ d := by omega
        exact Or.inr ⟨hinj had, rfl⟩
      · rw [max_eq_left hba, max_eq_right hcd] at hmax
        have had : a = d := hmax
        subst had
        have hbc : q ^ b = q ^ c := by omega
        exact Or.inr ⟨rfl, hinj hbc⟩
      · rw [max_eq_left hba, max_eq_left hdc] at hmax
        have hac : a = c := hmax
        subst hac
        have hbd : q ^ b = q ^ d := by omega
        exact Or.inl ⟨rfl, hinj hbd⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · omega
  · intro h
    let m := max b (max c d)
    have hb : q ^ b ≤ q ^ m := pow_le_pow_of_le hq (le_max_left b (max c d))
    have hc : q ^ c ≤ q ^ m := pow_le_pow_of_le hq (le_trans (le_max_left c d) (le_max_right b (max c d)))
    have hd : q ^ d ≤ q ^ m := pow_le_pow_of_le hq (le_trans (le_max_right c d) (le_max_right b (max c d)))
    have hpb := pow_ge_one hq b
    have hpc := pow_ge_one hq c
    have hpd := pow_ge_one hq d
    have hpm := pow_ge_one hq m
    have hlower : q ^ m < q ^ b + q ^ c + q ^ d := by
      have hm_mem : m = b ∨ m = c ∨ m = d := by
        dsimp only [m]
        rcases le_total b (max c d) with h1 | h1
        · rw [max_eq_right h1]
          rcases le_total c d with h2 | h2
          · rw [max_eq_right h2]; exact Or.inr (Or.inr rfl)
          · rw [max_eq_left h2]; exact Or.inr (Or.inl rfl)
        · rw [max_eq_left h1]; exact Or.inl rfl
      rcases hm_mem with hm | hm | hm <;> rw [hm] <;> omega
    rcases le_or_gt a m with ham | hma
    · have ha : q ^ a ≤ q ^ m := pow_le_pow_of_le hq ham
      omega
    · have h5 := pow_succ_ge_five hq hma
      omega
