import OMAStatements.S_mo_161931

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q hq hq5
  dsimp only
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)
    have : q ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  set a : ZMod q := -2
  set b : ZMod q := -(2 : ZMod q)⁻¹
  have ha0 : a ≠ 0 := by
    intro h
    apply h2
    simpa [a] using h
  have hb0 : b ≠ 0 := by
    intro h
    have : (2 : ZMod q)⁻¹ = 0 := by simpa [b] using h
    exact inv_ne_zero h2 this
  have hba : b ≠ a := by
    intro h
    have hmul : (2 : ZMod q) * b = (2 : ZMod q) * a := congrArg (2 * ·) h
    have h1 : (2 : ZMod q) * b = -1 := by
      simp [b, mul_inv_cancel₀ h2]
    have h4 : (2 : ZMod q) * a = -4 := by
      simp [a]
      ring
    have h3eq : (3 : ZMod q) = 0 := by
      have : (-1 : ZMod q) = -4 := by rw [← h1, ← h4, hmul]
      linear_combination this
    exact h3 h3eq
  have h_twins_iff : ∀ x : ZMod q, x + 2 ≠ 0 ↔ x ≠ a := by
    intro x
    simp [a, add_eq_zero_iff_eq_neg]
  have h_germain_iff : ∀ x : ZMod q, 2 * x + 1 ≠ 0 ↔ x ≠ b := by
    intro x
    constructor
    · intro h hx
      apply h
      rw [hx]
      simp [b, mul_inv_cancel₀ h2]
    · intro h hx
      apply h
      have h1 : 2 * x = -1 := eq_neg_of_add_eq_zero_left hx
      have h2' : x = (2 : ZMod q)⁻¹ * (-1) := by
        calc x = (2 : ZMod q)⁻¹ * (2 * x) := by rw [inv_mul_cancel_left₀ h2]
          _ = (2 : ZMod q)⁻¹ * (-1) := by rw [h1]
      simpa [b] using h2'
  have hbase_eq : Finset.univ.filter (fun x : ZMod q => x ≠ 0) = Finset.univ.erase 0 := by
    ext x
    simp
  have hbase_card : (Finset.univ.filter (fun x : ZMod q => x ≠ 0)).card = q - 1 := by
    rw [hbase_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have htwins_eq :
      (Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0) =
        (Finset.univ.filter (fun x : ZMod q => x ≠ 0)).erase a := by
    ext x
    simp [h_twins_iff, and_comm]
  have htwins_card :
      ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)).card =
        q - 2 := by
    rw [htwins_eq, Finset.card_erase_of_mem, hbase_card]
    · omega
    · simp [ha0]
  have hgermain_eq :
      (Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => 2 * x + 1 ≠ 0) =
        (Finset.univ.filter (fun x : ZMod q => x ≠ 0)).erase b := by
    ext x
    simp [h_germain_iff, and_comm]
  have hgermain_card :
      ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => 2 * x + 1 ≠ 0)).card =
        q - 2 := by
    rw [hgermain_eq, Finset.card_erase_of_mem, hbase_card]
    · omega
    · simp [hb0]
  have hboth_eq :
      ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)).filter
        (fun x => 2 * x + 1 ≠ 0) =
        ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)).erase b := by
    ext x
    simp [h_germain_iff, and_comm]
  have hboth_card :
      (((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)).filter
        (fun x => 2 * x + 1 ≠ 0)).card = q - 3 := by
    rw [hboth_eq, Finset.card_erase_of_mem, htwins_card]
    · omega
    · simp [hb0, h_twins_iff, hba]
  rw [hboth_card, htwins_card, hgermain_card, hbase_card]
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hq3 : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hq1, hq2, hq3]
  have hqm1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hqm2 : (q : ℝ) - 2 ≠ 0 := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hqm2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  constructor
  · field_simp
    ring
  · rw [div_lt_div_iff₀ hqm2_pos hqm1_pos]
    nlinarith
