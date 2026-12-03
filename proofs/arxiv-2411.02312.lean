import OMAStatements.S_arxiv_2411_02312

open OMA.S_arxiv_2411_02312

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_02312.main := by
  intro K _ y hy hy4 a b
  have hy2_ne1 : y ^ 2 ≠ 1 := by
    intro h
    apply hy4
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [h]
      _ = 1 := one_pow 2
  have hd1 : y - y⁻¹ ≠ 0 := by
    intro h
    have h1 : y = y⁻¹ := sub_eq_zero.mp h
    have h2 : y ^ 2 = 1 := by
      calc y ^ 2 = y * y := sq y
        _ = y * y⁻¹ := by rw [← h1]
        _ = 1 := mul_inv_cancel₀ hy
    exact hy2_ne1 h2
  have hd2 : y ^ 2 - (y ^ 2)⁻¹ ≠ 0 := by
    intro h
    have h1 : y ^ 2 = (y ^ 2)⁻¹ := sub_eq_zero.mp h
    have hy20 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    have h2 : y ^ 4 = 1 := by
      calc y ^ 4 = y ^ 2 * y ^ 2 := by ring
        _ = y ^ 2 * (y ^ 2)⁻¹ := by rw [← h1]
        _ = 1 := mul_inv_cancel₀ hy20
    exact hy4 h2
  have hu : y ^ a ≠ 0 := zpow_ne_zero a hy
  have hv : y ^ b ≠ 0 := zpow_ne_zero b hy
  unfold qint2 qint
  have h1 : y ^ (a + b) = y ^ a * y ^ b := zpow_add₀ hy a b
  have h2 : y ^ (-(a + b)) = (y ^ a)⁻¹ * (y ^ b)⁻¹ := by
    rw [neg_add, zpow_add₀ hy, zpow_neg, zpow_neg]
  have h3 : y ^ (-a) = (y ^ a)⁻¹ := zpow_neg y a
  have h4 : y ^ (-b) = (y ^ b)⁻¹ := zpow_neg y b
  have h5 : (y ^ 2) ^ a = (y ^ a) ^ 2 := by
    rw [← zpow_natCast y 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have h6 : (y ^ 2) ^ (-a) = ((y ^ a)⁻¹) ^ 2 := by
    rw [zpow_neg, h5, inv_pow]
  have h7 : (y ^ 2) ^ b = (y ^ b) ^ 2 := by
    rw [← zpow_natCast y 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have h8 : (y ^ 2) ^ (-b) = ((y ^ b)⁻¹) ^ 2 := by
    rw [zpow_neg, h7, inv_pow]
  have h9 : (y ^ 2) ^ (a + b) = (y ^ a) ^ 2 * (y ^ b) ^ 2 := by
    rw [zpow_add₀ (pow_ne_zero 2 hy), h5, h7]
  have h10 : (y ^ 2) ^ (-(a + b)) = ((y ^ a)⁻¹) ^ 2 * ((y ^ b)⁻¹) ^ 2 := by
    rw [neg_add, zpow_add₀ (pow_ne_zero 2 hy), h6, h8]
  have h11 : y ^ (2 : ℤ) = y ^ 2 := by rw [zpow_two, sq]
  have h12 : y ^ (-2 : ℤ) = (y ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by rfl, zpow_neg, h11]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  constructor
  · field_simp [hy, hu, hv, hd1, hd2]
    ring
  · field_simp [hy, hu, hv, hd1, hd2]
    ring
