import OMAStatements.S_mo_486195

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h
  have hc : ∀ a : R, a * (a * a) = a := by
    intro a
    have := h a
    rwa [pow_succ, pow_two, mul_assoc] at this
  have hc2 : ∀ a : R, a * a * a = a := by intro a; rw [mul_assoc, hc]
  have h4 : ∀ a : R, a * a * (a * a) = a * a := by intro a; rw [← mul_assoc, hc2]
  have eqs : ∀ p q : R, p - q = 0 → p = q := by
    intro p q hpq
    rw [← sub_add_cancel p q, hpq, zero_add]
  have reduced : ∀ z : R, z * z = 0 → z = 0 := by
    intro z hz
    rw [← hc z, hz, mul_zero]
  have idem : ∀ e a : R, e * e = e → e * a = a * e := by
    intro e a he
    have he' : ∀ x : R, e * (e * x) = e * x := by intro x; rw [← mul_assoc, he]
    have h1 : (e * a - e * a * e) * (e * a - e * a * e) = 0 := by
      simp only [mul_sub, sub_mul, mul_assoc, he', sub_self]
    have h2 : e * a = e * a * e := eqs _ _ (reduced _ h1)
    have h3 : (a * e - e * a * e) * (a * e - e * a * e) = 0 := by
      simp only [mul_sub, sub_mul, mul_assoc, he', sub_self]
    have h4 : a * e = e * a * e := eqs _ _ (reduced _ h3)
    rw [h2, ← h4]
  have sqc : ∀ a b : R, a * a * b = b * (a * a) := by
    intro a b
    apply idem
    exact h4 a
  -- cancellation helper: X + p + (p + X) = X + q + (q + X) → p + p = q + q
  have canc : ∀ X p q : R, X + p + (p + X) = X + q + (q + X) → p + p = q + q := by
    intro X p q hh
    rw [add_assoc, add_assoc] at hh
    have hh2 := add_left_cancel hh
    rw [← add_assoc, ← add_assoc] at hh2
    exact add_right_cancel hh2
  have twoc : ∀ a b : R, (a + a) * b = b * (a + a) := by
    intro a b
    have e1 : (a + a * a) * (a + a * a) = a * a + a + (a + a * a) := by
      rw [mul_add, add_mul, add_mul, hc, hc2, h4]
    have hh := sqc (a + a * a) b
    rw [e1] at hh
    simp only [add_mul, mul_add] at hh
    rw [sqc a b] at hh
    rw [add_mul, mul_add]
    exact canc _ _ _ hh
  -- (a + 1)^3 = a + 1 gives 3a = -(3 a a)
  have threec : ∀ a b : R, (a + a + a) * b = b * (a + a + a) := by
    intro a b
    have e1 := hc (a + 1)
    have sq1 : (a + 1) * (a + 1) = a * a + a + (a + 1) := by
      rw [mul_add, add_mul, add_mul, mul_one, one_mul, one_mul]
    rw [sq1] at e1
    simp only [mul_add, add_mul, one_mul, mul_one, hc] at e1
    -- e1 : a + a * a + (a * a + a) + (a * a + a + (a + 1)) = a + 1
    have alc : ∀ x y z : R, x + (y + z) = y + (x + z) := by
      intro x y z; rw [← add_assoc, ← add_assoc, add_comm x y]
    have e2 : a * a + a * a + a * a + (a + a + a) = 0 := by
      have e3 : (a * a + a * a + a * a + (a + a + a)) + (a + 1) = 0 + (a + 1) := by
        calc (a * a + a * a + a * a + (a + a + a)) + (a + 1)
            = a + a * a + (a * a + a) + (a * a + a + (a + 1)) := by
              simp only [add_assoc, add_comm, alc]
          _ = a + 1 := e1
          _ = 0 + (a + 1) := (zero_add _).symm
      exact add_right_cancel e3
    have e4 : a + a + a = -(a * a + a * a + a * a) := by
      calc a + a + a = 0 + (a + a + a) := (zero_add _).symm
        _ = (-(a * a + a * a + a * a) + (a * a + a * a + a * a)) + (a + a + a) := by
            rw [neg_add_cancel]
        _ = -(a * a + a * a + a * a) + 0 := by rw [add_assoc, e2]
        _ = -(a * a + a * a + a * a) := add_zero _
    rw [e4, neg_mul, mul_neg, add_mul, add_mul, mul_add, mul_add, sqc a b]
  intro x y
  have h2 := twoc x y
  have h3 := threec x y
  rw [add_mul, mul_add] at h2
  rw [add_mul, add_mul, mul_add, mul_add] at h3
  rw [h2] at h3
  -- h3 : y * x + y * x + x * y = y * x + y * x + y * x
  exact add_left_cancel h3
