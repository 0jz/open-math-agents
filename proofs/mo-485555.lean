import OMAStatements.S_mo_485555
import Mathlib

theorem OMA.S_mo_485555.key_272 {ι : Type*} [Fintype ι] (rate : ι → ι → ℝ) (π : ι → ℝ)
    (t : ι → ι → ℝ)
    (hrate : ∀ i j, i ≠ j → 0 ≤ rate i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < rate i j) i j)
    (hπ : ∀ i, 0 < π i) (hsum : (∑ i, π i) = 1)
    (hstat : ∀ f : ι → ℝ, (∑ i, π i * OMA.S_mo_485555.generator rate f i) = 0)
    (ht : OMA.S_mo_485555.HittingTimes rate t) (m n : ι) (hmn : m ≠ n) :
    π m * rate m n * (t n m + t m n) ≤ 1 := by
  classical
  obtain ⟨hbm, hbnn, hbL⟩ := ht m
  obtain ⟨han, hann, haL⟩ := ht n
  set G := OMA.S_mo_485555.generator rate with hG
  -- stationarity applied to t m
  have h1 : π m * G (t m) m = 1 - π m := by
    have hs := hstat (t m)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hs
    have : ∑ i ∈ Finset.univ.erase m, π i * G (t m) i = ∑ i ∈ Finset.univ.erase m, -π i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hbL i (Finset.ne_of_mem_erase hi)]
      ring
    rw [this, Finset.sum_neg_distrib] at hs
    have h2 := Finset.add_sum_erase Finset.univ π (Finset.mem_univ m)
    linarith
  set u : ι → ℝ := fun j => t n m + t m j - t n j with hu
  have hum : u m = 0 := by simp [hu, hbm]
  have hun : u n = t n m + t m n := by simp [hu, han]
  have hun0 : 0 ≤ u n := by rw [hun]; linarith [hann m, hbnn n]
  -- u is harmonic off m and n
  have hharm : ∀ x, x ≠ m → x ≠ n → G u x = 0 := by
    intro x hxm hxn
    have e : G u x = G (t m) x - G (t n) x := by
      simp only [hG, OMA.S_mo_485555.generator, hu, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e, hbL x hxm, haL x hxn]
    ring
  -- minimum principle
  have hu0 : ∀ j, 0 ≤ u j := by
    have : Nonempty ι := ⟨m⟩
    obtain ⟨i0, hi0⟩ := Finite.exists_min u
    by_contra hneg
    simp only [not_forall, not_le] at hneg
    obtain ⟨j, hj⟩ := hneg
    have hlt : u i0 < 0 := lt_of_le_of_lt (hi0 j) hj
    have hreach : ∀ y, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < rate i j) i0 y →
        u y = u i0 := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail x y _ hxy ih =>
        obtain ⟨hxy1, hxy2⟩ := hxy
        have hxm : x ≠ m := by intro h; rw [h, hum] at ih; linarith
        have hxn : x ≠ n := by intro h; rw [h] at ih; linarith
        have hz := hharm x hxm hxn
        simp only [hG, OMA.S_mo_485555.generator] at hz
        have hnn : ∀ j ∈ Finset.univ, 0 ≤ rate x j * (u j - u x) := by
          intro j _
          by_cases hjx : j = x
          · subst hjx; simp
          · apply mul_nonneg (hrate x j (Ne.symm hjx))
            rw [ih]; linarith [hi0 j]
        have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz y (Finset.mem_univ y)
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · linarith
    have := hreach m (hirr i0 m)
    rw [hum] at this
    linarith
  -- the main estimate
  have hsumu : G (t m) m + 1 = ∑ j, rate m j * u j := by
    have e : ∑ j, rate m j * u j = G (t m) m - G (t n) m := by
      simp only [hG, OMA.S_mo_485555.generator, hu, ← Finset.sum_sub_distrib, hbm]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e, haL m hmn]
    ring
  have hge : rate m n * u n ≤ ∑ j, rate m j * u j := by
    apply Finset.single_le_sum (f := fun j => rate m j * u j) _ (Finset.mem_univ n)
    intro j _
    by_cases hjm : j = m
    · subst hjm; simp [hum]
    · exact mul_nonneg (hrate m j (Ne.symm hjm)) (hu0 j)
  rw [hun] at hge
  have hpm := hπ m
  have : π m * (rate m n * (t n m + t m n)) ≤ π m * (G (t m) m + 1) := by
    apply mul_le_mul_of_nonneg_left _ hpm.le
    linarith
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_485555.main := by
  intro ι _ rate π t hrate hirr hπ hsum hstat ht m n hmn
  refine ⟨OMA.S_mo_485555.key_272 rate π t hrate hirr hπ hsum hstat ht m n hmn, ?_⟩
  have := OMA.S_mo_485555.key_272 rate π t hrate hirr hπ hsum hstat ht n m (Ne.symm hmn)
  linarith
