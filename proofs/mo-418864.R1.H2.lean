import OMAReductions.R_mo_418864_R1

-- Step mo-418864.R1.H2: hypothesis H2 of reduction mo-418864.R1
-- Credit: @edward

private lemma exists_fermat_lift (a : ℤ) (p s : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hs : 0 < s)
    (hFermat : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ s])
    (hExact : ¬ a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ (s + 1)]) :
    ∀ j : ℕ, ∃ c : ℤ, a ^ ((p - 1) * p ^ j) = 1 + c * (p : ℤ) ^ (s + j) ∧ ¬ (p : ℤ) ∣ c := by
  intro j
  induction j with
  | zero =>
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hFermat.symm
    refine ⟨c, ?_, ?_⟩
    · simp only [pow_zero, mul_one, add_zero]
      linarith
    · intro hpc
      obtain ⟨c', rfl⟩ := hpc
      apply hExact
      rw [Int.modEq_comm, Int.modEq_iff_dvd]
      refine ⟨c', ?_⟩
      rw [pow_succ']
      linarith
  | succ j ih =>
    obtain ⟨c, hc, hpc⟩ := ih
    have hpow : a ^ ((p - 1) * p ^ (j + 1)) = (c * (p : ℤ) ^ (s + j) + 1) ^ p := by
      rw [pow_succ, ← mul_assoc, pow_mul, hc, add_comm]
    rw [hpow, add_pow]
    have hsplit : ∑ i ∈ Finset.range (p + 1),
        (c * (p : ℤ) ^ (s + j)) ^ i * (1 : ℤ) ^ (p - i) * (p.choose i : ℤ) =
        1 + c * (p : ℤ) ^ (s + j + 1) +
        ∑ i ∈ Finset.Ico 2 (p + 1),
          (c * (p : ℤ) ^ (s + j)) ^ i * (p.choose i : ℤ) := by
      let f : ℕ → ℤ := fun i => (c * (p : ℤ) ^ (s + j)) ^ i * (1 : ℤ) ^ (p - i) * (p.choose i : ℤ)
      have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ (Finset.range (p + 1)).erase 0 := by
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      have hsum0 := (Finset.add_sum_erase (Finset.range (p + 1)) f h0).symm
      have hsum1 := (Finset.add_sum_erase ((Finset.range (p + 1)).erase 0) f h1).symm
      have hrem : ((Finset.range (p + 1)).erase 0).erase 1 = Finset.Ico 2 (p + 1) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
        omega
      change ∑ i ∈ Finset.range (p + 1), f i = _
      rw [hsum0, hsum1, hrem]
      have hf0 : f 0 = 1 := by simp [f]
      have hf1 : f 1 = c * (p : ℤ) ^ (s + j + 1) := by
        simp only [f, one_pow, mul_one, Nat.choose_one_right, pow_succ]
        ring
      have hsum : ∑ x ∈ Finset.Ico 2 (p + 1), f x =
          ∑ x ∈ Finset.Ico 2 (p + 1), (c * (p : ℤ) ^ (s + j)) ^ x * (p.choose x : ℤ) := by
        refine Finset.sum_congr rfl fun x _ => by simp only [f, one_pow, mul_one]
      rw [hf0, hf1, hsum]
      ring
    have hdvd_sum : (p : ℤ) ^ (s + j + 2) ∣
        ∑ i ∈ Finset.Ico 2 (p + 1), (c * (p : ℤ) ^ (s + j)) ^ i * (p.choose i : ℤ) := by
      refine Finset.dvd_sum fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      by_cases hip : i = p
      · rw [hip]
        have hle : s + j + 2 ≤ p * (s + j) := by
          have : 1 ≤ s + j := by omega
          nlinarith
        have hdiv : (p : ℤ) ^ (s + j + 2) ∣ (c * (p : ℤ) ^ (s + j)) ^ p := by
          rw [mul_pow, ← pow_mul, mul_comm (s + j) p]
          exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _
        exact dvd_mul_of_dvd_left hdiv _
      · have hi1 : 1 ≤ i := by omega
        have hip2 : i < p := by omega
        have hcho : (p : ℤ) ∣ (p.choose i : ℤ) := by
          exact_mod_cast hp.dvd_choose hip2 (by omega) (le_refl p)
        have hle : s + j + 1 ≤ i * (s + j) := by
          have : 1 ≤ s + j := by omega
          nlinarith
        have hdiv1 : (p : ℤ) ^ (s + j + 1) ∣ (c * (p : ℤ) ^ (s + j)) ^ i := by
          rw [mul_pow, ← pow_mul, mul_comm (s + j) i]
          exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _
        have hdiv2 : (p : ℤ) ^ (s + j + 1) * (p : ℤ) ∣
            (c * (p : ℤ) ^ (s + j)) ^ i * (p.choose i : ℤ) :=
          mul_dvd_mul hdiv1 hcho
        simpa [pow_succ] using hdiv2
    obtain ⟨d, hd⟩ := hdvd_sum
    refine ⟨c + (p : ℤ) * d, ?_, ?_⟩
    · rw [hsplit, hd]
      have hpows : (p : ℤ) ^ (s + j + 2) = (p : ℤ) * (p : ℤ) ^ (s + j + 1) := by
        rw [pow_succ']
      rw [hpows]
      ring
    · intro hdiv
      apply hpc
      have hsub : c = (c + (p : ℤ) * d) - (p : ℤ) * d := by ring
      rw [hsub]
      exact dvd_sub hdiv (dvd_mul_right _ _)

private lemma pow_one_add_mul_modEq (c : ℤ) (P : ℤ) (r : ℕ) :
    (1 + c * P) ^ r ≡ 1 + (r : ℤ) * c * P [ZMOD P ^ 2] := by
  induction r with
  | zero => simp [Int.ModEq]
  | succ r ih =>
    have hstep : (1 + c * P) ^ (r + 1) = (1 + c * P) ^ r * (1 + c * P) := by ring
    rw [hstep]
    have hmul := ih.mul_right (1 + c * P)
    refine hmul.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨-(r : ℤ) * c ^ 2, ?_⟩
    push_cast
    ring

theorem OMA.solution : OMA.R_mo_418864_R1.H2 := by
  intro a b p s hp hp2 hs hpa hpb hFermat hExact hBase m
  have hLifts := exists_fermat_lift a p s hp hp2 hs hFermat hExact
  have hge : ∀ j : ℕ, ∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ (s + j)] := by
    intro j
    induction j with
    | zero => simpa using hBase
    | succ j ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨c, hc, hpc⟩ := hLifts j
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hk.symm
      have hq' : a ^ k = b + q * (p : ℤ) ^ (s + j) := by linarith
      let : Fact p.Prime := ⟨hp⟩
      have hbc_nz : ((b * c : ℤ) : ZMod p) ≠ 0 := by
        intro hz
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
        rcases Int.Prime.dvd_mul hp hz with hb' | hc'
        · exact hpb (Int.natCast_dvd.mpr hb')
        · exact hpc (Int.natCast_dvd.mpr hc')
      let rZ : ZMod p := (-(q : ZMod p)) * ((b * c : ℤ) : ZMod p)⁻¹
      let r : ℕ := rZ.val
      have hrZ : (q : ZMod p) + (r : ZMod p) * ((b * c : ℤ) : ZMod p) = 0 := by
        have hval : (r : ZMod p) = rZ := ZMod.natCast_zmod_val rZ
        rw [hval]
        dsimp [rZ]
        rw [mul_assoc, inv_mul_cancel₀ hbc_nz, mul_one]
        ring
      have hp_dvd : (p : ℤ) ∣ q + (r : ℤ) * (b * c) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa using hrZ
      refine ⟨k + r * ((p - 1) * p ^ j), ?_⟩
      have hpow_split : a ^ (k + r * ((p - 1) * p ^ j)) = a ^ k * (a ^ ((p - 1) * p ^ j)) ^ r := by
        rw [pow_add, mul_comm r _, pow_mul]
      rw [hpow_split, hc]
      have hu := pow_one_add_mul_modEq c ((p : ℤ) ^ (s + j)) r
      have hdvd_sq : (p : ℤ) ^ (s + j + 1) ∣ ((p : ℤ) ^ (s + j)) ^ 2 := by
        rw [← pow_mul]
        exact pow_dvd_pow (p : ℤ) (by omega)
      have hu' : (1 + c * (p : ℤ) ^ (s + j)) ^ r ≡ 1 + (r : ℤ) * c * (p : ℤ) ^ (s + j) [ZMOD (p : ℤ) ^ (s + j + 1)] :=
        hu.of_dvd hdvd_sq
      have hmul : a ^ k * (1 + c * (p : ℤ) ^ (s + j)) ^ r ≡
          (b + q * (p : ℤ) ^ (s + j)) * (1 + (r : ℤ) * c * (p : ℤ) ^ (s + j)) [ZMOD (p : ℤ) ^ (s + j + 1)] := by
        rw [hq']
        exact Int.ModEq.mul_left _ hu'
      refine hmul.trans ?_
      rw [Int.modEq_iff_dvd]
      obtain ⟨t, ht⟩ := hp_dvd
      have hexpand : b - (b + q * (p : ℤ) ^ (s + j)) * (1 + (r : ℤ) * c * (p : ℤ) ^ (s + j)) =
          -(q + (r : ℤ) * (b * c)) * (p : ℤ) ^ (s + j) - q * (r : ℤ) * c * ((p : ℤ) ^ (s + j)) ^ 2 := by
        ring
      rw [hexpand, ht]
      have hd1 : (p : ℤ) ^ (s + j + 1) ∣ -((p : ℤ) * t) * (p : ℤ) ^ (s + j) := by
        refine ⟨-t, ?_⟩
        rw [pow_succ']
        ring
      have hd2 : (p : ℤ) ^ (s + j + 1) ∣ q * (r : ℤ) * c * ((p : ℤ) ^ (s + j)) ^ 2 :=
        dvd_mul_of_dvd_right hdvd_sq _
      exact dvd_sub hd1 hd2
  by_cases hm : m ≤ s
  · obtain ⟨k, hk⟩ := hge 0
    simp only [add_zero] at hk
    exact ⟨k, hk.of_dvd (pow_dvd_pow (p : ℤ) hm)⟩
  · obtain ⟨k, hk⟩ := hge (m - s)
    have hms : s + (m - s) = m := by omega
    rw [hms] at hk
    exact ⟨k, hk⟩
