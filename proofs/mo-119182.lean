import OMAStatements.S_mo_119182

namespace OMA.S_mo_119182

lemma terminal_identity (n : ℕ) (hn : 2 ≤ n) (M N : Fin (n - 1) → ℝ)
    (h : IsSolution n hn M N) (a : ℕ → ℝ) (ha : a 0 = 1)
    (hs : ∀ i : ℕ, a (i + 1) = 1 + ((i : ℝ) + 1) / (n : ℝ) * a i) :
    let L := M ⟨n - 2, by omega⟩
    a (n - 2) = 2 / (n : ℝ) * (L / (n : ℝ) - 1) * ((n : ℝ) - a (n - 2)) := by
  let L := M ⟨n - 2, by omega⟩
  let c := L / (n : ℝ) - 1
  change a (n - 2) = 2 / (n : ℝ) * c * ((n : ℝ) - a (n - 2))
  obtain ⟨hm, hN, hm0, hn0⟩ := h
  change N ⟨0, by omega⟩ = 1 + (((n : ℝ) - 1) / (n : ℝ)) * L at hn0
  change M ⟨0, by omega⟩ = 1 + (((n : ℝ) - 2) / (n : ℝ)) * L +
    (2 / (n : ℝ)) * N ⟨0, by omega⟩ at hm0
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have haux : ∀ (i : ℕ) (hi : i ≤ n - 2),
      L - N ⟨i, by omega⟩ = c * a i ∧
      L - M ⟨i, by omega⟩ =
        -a i + 2 / (n : ℝ) * c * ((n : ℝ) + ((i : ℝ) + 1 - (n : ℝ)) * a i) := by
    intro i
    induction i with
    | zero =>
      intro hi
      constructor
      · rw [hn0, ha]
        dsimp [c]
        field_simp [hnR]
        ring
      · rw [hm0, hn0, ha]
        dsimp [c]
        field_simp [hnR]
        ring
    | succ i ih =>
      intro hi
      obtain ⟨ihN, ihM⟩ := ih (by omega)
      have nstep := hN (i+1) (by omega) hi
      have mstep := hm (i+2) (by omega) (by omega)
      have hnstep : N ⟨i+1, by omega⟩ =
          1 + (((n : ℝ) - ((i : ℝ) + 1) - 1) / (n : ℝ)) * L +
            (((i : ℝ) + 1) / (n : ℝ)) * N ⟨i, by omega⟩ := by
        simpa [Nat.cast_add] using nstep
      have hmstep : M ⟨i+1, by omega⟩ =
          1 + (((n : ℝ) - ((i : ℝ) + 2) - 1) / (n : ℝ)) * L +
            (2 / (n : ℝ)) * N ⟨i+1, by omega⟩ +
            (((i : ℝ) + 2 - 1) / (n : ℝ)) * M ⟨i, by omega⟩ := by
        simpa [Nat.cast_add] using mstep
      have nh : L - N ⟨i+1, by omega⟩ = c * a (i+1) := by
        calc
          _ = c + (((i : ℝ) + 1) / (n : ℝ)) * (L - N ⟨i, by omega⟩) := by
            rw [hnstep]
            dsimp [c]
            field_simp [hnR]
            ring
          _ = _ := by rw [ihN, hs]; ring
      refine ⟨nh, ?_⟩
      calc
        L - M ⟨i+1, by omega⟩ = -1 + 2 / (n : ℝ) * (L - N ⟨i+1, by omega⟩) +
            (((i : ℝ) + 1) / (n : ℝ)) * (L - M ⟨i, by omega⟩) := by
          rw [hmstep]
          field_simp [hnR]
          ring
        _ = _ := by
          rw [nh, ihM, hs]
          push_cast
          field_simp [hnR]
          ring
  have he := (haux (n - 2) le_rfl).2
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
  change L - L = _ at he
  rw [hcast] at he
  linarith only [he]

lemma recurrence_comparison (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hmm : m * m ≤ n)
    (a : ℕ → ℝ) (ha : a 0 = 1)
    (hs : ∀ i : ℕ, a (i + 1) = 1 + ((i : ℝ) + 1) / (n : ℝ) * a i) :
    ∀ (i : ℕ), i ≤ n →
      ((i - (n - m) : ℕ) : ℝ) / 2 ≤ a i ∧
      a i ≤ (n : ℝ) / (m : ℝ) + ((i - (n - m) : ℕ) : ℝ) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hm.trans_le hmn
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hmmR : (m : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmm
  have hnm : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
  intro i
  induction i with
  | zero =>
    intro hi
    rw [ha]
    simp only [Nat.zero_sub, Nat.cast_zero, zero_div, add_zero]
    exact ⟨zero_le_one, (le_div_iff₀ hmR).2 (by simpa using hmnR)⟩
  | succ i ih =>
    intro hi
    obtain ⟨hl, hu⟩ := ih (by omega)
    have hpos : 0 ≤ a i := le_trans (by positivity) hl
    have hic : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
    have hcoef : 0 ≤ ((i : ℝ) + 1) / (n : ℝ) := by positivity
    rw [hs]
    by_cases he : i + 1 ≤ n - m
    · have heR : (i : ℝ) + 1 ≤ (n : ℝ) - (m : ℝ) := by
        rw [← hnm]
        exact_mod_cast he
      have hzero : i - (n - m) = 0 := by omega
      rw [hzero, Nat.cast_zero, add_zero] at hu
      rw [Nat.sub_eq_zero_of_le he, Nat.cast_zero, zero_div, add_zero]
      constructor
      · positivity
      · calc
          _ ≤ 1 + (((n : ℝ) - (m : ℝ)) / (n : ℝ)) * ((n : ℝ) / (m : ℝ)) := by
            apply add_le_add le_rfl
            exact mul_le_mul (div_le_div_of_nonneg_right heR hnR.le) hu hpos
              (div_nonneg (sub_nonneg.mpr hmnR) hnR.le)
          _ = _ := by field_simp; ring
    · have hip : n - m ≤ i := by omega
      have hipR : (n : ℝ) - (m : ℝ) ≤ (i : ℝ) := by
        rw [← hnm]
        exact_mod_cast hip
      let d : ℝ := ((i - (n - m) : ℕ) : ℝ)
      have hd : 0 ≤ d := by dsimp [d]; positivity
      have hdm : d ≤ (m : ℝ) := by
        dsimp [d]
        exact_mod_cast (show i - (n - m) ≤ m by omega)
      have hadd : i + 1 - (n - m) = (i - (n - m)) + 1 := by omega
      rw [hadd, Nat.cast_add, Nat.cast_one]
      change (d + 1) / 2 ≤ 1 + ((i : ℝ) + 1) / (n : ℝ) * a i ∧
        1 + ((i : ℝ) + 1) / (n : ℝ) * a i ≤ (n : ℝ) / (m : ℝ) + (d + 1)
      constructor
      · have hprod : ((n : ℝ) - ((i : ℝ) + 1)) * d ≤ (n : ℝ) :=
          (mul_le_mul (by linarith : (n : ℝ) - ((i : ℝ) + 1) ≤ (m : ℝ)) hdm hd hmR.le).trans hmmR
        calc
          _ ≤ 1 + ((i : ℝ) + 1) / (n : ℝ) * (d / 2) := by
            apply le_of_mul_le_mul_right _ hnR
            calc
              _ ≤ (n : ℝ) + ((i : ℝ) + 1) * d / 2 := by nlinarith only [hprod]
              _ = _ := by field_simp
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hcoef)
      · have hle : ((i : ℝ) + 1) / (n : ℝ) ≤ 1 := (div_le_iff₀ hnR).2 (by simpa using hic)
        calc
          _ ≤ 1 + 1 * a i := add_le_add le_rfl (mul_le_mul_of_nonneg_right hle hpos)
          _ ≤ _ := by linarith only [show a i ≤ (n : ℝ) / (m : ℝ) + d from hu]

lemma recurrence_bounds (n : ℕ) (hn : 400 ≤ n) (a : ℕ → ℝ) (ha : a 0 = 1)
    (hs : ∀ i : ℕ, a (i + 1) = 1 + ((i : ℝ) + 1) / (n : ℝ) * a i) :
    Real.sqrt (n : ℝ) / 8 ≤ a (n - 2) ∧
      a (n - 2) ≤ 3 * Real.sqrt (n : ℝ) ∧ a (n - 2) ≤ (n : ℝ) / 2 := by
  let m := n.sqrt
  let s := Real.sqrt (n : ℝ)
  have hmn : m ≤ n := Nat.sqrt_le_self n
  have hmm : m * m ≤ n := Nat.sqrt_le n
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hnc : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs20 : 20 ≤ s := by
    have h20 : Real.sqrt ((20 : ℝ) ^ 2) ≤ s := Real.sqrt_le_sqrt (by linarith)
    simpa only [Real.sqrt_sq (by norm_num : 0 ≤ (20 : ℝ))] using h20
  have hms : (m : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  have hsm : s ≤ (m : ℝ) + 1 := Real.real_sqrt_le_nat_sqrt_succ
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by linarith only [hsm, hs20]
  have hm2 : 2 ≤ m := by exact_mod_cast hm2R
  have hmR : 0 < (m : ℝ) := by linarith only [hm2R]
  obtain ⟨hl, hu⟩ := recurrence_comparison n m (by omega) hmn hmm a ha hs (n - 2) (by omega)
  have he : n - 2 - (n - m) = m - 2 := by omega
  rw [he, Nat.cast_sub hm2, Nat.cast_ofNat] at hl hu
  have hdiv : (n : ℝ) / (m : ℝ) ≤ 2 * s := by
    apply (div_le_iff₀ hmR).2
    have hp := mul_nonneg hs0 (show 0 ≤ 2 * (m : ℝ) - s by linarith only [hsm, hs20])
    nlinarith only [hsq, hp]
  have hub : a (n - 2) ≤ 3 * s := by linarith only [hu, hdiv, hms]
  refine ⟨by linarith only [hl, hsm, hs20], hub, hub.trans ?_⟩
  have hp := mul_nonneg hs0 (show 0 ≤ s - 6 by linarith only [hs20])
  nlinarith only [hsq, hp]

lemma terminal_bounds (n : ℕ) (hn : 400 ≤ n) (M N : Fin (n - 1) → ℝ)
    (h : IsSolution n (by omega) M N) :
    let L := M ⟨n - 2, by omega⟩
    (n : ℝ).rpow (3 / 2 : ℝ) ≤ 16 * L ∧ L ≤ 4 * (n : ℝ).rpow (3 / 2 : ℝ) := by
  let a : ℕ → ℝ := Nat.rec 1 (fun i v => 1 + ((i : ℝ) + 1) / (n : ℝ) * v)
  have ha : a 0 = 1 := rfl
  have hs (i : ℕ) : a (i+1) = 1 + ((i : ℝ) + 1) / (n : ℝ) * a i := rfl
  let L := M ⟨n - 2, by omega⟩
  let x : ℝ := n
  let s := Real.sqrt x
  let t := a (n - 2)
  let c := L / x - 1
  have hnR : 0 < x := by dsimp [x]; positivity
  have hs1 : 1 ≤ s := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ x by
      dsimp [x]; exact_mod_cast (show 1 ≤ n by omega))
  have ht : s / 8 ≤ t ∧ t ≤ 3 * s ∧ t ≤ x / 2 := recurrence_bounds n hn a ha hs
  obtain ⟨htl, htu, htx⟩ := ht
  have ht0 : 0 ≤ t := by linarith only [htl, hs1]
  have he : t = 2 / x * c * (x - t) := terminal_identity n (by omega) M N h a ha hs
  let r := 2 * (x - t) / x
  have hr : t = r * c := by rw [he]; dsimp [r]; ring
  have hr1 : 1 ≤ r := (le_div_iff₀ hnR).2 (by linarith only [htx])
  have hr2 : r ≤ 2 := (div_le_iff₀ hnR).2 (by linarith only [ht0])
  have hc : 0 ≤ c := by
    by_contra! hc
    have hh := mul_neg_of_pos_of_neg (show 0 < r by linarith only [hr1]) hc
    linarith only [hh, hr, ht0]
  have hct : c ≤ t := by
    rw [hr]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 hc
  have htc : t ≤ 2 * c := by
    rw [hr]
    exact mul_le_mul_of_nonneg_right hr2 hc
  have hcL : L = x * (c + 1) := by dsimp [c]; field_simp [hnR.ne']; ring
  have hrpow : x.rpow (3 / 2 : ℝ) = x * s := by
    change x ^ (3 / 2 : ℝ) = x * Real.sqrt x
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnR, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  change x.rpow (3 / 2 : ℝ) ≤ 16 * L ∧ L ≤ 4 * x.rpow (3 / 2 : ℝ)
  rw [hrpow, hcL]
  constructor
  · have hm := mul_le_mul_of_nonneg_left (show s ≤ 16 * (c + 1) by linarith only [htl, htc]) hnR.le
    linarith only [hm]
  · have hm := mul_le_mul_of_nonneg_left (show c + 1 ≤ 4 * s by linarith only [hct, htu, hs1]) hnR.le
    linarith only [hm]

end OMA.S_mo_119182

open Filter Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_119182.main := by
  intro M N h
  have bounds : ∀ᶠ n : ℕ in atTop,
      let f := if hn : 2 ≤ n then M n ⟨n - 2, by omega⟩ else 0
      let g := (n : ℝ).rpow (3 / 2 : ℝ)
      ‖g‖ ≤ 16 * ‖f‖ ∧ ‖f‖ ≤ 4 * ‖g‖ := by
    filter_upwards [eventually_ge_atTop (400 : ℕ)] with n hn
    have hn2 : 2 ≤ n := by omega
    dsimp only
    rw [dif_pos hn2]
    have hb := OMA.S_mo_119182.terminal_bounds n hn (M n) (N n) (h n hn2)
    dsimp only at hb
    have hg : 0 ≤ (n : ℝ).rpow (3 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hf : 0 ≤ M n ⟨n - 2, by omega⟩ := by linarith only [hg, hb.1]
    simpa only [Real.norm_eq_abs, abs_of_nonneg hg, abs_of_nonneg hf] using hb
  exact ⟨IsBigO.of_bound 4 (bounds.mono fun _ hb => hb.2),
    IsBigO.of_bound 16 (bounds.mono fun _ hb => hb.1)⟩
