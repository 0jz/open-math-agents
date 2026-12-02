import OMAStatements.S_mo_230725

/-!
# Disproof of `mo-230725`: Power-window coincidence fails for `n = 3`

We disprove `OMA.S_mo_230725.main` by taking `n = 3` and showing that for every `a₀ : ℕ`,
there exists `a > a₀` admitting no `0 < b < a` with `b ^ i % a ∈ (√a, √a · log a)` for
all `i ∈ {1, 2, 3}`.

## Method
Set `t = max a₀ 100` and `M = 4 ^ t`, and suppose for contradiction that every
`a ∈ [M, 2 M)` admits a witness `b` with `b, b ^ 2 % a, b ^ 3 % a ∈ (√a, √a · log a)`.
Writing `b ^ 2 = a * q₂ + r₂` and `b * r₂ = a * q₃ + r₃` (so `r₃ = b ^ 3 % a`) yields
the exact integer identity `(b * q₂ + q₃) * a + r₃ = b ^ 3`, where `q₂ ≥ 1`,
`b < 6 * t * 2 ^ t`, and `q₂, q₃ < 10 * t ^ 2`.
Because `b * q₂ + q₃ ≥ b > √M = 2 ^ t` while `r₃ < √(2 M) · log(2 M) < 5 * t * 2 ^ t`,
any two moduli `a₁, a₂ ∈ [M, 2 M)` sharing the same triple `(b, q₂, q₃)` differ by strictly
less than `5 * t`. Counting `[M, 2 M)` fiberwise over `(b, q₂, q₃)` forces
`4 ^ t ≤ (6 * t * 2 ^ t) * (10 * t ^ 2) ^ 2 * (5 * t) = 3000 * t ^ 6 * 2 ^ t`,
contradicting `3000 * t ^ 6 < 2 ^ t` for all `t ≥ 100`.
-/

namespace MO230725

open OMA.S_mo_230725

lemma lt_four_pow (n : ℕ) : n < 4 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

lemma bound_pow (t : ℕ) (ht : 100 ≤ t) : 3000 * t ^ 6 < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 6 ≤ 2 * k ^ 6 := by
      have h1 : 10 * (k + 1) ≤ 11 * k := by omega
      have h2 : (10 * (k + 1)) ^ 6 ≤ (11 * k) ^ 6 := Nat.pow_le_pow_left h1 6
      have h3 : 10 ^ 6 * (k + 1) ^ 6 ≤ 11 ^ 6 * k ^ 6 := by
        simpa [mul_pow] using h2
      have h4 : 11 ^ 6 * k ^ 6 ≤ 2 * 10 ^ 6 * k ^ 6 := by
        have h11 : 11 ^ 6 ≤ 2 * 10 ^ 6 := by decide
        exact Nat.mul_le_mul_right (k ^ 6) h11
      have h5 : 10 ^ 6 * (k + 1) ^ 6 ≤ 10 ^ 6 * (2 * k ^ 6) := by
        calc 10 ^ 6 * (k + 1) ^ 6 ≤ 11 ^ 6 * k ^ 6 := h3
          _ ≤ 2 * 10 ^ 6 * k ^ 6 := h4
          _ = 10 ^ 6 * (2 * k ^ 6) := by ring
      exact Nat.le_of_mul_le_mul_left h5 (by decide : 0 < 10 ^ 6)
    calc 3000 * (k + 1) ^ 6
        ≤ 3000 * (2 * k ^ 6) := Nat.mul_le_mul_left 3000 hstep
      _ = 2 * (3000 * k ^ 6) := by ring
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- Main disproof of `OMA.S_mo_230725.main`. -/
theorem main_disproof : ¬ (type_of% @OMA.S_mo_230725.main) := by
  classical
  intro hmain
  obtain ⟨a₀, ha₀⟩ := hmain 3
  let t : ℕ := max a₀ 100
  have ht100 : 100 ≤ t := le_max_right a₀ 100
  have hta₀ : a₀ ≤ t := le_max_left a₀ 100
  let M : ℕ := 4 ^ t
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM_gt_a₀ : a₀ < M := lt_of_le_of_lt hta₀ (lt_four_pow t)
  have h2t_pos : (0 : ℝ) < (2 ^ t : ℝ) := by positivity
  have hM_eq_sq : (M : ℝ) = ((2 ^ t : ℝ)) ^ 2 := by
    dsimp [M]
    push_cast
    rw [← pow_mul, mul_comm t 2, pow_mul]
    norm_num
  have hsqrtM : Real.sqrt (M : ℝ) = (2 ^ t : ℝ) := by
    rw [hM_eq_sq, Real.sqrt_sq h2t_pos.le]
  let L : ℝ := Real.log (2 * (M : ℝ))
  let R : ℝ := Real.sqrt (2 * (M : ℝ)) * L
  have hL_le : L ≤ (2 * t + 1 : ℝ) := by
    have h2M : (2 * (M : ℝ)) = (2 : ℝ) ^ (2 * t + 1) := by
      dsimp [M]
      push_cast
      rw [pow_succ, mul_comm ((2 : ℝ) ^ (2 * t)) 2, pow_mul]
      norm_num
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hL_eq : L = ((2 * t + 1 : ℕ) : ℝ) * Real.log 2 := by
      dsimp [L]
      rw [h2M, Real.log_pow]
    have hcast : ((2 * t + 1 : ℕ) : ℝ) = (2 * t + 1 : ℝ) := by push_cast; ring
    rw [hL_eq, hcast]
    nlinarith
  have hL_pos : 0 < L := by
    apply Real.log_pos
    have : (1 : ℕ) ≤ M := hM_pos
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
    linarith
  have hsqrt2M : Real.sqrt (2 * (M : ℝ)) = Real.sqrt 2 * (2 ^ t : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hsqrtM]
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hR_lt_2 : R < 2 * (2 ^ t : ℝ) * (2 * t + 1 : ℝ) := by
    dsimp [R]
    rw [hsqrt2M]
    have h1 : Real.sqrt 2 * (2 ^ t : ℝ) < 2 * (2 ^ t : ℝ) :=
      mul_lt_mul_of_pos_right hsqrt2_lt2 h2t_pos
    have h2 : Real.sqrt 2 * (2 ^ t : ℝ) * L < 2 * (2 ^ t : ℝ) * L :=
      mul_lt_mul_of_pos_right h1 hL_pos
    have h3 : 2 * (2 ^ t : ℝ) * L ≤ 2 * (2 ^ t : ℝ) * (2 * t + 1 : ℝ) :=
      mul_le_mul_of_nonneg_left hL_le (by positivity)
    exact lt_of_lt_of_le h2 h3
  let B : ℕ := 6 * t * 2 ^ t
  let Q : ℕ := 10 * t ^ 2
  let F : ℕ := 5 * t
  have hR_lt_B : R < (B : ℝ) := by
    have htR : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht100
    have hB_cast : (B : ℝ) = 6 * (t : ℝ) * (2 ^ t : ℝ) := by
      dsimp [B]; push_cast; ring
    rw [hB_cast]
    nlinarith [hR_lt_2, h2t_pos]
  have hR_lt_F : R < (F : ℝ) * (2 ^ t : ℝ) := by
    have htR : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht100
    have hF_cast : (F : ℝ) = 5 * (t : ℝ) := by dsimp [F]; push_cast; ring
    rw [hF_cast]
    nlinarith [hR_lt_2, h2t_pos]
  have hR2_lt_MQ : R ^ 2 < (M : ℝ) * (Q : ℝ) := by
    have hR2 : R ^ 2 = 2 * (M : ℝ) * L ^ 2 := by
      dsimp [R]
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))]
    have hL2 : L ^ 2 ≤ (2 * (t : ℝ) + 1) ^ 2 := by
      have := pow_le_pow_left₀ hL_pos.le hL_le 2
      simpa using this
    have htR : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht100
    have hQ_cast : (Q : ℝ) = 10 * (t : ℝ) ^ 2 := by dsimp [Q]; push_cast; ring
    have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    rw [hR2, hQ_cast]
    have hpoly : 2 * (2 * (t : ℝ) + 1) ^ 2 < 10 * (t : ℝ) ^ 2 := by nlinarith
    nlinarith
  -- Extract a witness b for every a ∈ [M, 2 M)
  let S_all : Finset ℕ := Finset.Ico M (2 * M)
  have hex_b : ∀ a ∈ S_all, ∃ b : ℕ, 0 < b ∧ b < a ∧
      InWindow a (b ^ 1) ∧ InWindow a (b ^ 2) ∧ InWindow a (b ^ 3) := by
    intro a ha
    have haM : M ≤ a := (Finset.mem_Ico.mp ha).1
    obtain ⟨b, _, hb0, hbc, hca, hwin⟩ := ha₀ a (lt_of_lt_of_le hM_gt_a₀ haM)
    exact ⟨b, hb0, lt_trans hbc hca,
      (hwin 1 (by decide)).1, (hwin 2 (by decide)).1, (hwin 3 (by decide)).1⟩
  let bOf : ℕ → ℕ := fun a => if h : a ∈ S_all then (hex_b a h).choose else 0
  have hb_props : ∀ a ∈ S_all, 0 < bOf a ∧ bOf a < a ∧
      InWindow a (bOf a ^ 1) ∧ InWindow a (bOf a ^ 2) ∧ InWindow a (bOf a ^ 3) := by
    intro a ha
    dsimp only [bOf]
    rw [dif_pos ha]
    exact (hex_b a ha).choose_spec
  let q2Of : ℕ → ℕ := fun a => (bOf a ^ 2) / a
  let r2Of : ℕ → ℕ := fun a => (bOf a ^ 2) % a
  let q3Of : ℕ → ℕ := fun a => (bOf a * r2Of a) / a
  let r3Of : ℕ → ℕ := fun a => (bOf a * r2Of a) % a
  let tag : ℕ → ℕ × ℕ × ℕ := fun a => (bOf a, q2Of a, q3Of a)
  have hwin_upper : ∀ a ∈ S_all, ∀ x : ℕ, InWindow a x → ((x % a : ℕ) : ℝ) < R := by
    intro a ha x hx
    have haM : M ≤ a := (Finset.mem_Ico.mp ha).1
    have ha2M : a < 2 * M := (Finset.mem_Ico.mp ha).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM_pos haM)
    have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by
      have : 1 ≤ a := lt_of_lt_of_le hM_pos haM
      exact_mod_cast this
    have ha_le2M : (a : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast ha2M.le
    have hsq : Real.sqrt (a : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) := Real.sqrt_le_sqrt ha_le2M
    have hlg : Real.log (a : ℝ) ≤ L := Real.log_le_log ha_pos ha_le2M
    have hmul : Real.sqrt (a : ℝ) * Real.log (a : ℝ) ≤ R :=
      mul_le_mul hsq hlg (Real.log_nonneg ha_ge1) (Real.sqrt_nonneg _)
    exact lt_of_lt_of_le hx.2 hmul
  have hwin_lower : ∀ a ∈ S_all, ∀ x : ℕ, InWindow a x → (2 ^ t : ℝ) < ((x % a : ℕ) : ℝ) := by
    intro a ha x hx
    have haM : M ≤ a := (Finset.mem_Ico.mp ha).1
    have hsq : (2 ^ t : ℝ) ≤ Real.sqrt (a : ℝ) := by
      rw [← hsqrtM]
      exact Real.sqrt_le_sqrt (by exact_mod_cast haM)
    exact lt_of_le_of_lt hsq hx.1
  have hdata : ∀ a ∈ S_all,
      bOf a < B ∧ 1 ≤ q2Of a ∧ q2Of a < Q ∧ q3Of a < Q ∧
      (2 ^ t : ℝ) < (bOf a : ℝ) ∧ (r3Of a : ℝ) < R ∧
      (bOf a * q2Of a + q3Of a) * a + r3Of a = bOf a ^ 3 := by
    intro a ha
    have haM : M ≤ a := (Finset.mem_Ico.mp ha).1
    obtain ⟨_, hb_lt, hw1, hw2, hw3⟩ := hb_props a ha
    have hb_mod : bOf a ^ 1 % a = bOf a := by rw [pow_one, Nat.mod_eq_of_lt hb_lt]
    have hb_lt_R : (bOf a : ℝ) < R := by
      have h := hwin_upper a ha (bOf a ^ 1) hw1
      rwa [hb_mod] at h
    have hb_gt_2t : (2 ^ t : ℝ) < (bOf a : ℝ) := by
      have h := hwin_lower a ha (bOf a ^ 1) hw1
      rwa [hb_mod] at h
    have hb_lt_B : bOf a < B := by exact_mod_cast lt_trans hb_lt_R hR_lt_B
    have hq2_ge1 : 1 ≤ q2Of a := by
      have hsqa : Real.sqrt (a : ℝ) < (bOf a : ℝ) := by
        have h := hw1.1
        rwa [hb_mod] at h
      have ha_lt_b2 : (a : ℝ) < (bOf a : ℝ) ^ 2 := by
        have h1 : (Real.sqrt (a : ℝ)) ^ 2 < (bOf a : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hsqa (Real.sqrt_nonneg _) (by decide)
        rwa [Real.sq_sqrt (Nat.cast_nonneg a)] at h1
      have ha_lt_b2N : a < bOf a ^ 2 := by exact_mod_cast ha_lt_b2
      exact Nat.div_pos ha_lt_b2N.le (lt_of_lt_of_le hM_pos haM)
    have hq2_lt_Q : q2Of a < Q := by
      have h1 : M * q2Of a ≤ bOf a ^ 2 :=
        (Nat.mul_le_mul_right (q2Of a) haM).trans (Nat.mul_div_le (bOf a ^ 2) a)
      have h1R : (M : ℝ) * (q2Of a : ℝ) ≤ (bOf a : ℝ) ^ 2 := by exact_mod_cast h1
      have h2R : (bOf a : ℝ) ^ 2 < R ^ 2 :=
        pow_lt_pow_left₀ hb_lt_R (Nat.cast_nonneg _) (by decide)
      have h3R : (M : ℝ) * (q2Of a : ℝ) < (M : ℝ) * (Q : ℝ) :=
        lt_trans (lt_of_le_of_lt h1R h2R) hR2_lt_MQ
      exact_mod_cast lt_of_mul_lt_mul_left h3R (Nat.cast_nonneg M)
    have hr2_lt_R : (r2Of a : ℝ) < R := hwin_upper a ha (bOf a ^ 2) hw2
    have hq3_lt_Q : q3Of a < Q := by
      have h1 : M * q3Of a ≤ bOf a * r2Of a :=
        (Nat.mul_le_mul_right (q3Of a) haM).trans (Nat.mul_div_le (bOf a * r2Of a) a)
      have h1R : (M : ℝ) * (q3Of a : ℝ) ≤ (bOf a : ℝ) * (r2Of a : ℝ) := by exact_mod_cast h1
      have h2R : (bOf a : ℝ) * (r2Of a : ℝ) < R ^ 2 := by
        rw [sq]
        exact mul_lt_mul'' hb_lt_R hr2_lt_R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h3R : (M : ℝ) * (q3Of a : ℝ) < (M : ℝ) * (Q : ℝ) :=
        lt_trans (lt_of_le_of_lt h1R h2R) hR2_lt_MQ
      exact_mod_cast lt_of_mul_lt_mul_left h3R (Nat.cast_nonneg M)
    have hr3_eq : bOf a ^ 3 % a = r3Of a := by
      have h2 : a * q2Of a + r2Of a = bOf a ^ 2 := Nat.div_add_mod (bOf a ^ 2) a
      have h3 : bOf a ^ 3 = bOf a * r2Of a + (bOf a * q2Of a) * a := by
        calc bOf a ^ 3 = bOf a * bOf a ^ 2 := by ring
          _ = bOf a * (a * q2Of a + r2Of a) := by rw [h2]
          _ = bOf a * r2Of a + (bOf a * q2Of a) * a := by ring
      dsimp only [r3Of]
      rw [h3, Nat.add_mul_mod_self_right]
    have hr3_lt_R : (r3Of a : ℝ) < R := by
      have h := hwin_upper a ha (bOf a ^ 3) hw3
      rwa [hr3_eq] at h
    have hkey : (bOf a * q2Of a + q3Of a) * a + r3Of a = bOf a ^ 3 := by
      have h2 : a * q2Of a + r2Of a = bOf a ^ 2 := Nat.div_add_mod (bOf a ^ 2) a
      have h3 : a * q3Of a + r3Of a = bOf a * r2Of a := Nat.div_add_mod (bOf a * r2Of a) a
      calc (bOf a * q2Of a + q3Of a) * a + r3Of a
          = bOf a * (a * q2Of a) + (a * q3Of a + r3Of a) := by ring
        _ = bOf a * (a * q2Of a) + bOf a * r2Of a := by rw [h3]
        _ = bOf a * (a * q2Of a + r2Of a) := by ring
        _ = bOf a * bOf a ^ 2 := by rw [h2]
        _ = bOf a ^ 3 := by ring
    exact ⟨hb_lt_B, hq2_ge1, hq2_lt_Q, hq3_lt_Q, hb_gt_2t, hr3_lt_R, hkey⟩
  let T_all : Finset (ℕ × ℕ × ℕ) := Finset.range B ×ˢ (Finset.range Q ×ˢ Finset.range Q)
  have htag_mem : ∀ a ∈ S_all, tag a ∈ T_all := by
    intro a ha
    obtain ⟨hbB, _, hq2Q, hq3Q, _, _, _⟩ := hdata a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hbB,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq2Q, Finset.mem_range.mpr hq3Q⟩⟩
  have hfib_le : ∀ p : ℕ × ℕ × ℕ, (S_all.filter (fun a => tag a = p)).card ≤ F := by
    intro p
    set fib := S_all.filter (fun a => tag a = p)
    rcases fib.eq_empty_or_nonempty with hfe | hfne
    · rw [hfe, Finset.card_empty]
      exact Nat.zero_le F
    · let amin := fib.min' hfne
      have hamin_fib : amin ∈ fib := Finset.min'_mem fib hfne
      have hamin_S : amin ∈ S_all := (Finset.mem_filter.mp hamin_fib).1
      have hamin_tag : tag amin = p := (Finset.mem_filter.mp hamin_fib).2
      obtain ⟨_, hq2_ge1, _, _, hb_gt, hr3_lt, hkey_min⟩ := hdata amin hamin_S
      have hsub : fib ⊆ Finset.Ico amin (amin + F) := by
        intro a ha
        rw [Finset.mem_Ico]
        have ha_ge : amin ≤ a := Finset.min'_le fib a ha
        refine ⟨ha_ge, ?_⟩
        have ha_S : a ∈ S_all := (Finset.mem_filter.mp ha).1
        have ha_tag : tag a = p := (Finset.mem_filter.mp ha).2
        have hteq : tag a = tag amin := ha_tag.trans hamin_tag.symm
        have hb_eq : bOf a = bOf amin := congrArg Prod.fst hteq
        have hq2_eq : q2Of a = q2Of amin := congrArg (fun u => u.2.1) hteq
        have hq3_eq : q3Of a = q3Of amin := congrArg (fun u => u.2.2) hteq
        obtain ⟨_, _, _, _, _, _, hkey_a⟩ := hdata a ha_S
        rw [hb_eq, hq2_eq, hq3_eq] at hkey_a
        let coeff := bOf amin * q2Of amin + q3Of amin
        have hdiff_le : (a - amin) * coeff ≤ r3Of amin := by
          have h1 : coeff * amin + (a - amin) * coeff = coeff * a := by
            have hadd : amin + (a - amin) = a := Nat.add_sub_of_le ha_ge
            calc coeff * amin + (a - amin) * coeff
                = coeff * (amin + (a - amin)) := by ring
              _ = coeff * a := by rw [hadd]
          dsimp only [coeff] at h1 ⊢
          omega
        have hcoeff_ge : bOf amin ≤ coeff := by
          dsimp only [coeff]
          have h1 : bOf amin ≤ bOf amin * q2Of amin :=
            Nat.le_mul_of_pos_right (bOf amin) (by omega : 0 < q2Of amin)
          omega
        have hcoeff_gt : (2 ^ t : ℝ) < (coeff : ℝ) :=
          lt_of_lt_of_le hb_gt (by exact_mod_cast hcoeff_ge)
        have hdiffR : ((a - amin : ℕ) : ℝ) * (2 ^ t : ℝ) < (F : ℝ) * (2 ^ t : ℝ) := by
          calc ((a - amin : ℕ) : ℝ) * (2 ^ t : ℝ)
              ≤ ((a - amin : ℕ) : ℝ) * (coeff : ℝ) :=
                mul_le_mul_of_nonneg_left hcoeff_gt.le (Nat.cast_nonneg _)
            _ ≤ (r3Of amin : ℝ) := by exact_mod_cast hdiff_le
            _ < R := hr3_lt
            _ < (F : ℝ) * (2 ^ t : ℝ) := hR_lt_F
        have hdiff_lt_F : a - amin < F := by
          exact_mod_cast lt_of_mul_lt_mul_right hdiffR h2t_pos.le
        omega
      calc fib.card ≤ (Finset.Ico amin (amin + F)).card := Finset.card_le_card hsub
        _ = F := by rw [Nat.card_Ico]; omega
  have hM_le : M ≤ B * (Q * Q) * F := by
    calc M = S_all.card := by dsimp [S_all]; rw [Nat.card_Ico]; omega
      _ = ∑ p ∈ T_all, (S_all.filter (fun a => tag a = p)).card :=
          Finset.card_eq_sum_card_fiberwise htag_mem
      _ ≤ ∑ _p ∈ T_all, F := Finset.sum_le_sum fun p _ => hfib_le p
      _ = T_all.card * F := by rw [Finset.sum_const, smul_eq_mul]
      _ = B * (Q * Q) * F := by
          simp [T_all, Finset.card_product, Finset.card_range]
  have hM_prod : 2 ^ t * 2 ^ t ≤ 2 ^ t * (3000 * t ^ 6) := by
    have h1 : M = 2 ^ t * 2 ^ t := by
      dsimp [M]
      rw [← mul_pow]
      norm_num
    have h2 : B * (Q * Q) * F = 2 ^ t * (3000 * t ^ 6) := by
      dsimp [B, Q, F]
      ring
    rwa [h1, h2] at hM_le
  have hcontra : 2 ^ t ≤ 3000 * t ^ 6 :=
    Nat.le_of_mul_le_mul_left hM_prod (by positivity : 0 < 2 ^ t)
  exact not_lt_of_ge hcontra (bound_pow t ht100)

end MO230725

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230725.main) :=
  MO230725.main_disproof
