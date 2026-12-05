import OMAStatements.S_mo_482430
import Mathlib.Analysis.SpecialFunctions.Stirling

open Filter Asymptotics
open scoped Topology

lemma oma_factorial (r : ℕ) (hr : 1 ≤ r) :
    (r.factorial : ℝ) ≤ (2 * Real.exp 1) * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r := by
  cases r with
  | zero => omega
  | succ m =>
    have hs := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    change Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 at hs
    rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hs
    have h₁ : Real.exp 1 / Real.sqrt 2 ≤ Real.exp 1 := by
      apply div_le_self (by positivity)
      exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have h₂ : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
      apply (Real.sqrt_le_left (by positivity)).2
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    refine hs.trans ?_
    calc
      _ ≤ Real.exp 1 * ((2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := by
        gcongr
      _ = _ := by ring

lemma oma_shift (r j : ℕ) (hj : j ≤ r) :
    ((r + j).factorial : ℝ) ≤ (2 * (r : ℝ)) ^ j * (r.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show r + (j + 1) = (r + j) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h : ((r + j + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (show r + j + 1 ≤ 2 * r by omega)
    calc
      _ ≤ (2 * (r : ℝ)) * ((2 * (r : ℝ)) ^ j * (r.factorial : ℝ)) := by
        gcongr
        exact ih (by omega)
      _ = _ := by ring

lemma oma_choose (r : ℕ) (hr : 8 ≤ r) :
    ((r : ℝ) ^ 2) ^ (r + 8) / ((r + 8).factorial : ℝ) ≤ (Nat.choose ((r + 2) * r) (r + 8) : ℝ) := by
  have hh : r ^ 2 ≤ (r + 2) * r + 1 - (r + 8) := by
    rw [Nat.le_sub_iff_add_le]
    · nlinarith
    · nlinarith
  exact le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hh) _) (by positivity))
    (Nat.pow_le_choose _ _)

lemma oma_coeff (r : ℕ) (hr : 8 ≤ r) (L : ℝ) (hL : 0 ≤ L)
    (h : (r : ℝ) ≤ Real.exp 1 ^ 2 * L) :
    Real.exp (r : ℝ) / (1024 * (2 * Real.exp 1) ^ 3) ≤
      (Nat.choose ((r + 2) * r) (r + 8) : ℝ) * L ^ r /
        (((r + 2).factorial : ℝ) * (r.factorial : ℝ)) := by
  let q : ℝ := r
  let e := Real.exp 1
  let f : ℝ := r.factorial
  let g : ℝ := (r + 2).factorial
  let j : ℝ := (r + 8).factorial
  let c : ℝ := Nat.choose ((r + 2) * r) (r + 8)
  have he : 0 < e := Real.exp_pos _
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast (show 1 ≤ r by omega)
  have hq₀ : 0 ≤ q := by linarith
  have hf : 0 < f := by dsimp [f]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hj : 0 < j := by dsimp [j]; positivity
  have hc : (q ^ 2) ^ (r + 8) ≤ c * j := (div_le_iff₀ hj).mp (oma_choose r hr)
  have hg' : g ≤ (2 * q) ^ 2 * f := oma_shift r 2 (by omega)
  have hj' : j ≤ (2 * q) ^ 8 * f := oma_shift r 8 hr
  have hf' : f ≤ (2 * e) * q * (q / e) ^ r := oma_factorial r (by omega)
  have hb : e * (q / e) ^ 3 ≤ L * q ^ 2 := by
    calc
      _ = (q / e ^ 2) * q ^ 2 := by field_simp
      _ ≤ _ := by
        gcongr
        exact (div_le_iff₀' (by positivity)).2 h
  change Real.exp (r : ℝ) / (1024 * (2 * e) ^ 3) ≤ c * L ^ r / (g * f)
  rw [le_div_iff₀ (mul_pos hg hf)]
  apply le_of_mul_le_mul_right _ hj
  calc
    _ = (Real.exp (r : ℝ) / (1024 * (2 * e) ^ 3)) * (g * f * j) := by ring
    _ ≤ (Real.exp (r : ℝ) / (1024 * (2 * e) ^ 3)) * ((2 * q) ^ 10 * f ^ 3) := by
      gcongr ?_ * ?_
      calc
        _ ≤ ((2 * q) ^ 2 * f) * f * ((2 * q) ^ 8 * f) := by gcongr
        _ = _ := by ring
    _ ≤ (Real.exp (r : ℝ) / (1024 * (2 * e) ^ 3)) *
        ((2 * q) ^ 10 * ((2 * e) * q * (q / e) ^ r) ^ 3) := by gcongr
    _ = (e * (q / e) ^ 3) ^ r * q ^ 13 := by
      have hex : Real.exp (r : ℝ) = e ^ r := by
        dsimp [e]
        rw [← Real.exp_nat_mul, mul_one]
      simp only [hex, mul_pow]
      rw [← pow_mul (q / e) r 3, ← pow_mul (q / e) 3 r, Nat.mul_comm 3 r]
      field_simp
      ring
    _ ≤ (L * q ^ 2) ^ r * q ^ 16 := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hb _) (pow_le_pow_right₀ hq (show 13 ≤ 16 by norm_num)) (by positivity) (by positivity)
    _ = (q ^ 2) ^ (r + 8) * L ^ r := by rw [mul_pow, pow_add, ← pow_mul]; ring
    _ ≤ (c * j) * L ^ r := mul_le_mul_of_nonneg_right hc (pow_nonneg hL _)
    _ = _ := by ring

lemma oma_sum (x L : ℝ) (hx : 0 < x) (hL : 0 ≤ L) (r b : ℕ)
    (hr : 8 ≤ r) (hb : r + 2 < b) :
    (Nat.choose ((r + 2) * r) (r + 8) : ℝ) * L ^ r /
        (((r + 2).factorial : ℝ) * (r.factorial : ℝ)) * (L ^ 8 / x ^ 8) ≤
      ∑ i ∈ Finset.range b, ∑ k ∈ Finset.Ico (i + 1) b,
        (x ^ (k + i) / ((k.factorial : ℝ) * (i.factorial : ℝ)) *
          (∑ s ∈ Finset.Icc (i + 8) (k * i), (Nat.choose (k * i) s : ℝ) * (L / x) ^ s)) /
        x ^ k := by
  have hinner (i k : ℕ) : 0 ≤ ∑ s ∈ Finset.Icc (i + 8) (k * i),
      (Nat.choose (k * i) s : ℝ) * (L / x) ^ s := Finset.sum_nonneg fun _ _ => by positivity
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ k ∈ Finset.Ico (i + 1) b,
    (x ^ (k + i) / ((k.factorial : ℝ) * (i.factorial : ℝ)) *
      (∑ s ∈ Finset.Icc (i + 8) (k * i), (Nat.choose (k * i) s : ℝ) * (L / x) ^ s)) /
    x ^ k) (fun i _ => Finset.sum_nonneg fun k _ => by have := hinner i k; positivity)
    (Finset.mem_range.mpr (show r < b by omega)))
  refine le_trans ?_ (Finset.single_le_sum (a := r + 2)
    (fun k _ => by have := hinner r k; positivity)
    (Finset.mem_Ico.mpr ⟨by omega, hb⟩))
  have hs : r + 8 ∈ Finset.Icc (r + 8) ((r + 2) * r) := Finset.mem_Icc.mpr ⟨le_rfl, by nlinarith⟩
  have hterm := Finset.single_le_sum
    (f := fun s => (Nat.choose ((r + 2) * r) s : ℝ) * (L / x) ^ s)
    (fun s _ => by positivity) hs
  calc
    _ = x ^ ((r + 2) + r) / (((r + 2).factorial : ℝ) * (r.factorial : ℝ)) *
        ((Nat.choose ((r + 2) * r) (r + 8) : ℝ) * (L / x) ^ (r + 8)) / x ^ (r + 2) := by
      simp only [pow_add, div_pow]
      field_simp
    _ ≤ _ := by gcongr

open OMA.S_mo_482430

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482430.main) := by
  intro h
  obtain ⟨c, hc, hh⟩ := h.exists_pos
  let e := Real.exp 1
  let C := 1024 * (2 * e) ^ 3
  have he : 1 ≤ e := Real.one_le_exp_iff.mpr (by norm_num)
  have he2 : Real.exp 2 = e ^ 2 := by
    dsimp [e]
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hC : 0 < C := by dsimp [C, e]; positivity
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := ((Real.tendsto_exp_div_pow_atTop 3).comp ht).eventually_ge_atTop (e ^ 2 + 3)
  have hv := ht.eventually_ge_atTop (e + 8 + c * C * e + 1)
  have hw : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨n, hn, hl, hg, hupper⟩ := (hw.and (hv.and (hu.and hh.bound))).exists
  let x : ℝ := n
  let L := Real.log x
  let r := ⌊e ^ 2 * L⌋₊
  let b := ⌈8 * x * Real.log (L ^ 2) / L ^ 2⌉₊
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < n by omega)
  change e + 8 + c * C * e + 1 ≤ L at hl
  have hpos : 0 ≤ c * C * e := by positivity
  have hL : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hL₈ : 8 ≤ L := by linarith
  have hlog : 1 ≤ Real.log (L ^ 2) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    change e ≤ L ^ 2
    calc
      e ≤ L := by linarith
      _ = L ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hL₁ (by norm_num)
  change e ^ 2 + 3 ≤ Real.exp L / L ^ 3 at hg
  rw [show Real.exp L = x by exact Real.exp_log hx, le_div_iff₀ (by positivity)] at hg
  have hcut : (e ^ 2 + 3) * L ≤ x / L ^ 2 := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ = (e ^ 2 + 3) * L ^ 3 := by ring
      _ ≤ _ := hg
  have hsq : 1 ≤ e ^ 2 := one_le_pow₀ he
  have hlam : 8 ≤ e ^ 2 * L := by
    calc
      (8 : ℝ) ≤ L := hL₈
      _ ≤ _ := le_mul_of_one_le_left hL.le hsq
  have hr : 8 ≤ r := Nat.le_floor (by simpa using hlam)
  have hrle : (r : ℝ) ≤ e ^ 2 * L := Nat.floor_le (by positivity)
  have hb : r + 2 < b := by
    apply Nat.lt_ceil.mpr
    push_cast
    calc
      (r : ℝ) + 2 ≤ e ^ 2 * L + 2 := add_le_add_left hrle 2
      _ < (e ^ 2 + 3) * L := by nlinarith
      _ ≤ x / L ^ 2 := hcut
      _ ≤ 8 * x * Real.log (L ^ 2) / L ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc
          x = x * 1 := by ring
          _ ≤ x * (8 * Real.log (L ^ 2)) := by gcongr; linarith
          _ = _ := by ring
  have hlo := oma_sum x L hx hL.le r b hr hb
  have hlo' : _ ≤ total n := hlo
  have hcoef := oma_coeff r hr L hL.le hrle
  change ‖total n‖ ≤ c * ‖(n : ℝ).rpow (Real.exp 2 - 8)‖ at hupper
  rw [he2] at hupper
  have hnneg : 0 ≤ x.rpow (e ^ 2 - 8) := Real.rpow_nonneg hx.le _
  change ‖total n‖ ≤ c * ‖x.rpow (e ^ 2 - 8)‖ at hupper
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnneg] at hupper
  have hu' := (le_abs_self _).trans hupper
  have hh' : Real.exp (r : ℝ) / C * (L ^ 8 / x ^ 8) ≤ c * x.rpow (e ^ 2 - 8) :=
    (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans (hlo'.trans hu')
  have hpow : x ^ 8 * x.rpow (e ^ 2 - 8) = Real.exp (e ^ 2 * L) := by
    have hhx : x ^ (8 : ℕ) = Real.exp ((8 : ℝ) * L) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hx]
    have hy : x.rpow (e ^ 2 - 8) = Real.exp (L * (e ^ 2 - 8)) := Real.rpow_def_of_pos hx _
    rw [hhx, hy, ← Real.exp_add]
    congr 1
    ring
  have hex : Real.exp (e ^ 2 * L) ≤ e * Real.exp (r : ℝ) := by
    dsimp only [e] at ⊢
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact (Nat.lt_floor_add_one (e ^ 2 * L)).le.trans_eq (add_comm _ _)
  have hmain : L ^ 8 * Real.exp (r : ℝ) ≤ (c * C * e) * Real.exp (r : ℝ) := by
    calc
      _ = (Real.exp (r : ℝ) / C * (L ^ 8 / x ^ 8)) * (C * x ^ 8) := by field_simp
      _ ≤ (c * x.rpow (e ^ 2 - 8)) * (C * x ^ 8) := by gcongr
      _ = c * C * (x ^ 8 * x.rpow (e ^ 2 - 8)) := by ring
      _ ≤ c * C * (e * Real.exp (r : ℝ)) := by rw [hpow]; gcongr
      _ = _ := by ring
  have hfinal := le_of_mul_le_mul_right hmain (Real.exp_pos _)
  have hLpow : L ≤ L ^ 8 := by
    calc
      L = L ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hL₁ (by norm_num)
  linarith
