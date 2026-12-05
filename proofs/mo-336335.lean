import OMAStatements.S_mo_336335

open scoped BigOperators Matrix
open OMA.S_mo_336335

namespace OMA

lemma boxAxisCard (r s : ℕ) (a b : ℤ) :
    r + 1 ≤ Nat.card (Points (!![a, (r : ℤ); b, (s : ℤ)])
      (![r, s]) (fun _ => r)) := by
  classical
  let f (t : Fin (r + 1)) : Points (!![a, (r : ℤ); b, (s : ℤ)]) (![r, s]) (fun _ => r) :=
    ⟨![0, t], by
      intro i
      simp only [Fin.sum_univ_two]
      fin_cases i
      · change (r : ℤ) ∣ a * 0 + (r : ℤ) * (t.val : ℤ)
        exact ⟨t.val, by ring⟩
      · change (s : ℤ) ∣ b * 0 + (s : ℤ) * (t.val : ℤ)
        exact ⟨t.val, by ring⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    exact congrArg (fun z => z.val 1) h
  let _ : Finite (Points (!![a, (r : ℤ); b, (s : ℤ)]) (![r, s]) (fun _ => r)) := by
    unfold Points
    infer_instance
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hf

lemma boxAxisProd (r s : ℕ) (hr : 0 < r) (hrs : r ≤ s)
    (σ : Equiv.Perm (Fin 2)) :
    (∏ i : Fin 2, ((r : ℝ) / ((![r, s] : Fin 2 → ℕ) (σ i) : ℝ) + 1)) ≤ 4 := by
  let p : Fin 2 → ℕ := ![r, s]
  have h (i : Fin 2) : (r : ℝ) ≤ (p i : ℝ) := by
    fin_cases i
    · exact le_rfl
    · exact_mod_cast hrs
  have hpos (i : Fin 2) : 0 < (p i : ℝ) :=
    (show (0 : ℝ) < r by exact_mod_cast hr).trans_le (h i)
  have hb (i : Fin 2) : (r : ℝ) / (p (σ i) : ℝ) + 1 ≤ 2 := by
    linarith [(div_le_one (hpos (σ i))).mpr (h (σ i))]
  change (∏ i : Fin 2, ((r : ℝ) / (p (σ i) : ℝ) + 1)) ≤ 4
  rw [Fin.prod_univ_two]
  calc
    _ ≤ (2 : ℝ) * 2 := mul_le_mul (hb 0) (hb 1) (by positivity) (by norm_num)
    _ = _ := by norm_num

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336335.main) := by
  classical
  intro h
  obtain ⟨C, P, hC, h⟩ := h 2
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * C)
  obtain ⟨r, hr, hpr⟩ := Nat.exists_infinite_primes (max P k)
  obtain ⟨s, hs, hps⟩ := Nat.exists_infinite_primes (r + 1)
  have hrs : r < s := by omega
  have hPr : P ≤ r := (le_max_left _ _).trans hr
  have hCs : 4 * C < (r : ℝ) := hk.trans_le (by exact_mod_cast (le_max_right P k).trans hr)
  have hcop := (Nat.coprime_primes hpr hps).mpr hrs.ne
  have hbez := Nat.gcd_eq_gcd_ab r s
  rw [show r.gcd s = 1 from hcop] at hbez
  let a : ℤ := r.gcdB s
  let b : ℤ := -r.gcdA s
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a, (r : ℤ); b, (s : ℤ)]
  let p : Fin 2 → ℕ := ![r, s]
  have hA : A.det = 1 := by
    rw [Matrix.det_fin_two]
    change a * (s : ℤ) - (r : ℤ) * b = 1
    calc
      _ = (r : ℤ) * r.gcdA s + (s : ℤ) * r.gcdB s := by dsimp [a, b]; ring
      _ = _ := by exact hbez.symm
  have hp (i : Fin 2) : (p i).Prime ∧ P ≤ p i := by
    fin_cases i
    · exact ⟨hpr, hPr⟩
    · exact ⟨hps, hPr.trans hrs.le⟩
  have hinj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hrs.ne (show r = s from hij)).elim
    · exact (hrs.ne (show s = r from hij).symm).elim
    · rfl
  obtain ⟨σ, hσ⟩ := h A p (fun _ => r) (hA ▸ one_ne_zero) hp hinj
  have hcard : (r : ℝ) + 1 ≤ (Nat.card (Points A p (fun _ => r)) : ℝ) := by
    exact_mod_cast boxAxisCard r s a b
  have hprod := boxAxisProd r s hpr.pos hrs.le σ
  rw [hA] at hσ
  have hbound : (Nat.card (Points A p (fun _ => r)) : ℝ) ≤ C * 4 :=
    (by simpa only [Int.natAbs_one, Nat.cast_one, mul_one] using hσ :
      (Nat.card (Points A p (fun _ => r)) : ℝ) ≤ C *
        ∏ i : Fin 2, ((r : ℝ) / (p (σ i) : ℝ) + 1)).trans
      (mul_le_mul_of_nonneg_left hprod hC)
  linarith [hcard.trans hbound]
