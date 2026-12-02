import OMAStatements.S_mo_172804

open OMA.S_mo_172804
open scoped BigOperators

namespace OMA

lemma moDigits {m : ℕ} (a : Fin m → ℤ) :
    binaryValue a = ∑ j : Fin m, (if a j = 1 then 1 else 0) * 2 ^ (m - (j.val + 1)) := by
  induction m with
  | zero => simp [binaryValue]
  | succ m ih =>
    rw [binaryValue, List.ofFn_succ']
    rw [show ∀ (l : List ℕ) (b : ℕ), (l.concat b).reverse = b :: l.reverse by
      intro l b
      simp]
    rw [Nat.ofDigits_cons, Fin.sum_univ_castSucc]
    change (if a (Fin.last m) = 1 then 1 else 0) + 2 * binaryValue (fun j : Fin m => a j.castSucc) = _
    rw [ih, Finset.mul_sum]
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have he : m + 1 - ((j.castSucc : Fin (m + 1)).val + 1) = m - (j.val + 1) + 1 := by
      have := j.isLt
      simp only [Fin.val_castSucc]
      omega
    rw [he, pow_succ]
    ring

lemma moBitsLe {m : ℕ} (a : Fin m → ℤ) :
    (∑ j : Fin m, if a j = 1 then 1 else 0) ≤ binaryValue a := by
  rw [moDigits]
  apply Finset.sum_le_sum
  intro j _
  exact Nat.le_mul_of_pos_right _ (by positivity)

lemma moSquare {ι R : Type*} [Fintype ι] [CommSemiring R]
    (u : ι → R) (A : ι → ι → R) :
    (∑ j, (∑ i, u i * A i j)^2) =
      ∑ i, ∑ k, (u i * u k) * (∑ j, A i j * A k j) := by
  calc
    _ = ∑ j, ∑ i, ∑ k, (u i * u k) * (A i j * A k j) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

lemma moDot {m : ℕ} {H : ZMatrix m} (hH : IsNormalizedHadamard H) (i k : Fin m) :
    (∑ j, H i j * H k j) = if i = k then (m : ℤ) else 0 := by
  have h := congrArg (fun A : ZMatrix m => A i k) hH.2.1
  simpa [Matrix.mul_apply, Matrix.one_apply, nsmul_eq_mul, mul_ite] using h

lemma moRowSum {m : ℕ} {H : ZMatrix m} (hH : IsNormalizedHadamard H)
    (t : Fin m) (ht : t.val + 1 = m) (i : Fin m) :
    (∑ j, H i j) = if i = t then (m : ℤ) else 0 := by
  have h := moDot hH i t
  simpa only [fun j => (hH.2.2 t ht j).2, mul_one] using h

lemma moColSum {m : ℕ} {H : ZMatrix m} (hH : IsNormalizedHadamard H)
    (t : Fin m) (ht : t.val + 1 = m) (j : Fin m) (hj : j ≠ t) :
    (∑ i, H i j) = 0 := by
  classical
  have hs : (∑ k : Fin m, (∑ i, H i k)^2) = (m : ℤ)^2 := by
    simpa [moDot hH, pow_two] using moSquare (fun _ : Fin m => (1 : ℤ)) H
  have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin m)))
    (fun k => (∑ i, H i k)^2) (Finset.mem_univ t)
  have hlast : (∑ i, H i t) = (m : ℤ) := by
    simp [fun i => (hH.2.2 t ht i).1]
  rw [hs, hlast] at hsplit
  have hle : (∑ i, H i j)^2 ≤ ∑ k ∈ Finset.univ.erase t, (∑ i, H i k)^2 :=
    Finset.single_le_sum (f := fun k => (∑ i, H i k)^2) (fun k _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  have hz : (∑ i, H i j)^2 = 0 := by linarith [sq_nonneg (∑ i, H i j)]
  simpa only [pow_two, mul_eq_zero, or_self] using hz

lemma moBit (x : ℤ) (hx : x = -1 ∨ x = 1) :
    2 * ((if x = 1 then 1 else 0 : ℕ) : ℤ) = x + 1 := by
  rcases hx with rfl | rfl <;> norm_num

lemma moRep (k : ℕ) : ((Nat.ofDigits 2 (List.replicate (2 * k) 1) : ℕ) : ZMod 3) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k).succ.succ by omega,
      List.replicate_succ, List.replicate_succ, Nat.ofDigits_cons, Nat.ofDigits_cons]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, ih]
    decide

lemma moObstruction {m : ℕ} (hm : 6 < m) (h2 : 2 ∣ m) (h3 : 3 ∣ m) (H : ZMatrix m) :
    ¬ IsPrimeHadamard H := by
  classical
  intro hH
  let t : Fin m := ⟨m - 1, by omega⟩
  have ht : t.val + 1 = m := by change m - 1 + 1 = m; omega
  have hmod : (m : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff m 3).2 h3
  let B (j : Fin m) : ℕ := binaryValue (fun i => H i j)
  let w (i : Fin m) : ZMod 3 := 2 ^ (m - (i.val + 1))
  let A (i j : Fin m) : ZMod 3 := (H i j : ZMod 3) + 1
  have hdot (i k : Fin m) : (∑ j, (H i j : ZMod 3) * (H k j : ZMod 3)) = 0 := by
    have h : ((∑ j, H i j * H k j : ℤ) : ZMod 3) = 0 := by
      rw [moDot hH.1]
      split <;> simp [hmod]
    push_cast at h
    exact h
  have hrow (i : Fin m) : (∑ j, (H i j : ZMod 3)) = 0 := by
    have h : ((∑ j, H i j : ℤ) : ZMod 3) = 0 := by
      rw [moRowSum hH.1 t ht]
      split <;> simp [hmod]
    push_cast at h
    exact h
  have hA (i k : Fin m) : (∑ j, A i j * A k j) = 0 := by
    simp [A, add_mul, mul_add, Finset.sum_add_distrib, hdot, hrow, hmod]
  have hB (j : Fin m) : 2 * (B j : ZMod 3) = ∑ i, w i * A i j := by
    change 2 * (binaryValue (fun i => H i j) : ZMod 3) = _
    rw [moDigits]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hb : (2 : ZMod 3) * ((if H i j = 1 then 1 else 0 : ℕ) : ZMod 3) =
        (H i j : ZMod 3) + 1 := by
      rcases hH.1.1 i j with h | h <;> rw [h] <;> decide
    dsimp [w, A]
    rw [← hb]
    ring
  let f (j : Fin m) : ZMod 3 := (2 * (B j : ZMod 3))^2
  have hzero : (∑ j, f j) = 0 := by
    simpa only [f, hB, hA, mul_zero, Finset.sum_const_zero] using moSquare w A
  have hlast : (B t : ZMod 3) = 0 := by
    have he : B t = (Nat.ofDigits 2 (List.replicate m 1) : ℕ) := by
      simp [B, binaryValue, fun i => (hH.1.2.2 t ht i).1]
    obtain ⟨k, hk⟩ := h2
    rw [he, hk]
    exact moRep k
  have hnon (j : Fin m) (hj : j ≠ t) : (B j : ZMod 3) ≠ 0 := by
    intro hz
    have hj' : j.val + 1 ≠ m := fun h => hj (Fin.ext (by omega))
    have hp : Nat.Prime (B j) := (hH.2 j hj').2
    have hd : 3 ∣ B j := (ZMod.natCast_eq_zero_iff (B j) 3).1 hz
    have he : B j = 3 := (hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).1 hd
    let a (i : Fin m) : ℕ := if H i j = 1 then 1 else 0
    have ha : 2 * ((∑ i, a i : ℕ) : ℤ) = (m : ℤ) := by
      push_cast
      rw [Finset.mul_sum]
      simp only [a, fun i => moBit _ (hH.1.1 i j)]
      rw [Finset.sum_add_distrib, moColSum hH.1 t ht j hj, zero_add]
      simp
    have hl : (∑ i, a i) ≤ B j := moBitsLe (fun i => H i j)
    omega
  have hsquare : ∀ x : ZMod 3, x ≠ 0 → (2 * x)^2 = 1 := by decide
  have hone (j : Fin m) : f j + (if j = t then (1 : ZMod 3) else 0) = 1 := by
    by_cases hj : j = t
    · subst j
      simp [f, hlast]
    · simp [f, hj, hsquare _ (hnon j hj)]
  have ha : (∑ j, (f j + (if j = t then (1 : ZMod 3) else 0))) = 1 := by
    simp [Finset.sum_add_distrib, hzero]
  have hb : (∑ j, (f j + (if j = t then (1 : ZMod 3) else 0))) = 0 := by
    simp [hone, hmod]
  exact one_ne_zero (ha.symm.trans hb)

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172804.main) := by
  rintro ⟨⟨N, hN⟩, _⟩
  obtain ⟨H, hH⟩ := hN (3 * (N + 2)) (by omega)
  exact OMA.moObstruction (by omega) (by omega) (by omega) H hH
