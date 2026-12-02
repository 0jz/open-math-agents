import OMAStatements.S_mo_369054

namespace OMA.Sol369054
open OMA.S_mo_369054

def D (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  fun i j => (if i = j then 1 else 0) - (if (j : ℕ) = i + 1 then 1 else 0)

def Mf (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  fun i j => if (i : ℕ) + 1 < m + 1 then (if (j : ℕ) = i + 1 then 1 else 0) else -1

theorem CD (m : ℕ) : C (m + 1) * D m = 1 := by
  ext i j
  have h1 : ∑ k : Fin (m + 1), (if i ≤ k then (1 : ℤ) else 0) * (if k = j then 1 else 0) =
      if i ≤ j then 1 else 0 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h2 : ∑ k : Fin (m + 1), (if i ≤ k then (1 : ℤ) else 0) * (if (j : ℕ) = k + 1 then 1 else 0) =
      if (i : ℕ) < j then 1 else 0 := by
    by_cases hj : (j : ℕ) = 0
    · have : ¬ (i : ℕ) < j := by omega
      rw [if_neg this]
      apply Finset.sum_eq_zero
      intro k _
      have : ¬ (j : ℕ) = k + 1 := by omega
      simp [this]
    · rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, by omega⟩]
      · simp only [Fin.le_def, Fin.val_mk]
        by_cases hij : (i : ℕ) < j
        · have c1 : (i : ℕ) ≤ (j : ℕ) - 1 := by omega
          have c2 : (j : ℕ) = (j : ℕ) - 1 + 1 := by omega
          rw [if_pos c1, if_pos c2, if_pos hij, mul_one]
        · have c1 : ¬ (i : ℕ) ≤ (j : ℕ) - 1 := by omega
          rw [if_neg c1, if_neg hij, zero_mul]
      · intro b _ hb
        have : ¬ (j : ℕ) = b + 1 := by
          intro h; apply hb; ext; simp; omega
        simp [this]
      · simp
  have e : (C (m + 1) * D m) i j =
      ∑ k : Fin (m + 1), (if i ≤ k then (1 : ℤ) else 0) * (if k = j then 1 else 0) -
        ∑ k : Fin (m + 1), (if i ≤ k then (1 : ℤ) else 0) * (if (j : ℕ) = k + 1 then 1 else 0) := by
    rw [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [C, D, mul_sub]
  rw [e, h1, h2, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    by_cases hle : i ≤ j
    · have : (i : ℕ) < j := by
        rcases lt_or_eq_of_le (Fin.le_def.mp hle) with h | h
        · exact h
        · exact absurd (Fin.ext h) hij
      rw [if_pos hle, if_pos this]; simp
    · have : ¬ (i : ℕ) < j := fun h => hle (Fin.le_def.mpr h.le)
      rw [if_neg hle, if_neg this]; simp

theorem M_eq (m : ℕ) : M (m + 1) = Mf m := by
  unfold M
  rw [Matrix.inv_eq_right_inv (CD m)]
  ext i j
  have g1 : ∑ k : Fin (m + 1), (if i = k then (1 : ℤ) else 0) * (if j ≤ k then 1 else 0) =
      if j ≤ i then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have g2 : ∑ k : Fin (m + 1), (if (k : ℕ) = i + 1 then (1 : ℤ) else 0) * (if j ≤ k then 1 else 0) =
      if (i : ℕ) + 1 < m + 1 ∧ (j : ℕ) ≤ i + 1 then 1 else 0 := by
    by_cases hi : (i : ℕ) + 1 < m + 1
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
      · simp only [Fin.le_def, if_true]
        by_cases hji : (j : ℕ) ≤ i + 1
        · rw [if_pos hji, if_pos ⟨hi, hji⟩]; simp
        · rw [if_neg hji, if_neg (fun h => hji h.2)]; simp
      · intro b _ hb
        have : ¬ (b : ℕ) = i + 1 := by intro h; apply hb; ext; simp; omega
        simp [this]
      · simp
    · rw [if_neg (fun h => hi h.1)]
      apply Finset.sum_eq_zero
      intro k _
      have : ¬ (k : ℕ) = i + 1 := by omega
      simp [this]
  have e : (D m * (C (m + 1)).transpose) i j =
      ∑ k : Fin (m + 1), (if i = k then (1 : ℤ) else 0) * (if j ≤ k then 1 else 0) -
        ∑ k : Fin (m + 1), (if (k : ℕ) = i + 1 then (1 : ℤ) else 0) * (if j ≤ k then 1 else 0) := by
    rw [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [C, D, Matrix.transpose_apply, sub_mul]
  rw [Matrix.neg_apply, e, g1, g2]
  simp only [Mf, Fin.le_def]
  by_cases hi : (i : ℕ) + 1 < m + 1
  · rw [if_pos hi]
    by_cases hj1 : (j : ℕ) = i + 1
    · rw [if_pos hj1, if_neg (by omega), if_pos ⟨hi, by omega⟩]; simp
    · rw [if_neg hj1]
      by_cases hji : (j : ℕ) ≤ i
      · rw [if_pos hji, if_pos ⟨hi, by omega⟩]; simp
      · rw [if_neg hji, if_neg (by omega)]; simp
  · rw [if_neg hi, if_pos (by omega), if_neg (fun h => hi h.1)]; simp

/-- The action of `Mf` on vectors. -/
def T (m : ℕ) (v : Fin (m + 1) → ℤ) : Fin (m + 1) → ℤ :=
  fun i => if h : (i : ℕ) + 1 < m + 1 then v ⟨(i : ℕ) + 1, h⟩ else -(∑ j, v j)

theorem mulVec_eq (m : ℕ) (v : Fin (m + 1) → ℤ) : Matrix.mulVec (Mf m) v = T m v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Mf, T]
  by_cases hi : (i : ℕ) + 1 < m + 1
  · rw [dif_pos hi]
    simp only [if_pos hi]
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
    · simp
    · intro b _ hb
      have : ¬ (b : ℕ) = i + 1 := by intro h; apply hb; ext; simp; omega
      simp [this]
    · simp
  · rw [dif_neg hi]
    simp only [if_neg hi, neg_one_mul, Finset.sum_neg_distrib]

/-- The periodic extension of a vector by `-(∑ v)`. -/
def W (m : ℕ) (v : Fin (m + 1) → ℤ) (t : ℕ) : ℤ :=
  if h : t % (m + 2) < m + 1 then v ⟨t % (m + 2), h⟩ else -(∑ j, v j)

theorem sumT (m : ℕ) (v : Fin (m + 1) → ℤ) : ∑ i, T m v i = -(v 0) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : T m v (Fin.last m) = -(∑ j, v j) := by
    simp [T]
  have hcs : ∀ i : Fin m, T m v (Fin.castSucc i) = v i.succ := by
    intro i
    simp only [T, Fin.coe_castSucc]
    rw [dif_pos (by omega)]
    congr 1
  rw [hlast, Finset.sum_congr rfl (fun i _ => hcs i), Fin.sum_univ_succ (f := v)]
  ring

theorem modsucc (m t : ℕ) : (t + 1) % (m + 2) = if t % (m + 2) = m + 1 then 0 else t % (m + 2) + 1 := by
  have h := Nat.div_add_mod t (m + 2)
  have hlt := Nat.mod_lt t (show 0 < m + 2 by omega)
  set r := t % (m + 2)
  set q := t / (m + 2)
  have : t + 1 = (m + 2) * q + (r + 1) := by omega
  rw [this, Nat.mul_add_mod]
  split_ifs with hr
  · rw [hr]; exact Nat.mod_self _
  · exact Nat.mod_eq_of_lt (by omega)

theorem W_T (m : ℕ) (v : Fin (m + 1) → ℤ) (t : ℕ) : W m (T m v) t = W m v (t + 1) := by
  have hlt := Nat.mod_lt t (show 0 < m + 2 by omega)
  unfold W
  rw [modsucc]
  by_cases hr : t % (m + 2) = m + 1
  · rw [dif_neg (by omega), if_pos hr, dif_pos (by omega), sumT, neg_neg]
    rfl
  · rw [if_neg hr, dif_pos (by omega)]
    by_cases hr2 : t % (m + 2) + 1 < m + 1
    · rw [dif_pos hr2]
      simp only [T]
      rw [dif_pos hr2]
    · rw [dif_neg hr2]
      simp only [T]
      rw [dif_neg hr2]

theorem W_iter (m : ℕ) (k : ℕ) (v : Fin (m + 1) → ℤ) (t : ℕ) :
    W m ((T m)^[k] v) t = W m v (t + k) := by
  induction k generalizing v t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, W_T]
    congr 1

theorem W_val (m : ℕ) (v : Fin (m + 1) → ℤ) (i : Fin (m + 1)) : W m v i = v i := by
  unfold W
  rw [dif_pos (by rw [Nat.mod_eq_of_lt (by omega)]; exact i.2)]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt (show (i : ℕ) < m + 2 by omega)]

theorem pow_mulVec (m k : ℕ) (v : Fin (m + 1) → ℤ) : Matrix.mulVec (Mf m ^ k) v = (T m)^[k] v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, mulVec_eq, ih, Function.iterate_succ_apply]

end OMA.Sol369054

open OMA.S_mo_369054 OMA.Sol369054 in
theorem OMA.solution : type_of% @OMA.S_mo_369054.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [M_eq]
  constructor
  · ext i j
    have h := congrFun (pow_mulVec m (m + 1 + 1) (Pi.single j 1)) i
    have lhs : Matrix.mulVec (Mf m ^ (m + 1 + 1)) (Pi.single j 1) i = (Mf m ^ (m + 1 + 1)) i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [lhs, ← W_val m ((T m)^[m + 1 + 1] (Pi.single j 1)) i, W_iter] at h
    have hp : W m (Pi.single j 1) ((i : ℕ) + (m + 1 + 1)) = W m (Pi.single j 1) i := by
      unfold W
      rw [show (i : ℕ) + (m + 1 + 1) = i + 1 * (m + 2) by ring, Nat.add_mul_mod_self_right]
    rw [h, hp, W_val]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  · intro k hk1 hkn hpow
    let i0 : Fin (m + 1) := ⟨m + 1 - k, by omega⟩
    have h := congrFun (pow_mulVec m k (Pi.single 0 1)) i0
    rw [hpow, Matrix.one_mulVec, ← W_val m ((T m)^[k] (Pi.single 0 1)) i0, W_iter] at h
    have hW : W m (Pi.single (0 : Fin (m + 1)) (1 : ℤ)) ((i0 : ℕ) + k) = -1 := by
      unfold W
      rw [show (i0 : ℕ) + k = m + 1 by simp [i0]; omega, Nat.mod_eq_of_lt (by omega),
        dif_neg (by omega)]
      simp
    rw [hW] at h
    by_cases h0 : i0 = 0
    · rw [h0] at h; simp at h
    · rw [Pi.single_eq_of_ne h0] at h; simp at h
