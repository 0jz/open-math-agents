import OMAStatements.S_mo_196691
import Mathlib

namespace OMA.W215

open OMA.S_mo_196691 Polynomial

lemma r0 : ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
    (∀ i j, 0 ≤ A i j) ∧
    (∃ m : ℕ, ∀ i j, 0 < (A ^ m) i j) ∧
    A.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ 0 := by
  refine ⟨!![0,1,0;0,0,1;1,1,0], ?_, ⟨5, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
    ring

lemma realizes0 : Realizes 0 := r0

lemma trace_of (k : ℕ) (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)
    (h : A.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ k) : A.trace = k := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, h]
  have m1 : (X ^ 3 - X - 1 : ℤ[X]).Monic := by monicity!
  have m2 : (X - 1 : ℤ[X]).Monic := by monicity!
  have d1 : (X ^ 3 - X - 1 : ℤ[X]).natDegree = 3 := by compute_degree!
  have n1 : (X ^ 3 - X - 1 : ℤ[X]).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by rw [d1]; norm_num), d1]
    simp [coeff_X, coeff_one]
  have n2 : (X - 1 : ℤ[X]).nextCoeff = -1 := by
    have := nextCoeff_X_sub_C (1 : ℤ)
    simpa using this
  rw [m1.nextCoeff_mul (m2.pow k), m2.nextCoeff_pow, n1, n2]
  simp

lemma quad_floor (a d T : ℤ) (h : a + d = T) : a * d ≤ T / 2 * (T - T / 2) := by
  obtain ⟨q, hq⟩ : ∃ q, q = T / 2 := ⟨_, rfl⟩
  rw [← hq]
  have hT : T = 2 * q ∨ T = 2 * q + 1 := by omega
  clear hq
  have hd : d = T - a := by omega
  subst hd
  rcases hT with rfl | rfl
  · nlinarith [sq_nonneg (a - q)]
  · rcases le_or_gt a q with h2 | h2
    · nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0:ℤ) ≤ q + 1 - a)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ a - q - 1) (by linarith : (0:ℤ) ≤ a - q)]

lemma quad : QuadraticClassification := by
  intro T D
  constructor
  · rintro ⟨A, hnn, ⟨m, hm⟩, hc⟩
    rw [Matrix.charpoly_fin_two] at hc
    have h0 := congrArg (Polynomial.eval 0) hc
    have h1 := congrArg (Polynomial.eval 1) hc
    simp [Matrix.trace_fin_two, Matrix.det_fin_two] at h0 h1
    have hb : A 0 1 ≠ 0 := by
      intro hb
      have : ∀ n : ℕ, (A ^ n) 0 1 = 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, hb]; simp
      have h9 := hm 0 1
      rw [this m] at h9
      exact lt_irrefl _ h9
    have hcc : A 1 0 ≠ 0 := by
      intro hb
      have : ∀ n : ℕ, (A ^ n) 1 0 = 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, hb]; simp
      have h9 := hm 1 0
      rw [this m] at h9
      exact lt_irrefl _ h9
    have hT : A 0 0 + A 1 1 ≠ 0 := by
      intro hz
      have ha : A 0 0 = 0 := by linarith [hnn 0 0, hnn 1 1]
      have hd : A 1 1 = 0 := by linarith [hnn 0 0, hnn 1 1]
      have : ∀ n : ℕ, ((A ^ n) 0 1 = 0 ∧ (A ^ n) 1 0 = 0) ∨ ((A ^ n) 0 0 = 0 ∧ (A ^ n) 1 1 = 0) := by
        intro n
        induction n with
        | zero => left; simp
        | succ n ih =>
          rcases ih with ⟨i1, i2⟩ | ⟨i1, i2⟩
          · right
            constructor
            · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, i1, ha]; simp
            · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, i2, hd]; simp
          · left
            constructor
            · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, i1, hd]; simp
            · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, i2, ha]; simp
      rcases this m with ⟨i1, _⟩ | ⟨i1, _⟩
      · have := hm 0 1; rw [i1] at this; exact lt_irrefl _ this
      · have := hm 0 0; rw [i1] at this; exact lt_irrefl _ this
    have p00 := hnn 0 0
    have p11 := hnn 1 1
    have p01 : 1 ≤ A 0 1 := by have := hnn 0 1; omega
    have p10 : 1 ≤ A 1 0 := by have := hnn 1 0; omega
    have hTe : A 0 0 + A 1 1 = T := by linarith
    have hfl := quad_floor (A 0 0) (A 1 1) T hTe
    have hbc : 1 ≤ A 0 1 * A 1 0 := by nlinarith
    constructor
    · omega
    · linarith
  · rintro ⟨hT, hD⟩
    have hq0 : 0 ≤ T / 2 := by omega
    have hq1 : 0 ≤ T - T / 2 := by omega
    have hq2 : 1 ≤ T / 2 + (T - T / 2) := by omega
    refine ⟨!![T / 2, T / 2 * (T - T / 2) - D; 1, T - T / 2], ?_, ⟨2, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;> omega
    · intro i j
      have hb : 1 ≤ T / 2 * (T - T / 2) - D := by omega
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
    · rw [Matrix.charpoly_fin_two]
      simp [Matrix.trace_fin_two, Matrix.det_fin_two]
section growth

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Bd (A Mx : Matrix ι ι ℤ) : Prop :=
  ∃ C : ℝ, ∀ (m : ℕ) (i j : ι), |(((A ^ m * Mx) i j : ℤ) : ℝ)| ≤ C * (4 / 3 : ℝ) ^ m

omit [DecidableEq ι] in
lemma entry_le (Mx : Matrix ι ι ℤ) (i j : ι) :
    |((Mx i j : ℤ) : ℝ)| ≤ ∑ i, ∑ j, |((Mx i j : ℤ) : ℝ)| := by
  have h1 : |((Mx i j : ℤ) : ℝ)| ≤ ∑ j, |((Mx i j : ℤ) : ℝ)| :=
    Finset.single_le_sum (f := fun j => |((Mx i j : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  have h2 : ∑ j, |((Mx i j : ℤ) : ℝ)| ≤ ∑ i, ∑ j, |((Mx i j : ℤ) : ℝ)| :=
    Finset.single_le_sum (f := fun i => ∑ j, |((Mx i j : ℤ) : ℝ)|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
  exact h1.trans h2

omit [DecidableEq ι] in
lemma entry_sum_nonneg (Mx : Matrix ι ι ℤ) : 0 ≤ ∑ i, ∑ j, |((Mx i j : ℤ) : ℝ)| :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

lemma bd_base (A Mx : Matrix ι ι ℤ) (h : (A ^ 3 - A - 1) * Mx = 0) : Bd A Mx := by
  have h3 : A ^ 3 * Mx = A * Mx + Mx := by
    have h' := h
    rw [sub_mul, sub_mul, one_mul, sub_sub] at h'
    exact sub_eq_zero.1 h'
  have hrec : ∀ m : ℕ, A ^ (m + 3) * Mx = A ^ (m + 1) * Mx + A ^ m * Mx := by
    intro m
    rw [pow_add, mul_assoc, h3, mul_add, pow_succ, mul_assoc]
  obtain ⟨C0, p0, hb0⟩ : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ i j, |(((A ^ 0 * Mx) i j : ℤ) : ℝ)| ≤ C0 :=
    ⟨_, entry_sum_nonneg (A ^ 0 * Mx), entry_le (A ^ 0 * Mx)⟩
  obtain ⟨C1, p1, hb1⟩ : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ i j, |(((A ^ 1 * Mx) i j : ℤ) : ℝ)| ≤ C1 :=
    ⟨_, entry_sum_nonneg (A ^ 1 * Mx), entry_le (A ^ 1 * Mx)⟩
  obtain ⟨C2, p2, hb2⟩ : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ i j, |(((A ^ 2 * Mx) i j : ℤ) : ℝ)| ≤ C2 :=
    ⟨_, entry_sum_nonneg (A ^ 2 * Mx), entry_le (A ^ 2 * Mx)⟩
  refine ⟨C0 + C1 + C2, ?_⟩
  have key : ∀ m : ℕ,
      (∀ i j, |(((A ^ m * Mx) i j : ℤ) : ℝ)| ≤ (C0 + C1 + C2) * (4 / 3 : ℝ) ^ m) ∧
      (∀ i j, |(((A ^ (m + 1) * Mx) i j : ℤ) : ℝ)| ≤ (C0 + C1 + C2) * (4 / 3 : ℝ) ^ (m + 1)) ∧
      (∀ i j, |(((A ^ (m + 2) * Mx) i j : ℤ) : ℝ)| ≤ (C0 + C1 + C2) * (4 / 3 : ℝ) ^ (m + 2)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
      · calc _ ≤ C0 := hb0 i j
          _ ≤ (C0 + C1 + C2) * (4 / 3 : ℝ) ^ 0 := by norm_num; linarith
      · calc _ ≤ C1 := hb1 i j
          _ ≤ (C0 + C1 + C2) * (4 / 3 : ℝ) ^ (0 + 1) := by norm_num; linarith
      · calc _ ≤ C2 := hb2 i j
          _ ≤ (C0 + C1 + C2) * (4 / 3 : ℝ) ^ (0 + 2) := by norm_num; linarith
    | succ m ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      refine ⟨i1, i2, fun i j => ?_⟩
      have e : (A ^ (m + 1 + 2) * Mx) i j = (A ^ (m + 1) * Mx) i j + (A ^ m * Mx) i j := by
        have := hrec m
        rw [show m + 1 + 2 = m + 3 from rfl, this, Matrix.add_apply]
      rw [e]
      push_cast
      have ht : 0 ≤ (C0 + C1 + C2) * (4 / 3 : ℝ) ^ m := by positivity
      have e1 : (4 / 3 : ℝ) ^ (m + 1) = (4 / 3) ^ m * (4 / 3) := pow_succ _ _
      have e3 : (4 / 3 : ℝ) ^ (m + 1 + 2) = (4 / 3) ^ m * (64 / 27) := by
        rw [show m + 1 + 2 = m + 3 from rfl, pow_add]; norm_num
      have a1 := i1 i j
      have a0 := i0 i j
      rw [e1] at a1
      rw [e3]
      have := abs_add_le (((A ^ (m + 1) * Mx) i j : ℤ) : ℝ) (((A ^ m * Mx) i j : ℤ) : ℝ)
      nlinarith
  intro m i j
  exact (key m).1 i j

lemma bd_step (A Mx : Matrix ι ι ℤ) (h : Bd A ((A - 1) * Mx)) : Bd A Mx := by
  obtain ⟨C, hC⟩ := h
  set C0 : ℝ := ∑ i, ∑ j, |((Mx i j : ℤ) : ℝ)| with hC0
  have p0 : 0 ≤ C0 := entry_sum_nonneg _
  refine ⟨C0 + 3 * |C|, ?_⟩
  intro m
  induction m with
  | zero =>
    intro i j
    have := entry_le Mx i j
    have := abs_nonneg C
    simp only [pow_zero, one_mul, mul_one]
    linarith
  | succ m ih =>
    intro i j
    have e : A ^ (m + 1) * Mx = A ^ m * Mx + A ^ m * ((A - 1) * Mx) := by
      rw [pow_succ]
      noncomm_ring
    have e' : (A ^ (m + 1) * Mx) i j = (A ^ m * Mx) i j + (A ^ m * ((A - 1) * Mx)) i j := by
      rw [e, Matrix.add_apply]
    rw [e']
    push_cast
    have a0 := ih i j
    have a1 := hC m i j
    have hp : 0 < (4 / 3 : ℝ) ^ m := by positivity
    have a2 : C * (4 / 3 : ℝ) ^ m ≤ |C| * (4 / 3 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hp.le
    have e1 : (4 / 3 : ℝ) ^ (m + 1) = (4 / 3) ^ m * (4 / 3) := pow_succ _ _
    rw [e1]
    have := abs_add_le (((A ^ m * Mx) i j : ℤ) : ℝ) (((A ^ m * ((A - 1) * Mx)) i j : ℤ) : ℝ)
    have hc0 : 0 ≤ C0 * (4 / 3 : ℝ) ^ m := mul_nonneg p0 hp.le
    nlinarith

lemma bd_pow (A : Matrix ι ι ℤ) (j : ℕ) (h : Bd A ((A - 1) ^ j)) : Bd A 1 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ'] at h
    exact ih (bd_step A _ h)

end growth

lemma growth (k : ℕ) (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)
    (h : A.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ k) :
    ∃ C : ℝ, ∀ (m : ℕ) (i j : Fin (k + 3)), |(((A ^ m) i j : ℤ) : ℝ)| ≤ C * (4 / 3 : ℝ) ^ m := by
  have hch := Matrix.aeval_self_charpoly A
  rw [h] at hch
  simp only [map_mul, map_sub, map_pow, aeval_X, map_one] at hch
  obtain ⟨C, hC⟩ := bd_pow A k (bd_base A _ hch)
  refine ⟨C, fun m i j => ?_⟩
  have := hC m i j
  rwa [mul_one] at this

lemma edge {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (hnn : ∀ i j, 0 ≤ A i j)
    (m : ℕ) (hm : ∀ i j, 0 < (A ^ m) i j) (S : Finset ι) (a0 v : ι) (ha0 : a0 ∈ S)
    (hv : v ∉ S) : ∃ a ∈ S, ∃ b, b ∉ S ∧ 1 ≤ A a b := by
  by_contra hcon
  have h0 : ∀ a ∈ S, ∀ b, b ∉ S → A a b = 0 := by
    intro a ha b hb
    by_contra hne
    have := hnn a b
    exact hcon ⟨a, ha, b, hb, by omega⟩
  have h1 : ∀ n : ℕ, ∀ a ∈ S, ∀ b, b ∉ S → (A ^ n) a b = 0 := by
    intro n
    induction n with
    | zero =>
      intro a ha b hb
      rw [pow_zero]
      exact Matrix.one_apply_ne (fun h => hb (h ▸ ha))
    | succ n ih =>
      intro a ha b hb
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro c _
      by_cases hc : c ∈ S
      · rw [ih c hc b hb, mul_zero]
      · rw [h0 a ha c hc, zero_mul]
  have := hm a0 v
  rw [h1 m a0 ha0 v hv] at this
  exact lt_irrefl _ this

lemma pow_nonneg' {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (hnn : ∀ i j, 0 ≤ A i j) : ∀ (n : ℕ) (i j : ι), 0 ≤ (A ^ n) i j := by
  intro n
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun c _ => mul_nonneg (ih i c) (hnn c j))

lemma super (k : ℕ) (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ) (hnn : ∀ i j, 0 ≤ A i j)
    (h : A.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ k) :
    ∃ u : Fin (k + 3) → ℝ, (∀ i, 0 < u i) ∧
      ∀ i, ∑ j, (A i j : ℝ) * u j ≤ (27 / 20 : ℝ) * u i := by
  obtain ⟨C, hC⟩ := growth k A h
  set a : ℕ → Fin (k + 3) → ℝ := fun n i => ∑ j, (((A ^ n) i j : ℤ) : ℝ) with ha
  have a_nn : ∀ n i, 0 ≤ a n i := fun n i =>
    Finset.sum_nonneg (fun j _ => by exact_mod_cast pow_nonneg' A hnn n i j)
  have a_succ : ∀ n i, a (n + 1) i = ∑ j, (A i j : ℝ) * a n j := by
    intro n i
    simp only [ha, pow_succ', Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have a_zero : ∀ i, a 0 i = 1 := by
    intro i
    simp [ha, Matrix.one_apply]
  set K : ℝ := (k + 3 : ℝ) * |C| with hK
  have a_le : ∀ n i, a n i ≤ K * (4 / 3 : ℝ) ^ n := by
    intro n i
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin (k + 3))),
        (((A ^ n) i j : ℤ) : ℝ) ≤ |C| * (4 / 3 : ℝ) ^ n := by
      intro j _
      have h2 := hC n i j
      have h3 : C * (4 / 3 : ℝ) ^ n ≤ |C| * (4 / 3 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      linarith [le_abs_self (((A ^ n) i j : ℤ) : ℝ)]
    have h4 := Finset.sum_le_sum h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    have h5 : a n i ≤ ((k + 3 : ℕ) : ℝ) * (|C| * (4 / 3 : ℝ) ^ n) := h4
    push_cast at h5
    rw [hK]
    linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 81 / 80)
  have hN1 : K ≤ (81 / 80 : ℝ) ^ (N + 1) := by
    have : (81 / 80 : ℝ) ^ N ≤ (81 / 80 : ℝ) ^ (N + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
    linarith
  have hlast : ∀ i, a (N + 1) i ≤ (27 / 20 : ℝ) ^ (N + 1) := by
    intro i
    have h1 := a_le (N + 1) i
    have h2 : K * (4 / 3 : ℝ) ^ (N + 1) ≤ (81 / 80 : ℝ) ^ (N + 1) * (4 / 3 : ℝ) ^ (N + 1) :=
      mul_le_mul_of_nonneg_right hN1 (by positivity)
    rw [← mul_pow] at h2
    norm_num at h2
    linarith
  set f : ℕ → Fin (k + 3) → ℝ := fun n i => a n i / (27 / 20 : ℝ) ^ n with hf
  refine ⟨fun i => ∑ n ∈ Finset.range (N + 1), f n i, ?_, ?_⟩
  · intro i
    have h1 : f 0 i ≤ ∑ n ∈ Finset.range (N + 1), f n i :=
      Finset.single_le_sum (f := fun n => f n i)
        (fun n _ => div_nonneg (a_nn n i) (by positivity)) (Finset.mem_range.2 (Nat.succ_pos N))
    have h2 : f 0 i = 1 := by simp [hf, a_zero]
    linarith
  · intro i
    have h1 : ∑ j, (A i j : ℝ) * ∑ n ∈ Finset.range (N + 1), f n j =
        (27 / 20 : ℝ) * ∑ n ∈ Finset.range (N + 1), f (n + 1) i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      simp only [hf]
      rw [a_succ, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      field_simp
    rw [h1]
    have h2 := Finset.sum_range_succ' (fun n => f n i) (N + 1)
    have h3 := Finset.sum_range_succ (fun n => f n i) (N + 1)
    have h4 : f 0 i = 1 := by simp [hf, a_zero]
    have h5 : f (N + 1) i ≤ 1 := by
      simp only [hf]
      rw [div_le_one (by positivity)]
      exact hlast i
    nlinarith

lemma nok (k : ℕ) (hk : 1 ≤ k) : ¬ Realizes k := by
  rintro ⟨A, hnn, ⟨m, hm⟩, hc⟩
  obtain ⟨u, hu, hsup⟩ := super k A hnn hc
  have hterm : ∀ i j, (A i j : ℝ) * u j ≤ (27 / 20 : ℝ) * u i := by
    intro i j
    have h1 : (A i j : ℝ) * u j ≤ ∑ j, (A i j : ℝ) * u j :=
      Finset.single_le_sum (f := fun j => (A i j : ℝ) * u j)
        (fun j _ => mul_nonneg (by exact_mod_cast hnn i j) (hu j).le) (Finset.mem_univ j)
    exact h1.trans (hsup i)
  have hdiag : ∀ i, A i i ≤ 1 := by
    intro i
    have h1 := hterm i i
    have h2 : (A i i : ℝ) ≤ 27 / 20 := le_of_mul_le_mul_right h1 (hu i)
    have h3 : (A i i : ℝ) < 2 := by linarith
    have h4 : A i i < 2 := by exact_mod_cast h3
    omega
  set L : Finset (Fin (k + 3)) := Finset.univ.filter (fun i => A i i = 1) with hL
  set Nn : Finset (Fin (k + 3)) := Finset.univ.filter (fun i => ¬ A i i = 1) with hNn
  have htr := trace_of k A hc
  have hLc : (L.card : ℤ) = k := by
    rw [← htr, Matrix.trace, hL, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    have h1 := hdiag i
    have h2 := hnn i i
    show _ = A i i
    split_ifs with h3
    · rw [h3]
    · omega
  have hcard : L.card + Nn.card = k + 3 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 3))))
      (fun i => A i i = 1)
    simpa using this
  have hNc : Nn.card = 3 := by omega
  have hLne : L.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨v, hvL, hvmin⟩ := L.exists_min_image u hLne
  have hvv : A v v = 1 := (Finset.mem_filter.1 hvL).2
  set T : ℕ → Finset (Fin (k + 3)) := fun c =>
    Finset.univ.filter (fun x => u x * (27 / 20 : ℝ) ^ c < u v) with hT
  have memT : ∀ c x, x ∈ T c ↔ u x * (27 / 20 : ℝ) ^ c < u v := by
    intro c x
    simp [hT]
  have hpow1 : ∀ c : ℕ, (1 : ℝ) ≤ (27 / 20 : ℝ) ^ c := fun c => one_le_pow₀ (by norm_num)
  have TN : ∀ c x, x ∈ T c → x ∈ Nn := by
    intro c x hx
    rw [memT] at hx
    rw [hNn, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h1 => ?_⟩
    have h2 := hvmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    nlinarith [hpow1 c, hu x]
  have Tmono : ∀ c x, x ∈ T (c + 1) → x ∈ T c := by
    intro c x hx
    rw [memT] at hx ⊢
    rw [pow_succ] at hx
    nlinarith [hu x, hpow1 c]
  have step : ∀ c, ∀ x ∈ T (c + 1), ∃ b, b ∈ T c ∧ b ∉ T (c + 1) := by
    intro c x hx
    have hv : v ∉ T (c + 1) := by
      rw [memT]
      nlinarith [hu v, hpow1 (c + 1)]
    obtain ⟨a, ha, b, hb, hab⟩ := edge A hnn m hm (T (c + 1)) x v hx hv
    refine ⟨b, ?_, hb⟩
    rw [memT] at ha ⊢
    have h1 := hterm a b
    have h2 : (1 : ℝ) ≤ (A a b : ℝ) := by exact_mod_cast hab
    have h3 : u b ≤ (A a b : ℝ) * u b := le_mul_of_one_le_left (hu b).le h2
    rw [pow_succ] at ha
    have h4 : 0 < (27 / 20 : ℝ) ^ c := by positivity
    nlinarith
  have T3 : ∀ x, u v ≤ u x * (27 / 20 : ℝ) ^ 3 := by
    intro x3
    by_contra hx
    rw [not_le, ← memT] at hx
    obtain ⟨x2, h2a, h2b⟩ := step 2 x3 hx
    obtain ⟨x1, h1a, h1b⟩ := step 1 x2 h2a
    obtain ⟨x0, h0a, h0b⟩ := step 0 x1 h1a
    have n01 : x0 ≠ x1 := fun h => h0b (h ▸ h1a)
    have n02 : x0 ≠ x2 := fun h => h0b (h ▸ Tmono 1 x2 h2a)
    have n03 : x0 ≠ x3 := fun h => h0b (h ▸ Tmono 1 x3 (Tmono 2 x3 hx))
    have n12 : x1 ≠ x2 := fun h => h1b (h ▸ h2a)
    have n13 : x1 ≠ x3 := fun h => h1b (h ▸ Tmono 2 x3 hx)
    have n23 : x2 ≠ x3 := fun h => h2b (h ▸ hx)
    have hsub : ({x0, x1, x2, x3} : Finset (Fin (k + 3))) ⊆ Nn := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact TN 0 _ h0a
      · exact TN 1 _ h1a
      · exact TN 2 _ h2a
      · exact TN 3 _ hx
    have hc4 : ({x0, x1, x2, x3} : Finset (Fin (k + 3))).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair n23]
      · simp [n12, n13]
      · simp [n01, n02, n03]
    have := Finset.card_le_card hsub
    omega
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨a, ha, b, hb, hab⟩ := edge A hnn m hm {v} v w (Finset.mem_singleton_self v)
    (by simpa using hw)
  rw [Finset.mem_singleton] at ha
  subst ha
  have hba : a ≠ b := fun h => hb (by simp [h])
  have h1 : ∑ j ∈ ({a, b} : Finset (Fin (k + 3))), (A a j : ℝ) * u j ≤ ∑ j, (A a j : ℝ) * u j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => mul_nonneg (by exact_mod_cast hnn a j) (hu j).le)
  rw [Finset.sum_pair hba] at h1
  have h2 := hsup a
  have h3 : (1 : ℝ) ≤ (A a b : ℝ) := by exact_mod_cast hab
  have h4 : u b ≤ (A a b : ℝ) * u b := le_mul_of_one_le_left (hu b).le h3
  have h5 : ((A a a : ℤ) : ℝ) = 1 := by exact_mod_cast hvv
  rw [h5] at h1
  have h6 := T3 b
  have h7 := hu a
  norm_num at h6
  linarith

lemma example_class : ExampleClassification := by
  intro k
  constructor
  · intro h
    by_contra hk
    exact nok k (by omega) h
  · rintro rfl
    exact realizes0

end OMA.W215

theorem OMA.solution : type_of% @OMA.S_mo_196691.main :=
  ⟨OMA.W215.example_class, OMA.W215.quad⟩
