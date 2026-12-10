import OMAStatements.S_oeis_a121254
import Mathlib

namespace OMA.P_oeis_a121254

open OMA.S_oeis_a121254 Finset

/-- number of `n`-unit walks from `s` to `t` of cost `d` -/
def cnt (n : ℕ) (s t : Pair) (d : ℕ) : ℤ := ((walks n s).count (t, d) : ℤ)

/-- one transfer step -/
def F (X : Pair → Pair → ℕ → ℤ) (s t : Pair) (d : ℕ) : ℤ :=
  ((unitSteps s).map fun u => if u.2 ≤ d then X u.1 t (d - u.2) else 0).sum

theorem count_shift (l : List (Pair × ℕ)) (c d : ℕ) (t : Pair) :
    (l.map fun v => (v.1, c + v.2)).count (t, d) = if c ≤ d then l.count (t, d - c) else 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.count_cons, ih]
    by_cases h : c ≤ d
    · simp only [h, if_true, List.count_cons]
      congr 1
      have : ((v.1, c + v.2) = (t, d)) ↔ (v = (t, d - c)) := by
        rw [Prod.ext_iff, Prod.ext_iff]; simp only; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
      simp only [beq_iff_eq, this]
    · simp only [h, if_false, Nat.add_eq_zero_iff]
      have : ¬ ((v.1, c + v.2) = (t, d)) := by
        rw [Prod.ext_iff]; simp only; rintro ⟨_, b⟩; omega
      simp [this]

theorem cnt_succ (n : ℕ) (s t : Pair) (d : ℕ) : cnt (n + 1) s t d = F (cnt n) s t d := by
  unfold cnt F
  rw [show walks (n + 1) s
      = (unitSteps s).flatMap fun u => (walks n u.1).map fun v => (v.1, u.2 + v.2) from rfl,
    List.count_flatMap, Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp, count_shift]
  split_ifs <;> simp

theorem F_comb (X7 X6 X5 X4 X3 X2 : Pair → Pair → ℕ → ℤ) (s t : Pair) (d : ℕ) :
    F X7 s t d - 7 * F X6 s t d + 17 * F X5 s t d - 17 * F X4 s t d + 7 * F X3 s t d - F X2 s t d
      = F (fun s t d => X7 s t d - 7 * X6 s t d + 17 * X5 s t d - 17 * X4 s t d + 7 * X3 s t d
          - X2 s t d) s t d := by
  unfold F
  induction unitSteps s with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    split_ifs <;> ring

theorem F_zero (X : Pair → Pair → ℕ → ℤ) (h : ∀ s t d, d < 7 → X s t d = 0) (s t : Pair) (d : ℕ)
    (hd : d < 7) : F X s t d = 0 := by
  unfold F
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact h _ _ _ (by omega)
  · rfl

/-! ### memoised tables -/

def look (L : List (List (List ℤ))) (s t d : ℕ) : ℤ := ((L.getD s []).getD t []).getD d 0

def mk (f : ℕ → ℕ → ℕ → ℤ) : List (List (List ℤ)) :=
  (List.range 16).map fun s => (List.range 16).map fun t => (List.range 7).map fun d => f s t d

theorem look_mk (f : ℕ → ℕ → ℕ → ℤ) (s t d : ℕ) (hs : s < 16) (ht : t < 16) (hd : d < 7) :
    look (mk f) s t d = f s t d := by
  simp [look, mk, List.getD_eq_getElem?_getD, hs, ht, hd]

def stepT (L : List (List (List ℤ))) : List (List (List ℤ)) :=
  mk fun s t d => ((unitSteps (Fin.ofNat 16 s)).map fun u =>
    if u.2 ≤ d then look L u.1.val t (d - u.2) else 0).sum

def T : ℕ → List (List (List ℤ))
  | 0 => mk fun s t d => if s = t ∧ d = 0 then 1 else 0
  | n + 1 => stepT (T n)

theorem T_spec (n : ℕ) : ∀ (s t : Pair) (d : ℕ), d < 7 → cnt n s t d = look (T n) s.val t.val d := by
  induction n with
  | zero =>
    intro s t d hd
    rw [T, look_mk _ _ _ _ s.2 t.2 hd]
    unfold cnt
    rw [show walks 0 s = [(s, 0)] from rfl]
    by_cases h : s.val = t.val ∧ d = 0
    · obtain ⟨h1, rfl⟩ := h
      have : s = t := Fin.ext h1
      subst this; simp
    · rw [if_neg h]
      have : ¬ ((s, 0) = (t, d)) := by
        rw [Prod.ext_iff]; rintro ⟨a, b⟩; exact h ⟨congrArg Fin.val a, b.symm⟩
      simp [this]
  | succ n ih =>
    intro s t d hd
    rw [cnt_succ, T, stepT, look_mk _ _ _ _ s.2 t.2 hd]
    unfold F
    rw [show Fin.ofNat 16 s.val = s from Fin.ext (Nat.mod_eq_of_lt s.2)]
    congr 1
    apply List.map_congr_left
    intro u _
    split_ifs
    · exact ih _ _ _ (by omega)
    · rfl

/-- the vector recurrence `E^2 (E - 1) (E^2 - 3 E + 1)^2 = 0` on costs `< 7` -/
def R (n : ℕ) (s t : Pair) (d : ℕ) : ℤ :=
  cnt (n + 7) s t d - 7 * cnt (n + 6) s t d + 17 * cnt (n + 5) s t d - 17 * cnt (n + 4) s t d
    + 7 * cnt (n + 3) s t d - cnt (n + 2) s t d

set_option maxRecDepth 100000 in
theorem R_base : ∀ s t : Fin 16, ∀ d : Fin 7,
    look (T 7) s t d - 7 * look (T 6) s t d + 17 * look (T 5) s t d - 17 * look (T 4) s t d
      + 7 * look (T 3) s t d - look (T 2) s t d = 0 := by
  decide +kernel

theorem R_zero (n : ℕ) : ∀ (s t : Pair) (d : ℕ), d < 7 → R n s t d = 0 := by
  induction n with
  | zero =>
    intro s t d hd
    unfold R
    simp only [zero_add, T_spec _ s t d hd]
    exact R_base s t ⟨d, hd⟩
  | succ n ih =>
    intro s t d hd
    have : R (n + 1) s t d = F (R n) s t d := by
      change cnt (n + 7 + 1) s t d - 7 * cnt (n + 6 + 1) s t d + 17 * cnt (n + 5 + 1) s t d
        - 17 * cnt (n + 4 + 1) s t d + 7 * cnt (n + 3 + 1) s t d - cnt (n + 2 + 1) s t d = _
      rw [cnt_succ, cnt_succ, cnt_succ, cnt_succ, cnt_succ, cnt_succ]
      exact F_comb _ _ _ _ _ _ s t d
    rw [this]
    exact F_zero _ ih s t d hd

/-- the sequence of the statement -/
def f (n : ℕ) : ℤ := circuits n 6

theorem f_eq (n : ℕ) : f n = ∑ s : Pair, look (T n) s s 6 :=
  show ∑ s : Pair, cnt n s s 6 = _ from Finset.sum_congr rfl fun s _ => T_spec n s s 6 (by norm_num)

set_option maxRecDepth 100000 in
theorem f_vals : (∑ s : Pair, look (T 0) s s 6) = 0 ∧ (∑ s : Pair, look (T 1) s s 6) = 4 ∧
    (∑ s : Pair, look (T 2) s s 6) = 16 ∧ (∑ s : Pair, look (T 3) s s 6) = 60 ∧
    (∑ s : Pair, look (T 4) s s 6) = 208 ∧ (∑ s : Pair, look (T 5) s s 6) = 680 ∧
    (∑ s : Pair, look (T 6) s s 6) = 2136 := by
  decide +kernel

theorem diff_f (n : ℕ) : difference f n = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := f_vals
  have step : ∀ n, difference f (n + 3) = difference f (n + 2) := by
    intro n
    have : difference f (n + 3) - difference f (n + 2) = ∑ s : Pair, R n s s 6 := by
      unfold difference f circuits R cnt
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      ring_nf
    rw [Finset.sum_eq_zero fun s _ => R_zero n s s 6 (by norm_num)] at this
    linarith
  have b0 : difference f 0 = 0 := by unfold difference; simp only [f_eq, zero_add]; rw [h0, h1, h2, h3, h4]; norm_num
  have b1 : difference f 1 = 0 := by unfold difference; simp only [f_eq]; rw [h1, h2, h3, h4, h5]; norm_num
  have b2 : difference f 2 = 0 := by unfold difference; simp only [f_eq]; rw [h2, h3, h4, h5, h6]; norm_num
  match n with
  | 0 => exact b0
  | 1 => exact b1
  | n + 2 =>
    induction n with
    | zero => exact b2
    | succ n ih => rw [show n + 1 + 2 = n + 3 from rfl, step]; exact ih

theorem rec_unique (u v : ℕ → ℤ) (hu : ∀ n, difference u n = 0) (hv : ∀ n, difference v n = 0)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : ∀ n, u n = v n := by
  have key : ∀ n, u n = v n ∧ u (n + 1) = v (n + 1) ∧ u (n + 2) = v (n + 2) ∧ u (n + 3) = v (n + 3) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1, h2, h3⟩
    | succ n ih =>
      obtain ⟨a, b, c, d⟩ := ih
      refine ⟨b, c, d, ?_⟩
      have e1 := hu n
      have e2 := hv n
      unfold difference at e1 e2
      rw [show n + 1 + 3 = n + 4 from rfl]
      linarith
  exact fun n => (key n).1

theorem diff_formula (n : ℕ) : difference (formula 1) n = 0 := by
  have fib_rec : ∀ k, (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
    intro k; rw [Nat.fib_add_two]; push_cast; ring
  cases n with
  | zero => decide
  | succ n =>
    unfold difference
    simp only [show n + 1 + 3 = n + 3 + 1 from rfl,
      show n + 1 + 2 = n + 2 + 1 from rfl, formula, stride]
    have e3 := fib_rec (2 * n + 1)
    have e4 := fib_rec (2 * n + 2)
    have e5 := fib_rec (2 * n + 3)
    have e6 := fib_rec (2 * n + 4)
    have e7 := fib_rec (2 * n + 5)
    have e8 := fib_rec (2 * n + 6)
    have e9 := fib_rec (2 * n + 7)
    rw [show 2 * (n + 4) + 1 = 2 * n + 7 + 2 by ring, show 2 * (n + 3) + 1 = 2 * n + 5 + 2 by ring,
      show 2 * (n + 2) + 1 = 2 * n + 3 + 2 by ring, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring]
    rw [e9, e8, e7, e6, e5, e4, e3]
    push_cast
    ring

theorem f_formula : ∀ n, f n = formula 1 n := by
  obtain ⟨h0, h1, h2, h3, -⟩ := f_vals
  refine rec_unique _ _ diff_f diff_formula ?_ ?_ ?_ ?_
  · rw [f_eq, h0]; rfl
  · rw [f_eq, h1]; decide
  · rw [f_eq, h2]; decide
  · rw [f_eq, h3]; decide

theorem pascal_sum (g : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ range (m + 2), ((m + 1).choose j : ℤ) * g j
      = ∑ j ∈ range (m + 1), (m.choose j : ℤ) * g j
        + ∑ j ∈ range (m + 1), (m.choose j : ℤ) * g (j + 1) := by
  have h1 : ∑ j ∈ range (m + 1), (m.choose j : ℤ) * g j
      = ∑ j ∈ range (m + 1), (m.choose (j + 1) : ℤ) * g (j + 1) + g 0 := by
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m]
    simp
  rw [Finset.sum_range_succ' _ (m + 1), h1]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
  simp
  ring

theorem fib_sum (m : ℕ) : ∀ r : ℕ,
    ∑ j ∈ range (m + 1), (m.choose j : ℤ) * (Nat.fib (j + r) : ℤ) = Nat.fib (2 * m + r) := by
  induction m with
  | zero => intro r; simp
  | succ m ih =>
    intro r
    rw [pascal_sum (fun j => (Nat.fib (j + r) : ℤ)) m, ih r]
    have := ih (r + 1)
    simp only [show ∀ j, j + (r + 1) = j + 1 + r from fun j => by ring] at this
    rw [this, show 2 * (m + 1) + r = 2 * m + r + 2 by ring, Nat.fib_add_two]
    push_cast
    ring_nf

theorem weighted (n : ℕ) : formula 1 n = 4 * (weightedFib n : ℤ) := by
  cases n with
  | zero => decide
  | succ m =>
    unfold weightedFib
    rw [Finset.sum_range_succ' _ (m + 1)]
    have : ∀ j, (m + 1).choose (j + 1) * (j + 1) * Nat.fib (j + 1)
        = (m + 1) * (m.choose j * Nat.fib (j + 1)) := by
      intro j
      rw [← Nat.add_one_mul_choose_eq]
      ring
    simp only [this, ← Finset.mul_sum]
    have h := fib_sum m 1
    push_cast
    rw [h]
    simp [formula, stride]
    ring

open PowerSeries in
theorem series_id : series 6 * (1 - 3 * X + X ^ 2) ^ 2 = 4 * X * (1 - 2 * X + 2 * X ^ 2) := by
  have hL : series 6 * (1 - 3 * X + X ^ 2) ^ 2 = series 6 * X ^ 0
      - (6 : ℤ) • (series 6 * X ^ 1) + (11 : ℤ) • (series 6 * X ^ 2)
      - (6 : ℤ) • (series 6 * X ^ 3) + series 6 * X ^ 4 := by
    simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
  have hR : (4 : S) * X * (1 - 2 * X + 2 * X ^ 2) = (4 : ℤ) • (X : S) ^ 1
      - (8 : ℤ) • (X : S) ^ 2 + (8 : ℤ) • (X : S) ^ 3 := by
    simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
  rw [hL, hR]
  obtain ⟨h0, h1, h2, h3, -⟩ := f_vals
  have v0 : circuits 0 6 = 0 := (f_eq 0).trans h0
  have v1 : circuits 1 6 = 4 := (f_eq 1).trans h1
  have v2 : circuits 2 6 = 16 := (f_eq 2).trans h2
  have v3 : circuits 3 6 = 60 := (f_eq 3).trans h3
  ext n
  have cs : ∀ (k : ℤ) (p : S) (m : ℕ), PowerSeries.coeff m (k • p) = k * PowerSeries.coeff m p :=
    fun k p m => PowerSeries.coeff_smul m p k
  simp only [map_add, map_sub, cs, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, series, PowerSeries.coeff_mk]
  match n with
  | 0 => simp [v0]
  | 1 => simp [v0, v1]
  | 2 => simp [v0, v1, v2]
  | 3 => simp [v0, v1, v2, v3]
  | n + 4 =>
    have := diff_f n
    unfold difference f at this
    simp
    linarith

end OMA.P_oeis_a121254

open OMA.S_oeis_a121254 OMA.P_oeis_a121254 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121254.main :=
  ⟨diff_f, series_id, funext f_formula, fun n => (f_formula n).trans (weighted n)⟩
