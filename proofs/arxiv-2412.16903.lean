import OMAStatements.S_arxiv_2412_16903
import Mathlib

open OMA.S_arxiv_2412_16903

namespace OMA.Aux2412

lemma mul_zero_left (S : Set ℕ) (v : ℕ+ →₀ ℤ) : mul S 0 v = 0 := by
  unfold mul; exact Finsupp.sum_zero_index

lemma mul_zero_right (S : Set ℕ) (u : ℕ+ →₀ ℤ) : mul S u 0 = 0 := by
  unfold mul; simp [Finsupp.sum_zero_index]

lemma mul_add_left (S : Set ℕ) (u u' v : ℕ+ →₀ ℤ) :
    mul S (u + u') v = mul S u v + mul S u' v := by
  unfold mul
  apply Finsupp.sum_add_index'
  · intro s; simp
  · intro s a b; simp only [add_mul, add_smul, Finsupp.sum_add]

lemma mul_add_right (S : Set ℕ) (u v v' : ℕ+ →₀ ℤ) :
    mul S u (v + v') = mul S u v + mul S u v' := by
  unfold mul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr (fun s _ => ?_)
  apply Finsupp.sum_add_index'
  · intro t; simp
  · intro t a b; simp only [mul_add, add_smul]

lemma mul_smul_left (S : Set ℕ) (k : ℤ) (u v : ℕ+ →₀ ℤ) :
    mul S (k • u) v = k • mul S u v :=
  map_zsmul (AddMonoidHom.mk' (fun u => mul S u v) (fun a b => mul_add_left S a b v)) k u

lemma mul_smul_right (S : Set ℕ) (k : ℤ) (u v : ℕ+ →₀ ℤ) :
    mul S u (k • v) = k • mul S u v :=
  map_zsmul (AddMonoidHom.mk' (fun v => mul S u v) (fun a b => mul_add_right S u a b)) k v

lemma mul_single_single (S : Set ℕ) (s t : ℕ+) (a b : ℤ) :
    mul S (Finsupp.single s a) (Finsupp.single t b) = (a * b) • bp S s t := by
  unfold mul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

lemma bp_comm (S : Set ℕ) (s t : ℕ+) : bp S s t = bp S t s := by
  unfold bp
  by_cases h : (s : ℕ) = t
  · have : s = t := PNat.eq h
    subst this; rfl
  · rw [if_neg h, if_neg (fun h' => h h'.symm), min_comm]

lemma mul_symm (S : Set ℕ) (u v : ℕ+ →₀ ℤ) : mul S u v = mul S v u := by
  unfold mul
  refine (Finsupp.sum_comm u v (fun s a t b => (a * b) • bp S s t)).trans ?_
  refine Finsupp.sum_congr (fun t _ => Finsupp.sum_congr (fun s _ => ?_))
  rw [bp_comm S s t, mul_comm]

lemma x_zero : x 0 = 0 := by simp [x]

lemma x_pos {n : ℕ} (h : 0 < n) : x n = Finsupp.single n.toPNat' 1 := by simp [x, h]

lemma single_eq_x (a : ℕ+) : Finsupp.single a (1 : ℤ) = x (a : ℕ) := by
  rw [x_pos a.pos, PNat.coe_toPNat']

lemma mul_x_x (S : Set ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    mul S (x m) (x n) = bp S m.toPNat' n.toPNat' := by
  rw [x_pos hm, x_pos hn, mul_single_single]; simp

lemma mul_x_lt (S : Set ℕ) {m n : ℕ} (h : m < n) : mul S (x m) (x n) = x m + x m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [x_zero, mul_zero_left]
  · have hn : 0 < n := by omega
    rw [mul_x_x S hm hn]
    unfold bp
    rw [PNat.toPNat'_coe hm, PNat.toPNat'_coe hn, if_neg (by omega), min_eq_left (by omega),
      two_nsmul]

lemma mul_x_gt (S : Set ℕ) {m n : ℕ} (h : m < n) : mul S (x n) (x m) = x m + x m := by
  rw [mul_symm, mul_x_lt S h]

lemma mul_x_ne (S : Set ℕ) {m n : ℕ} (h : m ≠ n) :
    mul S (x m) (x n) = x (min m n) + x (min m n) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [mul_x_lt S h, min_eq_left h.le]
  · rw [mul_x_gt S h, min_eq_right h.le]

lemma mul_x_self_notin (S : Set ℕ) {m : ℕ} (hm : 0 < m) (h : m ∉ S) :
    mul S (x m) (x m) = x m + x m := by
  rw [mul_x_x S hm hm]
  unfold bp
  rw [PNat.toPNat'_coe hm, if_pos rfl, if_neg h, two_nsmul]

lemma mul_x_self_in (S : Set ℕ) {m : ℕ} (hm : 0 < m) (h : m ∈ S) :
    mul S (x m) (x m) = x (m - 1) + x (m + 1) := by
  rw [mul_x_x S hm hm]
  unfold bp
  rw [PNat.toPNat'_coe hm, if_pos rfl, if_pos h]

lemma assoc_aab (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hne : s ≠ t) :
    mul S (mul S (x s) (x s)) (x t) = mul S (x s) (mul S (x s) (x t)) := by
  by_cases hsS : s ∈ S
  · rw [mul_x_self_in S hs hsS, mul_add_left]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [mul_x_lt S h, mul_add_right, mul_x_self_in S hs hsS,
        mul_x_lt S (by omega : s - 1 < t)]
      rcases Nat.lt_or_ge (s + 1) t with h' | h'
      · rw [mul_x_lt S h']; abel
      · have : t = s + 1 := by omega
        subst this
        rw [mul_x_self_notin S (by omega) (hS s hsS)]; abel
    · rw [mul_x_gt S h, mul_add_right, mul_x_gt S h, mul_x_gt S (by omega : t < s + 1)]
      rcases Nat.lt_or_ge t (s - 1) with h' | h'
      · rw [mul_x_gt S h']
      · have e : s - 1 = t := by omega
        rw [e]
        have htS : t ∉ S := fun htS => by
          have h1 := hS t htS
          have e' : t + 1 = s := by omega
          rw [e'] at h1; exact h1 hsS
        rw [mul_x_self_notin S ht htS]
  · rw [mul_x_self_notin S hs hsS, mul_add_left]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [mul_x_lt S h, mul_add_right, mul_x_self_notin S hs hsS]
    · rw [mul_x_gt S h, mul_add_right, mul_x_gt S h]

lemma assoc_x (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    mul S (mul S (x a) (x b)) (x c) = mul S (x a) (mul S (x b) (x c)) := by
  by_cases hac : a = c
  · subst hac
    rw [mul_symm S (x b) (x a), mul_symm S (mul S (x a) (x b)) (x a)]
  by_cases hab : a = b
  · subst hab
    exact assoc_aab S hS ha hc hac
  by_cases hbc : b = c
  · subst hbc
    calc mul S (mul S (x a) (x b)) (x b) = mul S (x b) (mul S (x b) (x a)) := by
          rw [mul_symm S (mul S (x a) (x b)) (x b), mul_symm S (x a) (x b)]
      _ = mul S (mul S (x b) (x b)) (x a) := (assoc_aab S hS hb ha (Ne.symm hab)).symm
      _ = mul S (x a) (mul S (x b) (x b)) := mul_symm S _ _
  have h1 : min a b ≠ c := by omega
  have h2 : a ≠ min b c := by omega
  rw [mul_x_ne S hab, mul_add_left, mul_x_ne S h1, mul_x_ne S hbc, mul_add_right,
    mul_x_ne S h2, min_assoc]

lemma assoc_basis (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) (a b c : ℕ+) :
    mul S (mul S (Finsupp.single a 1) (Finsupp.single b 1)) (Finsupp.single c 1)
      = mul S (Finsupp.single a 1) (mul S (Finsupp.single b 1) (Finsupp.single c 1)) := by
  rw [single_eq_x a, single_eq_x b, single_eq_x c]
  exact assoc_x S hS a.pos b.pos c.pos

theorem mul_assoc_full (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) (u v w : ℕ+ →₀ ℤ) :
    mul S (mul S u v) w = mul S u (mul S v w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [mul_zero_left]
  | add u u' hu hu' => simp only [mul_add_left, hu, hu']
  | single a p =>
    induction v using Finsupp.induction_linear with
    | zero => simp only [mul_zero_left, mul_zero_right]
    | add v v' hv hv' => simp only [mul_add_left, mul_add_right, hv, hv']
    | single b q =>
      induction w using Finsupp.induction_linear with
      | zero => simp only [mul_zero_right]
      | add w w' hw hw' => simp only [mul_add_right, hw, hw']
      | single c r =>
        rw [← Finsupp.smul_single_one a p, ← Finsupp.smul_single_one b q,
          ← Finsupp.smul_single_one c r]
        simp only [mul_smul_left, mul_smul_right]
        rw [assoc_basis S hS]

lemma f_add (u v : ℕ+ →₀ ℤ) : f (u + v) = f u + f v := by
  unfold f
  apply Finsupp.sum_add_index'
  · intro s; simp
  · intro s a b; ring

lemma f_x (n : ℕ) : f (x n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [x_zero, f]
  · rw [x_pos hn]; unfold f; rw [Finsupp.sum_single_index (by simp)]
    simp [PNat.toPNat'_coe hn]

lemma x_nonneg (n : ℕ) (r : ℕ+) : 0 ≤ x n r := by
  unfold x
  split_ifs
  · rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · simp

lemma bp_nonneg (S : Set ℕ) (s t r : ℕ+) : 0 ≤ bp S s t r := by
  unfold bp
  split_ifs
  · rw [Finsupp.add_apply]; exact add_nonneg (x_nonneg _ _) (x_nonneg _ _)
  · rw [two_nsmul, Finsupp.add_apply]; exact add_nonneg (x_nonneg _ _) (x_nonneg _ _)
  · rw [two_nsmul, Finsupp.add_apply]; exact add_nonneg (x_nonneg _ _) (x_nonneg _ _)

end OMA.Aux2412

open OMA.Aux2412

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16903.main := by
  intro S hS
  refine ⟨fun u v w => mul_assoc_full S hS u v w, fun u v => mul_symm S u v, ?_, ?_, ?_⟩
  · intro s t r
    rw [mul_single_single, one_mul, one_smul]
    exact bp_nonneg S s t r
  · have h : ((1 : ℕ+) : ℕ) < ((2 : ℕ+) : ℕ) := by decide
    rw [single_eq_x, single_eq_x, mul_x_lt S h, two_nsmul]
  · intro s t
    rw [single_eq_x s, single_eq_x t]
    have hs := s.pos
    have ht := t.pos
    rcases lt_trichotomy (s : ℕ) (t : ℕ) with h | h | h
    · rw [mul_x_lt S h, f_add, f_x]; omega
    · have e : s = t := PNat.eq h
      subst e
      by_cases hsS : (s : ℕ) ∈ S
      · rw [mul_x_self_in S hs hsS, f_add, f_x, f_x]; omega
      · rw [mul_x_self_notin S hs hsS, f_add, f_x]; omega
    · rw [mul_x_gt S h, f_add, f_x]; omega
