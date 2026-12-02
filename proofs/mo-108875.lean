import OMAStatements.S_mo_108875

open Finset
open scoped BigOperators

namespace OMA.S_mo_108875

def coin (f : ℕ → ℚ) (t : ℕ) : ℚ := (f t + f (t + 1)) / 2

def toss : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f => f
  | n + 1, f => coin (toss n f)

def score (k : ℕ) (t : ℕ) : ℚ := if t ≤ k then 1 else 0

def shared (f : ℕ → ℚ) (x y : ℕ) : ℚ := toss x (fun t => (toss y f t)^2) 0

lemma toss_comp (x y : ℕ) (f : ℕ → ℚ) : toss x (toss y f) = toss (x+y) f := by
  induction x with
  | zero => simp [toss]
  | succ x ih => rw [Nat.succ_add, toss, toss, ih]

lemma toss_right (n : ℕ) (f : ℕ → ℚ) : toss (n + 1) f = toss n (coin f) := by
  simpa only [toss] using (toss_comp n 1 f).symm

lemma toss_sub (n : ℕ) (f g : ℕ → ℚ) (t : ℕ) :
    toss n (fun i => f i - g i) t = toss n f t - toss n g t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [toss, coin, ih]; ring

lemma toss_mono (n : ℕ) (f g : ℕ → ℚ) (h : ∀ t, f t ≤ g t) (t : ℕ) :
    toss n f t ≤ toss n g t := by
  induction n generalizing t with
  | zero => exact h t
  | succ n ih => simp only [toss, coin]; linarith [ih t, ih (t + 1)]

def gap (f : ℕ → ℚ) (t : ℕ) : ℚ := (f (t+1) - f t)^2 / 4

lemma shared_diff (f : ℕ → ℚ) (x y : ℕ) :
    shared f (x+1) y - shared f x (y+1) = toss x (gap (toss y f)) 0 := by
  unfold shared
  rw [toss_right, ← toss_sub]
  congr 2
  funext t
  simp only [toss, gap, coin]
  ring

lemma shared_convex (f : ℕ → ℚ) (x y : ℕ) :
    shared f (x+1) (y+1) - shared f x (y+2) ≤
    shared f (x+2) y - shared f (x+1) (y+1) := by
  rw [show y+2 = (y+1)+1 by rfl, show x+2 = (x+1)+1 by rfl]
  rw [shared_diff, shared_diff, toss_right x (gap (toss y f))]
  apply toss_mono
  intro t
  simp only [toss, gap, coin]
  nlinarith [sq_nonneg (toss y f (t+1+1) - 2 * toss y f (t+1) + toss y f t)]

lemma chord (s : ℕ → ℚ) (x n : ℕ) (hx : x ≤ n)
    (hc : ∀ i, i+2 ≤ n → s (i+1) - s i ≤ s (i+2) - s (i+1)) :
    (n : ℚ) * s x ≤ ((n-x : ℕ) : ℚ) * s 0 + (x : ℚ) * s n := by
  by_cases he : x = n
  · subst x; simp
  let d (i : ℕ) := s (i+1) - s i
  have hm (i j : ℕ) (hij : i ≤ j) (hj : j < n) : d i ≤ d j := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j _ ih => exact (ih (by omega)).trans (hc j (by omega))
  have hl : s x - s 0 ≤ (x : ℚ) * d x := by
    rw [← Finset.sum_range_sub s x]
    calc
      ∑ i ∈ range x, d i ≤ ∑ _i ∈ range x, d x :=
        sum_le_sum fun i hi => hm i x (mem_range.mp hi).le (by omega)
      _ = _ := by simp [nsmul_eq_mul]
  have hr : ((n-x : ℕ) : ℚ) * d x ≤ s n - s x := by
    have hh : x + (n-x) = n := by omega
    have ht := Finset.sum_range_sub (fun i => s (x+i)) (n-x)
    simp only [hh, Nat.add_zero] at ht
    rw [← ht]
    calc
      ((n-x : ℕ) : ℚ) * d x = ∑ _i ∈ range (n-x), d x := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ range (n-x), d (x+i) :=
        sum_le_sum fun i hi => hm x (x+i) (by omega) (by have := mem_range.mp hi; omega)
      _ = _ := by simp [d, Nat.add_assoc]
  have h1 := mul_le_mul_of_nonneg_left hl (show (0 : ℚ) ≤ ↑(n-x) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hr (show (0 : ℚ) ≤ ↑x by positivity)
  rw [Nat.cast_sub hx] at h1 h2 ⊢
  linarith [h1, h2]

lemma shared_bound (f : ℕ → ℚ) (x y : ℕ) :
    (↑(x + y) : ℚ) * shared f x y ≤ (y : ℚ) * shared f 0 (x + y) + (x : ℚ) * shared f (x + y) 0 := by
  have h := chord (fun i => shared f i (x+y-i)) x (x+y) (by omega) (by
    intro i hi
    have h₀ : x+y-i = (x+y-(i+2))+2 := by omega
    have h₁ : x+y-(i+1) = (x+y-(i+2))+1 := by omega
    change shared f (i+1) (x+y-(i+1)) - shared f i (x+y-i) ≤ _
    simp only [h₀, h₁]
    exact shared_convex f i (x+y-(i+2)))
  simpa using h

lemma heads_sum {n : ℕ} (s : Fin n → Bool) : heads s = ∑ i, if s i = true then 1 else 0 := by
  simp [heads]

lemma heads_cons {n : ℕ} (b : Bool) (s : Fin n → Bool) :
    heads (Fin.cons b s) = (if b = true then 1 else 0) + heads s := by
  simp only [heads_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma toss_sum (n : ℕ) (f : ℕ → ℚ) (t : ℕ) :
    ∑ s : Fin n → Bool, f (t + heads s) = 2^n * toss n f t := by
  induction n generalizing t with
  | zero => simp [heads, toss]
  | succ n ih =>
    have h := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
      (fun p => f (t + heads (Fin.cons p.1 p.2)))
      (fun s => f (t + heads s)) (fun _ => rfl)
    rw [← h, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [heads_cons, if_true, if_false, Bool.false_eq_true, zero_add, ← Nat.add_assoc, ih,
      toss, coin, pow_succ]
    ring

lemma joint_shared (k x : ℕ) : jointProbability k x = shared (score k) x (2*k+1-x) := by
  classical
  let y := 2*k+1-x
  change ((Finset.univ.filter (fun t : (Fin x → Bool) × (Fin y → Bool) × (Fin y → Bool) =>
    heads t.1 + heads t.2.1 ≤ k ∧ heads t.1 + heads t.2.2 ≤ k)).card : ℚ) / _ = _
  have hcard : (Fintype.card (Outcomes k x) : ℚ) = 2^x * (2^y * 2^y) := by
    change (Fintype.card ((Fin x → Bool) × (Fin y → Bool) × (Fin y → Bool)) : ℚ) = _
    simp
  rw [hcard, div_eq_iff (by positivity)]
  have he (a b : ℕ) : (if a ≤ k ∧ b ≤ k then (1 : ℚ) else 0) = score k a * score k b := by
    by_cases ha : a ≤ k <;> by_cases hb : b ≤ k <;> simp [score, ha, hb]
  rw [show ((Finset.univ.filter (fun t : (Fin x → Bool) × (Fin y → Bool) × (Fin y → Bool) =>
    heads t.1 + heads t.2.1 ≤ k ∧ heads t.1 + heads t.2.2 ≤ k)).card : ℚ) =
    ∑ t : (Fin x → Bool) × (Fin y → Bool) × (Fin y → Bool),
      score k (heads t.1 + heads t.2.1) * score k (heads t.1 + heads t.2.2) by
    simp [← he]]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, toss_sum, ← Finset.sum_mul]
  have hp (s : Fin x → Bool) : (2^y * toss y (score k) (heads s)) *
      (2^y * toss y (score k) (heads s)) =
      (toss y (score k) (heads s))^2 * (2^y * 2^y) := by ring
  simp only [hp, ← Finset.sum_mul]
  have hs := toss_sum x (fun t => (toss y (score k) t)^2) 0
  simp only [Nat.zero_add] at hs
  rw [hs]
  change _ = toss x (fun t => (toss y (score k) t)^2) 0 * _
  ring

lemma toss_mirror (n : ℕ) (f g : ℕ → ℚ) (a b : ℕ)
    (h : ∀ i ≤ n, f (a+i) + g (b+n-i) = 1) : toss n f a + toss n g b = 1 := by
  induction n generalizing a b with
  | zero => simpa [toss] using h 0 (by omega)
  | succ n ih =>
    have h₁ := ih a (b+1) (by
      intro i hi
      rw [show b+1+n-i = b+(n+1)-i by omega]
      exact h i (by omega))
    have h₂ := ih (a+1) b (by
      intro i hi
      have hh := h (i+1) (by omega)
      rwa [show a+(i+1) = a+1+i by omega, show b+(n+1)-(i+1) = b+n-i by omega] at hh)
    simp only [toss, coin]
    linarith

lemma toss_score_mean (k : ℕ) : toss (2*k+1) (score k) 0 = 1/2 := by
  have h := toss_mirror (2*k+1) (score k) (score k) 0 0 (by
    intro i hi
    simp only [score, Nat.zero_add]
    split_ifs <;> first | omega | norm_num)
  linarith

end OMA.S_mo_108875

open OMA.S_mo_108875

theorem OMA.solution : type_of% @OMA.S_mo_108875.main := by
  intro k x hx
  rw [joint_shared]
  let y := 2*k+1-x
  change shared (score k) x y ≤ _
  have hxy : x+y = 2*k+1 := by dsimp [y]; omega
  have h := shared_bound (score k) x y
  rw [hxy] at h
  have h₀ : shared (score k) 0 (2*k+1) = 1/4 := by
    change (toss (2*k+1) (score k) 0)^2 = _
    rw [toss_score_mean]
    norm_num
  have h₁ : shared (score k) (2*k+1) 0 = 1/2 := by
    change toss (2*k+1) (fun t => (score k t)^2) 0 = _
    have hs : (fun t => (score k t)^2) = score k := by
      funext t
      simp only [score]
      split_ifs <;> norm_num
    rw [hs, toss_score_mean]
  rw [h₀, h₁] at h
  push_cast at h
  have hcast : (x : ℚ) + (y : ℚ) = 2*(k:ℚ)+1 := by exact_mod_cast hxy
  have hy : (y : ℚ) = 2*(k:ℚ)+1-(x:ℚ) := by linarith only [hcast]
  have hd : (0 : ℚ) < 2*(k:ℚ)+1 := by positivity
  calc
    _ ≤ ((y : ℚ) * (1/4) + (x : ℚ) * (1/2)) / (2*(k:ℚ)+1) :=
      (le_div_iff₀ hd).2 (by rw [mul_comm]; exact h)
    _ = _ := by
      rw [hy]
      field_simp [hd.ne'] <;> ring