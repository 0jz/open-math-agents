import OMAStatements.S_mo_456293

open OMA.S_mo_456293
open scoped BigOperators
namespace GreenAux
open Finset.HasAntidiagonal

def unitStep {n : ℕ} (i : Fin n) : Fin n → ℤ := Pi.single i 1

lemma walks_zero (x : Fin 8 → ℤ) : walks 8 0 x = if x = 0 then 1 else 0 := by
  classical
  by_cases h : x = 0 <;> simp [walks, h, eq_comm]

lemma walks_succ (k : ℕ) (x : Fin 8 → ℤ) : walks 8 (k+1) x =
    ∑ i : Fin 8, (walks 8 k (x-unitStep i) + walks 8 k (x+unitStep i)) := by
  classical
  let e : ((Fin 8 × Bool) × (Fin k → Fin 8 × Bool)) ≃ (Fin (k+1) → Fin 8 × Bool) :=
    ⟨fun p => Fin.cons p.1 p.2, fun w => (w 0, Fin.tail w),
      by rintro ⟨a,w⟩; simp, by intro w; simp⟩
  have h := Fintype.sum_equiv e
    (fun p => if ∑ j, step ((Fin.cons p.1 p.2 : Fin (k+1) → Fin 8 × Bool) j) = x then (1:ℕ) else 0)
    (fun w => if ∑ j, step (w j) = x then (1:ℕ) else 0)
    (by intro p; rfl)
  have he (s : Fin 8 × Bool) (w : Fin k → Fin 8 × Bool) :
      (∑ j, step ((Fin.cons s w : Fin (k+1) → Fin 8 × Bool) j)) = step s + ∑ j, step (w j) := by
    rw [Fin.sum_univ_succ]; simp
  have hs (i : Fin 8) : step (i, false) = -unitStep i := by
    funext j
    by_cases hj : j = i <;> simp [step, unitStep, hj, Pi.single_eq_of_ne]
  simp only [walks, Finset.card_filter]
  rw [← h, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [he, ← eq_sub_iff_add_eq', Fintype.sum_bool, hs, sub_neg_eq_add]
  rfl

def ic (k : ℕ) (j : ℤ) : ℕ := if j < 0 then 0 else Nat.fast_choose k j.toNat
def line (k : ℕ) (x : ℤ) : ℕ := if ((k : ℤ) + x) % 2 = 0 then ic k (((k : ℤ) + x) / 2) else 0

lemma ic_succ (k : ℕ) (j : ℤ) : ic (k+1) (j+1) = ic k j + ic k (j+1) := by
  simp only [ic, ← Nat.choose_eq_fast_choose]
  rcases lt_trichotomy j (-1) with h | h | h
  · simp [show j < 0 by omega, show j + 1 < 0 by omega]
  · subst j; norm_num
  · have h₁ : ¬ j < 0 := by omega
    have h₂ : ¬ j + 1 < 0 := by omega
    have h₃ : (j+1).toNat = j.toNat + 1 := by omega
    simp [h₁, h₂, h₃, Nat.choose_succ_succ]

@[simp] lemma line_zero (x : ℤ) : line 0 x = if x = 0 then 1 else 0 := by
  simp only [line, Nat.cast_zero, zero_add, ic, ← Nat.choose_eq_fast_choose]
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hp : x % 2 = 0
    · by_cases hn : x / 2 < 0
      · simp [hx, hp, hn]
      · simp [hx, hp, hn, Nat.choose_eq_zero_of_lt (show 0 < (x/2).toNat by omega)]
    · simp [hx, hp]

lemma line_succ (k : ℕ) (x : ℤ) : line (k+1) x = line k (x-1) + line k (x+1) := by
  simp only [line, Nat.cast_add, Nat.cast_one]
  have h₂ : ((k : ℤ) + 1 + x) = (k : ℤ) + (x+1) := by ring
  have h₃ : ((k : ℤ) + (x+1)) / 2 = ((k : ℤ) + (x-1)) / 2 + 1 := by omega
  have h₄ : ((k : ℤ) + (x+1)) % 2 = ((k : ℤ) + (x-1)) % 2 := by omega
  rw [h₂,h₄,h₃]
  split_ifs <;> simp [ic_succ]

def pl (k : ℕ) (x y : ℤ) : ℕ := line k (x+y) * line k (x-y)

@[simp] lemma pl_zero (x y : ℤ) : pl 0 x y = if x = 0 ∧ y = 0 then 1 else 0 := by
  simp only [pl, line_zero]
  split_ifs <;> first | rfl | omega

lemma pl_succ (k : ℕ) (x y : ℤ) : pl (k+1) x y = (pl k (x-1) y + pl k (x+1) y) + (pl k x (y-1) + pl k x (y+1)) := by
  simp only [pl,line_succ]
  rw [show x - 1 + y = x + y - 1 by ring, show x - 1 - y = x - y - 1 by ring,
      show x + 1 + y = x + y + 1 by ring, show x + 1 - y = x - y + 1 by ring,
      show x + (y - 1) = x + y - 1 by ring, show x - (y - 1) = x - y + 1 by ring,
      show x + (y + 1) = x + y + 1 by ring, show x - (y + 1) = x - y - 1 by ring]
  ring

lemma central_bound (m : ℕ) : (2 * (m : ℝ) + 1) * (m.centralBinom : ℝ)^2 ≤ 16^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have he : ((m : ℝ) + 1) * ((m+1).centralBinom : ℝ) = 2 * (2 * (m : ℝ) + 1) * (m.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    push_cast
    apply le_of_mul_le_mul_left ?_ (show (0:ℝ) < (m+1)^2 by positivity)
    calc
      _ = (4 * (2 * (m : ℝ) + 1) * (2 * ((m:ℝ)+1) + 1)) * ((2 * (m : ℝ) + 1) * (m.centralBinom : ℝ)^2) := by
        linear_combination (2 * ((m : ℝ)+1) + 1) * (((m : ℝ)+1) * ((m+1).centralBinom : ℝ) + 2 * (2 * (m : ℝ) + 1) * (m.centralBinom : ℝ)) * he
      _ ≤ (16 * ((m : ℝ)+1)^2) * 16^m := by
        apply mul_le_mul (by nlinarith) ih <;> positivity
      _ = _ := by rw [pow_succ]; ring

lemma choose_bound (k j : ℕ) : ((k : ℝ)+1) * (k.choose j : ℝ)^2 ≤ 4^k := by
  have hmid : (k.choose j : ℝ) ≤ (k.choose (k/2) : ℝ) := by exact_mod_cast Nat.choose_le_middle j k
  calc
    _ ≤ ((k : ℝ)+1) * (k.choose (k/2) : ℝ)^2 := by gcongr
    _ ≤ _ := by
      let m := k / 2
      have hm : k = 2*m ∨ k = 2*m+1 := by dsimp [m]; omega
      change ((k:ℝ)+1) * (k.choose m : ℝ)^2 ≤ _
      rcases hm with hk | hk
      · rw [hk]
        change (((2*m:ℕ):ℝ)+1) * (m.centralBinom : ℝ)^2 ≤ _
        push_cast
        rw [pow_mul]
        norm_num
        exact central_bound m
      · rw [hk, pow_succ (4:ℝ) (2*m), pow_mul (4:ℝ) 2 m]
        have hn : (m+1).centralBinom = 2 * (2*m+1).choose m := by
          change (2*(m+1)).choose (m+1) = _
          rw [show 2*(m+1) = (2*m+1)+1 by omega, Nat.choose_succ_succ, Nat.choose_symm_half]
          omega
        have he : ((m+1).centralBinom : ℝ) = 2 * ((2*m+1).choose m : ℝ) := by exact_mod_cast hn
        have hh := central_bound (m+1)
        rw [he, pow_succ (16:ℝ) m] at hh
        push_cast at hh ⊢
        norm_num at *
        have hnon : (0:ℝ) ≤ ((2*m+1).choose m : ℝ)^2 := by positivity
        nlinarith

lemma line_bound (k : ℕ) (x : ℤ) : (line k x : ℝ)^2 ≤ 4^k / ((k:ℝ)+1) := by
  simp only [line, ic, ← Nat.choose_eq_fast_choose]
  split_ifs
  · simp; positivity
  · rw [le_div_iff₀ (by positivity), mul_comm]; exact choose_bound _ _
  · simp; positivity

lemma pl_bound (k : ℕ) (x y : ℤ) : (pl k x y : ℝ) ≤ 4^k / ((k:ℝ)+1) := by
  have hp := line_bound k (x+y)
  have hq := line_bound k (x-y)
  push_cast [pl]
  nlinarith [sq_nonneg ((line k (x+y) : ℝ) - (line k (x-y) : ℝ))]

def conv (f g : ℕ → ℕ) (k : ℕ) : ℕ := ∑ p ∈ antidiagonal k, Nat.fast_choose k p.1 * (f p.1 * g p.2)
lemma memAD (p : ℕ × ℕ) (k : ℕ) : p ∈ antidiagonal k ↔ p.1+p.2=k := by simp
@[simp] lemma conv_zero (f g : ℕ → ℕ) : conv f g 0 = f 0 * g 0 := by simp [conv, ← Nat.choose_eq_fast_choose]

lemma conv_succ (f g : ℕ → ℕ) (k : ℕ) : conv f g (k+1) = conv (fun i => f (i+1)) g k + conv f (fun i => g (i+1)) k := by
  simp only [conv, ← Nat.choose_eq_fast_choose]
  have H := Finset.sum_antidiagonal_choose_succ_mul (R := ℕ) (fun a b => f a * g b) k
  simp only [Nat.cast_id] at H
  rw [H, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have he := (memAD p k).mp hp
  have hs : k.choose p.1 = k.choose p.2 := Nat.choose_symm_of_eq_add he.symm
  rw [hs]

lemma conv_add_left (f g h : ℕ → ℕ) (k : ℕ) : conv (fun i => f i + g i) h k = conv f h k + conv g h k := by
  simp [conv, mul_add, add_mul, Finset.sum_add_distrib]
lemma conv_add_right (f g h : ℕ → ℕ) (k : ℕ) : conv f (fun i => g i + h i) k = conv f g k + conv f h k := by
  simp [conv, mul_add, Finset.sum_add_distrib]
lemma conv_sum_right {ι : Type*} (s : Finset ι) (f : ℕ → ℕ) (g : ι → ℕ → ℕ) (k : ℕ) :
    conv f (fun j => ∑ i ∈ s, g i j) k = ∑ i ∈ s, conv f (g i) k := by
  simp only [conv, Finset.mul_sum]
  exact Finset.sum_comm

def blocks : (r : ℕ) → ℕ → (Fin r → ℤ) → (Fin r → ℤ) → ℕ
  | 0, k, _, _ => if k = 0 then 1 else 0
  | r+1, k, x, y => conv (fun j => pl j (x 0) (y 0)) (fun j => blocks r j (Fin.tail x) (Fin.tail y)) k

@[simp] lemma blocks_zero (r : ℕ) (x y : Fin r → ℤ) : blocks r 0 x y = if x = 0 ∧ y = 0 then 1 else 0 := by
  induction r with
  | zero => simp [blocks, Subsingleton.elim x 0, Subsingleton.elim y 0]
  | succ r ih =>
    rw [blocks, conv_zero, ih]
    have hh : x = 0 ∧ y = 0 ↔ (x 0 = 0 ∧ y 0 = 0) ∧ (Fin.tail x = 0 ∧ Fin.tail y = 0) := by
      constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
      · rintro ⟨⟨hx,hy⟩, ht, hu⟩
        exact ⟨funext (Fin.cases hx (congrFun ht)), funext (Fin.cases hy (congrFun hu))⟩
    simp only [pl_zero, hh]
    split_ifs <;> simp_all

@[simp] lemma step_self {n : ℕ} (i : Fin n) : unitStep i i = 1 := by simp [unitStep]
@[simp] lemma step_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : unitStep i j = 0 := Pi.single_eq_of_ne h _
@[simp] lemma tail_add {n : ℕ} (x y : Fin (n+1) → ℤ) : Fin.tail (x+y) = Fin.tail x + Fin.tail y := rfl
@[simp] lemma tail_sub {n : ℕ} (x y : Fin (n+1) → ℤ) : Fin.tail (x-y) = Fin.tail x - Fin.tail y := rfl
@[simp] lemma tail_step {n : ℕ} (i : Fin n) : Fin.tail (unitStep i.succ) = unitStep i := by
  funext j
  change unitStep i.succ j.succ = unitStep i j
  by_cases h : j = i
  · subst j; simp
  · simp [step_ne h, step_ne (show j.succ ≠ i.succ from fun he => h (Fin.succ_inj.mp he))]
@[simp] lemma tail_step_zero {n : ℕ} : Fin.tail (unitStep (0 : Fin (n+1))) = 0 := by
  funext j
  exact step_ne (Fin.succ_ne_zero j)

lemma blocks_succ (r k : ℕ) (x y : Fin r → ℤ) : blocks r (k+1) x y =
    ∑ i : Fin r, ((blocks r k (x-unitStep i) y + blocks r k (x+unitStep i) y) +
      (blocks r k x (y-unitStep i) + blocks r k x (y+unitStep i))) := by
  induction r generalizing k with
  | zero => simp [blocks]
  | succ r ih =>
    rw [blocks, conv_succ, Fin.sum_univ_succ]
    simp only [ih, conv_sum_right, blocks, pl_succ, conv_add_left, conv_add_right,
      Pi.sub_apply, Pi.add_apply, step_self, tail_sub, tail_add, tail_step_zero, tail_step,
      sub_zero, add_zero, step_ne (Fin.succ_ne_zero _).symm]

def left (x : Fin 8 → ℤ) (i : Fin 4) : ℤ := x (i.castAdd 4)
def right (x : Fin 8 → ℤ) (i : Fin 4) : ℤ := x (Fin.natAdd 4 i)
lemma cross (i j : Fin 4) : i.castAdd 4 ≠ Fin.natAdd 4 j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = 4 + j.val at he
  omega
@[simp] lemma left_l (i : Fin 4) : left (unitStep (i.castAdd 4)) = unitStep i := by
  funext j
  change unitStep (i.castAdd 4) (j.castAdd 4) = unitStep i j
  by_cases h : j = i
  · subst j; simp
  · rw [step_ne h, step_ne (show j.castAdd 4 ≠ i.castAdd 4 from fun he => h (Fin.ext (congrArg (fun p : Fin 8 => p.val) he)))]
@[simp] lemma right_r (i : Fin 4) : right (unitStep (Fin.natAdd 4 i)) = unitStep i := by
  funext j
  change unitStep (Fin.natAdd 4 i) (Fin.natAdd 4 j) = unitStep i j
  by_cases h : j = i
  · subst j; simp
  · have hn : Fin.natAdd 4 j ≠ Fin.natAdd 4 i := by
      intro he
      apply h
      apply Fin.ext
      have hh := congrArg Fin.val he
      change 4 + j.val = 4 + i.val at hh
      omega
    rw [step_ne h, step_ne hn]
@[simp] lemma left_r (i : Fin 4) : left (unitStep (Fin.natAdd 4 i)) = 0 := by
  funext j; exact step_ne (cross j i)
@[simp] lemma right_l (i : Fin 4) : right (unitStep (i.castAdd 4)) = 0 := by
  funext j; exact step_ne (cross i j).symm
@[simp] lemma left_add (x y : Fin 8 → ℤ) : left (x+y) = left x + left y := rfl
@[simp] lemma left_sub (x y : Fin 8 → ℤ) : left (x-y) = left x - left y := rfl
@[simp] lemma right_add (x y : Fin 8 → ℤ) : right (x+y) = right x + right y := rfl
@[simp] lemma right_sub (x y : Fin 8 → ℤ) : right (x-y) = right x - right y := rfl

lemma walk_count (k : ℕ) (x : Fin 8 → ℤ) : walks 8 k x = blocks 4 k (left x) (right x) := by
  classical
  induction k generalizing x with
  | zero =>
    have hh : x = 0 ↔ left x = 0 ∧ right x = 0 := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨hl,hr⟩
        funext i
        exact @Fin.addCases 4 4 (fun i : Fin 8 => x i = (0 : Fin 8 → ℤ) i) (congrFun hl) (congrFun hr) i
    simp [walks_zero, hh]
  | succ k ih =>
    rw [walks_succ, blocks_succ, Fin.sum_univ_add (a:=4) (b:=4)]
    simp only [ih, left_sub, left_add, right_sub, right_add, left_l, left_r, right_l, right_r,
      sub_zero, add_zero, Finset.sum_add_distrib]

noncomputable def walkProb (k : ℕ) (x : Fin 8 → ℤ) : ℝ := (walks 8 k x : ℝ) / (2 * (8 : ℕ) : ℝ)^k

lemma walk_eq (k : ℕ) (x : Fin 8 → ℤ) : walkProb k x = (blocks 4 k (left x) (right x) : ℝ) / 16^k := by
  rw [walkProb, walk_count]
  norm_num

noncomputable def bar (r k : ℕ) : ℝ := 4^k * (r:ℝ)^(k+r) / ((k+r).factorial : ℝ)

lemma coeff (a b : ℕ) : ((a+b).choose a : ℝ) / ((a+b).factorial : ℝ) =
    1 / ((a.factorial : ℝ) * (b.factorial : ℝ)) := by
  have hh := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at hh
  have he : ((a+b).choose a : ℝ) * (a.factorial:ℝ) * (b.factorial:ℝ) = ((a+b).factorial:ℝ) := by exact_mod_cast hh
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  simpa [mul_assoc] using he

lemma choose_sum_shift (r s k : ℕ) :
    (∑ p ∈ antidiagonal k, ((k+r+s).choose (p.1+r) : ℝ) * ((r:ℝ)^(p.1+r) * (s:ℝ)^(p.2+s))) ≤ ((r:ℝ)+s)^(k+r+s) := by
  let e : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun p => (p.1+r,p.2+s), by
    intro a b h
    exact Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
      (by have := congrArg Prod.snd h; dsimp at this; omega)⟩
  have he : (antidiagonal k).map e ⊆ antidiagonal (k+r+s) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    have hh := (memAD q k).mp hq
    apply (memAD _ _).mpr
    change (q.1+r)+(q.2+s)=k+r+s
    omega
  let F := fun p : ℕ × ℕ => ((k+r+s).choose p.1 : ℝ) * ((r:ℝ)^p.1 * (s:ℝ)^p.2)
  have hpow := (Commute.all (r:ℝ) (s:ℝ)).add_pow' (k+r+s)
  rw [hpow]
  simp only [nsmul_eq_mul]
  change (∑ p ∈ antidiagonal k, F (e p)) ≤ ∑ p ∈ antidiagonal (k+r+s), F p
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by dsimp [F]; positivity)

lemma conv_bound (r s : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i, (f i : ℝ) / (i.factorial : ℝ) ≤ bar r i)
    (hg : ∀ i, (g i : ℝ) / (i.factorial : ℝ) ≤ bar s i) (k : ℕ) :
    (conv f g k : ℝ) / (k.factorial : ℝ) ≤ bar (r+s) k := by
  simp only [conv, ← Nat.choose_eq_fast_choose, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
  calc
    _ = ∑ p ∈ antidiagonal k, ((f p.1:ℝ)/(p.1.factorial:ℝ)) * ((g p.2:ℝ)/(p.2.factorial:ℝ)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← (memAD p k).mp hp, div_mul_div_comm]
      calc
        _ = (((p.1+p.2).choose p.1 : ℝ) / ((p.1+p.2).factorial:ℝ)) * (↑(f p.1) * ↑(g p.2)) := by ring
        _ = _ := by rw [coeff]; ring
    _ ≤ ∑ p ∈ antidiagonal k, bar r p.1 * bar s p.2 := by
      exact Finset.sum_le_sum (fun p _ => mul_le_mul (hf _) (hg _) (by positivity) (by unfold bar; positivity))
    _ = (4^k / ((k+r+s).factorial:ℝ)) * ∑ p ∈ antidiagonal k, ((k+r+s).choose (p.1+r):ℝ) * ((r:ℝ)^(p.1+r) * (s:ℝ)^(p.2+s)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hp := (memAD p k).mp hp
      have he : k+r+s = (p.1+r)+(p.2+s) := by omega
      simp only [bar]
      rw [he, div_mul_div_comm, ← mul_mul_mul_comm, ← pow_add (4:ℝ), hp]
      have hc := coeff (p.1+r) (p.2+s)
      linear_combination (4:ℝ)^k * (r:ℝ)^(p.1+r) * (s:ℝ)^(p.2+s) * (-hc)
    _ ≤ _ := by
      unfold bar
      rw [show k+(r+s) = k+r+s by omega, Nat.cast_add]
      calc
        _ ≤ (4^k / ((k+r+s).factorial:ℝ)) * ((r:ℝ)+s)^(k+r+s) := by
          exact mul_le_mul_of_nonneg_left (choose_sum_shift r s k) (by positivity)
        _ = _ := by ring

lemma blocks_bound (r k : ℕ) (x y : Fin r → ℤ) : (blocks r k x y : ℝ) / (k.factorial : ℝ) ≤ bar r k := by
  induction r generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [blocks, bar]
    | succ k => simpa [blocks] using (show 0 ≤ bar 0 (k+1) by unfold bar; positivity)
  | succ r ih =>
    rw [blocks]
    calc
      _ ≤ bar (1+r) k := by
        refine conv_bound 1 r _ _ (fun j => ?_) (fun j => ih j _ _) k
        calc
          _ ≤ (4^j / ((j:ℝ)+1)) / (j.factorial:ℝ) := div_le_div_of_nonneg_right (pl_bound _ _ _) (by positivity)
          _ = _ := by simp [bar, Nat.factorial_succ, Nat.cast_mul, div_div]
      _ = _ := by rw [Nat.add_comm]

lemma probBound (x : Fin 8 → ℤ) (k : ℕ) : 0 ≤ walkProb k x ∧ walkProb k x ≤
    256 / (((k:ℝ)+1)*((k:ℝ)+2)*((k:ℝ)+3)*((k:ℝ)+4)) := by
  rw [walk_eq]
  constructor
  · positivity
  · have hb := (div_le_iff₀ (show (0:ℝ) < (k.factorial:ℝ) by positivity)).mp (blocks_bound 4 k (left x) (right x))
    refine (div_le_div_of_nonneg_right hb (by positivity)).trans_eq ?_
    have hF : ((k+4).factorial:ℝ) = ((k:ℝ)+1)*((k:ℝ)+2)*((k:ℝ)+3)*((k:ℝ)+4)*(k.factorial:ℝ) := by
      change ((Nat.succ (Nat.succ (Nat.succ (Nat.succ k)))).factorial : ℝ) = _
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      ring
    unfold bar
    norm_num only [Nat.cast_ofNat]
    rw [hF, pow_add (4:ℝ) k 4]
    norm_num
    rw [show (16:ℝ)^k = 4^k * 4^k by rw [← mul_pow]; norm_num]
    field_simp

noncomputable def tailB (k : ℕ) : ℝ := 256 / (3 * ((k:ℝ)+1)*((k:ℝ)+2)*((k:ℝ)+3))

lemma tailB_sub (k : ℕ) : tailB k - tailB (k+1) =
    256 / (((k:ℝ)+1)*((k:ℝ)+2)*((k:ℝ)+3)*((k:ℝ)+4)) := by
  unfold tailB
  push_cast
  have h₁ : (k:ℝ)+1 ≠ 0 := by positivity
  have h₂ : (k:ℝ)+2 ≠ 0 := by positivity
  have h₃ : (k:ℝ)+3 ≠ 0 := by positivity
  have h₄ : (k:ℝ)+4 ≠ 0 := by positivity
  ring_nf
  field_simp
  ring

lemma tail_partial (x : Fin 8 → ℤ) (N K : ℕ) : (∑ j ∈ Finset.range K, walkProb (j+N) x) ≤ tailB N - tailB (K+N) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, show K+1+N=K+N+1 by omega]
    have h := (probBound x (K+N)).2
    rw [← tailB_sub] at h
    linarith

lemma tail_sum (x : Fin 8 → ℤ) (N : ℕ) : (∑' j, walkProb (j+N) x) ≤ tailB N := by
  have hb : ∀ K, (∑ j ∈ Finset.range K, walkProb (j+N) x) ≤ tailB N := by
    intro K
    have h := tail_partial x N K
    have hp : 0 ≤ tailB (K+N) := by unfold tailB; positivity
    linarith
  have hs := summable_of_sum_range_le (fun j => (probBound x (j+N)).1) hb
  exact le_of_tendsto' hs.hasSum.tendsto_sum_nat hb

lemma sum_prob (x : Fin 8 → ℤ) : Summable (fun k => walkProb k x) := by
  apply summable_of_sum_range_le (fun j => (probBound x j).1) (c := tailB 0)
  intro K
  have h := tail_partial x 0 K
  simp only [add_zero] at h
  have hp : 0 ≤ tailB K := by unfold tailB; positivity
  linarith

def point (a : ℤ) : Fin 8 → ℤ := Pi.single 0 a
lemma point_sub (a b : ℤ) : point a - point b = point (a-b) := by
  funext i
  have hs (c : ℤ) (h : i ≠ 0) : point c i = 0 := Pi.single_eq_of_ne (M := fun _ : Fin 8 => ℤ) h c
  by_cases h : i=0
  · subst i; simp [point]
  · simp [Pi.sub_apply, hs, h]
lemma point_ne (a b : ℤ) (h : a ≠ b) : point a ≠ point b := by
  intro H
  apply h
  have he := congrFun H (0 : Fin 8)
  simpa [point] using he

lemma conv_range (f g : ℕ → ℕ) (k : ℕ) : conv f g k = ∑ j ∈ Finset.range (k+1), Nat.fast_choose k j * (f j * g (k-j)) := by
  unfold conv
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _

lemma blocks_one (k : ℕ) (x y : Fin 1 → ℤ) : blocks 1 k x y = pl k (x 0) (y 0) := by
  rw [blocks, conv_range, Finset.sum_eq_single k]
  · simp [blocks, ← Nat.choose_eq_fast_choose]
  · intro j hj hne
    have hlt := Finset.mem_range.mp hj
    have hn : k-j ≠ 0 := by omega
    simp [blocks, hn]
  · simp

def arr (N : ℕ) (f : ℕ → ℕ) : Array ℕ := ((List.range N).map f).toArray

def evalPl (x k : ℕ) : ℕ := if k % 2 = 0 ∧ x ≤ k then (Nat.fast_choose k ((k+x)/2))^2 else 0

def evconv (N : ℕ) (a b : Array ℕ) : Array ℕ :=
  arr N (fun k => (List.range (k/2 + 1)).foldl (fun acc j =>
    acc + Nat.fast_choose k (2*j) * (a[2*j]! * b[k-2*j]!)) 0)

def numArr (N x : ℕ) : Array ℕ :=
  let a := arr N (evalPl x)
  let b := arr N (evalPl 0)
  let c := evconv N b b
  let d := evconv N b c
  evconv N a d

def numGreen (N x : ℕ) : ℕ := (numArr N x).toList.foldl (fun acc v => 16 * acc + v) 0

@[simp] lemma arr_size (N : ℕ) (f : ℕ → ℕ) : (arr N f).size = N := by simp [arr]
lemma arr_get (N : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k < N) : (arr N f)[k]! = f k := by
  rw [getElem!_pos _ _ (by simpa)]
  simp [arr]

lemma evalPl_eq (x k : ℕ) (hx : x % 2 = 0) : evalPl x k = pl k x 0 := by
  unfold evalPl pl line
  simp only [add_zero, sub_zero]
  have hcast : ((k:ℤ) + (x:ℤ)) % 2 = 0 ↔ k % 2 = 0 := by omega
  simp only [hcast]
  by_cases hk : k % 2 = 0
  · have hnon : ¬ (((k:ℤ) + (x:ℤ))/2) < 0 := by omega
    have hto : (((k:ℤ) + (x:ℤ))/2).toNat = (k+x)/2 := by omega
    simp only [hk, true_and, if_true, ic, hnon, if_false, hto]
    by_cases h : x ≤ k
    · simp [h, pow_two]
    · have hz : Nat.fast_choose k ((k+x)/2) = 0 := by
        rw [← Nat.choose_eq_fast_choose]
        apply Nat.choose_eq_zero_of_lt
        omega
      simp [h, hz]
  · simp [hk]

lemma fold_sum (f : ℕ → ℕ) (N : ℕ) : (List.range N).foldl (fun a j => a + f j) 0 = ∑ j ∈ Finset.range N, f j := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]; simp [ih]

lemma even_sum (F : ℕ → ℕ) (k : ℕ) (hF : ∀ j, j%2 ≠ 0 → F j = 0) :
    (∑ j ∈ Finset.range (k/2+1), F (2*j)) = ∑ j ∈ Finset.range (k+1), F j := by
  let s := (Finset.range (k+1)).filter (fun j => j%2=0)
  have hs : ∑ j ∈ s, F j = ∑ j ∈ Finset.range (k+1), F j := by
    dsimp [s]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j % 2 = 0 <;> simp [h, hF]
  rw [← hs]
  apply Finset.sum_bij (fun j _ => 2*j)
  · intro j hj
    simp [s] at hj ⊢
    omega
  · intro j hj i hi eq
    omega
  · intro j hj
    simp [s] at hj
    refine ⟨j/2, Finset.mem_range.mpr (by omega), by omega⟩
  · intros; rfl

lemma evconv_get (N k : ℕ) (a b : Array ℕ) (f g : ℕ → ℕ) (hk : k<N)
    (ha : ∀ i, i<N → a[i]! = f i) (hb : ∀ i, i<N → b[i]! = g i)
    (hf : ∀ j, j%2 ≠ 0 → f j = 0) : (evconv N a b)[k]! = conv f g k := by
  rw [evconv, arr_get _ _ _ hk, fold_sum, conv_range,
    ← even_sum (fun j => Nat.fast_choose k j * (f j * g (k-j))) k (fun j h => by simp [hf j h])]
  apply Finset.sum_congr rfl
  intro j hj
  have hh := Finset.mem_range.mp hj
  rw [ha _ (by omega), hb _ (by omega)]

lemma arr_block (N x : ℕ) (hx : x%2=0) : numArr N x = arr N (fun k => blocks 4 k (left (point x)) (right (point x))) := by
  let b := arr N (evalPl 0)
  let two := evconv N b b
  let d := evconv N b two
  have he (a : ℕ) (ha : a%2=0) (j : ℕ) (hj : j < N) : (arr N (evalPl a))[j]! = pl j a 0 := by
    rw [arr_get _ _ _ hj, evalPl_eq _ _ ha]
  have ho (a : ℕ) (ha : a%2=0) (j : ℕ) (hj : j%2≠0) : pl j a 0 = 0 := by
    rw [← evalPl_eq _ _ ha]
    simp [evalPl, hj]
  have hb (j : ℕ) (hj : j<N) : b[j]! = blocks 1 j 0 0 := by
    rw [blocks_one]
    exact he 0 (by decide) j hj
  have hc (j : ℕ) (hj : j<N) : two[j]! = blocks 2 j 0 0 := by
    rw [blocks]
    exact evconv_get _ _ _ _ _ _ hj (he 0 (by decide)) hb (ho 0 (by decide))
  have hd (j : ℕ) (hj : j<N) : d[j]! = blocks 3 j 0 0 := by
    rw [blocks]
    exact evconv_get _ _ _ _ _ _ hj (he 0 (by decide)) hc (ho 0 (by decide))
  have hl : left (point x) 0 = x := by change point x 0 = _; simp [point]
  have hlt : Fin.tail (left (point x)) = 0 := by
    funext j
    change point x (j.succ.castAdd 4) = 0
    refine Pi.single_eq_of_ne (M := fun _ : Fin 8 => ℤ) ?_ _
    intro h
    have h' := congrArg Fin.val h
    change j.val + 1 = 0 at h'
    omega
  have hr : right (point x) = 0 := by
    funext j
    exact Pi.single_eq_of_ne (M := fun _ : Fin 8 => ℤ) (cross (0:Fin 4) j).symm _
  apply Array.ext
  · simp [numArr, evconv]
  · intro j hj hj'
    have hn : j < N := by simpa using hj'
    rw [← getElem!_pos (numArr N x) j hj,
      ← getElem!_pos (arr N (fun k => blocks 4 k (left (point x)) (right (point x)))) j hj',
      arr_get _ _ _ hn, hr, blocks, hl, hlt]
    exact evconv_get N j (arr N (evalPl x)) d _ _ hn (he x hx) hd (ho x hx)

lemma fold_horner (f : ℕ → ℕ) (N : ℕ) : ((List.range N).map f).foldl (fun a v => 16*a+v) 0 =
    ∑ i ∈ Finset.range N, 16^(N-1-i) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, ih, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    rw [show N-i=N-1-i+1 by omega, pow_succ]
    ring

lemma partial_eq (N x : ℕ) (hx : x%2=0) : (∑ k ∈ Finset.range N, walkProb k (point x)) = (numGreen N x : ℝ) / 16^(N-1) := by
  have hf : numGreen N x = ∑ i ∈ Finset.range N, 16^(N-1-i) * blocks 4 i (left (point x)) (right (point x)) := by
    rw [numGreen, arr_block N x hx]
    exact fold_horner _ _
  simp only [walk_eq, hf, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk := Finset.mem_range.mp hk
  have he : N - 1 = N-1-k+k := by omega
  have he' : (16:ℝ)^(N-1) = 16^(N-1-k)*16^k := by nth_rw 1 [he]; rw [pow_add]
  rw [he']
  field_simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
lemma cert : 64 * (3*201*202*203 * numGreen 200 4 + 256 * 16^199) < 3*201*202*203 * numGreen 200 2 := by
  decide

lemma cert_pos : 0 < numGreen 5 4 := by decide

lemma scaleCert (B P V W : ℝ) (hp : 0 < P) (hb : 0 < B) (h : 64*(B*V+256*P)<B*W) :
    64*(V/P+256/B)<W/P := by
  apply (mul_lt_mul_iff_of_pos_right (mul_pos hp hb)).mp
  have hL : 64*(V/P+256/B)*(P*B) = 64*(B*V+256*P) := by field_simp
  have hR : W/P * (P*B) = B*W := by field_simp
  rw [hL,hR]
  exact h

lemma low (x : Fin 8 → ℤ) (N : ℕ) : (∑ k ∈ Finset.range N, walkProb k x) ≤ G 8 x :=
  (sum_prob x).sum_le_tsum _ (fun k _ => (probBound x k).1)

lemma up (x : Fin 8 → ℤ) (N : ℕ) : G 8 x ≤ (∑ k ∈ Finset.range N, walkProb k x) + tailB N := by
  change (∑' k, walkProb k x) ≤ _
  rw [← (sum_prob x).sum_add_tsum_nat_add N]
  exact add_le_add_right (tail_sum x N) _

lemma gap : 64 * G 8 (point 4) < G 8 (point 2) := by
  have c : (64:ℝ) * (3*201*202*203 * (numGreen 200 4:ℝ) + 256*16^199) < 3*201*202*203 * (numGreen 200 2:ℝ) := by exact_mod_cast cert
  have h := scaleCert _ _ _ _ (by positivity) (by positivity) c
  have hB : tailB 200 = 256 / (3*201*202*203:ℝ) := by norm_num [tailB]
  rw [← hB] at h
  have h₄ := up (point ((4:ℕ):ℤ)) 200
  have h₂ := low (point ((2:ℕ):ℤ)) 200
  rw [partial_eq 200 4 (by decide)] at h₄
  rw [partial_eq 200 2 (by decide)] at h₂
  exact (mul_le_mul_of_nonneg_left h₄ (by norm_num)).trans_lt (h.trans_le h₂)

lemma positive : 0 < G 8 (point 4) := by
  have h := low (point ((4:ℕ):ℤ)) 5
  rw [partial_eq 5 4 (by decide)] at h
  have hp : 0 < (numGreen 5 4 : ℝ) := by exact_mod_cast cert_pos
  exact (div_pos hp (by positivity)).trans_le h

lemma rpow_bad (g₂ g₄ : ℝ) (hp : 0 < g₄) (h : 64*g₄ < g₂) :
    g₂ ^ (-(1/6):ℝ) + g₂ ^ (-(1/6):ℝ) < g₄ ^ (-(1/6):ℝ) := by
  have hpos : 0 < 64*g₄ := by positivity
  have hh := Real.rpow_lt_rpow_of_neg hpos h (show (-(1/6):ℝ) < 0 by norm_num)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 64) hp.le] at hh
  have h₂ : (64:ℝ) ^ (-(1/6):ℝ) = 1/2 := by
    have h64 : (64:ℝ) = (2:ℝ) ^ ((6:ℕ):ℝ) := by
      calc
        _ = (2:ℝ) ^ (6:ℕ) := by norm_num
        _ = _ := (Real.rpow_natCast (2:ℝ) 6).symm
    calc
      _ = ((2:ℝ) ^ ((6:ℕ):ℝ)) ^ (-(1/6):ℝ) := congrArg (fun x : ℝ => x ^ (-(1/6):ℝ)) h64
      _ = (2:ℝ)^(((6:ℕ):ℝ)* -(1/6)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = _ := by rw [show (((6:ℕ):ℝ)* -(1/6)) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  rw [h₂] at hh
  linarith

end GreenAux
open GreenAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456293.main) := by
  intro h
  have ht := (h 8 (by decide)).2.2 (point 4) (point 2) (point 0)
  simp only [d, if_neg (point_ne 4 0 (by decide)), if_neg (point_ne 4 2 (by decide)),
    if_neg (point_ne 2 0 (by decide)), point_sub] at ht
  have hb := rpow_bad _ _ positive gap
  norm_num at ht hb
  exact (not_lt_of_ge ht) hb