import OMAStatements.S_mo_394169

open OMA.S_mo_394169

namespace TMComparison

abbrev State := ℤ × ℤ × ℤ × ℤ

def zeroState : State := (0, 0, 0, 0)
def oneState : State := (0, 0, 0, 1)

def step (b : ℕ) (s : State) : State :=
  (s.1 + (if b = 1 then 1 else -1), s.2.1 + s.1, s.2.2.1 + s.2.1, s.2.2.2 + s.2.2.1)

def run (a : ℕ → ℕ) (s : State) : ℕ → State
  | 0 => s
  | n + 1 => step (a n) (run a s n)

def cost (a : ℕ → ℕ) (s : State) : ℕ → ℤ
  | 0 => 0
  | n + 1 => cost a s n + |(run a s n).2.2.2|

def tm (n : ℕ) : ℕ := if (Nat.digits 2 n).sum % 2 = 0 then 1 else 0

def anti (n : ℕ) : ℕ := 1 - tm n

def alt (n : ℕ) : ℕ :=
  if n < 12 then (if n = 0 ∨ n = 2 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 10 then 1 else 0)
  else if n < 44 then anti ((n - 12) % 8)
  else anti ((n - 44) % 16)

lemma tm_eq : tm = T := by
  funext n
  simp [tm, T, Nat.even_iff]

lemma tm_le (n : ℕ) : tm n ≤ 1 := by
  unfold tm
  split <;> omega

lemma alt_le (n : ℕ) : alt n ≤ 1 := by
  unfold alt
  split
  · split <;> omega
  · split <;> unfold anti <;> omega

set_option maxRecDepth 4096 in
lemma alt_init : run alt zeroState 44 = oneState := by decide

set_option maxRecDepth 4096 in
lemma alt_init_cost : cost alt zeroState 44 ≤ 10000 := by decide

lemma alt_cycle : run anti oneState 16 = oneState ∧ cost anti oneState 16 = 56 := by decide

lemma tm_cycle : run tm zeroState 16 = zeroState ∧ cost tm zeroState 16 = 64 := by decide

lemma anti_cycle : run anti zeroState 16 = zeroState ∧ cost anti zeroState 16 = 64 := by decide

lemma segment (a b : ℕ → ℕ) (s t : State) (m l : ℕ)
    (hstart : run a s m = t) (h : ∀ i < l, a (m + i) = b i) :
    run a s (m + l) = run b t l ∧ cost a s (m + l) = cost a s m + cost b t l := by
  induction l with
  | zero => simp [run, cost, hstart]
  | succ l ih =>
    obtain ⟨he, hc⟩ := ih (fun i hi => h i (by omega))
    change step (a (m + l)) (run a s (m + l)) = step (b l) (run b t l) ∧
      cost a s (m + l) + |(run a s (m + l)).2.2.2| =
        cost a s m + (cost b t l + |(run b t l).2.2.2|)
    rw [he, hc, h l (by omega), add_assoc]
    exact ⟨rfl, rfl⟩

lemma digit_step (n d : ℕ) (hd : d < 2) :
    (Nat.digits 2 (d + 2 * n)).sum = d + (Nat.digits 2 n).sum := by
  by_cases hz : d + 2 * n = 0
  · have hn : n = 0 := by omega
    have hd0 : d = 0 := by omega
    subst n
    subst d
    decide
  · rw [Nat.digits_add 2 (by decide) d n hd (by omega)]
    rfl

lemma digit_block (k m i : ℕ) (hi : i < 2 ^ k) :
    (Nat.digits 2 (2 ^ k * m + i)).sum = (Nat.digits 2 m).sum + (Nat.digits 2 i).sum := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp
  | succ k ih =>
    have hir : i % 2 < 2 := by omega
    have hid : i / 2 < 2 ^ k := by rw [pow_succ] at hi; omega
    have hi' : i = i % 2 + 2 * (i / 2) := by omega
    have hs : 2 ^ (k + 1) * m + i = i % 2 + 2 * (2 ^ k * m + i / 2) := by
      rw [pow_succ]
      calc
        _ = 2 ^ k * 2 * m + (i % 2 + 2 * (i / 2)) := congrArg (fun j => 2 ^ k * 2 * m + j) hi'
        _ = _ := by ring
    have hd : (Nat.digits 2 i).sum = i % 2 + (Nat.digits 2 (i / 2)).sum :=
      (congrArg (fun j => (Nat.digits 2 j).sum) hi').trans (digit_step _ _ hir)
    rw [hs, digit_step _ _ hir, ih _ hid, hd]
    omega

lemma tm_block (m i : ℕ) (hi : i < 16) :
    tm (16 * m + i) = if tm m = 1 then tm i else anti i := by
  unfold anti tm
  rw [show (Nat.digits 2 (16 * m + i)).sum = (Nat.digits 2 m).sum + (Nat.digits 2 i).sum from
    digit_block 4 m i hi]
  let p := (Nat.digits 2 m).sum
  let q := (Nat.digits 2 i).sum
  change (if (p + q) % 2 = 0 then 1 else 0) =
    (if (if p % 2 = 0 then 1 else 0) = (1 : ℕ) then
      (if q % 2 = 0 then 1 else 0) else 1 - (if q % 2 = 0 then 1 else 0))
  by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
  · have hh : (p + q) % 2 = 0 := by omega
    simp [hp, hq, hh]
  · have hh : (p + q) % 2 ≠ 0 := by omega
    simp [hp, hq, hh]
  · have hh : (p + q) % 2 ≠ 0 := by omega
    simp [hp, hq, hh]
  · have hh : (p + q) % 2 = 0 := by omega
    simp [hp, hq, hh]

lemma tm_blocks (m : ℕ) :
    run tm zeroState (16 * m) = zeroState ∧ cost tm zeroState (16 * m) = 64 * (m : ℤ) := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    let b := if tm m = 1 then tm else anti
    have hbits (i : ℕ) (hi : i < 16) : tm (16 * m + i) = b i := by
      rw [tm_block m i hi]
      unfold b
      split <;> rfl
    have hb : run b zeroState 16 = zeroState ∧ cost b zeroState 16 = 64 := by
      unfold b
      split
      · exact tm_cycle
      · exact anti_cycle
    obtain ⟨he, hc⟩ := segment tm b zeroState zeroState (16 * m) 16 ih.1 hbits
    rw [Nat.mul_succ, he, hb.1, hc, ih.2, hb.2]
    constructor
    · rfl
    · push_cast
      ring

lemma alt_blocks (m : ℕ) :
    run alt zeroState (44 + 16 * m) = oneState ∧
      cost alt zeroState (44 + 16 * m) = cost alt zeroState 44 + 56 * (m : ℤ) := by
  induction m with
  | zero => simpa using alt_init
  | succ m ih =>
    have hbits (i : ℕ) (hi : i < 16) : alt (44 + 16 * m + i) = anti i := by
      unfold alt
      rw [if_neg (by omega), if_neg (by omega)]
      congr 1
      omega
    obtain ⟨he, hc⟩ := segment alt anti zeroState oneState (44 + 16 * m) 16 ih.1 hbits
    rw [Nat.mul_succ, ← Nat.add_assoc, he, alt_cycle.1, hc, ih.2, alt_cycle.2]
    constructor
    · rfl
    · push_cast
      ring

lemma adv_step (a : ℕ → ℕ) (k n : ℕ) :
    adv a (k + 1) (n + 1) = adv a (k + 1) n + adv a k n := by
  simp only [adv, Finset.sum_range_succ]

lemma run_adv (a : ℕ → ℕ) (ha : ∀ n, a n ≤ 1) (n : ℕ) :
    run a zeroState n = (adv a 1 n, adv a 2 n, adv a 3 n, adv a 4 n) := by
  induction n with
  | zero => simp [run, zeroState, adv]
  | succ n ih =>
    have hb : adv a 0 n = (if a n = 1 then 1 else -1) := by
      have hn := ha n
      have h : a n = 0 ∨ a n = 1 := by omega
      rcases h with h | h <;> simp [adv, h]
    rw [run, ih, adv_step a 0 n, adv_step a 1 n, adv_step a 2 n, adv_step a 3 n, hb]
    rfl

lemma cost_sum (a : ℕ → ℕ) (ha : ∀ n, a n ≤ 1) (n : ℕ) :
    cost a zeroState n = (Finset.range n).sum (fun i => |adv a 4 i|) := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [cost, ih, run_adv a ha, Finset.sum_range_succ]

lemma cost_mono (a : ℕ → ℕ) : Monotone (cost a zeroState) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cost]
  exact le_add_of_nonneg_right (abs_nonneg _)

end TMComparison

open TMComparison

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394169.main) := by
  intro h
  have hne : alt ≠ T := by
    rw [← tm_eq]
    intro he
    exact (show alt 2 ≠ tm 2 by decide) (congrFun he 2)
  have h' := h alt alt_le (by decide) hne
  rw [← tm_eq] at h'
  obtain ⟨N, _, hN⟩ := h'.1 4 (by decide)
  let m := N + 10000
  let n := 43 + 16 * m
  have hn : N < n := by dsimp [n, m]; omega
  have hn' : n + 1 = 44 + 16 * m := by dsimp [n]; omega
  have hcmp : cost tm zeroState (n + 1) ≤ cost alt zeroState (n + 1) := by
    rw [cost_sum tm tm_le, cost_sum alt alt_le]
    exact hN n hn
  rw [hn', (alt_blocks m).2] at hcmp
  have hl := cost_mono tm (show 16 * m ≤ 44 + 16 * m by omega)
  rw [(tm_blocks m).2] at hl
  have hm : (10000 : ℤ) ≤ (m : ℤ) := by
    exact_mod_cast (show 10000 ≤ m by dsimp [m]; omega)
  have hinit := alt_init_cost
  omega
