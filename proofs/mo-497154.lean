import OMAStatements.S_mo_497154
import Mathlib

namespace W207P497

open Finset

noncomputable def I (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

noncomputable def X (p n : ℕ) : ℝ := I p n - 2 * I (p ^ 2) n

noncomputable def S (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, X p n

noncomputable def a (p : ℕ) : ℝ := 1 / (p : ℝ) - 2 / (p : ℝ) ^ 2

noncomputable def mu (P : Finset ℕ) : ℝ := ∑ p ∈ P, a p

noncomputable def L (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

def Pset (y : ℕ) : Finset ℕ := (range (y + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)

lemma sumI (d x : ℕ) : ∑ n ∈ Ioc 0 x, I d n = ((x / d : ℕ) : ℝ) := by
  unfold I
  rw [Finset.sum_boole, ← Nat.Ioc_filter_dvd_card_eq_div]

lemma c_le (d x : ℕ) : ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / d := Nat.cast_div_le

lemma c_ge (d x : ℕ) (hd : 0 < d) : (x : ℝ) / d - 1 ≤ ((x / d : ℕ) : ℝ) := by
  have h := Nat.lt_mul_div_succ x hd
  have h' : (x : ℝ) ≤ (d : ℝ) * (((x / d : ℕ) : ℝ) + 1) := by exact_mod_cast h.le
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_sub_one hd'.ne', div_le_iff₀ hd']
  linarith

lemma I_mul {a b : ℕ} (h : Nat.Coprime a b) (n : ℕ) : I a n * I b n = I (a * b) n := by
  unfold I
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n
  · rw [if_pos ha, if_pos hb, if_pos (h.mul_dvd_of_dvd_of_dvd ha hb)]; norm_num
  · rw [if_pos ha, if_neg hb, if_neg (fun h' => hb (dvd_of_mul_left_dvd h'))]; norm_num
  · rw [if_neg ha, if_neg (fun h' => ha (dvd_of_mul_right_dvd h'))]; norm_num
  · rw [if_neg ha, if_neg (fun h' => ha (dvd_of_mul_right_dvd h'))]; norm_num

lemma X_sq {p : ℕ} (n : ℕ) : X p n * X p n = I p n := by
  unfold X I
  by_cases h2 : p ^ 2 ∣ n
  · have h1 : p ∣ n := dvd_trans (dvd_pow_self p two_ne_zero) h2
    rw [if_pos h1, if_pos h2]; norm_num
  · rw [if_neg h2]; split_ifs <;> norm_num

lemma X_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (n : ℕ) :
    X p n * X q n = I (p * q) n - 2 * I (p ^ 2 * q) n - 2 * I (p * q ^ 2) n
      + 4 * I (p ^ 2 * q ^ 2) n := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  have e1 := I_mul hc n
  have e2 := I_mul (Nat.Coprime.pow_left 2 hc) n
  have e3 := I_mul (Nat.Coprime.pow_right 2 hc) n
  have e4 := I_mul (Nat.Coprime.pow 2 2 hc) n
  unfold X
  rw [← e1, ← e2, ← e3, ← e4]; ring

lemma a_ge {p : ℕ} (hp : 3 ≤ p) : 1 / (3 * (p : ℝ)) ≤ a p := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : a p - 1 / (3 * (p : ℝ)) = (2 * (p : ℝ) - 6) / (3 * (p : ℝ) ^ 2) := by
    unfold a; field_simp; ring
  have : 0 ≤ a p - 1 / (3 * (p : ℝ)) := by
    rw [key]; exact div_nonneg (by linarith) (by positivity)
  linarith

lemma sumX_ge {p : ℕ} (hp : p.Prime) (x : ℕ) : (x : ℝ) * a p - 1 ≤ ∑ n ∈ Ioc 0 x, X p n := by
  unfold X
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sumI, sumI]
  have h1 := c_ge p x hp.pos
  have h2 := c_le (p ^ 2) x
  unfold a
  push_cast at h2 ⊢
  have : (x : ℝ) * (1 / p - 2 / p ^ 2) = x / p - 2 * (x / p ^ 2) := by ring
  rw [this]; linarith

lemma sumXX_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x : ℕ) :
    ∑ n ∈ Ioc 0 x, X p n * X q n ≤ (if p = q then (x : ℝ) / p else 0) + x * a p * a q + 4 := by
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    simp_rw [X_sq]
    rw [sumI]
    have := c_le p x
    have : 0 ≤ (x : ℝ) * a p * a p := by
      rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)
    linarith
  · rw [if_neg hpq]
    simp_rw [X_mul hp hq hpq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, sumI, sumI, sumI, sumI]
    have h1 := c_le (p * q) x
    have h2 := c_ge (p ^ 2 * q) x (Nat.mul_pos (pow_pos hp.pos 2) hq.pos)
    have h3 := c_ge (p * q ^ 2) x (Nat.mul_pos hp.pos (pow_pos hq.pos 2))
    have h4 := c_le (p ^ 2 * q ^ 2) x
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    push_cast at h1 h2 h3 h4
    have e : (x : ℝ) * a p * a q = x / (p * q) - 2 * (x / (p ^ 2 * q)) - 2 * (x / (p * q ^ 2))
        + 4 * (x / (p ^ 2 * q ^ 2)) := by
      unfold a; field_simp; ring
    rw [e]; linarith

lemma second (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) (x : ℕ) :
    ∑ n ∈ Ioc 0 x, (S P n - mu P) ^ 2 ≤ x * L P + 4 * (P.card : ℝ) ^ 2 + 2 * mu P * P.card := by
  have hmu : 0 ≤ mu P := by
    unfold mu
    refine Finset.sum_nonneg (fun p hp => le_trans ?_ (a_ge (hP p hp).2))
    positivity
  have hS2 : ∑ n ∈ Ioc 0 x, S P n ^ 2 ≤ x * L P + x * mu P ^ 2 + 4 * (P.card : ℝ) ^ 2 := by
    have : ∀ n, S P n ^ 2 = ∑ p ∈ P, ∑ q ∈ P, X p n * X q n := by
      intro n; unfold S; rw [sq, Finset.sum_mul_sum]
    simp_rw [this]
    rw [Finset.sum_comm]
    have hD : ∀ p ∈ P, (∑ q ∈ P, (if p = q then (x : ℝ) / p else 0)) = x / p := fun p hp => by
      rw [Finset.sum_ite_eq, if_pos hp]
    calc ∑ p ∈ P, ∑ n ∈ Ioc 0 x, ∑ q ∈ P, X p n * X q n
        = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Ioc 0 x, X p n * X q n := by
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((if p = q then (x : ℝ) / p else 0) + x * a p * a q + 4) := by
          refine Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun q hq =>
            sumXX_le (hP p hp).1 (hP q hq).1 x))
      _ = ∑ p ∈ P, ∑ q ∈ P, (if p = q then (x : ℝ) / p else 0)
            + ∑ p ∈ P, ∑ q ∈ P, (x : ℝ) * a p * a q + ∑ p ∈ P, ∑ q ∈ P, (4 : ℝ) := by
          simp only [Finset.sum_add_distrib]
      _ = x * L P + x * mu P ^ 2 + 4 * (P.card : ℝ) ^ 2 := by
          rw [Finset.sum_congr rfl hD]
          unfold L mu
          rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
          simp only [Finset.sum_const, nsmul_eq_mul]
          congr 1
          · congr 1
            · exact Finset.sum_congr rfl (fun p _ => by ring)
            · refine Finset.sum_congr rfl (fun p _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun q _ => by ring)
          · ring
  have hS1 : (x : ℝ) * mu P - P.card ≤ ∑ n ∈ Ioc 0 x, S P n := by
    unfold S
    rw [Finset.sum_comm]
    calc (x : ℝ) * mu P - P.card = ∑ p ∈ P, ((x : ℝ) * a p - 1) := by
          unfold mu; rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp
      _ ≤ _ := Finset.sum_le_sum (fun p hp => sumX_ge (hP p hp).1 x)
  have hexp : ∑ n ∈ Ioc 0 x, (S P n - mu P) ^ 2
      = ∑ n ∈ Ioc 0 x, S P n ^ 2 - 2 * mu P * ∑ n ∈ Ioc 0 x, S P n + x * mu P ^ 2 := by
    have : ∀ n, (S P n - mu P) ^ 2 = S P n ^ 2 - 2 * mu P * S P n + mu P ^ 2 := fun n => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
  rw [hexp]
  have := mul_nonneg hmu (sub_nonneg.2 hS1)
  nlinarith

lemma badS_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) (x : ℕ) (hmu1 : 1 ≤ mu P) :
    (((Ioc 0 x).filter (fun n => S P n ≤ 1)).card : ℝ) * (mu P - 1) ^ 2
      ≤ x * L P + 4 * (P.card : ℝ) ^ 2 + 2 * mu P * P.card := by
  refine le_trans ?_ (second P hP x)
  calc (((Ioc 0 x).filter (fun n => S P n ≤ 1)).card : ℝ) * (mu P - 1) ^ 2
      = ∑ n ∈ (Ioc 0 x).filter (fun n => S P n ≤ 1), (mu P - 1) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ (Ioc 0 x).filter (fun n => S P n ≤ 1), (S P n - mu P) ^ 2 :=
        Finset.sum_le_sum (fun n hn => by
          have h0 := (Finset.mem_filter.1 hn).2
          have h1 : 0 ≤ mu P - 1 := by linarith
          have h2 : mu P - 1 ≤ mu P - S P n := by linarith
          nlinarith [mul_le_mul h2 h2 h1 (by linarith)])
    _ ≤ ∑ n ∈ Ioc 0 x, (S P n - mu P) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)

lemma X_eq {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    X p n = (if n.factorization p = 1 then 1 else 0) - (if 2 ≤ n.factorization p then 1 else 0) := by
  unfold X I
  have h1 : p ∣ n ↔ 1 ≤ n.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hn, pow_one]
  have h2 : p ^ 2 ∣ n ↔ 2 ≤ n.factorization p := hp.pow_dvd_iff_le_factorization hn
  simp only [h1, h2]
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma S_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) {n : ℕ} (hn : n ≠ 0) :
    S P n = ((P.filter (fun p => n.factorization p = 1)).card : ℝ)
      - ((P.filter (fun p => 2 ≤ n.factorization p)).card : ℝ) := by
  unfold S
  rw [Finset.sum_congr rfl (fun p hp => X_eq (hP p hp).1 hn), Finset.sum_sub_distrib,
    Finset.sum_boole, Finset.sum_boole]

lemma good (y n : ℕ) (hn : n ≠ 0) (hL : ∀ p, p.Prime → p ^ 2 ∣ n → p ≤ y)
    (hS : 1 < S (Pset y) n) :
    (OMA.S_mo_497154.pp n).primeFactors.card < (OMA.S_mo_497154.sqf n).primeFactors.card := by
  have hP : ∀ p ∈ Pset y, p.Prime ∧ 3 ≤ p := fun p hp => (Finset.mem_filter.1 hp).2
  have h1 : (OMA.S_mo_497154.pp n).primeFactors
      ⊆ n.primeFactors.filter (fun p => 2 ≤ n.factorization p) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hdvd, _⟩ := hp
    unfold OMA.S_mo_497154.pp at hdvd
    obtain ⟨q, hq, hpq⟩ := (hpp.prime.dvd_finsetProd_iff _).1 hdvd
    have hqp : q.Prime := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1)
    have := (Nat.prime_dvd_prime_iff_eq hpp hqp).1 (hpp.dvd_of_dvd_pow hpq)
    rw [this]; exact hq
  have h2 : n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
      ⊆ insert 2 ((Pset y).filter (fun p => 2 ≤ n.factorization p)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hd : p ^ 2 ∣ n := (hpp.pow_dvd_iff_le_factorization hn).2 hp.2
    have hy := hL p hpp hd
    by_cases h2 : p = 2
    · rw [h2]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have := hpp.two_le
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpp, by omega⟩, hp.2⟩
  have h3 : (Pset y).filter (fun p => n.factorization p = 1)
      ⊆ (OMA.S_mo_497154.sqf n).primeFactors := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpp : p.Prime := (hP p hp.1).1
    have hpn : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, ?_⟩
    · unfold OMA.S_mo_497154.sqf
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, hpn, hn⟩, hp.2⟩)
    · unfold OMA.S_mo_497154.sqf
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).ne_zero
  have hSe := S_eq (Pset y) hP hn
  rw [hSe] at hS
  have hGB : ((Pset y).filter (fun p => 2 ≤ n.factorization p)).card + 1
      < ((Pset y).filter (fun p => n.factorization p = 1)).card := by
    have : (((Pset y).filter (fun p => 2 ≤ n.factorization p)).card : ℝ) + 1
        < (((Pset y).filter (fun p => n.factorization p = 1)).card : ℝ) := by linarith
    exact_mod_cast this
  calc (OMA.S_mo_497154.pp n).primeFactors.card
      ≤ (insert 2 ((Pset y).filter (fun p => 2 ≤ n.factorization p))).card :=
        Finset.card_le_card (h1.trans h2)
    _ ≤ ((Pset y).filter (fun p => 2 ≤ n.factorization p)).card + 1 := Finset.card_insert_le _ _
    _ < _ := hGB
    _ ≤ _ := Finset.card_le_card h3

lemma tail (y : ℕ) (hy : 1 ≤ y) (k : ℕ) :
    ∑ m ∈ Ioc y (y + k), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (y : ℝ) - 1 / ((y + k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega)]
    have ht : (1 : ℝ) ≤ ((y + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ y + k)
    set t : ℝ := ((y + k : ℕ) : ℝ) with htdef
    have e : (((y + k + 1 : ℕ)) : ℝ) = t + 1 := by rw [htdef]; push_cast; ring
    rw [e]
    have key : 1 / (t + 1) ^ 2 ≤ 1 / t - 1 / (t + 1) := by
      have e2 : 1 / t - 1 / (t + 1) = 1 / (t * (t + 1)) := by
        field_simp; ring
      rw [e2]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

lemma tail' (y : ℕ) (hy : 1 ≤ y) (x : ℕ) :
    ∑ m ∈ Ioc y x, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (y : ℝ) := by
  by_cases hxy : x ≤ y
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, x = y + k := ⟨x - y, by omega⟩
    have := tail y hy k
    have : 0 ≤ 1 / ((y + k : ℕ) : ℝ) := by positivity
    linarith

lemma count_bound (y x : ℕ) (hy : 1 ≤ y) :
    (x : ℝ) - 1 ≤ (OMA.S_mo_497154.cnt x : ℝ)
      + (((Ioc 0 x).filter (fun n => S (Pset y) n ≤ 1)).card : ℝ) + x * (1 / (y : ℝ)) := by
  have e := Finset.card_filter_add_card_filter_not (s := Finset.Icc 2 x)
    (fun n => (OMA.S_mo_497154.pp n).primeFactors.card < (OMA.S_mo_497154.sqf n).primeFactors.card)
  have hsub : (Finset.Icc 2 x).filter (fun n => ¬ ((OMA.S_mo_497154.pp n).primeFactors.card
        < (OMA.S_mo_497154.sqf n).primeFactors.card))
      ⊆ ((Ioc 0 x).filter (fun n => S (Pset y) n ≤ 1))
        ∪ (Ioc y x).biUnion (fun m => (Ioc 0 x).filter (fun n => m ^ 2 ∣ n)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn2, hnx⟩, hbad⟩ := hn
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    obtain ⟨hA, hB⟩ := hnot
    apply hbad
    apply good y n (by omega)
    · intro p hp hd
      by_contra hpy
      apply hB
      rw [Finset.mem_biUnion]
      have hpn : p ≤ n := le_trans (Nat.le_self_pow two_ne_zero p) (Nat.le_of_dvd (by omega) hd)
      refine ⟨p, Finset.mem_Ioc.2 ⟨by omega, by omega⟩, ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hnx⟩, hd⟩
    · by_contra hS
      apply hA
      exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hnx⟩, by linarith⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le ((Ioc 0 x).filter (fun n => S (Pset y) n ≤ 1))
    ((Ioc y x).biUnion (fun m => (Ioc 0 x).filter (fun n => m ^ 2 ∣ n)))
  have hc3 := Finset.card_biUnion_le (s := Ioc y x)
    (t := fun m => (Ioc 0 x).filter (fun n => m ^ 2 ∣ n))
  have hc4 : ∀ m ∈ Ioc y x, (((Ioc 0 x).filter (fun n => m ^ 2 ∣ n)).card : ℝ)
      ≤ (x : ℝ) * (1 / (m : ℝ) ^ 2) := by
    intro m _
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    have := c_le (m ^ 2) x
    push_cast at this
    rw [mul_one_div]; exact this
  have hsum : (((Ioc y x).biUnion (fun m => (Ioc 0 x).filter (fun n => m ^ 2 ∣ n))).card : ℝ) ≤ x * (1 / (y : ℝ)) := by
    calc _ ≤ ((∑ m ∈ Ioc y x, ((Ioc 0 x).filter (fun n => m ^ 2 ∣ n)).card : ℕ) : ℝ) := by exact_mod_cast hc3
      _ = ∑ m ∈ Ioc y x, ((((Ioc 0 x).filter (fun n => m ^ 2 ∣ n)).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∑ m ∈ Ioc y x, (x : ℝ) * (1 / (m : ℝ) ^ 2) := Finset.sum_le_sum hc4
      _ = (x : ℝ) * ∑ m ∈ Ioc y x, (1 / (m : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ x * (1 / (y : ℝ)) := mul_le_mul_of_nonneg_left (tail' y hy x) (Nat.cast_nonneg _)
  have hIcc : (x : ℝ) - 1 ≤ ((Finset.Icc 2 x).card : ℝ) := by
    rw [Nat.card_Icc]
    have : x ≤ (x + 1 - 2) + 1 := by omega
    have : (x : ℝ) ≤ ((x + 1 - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hcnt : OMA.S_mo_497154.cnt x = ((Finset.Icc 2 x).filter (fun n =>
      (OMA.S_mo_497154.pp n).primeFactors.card < (OMA.S_mo_497154.sqf n).primeFactors.card)).card := rfl
  rw [hcnt]
  have e' : (((Finset.Icc 2 x).filter (fun n =>
      (OMA.S_mo_497154.pp n).primeFactors.card < (OMA.S_mo_497154.sqf n).primeFactors.card)).card : ℝ)
      + (((Finset.Icc 2 x).filter (fun n => ¬ ((OMA.S_mo_497154.pp n).primeFactors.card
        < (OMA.S_mo_497154.sqf n).primeFactors.card))).card : ℝ) = ((Finset.Icc 2 x).card : ℝ) := by
    exact_mod_cast e
  have hc12 : (((Finset.Icc 2 x).filter (fun n => ¬ ((OMA.S_mo_497154.pp n).primeFactors.card
        < (OMA.S_mo_497154.sqf n).primeFactors.card))).card : ℝ)
      ≤ (((Ioc 0 x).filter (fun n => S (Pset y) n ≤ 1)).card : ℝ)
        + (((Ioc y x).biUnion (fun m => (Ioc 0 x).filter (fun n => m ^ 2 ∣ n))).card : ℝ) := by
    exact_mod_cast hc1.trans hc2
  linarith

lemma L_large (K : ℝ) (M : ℕ) : ∃ y : ℕ, M ≤ y ∧ K ≤ L (Pset y) := by
  have hf : ∀ n, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n := by
    intro n; unfold Set.indicator; split_ifs <;> positivity
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).1 not_summable_one_div_on_primes
  obtain ⟨N, hN1, hN2⟩ := ((ht.eventually (Filter.eventually_ge_atTop (K + 1))).and
    (Filter.eventually_ge_atTop M)).exists
  refine ⟨N, hN2, ?_⟩
  have hpt : ∀ i, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i
      ≤ (if i = 2 then 1 else 0) + (if (i.Prime ∧ 3 ≤ i) then (1 : ℝ) / i else 0) := by
    intro i
    unfold Set.indicator
    simp only [Set.mem_ofPred_eq]
    by_cases hi : i.Prime
    · rw [if_pos hi]
      by_cases h2 : i = 2
      · rw [if_pos h2, h2]; norm_num
      · have := hi.two_le
        rw [if_neg h2, if_pos ⟨hi, by omega⟩]; norm_num
    · have hn : ¬ (i.Prime ∧ 3 ≤ i) := fun h => hi h.1
      rw [if_neg hi, if_neg hn]
      split_ifs <;> norm_num
  have hs1 : ∑ i ∈ range N, (if i = 2 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have hs2 : ∑ i ∈ range N, (if (i.Prime ∧ 3 ≤ i) then (1 : ℝ) / i else 0)
      ≤ ∑ i ∈ range (N + 1), (if (i.Prime ∧ 3 ≤ i) then (1 : ℝ) / i else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i _ _; split_ifs <;> positivity
  have hL : L (Pset N) = ∑ i ∈ range (N + 1), (if (i.Prime ∧ 3 ≤ i) then (1 : ℝ) / i else 0) := by
    unfold L Pset; rw [Finset.sum_filter]
  have := Finset.sum_le_sum (s := range N) (fun i _ => hpt i)
  rw [Finset.sum_add_distrib] at this
  linarith

end W207P497

open W207P497 in
theorem OMA.solution : type_of% @OMA.S_mo_497154.main := by
  rw [tendsto_order]
  constructor
  · intro b hb
    set δ := 1 - b with hδdef
    have hδ : 0 < δ := by linarith
    obtain ⟨y, hyM, hLy⟩ := L_large (max 6 (144 / δ)) (Nat.ceil (8 / δ) + 1)
    set P := Pset y with hPdef
    have hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p := fun p hp => (Finset.mem_filter.1 hp).2
    have hy1 : 1 ≤ y := by omega
    have hL6 : 6 ≤ L P := le_trans (le_max_left _ _) hLy
    have hLd : 144 / δ ≤ L P := le_trans (le_max_right _ _) hLy
    have hmuL : L P / 3 ≤ mu P := by
      unfold L mu
      rw [Finset.sum_div]
      refine Finset.sum_le_sum (fun p hp => ?_)
      have := a_ge (hP p hp).2
      have e : 1 / (p : ℝ) / 3 = 1 / (3 * (p : ℝ)) := by ring
      rw [e]; exact this
    have hmu1 : 1 ≤ mu P := by linarith
    have hm6 : L P / 6 ≤ mu P - 1 := by linarith
    have hLpos : 0 < L P := by linarith
    have hsq : 4 * L P / δ ≤ (mu P - 1) ^ 2 := by
      have h1 : L P * (144 / δ) ≤ L P * L P := mul_le_mul_of_nonneg_left hLd hLpos.le
      have h2 : L P / 6 * (L P / 6) ≤ (mu P - 1) * (mu P - 1) :=
        mul_le_mul hm6 hm6 (by positivity) (by linarith)
      have e : 4 * L P / δ = L P * (144 / δ) / 36 := by ring
      rw [e, sq]
      nlinarith
    set C : ℝ := 4 * (P.card : ℝ) ^ 2 + 2 * mu P * P.card with hC
    have hC0 : 0 ≤ C := by rw [hC]; have := hmu1; positivity
    set E : ℝ := C * δ / (4 * L P) with hE
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    have hy8 : 8 / δ ≤ (y : ℝ) := by
      have := Nat.le_ceil (8 / δ)
      have h2 : ((Nat.ceil (8 / δ) : ℕ) : ℝ) ≤ y := by exact_mod_cast (by omega : Nat.ceil (8 / δ) ≤ y)
      linarith
    have hyδ : 1 / (y : ℝ) ≤ δ / 8 := by
      have hypos : (0 : ℝ) < y := by exact_mod_cast hy1
      rw [div_le_div_iff₀ hypos (by norm_num)]
      have := (div_le_iff₀ hδ).1 hy8
      linarith
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (8 * (1 + E) / δ) + 1)] with x hx
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hx8 : 8 * (1 + E) ≤ (x : ℝ) * δ := by
      have := Nat.le_ceil (8 * (1 + E) / δ)
      have h2 : ((Nat.ceil (8 * (1 + E) / δ) : ℕ) : ℝ) ≤ x := by exact_mod_cast (by omega : Nat.ceil (8 * (1 + E) / δ) ≤ x)
      exact (div_le_iff₀ hδ).1 (by linarith)
    have hcb := count_bound y x hy1
    have hbad := badS_bound P hP x hmu1
    set bS : ℝ := (((Finset.Ioc 0 x).filter (fun n => S P n ≤ 1)).card : ℝ) with hbS
    have hbS0 : 0 ≤ bS := by positivity
    have hb1 : bS * (4 * L P / δ) ≤ x * L P + C := by
      have := mul_le_mul_of_nonneg_left hsq hbS0
      linarith
    have hb2 : bS ≤ x * δ / 4 + E := by
      have e1 : bS = bS * (4 * L P / δ) * (δ / (4 * L P)) := by
        field_simp
      have e2 : (x * L P + C) * (δ / (4 * L P)) = x * δ / 4 + E := by
        rw [hE]; field_simp
      rw [e1, ← e2]
      exact mul_le_mul_of_nonneg_right hb1 (by positivity)
    have hxy : (x : ℝ) * (1 / (y : ℝ)) ≤ x * (δ / 8) := mul_le_mul_of_nonneg_left hyδ hxpos.le
    rw [lt_div_iff₀ hxpos]
    have eb : b * (x : ℝ) = x - x * δ := by rw [hδdef]; ring
    rw [eb]
    linarith
  · intro b hb
    filter_upwards with x
    have hc : OMA.S_mo_497154.cnt x ≤ x := by
      unfold OMA.S_mo_497154.cnt
      refine le_trans (Finset.card_filter_le _ _) ?_
      rw [Nat.card_Icc]; omega
    have : (OMA.S_mo_497154.cnt x : ℝ) / x ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hc) (Nat.cast_nonneg _)
    linarith
