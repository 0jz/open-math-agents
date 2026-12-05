import OMAStatements.S_mo_351457

open OMA.S_mo_351457
open Finset

namespace Work351457

def tri (n : ℕ) : ℕ := (n+1)*n/2

lemma tri_eq (m : ℕ) : ∑ k ∈ Ioc 0 m, k = tri m := by
  have h : Ioc 0 m = (range (m+1)).erase 0 := by
    ext k
    simp [Nat.pos_iff_ne_zero, and_comm]
  rw [h, sum_erase _ (by simp), sum_range_id]
  simp [tri]

lemma tri_interval {c m : ℕ} (h : c ≤ m) : ∑ k ∈ Ioc c m, k = tri m - tri c := by
  have hh := sum_Ioc_consecutive (fun k : ℕ => k) (Nat.zero_le c) h
  rw [tri_eq, tri_eq] at hh
  omega

lemma sum_block (n q : ℕ) (hq : 0 < q) :
    (∑ k ∈ Ioc (n/(q+1)) (n/q), n%k) = n*(n/q - n/(q+1)) - q*(tri (n/q) - tri (n/(q+1))) := by
  let lo := n/(q+1)
  let hi := n/q
  change (∑ k ∈ Ioc lo hi, n%k) = n*(hi-lo) - q*(tri hi - tri lo)
  have h : lo ≤ hi := Nat.div_le_div_left (Nat.le_succ q) hq
  have he : (∑ k ∈ Ioc lo hi, n%k) + q*(tri hi - tri lo) = n*(hi-lo) := by
    rw [← tri_interval h, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ Ioc lo hi, n := by
        apply sum_congr rfl
        intro k hk
        obtain ⟨hl, hu⟩ := mem_Ioc.mp hk
        have hk0 := Nat.zero_lt_of_lt hl
        have hlow : q ≤ n/k := (Nat.le_div_iff_mul_le hk0).2 <|
          (Nat.mul_le_mul_left q hu).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n q)
        have hhigh : n/k < q+1 := by
          apply (Nat.div_lt_iff_lt_mul hk0).2
          rw [Nat.mul_comm]
          exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).1 hl
        have hh : n/k = q := by omega
        rw [← hh, Nat.add_comm, Nat.div_add_mod' n k]
      _ = _ := by simp [Nat.card_Ioc, Nat.mul_comm]
  omega

def base (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => base n m + n % (m+1)

lemma base_ok (n m : ℕ) : base n m = ∑ k ∈ Ioc 0 m, n%k := by
  induction m with
  | zero => simp [base]
  | succ m ih => rw [base, ih, sum_Ioc_succ_top (Nat.zero_le m)]

def fast (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => fast n q + (n*(n/(q+1) - n/(q+2)) - (q+1)*(tri (n/(q+1)) - tri (n/(q+2))))

lemma fast_ok (n q : ℕ) : fast n q = ∑ k ∈ Ioc (n/(q+1)) n, n%k := by
  induction q with
  | zero => simp [fast]
  | succ q ih =>
    rw [fast, ih, ← sum_block n (q+1) (Nat.succ_pos q), add_comm]
    exact sum_Ioc_consecutive _ (Nat.div_le_div_left (Nat.le_succ _) (Nat.succ_pos q)) (Nat.div_le_self _ _)

lemma fast_S (n : ℕ) : base n (n/47) + fast n 46 = S n := by
  rw [base_ok, fast_ok, sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.div_le_self _ _)]
  rfl

def test (p : ℕ) : Bool :=
  decide ((p.Prime ∧ 1 < Nat.gcd p (base p (p/47) + fast p 46)) ↔ p ∈ ({2, 11, 17, 2161} : Finset ℕ))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma checked : ∀ j < 68, (List.range' (32*j) (min 32 (2162 - 32*j))).all test = true := by
  intro j hj
  interval_cases j <;> decide +kernel

end Work351457

theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp
  have hj : p / 32 < 68 := by omega
  have hm : p ∈ List.range' (32*(p/32)) (min 32 (2162 - 32*(p/32))) := by
    apply List.mem_range'.mpr
    exact ⟨p % 32, by omega, by omega⟩
  have h := List.all_eq_true.mp (Work351457.checked _ hj) p hm
  unfold Work351457.test at h
  simpa only [Work351457.fast_S] using (of_decide_eq_true h)
