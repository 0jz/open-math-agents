import OMAReductions.R_mo_509684_R1
import Mathlib

/-!
Step mo-509684.R1.H1: hypothesis H1 of reduction mo-509684.R1 (the Lucas formula for semiprimes).

For primes `q < p`, the number of `k ∈ [0, qp]` with `qp ∣ C(qp, k)` is
`qp + 2 - q - ∏ (d + 1)`, the product over the base-`q` digits `d` of `p`.

Proof. For a prime `r` let `T_r(N)` count the `k ≤ N` with `r ∤ C(N, k)`. Lucas's theorem in
Mathlib's one-step form, `C(N, k) ≡ C(N % r, k % r) · C(N / r, k / r) (mod r)`, together with
`r ∤ C(a, b) ↔ b ≤ a` for `a, b < r`, shows that `k ↦ (k % r, k / r)` is a bijection from these `k`
onto `[0, N % r] × {j ≤ N / r | r ∤ C(N / r, j)}`, so `T_r(N) = (N % r + 1) · T_r(N / r)`; by
strong induction `T_r(N)` is the product of `d + 1` over the base-`r` digits of `N`.
Since `q` and `p` are coprime, `qp ∤ C(qp, k)` exactly when `p ∤ C(qp, k)` or `q ∤ C(qp, k)`.
Here `T_p(qp) = q + 1` and `T_q(qp) = T_q(p)`, and both conditions hold only for `k = 0` and
`k = qp`: by Lucas, `p ∤ C(qp, k)` forces `p ∣ k` and `q ∤ C(qp, k)` forces `q ∣ k`, so `qp ∣ k`.
Inclusion–exclusion gives the count of `k` with `qp ∤ C(qp, k)` as `(q + 1) + T_q(p) - 2`.
-/

namespace OMA.Mo509684R1H1Proof

open Finset

/-- `T_r(N)`: the number of `k ≤ N` with `r ∤ C(N, k)`. -/
def nd (r N : ℕ) : ℕ := ((range (N + 1)).filter (fun k => ¬ r ∣ N.choose k)).card

/-- For `a, b < r` with `r` prime, `r ∣ C(a, b)` exactly when `a < b`. -/
theorem dvd_choose_small_iff {r a b : ℕ} (hr : r.Prime) (ha : a < r) :
    r ∣ a.choose b ↔ a < b := by
  constructor
  · intro h
    by_contra hba
    rw [not_lt] at hba
    have hdvd : a.choose b ∣ a.factorial :=
      ⟨b.factorial * (a - b).factorial, by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hba]⟩
    have := (Nat.Prime.dvd_factorial hr).1 (dvd_trans h hdvd)
    omega
  · intro h
    rw [Nat.choose_eq_zero_of_lt h]
    exact dvd_zero r

/-- Lucas's theorem, one step, as a statement about divisibility. -/
theorem dvd_choose_iff {r N k : ℕ} (hr : r.Prime) :
    r ∣ N.choose k ↔ r ∣ (N % r).choose (k % r) * (N / r).choose (k / r) := by
  have : Fact r.Prime := ⟨hr⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := N) (k := k) (p := r)
  rw [Nat.dvd_iff_mod_eq_zero, h, ← Nat.dvd_iff_mod_eq_zero]

theorem not_dvd_choose_iff {r N k : ℕ} (hr : r.Prime) :
    ¬ r ∣ N.choose k ↔ k % r ≤ N % r ∧ ¬ r ∣ (N / r).choose (k / r) := by
  rw [dvd_choose_iff hr, Nat.Prime.dvd_mul hr,
    dvd_choose_small_iff hr (Nat.mod_lt _ hr.pos), not_or, not_lt]

/-- The one-step recursion `T_r(N) = (N % r + 1) · T_r(N / r)`. -/
theorem nd_step {r : ℕ} (hr : r.Prime) (N : ℕ) : nd r N = (N % r + 1) * nd r (N / r) := by
  have hr0 : 0 < r := hr.pos
  have hNr : N % r < r := Nat.mod_lt _ hr0
  have hN := Nat.mod_add_div N r
  have himg : (range (N + 1)).filter (fun k => ¬ r ∣ N.choose k) =
      ((range (N % r + 1)) ×ˢ ((range (N / r + 1)).filter
        (fun j => ¬ r ∣ (N / r).choose j))).image (fun x => x.1 + r * x.2) := by
    ext k
    simp only [mem_filter, mem_range, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨hk, hnd⟩
      obtain ⟨h1, h2⟩ := (not_dvd_choose_iff hr).1 hnd
      refine ⟨k % r, k / r, ⟨by omega, ?_, h2⟩, Nat.mod_add_div k r⟩
      have := Nat.div_le_div_right (c := r) (show k ≤ N by omega)
      omega
    · rintro ⟨i, j, ⟨hi, hj, hnd⟩, rfl⟩
      have hir : i < r := by omega
      have hmod : (i + r * j) % r = i := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hir]
      have hdiv : (i + r * j) / r = j := by
        rw [Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt hir, zero_add]
      refine ⟨?_, (not_dvd_choose_iff hr).2 ⟨by rw [hmod]; omega, by rw [hdiv]; exact hnd⟩⟩
      have : r * j ≤ r * (N / r) := Nat.mul_le_mul_left _ (by omega)
      omega
  unfold nd
  rw [himg, card_image_of_injOn, card_product, card_range]
  intro x hx y hy hxy
  rw [mem_coe, mem_product, mem_range] at hx hy
  have hxr : x.1 < r := by omega
  have hyr : y.1 < r := by omega
  have hxy' : x.1 + r * x.2 = y.1 + r * y.2 := hxy
  have h1 : x.1 = y.1 := by
    have := congrArg (· % r) hxy'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxr, Nat.mod_eq_of_lt hyr] at this
    exact this
  have h2 : x.2 = y.2 := by
    rw [h1] at hxy'
    exact Nat.eq_of_mul_eq_mul_left hr0 (by omega)
  exact Prod.ext h1 h2

theorem nd_zero {r : ℕ} (hr : r.Prime) : nd r 0 = 1 := by
  unfold nd
  rw [Finset.range_one, Finset.filter_singleton, Nat.choose_self,
    if_pos (fun h => hr.ne_one (Nat.dvd_one.1 h)), Finset.card_singleton]

/-- `T_r(N)` is the product of `d + 1` over the base-`r` digits `d` of `N`. -/
theorem nd_digits {r : ℕ} (hr : r.Prime) (N : ℕ) :
    nd r N = ((Nat.digits r N).map (· + 1)).prod := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [nd_zero hr, Nat.digits_zero]
      rfl
    · rw [Nat.digits_def' hr.one_lt hN, List.map_cons, List.prod_cons,
        ← ih (N / r) (Nat.div_lt_self hN hr.one_lt), nd_step hr]

/-- If `r ∣ N` and `r ∤ C(N, k)`, then `r ∣ k`. -/
theorem mod_eq_zero_of_not_dvd {r N k : ℕ} (hr : r.Prime) (hN : N % r = 0)
    (h : ¬ r ∣ N.choose k) : k % r = 0 := by
  by_contra hk
  apply h
  rw [dvd_choose_iff hr, hN, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk), zero_mul]
  exact dvd_zero r

end OMA.Mo509684R1H1Proof

theorem OMA.solution : OMA.R_mo_509684_R1.H1 := by
  intro q p hq hp hqp
  open OMA.Mo509684R1H1Proof in
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).2 (by omega)
  have hq2 := hq.two_le
  have hpos : 0 < q * p := Nat.mul_pos hq.pos hp.pos
  -- the two "not divisible" sets
  set A := (Finset.range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k) with hA
  set B := (Finset.range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k) with hB
  have hE : (Finset.range (q * p + 1)).filter (fun k => ¬ q * p ∣ (q * p).choose k) = A ∪ B := by
    rw [hA, hB, ← Finset.filter_or]
    refine Finset.filter_congr fun k _ => ?_
    rw [← not_and_or]
    refine not_congr ⟨fun h => ⟨dvd_trans (dvd_mul_left p q) h, dvd_trans (dvd_mul_right q p) h⟩,
      fun h => hcop.mul_dvd_of_dvd_of_dvd h.2 h.1⟩
  have hcardA : A.card = q + 1 := by
    have e : A.card = OMA.Mo509684R1H1Proof.nd p (q * p) := rfl
    rw [e, OMA.Mo509684R1H1Proof.nd_step hp, Nat.mul_mod_left, Nat.mul_div_cancel q hp.pos,
      OMA.Mo509684R1H1Proof.nd_step hp, Nat.mod_eq_of_lt hqp, Nat.div_eq_of_lt hqp,
      OMA.Mo509684R1H1Proof.nd_zero hp]
    ring
  have hcardB : B.card = ((Nat.digits q p).map (· + 1)).prod := by
    have e : B.card = OMA.Mo509684R1H1Proof.nd q (q * p) := rfl
    rw [e, OMA.Mo509684R1H1Proof.nd_step hq, Nat.mul_mod_right, Nat.mul_div_cancel_left p hq.pos,
      ← OMA.Mo509684R1H1Proof.nd_digits hq]
    ring
  have hAB : A ∩ B = {0, q * p} := by
    ext k
    simp only [hA, hB, Finset.mem_inter, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hk, hpk⟩, ⟨-, hqk⟩⟩
      have h1 := OMA.Mo509684R1H1Proof.mod_eq_zero_of_not_dvd hp (Nat.mul_mod_left q p) hpk
      have h2 := OMA.Mo509684R1H1Proof.mod_eq_zero_of_not_dvd hq (Nat.mul_mod_right q p) hqk
      have hdvd : q * p ∣ k :=
        hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h1)
      rcases Nat.eq_zero_or_pos k with h | h
      · exact Or.inl h
      · right
        have := Nat.le_of_dvd h hdvd
        omega
    · rintro (rfl | rfl)
      · simp [Nat.dvd_one, hp.ne_one, hq.ne_one]
      · simp [Nat.dvd_one, hp.ne_one, hq.ne_one]
  have hcardAB : (A ∩ B).card = 2 := by
    rw [hAB, Finset.card_pair_eq_two_iff]
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range (q * p + 1))
    (fun k => q * p ∣ (q * p).choose k)
  have hui := Finset.card_union_add_card_inter A B
  rw [hE, Finset.card_range] at hsplit
  show ((Finset.range (q * p + 1)).filter (fun k => q * p ∣ (q * p).choose k)).card = _
  omega
