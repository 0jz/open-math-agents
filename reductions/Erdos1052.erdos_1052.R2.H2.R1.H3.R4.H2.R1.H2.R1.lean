import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R1
import Mathlib

/-!
# Multi-Prime `(omega(c), sqrt(Omega(c)))` Collapse for Seed-Decoupled Average 2-adic Valuation (`R4.H2.R1.H2`)

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R1.H2` (uniform average 2-adic shift
valuation bound `sum_{p in T} v_2(1 + p) <= M * (T.card + 1)` over all seed-decoupled multi-prime
odd powerful cores `c`) into four pairwise-disjoint, bidirectionally sound hypotheses `H1..H4`.

## Architecture
1. **Reconstruct `S := F union T` and uniform small-`a` closure (`a < 20`):**
   Using `Squarefree (2 ^ a + 1)` and `Nat.Coprime c (2 ^ a + 1)`, multiplying the cancelled
   balance equation by `prod_{p in F} p = 2 ^ a + 1` restores the full unitary-perfect balance
   equation on `S := F union T`, while 2-adic valuation of the RHS gives
   `sum_{p in T} v_2(1 + p) <= a + 1 <= 20 <= 20 * (T.card + 1)` for all `a < 20`.
   Any core failing `hnosq` (`exists` odd prime `r` not dividing `c` with `r^2 | sigma`) is closed outright with `M = 0`.
2. **Multi-prime `(omega(c), sqrt(Omega(c)))` quadratic core-leaf collapse (`quad_weight_sqrt_le`):**
   For any `4 | C` (`4 <= C`), whenever every `q in c.primeFactors` satisfies both
   `C * omega(c) <= q` and `C * Omega(c) <= q ^ 2`, three applications of integer Bernoulli
   (`bernoulli_inv_pow`) bound the total multi-prime quadratic core weight by
   `(2*C / (2*C - 1)) * (3*C / (3*C - 4)) * (C / (C - 1))`, strictly separating distinct-prime
   count `omega(c)` from total multiplicity `Omega(c)` (`O(max(omega(c), sqrt(Omega(c))))`).
3. **Closed regimes (`M = 20` or empty):**
   - `3 | c` and `Odd a`: empty (`3 | 2^a + 1` contradicts `Nat.Coprime c (2^a + 1)`).
   - `5 | c` and `a % 4 = 2`: empty (`5 | 2^a + 1` contradicts `Nat.Coprime c (2^a + 1)`).
   - `not 3 | c, Odd a`: all low-weight cores (including all `q >= 28 * omega(c)` with
     `q^2 >= 28 * Omega(c)`), leaving `H1` (`not 3 | a`, `3 in F`, `forall p in T, p % 3 != 2`).
   - `not 3 | c, 4 | a`: zero locked slice via forced zero-child seed prime `p_0 in F` with
     `p_0 % 24 = 17` and `41 <= p_0` (`beta 3 <= 56/41`); closes all low-weight cores (including
     all `q >= 32 * omega(c)` with `q^2 >= 32 * Omega(c)`), leaving `H2`.
   - `not 3 | c, not 5 | c, a % 4 = 2`: 4-branch abundance-tightened collapse closes all low-weight
     cores (including all `q >= 1000 * omega(c)` with `q^2 >= 1000 * Omega(c)`), leaving `H3`
     (`not 5 | a`, `5 in F`, `forall p in T, p % 5 != 4 and p % 3 != 2`).
   - `3 | c, Even a`: `H4` (`5 | c -> 4 | a`, 5-adic LTE on `a % 4 = 2`, forced `p_0 in F` on `4 | a`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R1_H2_R1

open scoped BigOperators

section RationalBounds

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem B_anti {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem step_ge {c t p : ℕ} {x y : ℚ} (ht : 2 ≤ t) (hpt : t ≤ p)
    (hx : x ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hy : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ y) :
    (1 + 1 / (c : ℚ)) * x ≤ y :=
  (mul_le_mul_of_nonneg_left (hx.trans (B_anti ht hpt)) (by positivity)).trans hy

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ r ∈ P.filter (fun r => g r ∉ P), β r := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrP, hrmin⟩ : ∃ r ∈ P, ∀ p ∈ P, r ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgr : g r ∉ P := fun h => absurd (hrmin _ h) (not_le.mpr (hlt r hrP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase r → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase r) (by rw [Finset.card_erase_of_mem hrP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hrL : r ∈ P.filter (fun r => g r ∉ P) := Finset.mem_filter.mpr ⟨hrP, hgr⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hr0 : (0 : ℚ) ≤ 1 + 1 / (r : ℚ) := by positivity
    have key : (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x ≤
        β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := by
      by_cases hpar : ∃ p ∈ P, g p = r
      · obtain ⟨p, hpP, hpr⟩ := hpar
        have hpne : p ≠ r := by
          intro h
          have := hlt p hpP (hpr ▸ hrP)
          omega
        have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            insert p ((P.filter (fun r => g r ∉ P)).erase r) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            by_cases hgx : g x = r
            · left
              exact (hinj p hpP x hxP (hpr ▸ hrP) (hpr.trans hgx.symm)).symm
            · right
              exact ⟨hxr, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxr, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpr h⟩
            · exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun r => g r ∉ P)).erase r := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpr ▸ hrP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpr ▸ hrP)
        rwa [hpr] at this
      · have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            (P.filter (fun r => g r ∉ P)).erase r := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            exact ⟨hxr, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxr, hxP, hx⟩
            exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ r hrP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (r : ℚ)) * ∏ p ∈ P.erase r, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hrP).symm
      _ ≤ (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x :=
          mul_le_mul_of_nonneg_left ih' hr0
      _ ≤ β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := key
      _ = ∏ r ∈ P.filter (fun r => g r ∉ P), β r := Finset.mul_prod_erase _ β hrL

private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
    (∀ r ∈ Q, a ≤ r) →
    (∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 2 * r + 1 ≤ r') →
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrQ, hrmin⟩ : ∃ r ∈ Q, ∀ p ∈ Q, r ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have har : a ≤ r := hge r hrQ
    have ih' := ih (Q.erase r) (2 * r + 1) (by rw [Finset.card_erase_of_mem hrQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl r hrQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hrmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have har' : (a : ℚ) ≤ r := by exact_mod_cast har
    have hB0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hrQ]
    calc ((r : ℚ) + 1) / ((r : ℚ) - 1) * ∏ x ∈ Q.erase r, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) *
            ((((2 * r + 1 : ℕ) : ℚ) + 1) / (((2 * r + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((r : ℚ) + 1) / ((r : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem quad_tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 3 ≤ a →
    (∀ r ∈ Q, a ≤ r) →
    (∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 4 * r + 3 ≤ r') →
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ (3 * (a : ℚ) + 3) / (3 * (a : ℚ) - 5) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (3 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hquad
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrQ, hrmin⟩ : ∃ r ∈ Q, ∀ p ∈ Q, r ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have har : a ≤ r := hge r hrQ
    have ih' := ih (Q.erase r) (4 * r + 3) (by rw [Finset.card_erase_of_mem hrQ, hcard]; rfl)
      (by omega)
      (fun x hx => hquad r hrQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hrmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hquad x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (3 : ℚ) ≤ a := by exact_mod_cast ha
    have har' : (a : ℚ) ≤ r := by exact_mod_cast har
    have hB0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hrQ]
    calc ((r : ℚ) + 1) / ((r : ℚ) - 1) * ∏ x ∈ Q.erase r, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) *
            ((3 * ((4 * r + 3 : ℕ) : ℚ) + 3) / (3 * ((4 * r + 3 : ℕ) : ℚ) - 5)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ (3 * (r : ℚ) + 3) / (3 * (r : ℚ) - 5) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ (3 * (a : ℚ) + 3) / (3 * (a : ℚ) - 5) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem bernoulli_sub_one_div {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, 1 - (k : ℚ) / (m : ℚ) ≤ (1 - 1 / (m : ℚ)) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hpos : (0 : ℚ) ≤ 1 - 1 / (m : ℚ) := by
      have : (1 : ℚ) / m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right ih hpos
    rw [pow_succ]
    have hstep : 1 - ((k + 1 : ℕ) : ℚ) / (m : ℚ) ≤ (1 - (k : ℚ) / (m : ℚ)) * (1 - 1 / (m : ℚ)) := by
      push_cast
      have hsq : (0 : ℚ) ≤ (k : ℚ) / (m : ℚ) * (1 / (m : ℚ)) := by positivity
      linarith [show (1 - (k : ℚ) / (m : ℚ)) * (1 - 1 / (m : ℚ)) =
          1 - ((k : ℚ) + 1) / (m : ℚ) + (k : ℚ) / (m : ℚ) * (1 / (m : ℚ)) by ring]
    exact hstep.trans hmul

private theorem bernoulli_inv_pow {m e : ℕ} (hm : 2 ≤ m) (hge : e + 1 ≤ m) :
    ((m : ℚ) / ((m : ℚ) - 1)) ^ e ≤ (m : ℚ) / ((m : ℚ) - e) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hge' : (e : ℚ) + 1 ≤ m := by exact_mod_cast hge
  have hmpos : (0 : ℚ) < m := by linarith
  have hmme : (0 : ℚ) < (m : ℚ) - e := by linarith
  have hbern := bernoulli_sub_one_div hm e
  have hlhs : 1 - (e : ℚ) / (m : ℚ) = ((m : ℚ) - e) / (m : ℚ) := by field_simp
  have hbase : 1 - 1 / (m : ℚ) = ((m : ℚ) - 1) / (m : ℚ) := by field_simp
  rw [hlhs, hbase] at hbern
  have hdiv_pos : (0 : ℚ) < ((m : ℚ) - e) / (m : ℚ) := div_pos hmme hmpos
  have hrec : ((((m : ℚ) - 1) / (m : ℚ)) ^ e)⁻¹ ≤ (((m : ℚ) - e) / (m : ℚ))⁻¹ :=
    inv_anti₀ hdiv_pos hbern
  have heq1 : ((((m : ℚ) - 1) / (m : ℚ)) ^ e)⁻¹ = ((m : ℚ) / ((m : ℚ) - 1)) ^ e := by
    rw [← inv_pow, inv_div]
  have heq2 : (((m : ℚ) - e) / (m : ℚ))⁻¹ = (m : ℚ) / ((m : ℚ) - e) := inv_div _ _
  rwa [heq1, heq2] at hrec

private theorem exists_minOddFac :
    ∃ g : ℕ → ℕ, ∀ p : ℕ,
      g p ∣ p + 1 ∧
      (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
  refine ⟨fun p => Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2), fun p => ?_⟩
  beta_reduce
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_, ?_⟩
  · intro h
    have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 = 1 := Nat.minFac_eq_one_iff.mp h
    exact ⟨(p + 1).factorization 2, by rw [h1, mul_one] at hmul; exact hmul.symm⟩
  · intro h
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 :=
      fun h' => h (Nat.minFac_eq_one_iff.mpr h')
    refine ⟨Nat.minFac_prime ho1, fun h2 => ?_⟩
    have hd := Nat.minFac_dvd ((p + 1) / 2 ^ (p + 1).factorization 2)
    rw [h2] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hN hd
  · intro c hc hc2 hcd
    apply Nat.minFac_le_of_dvd hc.two_le
    have h1 : c ∣ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) := by
      rw [hmul]; exact hcd
    exact (Nat.Coprime.dvd_mul_left
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hc Nat.prime_two).mpr hc2))).mp h1

private theorem mersenne_small {r k : ℕ} (hr : r.Prime) (hk : r + 1 = 2 ^ k) (hlt : r < 8191) :
    r = 3 ∨ r = 7 ∨ r = 31 ∨ r = 127 := by
  have hr2 := hr.two_le
  have hk2 : 2 ≤ k := by
    by_contra h
    interval_cases k <;> omega
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain rfl : r = 2 ^ k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hr)


private theorem quad_weight_sqrt_le {C c : ℕ} (hC4 : 4 ≤ C) (hCdiv : 4 ∣ C)
    (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbig : ∀ q ∈ c.primeFactors,
      C * c.primeFactors.card ≤ q ∧
      C * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q ^ 2) :
    (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
      (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) ≤
    ((2 * (C : ℚ)) / (2 * (C : ℚ) - 1)) *
      ((3 * (C : ℚ)) / (3 * (C : ℚ) - 4)) *
      ((C : ℚ) / ((C : ℚ) - 1)) := by
  set Ω := ∑ p ∈ c.primeFactors, c.factorization p
  set ω := c.primeFactors.card
  set M := (3 * C) / 4
  have h4M : 4 * M = 3 * C := by obtain ⟨k, rfl⟩ := hCdiv; dsimp [M]; omega
  have hM3 : 3 ≤ M := by omega
  have h2ω_le_Ω : 2 * ω ≤ Ω := by
    calc 2 * ω = ∑ _p ∈ c.primeFactors, 2 := by simp [ω, mul_comm]
      _ ≤ Ω := Finset.sum_le_sum hc_pow
  have hΩ4 : 4 ≤ Ω := by omega
  set N := C * Ω
  have hN_ge : Ω + 1 ≤ N := by dsimp [N]; nlinarith
  have hN_ge_ω : ω + 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hC' : (4 : ℚ) ≤ C := by exact_mod_cast hC4
  have hΩpos : (0 : ℚ) < Ω := by exact_mod_cast (by omega : 0 < Ω)
  have hωpos : (0 : ℚ) < ω := by exact_mod_cast (by omega : 0 < ω)
  have hNcast : (N : ℚ) = (C : ℚ) * (Ω : ℚ) := by dsimp [N]; push_cast; ring
  have h2ω' : 2 * (ω : ℚ) ≤ (Ω : ℚ) := by exact_mod_cast h2ω_le_Ω
  have hle_2C : (N : ℚ) / ((N : ℚ) - ω) ≤ (2 * (C : ℚ)) / (2 * (C : ℚ) - 1) := by
    have hN_gt_ω : (0 : ℚ) < (C : ℚ) * (Ω : ℚ) - (ω : ℚ) := by
      have : (4 : ℚ) * (Ω : ℚ) ≤ (C : ℚ) * (Ω : ℚ) := mul_le_mul_of_nonneg_right hC' hΩpos.le
      linarith
    rw [hNcast, div_le_div_iff₀ hN_gt_ω (by linarith)]
    have hdiff : (2 * (C : ℚ)) * ((C : ℚ) * (Ω : ℚ) - (ω : ℚ)) - ((C : ℚ) * (Ω : ℚ)) * (2 * (C : ℚ) - 1) =
        (C : ℚ) * ((Ω : ℚ) - 2 * (ω : ℚ)) := by ring
    have hnonneg : (0 : ℚ) ≤ (C : ℚ) * ((Ω : ℚ) - 2 * (ω : ℚ)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hP1 : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) ≤
      (2 * (C : ℚ)) / (2 * (C : ℚ) - 1) := by
    have hstep : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) ≤
        ∏ _q ∈ c.primeFactors, ((N : ℚ) / ((N : ℚ) - 1)) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => ?_
      have he2 : 2 ≤ c.factorization q := hc_pow q hq
      have hq4 : 4 ≤ q := by have := (hbig q hq).1; nlinarith
      have hq' : (4 : ℚ) ≤ q := by exact_mod_cast hq4
      have hq2_le : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ c.factorization q :=
        pow_le_pow_right₀ (by linarith) he2
      have hN_le : (N : ℚ) ≤ (q : ℚ) ^ 2 := by exact_mod_cast (hbig q hq).2
      have hN' : (2 : ℚ) ≤ N := by exact_mod_cast hN2
      have h1 : 1 + 1 / ((q : ℚ) ^ c.factorization q) ≤ 1 + 1 / (N : ℚ) := by
        linarith [one_div_le_one_div_of_le (by positivity) (hN_le.trans hq2_le)]
      have h2 : 1 + 1 / (N : ℚ) ≤ (N : ℚ) / ((N : ℚ) - 1) := by
        rw [show 1 + 1 / (N : ℚ) = ((N : ℚ) + 1) / (N : ℚ) by field_simp]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact h1.trans h2
    rw [Finset.prod_const] at hstep
    exact (hstep.trans (bernoulli_inv_pow hN2 hN_ge_ω)).trans hle_2C
  have hP2 : ∏ q ∈ c.primeFactors,
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) ≤
      (3 * (C : ℚ)) / (3 * (C : ℚ) - 4) := by
    set m := M * ω
    have hm_ge : ω + 1 ≤ m := by dsimp [m]; nlinarith
    have hm2 : 2 ≤ m := by omega
    have hstep : ∏ q ∈ c.primeFactors,
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) ≤
        ∏ _q ∈ c.primeFactors, ((m : ℚ) / ((m : ℚ) - 1)) := by
      refine Finset.prod_le_prod (fun q hq => by
        have hq4 : 4 ≤ q := by have := (hbig q hq).1; nlinarith
        have hq' : (4 : ℚ) ≤ q := by exact_mod_cast hq4
        split_ifs <;> exact div_nonneg (by linarith) (by linarith)) fun q hq => ?_
      have hq_ge' : 4 * m ≤ 3 * q := by
        have h1 := (hbig q hq).1
        have h2 : 4 * m = (4 * M) * ω := by dsimp [m]; ring
        rw [h2, h4M]
        nlinarith
      have hq4 : 4 ≤ q := by have := (hbig q hq).1; nlinarith
      have hq' : (4 : ℚ) ≤ q := by exact_mod_cast hq4
      have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm2
      have h4m3q : 4 * (m : ℚ) ≤ 3 * (q : ℚ) := by exact_mod_cast hq_ge'
      split_ifs
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    rw [Finset.prod_const] at hstep
    have heq_M : (m : ℚ) / ((m : ℚ) - ω) = (3 * (C : ℚ)) / (3 * (C : ℚ) - 4) := by
      have h4M' : 4 * (M : ℚ) = 3 * (C : ℚ) := by exact_mod_cast h4M
      have hM' : (3 : ℚ) ≤ M := by exact_mod_cast hM3
      have hmcast : (m : ℚ) = (M : ℚ) * (ω : ℚ) := by dsimp [m]; push_cast; ring
      have hMω : (3 : ℚ) * (ω : ℚ) ≤ (M : ℚ) * (ω : ℚ) := mul_le_mul_of_nonneg_right hM' hωpos.le
      rw [hmcast, div_eq_div_iff (by linarith) (by linarith)]
      linear_combination -(ω : ℚ) * h4M'
    exact (hstep.trans (bernoulli_inv_pow hm2 hm_ge)).trans (le_of_eq heq_M)
  have hP3 : ∏ q ∈ c.primeFactors, (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) ≤
      (C : ℚ) / ((C : ℚ) - 1) := by
    have hstep : ∏ q ∈ c.primeFactors, (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) ≤
        ∏ q ∈ c.primeFactors, (((N : ℚ) / ((N : ℚ) - 1)) ^ c.factorization q) := by
      refine Finset.prod_le_prod (fun q hq => by
        have hq4 : 4 ≤ q := by have := (hbig q hq).1; nlinarith
        have hq' : (4 : ℚ) ≤ q := by exact_mod_cast hq4
        exact pow_nonneg (div_nonneg (by positivity) (by nlinarith)) _) fun q hq => ?_
      have hq4 : 4 ≤ q := by have := (hbig q hq).1; nlinarith
      have hq' : (4 : ℚ) ≤ q := by exact_mod_cast hq4
      have hN' : (2 : ℚ) ≤ N := by exact_mod_cast hN2
      have hN_le : (N : ℚ) ≤ (q : ℚ) ^ 2 := by exact_mod_cast (hbig q hq).2
      refine pow_le_pow_left₀ (div_nonneg (by positivity) (by nlinarith)) ?_ _
      rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    rw [Finset.prod_pow_eq_pow_sum] at hstep
    have heq_C : (N : ℚ) / ((N : ℚ) - Ω) = (C : ℚ) / ((C : ℚ) - 1) := by
      have hCΩ : (4 : ℚ) * (Ω : ℚ) ≤ (C : ℚ) * (Ω : ℚ) := mul_le_mul_of_nonneg_right hC' hΩpos.le
      rw [hNcast, div_eq_div_iff (by linarith) (by linarith)]
      ring
    exact (hstep.trans (bernoulli_inv_pow hN2 hN_ge)).trans (le_of_eq heq_C)
  have hW_split : (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) =
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      (∏ q ∈ c.primeFactors,
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2))) *
      (∏ q ∈ c.primeFactors, (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hpos2 : (0 : ℚ) ≤ ∏ q ∈ c.primeFactors,
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) :=
    Finset.prod_nonneg fun q hq => by
      have hq4 : 4 ≤ q := by have := (hbig q hq).1; nlinarith
      have hq' : (4 : ℚ) ≤ q := by exact_mod_cast hq4
      split_ifs <;> exact div_nonneg (by linarith) (by linarith)
  have hpos3 : (0 : ℚ) ≤ ∏ q ∈ c.primeFactors, (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) :=
    Finset.prod_nonneg fun q hq => by
      have hq4 : 4 ≤ q := by have := (hbig q hq).1; nlinarith
      have hq' : (4 : ℚ) ≤ q := by exact_mod_cast hq4
      exact pow_nonneg (div_nonneg (by positivity) (by nlinarith)) _
  have h1pos : (0 : ℚ) ≤ (2 * (C : ℚ)) / (2 * (C : ℚ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  have h2pos : (0 : ℚ) ≤ (3 * (C : ℚ)) / (3 * (C : ℚ) - 4) :=
    div_nonneg (by linarith) (by linarith)
  rw [hW_split]
  exact mul_le_mul (mul_le_mul hP1 hP2 hpos2 h1pos) hP3 hpos3 (mul_nonneg h1pos h2pos)

end RationalBounds

section ModularAndBalance

private theorem mod_eight_of_dvd_two_pow_four_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha_pos : 1 ≤ a) (h4 : 4 ∣ a) (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 := by
  obtain ⟨k, hk⟩ := h4
  have h4k : a = 4 * k := by omega
  have hk1 : 1 ≤ k := by omega
  rw [h4k] at hd
  have : Fact q.Prime := ⟨hq⟩
  have hq_gt : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  have hcast : ((2 ^ (4 * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow : (2 : ZMod q) ^ (4 * k) = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg_ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have hpow2 : (2 : ZMod q) ^ (8 * k) = 1 := by
    rw [show 8 * k = (4 * k) * 2 by ring, pow_mul, hpow]
    norm_num
  have hdvd8 : orderOf (2 : ZMod q) ∣ 8 * k := orderOf_dvd_iff_pow_eq_one.mpr hpow2
  have hndvd4 : ¬ orderOf (2 : ZMod q) ∣ 4 * k := fun h =>
    hneg_ne (hpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have ho0 : orderOf (2 : ZMod q) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd8
  have h8_dvd_ord : 8 ∣ orderOf (2 : ZMod q) := by
    by_contra hnot8
    have hlt3 : (orderOf (2 : ZMod q)).factorization 2 < 3 := by
      by_contra hge3
      have h8' : 2 ^ 3 ∣ orderOf (2 : ZMod q) :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ho0).mpr (by omega)
      exact hnot8 (by simpa using h8')
    have hfac_le : ∀ r : ℕ, (orderOf (2 : ZMod q)).factorization r ≤ (4 * k).factorization r := by
      intro r
      by_cases hr2 : r = 2
      · subst hr2
        have h4k_ge2 : 2 ≤ (4 * k).factorization 2 := by
          have : 2 ^ 2 ∣ 4 * k := ⟨k, by ring⟩
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp this
        omega
      · have hle := (Nat.factorization_le_iff_dvd ho0 (by omega)).mpr hdvd8 r
        rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
          show (8 : ℕ) = 2 ^ 3 by decide, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_of_ne hr2, zero_add] at hle
        rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
          show (4 : ℕ) = 2 ^ 2 by decide, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_of_ne hr2, zero_add]
        exact hle
    exact hndvd4 ((Nat.factorization_le_iff_dvd ho0 (by omega)).mp hfac_le)
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2zero : ((2 : ℕ) : ZMod q) = 0 := by simpa using h0
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have h8_sub : 8 ∣ q - 1 := h8_dvd_ord.trans (ZMod.orderOf_dvd_card_sub_one h2ne0)
  omega

private theorem two_pow_even_mod_three {a : ℕ} (ha : Even a) : (2 ^ a + 1) % 3 = 2 := by
  obtain ⟨m, rfl⟩ := ha
  have h : 4 ^ m % 3 = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [show m + m = 2 * m by ring, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

private theorem exists_prime_mod3_eq2_of_mod3_eq2 {N : ℕ} (hN : N % 3 = 2) :
    ∃ p ∈ N.primeFactors, p % 3 = 2 := by
  by_contra h
  push Not at h
  have hN0 : N ≠ 0 := by omega
  have hprod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := (Nat.prod_factorization_pow_eq_self hN0).symm
  have hall1 : ∀ p ∈ N.primeFactors, p % 3 = 1 := by
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h3n : p % 3 ≠ 0 := fun h0 => by
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h0).trans hpd
      omega
    have := h p hp
    omega
  have hpow1 : ∀ p ∈ N.primeFactors, (p ^ N.factorization p) % 3 = 1 := by
    intro p hp
    have hp1 := hall1 p hp
    induction N.factorization p with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp1]
  have hprod_mod : ∀ s : Finset ℕ, (∀ p ∈ s, (p ^ N.factorization p) % 3 = 1) →
      (∏ p ∈ s, p ^ N.factorization p) % 3 = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha, Nat.mul_mod, hs a (Finset.mem_insert_self a s),
        ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
  have hmod1 := hprod_mod N.primeFactors hpow1
  rw [← hprod] at hmod1
  omega

private theorem five_dvd_two_pow_of_mod4_eq2 {a : ℕ} (h4 : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
  have hm_odd : Odd m := by rw [Nat.odd_iff]; omega
  rw [hm, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  simpa only [one_pow] using hm_odd.nat_add_dvd_pow_add_pow 4 1

private theorem not_three_dvd_a_of_odd_sqfree {a : ℕ} (ha_odd : Odd a)
    (hsq : Squarefree (2 ^ a + 1)) : ¬ 3 ∣ a := by
  rintro ⟨m, rfl⟩
  have hm_odd : Odd m := by rw [Nat.odd_iff] at ha_odd ⊢; omega
  have h9 : 3 * 3 ∣ 2 ^ (3 * m) + 1 := by
    rw [pow_mul]
    exact (show 3 * 3 ∣ 2 ^ 3 + 1 by norm_num).trans
      (by simpa only [one_pow] using hm_odd.nat_add_dvd_pow_add_pow (2 ^ 3) 1)
  have := hsq 3 h9
  norm_num at this

private theorem not_five_dvd_a_of_mod4_sqfree {a : ℕ} (h4 : a % 4 = 2)
    (hsq : Squarefree (2 ^ a + 1)) : ¬ 5 ∣ a := by
  intro h5
  obtain ⟨u, hu⟩ : ∃ u, a = 10 * u := ⟨a / 10, by omega⟩
  have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
  have h25 : 5 * 5 ∣ 2 ^ a + 1 := by
    rw [hu, pow_mul]
    exact (show 5 * 5 ∣ 2 ^ 10 + 1 by norm_num).trans
      (by simpa only [one_pow] using hu_odd.nat_add_dvd_pow_add_pow (2 ^ 10) 1)
  have := hsq 5 h25
  norm_num at this

private theorem two_dvd_succ_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ p + 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · omega

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 := two_dvd_succ_of_prime_ne_two hp hp2
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem child_cases_self {N d : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N)
    (hd : d.Prime) (hd2 : d ≠ 2) (hdN : d ∣ N)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ N → d ≤ r) :
    (∃ i, N = d * 2 ^ i) ∨ 2 * d * d ≤ N := by
  obtain ⟨k, rfl⟩ := hdN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo; rw [h] at h'; exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hdq : d ≤ (k / 2 ^ k.factorization 2).minFac :=
      hmin _ hq hq2 ((hqo.trans hok).mul_left d)
    have hdo : d ≤ k / 2 ^ k.factorization 2 := hdq.trans (Nat.minFac_le hopos)
    have hcop2d : Nat.Coprime 2 d := (Nat.coprime_primes Nat.prime_two hd).mpr (Ne.symm hd2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2d).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    calc 2 * d * d = d * (2 * d) := by ring
      _ ≤ d * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdo)
      _ ≤ d * k := Nat.mul_le_mul_left _ h2o

private theorem R7_basic {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h49 : ¬ 7 ^ 2 ∣ p + 1) (hne : p ≠ 13) : 181 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h14
  have hj13 : j < 13 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

private theorem R13_basic {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 13 ≤ r) : 103 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R13_no103 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) (h169 : ¬ 13 ^ 2 ∣ p + 1)
    (hne : p ≠ 103) (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 13 ≤ r) : 883 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  set s := k.factorization 2
  set m := k / 2 ^ s
  have h2k : 2 ∣ k := by omega
  have hs1 : 1 ≤ s := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk0).mp (by simpa using h2k)
  by_cases hm1 : m = 1
  · have hpow : p + 1 = 13 * 2 ^ s := by rw [hk, ← hmul, hm1, mul_one]
    have hs7 : s < 7 := by
      by_contra hc
      have : 2 ^ 7 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases s <;> (obtain rfl : p = _ := Nat.succ_injective hpow) <;>
      first | exact hne rfl | norm_num at hp
  · have hmp := Nat.minFac_prime hm1
    have hmd := Nat.minFac_dvd m
    have hodd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hm2 : m.minFac ≠ 2 := fun h => hodd (h ▸ hmd)
    have hmk : m ∣ k := Dvd.intro_left _ hmul
    have h13m : ¬ 13 ∣ m := fun h => h169 (by rw [hk, pow_two]; exact mul_dvd_mul_left 13 (h.trans hmk))
    have hm13 : m.minFac ≠ 13 := fun h => h13m (h ▸ hmd)
    have hge13 : 13 ≤ m.minFac := hmin _ hmp hm2 (by rw [hk]; exact (hmd.trans hmk).mul_left 13)
    have hge17 : 17 ≤ m.minFac := by
      by_contra h17
      interval_cases hmf : m.minFac <;> first | omega | norm_num at hmp
    have hmpos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hm17 : 17 ≤ m := hge17.trans (Nat.minFac_le hmpos)
    by_cases hs2 : 2 ≤ s
    · have h4 : 4 ≤ 2 ^ s := by
        have : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs2; omega
      have hprod : 4 * 17 ≤ 2 ^ s * m := Nat.mul_le_mul h4 hm17
      rw [hmul] at hprod
      omega
    · have hs_eq1 : s = 1 := by omega
      have hp1 : p + 1 = 26 * m := by rw [hk, ← hmul, hs_eq1]; ring
      have hm34 : m < 34 := by omega
      have h3n : ¬ 3 ∣ m := fun h => by
        have := hmin 3 (by norm_num) (by norm_num) (by rw [hp1]; exact h.mul_left 26); omega
      have h5n : ¬ 5 ∣ m := fun h => by
        have := hmin 5 (by norm_num) (by norm_num) (by rw [hp1]; exact h.mul_left 26); omega
      interval_cases m <;> first | omega | (obtain rfl : p = _ := Nat.succ_injective hp1; norm_num at hp)

private theorem R103 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 103 ≤ r) : 823 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R31_no61 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hne : p ≠ 61)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r) : 991 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi5 : i < 5 := by
      by_contra hc; have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 61 ≤ r) : 487 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 127 ≤ r) : 32257 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hc; have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem no_sq_dvd_lhs_multi {a c r : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) :
    ¬ r ^ 2 ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ x ∈ S, (1 + x) := by
  intro hsq
  rw [hbal] at hsq
  have hcop2 : Nat.Coprime (r ^ 2) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow _ _
  have hcopc : Nat.Coprime (r ^ 2) c := (hr.coprime_iff_not_dvd.mpr hrc).pow_left 2
  have hsqS : r ^ 2 ∣ ∏ x ∈ S, x :=
    (Nat.Coprime.dvd_mul_left (hcop2.mul_right hcopc)).mp hsq
  have hrS : r ∈ S := by
    have hd : r ∣ ∏ x ∈ S, x := (dvd_pow_self r (by norm_num)).trans hsqS
    obtain ⟨x, hxS, hrx⟩ := hr.prime.exists_mem_finset_dvd hd
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hS x hxS).1).mp hrx]
  rw [← Finset.mul_prod_erase S (fun x => x) hrS, pow_two] at hsqS
  have hdrest : r ∣ ∏ x ∈ S.erase r, x :=
    (Nat.mul_dvd_mul_iff_left hr.pos).mp hsqS
  obtain ⟨x, hxE, hrx⟩ := hr.prime.exists_mem_finset_dvd hdrest
  exact (Finset.ne_of_mem_erase hxE).symm
    ((Nat.prime_dvd_prime_iff_eq hr (hS x (Finset.mem_of_mem_erase hxE)).1).mp hrx)

private theorem no_sq_dvd_shift_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hp : p ∈ S) : ¬ r ^ 2 ∣ p + 1 := fun h =>
  no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
    (dvd_mul_of_dvd_right ((by rwa [add_comm] : r ^ 2 ∣ 1 + p).trans
      (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _)

private theorem mem_S_of_dvd_lhs_multi {a c r : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ x ∈ S, (1 + x)) : r ∈ S := by
  rw [hbal] at hd
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right _
  have hcopc : Nat.Coprime r c := hr.coprime_iff_not_dvd.mpr hrc
  have hdS : r ∣ ∏ x ∈ S, x :=
    (Nat.Coprime.dvd_mul_left (hcop2.mul_right hcopc)).mp hd
  obtain ⟨x, hxS, hrx⟩ := hr.prime.exists_mem_finset_dvd hdS
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hS x hxS).1).mp hrx]

private theorem child_mem_S_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hp : p ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hd : r ∣ p + 1) : r ∈ S :=
  mem_S_of_dvd_lhs_multi hS hbal hr hr2 hrc
    (dvd_mul_of_dvd_right ((by rwa [add_comm] : r ∣ 1 + p).trans
      (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _)

private theorem child_inj_multi {a c r p p' : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hp : p ∈ S) (hp' : p' ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ p + 1) (hd' : r ∣ p' + 1) : p = p' := by
  by_contra hne
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  apply dvd_mul_of_dvd_right
  have h1 : r ∣ 1 + p := by rwa [add_comm]
  have h2 : r ∣ 1 + p' := by rwa [add_comm]
  have hp'E : p' ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hp'⟩
  have hprod : (1 + p) * (1 + p') ∣ ∏ x ∈ S, (1 + x) := by
    rw [← Finset.mul_prod_erase S (fun x => 1 + x) hp]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun x => 1 + x) hp'E)
  rw [pow_two]
  exact (mul_dvd_mul h1 h2).trans hprod

private theorem seed_disjoint_child_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hseed : r ∣ 2 ^ a + 1) (hp : p ∈ S) :
    ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  have h1 : r ∣ (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    dvd_mul_of_dvd_left hseed _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

private theorem core_leaf_prod_dvd_c {a c : ℕ} {S Lc : Finset ℕ} {g : ℕ → ℕ}
    (hLc_sub : Lc ⊆ S) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hLc : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1) :
    ∏ r ∈ Lc, g r ∣ c := by
  have hdvd_shift : ∏ r ∈ Lc, g r ∣ ∏ p ∈ S, (1 + p) := by
    have h1 : ∏ r ∈ Lc, g r ∣ ∏ r ∈ Lc, (1 + r) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun r hr => by rw [add_comm]; exact (hLc r hr).2.2.2
    exact h1.trans (Finset.prod_dvd_prod_of_subset Lc S (fun p => 1 + p) hLc_sub)
  have hdvd_lhs : ∏ r ∈ Lc, g r ∣
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ p ∈ S, (1 + p) :=
    dvd_mul_of_dvd_right hdvd_shift _
  rw [hbal] at hdvd_lhs
  have hcop2 : Nat.Coprime (∏ r ∈ Lc, g r) (2 ^ (a + 1)) :=
    Nat.coprime_prod_left_iff.mpr fun r hr =>
      ((Nat.coprime_primes (hLc r hr).1 Nat.prime_two).mpr (hLc r hr).2.1).pow_right _
  have hcopS : Nat.Coprime (∏ r ∈ Lc, g r) (∏ p ∈ S, p) :=
    Nat.coprime_prod_left_iff.mpr fun r hr =>
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        (Nat.coprime_primes (hLc r hr).1 (hS p hp).1).mpr fun heq =>
          (hS p hp).2.2 (heq ▸ (hLc r hr).2.2.1)
  have hrearr : 2 ^ (a + 1) * c * ∏ p ∈ S, p = c * (2 ^ (a + 1) * ∏ p ∈ S, p) := by ring
  rw [hrearr] at hdvd_lhs
  exact (Nat.Coprime.dvd_mul_right (hcop2.mul_right hcopS)).mp hdvd_lhs

private theorem fiber_card_le_fac {c q : ℕ} {Lc : Finset ℕ} {g : ℕ → ℕ}
    (hc0 : c ≠ 0) (hq : q.Prime) (hdvd : ∏ r ∈ Lc, g r ∣ c) :
    (Lc.filter (fun r => g r = q)).card ≤ c.factorization q := by
  have hsub : Lc.filter (fun r => g r = q) ⊆ Lc := Finset.filter_subset _ _
  have hqpow : q ^ (Lc.filter (fun r => g r = q)).card ∣ ∏ r ∈ Lc, g r := by
    have h1 : ∏ r ∈ Lc.filter (fun r => g r = q), g r = q ^ (Lc.filter (fun r => g r = q)).card := by
      rw [Finset.prod_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2), Finset.prod_const]
    rw [← h1]
    exact Finset.prod_dvd_prod_of_subset _ _ g hsub
  exact (hq.pow_dvd_iff_le_factorization hc0).mp (hqpow.trans hdvd)

private theorem multi_balance_rat {a c : ℕ} {S : Finset ℕ} (hc0 : c ≠ 0)
    (hpos : ∀ p ∈ S, 0 < p)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    ((1 + 1 / (2 : ℚ) ^ a) *
      ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 2 := by
  have hcast : ((2 : ℚ) ^ a + 1) *
      (∏ q ∈ c.primeFactors, (1 + (q : ℚ) ^ c.factorization q)) *
      (∏ p ∈ S, (1 + (p : ℚ))) = (2 : ℚ) ^ (a + 1) * (c : ℚ) * ∏ p ∈ S, (p : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) hbal
    push_cast at h
    exact h
  have hprodS_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have eprodS : ∏ p ∈ S, (1 + 1 / (p : ℚ)) =
      (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp
    ring
  have hcfac : (c : ℚ) = ∏ q ∈ c.primeFactors, (q : ℚ) ^ c.factorization q := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.prod_factorization_pow_eq_self hc0).symm
    push_cast at h
    exact h
  have eprodC : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) =
      (∏ q ∈ c.primeFactors, (1 + (q : ℚ) ^ c.factorization q)) / (c : ℚ) := by
    rw [hcfac, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos.ne'
    field_simp
    ring
  have hcpos : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [eprodS, eprodC]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem S_abund_multi {a c : ℕ} {S T : Finset ℕ} (hc0 : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hsub : T ⊆ S) : ∏ p ∈ T, (1 + p) < 2 * ∏ p ∈ T, p := by
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hEq := multi_balance_rat hc0 hpos hbal
  have hT_le_S : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun p _ => by positivity) fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
  have hgt1 : (1 : ℚ) < (1 + 1 / (2 : ℚ) ^ a) *
      ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) := by
    have h1 : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := by
      have : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
      linarith
    have h2 : (1 : ℚ) ≤ ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) :=
      Finset.one_le_prod fun q _ => by
        have : (0 : ℚ) ≤ 1 / ((q : ℚ) ^ c.factorization q) := by positivity
        linarith
    nlinarith
  have hS_pos : (0 : ℚ) < ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    Finset.prod_pos fun p hp => by
      have : (0 : ℚ) < 1 / (p : ℚ) := by
        have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
        positivity
      linarith
  have hT_lt2 : ∏ p ∈ T, (1 + 1 / (p : ℚ)) < 2 := by nlinarith
  have hT_pos : (0 : ℚ) < ∏ p ∈ T, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p (hsub hp)
  have eprodT : ∏ p ∈ T, (1 + 1 / (p : ℚ)) =
      (∏ p ∈ T, (1 + (p : ℚ))) / ∏ p ∈ T, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p (hsub hp)).ne'
    field_simp
    ring
  rw [eprodT, div_lt_iff₀ hT_pos] at hT_lt2
  have hcast : ((∏ p ∈ T, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ T, p : ℕ) : ℚ) := by
    push_cast
    exact hT_lt2
  exact_mod_cast hcast

end ModularAndBalance


section UnifiedQuadraticCollapse

private theorem quad_leaf_bound_q {q : ℕ} {P : Finset ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hP : ∀ r ∈ P, r.Prime ∧ (∃ i, r + 1 = q * 2 ^ i) ∧ r % 3 ≠ 2) :
    ∏ r ∈ P, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
      else 3 * (q : ℚ) / (3 * (q : ℚ) - 2) := by
  have hquad : ∀ r ∈ P, ∀ r' ∈ P, r < r' → 4 * r + 3 ≤ r' := by
    intro r hr r' hr' hlt
    obtain ⟨hrp, ⟨i, hi⟩, hr3⟩ := hP r hr
    obtain ⟨hr'p, ⟨j, hj⟩, hr'3⟩ := hP r' hr'
    have hqpos : 0 < q := hq.pos
    have hij : i < j := by
      by_contra hle
      have hpow : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_left q hpow
      omega
    have hr_gt3 : 3 < r := by
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        rw [hi0, pow_zero, mul_one] at hi
        have h2 := two_dvd_succ_of_prime_ne_two hrp (by intro h2; rw [h2] at hi; omega)
        have hqodd : q % 2 = 1 := by
          rcases hq.eq_two_or_odd with h | h <;> omega
        omega
      have : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi1
        simpa using this
      have := Nat.mul_le_mul_left q this
      omega
    have hr_mod1 : r % 3 = 1 := by
      have h3n : r % 3 ≠ 0 := fun h0 => by
        have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp h3r
        omega
      omega
    have hij2 : i + 2 ≤ j := by
      by_contra hlt2
      have hjeq : j = i + 1 := by omega
      rw [hjeq, pow_succ] at hj
      have hr'eq : r' + 1 = 2 * (r + 1) := by linarith
      have hr'0 : r' % 3 = 0 := by omega
      have h3r' : 3 ∣ r' := Nat.dvd_of_mod_eq_zero hr'0
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hr'p).mp h3r'
      omega
    have h4pow : 4 * 2 ^ i ≤ 2 ^ j := by
      calc 4 * 2 ^ i = 2 ^ (i + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij2
    have := Nat.mul_le_mul_left q h4pow
    linarith
  have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
  split_ifs with hq1
  · have hge : ∀ r ∈ P, 2 * q - 1 ≤ r := by
      intro r hr
      obtain ⟨hrp, ⟨i, hi⟩, _⟩ := hP r hr
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        rw [hi0, pow_zero, mul_one] at hi
        have h2 := two_dvd_succ_of_prime_ne_two hrp (by intro h2; rw [h2] at hi; omega)
        have hqodd : q % 2 = 1 := by
          rcases hq.eq_two_or_odd with h | h <;> omega
        omega
      have h2pow : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi1
        simpa using this
      have := Nat.mul_le_mul_left q h2pow
      omega
    have htb := quad_tail_bound P.card P (2 * q - 1) rfl (by omega) hge hquad
    have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at htb
    have heq : (3 * (2 * (q : ℚ) - 1) + 3) / (3 * (2 * (q : ℚ) - 1) - 5) =
        3 * (q : ℚ) / (3 * (q : ℚ) - 4) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rwa [heq] at htb
  · have hge : ∀ r ∈ P, 4 * q - 1 ≤ r := by
      intro r hr
      obtain ⟨hrp, ⟨i, hi⟩, hr3⟩ := hP r hr
      have hq2 : q % 3 = 2 := by
        have h3n : q % 3 ≠ 0 := fun h0 => by
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.dvd_of_mod_eq_zero h0)
          omega
        omega
      have hi2 : 2 ≤ i := by
        by_contra hlt2
        interval_cases i
        · rw [pow_zero, mul_one] at hi
          have h2 := two_dvd_succ_of_prime_ne_two hrp (by intro h2; rw [h2] at hi; omega)
          have hqodd : q % 2 = 1 := by
            rcases hq.eq_two_or_odd with h | h <;> omega
          omega
        · rw [pow_one] at hi
          have hr0 : r % 3 = 0 := by omega
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp (Nat.dvd_of_mod_eq_zero hr0)
          omega
      have h4pow : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi2
        simpa using this
      have := Nat.mul_le_mul_left q h4pow
      omega
    have htb := quad_tail_bound P.card P (4 * q - 1) rfl (by omega) hge hquad
    have hcast : ((4 * q - 1 : ℕ) : ℚ) = 4 * (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at htb
    have heq : (3 * (4 * (q : ℚ) - 1) + 3) / (3 * (4 * (q : ℚ) - 1) - 5) =
        3 * (q : ℚ) / (3 * (q : ℚ) - 2) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rwa [heq] at htb

private theorem fiber_quad_bound_q {c q : ℕ} {Lc : Finset ℕ} {g : ℕ → ℕ}
    (hc0 : c ≠ 0) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hLc : ∀ r ∈ Lc, r.Prime ∧ r ≠ 2 ∧ g r ∣ r + 1 ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ r + 1 → g r ≤ d))
    (hdvd : ∏ r ∈ Lc, g r ∣ c) :
    ∏ r ∈ Lc.filter (fun r => g r = q), (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
       else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
      (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) := by
  classical
  set F := Lc.filter (fun r => g r = q)
  set P := F.filter (fun r => ∃ i, r + 1 = q * 2 ^ i)
  set Q := F.filter (fun r => ¬ ∃ i, r + 1 = q * 2 ^ i)
  have hsplit : ∏ r ∈ F, (((r : ℚ) + 1) / ((r : ℚ) - 1)) =
      (∏ r ∈ P, (((r : ℚ) + 1) / ((r : ℚ) - 1))) *
      (∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1))) :=
    (Finset.prod_filter_mul_prod_filter_not F (fun r => ∃ i, r + 1 = q * 2 ^ i)
      (fun r => ((r : ℚ) + 1) / ((r : ℚ) - 1))).symm
  have hP_le : ∏ r ∈ P, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
      else 3 * (q : ℚ) / (3 * (q : ℚ) - 2) := by
    apply quad_leaf_bound_q hq hq5
    intro r hr
    have hrF := (Finset.mem_filter.mp hr).1
    have hpow := (Finset.mem_filter.mp hr).2
    have hrLc := (Finset.mem_filter.mp hrF).1
    have hgr := (Finset.mem_filter.mp hrF).2
    obtain ⟨hrp, _, _, hmin⟩ := hLc r hrLc
    refine ⟨hrp, hpow, ?_⟩
    intro hr3
    have h3d : 3 ∣ r + 1 := by omega
    have := hmin 3 (by norm_num) (by norm_num) h3d
    omega
  have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
  have hQ_le : ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      ((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q := by
    have hstep : ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
        ∏ _r ∈ Q, ((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) := by
      refine Finset.prod_le_prod (fun r hr => ?_) fun r hr => ?_
      · have hrp := (hLc r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
        have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hrp.two_le
        exact div_nonneg (by linarith) (by linarith)
      · have hrF := (Finset.mem_filter.mp hr).1
        have hnotpow := (Finset.mem_filter.mp hr).2
        have hrLc := (Finset.mem_filter.mp hrF).1
        have hgr := (Finset.mem_filter.mp hrF).2
        obtain ⟨hrp, hr2, hgd, hmin⟩ := hLc r hrLc
        have h2d := two_dvd_succ_of_prime_ne_two hrp hr2
        have hqd : q ∣ r + 1 := hgr ▸ hgd
        have hminq : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ r + 1 → q ≤ d := fun d hd hd2 hdd =>
          hgr ▸ hmin d hd hd2 hdd
        have h2qq : 2 * q * q ≤ r + 1 := by
          rcases child_cases_self (Nat.succ_ne_zero r) h2d hq (by omega) hqd hminq with hpow | hge
          · exact absurd hpow hnotpow
          · exact hge
        have h2qq' : 2 * (q : ℚ) ^ 2 ≤ (r : ℚ) + 1 := by
          have : (2 * q * q : ℕ) ≤ r + 1 := h2qq
          have hcast : ((2 * q * q : ℕ) : ℚ) ≤ ((r + 1 : ℕ) : ℚ) := by exact_mod_cast this
          push_cast at hcast
          nlinarith
        rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
    rw [Finset.prod_const] at hstep
    have hcard : Q.card ≤ c.factorization q :=
      (Finset.card_le_card (Finset.filter_subset _ F)).trans (fiber_card_le_fac hc0 hq hdvd)
    have hbase : (1 : ℚ) ≤ (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1) := by
      rw [one_le_div (by nlinarith)]; linarith
    exact hstep.trans (pow_le_pow_right₀ hbase hcard)
  have hQ_pos : (0 : ℚ) ≤ ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
    Finset.prod_nonneg fun r hr => by
      have hrp := (hLc r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
      have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hrp.two_le
      exact div_nonneg (by linarith) (by linarith)
  have hP_rhs_pos : (0 : ℚ) ≤
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
       else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) := by
    split_ifs <;> exact div_nonneg (by linarith) (by linarith)
  rw [hsplit]
  exact mul_le_mul hP_le hQ_le hQ_pos hP_rhs_pos

private theorem graham_not3_of_beta {c a : ℕ} {S : Finset ℕ} {g : ℕ → ℕ} {β : ℕ → ℚ}
    {M_bound : ℚ}
    (hc_odd : Odd c) (h3c : ¬ 3 ∣ c)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hg : ∀ p : ℕ, g p ∣ p + 1 ∧ (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ p + 1 → g p ≤ d))
    (hβ_base : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p)
    (hβ_step : ∀ p ∈ S, g p ∈ S → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p))
    (hβ_Lc : ∀ r ∈ S, g r ∉ S → g r ≠ 1 → β r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1))
    (hM : ∏ r ∈ S.filter (fun r => g r ∉ S ∧ g r = 1), β r ≤ M_bound) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * M_bound *
      ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
         else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
  have hc0 : c ≠ 0 := by rintro rfl; obtain ⟨m, hm⟩ := hc_odd; omega
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hlt : ∀ p ∈ S, g p ∈ S → g p < p := by
    intro p hp hgp
    have h2 : 2 * g p ≤ p + 1 := two_mul_le (hS _ hgp).1 (hS _ hgp).2.1 (hS p hp).1 (hS p hp).2.1 (hg p).1
    have hgp3 : 3 ≤ g p := by have := (hS _ hgp).1.two_le; have := (hS _ hgp).2.1; omega
    omega
  have hinj : ∀ p ∈ S, ∀ p' ∈ S, g p ∈ S → g p = g p' → p = p' := by
    intro p hp p' hp' hgp heq
    exact child_inj_multi hS hbal hp hp' (hS _ hgp).1 (hS _ hgp).2.1 (hS _ hgp).2.2
      (hg p).1 (heq ▸ (hg p').1)
  have hpb := path_bound g β S.card S rfl hpos hlt hinj hβ_base hβ_step
  set L := S.filter (fun r => g r ∉ S)
  set LM := S.filter (fun r => g r ∉ S ∧ g r = 1)
  set Lc := S.filter (fun r => g r ∉ S ∧ g r ≠ 1)
  have hLM_eq : L.filter (fun r => g r = 1) = LM := by
    ext r; simp [L, LM, and_assoc]
  have hLc_eq : L.filter (fun r => g r ≠ 1) = Lc := by
    ext r; simp [L, Lc, and_assoc]
  have hL_split : ∏ r ∈ L, β r = (∏ r ∈ LM, β r) * (∏ r ∈ Lc, β r) := by
    rw [← hLM_eq, ← hLc_eq]
    exact (Finset.prod_filter_mul_prod_filter_not L (fun r => g r = 1) β).symm
  have hLc_sub : Lc ⊆ S := fun r hr => (Finset.mem_filter.mp hr).1
  have hLc_core : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1 := by
    intro r hr
    obtain ⟨hrS, hgnS, hg1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hgp, hg2⟩ := (hg r).2.2.1 hg1
    refine ⟨hgp, hg2, ?_, (hg r).1⟩
    by_contra hnc
    exact hgnS (child_mem_S_multi hS hbal hrS hgp hg2 hnc (hg r).1)
  have hdvd_c : ∏ r ∈ Lc, g r ∣ c := core_leaf_prod_dvd_c hLc_sub hS hbal hLc_core
  have hβ_pos : ∀ r ∈ S, 0 ≤ β r := fun r hr => by
    have : (0 : ℚ) ≤ 1 + 1 / (r : ℚ) := by positivity
    linarith [hβ_base r hr]
  have hLc_le_B : ∏ r ∈ Lc, β r ≤ ∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
    Finset.prod_le_prod (fun r hr => hβ_pos r (hLc_sub hr)) fun r hr => by
      obtain ⟨hrS, hgnS, hg1⟩ := Finset.mem_filter.mp hr
      exact hβ_Lc r hrS hgnS hg1
  have hmap : ∀ r ∈ Lc, g r ∈ c.primeFactors := fun r hr =>
    Nat.mem_primeFactors.mpr ⟨(hLc_core r hr).1, (hLc_core r hr).2.2.1, hc0⟩
  have hLc_fiber : ∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1)) =
      ∏ q ∈ c.primeFactors, ∏ r ∈ Lc.filter (fun r => g r = q), (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
    (Finset.prod_fiberwise_of_maps_to hmap (fun r => ((r : ℚ) + 1) / ((r : ℚ) - 1))).symm
  have hLc_info : ∀ r ∈ Lc, r.Prime ∧ r ≠ 2 ∧ g r ∣ r + 1 ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ r + 1 → g r ≤ d) := fun r hr =>
    ⟨(hS r (hLc_sub hr)).1, (hS r (hLc_sub hr)).2.1, (hg r).1, (hg r).2.2.2⟩
  have hLc_bound : ∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      ∏ q ∈ c.primeFactors,
        ((if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
          else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
         (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
    rw [hLc_fiber]
    refine Finset.prod_le_prod (fun q _ => Finset.prod_nonneg fun r hr => ?_) fun q hq => ?_
    · have hrp := (hS r (hLc_sub (Finset.mem_filter.mp hr).1)).1
      have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hrp.two_le
      exact div_nonneg (by linarith) (by linarith)
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hq2 : q ≠ 2 := by
        rintro rfl
        obtain ⟨m, hm⟩ := hc_odd
        obtain ⟨t, ht⟩ := hqd
        omega
      have hq3 : q ≠ 3 := fun h => h3c (h ▸ hqd)
      have hq5 : 5 ≤ q := by
        have := hqp.two_le
        by_contra hlt5
        interval_cases q <;> first | omega | norm_num at hqp
      exact fiber_quad_bound_q hc0 hqp hq5 hLc_info hdvd_c
  have hLc_total : ∏ r ∈ Lc, β r ≤
      ∏ q ∈ c.primeFactors,
        ((if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
          else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
         (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) :=
    hLc_le_B.trans hLc_bound
  have hLM_pos : (0 : ℚ) ≤ ∏ r ∈ LM, β r :=
    Finset.prod_nonneg fun r hr => hβ_pos r (Finset.mem_filter.mp hr).1
  have hLc_pos : (0 : ℚ) ≤ ∏ r ∈ Lc, β r :=
    Finset.prod_nonneg fun r hr => hβ_pos r (hLc_sub hr)
  have hM_pos : (0 : ℚ) ≤ M_bound := hLM_pos.trans hM
  have hS_le : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
      M_bound * ∏ q ∈ c.primeFactors,
        ((if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
          else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
         (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
    calc ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ r ∈ L, β r := hpb
      _ = (∏ r ∈ LM, β r) * (∏ r ∈ Lc, β r) := hL_split
      _ ≤ M_bound * _ := mul_le_mul hM hLc_total hLc_pos hM_pos
  have hEq := multi_balance_rat hc0 hpos hbal
  have hpref_pos : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) *
      ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have hcomb : (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      (∏ q ∈ c.primeFactors,
        ((if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
          else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
         (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))) =
      ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
         else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun _ _ => by ring
  calc (2 : ℚ)
      = ((1 + 1 / (2 : ℚ) ^ a) *
          ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
          ∏ p ∈ S, (1 + 1 / (p : ℚ)) := hEq.symm
    _ ≤ ((1 + 1 / (2 : ℚ) ^ a) *
          ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
          (M_bound * ∏ q ∈ c.primeFactors,
            ((if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
              else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
             (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))) :=
        mul_le_mul_of_nonneg_left hS_le hpref_pos
    _ = (1 + 1 / (2 : ℚ) ^ a) * M_bound *
          ((∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
           (∏ q ∈ c.primeFactors,
            ((if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
              else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
             (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)))) := by ring
    _ = (1 + 1 / (2 : ℚ) ^ a) * M_bound *
          ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
            (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
             else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by rw [hcomb]

private theorem mersenne_tail_le {Q : Finset ℕ}
    (hQ : ∀ r ∈ Q, 8191 ≤ r ∧ ∃ k, r + 1 = 2 ^ k) :
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ 2048 / 2047 := by
  have hdbl : ∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 2 * r + 1 ≤ r' := by
    intro r hr r' hr' hlt
    obtain ⟨_, i, hi⟩ := hQ r hr
    obtain ⟨_, j, hj⟩ := hQ r' hr'
    have hij : i + 1 ≤ j := by
      by_contra hle
      have : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hpow : 2 * 2 ^ i ≤ 2 ^ j := by
      calc 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij
    omega
  exact (tail_bound Q.card Q 8191 rfl (by norm_num) (fun r hr => (hQ r hr).1) hdbl).trans (by norm_num)

private theorem g_eq_one_of_pow_two {g : ℕ → ℕ} {p k : ℕ}
    (hg : g p ∣ p + 1 ∧ (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2))
    (hpow : p + 1 = 2 ^ k) : g p = 1 := by
  by_contra hne
  obtain ⟨hgp, hg2⟩ := hg.2 hne
  exact hg2 ((Nat.prime_dvd_prime_iff_eq hgp Nat.prime_two).mp
    (Nat.Prime.dvd_of_dvd_pow hgp (hpow ▸ hg.1)))

private theorem graham_not3_unif {c a p₀ : ℕ} {S : Finset ℕ} {b3 : ℚ}
    (hc_odd : Odd c) (h3c : ¬ 3 ∣ c)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (h3branch : (b3 = 4 / 3 ∧ p₀ = 0 ∧ ∀ p ∈ S, ¬ 3 ∣ p + 1) ∨
      (b3 = 56 / 41 ∧ p₀ ∈ S ∧ p₀ ∣ 2 ^ a + 1 ∧ p₀ % 3 = 2 ∧ 41 ≤ p₀)) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) *
      (b3 * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
        (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
        (if 127 ∣ c then (1 : ℚ) else 127 / 126) * (2048 / 2047)) *
      ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
         else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
  obtain ⟨g, hg⟩ := exists_minOddFac
  let β : ℕ → ℚ := fun p =>
    if p = 3 then b3
    else if p = p₀ then 42 / 41
    else if p = 7 then 64 / 51
    else if p = 13 then 56 / 51
    else if p = 31 then 256 / 243
    else if p = 61 then 248 / 243
    else if p = 127 then 127 / 126
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hb3_ge : (4 / 3 : ℚ) ≤ b3 := by rcases h3branch with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hp0_ne_small : p₀ ≠ 3 ∧ p₀ ≠ 7 ∧ p₀ ≠ 13 ∧ p₀ ≠ 31 ∧ p₀ ≠ 61 ∧ p₀ ≠ 127 := by
    rcases h3branch with ⟨_, rfl, _⟩ | ⟨_, _, _, hmod, h41⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hβ3 : β 3 = b3 := by simp [β]
  have hβp0 : β p₀ = 42 / 41 := by simp [β, hp0_ne_small.1]
  have hβ7 : β 7 = 64 / 51 := by simp [β, hp0_ne_small.2.1.symm]
  have hβ13 : β 13 = 56 / 51 := by simp [β, hp0_ne_small.2.2.1.symm]
  have hβ31 : β 31 = 256 / 243 := by simp [β, hp0_ne_small.2.2.2.1.symm]
  have hβ61 : β 61 = 248 / 243 := by simp [β, hp0_ne_small.2.2.2.2.1.symm]
  have hβ127 : β 127 = 127 / 126 := by simp [β, hp0_ne_small.2.2.2.2.2.symm]
  have hgp0 : ∀ p ∈ S, p = p₀ → g p = 3 := by
    intro p hp rfl
    rcases h3branch with ⟨_, h0, _⟩ | ⟨_, _, _, hmod, _⟩
    · have := (hS p hp).1.pos; omega
    · have h3d : 3 ∣ p + 1 := by omega
      have hle : g p ≤ 3 := (hg p).2.2.2 3 (by norm_num) (by norm_num) h3d
      have hne1 : g p ≠ 1 := fun h1 => by
        obtain ⟨k, hk⟩ := (hg p).2.1 h1
        have : 3 ∣ 2 ^ k := hk ▸ h3d
        have h32 : 3 ∣ 2 := (Nat.Prime.dvd_of_dvd_pow (by norm_num) this)
        omega
      obtain ⟨hgp, hg2⟩ := (hg p).2.2.1 hne1
      have := hgp.two_le
      omega
  have hβ_base : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p := by
    intro p hp
    have hp2 : 2 ≤ p := (hS p hp).1.two_le
    dsimp [β]
    split_ifs with h3 hp0 h7 h13 h31 h61 h127
    · subst h3; linarith
    · subst hp0
      rcases h3branch with ⟨_, h0, _⟩ | ⟨_, _, _, _, h41⟩
      · omega
      · have h41' : (41 : ℚ) ≤ p := by exact_mod_cast h41
        have : (1 : ℚ) / p ≤ 1 / 41 := one_div_le_one_div_of_le (by norm_num) h41'
        linarith
    · subst h7; norm_num
    · subst h13; norm_num
    · subst h31; norm_num
    · subst h61; norm_num
    · subst h127; norm_num
    · exact one_add_le_B hp2
  have hβ_le_B : ∀ p ∈ S, p ≠ 3 → p ≠ p₀ → p ≠ 7 → p ≠ 31 → p ≠ 127 →
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p _ h3 hp0 h7 h31 h127
    dsimp [β]
    rw [if_neg h3, if_neg hp0, if_neg h7, if_neg h31, if_neg h127]
    split_ifs with h13 h61
    · subst h13; norm_num
    · subst h61; norm_num
    · exact le_rfl
  have hβ_step : ∀ p ∈ S, g p ∈ S → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p) := by
    intro p hp hgp
    have hp_prime := (hS p hp).1
    have hp_ne2 := (hS p hp).2.1
    have hgp_ne1 : g p ≠ 1 := fun h1 => by have := (hS _ hgp).1.two_le; omega
    have hgp_prime := (hS _ hgp).1
    have hgp_ne2 := (hS _ hgp).2.1
    have hgp_nc := (hS _ hgp).2.2
    have hp_ne3 : p ≠ 3 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 3).1, (hg 3).2.2.1⟩ (by norm_num : 3 + 1 = 2 ^ 2))
    have hp_ne7 : p ≠ 7 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 7).1, (hg 7).2.2.1⟩ (by norm_num : 7 + 1 = 2 ^ 3))
    have hp_ne31 : p ≠ 31 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 31).1, (hg 31).2.2.1⟩ (by norm_num : 31 + 1 = 2 ^ 5))
    have hp_ne127 : p ≠ 127 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 127).1, (hg 127).2.2.1⟩ (by norm_num : 127 + 1 = 2 ^ 7))
    by_cases hg3 : g p = 3
    · rcases h3branch with ⟨_, _, hno3⟩ | ⟨hb3eq, hp0S, _, hmod, _⟩
      · exact absurd (hg3 ▸ (hg p).1) (hno3 p hp)
      · have hp_eq : p = p₀ := child_inj_multi hS hbal hp hp0S (by norm_num) (by norm_num) h3c
          (hg3 ▸ (hg p).1) (by omega)
        subst hp_eq
        rw [hg3, hβ3, hβp0, hb3eq]
        norm_num
    · have hp_nep0 : p ≠ p₀ := fun h => hg3 (hgp0 p hp h)
      by_cases hgp0' : g p = p₀
      · rcases h3branch with ⟨_, h0, _⟩ | ⟨_, hp0S, hseed, _, _⟩
        · have := hgp_prime.pos; omega
        · exact absurd (hgp0' ▸ (hg p).1)
            (seed_disjoint_child_multi hS hbal (hS _ hp0S).1 (hS _ hp0S).2.1 (hS _ hp0S).2.2 hseed hp)
      · by_cases hg7 : g p = 7
        · rw [hg7, hβ7]
          by_cases hp13 : p = 13
          · subst hp13; rw [hβ13]; norm_num
          · have h3n : ¬ 3 ∣ p + 1 := fun h => by
              have := (hg p).2.2.2 3 (by norm_num) (by norm_num) h; omega
            have h5n : ¬ 5 ∣ p + 1 := fun h => by
              have := (hg p).2.2.2 5 (by norm_num) (by norm_num) h; omega
            have h49n : ¬ 7 ^ 2 ∣ p + 1 :=
              no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) (hg7 ▸ hgp_nc) hp
            have hp181 := R7_basic hp_prime (hg7 ▸ (hg p).1) h3n h5n h49n hp13
            exact step_ge (by norm_num) hp181
              (hβ_le_B p hp hp_ne3 hp_nep0 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
        · by_cases hg13' : g p = 13
          · rw [hg13', hβ13]
            have hp103 := R13_basic hp_prime (hg13' ▸ (hg p).1) (fun r hr hr2 hrd =>
              hg13' ▸ (hg p).2.2.2 r hr hr2 hrd)
            exact step_ge (by norm_num) hp103
              (hβ_le_B p hp hp_ne3 hp_nep0 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
          · by_cases hg31 : g p = 31
            · rw [hg31, hβ31]
              by_cases hp61 : p = 61
              · subst hp61; rw [hβ61]; norm_num
              · have hp991 := R31_no61 hp_prime (hg31 ▸ (hg p).1) hp61 (fun r hr hr2 hrd =>
                  hg31 ▸ (hg p).2.2.2 r hr hr2 hrd)
                exact step_ge (by norm_num) hp991
                  (hβ_le_B p hp hp_ne3 hp_nep0 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
            · by_cases hg61' : g p = 61
              · rw [hg61', hβ61]
                have hp487 := R61 hp_prime (hg61' ▸ (hg p).1) (fun r hr hr2 hrd =>
                  hg61' ▸ (hg p).2.2.2 r hr hr2 hrd)
                exact step_ge (by norm_num) hp487
                  (hβ_le_B p hp hp_ne3 hp_nep0 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
              · by_cases hg127 : g p = 127
                · rw [hg127, hβ127]
                  have hp32257 := R127 hp_prime (hg127 ▸ (hg p).1) (fun r hr hr2 hrd =>
                    hg127 ▸ (hg p).2.2.2 r hr hr2 hrd)
                  exact step_ge (by norm_num) hp32257
                    (hβ_le_B p hp hp_ne3 hp_nep0 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
                · have hβgp : β (g p) = ((g p : ℚ) + 1) / ((g p : ℚ) - 1) := by
                    dsimp [β]
                    rw [if_neg hg3, if_neg hgp0', if_neg hg7, if_neg hg13',
                      if_neg hg31, if_neg hg61', if_neg hg127]
                  rw [hβgp]
                  exact (mul_le_mul_of_nonneg_left
                    (hβ_le_B p hp hp_ne3 hp_nep0 hp_ne7 hp_ne31 hp_ne127) (by positivity)).trans
                    (B_step hgp_prime.two_le (two_mul_le hgp_prime hgp_ne2 hp_prime hp_ne2 (hg p).1))
  have hβ_Lc : ∀ r ∈ S, g r ∉ S → g r ≠ 1 → β r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
    intro r hr hgnS hgn1
    have hr3 : r ≠ 3 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 3).1, (hg 3).2.2.1⟩ (by norm_num : 3 + 1 = 2 ^ 2))
    have hr7 : r ≠ 7 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 7).1, (hg 7).2.2.1⟩ (by norm_num : 7 + 1 = 2 ^ 3))
    have hr31 : r ≠ 31 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 31).1, (hg 31).2.2.1⟩ (by norm_num : 31 + 1 = 2 ^ 5))
    have hr127 : r ≠ 127 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 127).1, (hg 127).2.2.1⟩ (by norm_num : 127 + 1 = 2 ^ 7))
    have hrp0 : r ≠ p₀ := fun h => by
      have h3r : g r = 3 := hgp0 r hr h
      have h3S : 3 ∈ S := child_mem_S_multi hS hbal hr (by norm_num) (by norm_num) h3c (h3r ▸ (hg r).1)
      exact hgnS (h3r ▸ h3S)
    exact hβ_le_B r hr hr3 hrp0 hr7 hr31 hr127
  set LM := S.filter (fun r => g r ∉ S ∧ g r = 1)
  have hM : ∏ r ∈ LM, β r ≤ b3 * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
      (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
      (if 127 ∣ c then (1 : ℚ) else 127 / 126) * (2048 / 2047) := by
    have hsplit : ∏ r ∈ LM, β r =
        (∏ r ∈ LM.filter (fun r => r < 8191), β r) *
        (∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r) :=
      (Finset.prod_filter_mul_prod_filter_not LM (fun r => r < 8191) β).symm
    have htail : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤ 2048 / 2047 := by
      have hcongr : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r =
          ∏ r ∈ LM.filter (fun r => ¬ r < 8191), (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrge : 8191 ≤ r := by have := (Finset.mem_filter.mp hr).2; omega
        have hrLM := (Finset.mem_filter.mp hr).1
        have hrS := (Finset.mem_filter.mp hrLM).1
        have hrp0 : r ≠ p₀ := fun h => by
          have := hgp0 r hrS h
          have := (Finset.mem_filter.mp hrLM).2.2
          omega
        dsimp [β]
        rw [if_neg (by omega), if_neg hrp0, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hcongr]
      exact mersenne_tail_le fun r hr => by
        have hrge : 8191 ≤ r := by have := (Finset.mem_filter.mp hr).2; omega
        have hrLM := (Finset.mem_filter.mp hr).1
        exact ⟨hrge, (hg r).2.1 (Finset.mem_filter.mp hrLM).2.2⟩
    let Bset : Finset ℕ := (if 7 ∣ c then ∅ else {7}) ∪ (if 31 ∣ c then ∅ else {31}) ∪
      (if 127 ∣ c then ∅ else {127}) ∪ {3}
    have hsub_small : LM.filter (fun r => r < 8191) ⊆ Bset := by
      intro r hr
      have hlt := (Finset.mem_filter.mp hr).2
      have hrLM := (Finset.mem_filter.mp hr).1
      have hrS := (Finset.mem_filter.mp hrLM).1
      obtain ⟨k, hk⟩ := (hg r).2.1 (Finset.mem_filter.mp hrLM).2.2
      rcases mersenne_small (hS r hrS).1 hk hlt with rfl | rfl | rfl | rfl
      · simp [Bset]
      · have h7nc := (hS 7 hrS).2.2; simp [Bset, h7nc]
      · have h31nc := (hS 31 hrS).2.2; simp [Bset, h31nc]
      · have h127nc := (hS 127 hrS).2.2; simp [Bset, h127nc]
    have hβ_ge1 : ∀ r ∈ Bset, (1 : ℚ) ≤ β r := by
      intro r hr
      have : r = 3 ∨ r = 7 ∨ r = 31 ∨ r = 127 := by
        dsimp [Bset] at hr
        split_ifs at hr <;> simp at hr <;> omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [hβ3]; linarith
      · rw [hβ7]; norm_num
      · rw [hβ31]; norm_num
      · rw [hβ127]; norm_num
    have hsmall_le : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ ∏ r ∈ Bset, β r :=
      Finset.prod_le_prod_of_subset_of_one_le hsub_small
        (fun r hr => le_trans (by norm_num) (hβ_ge1 r (hsub_small hr))) (fun r hr _ => hβ_ge1 r hr)
    have hBset_eq : ∏ r ∈ Bset, β r =
        b3 * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
        (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
        (if 127 ∣ c then (1 : ℚ) else 127 / 126) := by
      dsimp [Bset]
      by_cases h7c : 7 ∣ c <;> by_cases h31c : 31 ∣ c <;> by_cases h127c : 127 ∣ c <;>
        simp [h7c, h31c, h127c, hβ3, hβ7, hβ31, hβ127] <;> ring
    have htail_pos : (0 : ℚ) ≤ ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r :=
      Finset.prod_nonneg fun r hr => by
        have hrS := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have : (0 : ℚ) ≤ 1 + 1 / (r : ℚ) := by positivity
        linarith [hβ_base r hrS]
    have hBset_pos : (0 : ℚ) ≤ ∏ r ∈ Bset, β r :=
      Finset.prod_nonneg fun r hr => le_trans (by norm_num) (hβ_ge1 r hr)
    rw [hsplit, ← hBset_eq]
    exact mul_le_mul hsmall_le htail htail_pos hBset_pos
  exact graham_not3_of_beta hc_odd h3c hS hbal hg hβ_base hβ_step hβ_Lc hM

private theorem graham_2mod4_not35 {c a : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (h3c : ¬ 3 ∣ c) (h5c : ¬ 5 ∣ c) (h4 : a % 4 = 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) *
      (if 7 ∣ c then (266338304 : ℚ) / 156687615 else 8388608 / 4206585) *
      ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
         else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
  have hc0 : c ≠ 0 := by rintro rfl; obtain ⟨m, hm⟩ := hc_odd; omega
  have h5seed : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_of_mod4_eq2 h4
  have h5S : 5 ∈ S := mem_S_of_dvd_lhs_multi hS hbal (by norm_num) (by norm_num) h5c
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5seed _) _)
  have h3S : 3 ∈ S := child_mem_S_multi hS hbal h5S (by norm_num) (by norm_num) h3c (by norm_num)
  have hno5 : ∀ p ∈ S, ¬ 5 ∣ p + 1 := fun p hp =>
    seed_disjoint_child_multi hS hbal (by norm_num) (by norm_num) h5c h5seed hp
  obtain ⟨g, hg⟩ := exists_minOddFac
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 8 / 5
    else if p = 5 then 6 / 5
    else if p = 7 then
      if 13 ∈ S then (if 103 ∈ S then 512 / 411 else 544 / 441) else 52 / 45
    else if p = 13 then
      if 103 ∈ S then 448 / 411 else 68 / 63
    else if p = 103 then 416 / 411
    else if p = 31 then 256 / 243
    else if p = 61 then 248 / 243
    else if p = 127 then 127 / 126
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ_base : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p := by
    intro p hp
    have hp2 : 2 ≤ p := (hS p hp).1.two_le
    dsimp [β]
    split_ifs with h3 h5 h7 h13s h103s h13 h103s' h103 h31 h61 h127 <;>
      first | (subst_vars; norm_num; done) | exact one_add_le_B hp2
  have hβ_le_B : ∀ p ∈ S, p ≠ 3 → p ≠ 5 → p ≠ 7 → p ≠ 31 → p ≠ 127 →
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p _ h3 h5 h7 h31 h127
    dsimp [β]
    rw [if_neg h3, if_neg h5, if_neg h7, if_neg h31, if_neg h127]
    split_ifs <;> (subst_vars; norm_num)
  have hβ_step : ∀ p ∈ S, g p ∈ S → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p) := by
    intro p hp hgp
    have hp_prime := (hS p hp).1
    have hp_ne2 := (hS p hp).2.1
    have hgp_ne1 : g p ≠ 1 := fun h1 => by have := (hS _ hgp).1.two_le; omega
    have hgp_prime := (hS _ hgp).1
    have hgp_ne2 := (hS _ hgp).2.1
    have hgp_nc := (hS _ hgp).2.2
    have hp_ne3 : p ≠ 3 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 3).1, (hg 3).2.2.1⟩ (by norm_num : 3 + 1 = 2 ^ 2))
    have hp_ne7 : p ≠ 7 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 7).1, (hg 7).2.2.1⟩ (by norm_num : 7 + 1 = 2 ^ 3))
    have hp_ne31 : p ≠ 31 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 31).1, (hg 31).2.2.1⟩ (by norm_num : 31 + 1 = 2 ^ 5))
    have hp_ne127 : p ≠ 127 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 127).1, (hg 127).2.2.1⟩ (by norm_num : 127 + 1 = 2 ^ 7))
    by_cases hg3 : g p = 3
    · have hp5 : p = 5 := child_inj_multi hS hbal hp h5S (by norm_num) (by norm_num) h3c
        (hg3 ▸ (hg p).1) (by norm_num)
      subst hp5; rw [hg3]; dsimp [β]; norm_num
    · have hp_ne5 : p ≠ 5 := fun h => by
        subst h
        have hle : g 5 ≤ 3 := (hg 5).2.2.2 3 (by norm_num) (by norm_num) (by norm_num)
        have := hgp_prime.two_le; omega
      by_cases hg5 : g p = 5
      · exact absurd (hg5 ▸ (hg p).1) (hno5 p hp)
      · by_cases hg7 : g p = 7
        · rw [hg7]
          by_cases hp13 : p = 13
          · subst hp13
            dsimp [β]
            by_cases h103 : 103 ∈ S <;> simp [hp, h103] <;> norm_num
          · have h3n : ¬ 3 ∣ p + 1 := fun h => by
              have := (hg p).2.2.2 3 (by norm_num) (by norm_num) h; omega
            have h5n : ¬ 5 ∣ p + 1 := hno5 p hp
            have h49n : ¬ 7 ^ 2 ∣ p + 1 :=
              no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) (hg7 ▸ hgp_nc) hp
            have hp181 := R7_basic hp_prime (hg7 ▸ (hg p).1) h3n h5n h49n hp13
            have hβ7_ge : (52 / 45 : ℚ) ≤ β 7 := by
              dsimp [β]; by_cases h13 : 13 ∈ S <;> by_cases h103 : 103 ∈ S <;>
                simp [h13, h103] <;> norm_num
            exact (step_ge (by norm_num) hp181
              (hβ_le_B p hp hp_ne3 hp_ne5 hp_ne7 hp_ne31 hp_ne127) (by norm_num)).trans hβ7_ge
        · by_cases hg13 : g p = 13
          · rw [hg13]
            by_cases hp103 : p = 103
            · subst hp103; dsimp [β]; simp [hp]; norm_num
            · have h169n : ¬ 13 ^ 2 ∣ p + 1 :=
                no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) (hg13 ▸ hgp_nc) hp
              have hp883 := R13_no103 hp_prime (hg13 ▸ (hg p).1) h169n hp103
                (fun r hr hr2 hrd => hg13 ▸ (hg p).2.2.2 r hr hr2 hrd)
              have hβ13_ge : (68 / 63 : ℚ) ≤ β 13 := by
                dsimp [β]; split_ifs <;> norm_num
              exact (step_ge (by norm_num) hp883
                (hβ_le_B p hp hp_ne3 hp_ne5 hp_ne7 hp_ne31 hp_ne127) (by norm_num)).trans hβ13_ge
          · by_cases hg103 : g p = 103
            · rw [hg103]
              have hβ103 : β 103 = 416 / 411 := by simp [β]
              rw [hβ103]
              have hp823 := R103 hp_prime (hg103 ▸ (hg p).1)
                (fun r hr hr2 hrd => hg103 ▸ (hg p).2.2.2 r hr hr2 hrd)
              exact step_ge (by norm_num) hp823
                (hβ_le_B p hp hp_ne3 hp_ne5 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
            · by_cases hg31 : g p = 31
              · rw [hg31]
                have hβ31 : β 31 = 256 / 243 := by simp [β]
                rw [hβ31]
                by_cases hp61 : p = 61
                · subst hp61; dsimp [β]; norm_num
                · have hp991 := R31_no61 hp_prime (hg31 ▸ (hg p).1) hp61
                    (fun r hr hr2 hrd => hg31 ▸ (hg p).2.2.2 r hr hr2 hrd)
                  exact step_ge (by norm_num) hp991
                    (hβ_le_B p hp hp_ne3 hp_ne5 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
              · by_cases hg61 : g p = 61
                · rw [hg61]
                  have hβ61 : β 61 = 248 / 243 := by simp [β]
                  rw [hβ61]
                  have hp487 := R61 hp_prime (hg61 ▸ (hg p).1)
                    (fun r hr hr2 hrd => hg61 ▸ (hg p).2.2.2 r hr hr2 hrd)
                  exact step_ge (by norm_num) hp487
                    (hβ_le_B p hp hp_ne3 hp_ne5 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
                · by_cases hg127 : g p = 127
                  · rw [hg127]
                    have hβ127 : β 127 = 127 / 126 := by simp [β]
                    rw [hβ127]
                    have hp32257 := R127 hp_prime (hg127 ▸ (hg p).1)
                      (fun r hr hr2 hrd => hg127 ▸ (hg p).2.2.2 r hr hr2 hrd)
                    exact step_ge (by norm_num) hp32257
                      (hβ_le_B p hp hp_ne3 hp_ne5 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
                  · have hβgp : β (g p) = ((g p : ℚ) + 1) / ((g p : ℚ) - 1) := by
                      dsimp [β]
                      rw [if_neg hg3, if_neg hg5, if_neg hg7, if_neg hg13,
                        if_neg hg103, if_neg hg31, if_neg hg61, if_neg hg127]
                    rw [hβgp]
                    exact (mul_le_mul_of_nonneg_left
                      (hβ_le_B p hp hp_ne3 hp_ne5 hp_ne7 hp_ne31 hp_ne127) (by positivity)).trans
                      (B_step hgp_prime.two_le (two_mul_le hgp_prime hgp_ne2 hp_prime hp_ne2 (hg p).1))
  have hβ_Lc : ∀ r ∈ S, g r ∉ S → g r ≠ 1 → β r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
    intro r hr hgnS hgn1
    have hr3 : r ≠ 3 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 3).1, (hg 3).2.2.1⟩ (by norm_num : 3 + 1 = 2 ^ 2))
    have hr5 : r ≠ 5 := fun h => by
      subst h
      have hle : g 5 ≤ 3 := (hg 5).2.2.2 3 (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨hgp', hg2'⟩ := (hg 5).2.2.1 hgn1
      have : g 5 = 3 := by have := hgp'.two_le; omega
      exact hgnS (this ▸ h3S)
    have hr7 : r ≠ 7 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 7).1, (hg 7).2.2.1⟩ (by norm_num : 7 + 1 = 2 ^ 3))
    have hr31 : r ≠ 31 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 31).1, (hg 31).2.2.1⟩ (by norm_num : 31 + 1 = 2 ^ 5))
    have hr127 : r ≠ 127 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 127).1, (hg 127).2.2.1⟩ (by norm_num : 127 + 1 = 2 ^ 7))
    exact hβ_le_B r hr hr3 hr5 hr7 hr31 hr127
  set LM := S.filter (fun r => g r ∉ S ∧ g r = 1)
  have hM : ∏ r ∈ LM, β r ≤
      if 7 ∣ c then (266338304 : ℚ) / 156687615 else 8388608 / 4206585 := by
    have hsplit : ∏ r ∈ LM, β r =
        (∏ r ∈ LM.filter (fun r => r < 8191), β r) *
        (∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r) :=
      (Finset.prod_filter_mul_prod_filter_not LM (fun r => r < 8191) β).symm
    have htail : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤ 2048 / 2047 := by
      have hcongr : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r =
          ∏ r ∈ LM.filter (fun r => ¬ r < 8191), (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrge : 8191 ≤ r := by have := (Finset.mem_filter.mp hr).2; omega
        dsimp [β]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hcongr]
      exact mersenne_tail_le fun r hr => by
        have hrge : 8191 ≤ r := by have := (Finset.mem_filter.mp hr).2; omega
        exact ⟨hrge, (hg r).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2⟩
    have htail_pos : (0 : ℚ) ≤ ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r :=
      Finset.prod_nonneg fun r hr => by
        have hrS := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have : (0 : ℚ) ≤ 1 + 1 / (r : ℚ) := by positivity
        linarith [hβ_base r hrS]
    have hsmall_mem : ∀ r ∈ LM.filter (fun r => r < 8191),
        r ∈ S ∧ (r = 3 ∨ r = 7 ∨ r = 31 ∨ r = 127) := fun r hr => by
      have hlt := (Finset.mem_filter.mp hr).2
      have hrLM := (Finset.mem_filter.mp hr).1
      have hrS := (Finset.mem_filter.mp hrLM).1
      obtain ⟨k, hk⟩ := (hg r).2.1 (Finset.mem_filter.mp hrLM).2.2
      exact ⟨hrS, mersenne_small (hS r hrS).1 hk hlt⟩
    have hβ_ge1_3 : (1 : ℚ) ≤ β 3 := by dsimp [β]; norm_num
    have hβ_ge1_31 : (1 : ℚ) ≤ β 31 := by dsimp [β]; norm_num
    have hβ_ge1_127 : (1 : ℚ) ≤ β 127 := by dsimp [β]; norm_num
    have hβ_ge1_7 : (1 : ℚ) ≤ β 7 := by
      dsimp [β]; by_cases h13 : 13 ∈ S <;> by_cases h103 : 103 ∈ S <;> simp [h13, h103] <;> norm_num
    have hkill31 : 7 ∈ S → 13 ∈ S → 31 ∉ S := by
      intro h7S h13S h31S
      have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ S := by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hab := S_abund_multi hc0 hS hbal hsub
      norm_num at hab
    have hkill127 : 7 ∈ S → 13 ∈ S → 103 ∈ S → 127 ∉ S := by
      intro h7S h13S h103S h127S
      have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ S := by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hab := S_abund_multi hc0 hS hbal hsub
      norm_num at hab
    rw [hsplit]
    by_cases h7c : 7 ∣ c
    · rw [if_pos h7c]
      have h7nS : 7 ∉ S := fun h7 => (hS 7 h7).2.2 h7c
      have hsub : LM.filter (fun r => r < 8191) ⊆ {3, 31, 127} := by
        intro r hr
        obtain ⟨hrS, hcas⟩ := hsmall_mem r hr
        rcases hcas with rfl | rfl | rfl | rfl
        · simp
        · exact absurd hrS h7nS
        · simp
        · simp
      have hsm : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ ∏ r ∈ ({3, 31, 127} : Finset ℕ), β r :=
        Finset.prod_le_prod_of_subset_of_one_le hsub
          (fun r hr => by have hr' := hsub hr; simp at hr'; rcases hr' with rfl | rfl | rfl <;> linarith)
          (fun r hr _ => by simp at hr; rcases hr with rfl | rfl | rfl <;> linarith)
      have hval : ∏ r ∈ ({3, 31, 127} : Finset ℕ), β r = (8 / 5) * (256 / 243) * (127 / 126) := by
        simp [β]; ring
      rw [hval] at hsm
      calc (∏ r ∈ LM.filter (fun r => r < 8191), β r) *
            (∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r)
          ≤ ((8 / 5) * (256 / 243) * (127 / 126)) * (2048 / 2047) :=
            mul_le_mul hsm htail htail_pos (by norm_num)
        _ = 266338304 / 156687615 := by norm_num
    · rw [if_neg h7c]
      by_cases h7S : 7 ∈ S
      · by_cases h13S : 13 ∈ S
        · have h31nS := hkill31 h7S h13S
          by_cases h103S : 103 ∈ S
          · have h127nS := hkill127 h7S h13S h103S
            have hsub : LM.filter (fun r => r < 8191) ⊆ {3, 7} := by
              intro r hr
              obtain ⟨hrS, hcas⟩ := hsmall_mem r hr
              rcases hcas with rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd hrS h31nS
              · exact absurd hrS h127nS
            have hsm : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ ∏ r ∈ ({3, 7} : Finset ℕ), β r :=
              Finset.prod_le_prod_of_subset_of_one_le hsub
                (fun r hr => by have hr' := hsub hr; simp at hr'; rcases hr' with rfl | rfl <;> linarith)
                (fun r hr _ => by simp at hr; rcases hr with rfl | rfl <;> linarith)
            have hval : ∏ r ∈ ({3, 7} : Finset ℕ), β r = (8 / 5) * (512 / 411) := by
              simp [β, h13S, h103S]
            rw [hval] at hsm
            calc (∏ r ∈ LM.filter (fun r => r < 8191), β r) *
                  (∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r)
                ≤ ((8 / 5) * (512 / 411)) * (2048 / 2047) :=
                  mul_le_mul hsm htail htail_pos (by norm_num)
              _ = 8388608 / 4206585 := by norm_num
          · have hsub : LM.filter (fun r => r < 8191) ⊆ {3, 7, 127} := by
              intro r hr
              obtain ⟨hrS, hcas⟩ := hsmall_mem r hr
              rcases hcas with rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd hrS h31nS
              · simp
            have hsm : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ ∏ r ∈ ({3, 7, 127} : Finset ℕ), β r :=
              Finset.prod_le_prod_of_subset_of_one_le hsub
                (fun r hr => by have hr' := hsub hr; simp at hr'; rcases hr' with rfl | rfl | rfl <;> linarith)
                (fun r hr _ => by simp at hr; rcases hr with rfl | rfl | rfl <;> linarith)
            have hval : ∏ r ∈ ({3, 7, 127} : Finset ℕ), β r = (8 / 5) * (544 / 441) * (127 / 126) := by
              simp [β, h13S, h103S]; ring
            rw [hval] at hsm
            calc (∏ r ∈ LM.filter (fun r => r < 8191), β r) *
                  (∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r)
                ≤ ((8 / 5) * (544 / 441) * (127 / 126)) * (2048 / 2047) :=
                  mul_le_mul hsm htail htail_pos (by norm_num)
              _ ≤ 8388608 / 4206585 := by norm_num
        · have hsub : LM.filter (fun r => r < 8191) ⊆ {3, 7, 31, 127} := by
            intro r hr
            obtain ⟨_, hcas⟩ := hsmall_mem r hr
            rcases hcas with rfl | rfl | rfl | rfl <;> simp
          have hsm : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ ∏ r ∈ ({3, 7, 31, 127} : Finset ℕ), β r :=
            Finset.prod_le_prod_of_subset_of_one_le hsub
              (fun r hr => by have hr' := hsub hr; simp at hr'; rcases hr' with rfl | rfl | rfl | rfl <;> linarith)
              (fun r hr _ => by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> linarith)
          have hval : ∏ r ∈ ({3, 7, 31, 127} : Finset ℕ), β r =
              (8 / 5) * (52 / 45) * (256 / 243) * (127 / 126) := by
            simp [β, h13S]; ring
          rw [hval] at hsm
          calc (∏ r ∈ LM.filter (fun r => r < 8191), β r) *
                (∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r)
              ≤ ((8 / 5) * (52 / 45) * (256 / 243) * (127 / 126)) * (2048 / 2047) :=
                mul_le_mul hsm htail htail_pos (by norm_num)
            _ ≤ 8388608 / 4206585 := by norm_num
      · have hsub : LM.filter (fun r => r < 8191) ⊆ {3, 31, 127} := by
          intro r hr
          obtain ⟨hrS, hcas⟩ := hsmall_mem r hr
          rcases hcas with rfl | rfl | rfl | rfl
          · simp
          · exact absurd hrS h7S
          · simp
          · simp
        have hsm : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ ∏ r ∈ ({3, 31, 127} : Finset ℕ), β r :=
          Finset.prod_le_prod_of_subset_of_one_le hsub
            (fun r hr => by have hr' := hsub hr; simp at hr'; rcases hr' with rfl | rfl | rfl <;> linarith)
            (fun r hr _ => by simp at hr; rcases hr with rfl | rfl | rfl <;> linarith)
        have hval : ∏ r ∈ ({3, 31, 127} : Finset ℕ), β r = (8 / 5) * (256 / 243) * (127 / 126) := by
          simp [β]; ring
        rw [hval] at hsm
        calc (∏ r ∈ LM.filter (fun r => r < 8191), β r) *
              (∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r)
            ≤ ((8 / 5) * (256 / 243) * (127 / 126)) * (2048 / 2047) :=
              mul_le_mul hsm htail htail_pos (by norm_num)
          _ ≤ 8388608 / 4206585 := by norm_num
  exact graham_not3_of_beta hc_odd h3c hS hbal hg hβ_base hβ_step hβ_Lc hM

end UnifiedQuadraticCollapse

section CancelledBridge

private theorem reconstruct_S {c a : ℕ} {T : Finset ℕ}
    (ha5 : 5 ≤ a) (hcop : Nat.Coprime c (2 ^ a + 1)) (hsq : Squarefree (2 ^ a + 1))
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ (2 ^ a + 1).primeFactors)
    (hcancel : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ (2 ^ a + 1).primeFactors, (1 + p)) * (∏ p ∈ T, (1 + p)) =
        2 ^ (a + 1) * c * ∏ p ∈ T, p) :
    let F := (2 ^ a + 1).primeFactors
    (∀ p ∈ F ∪ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
    (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      (∏ p ∈ F ∪ T, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ F ∪ T, p := by
  classical
  set F := (2 ^ a + 1).primeFactors
  have hdisj : Disjoint F T := Finset.disjoint_right.mpr fun p hp => (hT p hp).2.2.2
  have hS : ∀ p ∈ F ∪ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpF | hpT
    · have hpp := Nat.prime_of_mem_primeFactors hpF
      have hpd := Nat.dvd_of_mem_primeFactors hpF
      have hp2 : p ≠ 2 := by
        rintro rfl
        have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
        have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2a).mp hpd
        norm_num at h1
      have hpnc : ¬ p ∣ c := fun hpc =>
        hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpc hpd)
      exact ⟨hpp, hp2, hpnc⟩
    · exact ⟨(hT p hpT).1, (hT p hpT).2.1, (hT p hpT).2.2.1⟩
  have hprodF : ∏ p ∈ F, p = 2 ^ a + 1 := Nat.prod_primeFactors_of_squarefree hsq
  have hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      (∏ p ∈ F ∪ T, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ F ∪ T, p := by
    rw [Finset.prod_union hdisj, Finset.prod_union hdisj, hprodF]
    linear_combination (2 ^ a + 1) * hcancel
  exact ⟨hS, hbal⟩

private theorem val2_sum_le_of_lt20 {c a : ℕ} {T : Finset ℕ}
    (hc_odd : Odd c) (ha20 : ¬ 20 ≤ a)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ (2 ^ a + 1).primeFactors)
    (hcancel : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ (2 ^ a + 1).primeFactors, (1 + p)) * (∏ p ∈ T, (1 + p)) =
        2 ^ (a + 1) * c * ∏ p ∈ T, p) :
    (∑ p ∈ T, (1 + p).factorization 2) ≤ 20 * (T.card + 1) := by
  have hdvdT : 2 ^ (∑ p ∈ T, (1 + p).factorization 2) ∣ ∏ p ∈ T, (1 + p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ =>
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hdvd_rhs : 2 ^ (∑ p ∈ T, (1 + p).factorization 2) ∣ 2 ^ (a + 1) * (c * ∏ p ∈ T, p) := by
    have : 2 ^ (a + 1) * (c * ∏ p ∈ T, p) = 2 ^ (a + 1) * c * ∏ p ∈ T, p := by ring
    rw [this, ← hcancel]
    exact dvd_mul_of_dvd_right hdvdT _
  have hcop_c : Nat.Coprime (2 ^ (∑ p ∈ T, (1 + p).factorization 2)) c :=
    Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2c => by
      obtain ⟨m, hm⟩ := hc_odd; obtain ⟨k, hk⟩ := h2c; omega)
  have hcop_T : Nat.Coprime (2 ^ (∑ p ∈ T, (1 + p).factorization 2)) (∏ p ∈ T, p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes Nat.prime_two (hT p hp).1).mpr (hT p hp).2.1.symm)
  have h2pow : 2 ^ (∑ p ∈ T, (1 + p).factorization 2) ∣ 2 ^ (a + 1) :=
    (hcop_c.mul_right hcop_T).dvd_of_dvd_mul_right hdvd_rhs
  have hle : ∑ p ∈ T, (1 + p).factorization 2 ≤ a + 1 :=
    (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h2pow
  nlinarith

end CancelledBridge


/-- Seed-decoupled `Odd a` regime (`¬ 3 ∣ c`, `20 ≤ a`, `¬ 3 ∣ a`, `3 ∈ F`, `∀ p ∈ T, p % 3 ≠ 2`):
multi-prime `(ω(c), √Ω(c))` quadratic collapse closes all low-weight cores (including all cores
with `∀ q ∈ c.primeFactors, 28 * ω(c) ≤ q ∧ 28 * Ω(c) ≤ q ^ 2`), leaving only cores with
`∃ q ∈ c.primeFactors, q < 28 * ω(c) ∨ q ^ 2 < 28 * Ω(c)` and quadratic weight `≥ 2`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    ¬ 3 ∣ c →
    (∃ q ∈ c.primeFactors,
      q < 28 * c.primeFactors.card ∨ q ^ 2 < 28 * ∑ p ∈ c.primeFactors, c.factorization p) →
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      ((4 / 3) * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
        (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
        (if 127 ∣ c then (1 : ℚ) else 127 / 126) * (2048 / 2047)) *
      ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
         else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) →
    ∃ M : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
      let F := (2 ^ a + 1).primeFactors
      20 ≤ a → Odd a → ¬ 3 ∣ a → 3 ∈ F →
      Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ F ∧ p % 3 ≠ 2) →
      σ * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ T, p →
      (∑ p ∈ T, (1 + p).factorization 2) ≤ M * (T.card + 1)

/-- Seed-decoupled `4 ∣ a` regime (`¬ 3 ∣ c`, `20 ≤ a`, zero locked slice): coprimality forces a
seed prime `p₀ ∈ F` with `p₀ % 24 = 17` and `41 ≤ p₀` (`β 3 ≤ 56 / 41`), and multi-prime
`(ω(c), √Ω(c))` quadratic collapse closes all low-weight cores (including all cores with
`∀ q ∈ c.primeFactors, 32 * ω(c) ≤ q ∧ 32 * Ω(c) ≤ q ^ 2`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    ¬ 3 ∣ c →
    (∃ q ∈ c.primeFactors,
      q < 32 * c.primeFactors.card ∨ q ^ 2 < 32 * ∑ p ∈ c.primeFactors, c.factorization p) →
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      ((56 / 41) * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
        (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
        (if 127 ∣ c then (1 : ℚ) else 127 / 126) * (2048 / 2047)) *
      ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
         else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) →
    ∃ M : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
      let F := (2 ^ a + 1).primeFactors
      20 ≤ a → 4 ∣ a →
      (∃ p₀ ∈ F, p₀ % 24 = 17 ∧ 41 ≤ p₀) →
      Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ F) →
      σ * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ T, p →
      (∑ p ∈ T, (1 + p).factorization 2) ≤ M * (T.card + 1)

/-- Seed-decoupled `a % 4 = 2` regime (`¬ 3 ∣ c`, `¬ 5 ∣ c` forced automatically, `20 ≤ a`,
`¬ 5 ∣ a`, `5 ∈ F`, `∀ p ∈ T, p % 5 ≠ 4 ∧ p % 3 ≠ 2`): 4-branch abundance-tightened multi-prime
`(ω(c), √Ω(c))` collapse closes all low-weight cores (including all cores with
`∀ q ∈ c.primeFactors, 1000 * ω(c) ≤ q ∧ 1000 * Ω(c) ≤ q ^ 2`). -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    ¬ 3 ∣ c → ¬ 5 ∣ c →
    (∃ q ∈ c.primeFactors,
      q < 1000 * c.primeFactors.card ∨ q ^ 2 < 1000 * ∑ p ∈ c.primeFactors, c.factorization p) →
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (if 7 ∣ c then (266338304 : ℚ) / 156687615 else 8388608 / 4206585) *
      ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
         else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) →
    ∃ M : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
      let F := (2 ^ a + 1).primeFactors
      20 ≤ a → a % 4 = 2 → ¬ 5 ∣ a → 5 ∈ F →
      Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ F ∧ p % 5 ≠ 4 ∧ p % 3 ≠ 2) →
      σ * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ T, p →
      (∑ p ∈ T, (1 + p).factorization 2) ≤ M * (T.card + 1)

/-- Seed-decoupled `3 ∣ c` regime (`20 ≤ a`, `Even a` forced automatically since `Odd a` is empty):
coprimality forces `5 ∣ c → 4 ∣ a`, 5-adic LTE gives `a % 4 = 2 → ¬ 5 ∣ a ∧ 5 ∈ F ∧
∀ p ∈ T, p % 5 ≠ 4`, and `4 ∣ a` forces `∃ p₀ ∈ F, p₀ % 24 = 17`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    3 ∣ c →
    ∃ M : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
      let F := (2 ^ a + 1).primeFactors
      20 ≤ a → Even a → (5 ∣ c → 4 ∣ a) →
      (a % 4 = 2 → ¬ 5 ∣ a ∧ 5 ∈ F ∧ ∀ p ∈ T, p % 5 ≠ 4) →
      (4 ∣ a → ∃ p₀ ∈ F, p₀ % 24 = 17) →
      Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ F) →
      σ * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ T, p →
      (∑ p ∈ T, (1 + p).factorization 2) ≤ M * (T.card + 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R1.H2 := by
  classical
  intro h1 h2 h3 h4 c hc_odd hc_pow hc_card
  dsimp only
  set σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  by_cases hnosq : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ
  · have hpow20 : ∀ a : ℕ, 20 ≤ a → (1 + 1 / (2 : ℚ) ^ a) ≤ 1 + 1 / (2 : ℚ) ^ 20 := fun a ha => by
      have : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 20) this]
    by_cases h3c : 3 ∣ c
    · obtain ⟨M4, hM4⟩ := h4 c hc_odd hc_pow hc_card hnosq h3c
      refine ⟨max 20 M4, fun a T => ?_⟩
      intro ha5 hcop hsq hT hcancel
      by_cases ha20 : 20 ≤ a
      · obtain ⟨hS, hbal⟩ := reconstruct_S ha5 hcop hsq hT hcancel
        have heven : Even a := by
          by_contra hne
          have hodd : Odd a := Nat.not_even_iff_odd.mp hne
          have h3seed : 3 ∣ 2 ^ a + 1 := by
            simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 2 1
          exact (by norm_num : ¬ (3 : ℕ) ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3c h3seed)
        have h54 : 5 ∣ c → 4 ∣ a := by
          intro h5c
          by_contra h4n
          obtain ⟨k, rfl⟩ := heven
          have hmod : (k + k) % 4 = 2 := by omega
          have h5seed := five_dvd_two_pow_of_mod4_eq2 hmod
          exact (by norm_num : ¬ (5 : ℕ) ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h5c h5seed)
        have hmod2 : a % 4 = 2 → ¬ 5 ∣ a ∧ 5 ∈ (2 ^ a + 1).primeFactors ∧ ∀ p ∈ T, p % 5 ≠ 4 := by
          intro h4
          have h5seed := five_dvd_two_pow_of_mod4_eq2 h4
          have h5nc : ¬ 5 ∣ c := fun h5c =>
            (by norm_num : ¬ (5 : ℕ) ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h5c h5seed)
          refine ⟨not_five_dvd_a_of_mod4_sqfree h4 hsq,
            Nat.mem_primeFactors.mpr ⟨by norm_num, h5seed, by positivity⟩, fun p hp => ?_⟩
          have hnd := seed_disjoint_child_multi hS hbal (by norm_num) (by norm_num) h5nc h5seed
            (Finset.mem_union_right _ hp)
          omega
        have hdiv4 : 4 ∣ a → ∃ p₀ ∈ (2 ^ a + 1).primeFactors, p₀ % 24 = 17 := by
          intro h4
          obtain ⟨p₀, hp0_pf, hp0_mod3⟩ :=
            exists_prime_mod3_eq2_of_mod3_eq2 (two_pow_even_mod_three heven)
          have hp0_p := Nat.prime_of_mem_primeFactors hp0_pf
          have hp0_d := Nat.dvd_of_mem_primeFactors hp0_pf
          have hp0_ne2 : p₀ ≠ 2 := (hS p₀ (Finset.mem_union_left _ hp0_pf)).2.1
          have hp0_mod8 : p₀ % 8 = 1 :=
            mod_eight_of_dvd_two_pow_four_dvd hp0_p hp0_ne2 (by omega) h4 hp0_d
          exact ⟨p₀, hp0_pf, by omega⟩
        exact (hM4 a T ha20 heven h54 hmod2 hdiv4 hcop hsq hT hcancel).trans
          (Nat.mul_le_mul_right _ (le_max_right _ _))
      · exact (val2_sum_le_of_lt20 hc_odd ha20 hT hcancel).trans
          (Nat.mul_le_mul_right _ (le_max_left _ _))
    · set Wcore : ℚ := ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
         else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))
      have hWcore_pos : 0 ≤ Wcore := Finset.prod_nonneg fun q hq => by
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        have hq2 : q ≠ 2 := by
          rintro rfl; obtain ⟨m, hm⟩ := hc_odd; obtain ⟨t, ht⟩ := hqd; omega
        have hq3 : q ≠ 3 := fun h => h3c (h ▸ hqd)
        have hq5 : 5 ≤ q := by
          have := hqp.two_le; by_contra hlt5; interval_cases q <;> first | omega | norm_num at hqp
        have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
        refine mul_nonneg (mul_nonneg (by positivity) ?_)
          (pow_nonneg (div_nonneg (by positivity) (by nlinarith)) _)
        split_ifs <;> exact div_nonneg (by linarith) (by linarith)
      set Mbase : ℚ := (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
        (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
        (if 127 ∣ c then (1 : ℚ) else 127 / 126) * (2048 / 2047)
      have hMbase_pos : 0 ≤ Mbase := by
        dsimp [Mbase]
        by_cases h7 : 7 ∣ c <;> by_cases h31 : 31 ∣ c <;> by_cases h127 : 127 ∣ c <;>
          simp [h7, h31, h127] <;> norm_num
      have hMbase_le : Mbase ≤ (64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047) := by
        dsimp [Mbase]
        by_cases h7 : 7 ∣ c <;> by_cases h31 : 31 ∣ c <;> by_cases h127 : 127 ∣ c <;>
          simp [h7, h31, h127] <;> norm_num
      have hM_odd : ∃ M1 : ℕ, ∀ (a : ℕ) (T : Finset ℕ), 20 ≤ a → Odd a →
          Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
          (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ (2 ^ a + 1).primeFactors) →
          σ * (∏ p ∈ (2 ^ a + 1).primeFactors, (1 + p)) * (∏ p ∈ T, (1 + p)) =
            2 ^ (a + 1) * c * ∏ p ∈ T, p →
          (∑ p ∈ T, (1 + p).factorization 2) ≤ M1 * (T.card + 1) := by
        by_cases hW1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * ((4 / 3) * Mbase) * Wcore
        · have hq28 : ∃ q ∈ c.primeFactors,
              q < 28 * c.primeFactors.card ∨ q ^ 2 < 28 * ∑ p ∈ c.primeFactors, c.factorization p := by
            by_contra hall
            push Not at hall
            have hWle : Wcore ≤ (56 / 55) * (84 / 80) * (28 / 27) :=
              (quad_weight_sqrt_le (C := 28) (by norm_num) (by norm_num) hc_pow hc_card hall).trans (by norm_num)
            have hM1 : (4 / 3 : ℚ) * Mbase ≤ (4 / 3) * ((64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047)) := by
              linarith
            have hprod : (1 + 1 / (2 : ℚ) ^ 20) * ((4 / 3) * Mbase) * Wcore ≤
                (1 + 1 / (2 : ℚ) ^ 20) *
                  ((4 / 3) * ((64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047))) *
                  ((56 / 55) * (84 / 80) * (28 / 27)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hM1 (by positivity)) hWle hWcore_pos (by positivity)
            norm_num at hprod
            linarith
          obtain ⟨M1, hM1⟩ := h1 c hc_odd hc_pow hc_card hnosq h3c hq28 (by simpa [Mbase, Wcore, mul_assoc] using hW1)
          refine ⟨M1, fun a T ha20 hodd hcop hsq hT hcancel => ?_⟩
          obtain ⟨hS, hbal⟩ := reconstruct_S (by omega) hcop hsq hT hcancel
          have h3seed : 3 ∣ 2 ^ a + 1 := by
            simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 2 1
          have h3F : 3 ∈ (2 ^ a + 1).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨by norm_num, h3seed, by positivity⟩
          have hT' : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ (2 ^ a + 1).primeFactors ∧ p % 3 ≠ 2 := fun p hp => by
            have hnd := seed_disjoint_child_multi hS hbal (by norm_num) (by norm_num) h3c h3seed
              (Finset.mem_union_right _ hp)
            exact ⟨(hT p hp).1, (hT p hp).2.1, (hT p hp).2.2.1, (hT p hp).2.2.2, by omega⟩
          exact hM1 a T ha20 hodd (not_three_dvd_a_of_odd_sqfree hodd hsq) h3F hcop hsq hT' hcancel
        · refine ⟨0, fun a T ha20 hodd hcop hsq hT hcancel => ?_⟩
          obtain ⟨hS, hbal⟩ := reconstruct_S (by omega) hcop hsq hT hcancel
          have h3seed : 3 ∣ 2 ^ a + 1 := by
            simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 2 1
          have hno3 : ∀ p ∈ (2 ^ a + 1).primeFactors ∪ T, ¬ 3 ∣ p + 1 := fun p hp =>
            seed_disjoint_child_multi hS hbal (by norm_num) (by norm_num) h3c h3seed hp
          have hgb := graham_not3_unif hc_odd h3c hS hbal (Or.inl ⟨rfl, rfl, hno3⟩)
          have hle := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hpow20 a ha20) (by positivity : (0 : ℚ) ≤ (4 / 3) * Mbase))
            hWcore_pos
          dsimp [Mbase, Wcore] at hle hW1
          linarith
      have hM_div4 : ∃ M2 : ℕ, ∀ (a : ℕ) (T : Finset ℕ), 20 ≤ a → 4 ∣ a →
          Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
          (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ (2 ^ a + 1).primeFactors) →
          σ * (∏ p ∈ (2 ^ a + 1).primeFactors, (1 + p)) * (∏ p ∈ T, (1 + p)) =
            2 ^ (a + 1) * c * ∏ p ∈ T, p →
          (∑ p ∈ T, (1 + p).factorization 2) ≤ M2 * (T.card + 1) := by
        have hp0_of : ∀ (a : ℕ) (T : Finset ℕ), 20 ≤ a → 4 ∣ a →
            Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
            (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ (2 ^ a + 1).primeFactors) →
            σ * (∏ p ∈ (2 ^ a + 1).primeFactors, (1 + p)) * (∏ p ∈ T, (1 + p)) =
              2 ^ (a + 1) * c * ∏ p ∈ T, p →
            ∃ p₀ ∈ (2 ^ a + 1).primeFactors, p₀ % 24 = 17 ∧ 41 ≤ p₀ := by
          intro a T ha20 h4 hcop hsq hT hcancel
          obtain ⟨hS, hbal⟩ := reconstruct_S (by omega) hcop hsq hT hcancel
          have heven : Even a := by obtain ⟨k, rfl⟩ := h4; exact ⟨2 * k, by ring⟩
          obtain ⟨p₀, hp0_pf, hp0_mod3⟩ :=
            exists_prime_mod3_eq2_of_mod3_eq2 (two_pow_even_mod_three heven)
          have hp0S : p₀ ∈ (2 ^ a + 1).primeFactors ∪ T := Finset.mem_union_left _ hp0_pf
          have hp0_dvd : p₀ ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors hp0_pf
          have hp0_mod8 : p₀ % 8 = 1 :=
            mod_eight_of_dvd_two_pow_four_dvd (hS p₀ hp0S).1 (hS p₀ hp0S).2.1 (by omega) h4 hp0_dvd
          have h9n : ¬ 3 ^ 2 ∣ p₀ + 1 :=
            no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h3c hp0S
          exact ⟨p₀, hp0_pf, by omega, by omega⟩
        by_cases hW2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * ((56 / 41) * Mbase) * Wcore
        · have hq32 : ∃ q ∈ c.primeFactors,
              q < 32 * c.primeFactors.card ∨ q ^ 2 < 32 * ∑ p ∈ c.primeFactors, c.factorization p := by
            by_contra hall
            push Not at hall
            have hWle : Wcore ≤ (64 / 63) * (96 / 92) * (32 / 31) :=
              (quad_weight_sqrt_le (C := 32) (by norm_num) (by norm_num) hc_pow hc_card hall).trans (by norm_num)
            have hM2 : (56 / 41 : ℚ) * Mbase ≤
                (56 / 41) * ((64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047)) := by
              linarith
            have hprod : (1 + 1 / (2 : ℚ) ^ 20) * ((56 / 41) * Mbase) * Wcore ≤
                (1 + 1 / (2 : ℚ) ^ 20) *
                  ((56 / 41) * ((64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047))) *
                  ((64 / 63) * (96 / 92) * (32 / 31)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hM2 (by positivity)) hWle hWcore_pos (by positivity)
            norm_num at hprod
            linarith
          obtain ⟨M2, hM2⟩ := h2 c hc_odd hc_pow hc_card hnosq h3c hq32 (by simpa [Mbase, Wcore, mul_assoc] using hW2)
          exact ⟨M2, fun a T ha20 h4 hcop hsq hT hcancel =>
            hM2 a T ha20 h4 (hp0_of a T ha20 h4 hcop hsq hT hcancel) hcop hsq hT hcancel⟩
        · refine ⟨0, fun a T ha20 h4 hcop hsq hT hcancel => ?_⟩
          obtain ⟨hS, hbal⟩ := reconstruct_S (by omega) hcop hsq hT hcancel
          obtain ⟨p₀, hp0_pf, hp0_24, hp0_41⟩ := hp0_of a T ha20 h4 hcop hsq hT hcancel
          have hgb := graham_not3_unif hc_odd h3c hS hbal
            (Or.inr ⟨rfl, Finset.mem_union_left _ hp0_pf, Nat.dvd_of_mem_primeFactors hp0_pf, by omega, hp0_41⟩)
          have hle := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hpow20 a ha20) (by positivity : (0 : ℚ) ≤ (56 / 41) * Mbase))
            hWcore_pos
          dsimp [Mbase, Wcore] at hle hW2
          linarith
      have hM_mod2 : ∃ M3 : ℕ, ∀ (a : ℕ) (T : Finset ℕ), 20 ≤ a → a % 4 = 2 →
          Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
          (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ (2 ^ a + 1).primeFactors) →
          σ * (∏ p ∈ (2 ^ a + 1).primeFactors, (1 + p)) * (∏ p ∈ T, (1 + p)) =
            2 ^ (a + 1) * c * ∏ p ∈ T, p →
          (∑ p ∈ T, (1 + p).factorization 2) ≤ M3 * (T.card + 1) := by
        by_cases h5c : 5 ∣ c
        · refine ⟨0, fun a T _ h4 hcop _ _ _ => ?_⟩
          exact absurd (hcop.gcd_eq_one ▸ Nat.dvd_gcd h5c (five_dvd_two_pow_of_mod4_eq2 h4)) (by norm_num)
        · set M2 : ℚ := if 7 ∣ c then (266338304 : ℚ) / 156687615 else 8388608 / 4206585
          have hM2_pos : 0 ≤ M2 := by dsimp [M2]; split_ifs <;> norm_num
          have hM2_le : M2 ≤ 8388608 / 4206585 := by dsimp [M2]; split_ifs <;> norm_num
          by_cases hW3 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * M2 * Wcore
          · have hq1000 : ∃ q ∈ c.primeFactors,
                q < 1000 * c.primeFactors.card ∨ q ^ 2 < 1000 * ∑ p ∈ c.primeFactors, c.factorization p := by
              by_contra hall
              push Not at hall
              have hWle : Wcore ≤ (2000 / 1999) * (3000 / 2996) * (1000 / 999) :=
                (quad_weight_sqrt_le (C := 1000) (by norm_num) (by norm_num) hc_pow hc_card hall).trans (by norm_num)
              have hprod : (1 + 1 / (2 : ℚ) ^ 20) * M2 * Wcore ≤
                  (1 + 1 / (2 : ℚ) ^ 20) * (8388608 / 4206585) *
                    ((2000 / 1999) * (3000 / 2996) * (1000 / 999)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hM2_le (by positivity)) hWle hWcore_pos (by positivity)
              norm_num at hprod
              linarith
            obtain ⟨M3, hM3⟩ := h3 c hc_odd hc_pow hc_card hnosq h3c h5c hq1000 hW3
            refine ⟨M3, fun a T ha20 h4 hcop hsq hT hcancel => ?_⟩
            obtain ⟨hS, hbal⟩ := reconstruct_S (by omega) hcop hsq hT hcancel
            have h5seed := five_dvd_two_pow_of_mod4_eq2 h4
            have h5F : 5 ∈ (2 ^ a + 1).primeFactors :=
              Nat.mem_primeFactors.mpr ⟨by norm_num, h5seed, by positivity⟩
            have h5S : 5 ∈ (2 ^ a + 1).primeFactors ∪ T := Finset.mem_union_left _ h5F
            have hT' : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ (2 ^ a + 1).primeFactors ∧
                p % 5 ≠ 4 ∧ p % 3 ≠ 2 := fun p hp => by
              have hnd5 := seed_disjoint_child_multi hS hbal (by norm_num) (by norm_num) h5c h5seed
                (Finset.mem_union_right _ hp)
              have hne5 : p ≠ 5 := fun heq => (hT p hp).2.2.2 (heq ▸ h5F)
              refine ⟨(hT p hp).1, (hT p hp).2.1, (hT p hp).2.2.1, (hT p hp).2.2.2, by omega, fun hmod3 => ?_⟩
              exact hne5 (child_inj_multi hS hbal (Finset.mem_union_right _ hp) h5S
                (by norm_num) (by norm_num) h3c (by omega) (by norm_num))
            exact hM3 a T ha20 h4 (not_five_dvd_a_of_mod4_sqfree h4 hsq) h5F hcop hsq hT' hcancel
          · refine ⟨0, fun a T ha20 h4 hcop hsq hT hcancel => ?_⟩
            obtain ⟨hS, hbal⟩ := reconstruct_S (by omega) hcop hsq hT hcancel
            have hgb := graham_2mod4_not35 hc_odd h3c h5c h4 hS hbal
            have hle := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hpow20 a ha20) hM2_pos) hWcore_pos
            dsimp [M2, Wcore] at hle hW3
            linarith
      obtain ⟨M1, hM1⟩ := hM_odd
      obtain ⟨M2, hM2⟩ := hM_div4
      obtain ⟨M3, hM3⟩ := hM_mod2
      refine ⟨max 20 (max M1 (max M2 M3)), fun a T => ?_⟩
      intro ha5 hcop hsq hT hcancel
      by_cases ha20 : 20 ≤ a
      · by_cases hodd : Odd a
        · exact (hM1 a T ha20 hodd hcop hsq hT hcancel).trans
            (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _)))
        · have heven : Even a := Nat.not_odd_iff_even.mp hodd
          by_cases h4 : 4 ∣ a
          · exact (hM2 a T ha20 h4 hcop hsq hT hcancel).trans
              (Nat.mul_le_mul_right _ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
          · have hmod2 : a % 4 = 2 := by obtain ⟨k, rfl⟩ := heven; omega
            exact (hM3 a T ha20 hmod2 hcop hsq hT hcancel).trans
              (Nat.mul_le_mul_right _ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
      · exact (val2_sum_le_of_lt20 hc_odd ha20 hT hcancel).trans
          (Nat.mul_le_mul_right _ (le_max_left _ _))
  · push Not at hnosq
    obtain ⟨r, hr, hr2, hrnc, hr2σ⟩ := hnosq
    refine ⟨0, fun a T => ?_⟩
    intro ha5 hcop hsq hT hcancel
    obtain ⟨hS, hbal⟩ := reconstruct_S ha5 hcop hsq hT hcancel
    exact absurd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr2σ _) _)
      (no_sq_dvd_lhs_multi hS hbal hr hr2 hrnc)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R1_H2_R1
