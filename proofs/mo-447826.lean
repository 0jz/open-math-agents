import OMAStatements.S_mo_447826
import Mathlib

namespace OMA.W252

def ch (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem ch_eq (n k : ℕ) : n.choose k = ch n k := Nat.choose_eq_descFactorial_div_factorial n k

def alpha' (n : ℕ) : ℤ :=
  (-1) ^ n * (ch (2 * n) n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-432 : ℤ) ^ (n - j) * ((ch n j * ch (3 * j) j * ch (6 * j) (3 * j) : ℕ) : ℤ)

def beta' (n : ℕ) : ℤ :=
  (-1) ^ n * (ch (2 * n) n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-64 : ℤ) ^ (n - j) * ((ch n j * ch (2 * j) j * ch (4 * j) (2 * j) : ℕ) : ℤ)

def gamma' (n : ℕ) : ℤ :=
  (-1) ^ n * (ch (2 * n) n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-27 : ℤ) ^ (n - j) * ((ch n j * ch (2 * j) j * ch (3 * j) j : ℕ) : ℤ)

def delta' (n : ℕ) : ℤ :=
  (-1) ^ n * (ch (2 * n) n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-16 : ℤ) ^ (n - j) * ((ch n j * ch (2 * j) j * ch (2 * j) j : ℕ) : ℤ)

theorem alpha_eq : OMA.S_mo_447826.alpha = alpha' := by
  funext n; simp only [OMA.S_mo_447826.alpha, alpha', ch_eq]
theorem beta_eq : OMA.S_mo_447826.beta = beta' := by
  funext n; simp only [OMA.S_mo_447826.beta, beta', ch_eq]
theorem gamma_eq : OMA.S_mo_447826.gamma = gamma' := by
  funext n; simp only [OMA.S_mo_447826.gamma, gamma', ch_eq]
theorem delta_eq : OMA.S_mo_447826.delta = delta' := by
  funext n; simp only [OMA.S_mo_447826.delta, delta', ch_eq]

end OMA.W252

theorem OMA.solution : type_of% @OMA.S_mo_447826.main := by
  rw [OMA.W252.alpha_eq, OMA.W252.beta_eq, OMA.W252.gamma_eq, OMA.W252.delta_eq]
  decide +kernel
