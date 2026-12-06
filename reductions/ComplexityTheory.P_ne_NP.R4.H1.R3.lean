import OMAReductions.R_ComplexityTheory_P_ne_NP_R4
import Mathlib

/-!
# Strong One-Way Functions from Length-Doubling Pseudorandom Generators

Reduces `ComplexityTheory.P_ne_NP.R4.H1` (existence of a strong polynomial-time one-way function
against uniform probabilistic inverters) to the existence of a length-doubling pseudorandom
generator (Goldreich, Foundations of Cryptography, Vol. 1, Proposition 3.3.8):

- `H1`: Existence of a length-doubling polynomial-time pseudorandom generator
  `G : List Bool → List Bool` (`(G x).length = 2 * x.length`) that is computationally
  indistinguishable from the uniform distribution on `{0, 1}^{2n}` against all uniform
  probabilistic polynomial-time distinguishers.
- `H2`: Closure of `TM2ComputableInPolyTime` under inverter-to-distinguisher composition:
  given a polynomial-time `G` and any polynomial-time inverter `invert`, the equality-testing
  distinguisher `(n, y, r) ↦ decide (G (invert (n, y, r)) = y)` is polynomial-time computable.

In `main`, we take `f := G`. For any uniform inverter `invert` with coin polynomial `coins`,
we form the distinguisher `D(n, y, r) := decide (G (invert (n, y, r)) = y)`. On the pseudorandom
distribution `G(U_n)`, `D` accepts with the exact inversion probability `p_G`. On the uniform
distribution `U_{2n}`, every accepted `y` has a preimage `z` of length `n` (since
`2 * z.length = (G z).length = 2 * n`), so at most `2^n` strings `y` are accepted per coin
vector, giving `p_U ≤ 1 / 2^n`. Combining this with pseudorandomness and `2 * n^k ≤ 2^n` for
large `n` yields `p_G < 1 / n^k`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3

open ComplexityTheory Turing

/-- The three-field unary-input, challenge, and random-coins encoding used by `P_ne_NP.R4.H1`. -/
def threeFieldEnc (p : ℕ × List Bool × List Bool) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

/-- Single-bit output encoding for Boolean distinguishers. -/
def boolEnc (b : Bool) : List Bool := [b]

private lemma two_mul_pow_le_two_pow (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → 2 * n ^ k ≤ 2 ^ n := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ k / (2 : ℝ) ^ n < (1 : ℝ) / 2 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ 1, by omega, fun n hn => ?_⟩
  have hlt : (n : ℝ) ^ k / (2 : ℝ) ^ n < (1 : ℝ) / 2 := hN₀ n (le_trans (le_max_left _ _) hn)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hreal : (2 : ℝ) * (n : ℝ) ^ k ≤ (2 : ℝ) ^ n := by
    have hmul := (div_lt_iff₀ hpos).mp hlt
    linarith
  exact_mod_cast hreal

private lemma card_filter_eq_G_le (G : List Bool → List Bool)
    (hlen : ∀ x : List Bool, (G x).length = 2 * x.length)
    (invert : ℕ × List Bool × List Bool → List Bool) (n c : ℕ) :
    (Finset.univ.filter fun sample : (Fin (2 * n) → Bool) × (Fin c → Bool) =>
      decide (G (invert (n, List.ofFn sample.1, List.ofFn sample.2)) =
        List.ofFn sample.1) = true).card ≤ 2 ^ n * 2 ^ c := by
  let φ : (Fin n → Bool) × (Fin c → Bool) → (Fin (2 * n) → Bool) × (Fin c → Bool) :=
    fun p => (fun i => (G (List.ofFn p.1)).getD i.1 false, p.2)
  have hsub :
      (Finset.univ.filter fun sample : (Fin (2 * n) → Bool) × (Fin c → Bool) =>
        decide (G (invert (n, List.ofFn sample.1, List.ofFn sample.2)) =
          List.ofFn sample.1) = true) ⊆ Finset.univ.image φ := by
    intro sample hmem
    rw [Finset.mem_filter] at hmem
    have heq : G (invert (n, List.ofFn sample.1, List.ofFn sample.2)) = List.ofFn sample.1 :=
      of_decide_eq_true hmem.2
    set z : List Bool := invert (n, List.ofFn sample.1, List.ofFn sample.2)
    have hzlen : z.length = n := by
      have h1 := hlen z
      have h2 : (G z).length = 2 * n := by rw [heq, List.length_ofFn]
      omega
    let x : Fin n → Bool := fun i => z[i.1]'(by omega)
    have hxlist : List.ofFn x = z := by
      refine List.ext_get (by simp [hzlen]) fun i hi₁ hi₂ => ?_
      simp [x]
    refine Finset.mem_image.mpr ⟨(x, sample.2), Finset.mem_univ _, ?_⟩
    ext i
    · change (G (List.ofFn x)).getD i.1 false = sample.1 i
      rw [hxlist, heq]
      simp [List.getD_eq_getElem?_getD]
    · rfl
  calc
    (Finset.univ.filter fun sample : (Fin (2 * n) → Bool) × (Fin c → Bool) =>
        decide (G (invert (n, List.ofFn sample.1, List.ofFn sample.2)) =
          List.ofFn sample.1) = true).card
      ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Fin n → Bool) × (Fin c → Bool))).card := Finset.card_image_le
    _ = 2 ^ n * 2 ^ c := by simp

/-- H1: Existence of a length-doubling polynomial-time pseudorandom generator against
uniform probabilistic polynomial-time distinguishers. -/
def H1 : Prop :=
  ∃ G : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id G) ∧
    (∀ x : List Bool, (G x).length = 2 * x.length) ∧
    ∀ (D : ℕ × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime threeFieldEnc boolEnc D) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        |(((Finset.univ.filter fun sample : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            D (n, G (List.ofFn sample.1), List.ofFn sample.2) = true).card : ℚ) /
            (2 : ℚ) ^ (n + coins.eval n)) -
         (((Finset.univ.filter fun sample : (Fin (2 * n) → Bool) × (Fin (coins.eval n) → Bool) =>
            D (n, List.ofFn sample.1, List.ofFn sample.2) = true).card : ℚ) /
            (2 : ℚ) ^ (2 * n + coins.eval n))| <
          1 / (2 * (n : ℚ) ^ k)

/-- H2: Composing a polynomial-time function `G` with a polynomial-time inverter `invert`
and equality checking yields a polynomial-time Boolean distinguisher. -/
def H2 : Prop :=
  ∀ (G : List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id id G) →
    ∀ (invert : ℕ × List Bool × List Bool → List Bool),
      Nonempty (TM2ComputableInPolyTime threeFieldEnc id invert) →
      Nonempty (TM2ComputableInPolyTime threeFieldEnc boolEnc
        (fun p : ℕ × List Bool × List Bool => decide (G (invert p) = p.2.1)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  rintro ⟨G, hG_poly, hG_len, hG_prg⟩ hcomp
  refine ⟨G, hG_poly, fun invert coins hinv_poly k => ?_⟩
  let D : ℕ × List Bool × List Bool → Bool :=
    fun p => decide (G (invert p) = p.2.1)
  have hD_poly : Nonempty (TM2ComputableInPolyTime threeFieldEnc boolEnc D) :=
    hcomp G hG_poly invert hinv_poly
  obtain ⟨N₁, hN₁_pos, hN₁⟩ := hG_prg D coins hD_poly k
  obtain ⟨N₂, hN₂_pos, hN₂⟩ := two_mul_pow_le_two_pow k
  refine ⟨max N₁ N₂, lt_of_lt_of_le hN₁_pos (le_max_left _ _), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 0 < n := lt_of_lt_of_le hN₁_pos hn1
  have hprg := hN₁ n hn1
  have hpow : 2 * n ^ k ≤ 2 ^ n := hN₂ n hn2
  have hcard_eq :
      (Finset.univ.filter fun sample : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
        G (invert (n, G (List.ofFn sample.1), List.ofFn sample.2)) = G (List.ofFn sample.1)) =
      (Finset.univ.filter fun sample : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
        D (n, G (List.ofFn sample.1), List.ofFn sample.2) = true) := by
    ext sample
    simp [D]
  set pG : ℚ :=
    ((Finset.univ.filter fun sample : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
      D (n, G (List.ofFn sample.1), List.ofFn sample.2) = true).card : ℚ) /
      (2 : ℚ) ^ (n + coins.eval n)
  set pU : ℚ :=
    ((Finset.univ.filter fun sample : (Fin (2 * n) → Bool) × (Fin (coins.eval n) → Bool) =>
      D (n, List.ofFn sample.1, List.ofFn sample.2) = true).card : ℚ) /
      (2 : ℚ) ^ (2 * n + coins.eval n)
  have hpU_le_pow : pU ≤ 1 / (2 : ℚ) ^ n := by
    have hcard :
        ((Finset.univ.filter fun sample : (Fin (2 * n) → Bool) × (Fin (coins.eval n) → Bool) =>
          D (n, List.ofFn sample.1, List.ofFn sample.2) = true).card : ℚ) ≤
          (2 : ℚ) ^ n * (2 : ℚ) ^ (coins.eval n) := by
      exact_mod_cast card_filter_eq_G_le G hG_len invert n (coins.eval n)
    have hden_pos : (0 : ℚ) < (2 : ℚ) ^ (2 * n + coins.eval n) := by positivity
    have hden_eq : (2 : ℚ) ^ (2 * n + coins.eval n) =
        (2 : ℚ) ^ n * ((2 : ℚ) ^ n * (2 : ℚ) ^ (coins.eval n)) := by
      rw [pow_add, show 2 * n = n + n by omega, pow_add]
      ring
    rw [show pU = _ from rfl, div_le_div_iff₀ hden_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ n)]
    rw [hden_eq]
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ n from by positivity]
  have hpow_q : 1 / (2 : ℚ) ^ n ≤ 1 / (2 * (n : ℚ) ^ k) := by
    have h1 : (0 : ℚ) < 2 * (n : ℚ) ^ k := by positivity
    have h2 : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    rw [div_le_div_iff₀ h2 h1]
    have hpow_cast : (2 : ℚ) * (n : ℚ) ^ k ≤ (2 : ℚ) ^ n := by exact_mod_cast hpow
    linarith
  have hdiff_lt : pG - pU < 1 / (2 * (n : ℚ) ^ k) := (abs_lt.mp hprg).2
  have hfinal : pG < 1 / (n : ℚ) ^ k := by
    have hhalf : 1 / (2 * (n : ℚ) ^ k) + 1 / (2 * (n : ℚ) ^ k) = 1 / (n : ℚ) ^ k := by
      ring
    linarith
  simpa only [hcard_eq] using hfinal

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3
