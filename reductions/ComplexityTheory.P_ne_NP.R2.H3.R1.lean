import OMAReductions.R_ComplexityTheory_P_ne_NP_R2
import Mathlib

/-!
# Streaming Circuit-MCSP Lower Bound Reduction for `ComplexityTheory.P_ne_NP.R2.H3`

Reduces `ComplexityTheory.P_ne_NP.R2.H3` (existence of a polynomial-time evaluator whose
short-code truth tables cannot be recognized in one streaming pass with polynomial-time
updates and polynomial state) to an explicit **NAND-circuit MCSP streaming lower bound**
(McKay, Murray, and Williams, STOC 2019):

- `parseUnary` / `parseGate` / `parseCircuit` decode any bitstring `code : List Bool` into a
  sequence of 2-input NAND gates `(wire1, wire2)` over the `n` input wires `addr : List Bool`.
- `evalCircuit (code, addr)` evaluates the decoded NAND circuit on input `addr` and outputs
  the last wire value (defaulting to `false` on empty wires).

The reduction splits `ComplexityTheory.P_ne_NP.R2.H3` into two concrete hypotheses:
- `H1`: `evalCircuit` is computable in polynomial time (`IsPolyTime evalCircuit`).
- `H2`: No polynomial-time one-pass streaming algorithm `(init, step, out)` with strictly
  monomial state bound `(n + 2) ^ m` can recognize the truth tables of `(n + 1) ^ 4`-bit
  NAND circuits.

In `main`, we prove the elementary uniform bound `(n + 1) ^ k + k ≤ (n + 2) ^ (k + 1)` for all
`n k : ℕ` and transfer any streaming recognizer with `(n + 1) ^ k + k` state to `H2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1

open ComplexityTheory

/-- Parse a unary-delimited natural number (`k` copies of `true` followed by `false`),
returning `(k, remainingBits)`. -/
def parseUnary : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: rest => (0, rest)
  | true :: rest =>
    let (k, tail) := parseUnary rest
    (k + 1, tail)

private lemma parseUnary_length_le : ∀ xs : List Bool, (parseUnary xs).2.length ≤ xs.length
  | [] => le_rfl
  | false :: _ => Nat.le_succ _
  | true :: rest => Nat.le_trans (parseUnary_length_le rest) (Nat.le_succ _)

/-- Parse one 2-input NAND gate `(wire1, wire2)` from a bitstring, returning `none` if empty. -/
def parseGate : List Bool → Option ((ℕ × ℕ) × List Bool)
  | [] => none
  | b :: rest =>
    let (i, r1) := parseUnary (b :: rest)
    let (j, r2) := parseUnary r1
    some ((i, j), r2)

private lemma parseGate_length_lt {xs : List Bool} {g : ℕ × ℕ} {tail : List Bool}
    (h : parseGate xs = some (g, tail)) : tail.length < xs.length := by
  cases xs with
  | nil => simp [parseGate] at h
  | cons b rest =>
    cases b with
    | false =>
      simp only [parseGate, parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact Nat.lt_succ_of_le (parseUnary_length_le rest)
    | true =>
      simp only [parseGate, parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      have h1 : (parseUnary rest).2.length ≤ rest.length := parseUnary_length_le rest
      have h2 : (parseUnary (parseUnary rest).2).2.length ≤ (parseUnary rest).2.length :=
        parseUnary_length_le _
      exact Nat.lt_succ_of_le (le_trans h2 h1)

/-- Decode a bitstring into a list of 2-input NAND gates. -/
def parseCircuit (xs : List Bool) : List (ℕ × ℕ) :=
  match h : parseGate xs with
  | none => []
  | some (g, tail) =>
    have _ : tail.length < xs.length := parseGate_length_lt h
    g :: parseCircuit tail
termination_by xs.length

/-- Evaluate a list of NAND gates sequentially, appending each gate's output to the wire array. -/
def evalGates (wires : List Bool) : List (ℕ × ℕ) → List Bool
  | [] => wires
  | (i, j) :: gs =>
    let outBit := !(wires.getD i false && wires.getD j false)
    evalGates (wires ++ [outBit]) gs

/-- Explicit universal NAND-circuit evaluator on `(code, addr)`. -/
def evalCircuit (p : List Bool × List Bool) : Bool :=
  (evalGates p.2 (parseCircuit p.1)).getLastD false

private lemma nat_pow_add_le_succ_pow (n k : ℕ) :
    (n + 1) ^ k + k ≤ (n + 2) ^ (k + 1) := by
  have hk_le_pow : k ≤ (n + 2) ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
      have h2 : 2 ≤ n + 2 := by omega
      have hpos : 1 ≤ (n + 2) ^ m := Nat.one_le_pow m (n + 2) (by omega)
      calc
        m + 1 ≤ (n + 2) ^ m + (n + 2) ^ m := Nat.add_le_add ih hpos
        _ = 2 * (n + 2) ^ m := by ring
        _ ≤ (n + 2) * (n + 2) ^ m := Nat.mul_le_mul_right _ h2
        _ = (n + 2) ^ (m + 1) := by rw [pow_succ']
  have h1 : (n + 1) ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  calc
    (n + 1) ^ k + k ≤ (n + 2) ^ k + (n + 2) ^ k := Nat.add_le_add h1 hk_le_pow
    _ = 2 * (n + 2) ^ k := by ring
    _ ≤ (n + 2) * (n + 2) ^ k := Nat.mul_le_mul_right _ (by omega)
    _ = (n + 2) ^ (k + 1) := by rw [pow_succ']

/-- H1: The explicit universal NAND-circuit evaluator `evalCircuit` is polynomial-time computable. -/
def H1 : Prop :=
  IsPolyTime evalCircuit

/-- H2: No polynomial-time one-pass streaming algorithm with state length `≤ (n + 2) ^ m`
recognizes truth tables of `(n + 1) ^ 4`-bit NAND circuits. -/
def H2 : Prop :=
  ¬ ∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (m : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 2) ^ m) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
            ∀ addr : List Bool, addr.length = n →
              evalCircuit (code, addr) =
                (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2.H3 := by
  intro h1 h2
  refine ⟨evalCircuit, h1, fun hrec => h2 ?_⟩
  obtain ⟨init, step, out, k, hinit, hstep, hout, hstate, hcorr⟩ := hrec
  refine ⟨init, step, out, k + 1, hinit, hstep, hout, ?_, hcorr⟩
  intro n initialBits hlen
  exact le_trans (hstate n initialBits hlen) (nat_pow_add_le_succ_pow n k)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1
