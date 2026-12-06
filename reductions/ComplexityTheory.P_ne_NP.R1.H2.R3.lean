import OMAReductions.R_ComplexityTheory_P_ne_NP_R1
import Mathlib

/-!
# Cook-Levin 3-SAT Reduction of `ComplexityTheory.P_ne_NP.R1.H2`

Reduces `ComplexityTheory.P_ne_NP.R1.H2` (existence of a fixed-monomial-length polynomial-time
verifier `R` whose induced decision problem `L` is not in `P`) to the canonical 3-SAT hardness
conjecture (`3SAT ∉ P`) using an explicit, self-delimiting bitstring encoding of 3-CNF formulas:

- `parseUnary` / `parseLit` / `parse3CNF` decode any bitstring `x : List Bool` into a list of
  3-clauses, where each literal carries a polarity bit `sign : Bool` and a unary-delimited
  variable index `varIdx : ℕ` (guaranteeing `varIdx < x.length` for every literal, so every
  truth assignment of length `x.length + 1` covers all variables).
- `threeSatVerify (x, w)` checks that `w.length = x.length + 1` and that `w` satisfies every
  3-clause of `parse3CNF x`.
- `threeSatLang x` decides whether `parse3CNF x` is satisfiable by some `(x.length + 1)`-bit
  assignment.

The reduction splits `ComplexityTheory.P_ne_NP.R1.H2` into two clean hypotheses:
- `H1`: `threeSatVerify` is polynomial-time computable (`IsPolyTime threeSatVerify`).
- `H2`: `threeSatLang` is not polynomial-time decidable (`¬ IsPolyTime threeSatLang`).

In `main`, we instantiate `d := 1`, `R := threeSatVerify`, `L := threeSatLang`, and prove the
exact witness-length bound `w.length = x.length ^ 1 + 1` and the exact language characterization
via the bijection between `Fin (x.length + 1) → Bool` and `(x.length + 1)`-bit lists.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3

open ComplexityTheory

/-- A Boolean literal: `(polarity, variableIndex)` where `true` denotes positive `x_i`
and `false` denotes negated `¬x_i`. -/
abbrev Lit3 := Bool × ℕ

/-- A 3-CNF clause consisting of three literals. -/
abbrev Clause3 := Lit3 × Lit3 × Lit3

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

/-- Parse a single literal `(sign, varIdx)` from a bitstring, returning `none` if empty. -/
def parseLit : List Bool → Option (Lit3 × List Bool)
  | [] => none
  | sign :: rest =>
    let (v, tail) := parseUnary rest
    some ((sign, v), tail)

private lemma parseLit_length_lt {xs : List Bool} {l : Lit3} {tail : List Bool}
    (h : parseLit xs = some (l, tail)) : tail.length < xs.length := by
  cases xs with
  | nil => simp [parseLit] at h
  | cons b rest =>
    simp only [parseLit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact Nat.lt_succ_of_le (parseUnary_length_le rest)

/-- Decode a bitstring into a list of 3-CNF clauses. -/
def parse3CNF (xs : List Bool) : List Clause3 :=
  match h1 : parseLit xs with
  | none => []
  | some (l1, r1) =>
    match h2 : parseLit r1 with
    | none => []
    | some (l2, r2) =>
      match h3 : parseLit r2 with
      | none => []
      | some (l3, r3) =>
        have _ : r3.length < xs.length :=
          lt_trans (parseLit_length_lt h3) (lt_trans (parseLit_length_lt h2) (parseLit_length_lt h1))
        (l1, l2, l3) :: parse3CNF r3
termination_by xs.length

/-- Evaluate a literal under truth assignment `w : List Bool`. -/
def evalLit (w : List Bool) (l : Lit3) : Bool :=
  (w.getD l.2 false) == l.1

/-- Evaluate a 3-CNF clause under truth assignment `w : List Bool`. -/
def evalClause (w : List Bool) (c : Clause3) : Bool :=
  evalLit w c.1 || evalLit w c.2.1 || evalLit w c.2.2

/-- Evaluate a 3-CNF formula under truth assignment `w : List Bool`. -/
def eval3CNF (w : List Bool) (φ : List Clause3) : Bool :=
  φ.all (evalClause w)

/-- Explicit fixed-length 3-SAT verifier checking `w.length = x.length + 1` and
that `w` satisfies `parse3CNF x`. -/
def threeSatVerify (p : List Bool × List Bool) : Bool :=
  decide (p.2.length = p.1.length + 1) && eval3CNF p.2 (parse3CNF p.1)

/-- Concrete 3-SAT decision problem on bitstrings. -/
def threeSatLang (x : List Bool) : Bool :=
  decide (∃ f : Fin (x.length + 1) → Bool, eval3CNF (List.ofFn f) (parse3CNF x) = true)

/-- H1: The explicit 3-SAT verifier `threeSatVerify` is computable in polynomial time. -/
def H1 : Prop :=
  IsPolyTime threeSatVerify

/-- H2: The 3-SAT decision problem `threeSatLang` is not decidable in polynomial time. -/
def H2 : Prop :=
  ¬ IsPolyTime threeSatLang

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1.H2 := by
  intro h1 h2
  refine ⟨1, threeSatVerify, threeSatLang, h1, ?_, ?_, h2⟩
  · intro x w hw
    simp only [threeSatVerify, Bool.and_eq_true, decide_eq_true_eq] at hw
    simpa [pow_one] using hw.1
  · intro x
    simp only [threeSatLang, decide_eq_true_eq, pow_one]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨List.ofFn f, List.length_ofFn, ?_⟩
      simp only [threeSatVerify, List.length_ofFn, decide_true, Bool.true_and]
      exact hf
    · rintro ⟨w, hlen, hw⟩
      simp only [threeSatVerify, Bool.and_eq_true, decide_eq_true_eq] at hw
      let f : Fin (x.length + 1) → Bool := fun i => w[i.1]'(by omega)
      have hof : List.ofFn f = w := by
        refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi₁ hi₂ => ?_
        rw [List.getElem_ofFn]
      exact ⟨f, by rw [hof]; exact hw.2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3
