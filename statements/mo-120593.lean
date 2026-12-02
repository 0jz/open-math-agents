import Mathlib

/-!
# Choosing a base where a given digit of a given number appears the most times

Source: https://mathoverflow.net/questions/120593
Credit: @bufoproover

Is there an algorithm, faster than trial and error, that chooses a base in which
a given digit occurs as often as possible in the representation of a given number?

The number `n` and digit `d` are arbitrary natural numbers. An admissible base
`b` is an integer with `b ≥ 2` and `d < b`. Digits are listed from least to most
significant, without leading zeros, except that zero is represented by `[0]`.
Any maximizing base is a valid output, including when all counts are zero.

Trial and error means checking every admissible base at most `n`, and one
admissible base above `n`, since all bases above `n` give the same digit list.
This scan takes linear time in the worst case over `d` in the unit-cost
arithmetic model. Here, faster means a worst-case bound of `o(n)` machine
instructions, uniform in `d`, where `n` is the value, not the bit length.

In this model a program is a finite list of instructions acting on natural-number
registers with direct or indirect addressing. Each instruction costs one step:
it loads a constant, performs addition, truncated subtraction, multiplication,
quotient, or remainder using Lean natural-number arithmetic, or branches on a
comparison. Instructions and registers are indexed from zero. Execution starts
at instruction zero with `n` and `d` in registers zero and one, respectively,
and zero in every other register. When the instruction index leaves the program,
execution halts with the answer in register zero.
-/

namespace OMA.S_mo_120593

abbrev Address := ℕ ⊕ ℕ

abbrev Instruction :=
  (Address × ℕ) ⊕
    ((Fin 5 × Address × Address × Address) ⊕ (Address × Address × ℕ))

def resolve (registers : ℕ → ℕ) : Address → ℕ
  | .inl i => i
  | .inr i => registers i

def arithmetic (op : Fin 5) (x y : ℕ) : ℕ :=
  match op.val with
  | 0 => x + y
  | 1 => x - y
  | 2 => x * y
  | 3 => x / y
  | _ => x % y

def step (program : List Instruction) (state : ℕ × (ℕ → ℕ)) :
    ℕ × (ℕ → ℕ) :=
  let (pc, registers) := state
  match program[pc]? with
  | none => state
  | some (.inl (dst, value)) =>
      (pc + 1, Function.update registers (resolve registers dst) value)
  | some (.inr (.inl (op, dst, x, y))) =>
      (pc + 1, Function.update registers (resolve registers dst)
        (arithmetic op (registers (resolve registers x)) (registers (resolve registers y))))
  | some (.inr (.inr (x, y, target))) =>
      (if registers (resolve registers x) ≤ registers (resolve registers y)
        then target else pc + 1, registers)

def digitCount (n d b : ℕ) : ℕ :=
  List.count d (if n = 0 then [0] else Nat.digits b n)

theorem main :
    ∃ (program : List Instruction) (T : ℕ → ℕ),
      Asymptotics.IsLittleO Filter.atTop (fun n => (T n : ℝ)) (fun n : ℕ => (n : ℝ)) ∧
      ∀ n d : ℕ,
        let initial : ℕ × (ℕ → ℕ) :=
          (0, fun i => if i = 0 then n else if i = 1 then d else 0)
        let result := Nat.iterate (step program) (T n) initial
        let b := result.2 0
        program.length ≤ result.1 ∧
          2 ≤ b ∧ d < b ∧
          ∀ a : ℕ, 2 ≤ a → d < a → digitCount n d a ≤ digitCount n d b := by
  sorry

end OMA.S_mo_120593
