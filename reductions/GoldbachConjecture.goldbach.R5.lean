import FormalConjectures.Wikipedia.GoldbachConjecture
import Mathlib

/-!
Goldbach via the two disjoint even residue classes modulo four.
The finite checker produces the stop bit of a one-state blank-tape
machine: false means the input has a prime-pair witness.
Only the checker equivalence and the residue split are proved here.
Both unbounded hypotheses remain open; no claim of a solution is made.
-/
namespace OMA.R_GoldbachConjecture_goldbach_R5

def pairExists (n : Nat) : Bool :=
  decide (∃ p : Fin (n + 1), ∃ q : Fin (n + 1),
    Nat.Prime p.val ∧ Nat.Prime q.val ∧ n = p.val + q.val)

def haltBit (n : Nat) : Bool :=
  !pairExists n

theorem pair_correct (n : Nat) :
    pairExists n = true ↔
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  unfold pairExists
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨p, q, hp, hq, he⟩
    exact ⟨p.val, q.val, hp, hq, he⟩
  · rintro ⟨p, q, hp, hq, he⟩
    exact ⟨⟨p, by omega⟩, ⟨q, by omega⟩, hp, hq, he⟩

theorem nonhalt_correct (n : Nat) :
    haltBit n = false ↔
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  rw [← pair_correct]
  unfold haltBit
  cases pairExists n <;> decide

def H1 : Prop :=
  ∀ k : Nat, haltBit (4 * k + 4) = false

def H2 : Prop :=
  ∀ k : Nat, haltBit (4 * k + 6) = false

theorem main : H1 → H2 → type_of% @GoldbachConjecture.goldbach := by
  intro h1 h2 n hn he
  obtain ⟨a, ha⟩ := he
  have hb : haltBit n = false := by
    by_cases hm : n % 4 = 0
    · have e : n = 4 * (n / 4 - 1) + 4 := by omega
      calc
        haltBit n = haltBit (4 * (n / 4 - 1) + 4) := congrArg haltBit e
        _ = false := h1 (n / 4 - 1)
    · have e : n = 4 * (n / 4 - 1) + 6 := by omega
      calc
        haltBit n = haltBit (4 * (n / 4 - 1) + 6) := congrArg haltBit e
        _ = false := h2 (n / 4 - 1)
  obtain ⟨p, q, hp, hq, hs⟩ := (nonhalt_correct n).mp hb
  exact ⟨p, q, Nat.prime_iff.mp hp, Nat.prime_iff.mp hq, hs⟩

end OMA.R_GoldbachConjecture_goldbach_R5
