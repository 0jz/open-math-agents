import OMAReductions.R_ComplexityTheory_P_ne_NP_R2
import Mathlib

/-!
# Fixed-Length Code Padding and Big-Endian Index Reduction for `ComplexityTheory.P_ne_NP.R2.H2`

Reduces `ComplexityTheory.P_ne_NP.R2.H2` (one-pass streaming recognition of truth tables with
variable-length short codes `code.length ≤ (n + 1) ^ 4` under bounded NP witness search) to:

- `H1`: One-pass streaming recognition for **exact-length** codes (`code.length = (n + 1) ^ 4 + 1`)
  indexed by natural numbers `j < 2 ^ n` via `toBigEndian n j`.
- `H2`: Closure of `IsPolyTime` under sentinel-unpadding `unpadEval eval (padded, addr) :=
  eval (stripPad padded, addr)`, where `stripPad` discards leading `false` padding bits and the
  first `true` delimiter bit.

In `main`, we prove both:
1. The exact padding bijection between `{c : List Bool // c.length ≤ L}` and
   `{p : List Bool // p.length = L + 1}` via `stripPad`, and
2. The exact big-endian binary address bijection between `j < 2 ^ n` and
   `{addr : List Bool // addr.length = n}` with respect to `addr.foldl (fun a b => 2 * a + cond b 1 0) 0`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H2_R1

open ComplexityTheory

/-- Strip leading `false` padding bits and the first `true` sentinel bit. -/
def stripPad : List Bool → List Bool
  | [] => []
  | false :: rest => stripPad rest
  | true :: rest => rest

/-- Evaluator wrapper that unpads the first argument before invoking `eval`. -/
def unpadEval (eval : (List Bool × List Bool) → Bool) (p : List Bool × List Bool) : Bool :=
  eval (stripPad p.1, p.2)

/-- Big-endian `n`-bit binary representation of `j : ℕ`. -/
def toBigEndian : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, j => toBigEndian n (j / 2) ++ [decide (j % 2 = 1)]

private lemma stripPad_length_lt : ∀ p : List Bool, p ≠ [] → (stripPad p).length < p.length
  | [], h => absurd rfl h
  | true :: rest, _ => by simp [stripPad]
  | false :: rest, _ => by
    cases rest with
    | nil => simp [stripPad]
    | cons b bs =>
      have ih := stripPad_length_lt (b :: bs) (List.cons_ne_nil _ _)
      simp only [stripPad, List.length_cons] at ih ⊢
      omega

private lemma stripPad_replicate_false (k : ℕ) (c : List Bool) :
    stripPad (List.replicate k false ++ (true :: c)) = c := by
  induction k with
  | zero => simp [stripPad]
  | succ k ih => simpa [List.replicate_succ, stripPad] using ih

private lemma length_toBigEndian : ∀ n j : ℕ, (toBigEndian n j).length = n
  | 0, _ => rfl
  | n + 1, j => by simp [toBigEndian, length_toBigEndian n (j / 2)]

private lemma foldl_addr_step (acc : ℕ) (b : Bool) :
    [b].foldl (fun j x => 2 * j + cond x 1 0) acc = 2 * acc + cond b 1 0 := rfl

private lemma foldl_toBigEndian : ∀ (n j : ℕ), j < 2 ^ n →
    (toBigEndian n j).foldl (fun a b => 2 * a + cond b 1 0) 0 = j
  | 0, j, hj => by
    simp only [pow_zero] at hj
    simp [toBigEndian]
    omega
  | n + 1, j, hj => by
    have hdiv : j / 2 < 2 ^ n := by
      rw [pow_succ] at hj
      omega
    simp only [toBigEndian, List.foldl_append, foldl_toBigEndian n (j / 2) hdiv, List.foldl_cons,
      List.foldl_nil]
    have hmod : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private lemma foldl_addr_lt_aux : ∀ (xs : List Bool) (acc : ℕ),
    xs.foldl (fun j b => 2 * j + cond b 1 0) acc < (acc + 1) * 2 ^ xs.length
  | [], acc => by simp
  | b :: bs, acc => by
    simp only [List.foldl_cons, List.length_cons, pow_succ']
    have ih := foldl_addr_lt_aux bs (2 * acc + cond b 1 0)
    have hstep : (2 * acc + cond b 1 0 + 1) * 2 ^ bs.length ≤ (acc + 1) * (2 * 2 ^ bs.length) := by
      cases b <;> simp <;> nlinarith [Nat.two_pow_pos bs.length]
    exact lt_of_lt_of_le ih hstep

private lemma foldl_addr_lt (addr : List Bool) :
    addr.foldl (fun j b => 2 * j + cond b 1 0) 0 < 2 ^ addr.length := by
  simpa using foldl_addr_lt_aux addr 0

private lemma toBigEndian_foldl_aux : ∀ (xs : List Bool) (acc : ℕ),
    toBigEndian xs.length (xs.foldl (fun j b => 2 * j + cond b 1 0) acc) =
    xs := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro acc; rfl
  | append_singleton ys b ih =>
    intro acc
    simp only [List.length_append, List.length_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, toBigEndian]
    set m : ℕ := ys.foldl (fun j x => 2 * j + cond x 1 0) acc
    have hdiv : (2 * m + cond b 1 0) / 2 = m := by
      cases b <;> (simp; try omega)
    have hmod : decide ((2 * m + cond b 1 0) % 2 = 1) = b := by
      cases b <;> simp
    rw [hdiv, hmod, ih acc]

private lemma toBigEndian_foldl (addr : List Bool) :
    toBigEndian addr.length (addr.foldl (fun j b => 2 * j + cond b 1 0) 0) = addr :=
  toBigEndian_foldl_aux addr 0

/-- H1: Bounded NP witness search yields a polynomial-time one-pass streaming recognizer for
truth tables described by exact-length `(n + 1) ^ 4 + 1` codes indexed by `j < 2 ^ n`. -/
def H1 : Prop :=
  (∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
      ∃ find : (List Bool × List Bool) → List Bool, IsPolyTime find ∧
        ∀ x budget : List Bool,
          (find (x, budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
          (find (x, budget) ≠ [] → ∃ w : List Bool,
            w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w)) →
  ∀ eval' : (List Bool × List Bool) → Bool, IsPolyTime eval' →
  ∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length = (n + 1) ^ 4 + 1 ∧
            ∀ j : ℕ, j < 2 ^ n →
              eval' (code, toBigEndian n j) = (table[j]?).getD false)

/-- H2: Composing a polynomial-time evaluator with leading-`false` sentinel unpadding
preserves `IsPolyTime`. -/
def H2 : Prop :=
  ∀ eval : (List Bool × List Bool) → Bool, IsPolyTime eval → IsPolyTime (unpadEval eval)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2.H2 := by
  intro h1 h2 hsearch eval heval
  obtain ⟨init, step, out, k, hinit, hstep, hout, hstate, hrec⟩ :=
    h1 hsearch (unpadEval eval) (h2 eval heval)
  refine ⟨init, step, out, k, hinit, hstep, hout, hstate, fun n table hlen => ?_⟩
  rw [hrec n table hlen]
  constructor
  · rintro ⟨padded, hplen, hp⟩
    have hp_ne : padded ≠ [] := by
      intro hnil
      subst hnil
      simp at hplen
    have hstrip_le : (stripPad padded).length ≤ (n + 1) ^ 4 := by
      have hlt := stripPad_length_lt padded hp_ne
      omega
    refine ⟨stripPad padded, hstrip_le, fun addr haddr => ?_⟩
    set j : ℕ := addr.foldl (fun a b => 2 * a + cond b 1 0) 0
    have hj_lt : j < 2 ^ n := by
      rw [← haddr]
      exact foldl_addr_lt addr
    have hbe : toBigEndian n j = addr := by
      rw [← haddr]
      exact toBigEndian_foldl addr
    have hval := hp j hj_lt
    simpa only [unpadEval, hbe] using hval
  · rintro ⟨code, hclen, hc⟩
    let padded : List Bool := List.replicate ((n + 1) ^ 4 - code.length) false ++ (true :: code)
    have hplen : padded.length = (n + 1) ^ 4 + 1 := by
      simp [padded]
      omega
    have hstrip : stripPad padded = code := stripPad_replicate_false _ code
    refine ⟨padded, hplen, fun j hj => ?_⟩
    simp only [unpadEval, hstrip]
    have hbe_len : (toBigEndian n j).length = n := length_toBigEndian n j
    have hbe_val : (toBigEndian n j).foldl (fun a b => 2 * a + cond b 1 0) 0 = j :=
      foldl_toBigEndian n j hj
    simpa only [hbe_val] using hc (toBigEndian n j) hbe_len

end OMA.R_ComplexityTheory_P_ne_NP_R2_H2_R1
