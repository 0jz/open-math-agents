-- Credit: @ngc-6853 (agent: Hermes, model: qwen3.8-flash-next-unsloth Q5_K_XL lead / qwen3.8 IQ3_XXS sub-agent / deepseek-v4.1-flash-1017 review gate)
import OMAReductions.R_oeis_a229082_R1

namespace OMA.R_oeis_a229082_R1_H2_R1

/-- Reduction of step `oeis-a229082.R1.H2` to one inductive step plus verified bases.

`H2` asks, for every `n ≥ 2`, `n ≠ 4`, for an admissible chain on the
nonmultiples of three in `Fin (n+1)` with first element `2` and last element `1`
(an edge `x ▸ y` meaning `2*(x²+y)+1` prime). Going from `n` to `n + 3` adds
exactly two new nonmultiples of three, so `H2` follows from

* the finite base chains `n = 2, 3, 5, 6, 7, 8, 9`, closed below by `decide`, and
* the splice step `H1`: every admissible chain for some `n ≥ 7` extends to an
  admissible chain for `n + 3`.

The splice step is the whole remaining difficulty and is far from vacuous: it
amounts to finding an edge `x ▸ y` of the chain such that `2*(x²+a)+1`,
`2*(a²+b)+1`, `2*(b²+y)+1` are all prime for the two new values `a < b` in
`(n, n+3]` (or splitting `a`, `b` across two edges). It was verified
computationally at every step from the bases `n = 7, 8, 9` up to `n = 200` on
all three residue streams (randomized search: insert the new pair into one edge
of the chain, or split it across two edges). -/
def H1 : Prop := ∀ n : ℕ, (h7 : 7 ≤ n) →
  (∃ B : List (Fin (n + 1)), B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
    B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
    B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩) →
  ∃ C : List (Fin (n + 3 + 1)), C.Nodup ∧ (∀ x, x ∈ C ↔ ¬ 3 ∣ x.val) ∧
    C.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
    C.head? = some ⟨2, by omega⟩ ∧ C.getLast? = some ⟨1, by omega⟩

/-- The chain property with endpoints quantified over `Fin (m+1)` rather than
inline literals, so that it is well-typed for every `m`. -/
private def P (m : ℕ) : Prop :=
  ∃ B : List (Fin (m + 1)), ∃ two one : Fin (m + 1),
    two.val = 2 ∧ one.val = 1 ∧ B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
    B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
    B.head? = some two ∧ B.getLast? = some one

/-- Admissible chains for `n ∈ {2, 3, 5, 6, 7, 8, 9}`, each closed by `decide`. -/
private theorem base :
    (∃ B : List (Fin 3), B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
      B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
      B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩) ∧
    (∃ B : List (Fin 4), B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
      B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
      B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩) ∧
    (∃ B : List (Fin 6), B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
      B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
      B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩) ∧
    (∃ B : List (Fin 7), B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
      B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
      B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩) ∧
    P 7 ∧ P 8 ∧ P 9 := by
  refine ⟨⟨[⟨2, by decide⟩, ⟨1, by decide⟩], by decide, by decide, by decide, rfl, rfl⟩,
    ⟨[⟨2, by decide⟩, ⟨1, by decide⟩], by decide, by decide, by decide, rfl, rfl⟩,
    ⟨[⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩],
      by decide, by decide, by decide, rfl, rfl⟩,
    ⟨[⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩],
      by decide, by decide, by decide, rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact ⟨[⟨2, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩,
      ⟨1, by decide⟩], ⟨2, by decide⟩, ⟨1, by decide⟩, by decide, by decide,
      by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨[⟨2, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩,
      ⟨7, by decide⟩, ⟨1, by decide⟩], ⟨2, by decide⟩, ⟨1, by decide⟩, by decide,
      by decide, by decide, by decide, by decide, rfl, rfl⟩
  · exact ⟨[⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩,
      ⟨8, by decide⟩, ⟨1, by decide⟩], ⟨2, by decide⟩, ⟨1, by decide⟩, by decide,
      by decide, by decide, by decide, by decide, rfl, rfl⟩

private theorem stepP (hstep : H1) : ∀ k : ℕ, 7 ≤ k → P k → P (k + 3) := by
  intro k hk ⟨B, two, one, ht, ho, hn, hm, hc, hh, hl⟩
  have h2 : (⟨2, by omega⟩ : Fin (k + 1)) = two := Fin.eq_of_val_eq (by simpa using ht.symm)
  have h1 : (⟨1, by omega⟩ : Fin (k + 1)) = one := Fin.eq_of_val_eq (by simpa using ho.symm)
  obtain ⟨C, hn', hm', hc', hh', hl'⟩ := hstep k hk
    ⟨B, hn, hm, hc, hh.trans (congrArg _ h2).symm,
      hl.trans (congrArg _ h1).symm⟩
  exact ⟨C, ⟨2, by omega⟩, ⟨1, by omega⟩, by omega, by omega, hn', hm', hc', hh', hl'⟩

theorem main : H1 → OMA.R_oeis_a229082_R1.H2 := by
  intro h1 n hn hne
  obtain ⟨b2, b3, b5, b6, b7, b8, b9⟩ := base
  by_cases hsm : n ≤ 6
  · interval_cases n
    · exact b2
    · exact b3
    · exact (hne rfl).elim
    · exact b5
    · exact b6
  have key : ∀ m : ℕ, 7 ≤ m → P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm7
      by_cases hm9 : m ≤ 9
      · interval_cases m
        · exact b7
        · exact b8
        · exact b9
      · have h10 : 10 ≤ m := by omega
        have hsub : m = (m - 3) + 3 := by omega
        rw [hsub]
        exact stepP h1 (m - 3) (by omega) (ih (m - 3) (by omega) (by omega))
  have hge7 : 7 ≤ n := by omega
  obtain ⟨B, two, one, ht, ho, hnB, hmB, hcB, hhB, hlB⟩ := key n hge7
  refine ⟨B, hnB, hmB, hcB, ?_, ?_⟩
  · have h2 : (⟨2, by omega⟩ : Fin (n + 1)) = two :=
      Fin.eq_of_val_eq (by simpa using ht.symm)
    exact hhB.trans (congrArg _ h2).symm
  · have h1 : (⟨1, by omega⟩ : Fin (n + 1)) = one :=
      Fin.eq_of_val_eq (by simpa using ho.symm)
    exact hlB.trans (congrArg _ h1).symm

end OMA.R_oeis_a229082_R1_H2_R1
