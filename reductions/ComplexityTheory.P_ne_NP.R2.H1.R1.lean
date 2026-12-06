import OMAReductions.R_ComplexityTheory_P_ne_NP_R2
import Mathlib

/-!
# Bit-by-Bit Self-Reducibility for Bounded NP Witness Search

Reduces `ComplexityTheory.P_ne_NP.R2.H1` (polynomial-time bounded witness search from `NP ⊆ P`)
to the two standard components of bit-by-bit prefix search (Arora-Barak / Goldreich):

- `H1`: For any polynomial-time verifier `R : (List Bool × List Bool) → Bool`, the prefix-extension
  decision problem `L_ext` (deciding whether a given prefix `pref` can be extended to a valid
  witness `pref ++ suf` of length `≤ budget.length` for `x`, encoded via `encodeTriple`) lies in `NP`.
- `H2`: Running the adaptive `budget.length`-step bit-by-bit prefix search `findFromOracle R oracle`
  with a polynomial-time verifier `R` and polynomial-time prefix-extension oracle `oracle`
  is computable in polynomial time.

In `main`, assuming `NP ⊆ P`, `H1` supplies a polynomial-time prefix-extension oracle `oracle`,
`H2` gives `IsPolyTime (findFromOracle R oracle)`, and induction on the remaining budget proves
exact soundness and completeness of `findFromOracle R oracle`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H1_R1

open ComplexityTheory

/-- Self-delimiting bit-doubling encoder: maps `false ↦ [false, false]` and `true ↦ [false, true]`,
reserving `[true, true]` as an unambiguous field separator. -/
def encodeBits (xs : List Bool) : List Bool :=
  xs.flatMap fun b => [false, b]

/-- Unambiguous bitstring encoding of a triple `(x, budget, pref)`. -/
def encodeTriple (x budget pref : List Bool) : List Bool :=
  encodeBits x ++ [true, true] ++ encodeBits budget ++ [true, true] ++ encodeBits pref

/-- Bit-by-bit prefix search extending `pref` by at most `rem` bits using `oracle`. -/
def searchFrom (R : (List Bool × List Bool) → Bool) (oracle : List Bool → Bool)
    (x budget : List Bool) : ℕ → List Bool → List Bool
  | 0, pref => pref
  | rem + 1, pref =>
    if R (x, pref) = true then
      pref
    else if oracle (encodeTriple x budget (pref ++ [false])) = true then
      searchFrom R oracle x budget rem (pref ++ [false])
    else
      searchFrom R oracle x budget rem (pref ++ [true])

/-- Bounded witness finder built from `R` and a prefix-extension `oracle`:
returns `[]` if no bounded witness exists, and `true :: w` otherwise. -/
def findFromOracle (R : (List Bool × List Bool) → Bool) (oracle : List Bool → Bool)
    (p : List Bool × List Bool) : List Bool :=
  if oracle (encodeTriple p.1 p.2 []) = true then
    true :: searchFrom R oracle p.1 p.2 p.2.length []
  else
    []

private lemma searchFrom_spec (R : (List Bool × List Bool) → Bool) (oracle : List Bool → Bool)
    (x budget : List Bool)
    (horacle : ∀ pref : List Bool,
      oracle (encodeTriple x budget pref) = true ↔
        ∃ suf : List Bool, pref.length + suf.length ≤ budget.length ∧ R (x, pref ++ suf) = true) :
    ∀ (rem : ℕ) (pref : List Bool),
      pref.length + rem = budget.length →
      (∃ suf : List Bool, pref.length + suf.length ≤ budget.length ∧ R (x, pref ++ suf) = true) →
      (searchFrom R oracle x budget rem pref).length ≤ budget.length ∧
      R (x, searchFrom R oracle x budget rem pref) = true
  | 0, pref, hlen, ⟨suf, hsuf_len, hsuf_R⟩ => by
    have hsuf_nil : suf = [] := by
      cases suf with
      | nil => rfl
      | cons _ _ => simp at hsuf_len; omega
    subst hsuf_nil
    simp only [searchFrom, List.append_nil] at hsuf_R ⊢
    exact ⟨by omega, hsuf_R⟩
  | rem + 1, pref, hlen, ⟨suf, hsuf_len, hsuf_R⟩ => by
    simp only [searchFrom]
    by_cases hnow : R (x, pref) = true
    · rw [if_pos hnow]
      exact ⟨by omega, hnow⟩
    · rw [if_neg hnow]
      by_cases h0 : oracle (encodeTriple x budget (pref ++ [false])) = true
      · rw [if_pos h0]
        have hext0 := (horacle (pref ++ [false])).mp h0
        exact searchFrom_spec R oracle x budget horacle rem (pref ++ [false])
          (by simp; omega) hext0
      · rw [if_neg h0]
        have hsuf_ne : suf ≠ [] := by
          intro hnil
          subst hnil
          simp only [List.append_nil] at hsuf_R
          exact hnow hsuf_R
        cases hsuf_eq : suf with
        | nil => exact absurd hsuf_eq hsuf_ne
        | cons b suf' =>
          subst hsuf_eq
          cases b with
          | false =>
            have hext0 : ∃ s : List Bool,
                (pref ++ [false]).length + s.length ≤ budget.length ∧
                  R (x, (pref ++ [false]) ++ s) = true := by
              refine ⟨suf', ?_, ?_⟩
              · simp at hsuf_len ⊢; omega
              · simpa [List.append_assoc] using hsuf_R
            exact absurd ((horacle (pref ++ [false])).mpr hext0) h0
          | true =>
            have hext1 : ∃ s : List Bool,
                (pref ++ [true]).length + s.length ≤ budget.length ∧
                  R (x, (pref ++ [true]) ++ s) = true := by
              refine ⟨suf', ?_, ?_⟩
              · simp at hsuf_len ⊢; omega
              · simpa [List.append_assoc] using hsuf_R
            exact searchFrom_spec R oracle x budget horacle rem (pref ++ [true])
              (by simp; omega) hext1

/-- H1: For every polynomial-time verifier `R`, the prefix-extension decision problem
on `encodeTriple x budget pref` belongs to `NP`. -/
def H1 : Prop :=
  ∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
    ∃ L_ext : DecisionProblem, L_ext ∈ NP ∧
      ∀ x budget pref : List Bool,
        L_ext (encodeTriple x budget pref) = true ↔
          ∃ suf : List Bool, pref.length + suf.length ≤ budget.length ∧ R (x, pref ++ suf) = true

/-- H2: Adaptive bit-by-bit prefix search `findFromOracle R oracle` is computable in
polynomial time whenever both `R` and `oracle` are polynomial-time computable. -/
def H2 : Prop :=
  ∀ (R : (List Bool × List Bool) → Bool) (oracle : List Bool → Bool),
    IsPolyTime R → IsPolyTime oracle → IsPolyTime (findFromOracle R oracle)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2.H1 := by
  intro h1 h2 hNP_P R hR
  obtain ⟨oracle, horacle_NP, horacle_spec⟩ := h1 R hR
  have horacle_P : IsPolyTime oracle := hNP_P oracle horacle_NP
  refine ⟨findFromOracle R oracle, h2 R oracle hR horacle_P, fun x budget => ?_⟩
  have hroot : oracle (encodeTriple x budget []) = true ↔
      ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true := by
    simpa using horacle_spec x budget []
  constructor
  · constructor
    · intro hempty hex
      have htrue : oracle (encodeTriple x budget []) = true := hroot.mpr hex
      simp [findFromOracle, htrue] at hempty
    · intro hno
      have hfalse : oracle (encodeTriple x budget []) = false := by
        cases hval : oracle (encodeTriple x budget []) with
        | false => rfl
        | true => exact absurd (hroot.mp hval) hno
      simp [findFromOracle, hfalse]
  · intro hne
    have htrue : oracle (encodeTriple x budget []) = true := by
      cases hval : oracle (encodeTriple x budget []) with
      | true => rfl
      | false =>
        simp [findFromOracle, hval] at hne
    have hex : ∃ suf : List Bool, ([] : List Bool).length + suf.length ≤ budget.length ∧
        R (x, [] ++ suf) = true := (horacle_spec x budget []).mp htrue
    have hspec := searchFrom_spec R oracle x budget (horacle_spec x budget) budget.length []
      (by simp) hex
    refine ⟨searchFrom R oracle x budget budget.length [], hspec.1, hspec.2, ?_⟩
    simp [findFromOracle, htrue]

end OMA.R_ComplexityTheory_P_ne_NP_R2_H1_R1
