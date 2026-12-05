import Mathlib

/-!
# A Characterization of Closed Ideals in $C^{\infty}(\mathbb{R}^n)$

Source: https://mathoverflow.net/questions/197819
Credit: @bufoproover

The ring of real-valued smooth functions has pointwise operations and the
weak Whitney topology: uniform convergence on compact sets of derivatives
of every finite order, including order zero. Whitney's spectral theorem
says that a function belongs to the closure of an ideal exactly when, at
every point p and for every natural number r, some member of the ideal
has the same Taylor expansion through order r at p. The member may depend
on p and r, and agreement includes order zero. ([mathoverflow.net](https://mathoverflow.net/questions/197819/a-characterization-of-closed-ideals-in-c-infty-mathbbrn))

The first question asks for Strickland's one-dimensional characterization
as a consequence of Whitney's spectral theorem. The post paraphrases it
using a single closed set and a single finite order. The intended
characterization uses a descending sequence of closed sets Xₘ, indexed
by m ≥ 0. For a closed ideal I, take Xₘ to be the set of points at which
every member of I has all derivatives of orders 0 through m equal to zero.
Then I consists exactly of the functions whose derivatives of orders 0
through m vanish on Xₘ for every m. The order-zero derivative is the
function itself. ([mathoverflow.net](https://mathoverflow.net/questions/197819/a-characterization-of-closed-ideals-in-c-infty-mathbbrn))

The second question is the coordinate-derivative intersection conjecture:
does every closed ideal in dimension n arise as an intersection of the
displayed vanishing sets? Each set is specified by a point p and a
multi-index α with natural-number entries. It requires f(p) = 0 and the
vanishing at p of ∂₁^α₁ ⋯ ∂ⱼ₋₁^αⱼ₋₁ ∂ⱼ^i f for every coordinate
1 ≤ j ≤ n and every natural exponent 0 ≤ i ≤ αⱼ. The printed αᵢ is read
as αⱼ, the bound for the exponent on ∂ⱼ, so the exponent is not capped
by the dimension. The prefix is empty for j = 1, and coordinates after
j are not differentiated. Lean labels coordinates by `Fin n`, starting
at zero. The dimension ranges over the natural numbers, and the
intersection can use any set of pairs (p, α), including the empty set.
The required equality is equality of sets of smooth functions.
([mathoverflow.net](https://mathoverflow.net/questions/197819/a-characterization-of-closed-ideals-in-c-infty-mathbbrn))
-/

namespace OMA.S_mo_197819

abbrev Smooth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContMDiffMap (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) E ℝ
    ((⊤ : ENat) : WithTop ENat)

def weakWhitneyTopology (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace (Smooth E) :=
  TopologicalSpace.generateFrom
    {U | ∃ (f : Smooth E) (K : Set E) (k : ℕ) (ε : ℝ),
      IsCompact K ∧ 0 < ε ∧
        U = {g : Smooth E | ∀ x ∈ K,
          ‖iteratedFDeriv ℝ k (g : E → ℝ) x -
            iteratedFDeriv ℝ k (f : E → ℝ) x‖ < ε}}

def whitneySpectralOnLine : Prop :=
  ∀ (I : Ideal (Smooth ℝ)) (f : Smooth ℝ),
    f ∈ @closure (Smooth ℝ) (weakWhitneyTopology ℝ) (I : Set (Smooth ℝ)) ↔
      ∀ (p : ℝ) (r : ℕ), ∃ g ∈ I, ∀ k : ℕ, k ≤ r →
        iteratedFDeriv ℝ k (f : ℝ → ℝ) p =
          iteratedFDeriv ℝ k (g : ℝ → ℝ) p

def commonJetZeros (I : Ideal (Smooth ℝ)) (m : ℕ) : Set ℝ :=
  {p | ∀ g : Smooth ℝ, g ∈ I → ∀ i : ℕ, i ≤ m →
    iteratedDeriv i (g : ℝ → ℝ) p = 0}

noncomputable def mixedPartial {n : ℕ} (β : Fin n → ℕ)
    (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  (List.ofFn (fun k : Fin n => k)).foldr
    (fun k g =>
      Nat.iterate
        (fun (h : (Fin n → ℝ) → ℝ) x =>
          lineDeriv ℝ h x (Pi.single k (1 : ℝ) : Fin n → ℝ))
        (β k) g) f

def vanishingSet {n : ℕ} (p : Fin n → ℝ) (α : Fin n → ℕ) :
    Set (Smooth (Fin n → ℝ)) :=
  {f | f p = 0 ∧ ∀ (j : Fin n) (i : ℕ), i ≤ α j →
    mixedPartial
      (fun k => if k < j then α k else if k = j then i else 0)
      (f : (Fin n → ℝ) → ℝ) p = 0}

theorem main :
    (whitneySpectralOnLine →
      ∀ I : Ideal (Smooth ℝ),
        @IsClosed (Smooth ℝ) (weakWhitneyTopology ℝ) (I : Set (Smooth ℝ)) →
        Antitone (commonJetZeros I) ∧
          (∀ m : ℕ, IsClosed (commonJetZeros I m)) ∧
          (I : Set (Smooth ℝ)) =
            {f : Smooth ℝ | ∀ (m i : ℕ), i ≤ m →
              ∀ p ∈ commonJetZeros I m, iteratedDeriv i (f : ℝ → ℝ) p = 0}) ∧
    (∀ (n : ℕ) (I : Ideal (Smooth (Fin n → ℝ))),
      @IsClosed (Smooth (Fin n → ℝ)) (weakWhitneyTopology (Fin n → ℝ))
        (I : Set (Smooth (Fin n → ℝ))) →
      ∃ S : Set ((Fin n → ℝ) × (Fin n → ℕ)),
        (I : Set (Smooth (Fin n → ℝ))) = ⋂ a ∈ S, vanishingSet a.1 a.2) := by
  sorry

end OMA.S_mo_197819
