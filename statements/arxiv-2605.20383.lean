import Mathlib

/-!
# Dual Affine Robinson-Schensted Correspondence

Source: https://arxiv.org/abs/2605.20383
Credit: @bufoproover

Conjecture 6.1 of Huang and Zhang. Let `n` be positive and let `F` and `G`
be complete affine flags in `ℂ((z))^n` in relative position `w`. Here `w`
is a bijection of the integers with `w(a+n) = w(a)+n`, with no sum
condition on its window. For a generic Laurent-series linear operator
`T` lowering both flags, the Jordan type of the induced operator on
`F_i / (F_i ∩ G_j)` is the partition at `(i,j)` in the dual affine
growth diagram of `w`, simultaneously for all integers `i,j`.

The lattice chains are increasing, with one-dimensional complex successive
quotients and with `F_(i+n) = z⁻¹ F_i` and `G_(j+n) = z⁻¹ G_j`, where
`z` is the uniformizer. In the coordinate model, `z^a e_r` has label
`r+1-na` for `0 ≤ r < n`. Relative position `w` means that in common
Laurent-series coordinates `F_i` allows labels at most `i` and `G_j`
allows labels `b` with `w⁻¹(b) ≤ j`. The diagram label is the ordinary
row-insertion shape of the values `w(c)` with `c > j` and `w(c) ≤ i`,
read in increasing order of `c`. The empty word gives the empty partition.

Lowering means `T(F_i) ⊆ F_(i-1)` and `T(G_j) ⊆ G_(j-1)` at every
index. Generic means on a single nonempty open set in the coefficient
Zariski topology on the common lowering operators. Basic opens are
nonvanishing loci of polynomials in finitely many complex Laurent
coefficients of the matrix entries of `T`.

Jordan type is specified by the ranks of all nonnegative powers on the
finite-dimensional complex quotient. For block sizes `b`, the rank of
the `k`-th power is the sum of `max(b-k,0)` over the blocks. Since
`F_i / (F_i ∩ G_j)` embeds into the ambient space modulo `G_j`, this
rank is the complex dimension of the image of `T^k(F_i)` in that ambient
quotient.
-/

namespace OMA.S_arxiv_2605_20383

abbrev LaurentField := LaurentSeries ℂ

abbrev Ambient (n : ℕ) := Fin n → LaurentField

abbrev FlagChain (n : ℕ) := ℤ → Submodule ℂ (Ambient n)

def coordinateLattice (n : ℕ) (w : Equiv.Perm ℤ) (i : ℤ) :
    Submodule ℂ (Ambient n) :=
  Submodule.span ℂ
    {v : Ambient n | ∀ (r : Fin n) (a : ℤ),
      i < w.symm ((r.val : ℤ) + 1 - (n : ℤ) * a) → (v r).coeff a = 0}

def InRelativePosition {n : ℕ} (w : Equiv.Perm ℤ) (F G : FlagChain n) : Prop :=
  ∃ g : Ambient n ≃ₗ[LaurentField] Ambient n,
    ∀ (i : ℤ) (v : Ambient n),
      (g v ∈ F i ↔ v ∈ coordinateLattice n (Equiv.refl ℤ) i) ∧
      (g v ∈ G i ↔ v ∈ coordinateLattice n w i)

abbrev CommonLowering {n : ℕ} (F G : FlagChain n) :=
  {T : Module.End LaurentField (Ambient n) //
    ∀ (i : ℤ) (v : Ambient n),
      (v ∈ F i → T v ∈ F (i - 1)) ∧
      (v ∈ G i → T v ∈ G (i - 1))}

noncomputable def operatorCoeff {n : ℕ} (T : Module.End LaurentField (Ambient n))
    (a : Fin n × Fin n × ℤ) : ℂ :=
  (T (fun r => if r = a.2.1 then 1 else 0) a.1).coeff a.2.2

abbrev coefficientTopology {n : ℕ} (F G : FlagChain n) :
    TopologicalSpace (CommonLowering F G) :=
  TopologicalSpace.generateFrom
    (Set.range (fun p : MvPolynomial (Fin n × Fin n × ℤ) ℂ =>
      {T : CommonLowering F G | MvPolynomial.eval (operatorCoeff T.val) p ≠ 0}))

def insertRow (x : ℤ) : List ℤ → List ℤ × Option ℤ
  | [] => ([x], none)
  | y :: ys =>
      if x < y then (x :: ys, some y)
      else
        let (row, bumped) := insertRow x ys
        (y :: row, bumped)

def insertTableau (x : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => [[x]]
  | row :: rows =>
      match insertRow x row with
      | (rowNew, none) => rowNew :: rows
      | (rowNew, some y) => rowNew :: insertTableau y rows

def growthLabel (n : ℕ) (w : Equiv.Perm ℤ) (i j : ℤ) : List ℕ :=
  -- Periodicity bounds every absolute displacement by this window sum.
  let bound : ℕ :=
    ((List.range n).map (fun r => (w ((r : ℤ) + 1) - ((r : ℤ) + 1)).natAbs)).sum
  let columns :=
    (List.range (i + (bound : ℤ) - j).toNat).map (fun r => j + 1 + (r : ℤ))
  let word := (columns.filter (fun c => decide (w c ≤ i))).map (fun c => w c)
  (word.foldl (fun rows x => insertTableau x rows) []).map List.length

noncomputable def quotientPowerRank {n : ℕ} (T : Module.End LaurentField (Ambient n))
    (F G : Submodule ℂ (Ambient n)) (k : ℕ) : ℕ :=
  let S := Submodule.span ℂ
    ((fun v : Ambient n => G.mkQ ((T ^ k) v)) '' (F : Set (Ambient n)))
  Module.finrank ℂ ↥S

theorem main :
    ∀ (n : ℕ), 0 < n →
      ∀ (w : Equiv.Perm ℤ), (∀ a : ℤ, w (a + (n : ℤ)) = w a + (n : ℤ)) →
      ∀ (F G : FlagChain n), InRelativePosition w F G →
        ∃ U : Set (CommonLowering F G),
          U.Nonempty ∧ @IsOpen (CommonLowering F G) (coefficientTopology F G) U ∧
          ∀ T ∈ U, ∀ (i j : ℤ) (k : ℕ),
            quotientPowerRank T.val (F i) (G j) k =
              ((growthLabel n w i j).map (fun b => b - k)).sum := by
  sorry

end OMA.S_arxiv_2605_20383
