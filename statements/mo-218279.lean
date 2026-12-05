import Mathlib

/-!
# Finding $U,V$ in Thompson's Formula

Source: https://mathoverflow.net/questions/218279
Credit: @bufoproover

Thompson's formula says that for A, B ∈ su(n) there are U, V ∈ SU(n)
such that exp(A) exp(B) = exp(UAU† + VBV†). Here su(n) consists of
traceless skew-Hermitian complex matrices, SU(n) consists of unitary
complex matrices of determinant one, † is conjugate transpose, and exp
is the matrix exponential.

For every choice of nonzero real J_x, J_y, J_z, let
a = J_x i(σ_x ⊗ σ_x) + J_y i(σ_x ⊗ σ_y) + J_z i(σ_z ⊗ σ_z)
and b = i(σ_z ⊗ I₂). The Pauli matrices σ_x, σ_y, σ_z have respective
rows (0, 1), (1, 0); (0, −i), (i, 0); and (1, 0), (0, −1).
Here i is the imaginary unit, I₂ is the two-by-two identity, and ⊗ is
the Kronecker product. Indices start at zero, with tensor basis index
(r, s) numbered 2r + s.

For arbitrary real w₁, w₂, let A = a + w₁b and B = a + w₂b, so that
F(w₁, w₂) = exp(A) exp(B) in SU(4). Can one find suitable U, V ∈ SU(4)
explicitly from a, b, w₁, w₂, and thus write F(w₁, w₂) as
exp(UAU† + VBV†), without simply evaluating the exponentials?

The affirmative answer is stated by giving a construction and asserting
that its outputs satisfy the formula. The construction uses the two
ordered blocks (0, 3) and (1, 2) of σ_z ⊗ σ_z. In each block it uses
the traceless coordinates in the ordered basis −iσ_x, −iσ_y, −iσ_z.
It obtains the angle and axis from joint scalar trigonometric expressions
in the sum and difference of the two coordinate lengths, without forming
either matrix exponential. It uses principal arccosine and integer ceiling
to take the least angle at least the absolute difference of the lengths
with the required cosine. For a central product it uses the first
coordinate axis; for angle zero it uses opposite target vectors.
Perpendicular directions are fixed by crossing with the first coordinate
axis, or the second if that cross product vanishes. These choices describe
one construction, not extra conditions on what the source accepts as a
solution.
-/

namespace OMA.S_mo_218279

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mat₄ := Matrix (Fin 4) (Fin 4) ℂ
abbrev Vec₃ := Fin 3 → ℝ

noncomputable def pauliX : Mat₂ := !![0, 1; 1, 0]
noncomputable def pauliY : Mat₂ := !![0, -Complex.I; Complex.I, 0]
noncomputable def pauliZ : Mat₂ := !![1, 0; 0, -1]

noncomputable def kron (M N : Mat₂) : Mat₄ :=
  let e := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm
  (Matrix.kroneckerMap (fun x y : ℂ => x * y) M N).submatrix e e

noncomputable def generatorA (Jx Jy Jz : ℝ) : Mat₄ :=
  ((Jx : ℂ) * Complex.I) • kron pauliX pauliX +
    ((Jy : ℂ) * Complex.I) • kron pauliX pauliY +
    ((Jz : ℂ) * Complex.I) • kron pauliZ pauliZ

noncomputable def generatorB : Mat₄ :=
  Complex.I • kron pauliZ (1 : Mat₂)

def IsSpecialUnitary (M : Mat₄) : Prop :=
  M ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧ M.det = 1

noncomputable def length3 (x : Vec₃) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖

noncomputable def unit3 (x : Vec₃) : Vec₃ :=
  (length3 x)⁻¹ • x

noncomputable def perpendicular3 (x : Vec₃) : Vec₃ :=
  let t := crossProduct x ![1, 0, 0]
  unit3 (if dotProduct t t ≤ 0 then crossProduct x ![0, 1, 0] else t)

noncomputable def purePauli (x : Vec₃) : Mat₂ :=
  (-Complex.I) •
    ((x 0 : ℂ) • pauliX + (x 1 : ℂ) • pauliY + (x 2 : ℂ) • pauliZ)

noncomputable def rotateTo (x y : Vec₃) : Mat₂ :=
  let u := unit3 x
  let v := unit3 y
  let d := dotProduct u v
  if d ≤ -1 then purePauli (perpendicular3 u)
  else
    let k := Real.sqrt (2 * (1 + d))
    (((1 + d) / k : ℝ) : ℂ) • (1 : Mat₂) +
      purePauli (k⁻¹ • crossProduct u v)

noncomputable def firstAngle (phase lower : ℝ) : ℝ :=
  let period := 2 * Real.pi
  phase + period * (Int.ceil ((lower - phase) / period) : ℝ)

noncomputable def blockConjugators (x y : Vec₃) : Mat₂ × Mat₂ :=
  let r := length3 x
  let s := length3 y
  let u : Vec₃ := r⁻¹ • x
  let v : Vec₃ := s⁻¹ • y
  let d := dotProduct u v
  let cPlus := Real.cos (r + s)
  let cMinus := Real.cos (r - s)
  let c := ((1 + d) * cPlus + (1 - d) * cMinus) / 2
  let θ := Real.arccos c
  let lower := |r - s|
  let L := min (firstAngle θ lower) (firstAngle (-θ) lower)
  if L ≤ 0 then (1, rotateTo y (-x))
  else
    let q : Vec₃ :=
      (Real.sin (r + s) / 2) • (u + v) +
        (Real.sin (r - s) / 2) • (u - v) +
        ((cMinus - cPlus) / 2) • crossProduct u v
    let n : Vec₃ :=
      if dotProduct q q ≤ 0 then ![1, 0, 0] else (Real.sin L)⁻¹ • q
    let h := (L ^ 2 + r ^ 2 - s ^ 2) / (2 * L)
    let p : Vec₃ := h • n + Real.sqrt (r ^ 2 - h ^ 2) • perpendicular3 n
    (rotateTo x p, rotateTo y (L • n - p))

noncomputable def blockCoordinates (M : Mat₄) (j k : Fin 4) : Vec₃ :=
  ![-(M j k).im, -(M j k).re, ((M k k).im - (M j j).im) / 2]

noncomputable def assembleBlocks (P Q : Mat₂) : Mat₄ :=
  let e : Fin 4 → Sum (Fin 2) (Fin 2) :=
    ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]
  (Matrix.fromBlocks P (0 : Mat₂) (0 : Mat₂) Q).submatrix e e

noncomputable def conjugators (a b : Mat₄) (w₁ w₂ : ℝ) : Mat₄ × Mat₄ :=
  let A := a + (w₁ : ℂ) • b
  let B := a + (w₂ : ℂ) • b
  let P := blockConjugators (blockCoordinates A 0 3) (blockCoordinates B 0 3)
  let Q := blockConjugators (blockCoordinates A 1 2) (blockCoordinates B 1 2)
  (assembleBlocks P.1 Q.1, assembleBlocks P.2 Q.2)

theorem main :
    ∀ (Jx Jy Jz : ℝ), Jx ≠ 0 → Jy ≠ 0 → Jz ≠ 0 →
      ∀ w₁ w₂ : ℝ,
        let a := generatorA Jx Jy Jz
        let b := generatorB
        let A := a + (w₁ : ℂ) • b
        let B := a + (w₂ : ℂ) • b
        let UV := conjugators a b w₁ w₂
        let U := UV.1
        let V := UV.2
        IsSpecialUnitary U ∧ IsSpecialUnitary V ∧
          NormedSpace.exp A * NormedSpace.exp B =
            NormedSpace.exp (U * A * U.conjTranspose + V * B * V.conjTranspose) := by
  sorry

end OMA.S_mo_218279
