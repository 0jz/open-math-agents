import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Example Petrov Classification

Source: https://mathoverflow.net/questions/336056

The question asks for a detailed worked example using either a null tetrad or the
Weyl Q-matrix. We use the Q-matrix for the spacetime on all of ℝ⁴ with coordinates
(t, x, y, z) and metric −dt² + dx² + dy² + exp(2y) dz², the product of the
Minkowski plane and the hyperbolic plane. Its orthonormal frame is
(∂ₜ, ∂ₓ, ∂ᵧ, exp(−y) ∂_z). All component functions depend at most on y, so the
calculation is given for every real y and applies at every point of the spacetime.

The theorem computes the frame bracket, the Levi-Civita connection by the Koszul
formula, the curvature, its Ricci and scalar contractions, and the electric and
magnetic parts of the Weyl tensor. The complex Q-matrix is already diagonal,
with a simple eigenvalue 1/3 and a double eigenvalue −1/6. The nonzero double
eigenvalue and diagonalizability give Petrov type D.
See Wylleman, Costa and Natário, Appendix B.1 (https://arxiv.org/abs/2007.15384).
-/

namespace OMA.S_mo_336056

open scoped BigOperators

noncomputable section

/-- Metric components in the coordinate frame, in order t, x, y, z. -/
def metric (y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, Real.exp (2 * y)]

/-- The coefficient of ∂ᵢ in the frame vector eᵢ. -/
def frameScale (y : ℝ) (i : Fin 4) : ℝ := if i = 3 then Real.exp (-y) else 1

def signature (i : Fin 4) : ℝ := if i = 0 then -1 else 1

def eta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal signature

/-- Action of eᵢ on a function depending only on y. -/
def frameDeriv (i : Fin 4) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if i = 2 then deriv f y else 0

/-- Coefficient of eₐ in the Lie bracket [e_b, e_c]. -/
def frameBracket (y : ℝ) (a b c : Fin 4) : ℝ :=
  (if a = c then frameDeriv b (fun s => frameScale s c) y / frameScale y a else 0) -
  (if a = b then frameDeriv c (fun s => frameScale s b) y / frameScale y a else 0)

/-- Coefficient of eₐ in ∇_(e_b) e_c, by the Koszul formula in the orthonormal frame. -/
def connection (y : ℝ) (a b c : Fin 4) : ℝ :=
  (frameBracket y a b c - signature a * signature b * frameBracket y b c a +
    signature a * signature c * frameBracket y c a b) / 2

/-- R_abcd = g(eₐ, R(e_c,e_d)e_b) with R(u,v) = [∇_u,∇_v] − ∇_[u,v]. -/
def curvature (y : ℝ) (a b c d : Fin 4) : ℝ :=
  signature a *
    (frameDeriv c (fun s => connection s a d b) y -
      frameDeriv d (fun s => connection s a c b) y +
      ∑ j : Fin 4, (connection y j d b * connection y a c j -
        connection y j c b * connection y a d j -
        frameBracket y j c d * connection y a j b))

def ricci (y : ℝ) (b d : Fin 4) : ℝ :=
  ∑ a : Fin 4, signature a * curvature y a b a d

def scalarCurvature (y : ℝ) : ℝ :=
  ∑ a : Fin 4, signature a * ricci y a a

/-- The trace-free part of R_abcd in dimension four. -/
def weyl (y : ℝ) (a b c d : Fin 4) : ℝ :=
  curvature y a b c d -
    (eta a c * ricci y b d + eta b d * ricci y a c -
      eta a d * ricci y b c - eta b c * ricci y a d) / 2 +
    scalarCurvature y / 6 * (eta a c * eta b d - eta a d * eta b c)

/-- Alternating symbol of the oriented spatial frame. -/
def epsilon (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨
      (i = 2 ∧ j = 1 ∧ k = 0) then -1
  else 0

def electric (y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => weyl y 0 i.succ 0 j.succ

def magnetic (y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (∑ k : Fin 3, ∑ l : Fin 3, epsilon i k l * weyl y k.succ l.succ 0 j.succ) / 2

def qMatrix (y : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => (electric y i j : ℂ) + Complex.I * (magnetic y i j : ℂ)

/-- The type D Jordan form for the trace-free complex Weyl operator. -/
def IsPetrovD (Q : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ eigenvalue : ℂ, eigenvalue ≠ 0 ∧ ∃ P : Matrix (Fin 3) (Fin 3) ℂ,
    IsUnit P ∧ Q * P = P * Matrix.diagonal ![-2 * eigenvalue, eigenvalue, eigenvalue]

/-- The oriented unit area form of the y,z factor in the orthonormal frame. -/
def planeArea (a b : Fin 4) : ℝ :=
  if a = 2 ∧ b = 3 then 1 else if a = 3 ∧ b = 2 then -1 else 0

theorem main : ∀ y : ℝ,
    (∀ i, 0 < frameScale y i) ∧
    (∀ i j, frameScale y i * frameScale y j * metric y i j = eta i j) ∧
    (∀ a b c, frameBracket y a b c = if a = 3 then -planeArea b c else 0) ∧
    (∀ a b c, connection y a b c = if b = 3 then -planeArea a c else 0) ∧
    (∀ a b c d, curvature y a b c d = -(planeArea a b * planeArea c d)) ∧
    (∀ b d, ricci y b d = Matrix.diagonal ![0, 0, -1, -1] b d) ∧
    scalarCurvature y = -2 ∧
    electric y = Matrix.diagonal ![1 / 3, -1 / 6, -1 / 6] ∧
    magnetic y = 0 ∧
    qMatrix y = Matrix.diagonal ![1 / 3, -1 / 6, -1 / 6] ∧
    IsPetrovD (qMatrix y) := by sorry

end

end OMA.S_mo_336056
