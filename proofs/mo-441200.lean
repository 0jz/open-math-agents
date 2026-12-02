import OMAStatements.S_mo_441200
import Mathlib

namespace OMA.W228

open OMA.S_mo_441200

def E (a b : Fin 6) (s : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if i = a ∧ j = b then s else if i = b ∧ j = a then -s else 0

def y : ℕ → Matrix (Fin 6) (Fin 6) ℤ
  | 1 => E 0 1 (1)
  | 2 => E 1 2 (1)
  | 3 => E 0 2 (1)
  | 4 => E 0 3 (1)
  | 5 => E 1 3 (-1)
  | 6 => E 1 4 (1)
  | 7 => E 0 4 (1)
  | 8 => E 1 5 (1)
  | 9 => E 0 5 (1)
  | 10 => E 2 4 (-1)
  | 11 => E 2 5 (-1)
  | 12 => E 2 3 (-1)
  | 13 => E 4 5 (-1)
  | 14 => E 3 4 (-1)
  | 15 => E 3 5 (1)
  | _ => 0

def pa : Fin 15 → Fin 6 := ![0, 1, 0, 0, 1, 1, 0, 1, 0, 2, 2, 2, 4, 3, 3]

def pb : Fin 15 → Fin 6 := ![1, 2, 2, 3, 3, 4, 4, 5, 5, 4, 5, 3, 5, 4, 5]

set_option maxRecDepth 100000 in
theorem f1 : ∀ i ∈ Finset.Icc 1 15, (y i).transpose = -(y i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem f2 : ∀ t ∈ triples,
      y t.1 * y t.2.1 - y t.2.1 * y t.1 = y t.2.2 ∧
      y t.2.1 * y t.2.2 - y t.2.2 * y t.2.1 = y t.1 ∧
      y t.2.2 * y t.1 - y t.1 * y t.2.2 = y t.2.1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem f3 : ∀ i ∈ Finset.Icc 1 15, ∀ j ∈ Finset.Icc 1 15,
    ¬ (∃ t ∈ triples, (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ∧ (j = t.1 ∨ j = t.2.1 ∨ j = t.2.2)) →
      y i * y j - y j * y i = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem f4 : ∀ k l : Fin 15, y (l.val + 1) (pa k) (pb k) =
    if l = k then y (k.val + 1) (pa k) (pb k) else 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem f5 : ∀ k : Fin 15, y (k.val + 1) (pa k) (pb k) ≠ 0 := by decide +kernel

noncomputable def x (i : ℕ) : Matrix (Fin 6) (Fin 6) ℂ := (Int.castRingHom ℂ).mapMatrix (y i)

theorem br (i j : ℕ) : x i * x j - x j * x i = (Int.castRingHom ℂ).mapMatrix (y i * y j - y j * y i) := by
  unfold x
  rw [map_sub, map_mul, map_mul]

theorem aux : ∃ x : ℕ → Matrix (Fin 6) (Fin 6) ℂ,
    (∀ i ∈ Finset.Icc 1 15, (x i).transpose = -(x i)) ∧
    LinearIndependent ℂ (fun i : Fin 15 => x (i.val + 1)) ∧
    (∀ t ∈ triples,
      x t.1 * x t.2.1 - x t.2.1 * x t.1 = x t.2.2 ∧
      x t.2.1 * x t.2.2 - x t.2.2 * x t.2.1 = x t.1 ∧
      x t.2.2 * x t.1 - x t.1 * x t.2.2 = x t.2.1) ∧
    (∀ i ∈ Finset.Icc 1 15, ∀ j ∈ Finset.Icc 1 15, ¬ together i j →
      x i * x j - x j * x i = 0) := by
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h := f1 i hi
    have h2 : (x i).transpose = (Int.castRingHom ℂ).mapMatrix ((y i).transpose) := by
      unfold x
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.transpose_map]
    rw [h2, h, map_neg]
    rfl
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h1 := congrFun (congrFun hg (pa k)) (pb k)
    rw [Matrix.sum_apply] at h1
    have h2 : ∀ l : Fin 15, (g l • x (l.val + 1)) (pa k) (pb k) =
        if l = k then g k * ((y (k.val + 1) (pa k) (pb k) : ℤ) : ℂ) else 0 := by
      intro l
      rw [Matrix.smul_apply]
      unfold x
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, f4 k l]
      by_cases hlk : l = k
      · rw [if_pos hlk, if_pos hlk, hlk]
        simp
      · rw [if_neg hlk, if_neg hlk]
        simp
    rw [Finset.sum_congr rfl (fun l _ => h2 l)] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exfalso
      exact f5 k (by exact_mod_cast h)
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := f2 t ht
    rw [br, br, br, h1, h2, h3]
    exact ⟨rfl, rfl, rfl⟩
  · intro i hi j hj hn
    rw [br, f3 i hi j hj hn, map_zero]

end OMA.W228

theorem OMA.solution : type_of% @OMA.S_mo_441200.main := OMA.W228.aux
