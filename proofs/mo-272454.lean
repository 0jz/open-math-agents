import OMAStatements.S_mo_272454
import Mathlib
open OMA.S_mo_272454
private def sh {n : ℕ} (a : W n) (x : ℤ) : W n := fun k => a k + x
private theorem moveH {n : ℕ} {a b c : W n} (x y : ℤ) (H : Occ a b c) : Occ (sh a x) (sh b y) (sh c (x+y)) := by
  obtain ⟨h, ⟨u,v,w⟩, hz, hb⟩ := H
  refine ⟨fun i j => h i j + (j:ℤ)*x + (i:ℤ)*y, ⟨?_,?_,?_⟩, by simp [hz], ?_⟩
  · intro i j hij hj
    push_cast
    linarith [u i j hij hj]
  · intro i j hij hj
    push_cast
    linarith [v i j hij hj]
  · intro i j hij hj
    push_cast
    linarith [w i j hij hj]
  · intro k
    obtain ⟨A,B,C⟩ := hb k
    simp only [sh, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul]
    constructor
    · linarith
    constructor <;> linarith
private theorem twist {n : ℕ} (a b c : W n) (x y : ℤ) : Occ a b c ↔ Occ (sh a x) (sh b y) (sh c (x+y)) := by
  refine ⟨moveH x y, fun H => ?_⟩
  have cancel (d : W n) (s : ℤ) : sh (sh d s) (-s) = d := by
    funext i
    simp [sh]
  have h := moveH (-x) (-y) H
  rw [show -x + -y = -(x+y) by ring, cancel, cancel, cancel] at h
  exact h
  
private theorem scaleSh {n : ℕ} (N : ℕ) (a : W n) (x : ℤ) : N • sh a x = sh (N • a) (N • x) := by
  funext k
  exact nsmul_add _ _ _
theorem OMA.solution : type_of% @OMA.S_mo_272454.main := by
  intro n hn pol a b c ha hb hc N hN
  let k : Fin n := ⟨n-1, by omega⟩
  let t := |a k| + |b k| + |c k|
  have hk (i : Fin n) : i ≤ k := by change i.val ≤ n-1; omega
  have bounds (i : Fin n) : 0 ≤ sh a t i ∧ 0 ≤ sh b t i ∧ 0 ≤ sh c (t+t) i := by
    dsimp [sh,t]
    have A := ha (hk i)
    have B := hb (hk i)
    have C := hc (hk i)
    have := abs_nonneg (a k)
    have := abs_nonneg (b k)
    have := abs_nonneg (c k)
    constructor
    · linarith [neg_le_abs (a k)]
    constructor <;> linarith [neg_le_abs (b k), neg_le_abs (c k)]
  have ant {d : W n} (hd : Antitone d) (s : ℤ) : Antitone (sh d s) := fun i j hij => add_le_add_left (hd hij) _
  have H := pol _ _ _ (ant ha t) (ant hb t) (ant hc (t+t)) (fun i => (bounds i).1) (fun i => (bounds i).2.1) (fun i => (bounds i).2.2) N hN
  simp only [scaleSh,nsmul_add] at H
  exact (twist a b c t t).trans (H.trans (twist _ _ _ (N • t) (N • t)).symm)
