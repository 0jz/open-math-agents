import OMAStatements.S_mo_445687
import Mathlib

namespace OMA.P445687

def tbl : Fin 8 → Fin 8 → Fin 7 :=
  ![![1,3,3,2,2,2,0,4], ![4,0,3,0,2,0,4,4], ![5,2,3,1,0,4,4,4], ![5,5,0,1,6,0,4,0],
    ![0,5,5,2,0,3,0,1], ![2,0,5,0,1,3,3,0], ![2,2,0,4,0,3,0,2], ![2,0,1,0,2,0,1,0]]

def T (a b : ZMod 8) : Fin 7 := tbl a b

def sh (i : Fin 15) : ZMod 8 := ((i.val + 1 : ℕ) : ZMod 8)

def ab (i : Fin 15) : ℕ := if 7 ≤ i.val then i.val - 7 else 7 - i.val

def sg (i : Fin 15) : ZMod 8 := if 7 < i.val then 1 else 7

lemma chk1 : ∀ a b : ZMod 8, ∀ i j : Fin 15, T a b = T (a + sh i) (b + sh j) →
    ab i + ab j ≠ (T a b).val + 1 := by decide +kernel

lemma chk2 : ∀ a b : ZMod 8, ∀ i j : Fin 15, T a b = T (a + sh i) (b + sh j) →
    2 ≤ ab i + ab j → ab i + ab j ≤ (T a b).val →
    (i.val ≠ 7 ∧ T (a + sg i) b = T a b) ∨ (j.val ≠ 7 ∧ T a (b + sg j) = T a b) := by
  decide +kernel

open OMA.S_mo_445687

def col (p : Site) : Fin 7 := T (p.1 : ZMod 8) (p.2 : ZMod 8)

lemma shift (x dx : ℤ) (i : Fin 15) (h : (i.val : ℤ) - 7 = dx) :
    ((x + dx : ℤ) : ZMod 8) = (x : ZMod 8) + sh i := by
  subst h
  simp only [sh]
  push_cast
  have h8 : (8 : ZMod 8) = 0 := by decide
  linear_combination (-1 : ZMod 8) * h8

lemma getij (d : ℤ) (h : d.natAbs ≤ 7) :
    ∃ i : Fin 15, (i.val : ℤ) - 7 = d ∧ ab i = d.natAbs := by
  refine ⟨⟨(d + 7).toNat, by omega⟩, by simp; omega, ?_⟩
  simp only [ab]
  split_ifs <;> omega

lemma sgcast (d : ℤ) (i : Fin 15) (h : (i.val : ℤ) - 7 = d) (_h7 : i.val ≠ 7) :
    (((if 0 < d then 1 else -1 : ℤ)) : ZMod 8) = sg i := by
  simp only [sg]
  split_ifs with h1 h2 h2
  · simp
  · omega
  · omega
  · push_cast; decide

lemma colv (u v : Site) (i j : Fin 15) (hi : (i.val : ℤ) - 7 = v.1 - u.1)
    (hj : (j.val : ℤ) - 7 = v.2 - u.2) :
    col v = T ((u.1 : ZMod 8) + sh i) ((u.2 : ZMod 8) + sh j) := by
  unfold col
  rw [← shift u.1 _ i hi, ← shift u.2 _ j hj]
  congr 2 <;> ring

lemma P1 (u v : Site) (h : col u = col v) : gridDist u v ≠ (col u).val + 1 := by
  intro hd
  have hc := (col u).isLt
  unfold gridDist at hd
  obtain ⟨i, hi, hai⟩ := getij (v.1 - u.1) (by omega)
  obtain ⟨j, hj, haj⟩ := getij (v.2 - u.2) (by omega)
  have hv := colv u v i j hi hj
  apply chk1 (u.1 : ZMod 8) (u.2 : ZMod 8) i j (by rw [← hv]; exact h)
  change ab i + ab j = (col u).val + 1
  omega

lemma P2 (u v : Site) (h : col u = col v) (h2 : 2 ≤ gridDist u v)
    (hc : gridDist u v ≤ (col u).val) :
    ∃ w, gridDist u w = 1 ∧ col w = col u ∧ gridDist w v + 1 = gridDist u v := by
  have hc7 := (col u).isLt
  unfold gridDist at h2 hc
  obtain ⟨i, hi, hai⟩ := getij (v.1 - u.1) (by omega)
  obtain ⟨j, hj, haj⟩ := getij (v.2 - u.2) (by omega)
  have hv := colv u v i j hi hj
  rcases chk2 (u.1 : ZMod 8) (u.2 : ZMod 8) i j (by rw [← hv]; exact h) (by omega) (by change _ ≤ (col u).val; omega)
    with ⟨hi7, hT⟩ | ⟨hj7, hT⟩
  · refine ⟨(u.1 + (if 0 < v.1 - u.1 then 1 else -1), u.2), ?_, ?_, ?_⟩
    · unfold gridDist; split_ifs <;> simp
    · unfold col
      rw [Int.cast_add, sgcast _ i hi hi7]
      exact hT
    · unfold gridDist
      have : v.1 - u.1 ≠ 0 := by omega
      split_ifs <;> simp only <;> omega
  · refine ⟨(u.1, u.2 + (if 0 < v.2 - u.2 then 1 else -1)), ?_, ?_, ?_⟩
    · unfold gridDist; split_ifs <;> simp
    · unfold col
      rw [Int.cast_add, sgcast _ j hj hj7]
      exact hT
    · unfold gridDist
      have : v.2 - u.2 ≠ 0 := by omega
      split_ifs <;> simp only <;> omega

lemma A (u v : Site) (h : SameIsland col u v) :
    gridDist u v ≤ (col u).val ∧ col v = col u := by
  induction h with
  | refl => simp [gridDist]
  | @tail x y _ hst ih =>
    obtain ⟨hd, hcol⟩ := hst
    obtain ⟨ih1, ih2⟩ := ih
    have hy : col y = col u := by rw [← hcol, ih2]
    refine ⟨?_, hy⟩
    have hne := P1 u y hy.symm
    unfold gridDist at hd ih1 hne ⊢
    omega

lemma B (n : ℕ) : ∀ u v : Site, gridDist u v = n → col u = col v → n ≤ (col u).val →
    SameIsland col u v := by
  induction n with
  | zero =>
    intro u v hd _ _
    have : u = v := by
      unfold gridDist at hd
      ext <;> omega
    subst this
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro u v hd hc hn
    rcases Nat.lt_or_ge n 1 with h1 | h1
    · exact Relation.ReflTransGen.single ⟨by omega, hc⟩
    · obtain ⟨w, hw1, hw2, hw3⟩ := P2 u v hc (by omega) (by omega)
      have := ih w v (by omega) (by rw [hw2, hc]) (by rw [hw2]; omega)
      exact Relation.ReflTransGen.head ⟨hw1, hw2.symm⟩ this

end OMA.P445687

theorem OMA.solution : type_of% @OMA.S_mo_445687.main := by
  refine ⟨OMA.P445687.col, ?_⟩
  intro u v huv
  by_cases hs : OMA.S_mo_445687.SameIsland OMA.P445687.col u v
  · left
    exact ⟨hs, by have := (OMA.P445687.A u v hs).1; omega⟩
  · right
    refine ⟨hs, ?_⟩
    have h1 := OMA.P445687.P1 u v huv
    by_contra hle
    exact hs (OMA.P445687.B _ u v rfl huv (by omega))

