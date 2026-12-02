import OMAStatements.S_oeis_a309791
import Mathlib

-- Reduction oeis-a309791.R1 of A309791: Expansion of (1 + 8*x - 6*x^2 + 12*x^3 - 18*x^4)/(1 - x - 9*x^4 + 9*x^5).
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a309791_R1

open Finset OMA.S_oeis_a309791
/-- No finite word has a positive integral fixed point. This is a Diophantine
    condition solely on its exponent sums and cumulative offset. -/
def H1 : Prop := by
  let W := fun x : ℕ => 24*x-9
  let A := fun (word : ℕ→ℕ) (k : ℕ) => ∑ j ∈ Finset.range k, ((word j+2)/2+2)
  let B := fun (word : ℕ→ℕ) (k : ℕ) => ∑ j ∈ Finset.range k, ((word j+3)/2)
  let C := fun (word : ℕ→ℕ) (k : ℕ) =>
    ∑ j ∈ Finset.range k, 3^(B word (j+1))*2^(A word k-A word (j+1))
  exact ∀ (k : ℕ) (word : ℕ→ℕ) (x : ℕ), 0<k → 0<x →
    2^(A word k)*W x ≠ 3^(B word k)*W x+C word k

/-- Boundedness of an arithmetically consistent infinite exponent word on a finite
    alphabet. There is no transition predicate or chain variable: consistency is
    tested by the cumulative congruence and positivity at each precision. -/
def H2 : Prop := by
  let W := fun x : ℕ => 24*x-9
  let A := fun (word : ℕ→ℕ) (k : ℕ) => ∑ j ∈ Finset.range k, ((word j+2)/2+2)
  let B := fun (word : ℕ→ℕ) (k : ℕ) => ∑ j ∈ Finset.range k, ((word j+3)/2)
  let C := fun (word : ℕ→ℕ) (k : ℕ) =>
    ∑ j ∈ Finset.range k, 3^(B word (j+1))*2^(A word k-A word (j+1))
  exact ∀ (M x : ℕ) (word : ℕ→ℕ), 0<x → (∀ k, word k≤M) →
    (∀ k, ∃ y : ℕ, 0<y ∧ 2^(A word k)*W x=3^(B word k)*W y+C word k) →
    ∃ bound : ℕ, ∀ k y, 0<y → 2^(A word k)*W x=3^(B word k)*W y+C word k → y≤bound

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309791.main := by
  intro h1 h2
  classical
  let W (x : ℕ) : ℕ := 24*x-9
  let a (i : ℕ) : ℕ := (i+2)/2+2
  let b (i : ℕ) : ℕ := (i+3)/2
  let A (word : ℕ→ℕ) (k : ℕ) : ℕ := ∑ j ∈ range k, a (word j)
  let B (word : ℕ→ℕ) (k : ℕ) : ℕ := ∑ j ∈ range k, b (word j)
  let C (word : ℕ→ℕ) (k : ℕ) : ℕ :=
    ∑ j ∈ range k, 3^(B word (j+1))*2^(A word k-A word (j+1))

  have A_mono (word : ℕ→ℕ) : Monotone (A word) := by
    apply monotone_nat_of_le_succ
    intro k
    simp [A,Finset.sum_range_succ]
  have C_zero (word : ℕ→ℕ) : C word 0 = 0 := by simp [C]
  have C_succ (word : ℕ→ℕ) (k : ℕ) :
      C word (k+1) = 2^(a (word k))*C word k+3^(B word (k+1)) := by
    unfold C
    rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hle := A_mono word (show j+1≤k from Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    have ha : A word (k+1) = A word k+a (word k) := Finset.sum_range_succ _ _
    rw [show A word (k+1)-A word (j+1)=A word k-A word (j+1)+a (word k) by omega,pow_add]
    ring

  have step_clock {i x y : ℕ} (h : MapsTo i x y) :
      3^(b i)*(W y+1)=2^(a i)*W x := by
    have h1 : W y+1=4*(6*y-2) := by have hy := h.2.1; unfold W; omega
    rw [h1,show 3^(b i)*(4*(6*y-2)) = 4*((6*y-2)*3^(b i)) by ring]
    rw [show (6*y-2)*3^(b i)=2^((i+2)/2)*W x from h.2.2]
    unfold a
    rw [pow_add]
    ring

  have clock_identity (word chain : ℕ→ℕ) (h : ∀ k, MapsTo (word k) (chain k) (chain (k+1))) (k : ℕ) :
      2^(A word k)*W (chain 0) = 3^(B word k)*W (chain k) + C word k := by
    induction k with
    | zero => simp [A,B,C_zero]
    | succ k ih =>
      have ha : A word (k+1)=A word k+a (word k) := Finset.sum_range_succ _ _
      have hb : B word (k+1)=B word k+b (word k) := Finset.sum_range_succ _ _
      have hs := step_clock (h k)
      calc
        _ = 2^(a (word k))*(2^(A word k)*W (chain 0)) := by rw [ha,pow_add]; ring
        _ = 2^(a (word k))*(3^(B word k)*W (chain k)+C word k) := by rw [ih]
        _ = 3^(B word k)*(2^(a (word k))*W (chain k)) + 2^(a (word k))*C word k := by ring
        _ = _ := by rw [←hs,hb,pow_add]; rw [C_succ,hb,pow_add]; ring
  intro maps hc
  obtain ⟨chain,hc⟩ := hc
  choose word hword hchain using hc
  have hpos (k : ℕ) : 0<chain k := (hchain k).1
  have hbound : ∀ k, word k ≤ maps.max' ⟨word 0,hword 0⟩ := fun k => Finset.le_max' _ _ (hword k)
  have hid := clock_identity word chain hchain
  obtain ⟨bound,hbd⟩ := h2 _ (chain 0) word (hpos 0) hbound (fun k => ⟨chain k,hpos k,hid k⟩)
  have hb (k : ℕ) : chain k ≤ bound := hbd k _ (hpos k) (hid k)
  have hinj : Function.Injective chain := by
    suffices hne : ∀ m n : ℕ, m<n → chain m≠chain n by
      intro m n he
      rcases lt_trichotomy m n with hlt|rfl|hgt
      · exact (hne m n hlt he).elim
      · rfl
      · exact (hne n m hgt he.symm).elim
    intro m n hlt he
    let f (j : ℕ) := word (m+j)
    let g (j : ℕ) := chain (m+j)
    have hg (k : ℕ) : MapsTo (f k) (g k) (g (k+1)) := by
      simpa [f,g,add_assoc] using hchain (m+k)
    have hh := clock_identity f g hg (n-m)
    have hg0 : g 0=chain m := by simp [g]
    have hgn : g (n-m)=chain n := by simp [g,Nat.add_sub_of_le hlt.le]
    rw [hg0,hgn,←he] at hh
    exact h1 (n-m) f (chain m) (by omega) (hpos m) hh
  let e (k : ℕ) : Fin (bound+1) := ⟨chain k,by have := hb k; omega⟩
  have he : Function.Injective e := fun _ _ h => hinj (congrArg Fin.val h)
  letI : Finite ℕ := Finite.of_injective e he
  exact not_finite ℕ

end OMA.R_oeis_a309791_R1
