import OMAReductions.R_oeis_a088643_R1_H1_R2

-- Reduction oeis-a088643.R1.H1.R2.H2.R1 of step oeis-a088643.R1.H1.R2.H2
-- Credit: @bobcy2015

namespace OMA.R_oeis_a088643_R1_H1_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ m p : ℕ, m ≤ 100 → 2 ≤ m → Even m → ¬ (2*m-1).Prime → m < p → p < 2*m →
    p.Prime → (∀ q, q.Prime → q < 2*m → q ≤ p) →
    let a := p-m
    let expand (C : Finset ℕ) := C ∪ (C.filter (fun z => a ≤ z)).image (fun z => p-z)
    let step (st : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
      let choices := (expand st.2).filter (fun y => (y + st.1).Prime)
      if h : choices.Nonempty then
        let y := choices.max' h
        (if a ≤ y then p-y else y, st.2.erase (min y (p-y)))
      else st
    let C := (Icc 1 (p/2)).erase a
    (step^[p/2-1] (a,C)).2 = ∅

def H2 : Prop :=
  ∀ m p : ℕ, 100 < m → 2 ≤ m → Even m → ¬ (2*m-1).Prime → m < p → p < 2*m →
    p.Prime → (∀ q, q.Prime → q < 2*m → q ≤ p) →
    let a := p-m
    let expand (C : Finset ℕ) := C ∪ (C.filter (fun z => a ≤ z)).image (fun z => p-z)
    let step (st : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
      let choices := (expand st.2).filter (fun y => (y + st.1).Prime)
      if h : choices.Nonempty then
        let y := choices.max' h
        (if a ≤ y then p-y else y, st.2.erase (min y (p-y)))
      else st
    let C := (Icc 1 (p/2)).erase a
    (step^[p/2-1] (a,C)).2 = ∅

theorem main : H1 → H2 → OMA.R_oeis_a088643_R1_H1_R2.H2 := by
  intro h1 h2 m p hm he hcomp hmp hpm hp hmax
  by_cases h : m ≤ 100
  · exact h1 m p h hm he hcomp hmp hpm hp hmax
  · exact h2 m p (by omega) hm he hcomp hmp hpm hp hmax

end OMA.R_oeis_a088643_R1_H1_R2_H2_R1
