import OMAStatements.S_mo_346972

open Finset OMA.S_mo_346972

namespace OMA.S_mo_346972

def avoidDet (q : ℕ) [NeZero q] (c : ZMod q) : Finset (Matrix (Fin 2) (Fin 2) (ZMod q)) :=
  univ.filter fun A => A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ c

lemma mem_avoidDet {q : ℕ} [NeZero q] {c : ZMod q}
    {A : Matrix (Fin 2) (Fin 2) (ZMod q)} : A ∈ avoidDet q c ↔ A.det ≠ c := by
  simp [avoidDet, Matrix.det_fin_two]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma avoidDet_two : ∀ c : ZMod 2, (avoidDet 2 c).card ≤ 10 := by
  intro c
  fin_cases c <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma avoidDet_three : ∀ c : ZMod 3, (avoidDet 3 c).card ≤ 57 := by
  intro c
  fin_cases c <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma avoidDet_two_one : (avoidDet 2 1).card = 10 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma avoidDet_three_one : (avoidDet 3 1).card = 57 := by decide

lemma least_of_avoidDet {q k : ℕ} [NeZero q]
    (h : ∀ c : ZMod q, (avoidDet q c).card ≤ k) (h₁ : (avoidDet q 1).card = k) :
    IsLeast {m : ℕ | Covers (ZMod q) 2 m} (k + 1) := by
  constructor
  · intro Q hQ c
    by_contra! hn
    have hs : Q ⊆ avoidDet q c := fun A hA => mem_avoidDet.mpr (hn A hA)
    have hb := (card_le_card hs).trans (h c)
    omega
  · intro m hm
    change Covers (ZMod q) 2 m at hm
    by_contra! hlt
    have hk : m ≤ (avoidDet q 1).card := by omega
    obtain ⟨A, hA, hdet⟩ := hm (avoidDet q 1) hk 1
    exact (mem_avoidDet.mp hA) hdet

end OMA.S_mo_346972

theorem OMA.solution : type_of% @OMA.S_mo_346972.main := by
  have h₂ : N 2 2 = 10 + 1 := by norm_num [N, cardGL, Finset.prod_range_succ]
  have h₃ : N 3 2 = 57 + 1 := by norm_num [N, cardGL, Finset.prod_range_succ]
  rw [h₂, h₃]
  exact ⟨least_of_avoidDet avoidDet_two avoidDet_two_one,
    least_of_avoidDet avoidDet_three avoidDet_three_one⟩