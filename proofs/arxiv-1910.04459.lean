import OMAStatements.S_arxiv_1910_04459
import Mathlib

namespace OMA.W294

open OMA.S_arxiv_1910_04459

theorem cnt_up (A B : Multiset ℤ) (y : ℤ) :
    Multiset.count y (up A B) =
      (Multiset.count y A - Multiset.count y B) +
        min (Multiset.count (y - 1) A) (Multiset.count (y - 1) B) := by
  have h := Multiset.count_map_eq_count' (fun x : ℤ => x + 1) (A ∩ B) (add_left_injective 1) (y - 1)
  simp only [sub_add_cancel] at h
  unfold up
  rw [Multiset.count_add, Multiset.count_sub, h, Multiset.count_inter]

theorem cnt_down (A B : Multiset ℤ) (y : ℤ) :
    Multiset.count y (down A B) =
      (Multiset.count y A - Multiset.count y B) +
        min (Multiset.count (y + 1) A) (Multiset.count (y + 1) B) := by
  have h := Multiset.count_map_eq_count' (fun x : ℤ => x - 1) (A ∩ B) (sub_left_injective) (y + 1)
  simp only [add_sub_cancel_right] at h
  unfold down
  rw [Multiset.count_add, Multiset.count_sub, h, Multiset.count_inter]

end OMA.W294

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04459.main := by
  intro A B C D
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor <;> ext y <;>
      simp only [OMA.W294.cnt_down, OMA.W294.cnt_up, add_sub_cancel_right] <;> omega
  · rintro ⟨rfl, rfl⟩
    constructor <;> ext y <;>
      simp only [OMA.W294.cnt_down, OMA.W294.cnt_up, sub_add_cancel] <;> omega
