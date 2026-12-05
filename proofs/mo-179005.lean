import OMAStatements.S_mo_179005
import Mathlib

open OMA.S_mo_179005

theorem OMA.prod_inl {G H : Type*} [Group G] [Group H] (w : List G) :
    (w.map (fun g : G => (g, (1 : H)))).prod = (w.prod, 1) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem OMA.prod_inr {G H : Type*} [Group G] [Group H] (w : List H) :
    (w.map (fun h : H => ((1 : G), h))).prod = (1, w.prod) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem OMA.prod_fst {G H : Type*} [Group G] [Group H] (w : List (G × H)) :
    (w.map Prod.fst).prod = w.prod.1 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem OMA.solution : type_of% @OMA.S_mo_179005.main := by
  intro G H _ _ A B hA
  obtain ⟨P, hP⟩ : ∃ P : Alphabet (G × H), P.letters =
      (fun g : G => (g, (1 : H))) '' A.letters ∪ (fun h : H => ((1 : G), h)) '' B.letters := by
    refine ⟨{ letters := (fun g : G => (g, (1 : H))) '' A.letters ∪
                (fun h : H => ((1 : G), h)) '' B.letters
              finite := (A.finite.image _).union (B.finite.image _)
              unit := Or.inl ⟨1, A.unit, rfl⟩
              inverse := ?_
              generates := ?_ }, rfl⟩
    · rintro g (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨a⁻¹, A.inverse a ha, by simp⟩
      · exact Or.inr ⟨b⁻¹, B.inverse b hb, by simp⟩
    · rintro ⟨g, h⟩
      obtain ⟨w1, hw1, rfl⟩ := A.generates g
      obtain ⟨w2, hw2, rfl⟩ := B.generates h
      refine ⟨w1.map (fun g => (g, 1)) ++ w2.map (fun h => (1, h)), ?_, ?_⟩
      · intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
          exact Or.inl ⟨x, hw1 x hx, rfl⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
          exact Or.inr ⟨x, hw2 x hx, rfl⟩
      · rw [List.prod_append, OMA.prod_inl, OMA.prod_inr]
        simp
  refine ⟨P, hP, ?_⟩
  intro hE
  apply hA
  obtain ⟨f, C, hC, hf⟩ := hE
  refine ⟨fun g => f (g, 1), C, hC, fun x y => ?_⟩
  have hwd : wd A.letters x y = wd P.letters (x, 1) (y, 1) := by
    rw [hP]
    unfold wd
    congr 1
    ext n
    constructor
    · rintro ⟨w, hw, hprod, hlen⟩
      refine ⟨w.map (fun g => (g, 1)), ?_, ?_, by simpa using hlen⟩
      · intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        exact Or.inl ⟨x, hw x hx, rfl⟩
      · rw [OMA.prod_inl, hprod]
        simp
    · rintro ⟨w, hw, hprod, hlen⟩
      refine ⟨w.map Prod.fst, ?_, ?_, by simpa using hlen⟩
      · intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        rcases hw p hp with ⟨c, hc, rfl⟩ | ⟨b, hb, rfl⟩
        · exact hc
        · exact A.unit
      · rw [OMA.prod_fst, hprod]
        simp
  rw [hwd]
  exact hf (x, 1) (y, 1)
