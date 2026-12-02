import OMAStatements.S_arxiv_2411_16307
import Mathlib

open OMA.S_arxiv_2411_16307

private def partnerS0 : Fin 19 → Fin 19 → Fin 19 :=
  ![![0, 10, 11, 12, 13, 14, 15, 16, 17, 18, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![10, 0, 3, 2, 7, 9, 8, 4, 6, 5, 0, 12, 11, 16, 18, 17, 13, 15, 14],
    ![11, 3, 0, 1, 9, 8, 7, 6, 5, 4, 12, 0, 10, 18, 17, 16, 15, 14, 13],
    ![12, 2, 1, 0, 8, 7, 9, 5, 4, 6, 11, 10, 0, 17, 16, 18, 14, 13, 15],
    ![13, 7, 9, 8, 0, 6, 5, 1, 3, 2, 16, 18, 17, 0, 15, 14, 10, 12, 11],
    ![14, 9, 8, 7, 6, 0, 4, 3, 2, 1, 18, 17, 16, 15, 0, 13, 12, 11, 10],
    ![15, 8, 7, 9, 5, 4, 0, 2, 1, 3, 17, 16, 18, 14, 13, 0, 11, 10, 12],
    ![16, 4, 6, 5, 1, 3, 2, 0, 9, 8, 13, 15, 14, 10, 12, 11, 0, 18, 17],
    ![17, 6, 5, 4, 3, 2, 1, 9, 0, 7, 15, 14, 13, 12, 11, 10, 18, 0, 16],
    ![18, 5, 4, 6, 2, 1, 3, 8, 7, 0, 14, 13, 15, 11, 10, 12, 17, 16, 0],
    ![1, 0, 12, 11, 16, 18, 17, 13, 15, 14, 0, 3, 2, 7, 9, 8, 4, 6, 5],
    ![2, 12, 0, 10, 18, 17, 16, 15, 14, 13, 3, 0, 1, 9, 8, 7, 6, 5, 4],
    ![3, 11, 10, 0, 17, 16, 18, 14, 13, 15, 2, 1, 0, 8, 7, 9, 5, 4, 6],
    ![4, 16, 18, 17, 0, 15, 14, 10, 12, 11, 7, 9, 8, 0, 6, 5, 1, 3, 2],
    ![5, 18, 17, 16, 15, 0, 13, 12, 11, 10, 9, 8, 7, 6, 0, 4, 3, 2, 1],
    ![6, 17, 16, 18, 14, 13, 0, 11, 10, 12, 8, 7, 9, 5, 4, 0, 2, 1, 3],
    ![7, 13, 15, 14, 10, 12, 11, 0, 18, 17, 4, 6, 5, 1, 3, 2, 0, 9, 8],
    ![8, 15, 14, 13, 12, 11, 10, 18, 0, 16, 6, 5, 4, 3, 2, 1, 9, 0, 7],
    ![9, 14, 13, 15, 11, 10, 12, 17, 16, 0, 5, 4, 6, 2, 1, 3, 8, 7, 0]]

private def partnerS1 : Fin 19 → Fin 19 → Fin 19 :=
  ![![0, 10, 11, 12, 13, 14, 15, 16, 17, 18, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![10, 0, 3, 2, 7, 9, 8, 4, 6, 5, 0, 12, 11, 16, 18, 17, 13, 15, 14],
    ![11, 3, 0, 1, 9, 8, 7, 6, 5, 4, 12, 0, 10, 18, 17, 16, 15, 14, 13],
    ![12, 2, 1, 0, 8, 7, 18, 5, 4, 15, 11, 10, 0, 17, 16, 9, 14, 13, 6],
    ![13, 7, 9, 8, 0, 6, 5, 1, 3, 2, 16, 18, 17, 0, 15, 14, 10, 12, 11],
    ![14, 9, 8, 7, 6, 0, 4, 3, 2, 1, 18, 17, 16, 15, 0, 13, 12, 11, 10],
    ![15, 8, 7, 18, 5, 4, 0, 2, 1, 12, 17, 16, 9, 14, 13, 0, 11, 10, 3],
    ![16, 4, 6, 5, 1, 3, 2, 0, 9, 8, 13, 15, 14, 10, 12, 11, 0, 18, 17],
    ![17, 6, 5, 4, 3, 2, 1, 9, 0, 7, 15, 14, 13, 12, 11, 10, 18, 0, 16],
    ![18, 5, 4, 15, 2, 1, 12, 8, 7, 0, 14, 13, 6, 11, 10, 3, 17, 16, 0],
    ![1, 0, 12, 11, 16, 18, 17, 13, 15, 14, 0, 3, 2, 7, 9, 8, 4, 6, 5],
    ![2, 12, 0, 10, 18, 17, 16, 15, 14, 13, 3, 0, 1, 9, 8, 7, 6, 5, 4],
    ![3, 11, 10, 0, 17, 16, 9, 14, 13, 6, 2, 1, 0, 8, 7, 18, 5, 4, 15],
    ![4, 16, 18, 17, 0, 15, 14, 10, 12, 11, 7, 9, 8, 0, 6, 5, 1, 3, 2],
    ![5, 18, 17, 16, 15, 0, 13, 12, 11, 10, 9, 8, 7, 6, 0, 4, 3, 2, 1],
    ![6, 17, 16, 9, 14, 13, 0, 11, 10, 3, 8, 7, 18, 5, 4, 0, 2, 1, 12],
    ![7, 13, 15, 14, 10, 12, 11, 0, 18, 17, 4, 6, 5, 1, 3, 2, 0, 9, 8],
    ![8, 15, 14, 13, 12, 11, 10, 18, 0, 16, 6, 5, 4, 3, 2, 1, 9, 0, 7],
    ![9, 14, 13, 6, 11, 10, 3, 17, 16, 0, 5, 4, 15, 2, 1, 12, 8, 7, 0]]

private def partnerS2 : Fin 19 → Fin 19 → Fin 19 :=
  ![![0, 10, 11, 12, 13, 14, 15, 16, 17, 18, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![10, 0, 3, 2, 7, 9, 8, 4, 6, 5, 0, 12, 11, 16, 18, 17, 13, 15, 14],
    ![11, 3, 0, 1, 9, 8, 7, 6, 5, 4, 12, 0, 10, 18, 17, 16, 15, 14, 13],
    ![12, 2, 1, 0, 8, 7, 18, 5, 4, 15, 11, 10, 0, 17, 16, 9, 14, 13, 6],
    ![13, 7, 9, 8, 0, 6, 5, 1, 3, 2, 16, 18, 17, 0, 15, 14, 10, 12, 11],
    ![14, 9, 8, 7, 6, 0, 4, 3, 2, 1, 18, 17, 16, 15, 0, 13, 12, 11, 10],
    ![15, 8, 7, 18, 5, 4, 0, 2, 1, 12, 17, 16, 9, 14, 13, 0, 11, 10, 3],
    ![16, 4, 6, 5, 1, 3, 2, 0, 18, 17, 13, 15, 14, 10, 12, 11, 0, 9, 8],
    ![17, 6, 5, 4, 3, 2, 1, 18, 0, 16, 15, 14, 13, 12, 11, 10, 9, 0, 7],
    ![18, 5, 4, 15, 2, 1, 12, 17, 16, 0, 14, 13, 6, 11, 10, 3, 8, 7, 0],
    ![1, 0, 12, 11, 16, 18, 17, 13, 15, 14, 0, 3, 2, 7, 9, 8, 4, 6, 5],
    ![2, 12, 0, 10, 18, 17, 16, 15, 14, 13, 3, 0, 1, 9, 8, 7, 6, 5, 4],
    ![3, 11, 10, 0, 17, 16, 9, 14, 13, 6, 2, 1, 0, 8, 7, 18, 5, 4, 15],
    ![4, 16, 18, 17, 0, 15, 14, 10, 12, 11, 7, 9, 8, 0, 6, 5, 1, 3, 2],
    ![5, 18, 17, 16, 15, 0, 13, 12, 11, 10, 9, 8, 7, 6, 0, 4, 3, 2, 1],
    ![6, 17, 16, 9, 14, 13, 0, 11, 10, 3, 8, 7, 18, 5, 4, 0, 2, 1, 12],
    ![7, 13, 15, 14, 10, 12, 11, 0, 9, 8, 4, 6, 5, 1, 3, 2, 0, 18, 17],
    ![8, 15, 14, 13, 12, 11, 10, 9, 0, 7, 6, 5, 4, 3, 2, 1, 18, 0, 16],
    ![9, 14, 13, 6, 11, 10, 3, 8, 7, 0, 5, 4, 15, 2, 1, 12, 17, 16, 0]]

private def hasTripleB (T : List (Fin 19 × Fin 19 × Fin 19)) (a b c : Fin 19) : Bool :=
  T.any fun t =>
    (t.1 == a && t.2.1 == b && t.2.2 == c) ||
    (t.1 == a && t.2.1 == c && t.2.2 == b) ||
    (t.1 == b && t.2.1 == a && t.2.2 == c) ||
    (t.1 == b && t.2.1 == c && t.2.2 == a) ||
    (t.1 == c && t.2.1 == a && t.2.2 == b) ||
    (t.1 == c && t.2.1 == b && t.2.2 == a)

private lemma hasTripleB_eq_true_iff (T : List (Fin 19 × Fin 19 × Fin 19)) (a b c : Fin 19) :
    hasTripleB T a b c = true ↔ IsTriple T a b c := by
  unfold hasTripleB IsTriple
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨x, y, z⟩, hmem, h⟩
    rcases h with (((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
      ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩)
    · exact Or.inl hmem
    · exact Or.inr (Or.inl hmem)
    · exact Or.inr (Or.inr (Or.inl hmem))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmem))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨(a, b, c), h, by simp⟩
    · exact ⟨(a, c, b), h, by simp⟩
    · exact ⟨(b, a, c), h, by simp⟩
    · exact ⟨(b, c, a), h, by simp⟩
    · exact ⟨(c, a, b), h, by simp⟩
    · exact ⟨(c, b, a), h, by simp⟩

private def checkDistinctAndUniqueB (T : List (Fin 19 × Fin 19 × Fin 19))
    (P : Fin 19 → Fin 19 → Fin 19) : Bool :=
  T.all fun t =>
    t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2 &&
    P t.1 t.2.1 == t.2.2 && P t.2.1 t.1 == t.2.2 &&
    P t.1 t.2.2 == t.2.1 && P t.2.2 t.1 == t.2.1 &&
    P t.2.1 t.2.2 == t.1 && P t.2.2 t.2.1 == t.1

private def checkCoversB (T : List (Fin 19 × Fin 19 × Fin 19))
    (P : Fin 19 → Fin 19 → Fin 19) : Bool :=
  (List.finRange 19).all fun a =>
    (List.finRange 19).all fun b =>
      if a < b then hasTripleB T a b (P a b) else true

private def checkSymmB (P : Fin 19 → Fin 19 → Fin 19) : Bool :=
  (List.finRange 19).all fun a =>
    (List.finRange 19).all fun b => P a b == P b a

private def checkVeblenZeroP (P : Fin 19 → Fin 19 → Fin 19) : Bool :=
  (List.finRange 19).all fun a =>
    if a == 0 then true
    else
      let b := P 0 a
      (List.finRange 19).all fun c =>
        if c == 0 || c == a then true
        else
          let d := P 0 c
          let t := P a c
          t != b && P t b == d

private def nonVeblenWitness : Fin 19 → Fin 19 × Fin 19 × Fin 19 × Fin 19 × Fin 19 :=
  ![(0, 0, 0, 0, 0),
    (2, 3, 4, 7, 9), (1, 3, 4, 9, 7), (1, 2, 4, 8, 7), (1, 7, 2, 9, 3),
    (1, 9, 2, 8, 3), (1, 8, 2, 7, 3), (1, 4, 2, 6, 3), (1, 6, 2, 5, 3),
    (1, 5, 2, 4, 3), (2, 12, 4, 16, 9), (1, 12, 4, 18, 7), (1, 11, 4, 17, 7),
    (1, 16, 2, 18, 3), (1, 18, 2, 17, 3), (1, 17, 2, 16, 3), (1, 13, 2, 15, 3),
    (1, 15, 2, 14, 3), (1, 14, 2, 13, 3)]

private def checkNonVeblenP (P : Fin 19 → Fin 19 → Fin 19) : Bool :=
  (List.finRange 19).all fun x =>
    if x == 0 then true
    else
      let w := nonVeblenWitness x
      x != w.1 && x != w.2.2.1 && w.2.2.2.2 != w.1 &&
      P x w.1 == w.2.1 &&
      P x w.2.2.1 == w.2.2.2.1 &&
      P w.2.2.2.2 w.1 == w.2.2.1 &&
      P w.2.2.2.2 w.2.1 != w.2.2.2.1

private lemma isTriple_symm_213 {T : List (Fin 19 × Fin 19 × Fin 19)} {a b c : Fin 19}
    (h : IsTriple T a b c) : IsTriple T b a c := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

private lemma isTriple_ne {T : List (Fin 19 × Fin 19 × Fin 19)}
    (hdist : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    {a b c : Fin 19} (h : IsTriple T a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases h with h | h | h | h | h | h <;> have hd := hdist _ h
  · exact ⟨hd.1, hd.2.1, hd.2.2⟩
  · exact ⟨hd.2.1, hd.1, hd.2.2.symm⟩
  · exact ⟨hd.1.symm, hd.2.2, hd.2.1⟩
  · exact ⟨hd.2.1.symm, hd.2.2.symm, hd.1⟩
  · exact ⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩
  · exact ⟨hd.2.2.symm, hd.2.1.symm, hd.1.symm⟩

private lemma verify_with_partner (T : List (Fin 19 × Fin 19 × Fin 19))
    (P : Fin 19 → Fin 19 → Fin 19)
    (hlen : T.length = 57)
    (hdu : checkDistinctAndUniqueB T P = true)
    (hcov : checkCoversB T P = true)
    (hsym : checkSymmB P = true)
    (hv0 : checkVeblenZeroP P = true)
    (hnv : checkNonVeblenP P = true) :
    IsSTS T ∧ T.length = 57 ∧ ∀ x : Fin 19, IsVeblenPoint T x ↔ x = 0 := by
  unfold checkDistinctAndUniqueB at hdu
  simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hdu
  have hdist : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := fun t ht =>
    let h := hdu t ht
    ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2⟩
  have hP_of_triple : ∀ a b c : Fin 19, IsTriple T a b c → P a b = c := by
    intro a b c htr
    rcases htr with h | h | h | h | h | h <;> have hp := hdu _ h
    · exact hp.1.1.1.1.1.2
    · exact hp.1.1.1.2
    · exact hp.1.1.1.1.2
    · exact hp.1.1.2
    · exact hp.1.2
    · exact hp.2
  have hP_sym : ∀ a b : Fin 19, P a b = P b a := by
    unfold checkSymmB at hsym
    simp only [List.all_eq_true, List.mem_finRange, true_imp_iff, beq_iff_eq] at hsym
    exact hsym
  have htriple_of_ne : ∀ a b : Fin 19, a ≠ b → IsTriple T a b (P a b) := by
    unfold checkCoversB at hcov
    simp only [List.all_eq_true, List.mem_finRange, true_imp_iff] at hcov
    intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h := hcov a b
      rw [if_pos hlt] at h
      exact (hasTripleB_eq_true_iff T a b (P a b)).mp h
    · have h := hcov b a
      rw [if_pos hgt] at h
      rw [hP_sym a b]
      exact isTriple_symm_213 ((hasTripleB_eq_true_iff T b a (P b a)).mp h)
  have hsts : IsSTS T := by
    refine ⟨hdist, fun a b hab => ⟨P a b, htriple_of_ne a b hab, fun c hc => (hP_of_triple a b c hc).symm⟩⟩
  refine ⟨hsts, hlen, fun x => ?_⟩
  constructor
  · intro hveb
    by_contra hx0
    unfold checkNonVeblenP at hnv
    simp only [List.all_eq_true, List.mem_finRange, true_imp_iff] at hnv
    have h := hnv x
    rw [beq_false_of_ne hx0] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    let w := nonVeblenWitness x
    have h1 : IsTriple T x w.1 w.2.1 := h.1.1.1.2 ▸ htriple_of_ne x w.1 h.1.1.1.1.1.1
    have h2 : IsTriple T x w.2.2.1 w.2.2.2.1 := h.1.1.2 ▸ htriple_of_ne x w.2.2.1 h.1.1.1.1.1.2
    have h3 : IsTriple T w.2.2.2.2 w.1 w.2.2.1 := h.1.2 ▸ htriple_of_ne w.2.2.2.2 w.1 h.1.1.1.1.2
    have h4 := hveb w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 h1 h2 h3
    exact h.2 (hP_of_triple _ _ _ h4)
  · rintro rfl a b c d t h1 h2 h3
    have ha0 : a ≠ 0 := (isTriple_ne hdist h1).1.symm
    have hc0 : c ≠ 0 := (isTriple_ne hdist h2).1.symm
    have hac : c ≠ a := (isTriple_ne hdist h3).2.2.symm
    have hb : b = P 0 a := (hP_of_triple 0 a b h1).symm
    have hd : d = P 0 c := (hP_of_triple 0 c d h2).symm
    have ht : t = P a c := by
      have h3' : IsTriple T a c t := by
        rcases h3 with h | h | h | h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
      exact (hP_of_triple a c t h3').symm
    unfold checkVeblenZeroP at hv0
    simp only [List.all_eq_true, List.mem_finRange, true_imp_iff] at hv0
    have h := hv0 a
    rw [beq_false_of_ne ha0] at h
    simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_finRange,
      true_imp_iff] at h
    have h' := h c
    rw [beq_false_of_ne hc0, beq_false_of_ne hac] at h'
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      bne_iff_ne, beq_iff_eq] at h'
    rw [hb, hd, ht, ← h'.2]
    exact htriple_of_ne _ _ h'.1

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_16307.main := by
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · exact verify_with_partner S0 partnerS0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact verify_with_partner S1 partnerS1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact verify_with_partner S2 partnerS2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
