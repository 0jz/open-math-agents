import OMAStatements.S_arxiv_1908_02259
import Mathlib

namespace OMA.S_arxiv_1908_02259

/-- The path starting at height `a`, ending at `0`, whose up-steps reach the heights `hs`. -/
def build : ℕ → List ℕ → List ℕ
  | 0, [] => [0]
  | a + 1, [] => (a + 1) :: build a []
  | 0, h :: hs => 0 :: build h hs
  | a + 1, h :: hs =>
      if h = a + 2 then (a + 1) :: build h hs else (a + 1) :: build a (h :: hs)
termination_by a hs => (hs.length, a)

theorem upHeights_cons_cons (a b : ℕ) (t : List ℕ) :
    upHeights (a :: b :: t) = if b = a + 1 then b :: upHeights (b :: t) else upHeights (b :: t) := by
  rw [upHeights]

theorem upHeights_single (a : ℕ) : upHeights [a] = [] := by
  rw [upHeights]
  intro a b t h
  simp at h

theorem length_eq (T : List ℕ) : ∀ (a e : ℕ),
    (a :: T).IsChain (fun a b => b = a + 1 ∨ a = b + 1) → (a :: T).getLast? = some e →
    (a :: T).length + e = 2 * (upHeights (a :: T)).length + a + 1 := by
  induction T with
  | nil =>
    intro a e _ hl
    simp at hl
    simp [upHeights_single]
    omega
  | cons b U ih =>
    intro a e hc hl
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hab, hc'⟩ := hc
    have hl' : (b :: U).getLast? = some e := by
      rw [List.getLast?_cons_cons] at hl
      exact hl
    have h1 := ih b e hc' hl'
    rw [upHeights_cons_cons]
    split_ifs with h
    · simp only [List.length_cons] at h1 ⊢
      omega
    · simp only [List.length_cons] at h1 ⊢
      omega

theorem chain_up (T : List ℕ) : ∀ (a : ℕ),
    (a :: T).IsChain (fun a b => b = a + 1 ∨ a = b + 1) →
    (a :: upHeights (a :: T)).IsChain (fun a b => b ≤ a + 1) := by
  induction T with
  | nil =>
    intro a _
    rw [upHeights_single]
    exact List.isChain_singleton a
  | cons b U ih =>
    intro a hc
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hab, hc'⟩ := hc
    have h1 := ih b hc'
    rw [upHeights_cons_cons]
    split_ifs with h
    · rw [List.isChain_cons_cons]
      exact ⟨by omega, h1⟩
    · refine List.IsChain.imp_head ?_ h1
      intro z hz
      omega

theorem pos_up (T : List ℕ) : ∀ (a : ℕ), ∀ x ∈ upHeights (a :: T), 0 < x := by
  induction T with
  | nil =>
    intro a x hx
    rw [upHeights_single] at hx
    simp at hx
  | cons b U ih =>
    intro a x hx
    rw [upHeights_cons_cons] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.mp hx with h2 | h2
      · omega
      · exact ih b x h2
    · exact ih b x hx

theorem build_head (a : ℕ) (hs : List ℕ) : ∃ T, build a hs = a :: T := by
  cases a with
  | zero =>
    cases hs with
    | nil => exact ⟨[], by rw [build]⟩
    | cons h hs => exact ⟨build h hs, by rw [build]⟩
  | succ a =>
    cases hs with
    | nil => exact ⟨build a [], by rw [build]⟩
    | cons h hs =>
      rw [build]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

theorem build_up (T : List ℕ) : ∀ (a : ℕ),
    (a :: T).IsChain (fun a b => b = a + 1 ∨ a = b + 1) → (a :: T).getLast? = some 0 →
    build a (upHeights (a :: T)) = a :: T := by
  induction T with
  | nil =>
    intro a _ hl
    simp at hl
    subst hl
    rw [upHeights_single, build]
  | cons b U ih =>
    intro a hc hl
    have hch := chain_up (b :: U) a hc
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hab, hc'⟩ := hc
    have hl' : (b :: U).getLast? = some 0 := by
      rw [List.getLast?_cons_cons] at hl
      exact hl
    have h1 := ih b hc' hl'
    rw [upHeights_cons_cons] at hch ⊢
    split_ifs at hch ⊢ with h
    · cases a with
      | zero => rw [build, h1]
      | succ a =>
        rw [build, if_pos (by omega), h1]
    · have hab' : a = b + 1 := by omega
      subst hab'
      cases hu : upHeights (b :: U) with
      | nil =>
        rw [hu] at h1
        rw [build, h1]
      | cons x xs =>
        have hch2 := chain_up U b hc'
        rw [hu] at h1 hch2
        rw [List.isChain_cons_cons] at hch2
        rw [build, if_neg (by omega), h1]

theorem up_build : ∀ (a : ℕ) (hs : List ℕ),
    (a :: hs).IsChain (fun a b => b ≤ a + 1) → (∀ x ∈ hs, 0 < x) →
    (build a hs).IsChain (fun a b => b = a + 1 ∨ a = b + 1) ∧ (build a hs).getLast? = some 0 ∧
      upHeights (build a hs) = hs := by
  intro a hs
  induction a, hs using build.induct with
  | case1 =>
    intro _ _
    rw [build]
    exact ⟨List.isChain_singleton 0, rfl, upHeights_single 0⟩
  | case2 a ih =>
    intro _ _
    obtain ⟨h1, h2, h3⟩ := ih (List.isChain_singleton a) (by simp)
    obtain ⟨T, hT⟩ := build_head a []
    rw [build]
    rw [hT] at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_cons_cons]
      exact ⟨Or.inr rfl, h1⟩
    · rw [List.getLast?_cons_cons]
      exact h2
    · rw [upHeights_cons_cons, if_neg (by omega)]
      exact h3
  | case3 h hs ih =>
    intro hc hp
    rw [List.isChain_cons_cons] at hc
    obtain ⟨h0, hc'⟩ := hc
    have hpos : 0 < h := hp h (by simp)
    obtain ⟨h1, h2, h3⟩ := ih hc' (fun x hx => hp x (by simp [hx]))
    obtain ⟨T, hT⟩ := build_head h hs
    rw [build]
    rw [hT] at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_cons_cons]
      exact ⟨Or.inl (by omega), h1⟩
    · rw [List.getLast?_cons_cons]
      exact h2
    · rw [upHeights_cons_cons, if_pos (by omega), h3]
  | case4 a hs ih =>
    intro hc hp
    rw [List.isChain_cons_cons] at hc
    obtain ⟨h0, hc'⟩ := hc
    obtain ⟨h1, h2, h3⟩ := ih hc' (fun x hx => hp x (by simp [hx]))
    obtain ⟨T, hT⟩ := build_head (a + 2) hs
    rw [build, if_pos rfl]
    rw [hT] at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_cons_cons]
      exact ⟨Or.inl (by omega), h1⟩
    · rw [List.getLast?_cons_cons]
      exact h2
    · rw [upHeights_cons_cons, if_pos (by omega), h3]
  | case5 a h hs hh ih =>
    intro hc hp
    have hc2 : (a :: h :: hs).IsChain (fun a b => b ≤ a + 1) := by
      rw [List.isChain_cons_cons] at hc ⊢
      exact ⟨by omega, hc.2⟩
    obtain ⟨h1, h2, h3⟩ := ih hc2 hp
    obtain ⟨T, hT⟩ := build_head a (h :: hs)
    rw [build, if_neg hh]
    rw [hT] at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_cons_cons]
      exact ⟨Or.inr rfl, h1⟩
    · rw [List.getLast?_cons_cons]
      exact h2
    · rw [upHeights_cons_cons, if_neg (by omega)]
      exact h3

end OMA.S_arxiv_1908_02259

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_02259.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨hlen, hhead, hlast, hchain⟩ := hS
    cases S with
    | nil => simp at hhead
    | cons a T =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hl := OMA.S_arxiv_1908_02259.length_eq T 0 0 hchain hlast
      refine ⟨?_, rfl, OMA.S_arxiv_1908_02259.chain_up T 0 hchain, ?_⟩
      · simp only [List.length_cons] at hlen hl ⊢
        omega
      · intro x hx
        exact OMA.S_arxiv_1908_02259.pos_up T 0 x hx
  · intro S hS S' hS' heq
    obtain ⟨hlen, hhead, hlast, hchain⟩ := hS
    obtain ⟨hlen', hhead', hlast', hchain'⟩ := hS'
    cases S with
    | nil => simp at hhead
    | cons a T =>
      cases S' with
      | nil => simp at hhead'
      | cons a' T' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead hhead'
        subst hhead
        subst hhead'
        have heq' : OMA.S_arxiv_1908_02259.upHeights (0 :: T) =
            OMA.S_arxiv_1908_02259.upHeights (0 :: T') := by
          simpa using heq
        rw [← OMA.S_arxiv_1908_02259.build_up T 0 hchain hlast,
          ← OMA.S_arxiv_1908_02259.build_up T' 0 hchain' hlast', heq']
  · intro H hH
    obtain ⟨hlen, hhead, hchain, hpos⟩ := hH
    cases H with
    | nil => simp at hhead
    | cons a hs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      obtain ⟨h1, h2, h3⟩ := OMA.S_arxiv_1908_02259.up_build 0 hs hchain hpos
      obtain ⟨T, hT⟩ := OMA.S_arxiv_1908_02259.build_head 0 hs
      refine ⟨OMA.S_arxiv_1908_02259.build 0 hs, ⟨?_, ?_, h2, h1⟩, ?_⟩
      · rw [hT] at h1 h2 h3 ⊢
        have hl := OMA.S_arxiv_1908_02259.length_eq T 0 0 h1 h2
        rw [h3] at hl
        simp only [List.length_cons] at hlen hl ⊢
        omega
      · rw [hT]
        rfl
      · show 0 :: OMA.S_arxiv_1908_02259.upHeights (OMA.S_arxiv_1908_02259.build 0 hs) = 0 :: hs
        rw [h3]
