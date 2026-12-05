import OMAStatements.S_mo_140398
import Mathlib

open OMA.S_mo_140398

theorem OMA.parity140398 {α : Type*} (S : Finset α) (g : α → α) (hg : ∀ a, g (g a) = a)
    (hmem : ∀ a ∈ S, g a ∈ S) [DecidablePred (fun a => g a = a)] :
    (S.filter (fun a => g a = a)).card % 2 = S.card % 2 := by
  have h0 : ∑ a ∈ S, (if g a = a then (0 : ZMod 2) else 1) = 0 := by
    apply Finset.sum_involution (fun a _ => g a)
    · intro a ha
      by_cases h : g a = a
      · simp [h]
      · have h' : ¬ (g (g a) = g a) := by
          rw [hg]
          exact fun e => h e.symm
        simp only [h, h', if_false]
        decide
    · intro a ha h
      by_contra h2
      simp [h2] at h
    · intro a ha
      exact hmem a ha
    · intro a ha
      exact hg a
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun a => g a = a)
  have h2 : ((S.filter (fun a => ¬ g a = a)).card : ZMod 2) = 0 := by
    rw [Finset.natCast_card_filter]
    refine Eq.trans ?_ h0
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : g a = a <;> simp [h]
  have h3 : ((S.filter (fun a => g a = a)).card : ZMod 2) = (S.card : ZMod 2) := by
    rw [← h1]
    push_cast
    rw [h2, add_zero]
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp h3

def OMA.cj (v : V) : V := fun j => star (v j)

theorem OMA.cj_cj (v : V) : OMA.cj (OMA.cj v) = v := by
  funext j
  simp [OMA.cj]

theorem OMA.cj_smul (s : ℂ) (v : V) : OMA.cj (s • v) = star s • OMA.cj v := by
  funext j
  simp [OMA.cj]

def OMA.ca {d : ℕ} (a : Coeff d) : Coeff d := fun i j => star (a i j)

theorem OMA.val_ca {d : ℕ} (a : Coeff d) (t : ℂ) :
    val (OMA.ca a) t = OMA.cj (val a (star t)) := by
  funext j
  simp [val, OMA.ca, OMA.cj]

theorem OMA.topv_ca {d : ℕ} (a : Coeff d) : topv (OMA.ca a) = OMA.cj (topv a) := rfl

theorem OMA.conjC_cone {d : ℕ} (a : Coeff d) : conjC (cone a) = cone (OMA.ca a) := by
  ext v
  show OMA.cj v ∈ cone a ↔ v ∈ cone (OMA.ca a)
  simp only [cone, Set.mem_ofPred_eq, OMA.val_ca, OMA.topv_ca]
  constructor
  · rintro (⟨t, s, h⟩ | ⟨s, h⟩)
    · left
      refine ⟨star t, star s, ?_⟩
      rw [star_star, ← OMA.cj_smul, ← h, OMA.cj_cj]
    · right
      refine ⟨star s, ?_⟩
      rw [← OMA.cj_smul, ← h, OMA.cj_cj]
  · rintro (⟨t, s, h⟩ | ⟨s, h⟩)
    · left
      refine ⟨star t, star s, ?_⟩
      rw [h, OMA.cj_smul, OMA.cj_cj]
    · right
      refine ⟨star s, ?_⟩
      rw [h, OMA.cj_smul, OMA.cj_cj]

theorem OMA.good_ca {d : ℕ} (a : Coeff d) (h : good a) : good (OMA.ca a) := by
  obtain ⟨h1, h2, E, hE⟩ := h
  have hinj : ∀ v w : V, OMA.cj v = OMA.cj w → v = w := by
    intro v w e
    have := congrArg OMA.cj e
    rwa [OMA.cj_cj, OMA.cj_cj] at this
  have hz : OMA.cj (0 : V) = 0 := by
    funext j
    simp [OMA.cj]
  refine ⟨?_, ?_, E.image star, ?_⟩
  · rw [OMA.topv_ca]
    intro e
    exact h1 (hinj _ _ (e.trans hz.symm))
  · intro t
    rw [OMA.val_ca]
    intro e
    exact h2 (star t) (hinj _ _ (e.trans hz.symm))
  · intro t ht u s e
    rw [OMA.val_ca, OMA.val_ca] at e
    have ht' : star t ∉ E := by
      intro hmem
      apply ht
      rw [Finset.mem_image]
      exact ⟨star t, hmem, star_star t⟩
    have e2 : val a (star t) = star s • val a (star u) := by
      apply hinj
      rw [OMA.cj_smul, star_star]
      exact e
    have := hE (star t) ht' (star u) (star s) e2
    exact star_injective this

theorem OMA.solution : type_of% @OMA.S_mo_140398.main := by
  intro d N hd p hp S hS hN
  classical
  have hinv : ∀ C : Set V, conjC (conjC C) = C := by
    intro C
    ext v
    show OMA.cj (OMA.cj v) ∈ C ↔ v ∈ C
    rw [OMA.cj_cj]
  have hmem : ∀ C ∈ S, conjC C ∈ S := by
    intro C hC
    have hC' : C ∈ curves d p := by
      rw [← hS]
      exact Finset.mem_coe.mpr hC
    have h3 : conjC C ∈ curves d p := by
      obtain ⟨⟨a, ga, rfl⟩, hpts⟩ := hC'
      refine ⟨⟨OMA.ca a, OMA.good_ca a ga, OMA.conjC_cone a⟩, ?_⟩
      intro i
      show OMA.cj (fun j => (p i j : ℂ)) ∈ cone a
      have h4 : OMA.cj (fun j => (p i j : ℂ)) = (fun j => (p i j : ℂ)) := by
        funext j
        simp [OMA.cj]
      rw [h4]
      exact hpts i
    rw [← hS] at h3
    exact Finset.mem_coe.mp h3
  rw [← hN]
  convert OMA.parity140398 S conjC hinv hmem
