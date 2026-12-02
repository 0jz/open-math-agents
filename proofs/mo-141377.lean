import OMAStatements.S_mo_141377
import Mathlib

namespace OMA.W224
open OMA.S_mo_141377

def mat (N B L : ℕ) (U : Fin L → Fin N → Bool) : MatrixN N :=
  fun i j => min B (∑ c, if bits (U c) i = bits (U c) j then 0 else 1)

theorem states_iff (N B : ℕ) : ∀ (L : ℕ) (s : MatrixN N),
    s ∈ states N B L ↔ ∃ U : Fin L → Fin N → Bool, s = mat N B L U := by
  intro L
  induction L with
  | zero =>
    intro s
    simp only [states, Finset.mem_singleton]
    constructor
    · intro h; exact ⟨fun c => c.elim0, by subst h; funext i j; simp [mat]⟩
    · rintro ⟨U, rfl⟩; funext i j; simp [mat]
  | succ L ih =>
    intro s
    simp only [states, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s', hs', u, rfl⟩
      obtain ⟨U', rfl⟩ := (ih s').1 hs'
      refine ⟨Fin.snoc U' u, ?_⟩
      funext i j
      simp only [step, mat, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rcases le_total B (∑ c, if bits (U' c) i = bits (U' c) j then 0 else 1) with h | h
      · rw [min_eq_left h, min_eq_left (by omega), min_eq_left (by omega)]
      · rw [min_eq_right h]
    · rintro ⟨U, rfl⟩
      refine ⟨mat N B L (fun c => U c.castSucc), (ih _).2 ⟨_, rfl⟩, U (Fin.last L), ?_⟩
      funext i j
      simp only [step, mat, Fin.sum_univ_castSucc]
      rcases le_total B (∑ c : Fin L, if bits (U c.castSucc) i = bits (U c.castSucc) j
        then 0 else 1) with h | h
      · rw [min_eq_left h, min_eq_left (by omega), min_eq_left (by omega)]
      · rw [min_eq_right h]

theorem degree_min {N : ℕ} (cs : Bool) (W : ℕ) (d : Fin N → Fin N → ℕ) (i : Fin N) :
    degree cs W (fun a b => min (2 * W + 1) (d a b)) i = degree cs W d i := by
  unfold degree
  congr 1
  apply Finset.filter_congr
  intro j _
  have : min (2 * W + 1) (d i j) < 2 * W ↔ d i j < 2 * W := by omega
  rw [this]

theorem packing_min {N : ℕ} (W : ℕ) (d : Fin N → Fin N → ℕ) :
    packing W (fun a b => min (2 * W + 1) (d a b)) = packing W d := by
  unfold packing
  congr 1
  apply Finset.filter_congr
  intro A _
  have : ∀ i j, (2 * W ≤ min (2 * W + 1) (d i j) ↔ 2 * W ≤ d i j) := by intro i j; omega
  simp only [this]

theorem mat_some {N L : ℕ} (B : ℕ) (v : Fin N → Fin L → Bool) (a b : Fin N) :
    mat N B L (fun c i => v i c) (some a) (some b) = min B (distance (v a) (v b)) := rfl

theorem mat_none {N L : ℕ} (B : ℕ) (v : Fin N → Fin L → Bool) (b : Fin N) :
    mat N B L (fun c i => v i c) none (some b) = min B (distance (fun _ => false) (v b)) := rfl

theorem dist_pos {L : ℕ} (u v : Fin L → Bool) : 0 < distance u v ↔ u ≠ v := by
  unfold distance
  rw [Nat.pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
  simp [funext_iff]

theorem core (N L W D a : ℕ) (cs : Bool) :
    attainable N L W D a cs ↔ a ∈ OMA.S_mo_141377.spectrum N L W D cs := by
  unfold attainable OMA.S_mo_141377.spectrum
  simp only [Finset.mem_image, Finset.mem_filter, states_iff]
  constructor
  · rintro ⟨v, hinj, hw, hdeg, hpack⟩
    refine ⟨mat N (2 * W + 1) L (fun c i => v i c), ⟨⟨_, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro i j hij
      rw [mat_some]
      have := (dist_pos (v i) (v j)).2 (fun h => hij (hinj h))
      omega
    · intro i
      rw [mat_none, hw i]; omega
    · intro i
      simp only [mat_some]
      rw [degree_min]; exact hdeg i
    · simp only [mat_some]
      rw [packing_min]; exact hpack
  · rintro ⟨s, ⟨⟨U, rfl⟩, h1, h2, h3⟩, hp⟩
    refine ⟨fun i c => U c i, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      have := h1 i j hne
      rw [mat_some (2 * W + 1) (fun i c => U c i)] at this
      have h0 := (dist_pos (fun c => U c i) (fun c => U c j)).1 (by omega)
      exact h0 hij
    · intro i
      have := h2 i
      rw [mat_none (2 * W + 1) (fun i c => U c i)] at this
      change min (2 * W + 1) (distance (fun _ => false) (fun c => U c i)) = W at this
      show distance (fun _ => false) (fun c => U c i) = W
      omega
    · intro i
      have := h3 i
      simp only [mat_some (2 * W + 1) (fun i c => U c i)] at this
      rw [degree_min] at this; exact this
    · simp only [mat_some (2 * W + 1) (fun i c => U c i)] at hp
      rw [packing_min] at hp; exact hp

end OMA.W224

theorem OMA.solution : type_of% @OMA.S_mo_141377.main := by
  intro p k w N _ _ a cs
  exact OMA.W224.core N _ _ _ a cs
