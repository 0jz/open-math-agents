import OMAStatements.S_mo_332441
import Mathlib

namespace OMA.W261e

open OMA.S_mo_332441

theorem shift_apply (S : Finset (Fin 5)) (i : Fin 5) (y x : Fin 5 → ZMod 2) :
    shift S i y x = if OnLayer S i y x then Function.update x i (x i + 1) else x := rfl

theorem z2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem h11 : (1 : ZMod 2) + 1 = 0 := by decide

theorem h01 : (0 : ZMod 2) ≠ 1 := by decide

theorem third : ∀ i a : Fin 5, ∃ c : Fin 5, c ≠ i ∧ c ≠ a := by decide

/-- a 3-shift is a product of two 2-shifts -/
theorem split3 (S : Finset (Fin 5)) (i j : Fin 5) (y : Fin 5 → ZMod 2) (hj : j ∈ S) (hji : j ≠ i) :
    shift S i y = shift (S.erase j) i (Function.update y j 0) *
      shift (S.erase j) i (Function.update y j 1) := by
  have key : ∀ (v : ZMod 2) (x : Fin 5 → ZMod 2),
      OnLayer (S.erase j) i (Function.update y j v) x ↔ (OnLayer S i y x ∧ x j = v) := by
    intro v x
    constructor
    · intro h
      refine ⟨fun k hk hki => ?_, ?_⟩
      · have hkj : k ≠ j := fun e => hk (e ▸ hj)
        have := h k (by simp [hk]) hki
        rwa [Function.update_of_ne hkj] at this
      · have := h j (by simp) hji
        rwa [Function.update_self] at this
    · rintro ⟨h, hv⟩ k hk hki
      by_cases hkj : k = j
      · subst hkj; rw [Function.update_self]; exact hv
      · rw [Function.update_of_ne hkj]
        exact h k (fun hkS => hk (Finset.mem_erase.mpr ⟨hkj, hkS⟩)) hki
  have inv : ∀ (w : ZMod 2) (x : Fin 5 → ZMod 2),
      OnLayer S i y (Function.update x i w) ↔ OnLayer S i y x := by
    intro w x
    constructor <;> intro h k hk hki <;> have := h k hk hki
    · rwa [Function.update_of_ne hki] at this
    · rwa [Function.update_of_ne hki]
  ext1 x
  rw [Equiv.Perm.mul_apply]
  simp only [shift_apply, key]
  by_cases hL : OnLayer S i y x
  · rcases z2 (x j) with h0 | h1
    · simp [hL, h0]
    · simp [hL, h1, inv, Function.update_of_ne hji, h01.symm]
  · simp [hL]

theorem le1 : G 2 5 3 ≤ G 2 5 2 := by
  unfold G
  rw [Subgroup.closure_le]
  rintro σ ⟨S, i, hi, y, hcard, rfl⟩
  have hne : (S.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi, hcard]; norm_num
  obtain ⟨j, hj⟩ := hne
  rw [Finset.mem_erase] at hj
  rw [split3 S i j y hj.2 hj.1]
  have hc : (S.erase j).card = 2 := by rw [Finset.card_erase_of_mem hj.2, hcard]
  have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨fun e => hj.1 e.symm, hi⟩
  exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_, i, hi', _, hc, rfl⟩)
    (Subgroup.subset_closure ⟨_, i, hi', _, hc, rfl⟩)

def P1 (i a c : Fin 5) (y x : Fin 5 → ZMod 2) : Prop :=
  ∀ j, j ≠ i → j ≠ a → j ≠ c → x j = y j

theorem invol (S : Finset (Fin 5)) (i : Fin 5) (y x : Fin 5 → ZMod 2) :
    shift S i y (shift S i y x) = x := by
  have inv : ∀ (w : ZMod 2) (x : Fin 5 → ZMod 2),
      OnLayer S i y (Function.update x i w) ↔ OnLayer S i y x := by
    intro w x
    constructor <;> intro h k hk hki <;> have := h k hk hki
    · rwa [Function.update_of_ne hki] at this
    · rwa [Function.update_of_ne hki]
  by_cases hL : OnLayer S i y x
  · rw [shift_apply S i y x, if_pos hL, shift_apply, if_pos ((inv _ _).2 hL)]
    rw [Function.update_self, Function.update_idem, add_assoc, h11, add_zero,
      Function.update_eq_self]
  · rw [shift_apply S i y x, if_neg hL, shift_apply, if_neg hL]

/-- the Toffoli identity: a 2-shift is a product of four 3-shifts -/
theorem toff (i a c : Fin 5) (y : Fin 5 → ZMod 2) (hai : a ≠ i) (hci : c ≠ i) (hca : c ≠ a) :
    shift {i, a} i y =
      shift {i, a, c} a y * shift ((Finset.univ.erase a).erase c) i (Function.update y a 1) *
      shift {i, a, c} a y * shift ((Finset.univ.erase a).erase c) i (Function.update y a 1) := by
  have hS : ∀ x : Fin 5 → ZMod 2, OnLayer {i, a} i y x ↔ (P1 i a c y x ∧ x c = y c) := by
    intro x
    constructor
    · intro h
      exact ⟨fun j h1 h2 _ => h j (by simp [h1, h2]) h1, h c (by simp [hci, hca]) hci⟩
    · rintro ⟨h, hc⟩ j hj hji
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      by_cases hjc : j = c
      · subst hjc; exact hc
      · exact h j hj.1 hj.2 hjc
  have hA : ∀ x : Fin 5 → ZMod 2, OnLayer {i, a, c} a y x ↔ P1 i a c y x := by
    intro x
    constructor
    · intro h j h1 h2 h3
      exact h j (by simp [h1, h2, h3]) h2
    · intro h j hj _
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact h j hj.1 hj.2.1 hj.2.2
  have hB : ∀ x : Fin 5 → ZMod 2,
      OnLayer ((Finset.univ.erase a).erase c) i (Function.update y a 1) x ↔
      (x a = 1 ∧ x c = y c) := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := h a (by simp) hai
        rwa [Function.update_self] at this
      · have := h c (by simp) hci
        rwa [Function.update_of_ne hca] at this
    · rintro ⟨h1, h2⟩ j hj _
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hj
      by_cases hjc : j = c
      · subst hjc; rw [Function.update_of_ne hca]; exact h2
      · have hja := hj hjc
        subst hja; rw [Function.update_self]; exact h1
  have hPi : ∀ (w : ZMod 2) (x : Fin 5 → ZMod 2),
      P1 i a c y (Function.update x i w) ↔ P1 i a c y x := by
    intro w x
    constructor <;> intro h j h1 h2 h3 <;> have := h j h1 h2 h3
    · rwa [Function.update_of_ne h1] at this
    · rwa [Function.update_of_ne h1]
  have hPa : ∀ (w : ZMod 2) (x : Fin 5 → ZMod 2),
      P1 i a c y (Function.update x a w) ↔ P1 i a c y x := by
    intro w x
    constructor <;> intro h j h1 h2 h3 <;> have := h j h1 h2 h3
    · rwa [Function.update_of_ne h2] at this
    · rwa [Function.update_of_ne h2]
  obtain ⟨A, hAe⟩ : ∃ A, A = shift {i, a, c} a y := ⟨_, rfl⟩
  obtain ⟨B, hBe⟩ : ∃ B, B = shift ((Finset.univ.erase a).erase c) i (Function.update y a 1) :=
    ⟨_, rfl⟩
  rw [← hAe, ← hBe]
  have Ap : ∀ x, P1 i a c y x → A x = Function.update x a (x a + 1) := fun x h => by
    rw [hAe, shift_apply, if_pos ((hA x).2 h)]
  have An : ∀ x, ¬ P1 i a c y x → A x = x := fun x h => by
    rw [hAe, shift_apply, if_neg (fun h' => h ((hA x).1 h'))]
  have Bp : ∀ x, x a = 1 → x c = y c → B x = Function.update x i (x i + 1) := fun x h1 h2 => by
    rw [hBe, shift_apply, if_pos ((hB x).2 ⟨h1, h2⟩)]
  have Bn : ∀ x, ¬ (x a = 1 ∧ x c = y c) → B x = x := fun x h => by
    rw [hBe, shift_apply, if_neg (fun h' => h ((hB x).1 h'))]
  have AA : ∀ x, A (A x) = x := fun x => by rw [hAe]; exact invol _ _ _ _
  have BB : ∀ x, B (B x) = x := fun x => by rw [hBe]; exact invol _ _ _ _
  have BP : ∀ x, P1 i a c y (B x) ↔ P1 i a c y x := by
    intro x
    by_cases h : x a = 1 ∧ x c = y c
    · rw [Bp x h.1 h.2, hPi]
    · rw [Bn x h]
  ext1 x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, shift_apply]
  by_cases hP : P1 i a c y x
  · by_cases hc : x c = y c
    · rw [if_pos ((hS x).2 ⟨hP, hc⟩)]
      rcases z2 (x a) with h0 | h1
      · rw [Bn x (fun h => h01 (h0.symm.trans h.1)), Ap x hP, h0, zero_add,
          Bp _ (Function.update_self ..) (by rw [Function.update_of_ne hca]; exact hc),
          Ap _ ((hPi _ _).2 ((hPa _ _).2 hP))]
        funext j
        by_cases hja : j = a
        · subst hja
          rw [Function.update_self, Function.update_of_ne hai, Function.update_of_ne hai,
            Function.update_self, h11, h0]
        · by_cases hji : j = i
          · subst hji
            rw [Function.update_of_ne hja, Function.update_self, Function.update_self,
              Function.update_of_ne hja]
          · simp [Function.update_of_ne hja, Function.update_of_ne hji]
      · rw [Bp x h1 hc, Ap _ ((hPi _ _).2 hP)]
        rw [Bn (Function.update _ a _), ← Ap _ ((hPi _ _).2 hP), AA]
        rintro ⟨h, _⟩
        rw [Function.update_self, Function.update_of_ne hai, h1, h11] at h
        exact h01 h
    · rw [if_neg (fun h => hc ((hS x).1 h).2)]
      rw [Bn x (fun h => hc h.2), Ap x hP, Bn (Function.update _ a _), ← Ap x hP, AA]
      rintro ⟨_, h⟩
      rw [Function.update_of_ne hca] at h
      exact hc h
  · rw [if_neg (fun h => hP ((hS x).1 h).1)]
    rw [An (B x) (fun h => hP ((BP x).1 h)), BB, An x hP]

theorem le2 : G 2 5 2 ≤ G 2 5 3 := by
  unfold G
  rw [Subgroup.closure_le]
  rintro σ ⟨S, i, hi, y, hcard, rfl⟩
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  have hex : ∃ a, a ≠ i ∧ ({u, v} : Finset (Fin 5)) = {i, a} := by
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨v, huv.symm, rfl⟩
    · exact ⟨u, huv, Finset.pair_comm u i⟩
  obtain ⟨a, hai, hS⟩ := hex
  obtain ⟨c, hci, hca⟩ := third i a
  rw [hS, toff i a c y hai hci hca]
  have hA : shift {i, a, c} a y ∈ Subgroup.closure {σ | ∃ S : Finset (Fin 5), ∃ i ∈ S,
      ∃ y : Fin 5 → ZMod 2, S.card = 2 + 1 ∧ σ = shift S i y} := by
    refine Subgroup.subset_closure ⟨_, a, by simp, y, ?_, rfl⟩
    rw [Finset.card_insert_of_notMem (by simp [hai.symm, hci.symm]),
      Finset.card_pair hca.symm]
  have hB : shift ((Finset.univ.erase a).erase c) i (Function.update y a 1) ∈
      Subgroup.closure {σ | ∃ S : Finset (Fin 5), ∃ i ∈ S,
      ∃ y : Fin 5 → ZMod 2, S.card = 2 + 1 ∧ σ = shift S i y} := by
    refine Subgroup.subset_closure ⟨_, i, by simp [hai.symm, hci.symm], _, ?_, rfl⟩
    rw [Finset.card_erase_of_mem (by simp [hca]), Finset.card_erase_of_mem (by simp)]
    simp
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hA hB) hA) hB

end OMA.W261e

theorem OMA.solution : type_of% @OMA.S_mo_332441.main :=
  ⟨2, 5, 2, le_rfl, by norm_num, by norm_num,
    le_antisymm OMA.W261e.le2 OMA.W261e.le1⟩
