import OMAStatements.S_mo_51765
import Mathlib

namespace OMA.W264
open OMA.S_mo_51765
universe u v

theorem evalFrom_repeat {α : Type u} {σ : Type v} (M : DFA α σ) (w : List α) (k : ℕ) (s : σ) :
    M.evalFrom s (repeatWord w k) = (fun t => M.evalFrom t w)^[k] s := by
  induction k generalizing s with
  | zero => simp [repeatWord]
  | succ k ih =>
    have e : repeatWord w (k+1) = w ++ repeatWord w k := by
      simp [repeatWord, List.replicate_succ]
    rw [e, DFA.evalFrom_of_append, ih, Function.iterate_succ_apply]

theorem short_word {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ] (M : DFA α σ) :
    ∀ (n : ℕ) (w : List α), w.length = n →
      ∃ w' : List α, w'.length < Fintype.card (σ → σ) ∧ ∀ s, M.evalFrom s w' = M.evalFrom s w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    by_cases hlt : w.length < Fintype.card (σ → σ)
    · exact ⟨w, hlt, fun _ => rfl⟩
    · rw [not_lt] at hlt
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (w.length + 1) => fun s => M.evalFrom s (w.take i)) (by rw [Fintype.card_fin]; omega)
      wlog hlt' : i < j generalizing i j
      · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt') hij.symm)
      have hi := i.2
      have hj := j.2
      have hlt2 : i.val < j.val := hlt'
      have key : ∀ s, M.evalFrom s (w.take i ++ w.drop j) = M.evalFrom s w := by
        intro s
        have h1 : M.evalFrom s (w.take i) = M.evalFrom s (w.take j) := congrFun heq s
        rw [DFA.evalFrom_of_append, h1, ← DFA.evalFrom_of_append, List.take_append_drop]
      obtain ⟨w', h1, h2⟩ := ih (w.take i ++ w.drop j).length
        (by simp only [List.length_append, List.length_take, List.length_drop]; omega) _ rfl
      exact ⟨w', h1, fun s => (h2 s).trans (key s)⟩

theorem short_iter {σ : Type v} [Fintype σ] (f : σ → σ) (x : σ) :
    ∀ k : ℕ, 0 < k → ∃ j, j < Fintype.card σ ∧ f^[j+1] x = f^[k] x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hle : k ≤ Fintype.card σ
    · refine ⟨k-1, by omega, ?_⟩
      have : k - 1 + 1 = k := by omega
      rw [this]
    · rw [not_le] at hle
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (Fintype.card σ + 1) => f^[i.val+1] x) (by simp)
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
      have hi := i.2
      have hj := j.2
      have hlt2 : i.val < j.val := hlt
      have heq' : f^[i.val+1] x = f^[j.val+1] x := heq
      have hk' : f^[k - (j.val - i.val)] x = f^[k] x := by
        have e1 : k = (k - (j.val+1)) + (j.val+1) := by omega
        have e2 : k - (j.val - i.val) = (k - (j.val+1)) + (i.val+1) := by omega
        conv_rhs => rw [e1, Function.iterate_add_apply]
        rw [e2, Function.iterate_add_apply, heq']
      obtain ⟨j', h1, h2⟩ := ih (k - (j.val - i.val)) (by omega) (by omega)
      exact ⟨j', h1, h2.trans hk'⟩

theorem aux {α : Type u} {σ : Type v} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (M : DFA α σ) [DecidablePred M.accept] : circularDecision M = true ↔ Circular M := by
  unfold circularDecision
  rw [@decide_eq_true_iff _ (smallCheckDecidable M)]
  constructor
  · intro h w hw k hk
    obtain ⟨w', hl, he⟩ := short_word M _ w rfl
    obtain ⟨j, hj, hjk⟩ := short_iter (fun t => M.evalFrom t w) M.start k hk
    have hw' : M.eval w' ∈ M.accept := by
      have : M.eval w' = M.eval w := he M.start
      rw [this]; exact hw
    have h2 := h ⟨w'.length, hl⟩ ⟨w', rfl⟩ hw' ⟨j, hj⟩
    have e1 : M.eval (repeatWord w' (j+1)) = M.eval (repeatWord w k) := by
      change M.evalFrom M.start (repeatWord w' (j+1)) = M.evalFrom M.start (repeatWord w k)
      rw [evalFrom_repeat, evalFrom_repeat]
      have : (fun t => M.evalFrom t w') = (fun t => M.evalFrom t w) := funext he
      rw [this]; exact hjk
    rw [← e1]; exact h2
  · intro h n w hw k
    exact h w.1 hw (k.val+1) (Nat.succ_pos _)

end OMA.W264

theorem OMA.solution : type_of% @OMA.S_mo_51765.main := @OMA.W264.aux
