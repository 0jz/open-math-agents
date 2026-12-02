import OMAStatements.S_mo_503909
import Mathlib

namespace OMA.P503909

def fa : ℕ → ℕ
  | 0 => 4
  | m + 1 => 10 * fa m + 9

def fr : ℕ → ℕ
  | 0 => 1
  | m + 1 => 10 * fr m + 1

def fb : ℕ → ℕ
  | 0 => 5
  | m + 1 => 10 * fb m

lemma dig_step (x c : ℕ) (hc : c < 10) (h : 0 < 10 * x + c) :
    Nat.digits 10 (10 * x + c) = c :: Nat.digits 10 x := by
  rw [Nat.digits_def' (by norm_num) h]
  congr 1
  · omega
  · congr 1; omega

lemma fa_pos (m : ℕ) : m ≤ fa m := by
  induction m with
  | zero => simp [fa]
  | succ m ih => simp only [fa]; omega

lemma fr_pos (m : ℕ) : 0 < fr m := by
  induction m with
  | zero => simp [fr]
  | succ m ih => simp only [fr]; omega

lemma fb_pos (m : ℕ) : 0 < fb m := by
  induction m with
  | zero => simp [fb]
  | succ m ih => simp only [fb]; omega

lemma fa_dig (m : ℕ) : ∀ d ∈ Nat.digits 10 (fa m), d = 4 ∨ d = 9 := by
  induction m with
  | zero => intro d hd; simp [fa] at hd; omega
  | succ m ih =>
    intro d hd
    simp only [fa] at hd
    rw [dig_step _ _ (by norm_num) (by omega)] at hd
    rcases List.mem_cons.mp hd with h | h
    · right; exact h
    · exact ih d h

lemma fr_dig (m : ℕ) : ∀ d ∈ Nat.digits 10 (fr m), d = 1 := by
  induction m with
  | zero => intro d hd; simp [fr] at hd; omega
  | succ m ih =>
    intro d hd
    simp only [fr] at hd
    rw [dig_step _ _ (by norm_num) (by omega)] at hd
    rcases List.mem_cons.mp hd with h | h
    · exact h
    · exact ih d h

lemma fb_dig (m : ℕ) : ∀ d ∈ Nat.digits 10 (fb m), d = 5 ∨ d = 0 := by
  induction m with
  | zero => intro d hd; simp [fb] at hd; omega
  | succ m ih =>
    intro d hd
    simp only [fb] at hd
    have := fb_pos m
    have e : 10 * fb m = 10 * fb m + 0 := by ring
    rw [e, dig_step _ _ (by norm_num) (by omega)] at hd
    rcases List.mem_cons.mp hd with h | h
    · right; exact h
    · exact ih d h

lemma rel1 (m : ℕ) : 2 * fa m + 1 = 9 * fr m := by
  induction m with
  | zero => simp [fa, fr]
  | succ m ih => simp only [fa, fr]; omega

lemma rel2 (m : ℕ) : 2 * fa m + 2 = 2 * fb m := by
  induction m with
  | zero => simp [fa, fb]
  | succ m ih => simp only [fa, fb]; omega

end OMA.P503909

open OMA.P503909 in
theorem OMA.solution : type_of% @OMA.S_mo_503909.main := by
  intro N
  refine ⟨2 * fa (N + 1), by have := fa_pos (N + 1); omega, ?_, ?_, ?_⟩
  · refine ⟨2, fa (N + 1), by norm_num, ?_, by ring, ?_⟩
    · simp only [fa]; omega
    · intro d hd
      have h2 : Nat.digits 10 2 = [2] := by norm_num
      rw [h2, List.mem_singleton] at hd
      intro h
      rcases fa_dig (N + 1) d h with h' | h' <;> omega
  · refine ⟨9, fr (N + 1), by norm_num, ?_, by rw [← rel1 (N + 1)], ?_⟩
    · simp only [fr]; have := fr_pos N; omega
    · intro d hd
      have h2 : Nat.digits 10 9 = [9] := by norm_num
      rw [h2, List.mem_singleton] at hd
      intro h
      have := fr_dig (N + 1) d h
      rw [hd] at this
      norm_num at this
  · refine ⟨2, fb (N + 1), by norm_num, ?_, by rw [rel2 (N + 1)], ?_⟩
    · simp only [fb]; have := fb_pos N; omega
    · intro d hd
      have h2 : Nat.digits 10 2 = [2] := by norm_num
      rw [h2, List.mem_singleton] at hd
      intro h
      rcases fb_dig (N + 1) d h with h' | h' <;> omega
