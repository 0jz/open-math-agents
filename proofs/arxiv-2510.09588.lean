import OMAStatements.S_arxiv_2510_09588
import Mathlib
open OMA.S_arxiv_2510_09588 Filter
private lemma vals (k : ℕ) : inv (k+2) = (9*3^k, 3^k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change tripleCover 2 0 (inv (k+2)) = _
    rw [ih]; simp [tripleCover, pow_succ]; ring_nf; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_09588.main := by
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    simp [invS, vals, tripleCover, pow_succ] <;> ring_nf <;> simp
  · have h : Tendsto (fun k : ℕ => (3:ℝ)^k + 2) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).atTop_add tendsto_const_nhds
    have t := (tendsto_const_nhds (x := (9:ℝ))).sub ((tendsto_const_nhds (x := (18:ℝ))).mul (tendsto_inv_atTop_zero.comp h))
    apply (tendsto_add_atTop_iff_nat 2).mp
    convert t using 1
    · funext k
      simp [vals, Function.comp_def]
      field_simp <;> ring
    · norm_num
