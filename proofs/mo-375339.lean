import OMAStatements.S_mo_375339
import Mathlib

open OMA.S_mo_375339 in
theorem OMA.solution : type_of% @OMA.S_mo_375339.main := by
  refine ⟨?_, ?_⟩
  · intro a b c d e f hdet
    constructor
    · intro h
      have hx : ∀ x : ℝ, c * x + d * x ^ 2 + f = (a * x + b * x ^ 2 + e) ^ 2 := by
        intro x
        have hm : aff a b c d e f (x, x ^ 2) ∈ aff a b c d e f '' P := ⟨(x, x ^ 2), by simp [P], rfl⟩
        rw [h] at hm
        simpa [P, aff] using hm
      have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      have h3 := hx (-1)
      have h4 := hx (-2)
      have hb2 : b ^ 2 = 0 := by
        linear_combination (-1 / 24 : ℝ) * (h4 - 4 * h3 + 6 * h0 - 4 * h1 + h2)
      have hb : b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hb2
      subst hb
      have hf : f = e ^ 2 := by linear_combination h0
      have hd : d = a ^ 2 := by linear_combination (1 / 2 : ℝ) * (h1 + h3 - 2 * h0)
      have hc : c = 2 * a * e := by linear_combination (1 / 2 : ℝ) * (h1 - h3)
      subst hf hd hc
      refine ⟨a, e, ?_, ?_⟩
      · intro ha; apply hdet; rw [ha]; ring
      · funext p
        simp only [aff, tau]
        ext <;> ring
    · rintro ⟨s, t, hs, heq⟩
      rw [heq]
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        simp only [P, Set.mem_ofPred_eq, tau] at hp ⊢
        rw [hp]; ring
      · intro hq
        simp only [P, Set.mem_ofPred_eq] at hq
        refine ⟨((q.1 - t) / s, ((q.1 - t) / s) ^ 2), by simp [P], ?_⟩
        simp only [tau]
        ext
        · field_simp; ring
        · rw [hq]; field_simp; ring
  · intro s t s' t'
    funext p
    simp only [Function.comp, tau]
    ext <;> ring
