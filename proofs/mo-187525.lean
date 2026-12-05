import OMAStatements.S_mo_187525
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187525.main := by
  intro h
  obtain ⟨c, d, hc, hd, hm⟩ := h 1 one_pos
  have h1 := hm 1 one_pos
  dsimp only [OMA.S_mo_187525.HasUniversalHost] at h1
  obtain ⟨A, k, hk, ⟨rows, cols, color, hne, hex, hcol⟩, hB⟩ := h1
  have hk1 : k = 1 := by
    have h2 : ((1 : ℕ) : ℝ) ^ d = 1 := by rw [Nat.cast_one, Real.one_rpow]
    have h3 : (k : ℝ) = 1 := hk.trans h2
    exact_mod_cast h3
  subst hk1
  have hA : ∀ i j, A i j = color 0 := by
    intro i j
    obtain ⟨r, ⟨hi, hj⟩, -⟩ := hex i j
    have hr : r = 0 := Subsingleton.elim _ _
    subst hr
    exact hcol 0 i j hi hj
  have hp : ∀ b : Bool, OMA.S_mo_187525.HasMonochromaticPartition
      (fun _ _ => b : Matrix (Fin 1) (Fin 1) Bool) 1 := by
    intro b
    refine ⟨fun _ => Finset.univ, fun _ => Finset.univ, fun _ => b, ?_, ?_, ?_⟩
    · intro r; exact ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩
    · intro i j
      exact ⟨0, ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun r _ => Subsingleton.elim _ _⟩
    · intro r i j _ _; rfl
  obtain ⟨r1, c1, -, -, e1⟩ := hB _ (hp true)
  obtain ⟨r2, c2, -, -, e2⟩ := hB _ (hp false)
  have t1 : A (r1 0) (c1 0) = true := e1 0 0
  have t2 : A (r2 0) (c2 0) = false := e2 0 0
  rw [hA] at t1 t2
  have t3 : true = false := t1.symm.trans t2
  exact absurd t3 (by decide)
