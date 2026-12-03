import OMAStatements.S_mo_181604
import Mathlib

theorem OMA.W281.aux.{u} (V : Type u) (G : SimpleGraph V) (C k : ℕ) (hC : 0 < C) (hk : 0 < k) :
    ((∃ c : V → Fin C, ∀ u v, G.Adj u v → k ≤ Nat.dist (c u).val (c v).val) ↔
      G.Colorable ((C - 1) / k + 1)) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v).val / k, ?_⟩) ?_⟩
    · have h1 : (c v).val ≤ C - 1 := by have := (c v).isLt; omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right h1)
    · intro u v huv h
      have h1 := hc u v huv
      have h2 : (c u).val / k = (c v).val / k := by simpa using h
      have h3 := Nat.div_add_mod (c u).val k
      have h4 := Nat.div_add_mod (c v).val k
      have h5 := Nat.mod_lt (c u).val hk
      have h6 := Nat.mod_lt (c v).val hk
      rw [h2] at h3
      unfold Nat.dist at h1
      generalize k * ((c v).val / k) = t at h3 h4
      omega
  · rintro ⟨d⟩
    have hb : ∀ v, (d v).val * k < C := by
      intro v
      have h1 : (d v).val ≤ (C - 1) / k := Nat.lt_succ_iff.mp (d v).isLt
      have h2 := Nat.mul_le_mul_right k h1
      have h3 := Nat.div_mul_le_self (C - 1) k
      omega
    refine ⟨fun v => ⟨(d v).val * k, hb v⟩, ?_⟩
    intro u v huv
    have hne : (d u).val ≠ (d v).val := fun h => d.valid huv (Fin.ext h)
    simp only [Nat.dist]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega

theorem OMA.solution : type_of% @OMA.S_mo_181604.main := OMA.W281.aux
