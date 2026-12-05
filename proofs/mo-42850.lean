import OMAStatements.S_mo_42850
import Mathlib

open OMA.S_mo_42850

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42850.main) := by
  intro h
  obtain ⟨v, hv⟩ : ∃ v : Plane, v ≠ 0 :=
    ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by
      rw [Ne, EuclideanSpace.single_eq_zero_iff]
      exact one_ne_zero⟩
  have hfin : ∀ i : Fin 2, i ≠ 0 → i ≠ Fin.last 1 → False := by decide
  have h1 := h 1 Nat.one_pos (fun _ => 0) (fun _ => v)
    (fun i hi0 hi1 => (hfin i hi0 hi1).elim)
  have hcrit : ∃ p t, critical (n := 1) (fun _ => (0 : Plane)) (fun _ => v) p t := by
    refine ⟨fun _ => 0, 0, ?_, ?_, ?_⟩
    · intro i
      exact ⟨0, Set.mem_Icc.2 ⟨le_refl 0, zero_le_one⟩, by simp⟩
    · intro i
      simp [edgeLength]
    · intro other hb i
      exact le_antisymm (hb.2 i) dist_nonneg
  obtain ⟨q, hq, huniq⟩ := h1.2 hcrit
  have hm0 : minimax (n := 1) (fun _ => (0 : Plane)) (fun _ => v) ((fun _ => 0), 0) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      exact ⟨0, Set.mem_Icc.2 ⟨le_refl 0, zero_le_one⟩, by simp⟩
    · intro i
      simp [edgeLength]
    · intro p t hb
      exact le_trans dist_nonneg (hb.2 0)
  have hm1 : minimax (n := 1) (fun _ => (0 : Plane)) (fun _ => v) ((fun _ => v), 0) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      exact ⟨1, Set.mem_Icc.2 ⟨zero_le_one, le_refl 1⟩, by simp⟩
    · intro i
      simp [edgeLength]
    · intro p t hb
      exact le_trans dist_nonneg (hb.2 0)
  have e0 := huniq _ hm0
  have e1 := huniq _ hm1
  have e2 : (((fun _ => 0), 0) : (Fin (1 + 1) → Plane) × ℝ) = ((fun _ => v), 0) :=
    e0.trans e1.symm
  have e3 := congrArg (fun q : (Fin (1 + 1) → Plane) × ℝ => q.1 0) e2
  exact hv e3.symm
