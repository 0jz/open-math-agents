import OMAStatements.S_mo_426750
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426750.main) := by
  classical
  intro h
  obtain ⟨δ, hδ, H⟩ := h 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let K : OMA.S_mo_426750.Complex 1 (Fin (N + 1) × Fin (1 + 1)) (Fin (N + 1)) :=
    { vertices := fun s => ⟨fun i => (s, i), fun i j hij => (Prod.mk.inj hij).2⟩
      distinct := by
        intro s t hst
        have hst' : Set.range (fun i : Fin (1 + 1) => ((s, i) : Fin (N + 1) × Fin (1 + 1))) =
            Set.range (fun i : Fin (1 + 1) => ((t, i) : Fin (N + 1) × Fin (1 + 1))) := hst
        have h1 : ((s, 0) : Fin (N + 1) × Fin (1 + 1)) ∈
            Set.range (fun i : Fin (1 + 1) => ((t, i) : Fin (N + 1) × Fin (1 + 1))) := by
          rw [← hst']
          exact ⟨0, rfl⟩
        obtain ⟨i, hi⟩ := h1
        exact (Prod.mk.inj hi).1.symm }
  have hE : K.IsWeightedExpander 0 0 := by
    intro f hf
    simp
  have hO := H (Fin (N + 1) × Fin (1 + 1)) (Fin (N + 1)) K 0 0 hE (by simp)
  have key : ∀ (x : K.Realization) (s : Fin (N + 1)), K.InFace s x.val →
      ∑ v, x.val v * (((v.1 : Fin (N + 1)) : ℕ) : ℝ) = ((s : ℕ) : ℝ) := by
    intro x s hx
    have h1 : ∀ v : Fin (N + 1) × Fin (1 + 1),
        x.val v * (((v.1 : Fin (N + 1)) : ℕ) : ℝ) = x.val v * ((s : ℕ) : ℝ) := by
      intro v
      by_cases hv : v.1 = s
      · rw [hv]
      · have h0 : x.val v = 0 :=
          hx v (by rintro ⟨i, hi⟩; exact hv (congrArg Prod.fst hi).symm)
        rw [h0]
        simp
    rw [Finset.sum_congr rfl (fun v _ => h1 v), ← Finset.sum_mul, x.property.2.1, one_mul]
  let f : C(K.Realization, Fin 1 → ℝ) :=
    ⟨fun x _ => ∑ v, x.val v * (((v.1 : Fin (N + 1)) : ℕ) : ℝ), by
      refine continuous_pi fun _ => continuous_finsetSum _ fun v _ => ?_
      exact ((continuous_apply v).comp continuous_subtype_val).mul continuous_const⟩
  obtain ⟨y, hy⟩ := hO f
  have h2 : δ * ((Fintype.card (Fin (N + 1)) : ℕ) : ℝ) ≤ 1 := by
    refine hy.trans (Nat.cast_le_one.mpr (Finset.card_le_one.mpr fun a ha b hb => ?_))
    rw [Finset.mem_filter] at ha hb
    obtain ⟨xa, hxa, hfa⟩ := ha.2
    obtain ⟨xb, hxb, hfb⟩ := hb.2
    have e1 := key xa a hxa
    have e2 := key xb b hxb
    have e3 : (f xa) 0 = (f xb) 0 := by rw [hfa, hfb]
    have e4 : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
      rw [← e1, ← e2]
      exact e3
    exact Fin.ext (Nat.cast_injective e4)
  have h3 : ((Fintype.card (Fin (N + 1)) : ℕ) : ℝ) = (N : ℝ) + 1 := by simp
  rw [h3] at h2
  rw [div_lt_iff₀ hδ] at hN
  nlinarith
