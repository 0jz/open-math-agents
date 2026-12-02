import OMAStatements.S_mo_209995
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_209995.main := by
  intro Ω _ μ _ n k A hA α h1 h2 S
  classical
  have hind : ∀ (B : Set Ω) (x : Ω), B.indicator (fun _ => (1 : ENNReal)) x
      = if x ∈ B then 1 else 0 := fun B x => Set.indicator_apply _ _ _
  have key : ∀ x, (((OMA.S_mo_209995.hits A x).card : ℕ) : ENNReal)
      = ∑ i, (A i).indicator (fun _ => (1 : ENNReal)) x := by
    intro x
    simp only [hind]
    rw [Finset.sum_boole]
    simp [OMA.S_mo_209995.hits]
  have key2 : ∀ x, ((((OMA.S_mo_209995.hits A x).card *
      ((OMA.S_mo_209995.hits A x).card - 1) : ℕ)) : ENNReal)
      = ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          (A p.1 ∩ A p.2).indicator (fun _ => (1 : ENNReal)) x := by
    intro x
    have e : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (A p.1 ∩ A p.2).indicator (fun _ => (1 : ENNReal)) x
        = ((if p ∈ (OMA.S_mo_209995.hits A x).offDiag then 1 else 0 : ℕ) : ENNReal) := by
      intro p hp
      have hp' := (Finset.mem_offDiag.1 hp).2.2
      rw [Set.indicator_apply]
      simp [OMA.S_mo_209995.hits, Finset.mem_offDiag, hp']
    rw [Finset.sum_congr rfl e, ← Nat.cast_sum, Finset.sum_boole, Nat.mul_sub_one,
      ← Finset.offDiag_card]
    congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    tauto
  have hmS : MeasurableSet S := by
    have : S = {x | ((k : ℕ) : ENNReal) ≤ ∑ i, (A i).indicator (fun _ => (1 : ENNReal)) x} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, ← key, Nat.cast_le]
    rw [this]
    exact measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ => measurable_const.indicator (hA i))
  constructor
  · calc (k : ENNReal) * μ S = ∫⁻ x, S.indicator (fun _ => (k : ENNReal)) x ∂μ := by
          rw [lintegral_indicator_const hmS]
      _ ≤ ∫⁻ x, ∑ i, (A i).indicator (fun _ => (1 : ENNReal)) x ∂μ := by
          apply lintegral_mono
          intro x
          dsimp only
          rw [← key]
          by_cases hx : x ∈ S
          · rw [Set.indicator_of_mem hx]
            exact_mod_cast hx
          · rw [Set.indicator_of_notMem hx]; exact zero_le
      _ = ∑ i, μ (A i) := by
          rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hA i)]
          congr 1; ext i
          rw [lintegral_indicator_const (hA i), one_mul]
      _ ≤ ∑ _i : Fin n, α := Finset.sum_le_sum fun i _ => h1 i
      _ = (n : ENNReal) * α := by simp
  · intro hk
    have hmi : ∀ p : Fin n × Fin n, MeasurableSet (A p.1 ∩ A p.2) :=
      fun p => (hA p.1).inter (hA p.2)
    calc ((k * (k - 1) : ℕ) : ENNReal) * μ S
          = ∫⁻ x, S.indicator (fun _ => ((k * (k - 1) : ℕ) : ENNReal)) x ∂μ := by
          rw [lintegral_indicator_const hmS]
      _ ≤ ∫⁻ x, ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            (A p.1 ∩ A p.2).indicator (fun _ => (1 : ENNReal)) x ∂μ := by
          apply lintegral_mono
          intro x
          dsimp only
          rw [← key2]
          by_cases hx : x ∈ S
          · rw [Set.indicator_of_mem hx]
            have hx' : k ≤ (OMA.S_mo_209995.hits A x).card := hx
            exact_mod_cast Nat.mul_le_mul hx' (Nat.sub_le_sub_right hx' 1)
          · rw [Set.indicator_of_notMem hx]; exact zero_le
      _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, μ (A p.1 ∩ A p.2) := by
          rw [lintegral_finsetSum _ fun p _ => measurable_const.indicator (hmi p)]
          congr 1; ext p
          rw [lintegral_indicator_const (hmi p), one_mul]
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, α ^ 2 :=
          Finset.sum_le_sum fun p hp => h2 p.1 p.2 (Finset.mem_offDiag.1 hp).2.2
      _ = ((n * (n - 1) : ℕ) : ENNReal) * α ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Finset.card_univ,
            Fintype.card_fin, Nat.mul_sub_one]
