import OMAStatements.S_mo_198735
import Mathlib

namespace OMA.W245_198735

universe v

abbrev Fd := ULift.{v} ℚ
abbrev Rr := PowerSeries Fd.{v}
abbrev Mm := LaurentSeries Fd.{v}

noncomputable instance instOpMod : Module (Rr.{v})ᵐᵒᵖ Mm.{v} :=
  Module.compHom _ (RingEquiv.toOpposite Rr.{v}).symm.toRingHom

instance instCentral : IsCentralScalar Rr.{v} Mm.{v} := ⟨fun _ _ => rfl⟩

abbrev Aa := TrivSqZeroExt Rr.{v} Mm.{v}

instance instLocal : IsLocalRing Aa.{v} := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (R := Aa.{v}) fun a => ?_
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simpa using IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst

lemma inlX_mem : (TrivSqZeroExt.inl PowerSeries.X : Aa.{v}) ∈ IsLocalRing.maximalIdeal Aa.{v} := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_inl_iff]
  exact PowerSeries.X_prime.not_isUnit

lemma inr_mem (n : ℕ) : ∀ m : Mm.{v},
    (TrivSqZeroExt.inr m : Aa.{v}) ∈ (IsLocalRing.maximalIdeal Aa.{v}) ^ n := by
  induction n with
  | zero => intro m; simp
  | succ n ih =>
    intro m
    have hX : (algebraMap Rr.{v} Mm.{v} PowerSeries.X) ≠ 0 := by
      intro h0
      have : (PowerSeries.X : Rr.{v}) = 0 :=
        (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := Fd.{v})) (by
          rw [map_zero]; exact h0)
      exact PowerSeries.X_ne_zero this
    have : (TrivSqZeroExt.inr m : Aa.{v}) = TrivSqZeroExt.inl PowerSeries.X *
        TrivSqZeroExt.inr ((algebraMap Rr.{v} Mm.{v} PowerSeries.X)⁻¹ * m) := by
      ext
      · simp
      · simp [Algebra.smul_def, ← mul_assoc]
    rw [this, pow_succ']
    exact Ideal.mul_mem_mul inlX_mem (ih _)

lemma not_haus : ¬ IsHausdorff (R := Aa.{v}) (IsLocalRing.maximalIdeal Aa.{v}) Aa.{v} := by
  intro h
  have := h.haus' (TrivSqZeroExt.inr 1) (fun n => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact inr_mem n 1)
  have h2 := congrArg TrivSqZeroExt.snd this
  simp at h2

lemma not_noeth : ¬ IsNoetherianRing Aa.{v} := by
  intro hN
  have h := Ideal.iInf_pow_eq_bot_of_isLocalRing (R := Aa.{v}) (IsLocalRing.maximalIdeal Aa.{v})
    (IsLocalRing.maximalIdeal.isMaximal Aa.{v}).ne_top
  have hm : (TrivSqZeroExt.inr 1 : Aa.{v}) ∈ ⨅ i : ℕ, (IsLocalRing.maximalIdeal Aa.{v}) ^ i :=
    Submodule.mem_iInf _ |>.mpr fun i => inr_mem i 1
  rw [h, Ideal.mem_bot] at hm
  have h2 := congrArg TrivSqZeroExt.snd hm
  simp at h2

end OMA.W245_198735

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198735.main) := by
  intro h
  have hf := h OMA.W245_198735.Aa OMA.W245_198735.not_noeth
  apply OMA.W245_198735.not_haus
  rw [← AdicCompletion.of_injective_iff]
  exact hf.injective

