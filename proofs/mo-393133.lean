import OMAStatements.S_mo_393133
import Mathlib

namespace OMA.W257

open Metric

theorem half.{u} (X : Type u) [MetricSpace X] [CompactSpace X] (α : ℝ) (hα : 0 < α)
    (A B : Set X) (hA : IsClosed A) (hAn : A.Nonempty) (hBn : B.Nonempty) :
    (⨆ b : B, ⨅ a : A, dist (a : X) (b : X) ^ α) = ⨆ b : B, infDist (b : X) A ^ α := by
  haveI : Nonempty A := hAn.to_subtype
  congr 1
  funext b
  obtain ⟨a0, ha0, hd⟩ := hA.isCompact.exists_infDist_eq_dist hAn (b : X)
  apply le_antisymm
  · have hbdd : BddBelow (Set.range fun a : A => dist (a : X) (b : X) ^ α) :=
      ⟨0, by rintro _ ⟨a, rfl⟩; exact Real.rpow_nonneg dist_nonneg _⟩
    refine (ciInf_le hbdd ⟨a0, ha0⟩).trans ?_
    rw [hd, dist_comm]
  · refine le_ciInf fun a => ?_
    refine Real.rpow_le_rpow infDist_nonneg ?_ hα.le
    rw [dist_comm]
    exact infDist_le_dist_of_mem a.2

theorem bdd.{u} (X : Type u) [MetricSpace X] [CompactSpace X] (α : ℝ) (hα : 0 < α)
    (A B : Set X) (hAn : A.Nonempty) (hBn : B.Nonempty) :
    ∀ a ∈ A, infDist a B ^ α ≤ hausdorffDist A B ^ α := by
  intro a ha
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hAn hBn
      (isCompact_univ.isBounded.subset (Set.subset_univ _))
      (isCompact_univ.isBounded.subset (Set.subset_univ _))
  exact Real.rpow_le_rpow infDist_nonneg (infDist_le_hausdorffDist_of_mem ha hfin) hα.le

theorem first.{u} (X : Type u) [MetricSpace X] [CompactSpace X] (α : ℝ) (hα : 0 < α)
    (A B : Set X) (hAn : A.Nonempty) (hBn : B.Nonempty) :
    max (⨆ b : B, infDist (b : X) A ^ α) (⨆ a : A, infDist (a : X) B ^ α)
      = hausdorffDist A B ^ α := by
  haveI : Nonempty A := hAn.to_subtype
  haveI : Nonempty B := hBn.to_subtype
  have h1 := bdd X α hα A B hAn hBn
  have h2 := bdd X α hα B A hBn hAn
  rw [hausdorffDist_comm] at h2
  have b1 : BddAbove (Set.range fun a : A => infDist (a : X) B ^ α) :=
    ⟨_, by rintro _ ⟨a, rfl⟩; exact h1 a a.2⟩
  have b2 : BddAbove (Set.range fun b : B => infDist (b : X) A ^ α) :=
    ⟨_, by rintro _ ⟨b, rfl⟩; exact h2 b b.2⟩
  set M := max (⨆ b : B, infDist (b : X) A ^ α) (⨆ a : A, infDist (a : X) B ^ α) with hM
  have hMA : ∀ a ∈ A, infDist a B ^ α ≤ M := fun a ha =>
    (le_ciSup b1 ⟨a, ha⟩).trans (le_max_right _ _)
  have hMB : ∀ b ∈ B, infDist b A ^ α ≤ M := fun b hb =>
    (le_ciSup b2 ⟨b, hb⟩).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := by
    obtain ⟨a, ha⟩ := hAn
    exact (Real.rpow_nonneg infDist_nonneg _).trans (hMA a ha)
  apply le_antisymm
  · exact max_le (ciSup_le fun b => h2 b b.2) (ciSup_le fun a => h1 a a.2)
  · have hH : hausdorffDist A B ≤ M ^ α⁻¹ := by
      apply hausdorffDist_le_of_infDist (Real.rpow_nonneg hM0 _)
      · intro a ha
        rw [← Real.rpow_rpow_inv (infDist_nonneg (x := a) (s := B)) hα.ne']
        exact Real.rpow_le_rpow (Real.rpow_nonneg infDist_nonneg _) (hMA a ha) (inv_nonneg.mpr hα.le)
      · intro b hb
        rw [← Real.rpow_rpow_inv (infDist_nonneg (x := b) (s := A)) hα.ne']
        exact Real.rpow_le_rpow (Real.rpow_nonneg infDist_nonneg _) (hMB b hb) (inv_nonneg.mpr hα.le)
    calc hausdorffDist A B ^ α ≤ (M ^ α⁻¹) ^ α :=
          Real.rpow_le_rpow hausdorffDist_nonneg hH hα.le
      _ = M := Real.rpow_inv_rpow hM0 hα.ne'

open OMA.S_mo_393133 in
theorem aux.{u} : ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (α : ℝ), 0 < α →
    ∀ A B : Set X, IsClosed A → IsClosed B → A.Nonempty → B.Nonempty →
      snowD α A B = hausdorffDist A B ^ α ∧ snowD α A B = snowflakeHausdorff α A B := by
  intro X _ _ α hα A B hA hB hAn hBn
  refine ⟨first X α hα A B hAn hBn, ?_⟩
  unfold snowD snowflakeHausdorff
  rw [half X α hα A B hA hAn hBn, half X α hα B A hB hBn hAn]

end OMA.W257

theorem OMA.solution : type_of% @OMA.S_mo_393133.main := OMA.W257.aux
