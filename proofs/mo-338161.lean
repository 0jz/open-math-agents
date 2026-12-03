import OMAStatements.S_mo_338161
import Mathlib

namespace OMA.W265

open OMA.S_mo_338161
open scoped Matrix.Norms.Frobenius

variable {𝕜 r c : Type*} [RCLike 𝕜] [Fintype r] [Fintype c]

theorem normV (A : Matrix c c 𝕜) : ‖matrixToEuclidean A‖ = ‖A‖ := by
  rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two]
  rfl

theorem err_le [DecidableEq c] (M : Matrix r c 𝕜) (S : Finset (c × r)) (X : Matrix c r 𝕜)
    (hX : X ∈ supportedMatrices S) : patternError M S ≤ ‖X * M - 1‖ := by
  unfold patternError
  simp only
  rw [Submodule.starProjection_minimal]
  have hv : matrixToEuclidean (X * M) ∈ attainableProducts M S :=
    Submodule.mem_map.2 ⟨X, hX, rfl⟩
  have hb : BddBelow (Set.range fun x : attainableProducts M S =>
      ‖matrixToEuclidean (1 : Matrix c c 𝕜) - (x : EuclideanSpace 𝕜 (c × c))‖) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
  refine (ciInf_le hb ⟨_, hv⟩).trans ?_
  change ‖matrixToEuclidean (1 : Matrix c c 𝕜) - matrixToEuclidean (X * M)‖ ≤ _
  rw [← map_sub, normV, norm_sub_rev]

theorem err_attained [DecidableEq c] (M : Matrix r c 𝕜) (S : Finset (c × r)) :
    ∃ X ∈ supportedMatrices (𝕜 := 𝕜) S, ‖X * M - 1‖ = patternError M S := by
  have hmem := Submodule.starProjection_apply_mem (attainableProducts M S)
    (matrixToEuclidean (1 : Matrix c c 𝕜))
  obtain ⟨X, hX, hXe⟩ := Submodule.mem_map.1 hmem
  refine ⟨X, hX, ?_⟩
  unfold patternError
  simp only
  rw [← hXe]
  change _ = ‖matrixToEuclidean (1 : Matrix c c 𝕜) - matrixToEuclidean (X * M)‖
  rw [← map_sub, normV, norm_sub_rev]

theorem supp_sub (S : Finset (c × r)) (X : Matrix c r 𝕜) (hX : X ∈ supportedMatrices S) :
    matrixSupport X ⊆ S := by
  intro ij hij
  unfold matrixSupport at hij
  rw [Finset.mem_filter] at hij
  by_contra hn
  exact hij.2 (hX ij hn)

theorem mem_supp (X : Matrix c r 𝕜) : X ∈ supportedMatrices (matrixSupport X) := by
  intro ij hij
  by_contra hn
  apply hij
  unfold matrixSupport
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hn⟩

theorem mem_allowed (S : Finset (c × r)) (b : ℕ) : S ∈ allowedPatterns b ↔ S.card ≤ b := by
  unfold allowedPatterns
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨Finset.subset_univ _, h⟩⟩

theorem aux_le [DecidableEq c] (M : Matrix r c 𝕜) (b : ℕ) (ε : ℝ) :
    (∃ X : Matrix c r 𝕜, (matrixSupport X).card ≤ b ∧ ‖X * M - 1‖ ≤ ε) ↔ bestError M b ≤ ε := by
  refine Iff.trans ?_ (Finset.inf'_le_iff (s := allowedPatterns b)
    (H := ⟨∅, (mem_allowed _ _).2 (by simp)⟩) (f := patternError M)).symm
  constructor
  · rintro ⟨X, hc, hn⟩
    exact ⟨matrixSupport X, (mem_allowed _ _).2 hc, (err_le M _ X (mem_supp X)).trans hn⟩
  · rintro ⟨S, hS, hn⟩
    obtain ⟨X, hX, hXe⟩ := err_attained M S
    exact ⟨X, (Finset.card_le_card (supp_sub S X hX)).trans ((mem_allowed _ _).1 hS), hXe ▸ hn⟩

theorem aux_lt [DecidableEq c] (M : Matrix r c 𝕜) (b : ℕ) (ε : ℝ) :
    (∃ X : Matrix c r 𝕜, (matrixSupport X).card ≤ b ∧ ‖X * M - 1‖ < ε) ↔ bestError M b < ε := by
  refine Iff.trans ?_ (Finset.inf'_lt_iff (s := allowedPatterns b)
    (H := ⟨∅, (mem_allowed _ _).2 (by simp)⟩) (f := patternError M)).symm
  constructor
  · rintro ⟨X, hc, hn⟩
    exact ⟨matrixSupport X, (mem_allowed _ _).2 hc, (err_le M _ X (mem_supp X)).trans_lt hn⟩
  · rintro ⟨S, hS, hn⟩
    obtain ⟨X, hX, hXe⟩ := err_attained M S
    exact ⟨X, (Finset.card_le_card (supp_sub S X hX)).trans ((mem_allowed _ _).1 hS), hXe ▸ hn⟩

end OMA.W265

theorem OMA.solution : type_of% @OMA.S_mo_338161.main := by
  intro 𝕜 _ r c _ _ _ M ib ob _ ε
  exact ⟨OMA.W265.aux_le M ob ε, OMA.W265.aux_lt M ob ε⟩
