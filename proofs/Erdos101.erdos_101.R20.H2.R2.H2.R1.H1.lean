import OMAReductions.R_Erdos101_erdos_101_R20_H2_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R20.H2.R2.H2.R1.H1`

Two-center common-neighbor pencil extraction: double-counting non-collinear
cherries `(u, v, x)` where `u, v` lie on distinct four-point lines through `x`
yields at least `9 * d_x * (d_x - 1)` cherries per apex `x`, and pigeonholing
over ordered pairs `(u, v) ∈ U.offDiag` produces a common-neighbor set `T ⊆ U`
of size at least `θ^2 * |U|`.
-/

-- Credit: @NOELOO6

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.H1 := by
  classical
  intro θ hθ
  let N0 : ℕ := max 2 (Nat.ceil (2 / θ) + 1)
  refine ⟨θ ^ 2, sq_pos_of_pos hθ, N0, ?_⟩
  intro U hU _hNC hdeg
  have hU2 : 2 ≤ U.card := le_trans (le_max_left _ _) hU
  have hU_ge_2div : 2 / θ ≤ (U.card : ℝ) := by
    have h1 : Nat.ceil (2 / θ) ≤ U.card :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hU)
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have hθU_ge2 : (2 : ℝ) ≤ θ * (U.card : ℝ) := by
    have := (div_le_iff₀ hθ).mp hU_ge_2div
    linarith
  have hfin := four_lines_finite U
  let B : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
  have hBiff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun L => hfin.mem_toFinset
  have hBdeg : ∀ p ∈ U, θ * (U.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := by
    intro p hp
    have heq : ((B.filter (fun L => p ∈ L) : Finset (AffineSubspace ℝ ℝ²)) :
        Set (AffineSubspace ℝ ℝ²)) = {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L} := by
      ext L; simp [hBiff]
    have hnc := hdeg p hp
    rw [← heq, Set.ncard_coe_finset] at hnc
    exact hnc
  let cherry : (ℝ² × ℝ²) → ℝ² → Prop := fun uv x =>
    x ≠ uv.1 ∧ x ≠ uv.2 ∧
    line[ℝ, uv.1, x] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
    line[ℝ, uv.2, x] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
    line[ℝ, uv.1, x] ≠ line[ℝ, uv.2, x]
  have hcherry_x : ∀ x ∈ U,
      9 * ((B.filter (fun L => x ∈ L)).card * ((B.filter (fun L => x ∈ L)).card - 1)) ≤
        (U.offDiag.filter (fun uv => cherry uv x)).card := by
    intro x hx
    let Bx := B.filter (fun L => x ∈ L)
    let fib : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
      fun LL => ((U.filter (fun u => u ∈ LL.1)).erase x) ×ˢ ((U.filter (fun v => v ∈ LL.2)).erase x)
    have hsub : Bx.offDiag.biUnion fib ⊆ U.offDiag.filter (fun uv => cherry uv x) := by
      intro uv huv
      obtain ⟨⟨L₁, L₂⟩, hLL, huv_mem⟩ := Finset.mem_biUnion.mp huv
      obtain ⟨hL₁x, hL₂x, hLne⟩ := Finset.mem_offDiag.mp hLL
      obtain ⟨hL₁B, hxL₁⟩ := Finset.mem_filter.mp hL₁x
      obtain ⟨hL₂B, hxL₂⟩ := Finset.mem_filter.mp hL₂x
      obtain ⟨hu_er, hv_er⟩ := Finset.mem_product.mp huv_mem
      obtain ⟨hux, huF⟩ := Finset.mem_erase.mp hu_er
      obtain ⟨hvx, hvF⟩ := Finset.mem_erase.mp hv_er
      obtain ⟨huU, huL₁⟩ := Finset.mem_filter.mp huF
      obtain ⟨hvU, hvL₂⟩ := Finset.mem_filter.mp hvF
      have hL₁_4 := (hBiff L₁).mp hL₁B
      have hL₂_4 := (hBiff L₂).mp hL₂B
      have hline1 : line[ℝ, uv.1, x] = L₁ := line_through hL₁_4 huL₁ hxL₁ hux
      have hline2 : line[ℝ, uv.2, x] = L₂ := line_through hL₂_4 hvL₂ hxL₂ hvx
      have huv_ne : uv.1 ≠ uv.2 := by
        intro heq
        rw [heq] at hline1
        exact hLne (hline1.symm.trans hline2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨huU, hvU, huv_ne⟩, ?_⟩
      exact ⟨hux.symm, hvx.symm, hline1 ▸ hL₁_4, hline2 ▸ hL₂_4, by rw [hline1, hline2]; exact hLne⟩
    have hdisj : Set.PairwiseDisjoint (Bx.offDiag : Set (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²))
        fib := by
      intro LL₁ h1 LL₂ h2 hne
      refine Finset.disjoint_left.mpr fun uv huv1 huv2 => ?_
      obtain ⟨h1a, h1b, _⟩ := Finset.mem_offDiag.mp h1
      obtain ⟨h2a, h2b, _⟩ := Finset.mem_offDiag.mp h2
      obtain ⟨hu1, hv1⟩ := Finset.mem_product.mp huv1
      obtain ⟨hu2, hv2⟩ := Finset.mem_product.mp huv2
      have hux : uv.1 ≠ x := (Finset.mem_erase.mp hu1).1
      have hvx : uv.2 ≠ x := (Finset.mem_erase.mp hv1).1
      have e1a := line_through ((hBiff LL₁.1).mp (Finset.mem_filter.mp h1a).1)
        (Finset.mem_filter.mp (Finset.mem_erase.mp hu1).2).2 (Finset.mem_filter.mp h1a).2 hux
      have e2a := line_through ((hBiff LL₂.1).mp (Finset.mem_filter.mp h2a).1)
        (Finset.mem_filter.mp (Finset.mem_erase.mp hu2).2).2 (Finset.mem_filter.mp h2a).2 hux
      have e1b := line_through ((hBiff LL₁.2).mp (Finset.mem_filter.mp h1b).1)
        (Finset.mem_filter.mp (Finset.mem_erase.mp hv1).2).2 (Finset.mem_filter.mp h1b).2 hvx
      have e2b := line_through ((hBiff LL₂.2).mp (Finset.mem_filter.mp h2b).1)
        (Finset.mem_filter.mp (Finset.mem_erase.mp hv2).2).2 (Finset.mem_filter.mp h2b).2 hvx
      exact hne (Prod.ext (e1a.symm.trans e2a) (e1b.symm.trans e2b))
    have hfib_card : ∀ LL ∈ Bx.offDiag, (fib LL).card = 9 := by
      intro LL hLL
      obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hLL
      have hL1 := Finset.mem_filter.mp h1
      have hL2 := Finset.mem_filter.mp h2
      dsimp only [fib]
      rw [Finset.card_product,
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx, hL1.2⟩),
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx, hL2.2⟩),
          four_points ((hBiff LL.1).mp hL1.1),
          four_points ((hBiff LL.2).mp hL2.1)]
    have hcard_off : Bx.offDiag.card = Bx.card * (Bx.card - 1) := by
      rw [Finset.offDiag_card]
      cases Bx.card with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_succ, Nat.add_sub_cancel]
    calc
      9 * (Bx.card * (Bx.card - 1)) = ∑ LL ∈ Bx.offDiag, (fib LL).card := by
        rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm, hcard_off]
      _ = (Bx.offDiag.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (U.offDiag.filter (fun uv => cherry uv x)).card := Finset.card_le_card hsub
  have hsum_swap :
      ∑ x ∈ U, (U.offDiag.filter (fun uv => cherry uv x)).card =
        ∑ uv ∈ U.offDiag, (U.filter (fun x => cherry uv x)).card := by
    calc
      ∑ x ∈ U, (U.offDiag.filter (fun uv => cherry uv x)).card
          = ∑ x ∈ U, ∑ uv ∈ U.offDiag, if cherry uv x then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ uv ∈ U.offDiag, ∑ x ∈ U, if cherry uv x then 1 else 0 := Finset.sum_comm
      _ = ∑ uv ∈ U.offDiag, (U.filter (fun x => cherry uv x)).card :=
            Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
  have hsum_lower : θ ^ 2 * (U.card : ℝ) ^ 3 ≤
      ∑ uv ∈ U.offDiag, ((U.filter (fun x => cherry uv x)).card : ℝ) := by
    have hswapR :
        ∑ x ∈ U, ((U.offDiag.filter (fun uv => cherry uv x)).card : ℝ) =
          ∑ uv ∈ U.offDiag, ((U.filter (fun x => cherry uv x)).card : ℝ) := by
      exact_mod_cast hsum_swap
    rw [← hswapR]
    have hterm : ∀ x ∈ U, θ ^ 2 * (U.card : ℝ) ^ 2 ≤
        ((U.offDiag.filter (fun uv => cherry uv x)).card : ℝ) := by
      intro x hx
      have hd_ge : θ * (U.card : ℝ) ≤ ((B.filter (fun L => x ∈ L)).card : ℝ) := hBdeg x hx
      have hd_ge2 : (2 : ℝ) ≤ ((B.filter (fun L => x ∈ L)).card : ℝ) := le_trans hθU_ge2 hd_ge
      have hd_nat : 2 ≤ (B.filter (fun L => x ∈ L)).card := by exact_mod_cast hd_ge2
      have hcast :
          (9 : ℝ) * (((B.filter (fun L => x ∈ L)).card : ℝ) *
            (((B.filter (fun L => x ∈ L)).card : ℝ) - 1)) ≤
            ((U.offDiag.filter (fun uv => cherry uv x)).card : ℝ) := by
        have hnat := hcherry_x x hx
        have hsub : (((B.filter (fun L => x ∈ L)).card - 1 : ℕ) : ℝ) =
            ((B.filter (fun L => x ∈ L)).card : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ (B.filter (fun L => x ∈ L)).card by omega)
        rw [← hsub]
        exact_mod_cast hnat
      nlinarith
    calc
      θ ^ 2 * (U.card : ℝ) ^ 3 = ∑ _x ∈ U, (θ ^ 2 * (U.card : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ U, ((U.offDiag.filter (fun uv => cherry uv x)).card : ℝ) :=
        Finset.sum_le_sum hterm
  have hoff_ne : U.offDiag.Nonempty := by
    rw [← Finset.card_pos, Finset.offDiag_card]
    have hmul : U.card < U.card * U.card := by nlinarith
    omega
  obtain ⟨uv, huv, hmax⟩ :=
    Finset.exists_max_image U.offDiag (fun uv => (U.filter (fun x => cherry uv x)).card) hoff_ne
  obtain ⟨huU, hvU, huv_ne⟩ := Finset.mem_offDiag.mp huv
  let T : Finset ℝ² := U.filter (fun x => cherry uv x)
  have hoff_le : (U.offDiag.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
    have hnat : U.offDiag.card ≤ U.card ^ 2 := by
      rw [Finset.offDiag_card, sq]
      exact Nat.sub_le _ _
    exact_mod_cast hnat
  have hsum_le :
      ∑ pq ∈ U.offDiag, ((U.filter (fun x => cherry pq x)).card : ℝ) ≤
        (U.card : ℝ) ^ 2 * (T.card : ℝ) := by
    calc
      ∑ pq ∈ U.offDiag, ((U.filter (fun x => cherry pq x)).card : ℝ)
          ≤ ∑ _pq ∈ U.offDiag, (T.card : ℝ) :=
            Finset.sum_le_sum fun pq hpq => Nat.cast_le.mpr (hmax pq hpq)
      _ = (U.offDiag.card : ℝ) * (T.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U.card : ℝ) ^ 2 * (T.card : ℝ) := mul_le_mul_of_nonneg_right hoff_le (Nat.cast_nonneg _)
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
  have hT_ge : θ ^ 2 * (U.card : ℝ) ≤ (T.card : ℝ) := by
    have hU2_pos : (0 : ℝ) < (U.card : ℝ) ^ 2 := sq_pos_of_pos hU_pos
    nlinarith
  refine ⟨uv.1, huU, uv.2, hvU, huv_ne, T, Finset.filter_subset _ _, hT_ge, ?_⟩
  intro x hx
  exact (Finset.mem_filter.mp hx).2
