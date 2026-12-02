import OMAStatements.S_mo_459060

/-!
# mo-459060: Max-cut from Laplacian

Resolves both questions of MathOverflow 459060 (`OMA.S_mo_459060.main`):

1. **`Question1` (`eigenvalueBound w ≠ sdpBound w`):**
   On the unweighted 3-vertex path `P₃` (`0 — 1 — 2`), the Laplacian quadratic form is
   `(x₀ - x₁)² + (x₁ - x₂)² ≤ 3 (x₀² + x₁² + x₂²)` with equality at `(1, -2, 1)`, so
   `eigenvalueBound w = 9`. Meanwhile, for any PSD `X` with unit diagonal, evaluating
   `uᵀ X u ≥ 0` at `(1, 1, 0)` and `(0, 1, 1)` gives `X₀₁ + X₁₀ + X₁₂ + X₂₁ ≥ -4`, so
   `sdpBound w ≤ 4 - (-4) = 8 < 9`.

2. **`¬ Question2` (no constant approximation ratio from dominant eigenvector sign-rounding):**
   On `2k + 1` vertices (`k ≥ 1`), attach `2k` leaves to hub `0` with edge weight `1` and
   pair the leaves into `k` matching edges of weight `k`. The vector `v = (2k, -1, …, -1)`
   has no zero entries and is an eigenvector for the exact largest eigenvalue `2k + 1`,
   giving `cutValue w (signRound v) = 8k` (none of the matching edges are cut), whereas
   alternating `±1` on each matched pair cuts every matching edge and achieves
   `cutValue w y ≥ 4k²`. Choosing `k > 2 / α` refutes any constant ratio `α > 0`.
-/

open Matrix
open scoped BigOperators
open OMA.S_mo_459060

namespace OMA.P_mo_459060

/-! ### Part 1: Question 1 via the 3-vertex path `P₃` -/

private def wP3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, 0, 1; 0, 1, 0]

private lemma wP3_isWeightedGraph : IsWeightedGraph wP3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [wP3]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [wP3]
  · intro i
    fin_cases i <;> norm_num [wP3]

private lemma wP3_quad (x : Fin 3 → ℝ) :
    x ⬝ᵥ (laplacian wP3 *ᵥ x) = (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 := by
  simp [dotProduct, laplacian, Matrix.mulVec, Fin.sum_univ_three, wP3]
  ring

private lemma wP3_rayleigh_le (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    (x ⬝ᵥ (laplacian wP3 *ᵥ x)) / (x ⬝ᵥ x) ≤ 3 := by
  have hpos : 0 < x ⬝ᵥ x := by
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      apply hx
      funext i
      fin_cases i <;> tauto
    have hdot : x ⬝ᵥ x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    rw [hdot]
    rcases hne with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 2)]
    · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 2)]
    · nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_pos_of_ne_zero h2]
  rw [div_le_iff₀ hpos, wP3_quad]
  have hdot : x ⬝ᵥ x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hdot]
  nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 0 - x 2)]

private lemma wP3_eigenvalueBound_ge : 9 ≤ eigenvalueBound wP3 := by
  unfold eigenvalueBound
  have hbdd : BddAbove ((fun x : Fin 3 → ℝ => (x ⬝ᵥ (laplacian wP3 *ᵥ x)) / (x ⬝ᵥ x)) ''
      {x | x ≠ 0}) := by
    refine ⟨3, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact wP3_rayleigh_le x hx
  have hmem : (3 : ℝ) ∈ (fun x : Fin 3 → ℝ => (x ⬝ᵥ (laplacian wP3 *ᵥ x)) / (x ⬝ᵥ x)) ''
      {x | x ≠ 0} := by
    refine ⟨![1, -2, 1], ?_, ?_⟩
    · intro h
      have h0 : (![1, -2, 1] : Fin 3 → ℝ) 0 = 0 := congrFun h 0
      norm_num at h0
    · dsimp only
      rw [wP3_quad]
      simp [dotProduct, Fin.sum_univ_three]
      norm_num
  have h3 : (3 : ℝ) ≤ sSup ((fun x : Fin 3 → ℝ => (x ⬝ᵥ (laplacian wP3 *ᵥ x)) / (x ⬝ᵥ x)) ''
      {x | x ≠ 0}) := le_csSup hbdd hmem
  norm_num
  linarith

private lemma wP3_sdp_lower (X : Matrix (Fin 3) (Fin 3) ℝ) (hdiag : ∀ i, X i i = 1)
    (hpsd : X.PosSemidef) : -4 ≤ ∑ i, ∑ j, wP3 i j * X i j := by
  have h1 : 0 ≤ star (![1, 1, 0] : Fin 3 → ℝ) ⬝ᵥ (X *ᵥ (![1, 1, 0] : Fin 3 → ℝ)) :=
    hpsd.dotProduct_mulVec_nonneg ![1, 1, 0]
  have h2 : 0 ≤ star (![0, 1, 1] : Fin 3 → ℝ) ⬝ᵥ (X *ᵥ (![0, 1, 1] : Fin 3 → ℝ)) :=
    hpsd.dotProduct_mulVec_nonneg ![0, 1, 1]
  simp only [Pi.star_apply, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, hdiag] at h1 h2
  have hv1 : (![1, 1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have hv2 : (![0, 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  rw [hv1] at h1
  rw [hv2] at h2
  have hsum : ∑ i, ∑ j, wP3 i j * X i j = X 0 1 + X 1 0 + X 1 2 + X 2 1 := by
    simp [Fin.sum_univ_three, wP3]
    ring
  rw [hsum]
  linarith

private lemma wP3_sdpBound_le : sdpBound wP3 ≤ 8 := by
  unfold sdpBound
  have hW : ∑ i, ∑ j, wP3 i j = 4 := by
    simp [Fin.sum_univ_three, wP3]
    norm_num
  rw [hW]
  have hne : ((fun X : Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ∑ j, wP3 i j * X i j) ''
      {X | (∀ i, X i i = 1) ∧ X.PosSemidef}).Nonempty :=
    ⟨_, ⟨1, ⟨fun i => by simp, Matrix.PosSemidef.one⟩, rfl⟩⟩
  have hle : (-4 : ℝ) ≤ sInf ((fun X : Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ∑ j, wP3 i j * X i j) ''
      {X | (∀ i, X i i = 1) ∧ X.PosSemidef}) := by
    apply le_csInf hne
    rintro _ ⟨X, ⟨hdiag, hpsd⟩, rfl⟩
    exact wP3_sdp_lower X hdiag hpsd
  linarith

private lemma prove_question1 : Question1 :=
  ⟨3, wP3, wP3_isWeightedGraph, by linarith [wP3_eigenvalueBound_ge, wP3_sdpBound_le]⟩

/-! ### Part 2: `¬ Question2` via star `K_{1, 2k}` plus weight-`k` leaf matching -/

private def partner (k : ℕ) (i : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  if _h0 : i.val = 0 then 0
  else if _hodd : i.val % 2 = 1 then ⟨i.val + 1, by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

private lemma partner_val {k : ℕ} {i : Fin (2 * k + 1)} (hi : i.val ≠ 0) :
    (partner k i).val = if i.val % 2 = 1 then i.val + 1 else i.val - 1 := by
  unfold partner
  rw [dif_neg hi]
  split_ifs <;> rfl

private lemma partner_ne_zero {k : ℕ} {i : Fin (2 * k + 1)} (hi : i.val ≠ 0) :
    (partner k i).val ≠ 0 := by
  rw [partner_val hi]
  split_ifs <;> omega

private lemma partner_ne_self {k : ℕ} {i : Fin (2 * k + 1)} (hi : i.val ≠ 0) :
    partner k i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [partner_val hi] at hv
  split_ifs at hv <;> omega

private lemma partner_invol {k : ℕ} {i : Fin (2 * k + 1)} (hi : i.val ≠ 0) :
    partner k (partner k i) = i := by
  apply Fin.ext
  rw [partner_val (partner_ne_zero hi), partner_val hi]
  split_ifs <;> omega

private lemma partner_symm {k : ℕ} {i j : Fin (2 * k + 1)} :
    (i.val ≠ 0 ∧ j = partner k i) ↔ (j.val ≠ 0 ∧ i = partner k j) := by
  constructor
  · rintro ⟨hi, rfl⟩
    exact ⟨partner_ne_zero hi, (partner_invol hi).symm⟩
  · rintro ⟨hj, rfl⟩
    exact ⟨partner_ne_zero hj, (partner_invol hj).symm⟩

private lemma partner_parity {k : ℕ} {i : Fin (2 * k + 1)} (hi : i.val ≠ 0) :
    (partner k i).val % 2 = 1 ↔ i.val % 2 ≠ 1 := by
  rw [partner_val hi]
  split_ifs <;> omega

private def wG (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  Matrix.of fun i j =>
    if (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0) then 1
    else if i.val ≠ 0 ∧ j = partner k i then (k : ℝ)
    else 0

private lemma wG_isWeightedGraph (k : ℕ) : IsWeightedGraph (wG k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [wG, Matrix.of_apply]
    have h1 : ((i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0)) ↔
        ((j.val = 0 ∧ i.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≠ 0)) := or_comm
    have h2 : (i.val ≠ 0 ∧ j = partner k i) ↔ (j.val ≠ 0 ∧ i = partner k j) := partner_symm
    simp only [h1, h2]
  · intro i j
    simp only [wG, Matrix.of_apply]
    split_ifs <;> positivity
  · intro i
    simp only [wG, Matrix.of_apply]
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp [h0, (partner_ne_self h0).symm]

private lemma wG_row_zero (k : ℕ) (j : Fin (2 * k + 1)) :
    wG k 0 j = if j = 0 then 0 else 1 := by
  simp only [wG, Matrix.of_apply, Fin.val_zero]
  by_cases hj : j = 0
  · subst hj; simp
  · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext (by simpa using h))
    simp [hj, hjv]

private lemma wG_row_nonzero {k : ℕ} {i : Fin (2 * k + 1)} (hi : i.val ≠ 0)
    (j : Fin (2 * k + 1)) :
    wG k i j = (if j = 0 then (1 : ℝ) else 0) +
      (if j = partner k i then (k : ℝ) else 0) := by
  simp only [wG, Matrix.of_apply]
  have hp0 : partner k i ≠ 0 := fun h => partner_ne_zero hi (by simpa using congrArg Fin.val h)
  by_cases hj0 : j = 0
  · subst hj0
    simp [hi, hp0.symm]
  · have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext (by simpa using h))
    by_cases hjp : j = partner k i
    · subst hjp
      simp [hi, hj0, hjv]
    · simp [hi, hj0, hjv, hjp]

private lemma wG_deg_zero (k : ℕ) :
    ∑ j : Fin (2 * k + 1), wG k 0 j = (2 * k : ℝ) := by
  have h : ∑ j : Fin (2 * k + 1), wG k 0 j =
      ∑ j : Fin (2 * k + 1), (if j = 0 then (0 : ℝ) else 1) :=
    Finset.sum_congr rfl (fun j _ => wG_row_zero k j)
  rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 * k + 1)))]
  simp only [↓reduceIte, zero_add]
  have h2 : ∑ x ∈ Finset.univ.erase (0 : Fin (2 * k + 1)),
      (if x = 0 then (0 : ℝ) else 1) =
      ∑ _x ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), (1 : ℝ) :=
    Finset.sum_congr rfl (fun x hx => if_neg (Finset.ne_of_mem_erase hx))
  rw [h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  simp only [nsmul_eq_mul, mul_one, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]

private lemma wG_deg_nonzero {k : ℕ} {i : Fin (2 * k + 1)} (hi : i.val ≠ 0) :
    ∑ j : Fin (2 * k + 1), wG k i j = 1 + (k : ℝ) := by
  have h : ∑ j : Fin (2 * k + 1), wG k i j =
      ∑ j : Fin (2 * k + 1), ((if j = 0 then (1 : ℝ) else 0) +
        (if j = partner k i then (k : ℝ) else 0)) :=
    Finset.sum_congr rfl (fun j _ => wG_row_nonzero hi j)
  rw [h, Finset.sum_add_distrib]
  simp

private lemma wG_laplacian_zero (k : ℕ) (u : Fin (2 * k + 1) → ℝ) :
    (laplacian (wG k) *ᵥ u) 0 =
      (2 * k : ℝ) * u 0 -
        ∑ j ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), u j := by
  unfold laplacian
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, wG_deg_zero]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 * k + 1)))]
  rw [wG_row_zero]
  simp only [↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [wG_row_zero, if_neg (Finset.ne_of_mem_erase hj), one_mul]

private lemma wG_laplacian_nonzero {k : ℕ} {i : Fin (2 * k + 1)} (hi : i.val ≠ 0)
    (u : Fin (2 * k + 1) → ℝ) :
    (laplacian (wG k) *ᵥ u) i =
      (1 + (k : ℝ)) * u i - u 0 - (k : ℝ) * u (partner k i) := by
  unfold laplacian
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, wG_deg_nonzero hi]
  have hmv : (wG k *ᵥ u) i = u 0 + (k : ℝ) * u (partner k i) := by
    simp only [Matrix.mulVec, dotProduct]
    have h1 : ∑ j : Fin (2 * k + 1), wG k i j * u j =
        ∑ j : Fin (2 * k + 1), ((if j = 0 then u j else 0) +
          (if j = partner k i then (k : ℝ) * u j else 0)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [wG_row_nonzero hi j]
      split_ifs <;> ring
    rw [h1, Finset.sum_add_distrib]
    simp
  rw [hmv]
  ring

private def vG (k : ℕ) : Fin (2 * k + 1) → ℝ :=
  fun i => if i.val = 0 then (2 * k : ℝ) else -1

private lemma vG_ne_zero_entry {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) : vG k i ≠ 0 := by
  unfold vG
  split_ifs
  · positivity
  · norm_num

private lemma vG_isDominant {k : ℕ} (hk : 1 ≤ k) :
    IsDominantEigenvector (wG k) (vG k) := by
  refine ⟨fun h => vG_ne_zero_entry hk 0 (congrFun h 0),
    (2 * k + 1 : ℝ), ?_, ?_⟩
  · funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext (by simpa using hi)
      rw [hi0, wG_laplacian_zero]
      have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), vG k j =
          -(2 * k : ℝ) := by
        have h1 : ∑ j ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), vG k j =
            ∑ _j ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), (-1 : ℝ) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjv : j.val ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext (by simpa using h))
          simp [vG, hjv]
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        simp only [nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hsum]
      simp [vG]
      ring
    · rw [wG_laplacian_nonzero hi]
      have hp0 : (partner k i).val ≠ 0 := partner_ne_zero hi
      simp [vG, hi, hp0]
      ring
  · intro ν u hu heig
    by_contra hlt
    have hgt : (2 * k + 1 : ℝ) < ν := lt_of_not_ge hlt
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hpair : ∀ i : Fin (2 * k + 1), i.val ≠ 0 → u i = u (partner k i) := by
      intro i hi
      have hp0 : (partner k i).val ≠ 0 := partner_ne_zero hi
      have e1 : (1 + (k : ℝ)) * u i - u 0 - (k : ℝ) * u (partner k i) = ν * u i := by
        have := congrFun heig i
        simpa [wG_laplacian_nonzero hi] using this
      have e2 : (1 + (k : ℝ)) * u (partner k i) - u 0 - (k : ℝ) * u i =
          ν * u (partner k i) := by
        have := congrFun heig (partner k i)
        rw [wG_laplacian_nonzero hp0, partner_invol hi] at this
        simpa using this
      have hdiff : (1 + 2 * (k : ℝ) - ν) * (u i - u (partner k i)) = 0 := by linarith
      have hne : 1 + 2 * (k : ℝ) - ν ≠ 0 := by linarith
      have hsub : u i - u (partner k i) = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
      linarith
    have hleaf : ∀ i : Fin (2 * k + 1), i.val ≠ 0 → (1 - ν) * u i = u 0 := by
      intro i hi
      have e1 : (1 + (k : ℝ)) * u i - u 0 - (k : ℝ) * u (partner k i) = ν * u i := by
        have := congrFun heig i
        simpa [wG_laplacian_nonzero hi] using this
      rw [← hpair i hi] at e1
      linarith
    have hsum_leaf : (1 - ν) * ∑ j ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), u j =
        (2 * k : ℝ) * u 0 := by
      rw [Finset.mul_sum]
      have h1 : ∑ j ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), (1 - ν) * u j =
          ∑ _j ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), u 0 := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        exact hleaf j (fun h => Finset.ne_of_mem_erase hj (Fin.ext (by simpa using h)))
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      simp only [nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
    have e0 : (2 * k : ℝ) * u 0 -
        ∑ j ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), u j =
        ν * u 0 := by
      have h0 := congrFun heig 0
      rw [wG_laplacian_zero, Pi.smul_apply, smul_eq_mul] at h0
      exact h0
    have hsum_eq : ∑ j ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), u j =
        ((2 * k : ℝ) - ν) * u 0 := by linarith
    rw [hsum_eq] at hsum_leaf
    have hprod : ν * (ν - (2 * k + 1 : ℝ)) * u 0 = 0 := by linarith
    have hu0 : u 0 = 0 := by
      have hfac : ν * (ν - (2 * k + 1 : ℝ)) ≠ 0 := by nlinarith
      exact (mul_eq_zero.mp hprod).resolve_left hfac
    apply hu
    funext i
    by_cases hi : i.val = 0
    · exact (congrArg u (Fin.ext (by simpa using hi))).trans hu0
    · have hl := hleaf i hi
      rw [hu0] at hl
      have h1ν : 1 - ν ≠ 0 := by linarith
      exact (mul_eq_zero.mp hl).resolve_left h1ν

private lemma signRound_vG {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) :
    signRound (vG k) i = if i.val = 0 then 1 else -1 := by
  unfold signRound vG
  by_cases hi : i.val = 0
  · have hpos : (0 : ℝ) < (2 * k : ℝ) := by positivity
    simp [hi, hpos]
  · simp [hi]

private lemma cutValue_signRound_vG {k : ℕ} (hk : 1 ≤ k) :
    cutValue (wG k) (signRound (vG k)) = 8 * (k : ℝ) := by
  unfold cutValue
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 * k + 1)))]
  have hrow0 : ∑ j : Fin (2 * k + 1),
      wG k 0 j * (1 - signRound (vG k) 0 * signRound (vG k) j) =
      4 * (k : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 * k + 1)))]
    rw [wG_row_zero]
    simp only [↓reduceIte, zero_mul, zero_add]
    have h1 : ∑ j ∈ Finset.univ.erase (0 : Fin (2 * k + 1)),
        wG k 0 j * (1 - signRound (vG k) 0 * signRound (vG k) j) =
        ∑ _j ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), (2 : ℝ) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjv : j.val ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext (by simpa using h))
      rw [wG_row_zero, if_neg (Finset.ne_of_mem_erase hj), signRound_vG hk, signRound_vG hk]
      simp [hjv]
      ring
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    simp only [nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hrow_nz : ∀ i ∈ Finset.univ.erase (0 : Fin (2 * k + 1)),
      ∑ j : Fin (2 * k + 1), wG k i j * (1 - signRound (vG k) i * signRound (vG k) j) = 2 := by
    intro i hi
    have hiv : i.val ≠ 0 := fun h => Finset.ne_of_mem_erase hi (Fin.ext (by simpa using h))
    have h1 : ∑ j : Fin (2 * k + 1), wG k i j * (1 - signRound (vG k) i * signRound (vG k) j) =
        ∑ j : Fin (2 * k + 1),
          ((if j = 0 then (2 : ℝ) else 0) +
            (if j = partner k i then (0 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [wG_row_nonzero hiv j]
      by_cases hj0 : j = 0
      · subst hj0
        have hp0 : (0 : Fin (2 * k + 1)) ≠ partner k i :=
          fun h => partner_ne_zero hiv (by simpa using (congrArg Fin.val h).symm)
        rw [signRound_vG hk i, signRound_vG hk 0]
        simp [hiv, hp0]
        ring
      · by_cases hjp : j = partner k i
        · subst hjp
          have hpv : (partner k i).val ≠ 0 := partner_ne_zero hiv
          rw [signRound_vG hk i, signRound_vG hk (partner k i)]
          simp [hiv, hpv, hj0]
        · simp [hj0, hjp]
    rw [h1, Finset.sum_add_distrib]
    simp
  rw [hrow0, Finset.sum_congr rfl hrow_nz, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  simp only [nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
  ring

private def yG (k : ℕ) : Fin (2 * k + 1) → ℝ :=
  fun i => if i.val % 2 = 1 then 1 else -1

private lemma yG_isSignVector (k : ℕ) : IsSignVector (yG k) := by
  intro i
  unfold yG
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma cutValue_yG_ge (k : ℕ) : 4 * (k : ℝ) ^ 2 ≤ cutValue (wG k) (yG k) := by
  unfold cutValue
  have hnonneg : ∀ i j : Fin (2 * k + 1),
      0 ≤ wG k i j * (1 - yG k i * yG k j) := by
    intro i j
    have hw : 0 ≤ wG k i j := (wG_isWeightedGraph k).2.1 i j
    have hfac : 0 ≤ 1 - yG k i * yG k j := by
      rcases yG_isSignVector k i with hi | hi <;> rcases yG_isSignVector k j with hj | hj <;>
        rw [hi, hj] <;> norm_num
    exact mul_nonneg hw hfac
  have hrow_ge : ∀ i ∈ Finset.univ.erase (0 : Fin (2 * k + 1)),
      2 * (k : ℝ) ≤ ∑ j : Fin (2 * k + 1), wG k i j * (1 - yG k i * yG k j) := by
    intro i hi
    have hiv : i.val ≠ 0 := fun h => Finset.ne_of_mem_erase hi (Fin.ext (by simpa using h))
    have hle : wG k i (partner k i) * (1 - yG k i * yG k (partner k i)) ≤
        ∑ j : Fin (2 * k + 1), wG k i j * (1 - yG k i * yG k j) :=
      Finset.single_le_sum (fun j _ => hnonneg i j) (Finset.mem_univ (partner k i))
    have hw : wG k i (partner k i) = (k : ℝ) := by
      rw [wG_row_nonzero hiv (partner k i)]
      have hp0 : partner k i ≠ 0 := fun h => partner_ne_zero hiv (by simpa using congrArg Fin.val h)
      simp [hp0]
    have hy : yG k i * yG k (partner k i) = -1 := by
      unfold yG
      by_cases hp : i.val % 2 = 1
      · have hnp : ¬ (partner k i).val % 2 = 1 := by
          rw [partner_parity hiv]; exact not_not.mpr hp
        simp [hp, hnp]
      · have hpp : (partner k i).val % 2 = 1 := (partner_parity hiv).mpr hp
        simp [hp, hpp]
    rw [hw, hy] at hle
    linarith
  have hsum_le : ∑ i ∈ Finset.univ.erase (0 : Fin (2 * k + 1)),
      ∑ j : Fin (2 * k + 1), wG k i j * (1 - yG k i * yG k j) ≤
      ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1), wG k i j * (1 - yG k i * yG k j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun i _ _ => Finset.sum_nonneg (fun j _ => hnonneg i j))
  have hlower : 4 * (k : ℝ) ^ 2 ≤
      ∑ i ∈ Finset.univ.erase (0 : Fin (2 * k + 1)), (2 * (k : ℝ)) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    simp only [nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  exact hlower.trans ((Finset.sum_le_sum hrow_ge).trans hsum_le)

private lemma prove_not_question2 : ¬ Question2 := by
  rintro ⟨α, hα, hbound⟩
  obtain ⟨k0, hk0⟩ := exists_nat_gt (2 / α)
  set k := k0 + 1
  have hk1 : 1 ≤ k := by omega
  have hkr : 2 / α < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast (show k0 ≤ k by omega))
  have h2lt : 2 < α * (k : ℝ) := by
    rwa [div_lt_iff₀ hα, mul_comm] at hkr
  have h1 := hbound (2 * k + 1) (wG k) (wG_isWeightedGraph k) (vG k) (vG_isDominant hk1)
    (vG_ne_zero_entry hk1) (yG k) (yG_isSignVector k)
  rw [cutValue_signRound_vG hk1] at h1
  have h2 := cutValue_yG_ge k
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hmul : α * (4 * (k : ℝ) ^ 2) ≤ α * cutValue (wG k) (yG k) :=
    mul_le_mul_of_nonneg_left h2 hα.le
  nlinarith

end OMA.P_mo_459060

theorem OMA.solution : type_of% @OMA.S_mo_459060.main :=
  ⟨OMA.P_mo_459060.prove_question1, OMA.P_mo_459060.prove_not_question2⟩
