import OMAStatements.S_mo_226377
import Mathlib

open OMA.S_mo_226377

private lemma mass_nonneg {n : ℕ} (rank : Order n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (out : Order n) : ∀ A : Tree n, 0 ≤ A.mass rank p out
  | .leaf result => by
    unfold Tree.mass
    split_ifs <;> norm_num
  | .ask i j _ yes no => by
    unfold Tree.mass
    have hy := mass_nonneg rank p hp0 hp1 out yes
    have hn := mass_nonneg rank p hp0 hp1 out no
    split_ifs <;> nlinarith

private lemma sum_mass_eq_one {n : ℕ} (rank : Order n) (p : ℝ) :
    ∀ A : Tree n, ∑ out : Order n, A.mass rank p out = 1
  | .leaf result => by
    simp [Tree.mass]
  | .ask i j _ yes no => by
    have hy := sum_mass_eq_one rank p yes
    have hn := sum_mass_eq_one rank p no
    unfold Tree.mass
    split_ifs
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy, hn]
      ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy, hn]
      ring

private lemma sum_mass_mul_eq_traverse {n : ℕ} (rank : Order n) (p : ℝ) (reward : Order n → ℝ) :
    ∀ A : Tree n, ∑ out : Order n, A.mass rank p out * reward out = A.traverse rank p reward
  | .leaf result => by
    simp [Tree.mass, OMA.S_mo_226377.Tree.traverse]
  | .ask i j _ yes no => by
    have hy := sum_mass_mul_eq_traverse rank p reward yes
    have hn := sum_mass_mul_eq_traverse rank p reward no
    unfold Tree.mass OMA.S_mo_226377.Tree.traverse
    split_ifs
    · calc
        ∑ out : Order n, ((1 - p) * yes.mass rank p out + p * no.mass rank p out) * reward out
            = (1 - p) * (∑ out, yes.mass rank p out * reward out) +
              p * (∑ out, no.mass rank p out * reward out) := by
                simp_rw [add_mul, mul_assoc]
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (1 - p) * yes.traverse rank p reward + p * no.traverse rank p reward := by
                rw [hy, hn]
    · calc
        ∑ out : Order n, (p * yes.mass rank p out + (1 - p) * no.mass rank p out) * reward out
            = p * (∑ out, yes.mass rank p out * reward out) +
              (1 - p) * (∑ out, no.mass rank p out * reward out) := by
                simp_rw [add_mul, mul_assoc]
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = p * yes.traverse rank p reward + (1 - p) * no.traverse rank p reward := by
                rw [hy, hn]

private def swap2 : Order 2 := Equiv.swap (0 : Fin 2) 1

private def treeA : Tree 2 :=
  Tree.ask 0 1 (by decide) (Tree.leaf 1) (Tree.leaf swap2)

private def treeB : Tree 2 :=
  Tree.ask 0 1 (by decide)
    (Tree.ask 0 1 (by decide) (Tree.leaf 1)
      (Tree.ask 0 1 (by decide) (Tree.leaf 1) (Tree.leaf swap2)))
    (Tree.ask 0 1 (by decide)
      (Tree.ask 0 1 (by decide) (Tree.leaf 1) (Tree.leaf swap2))
      (Tree.leaf swap2))

private lemma order2_cases (σ : Order 2) : σ = 1 ∨ σ = swap2 := by
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by
    have hlt := (σ 0).isLt
    by_cases hz : (σ 0 : ℕ) = 0
    · left; exact Fin.ext hz
    · right; exact Fin.ext (by omega)
  rcases h0 with h0 | h0
  · left
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at hne
      have hlt := (σ 1).isLt
      have : (σ 1 : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
      change (σ 1 : ℕ) = 1
      omega
  · right
    ext i
    fin_cases i
    · change (σ 0 : ℕ) = (swap2 0 : ℕ)
      rw [h0]; rfl
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at hne
      have hlt := (σ 1).isLt
      have : (σ 1 : ℕ) ≠ 1 := fun h => hne (Fin.ext h)
      change (σ 1 : ℕ) = (swap2 1 : ℕ)
      have : (swap2 1 : ℕ) = 0 := by decide
      omega

private lemma treeA_correct : Correct treeA := by
  intro rank i
  rcases order2_cases rank with rfl | rfl <;> fin_cases i <;> decide

private lemma treeB_correct : Correct treeB := by
  intro rank i
  rcases order2_cases rank with rfl | rfl <;> fin_cases i <;> decide

private lemma univ_order2 : (Finset.univ : Finset (Order 2)) = {1, swap2} := by
  ext σ
  simp [order2_cases σ]

private lemma one_ne_swap2 : (1 : Order 2) ≠ swap2 := by
  intro h
  have := congrArg (fun f : Order 2 => f 0) h
  simp [swap2] at this

private lemma card_order2 : Fintype.card (Order 2) = 2 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma overlap_vals :
    overlap 1 (1 : Order 2) 1 = 1 ∧
    overlap 1 (1 : Order 2) swap2 = 0 ∧
    overlap 1 swap2 1 = 0 ∧
    overlap 1 swap2 swap2 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem OMA.solution : type_of% @OMA.S_mo_226377.main := by
  constructor
  · intro n m _ A _ p hp0 hp1
    refine ⟨fun rank => ⟨fun out => mass_nonneg rank p hp0 hp1 out A, sum_mass_eq_one rank p A⟩, ?_⟩
    unfold expected
    congr 1
    apply Finset.sum_congr rfl
    intro rank _
    exact sum_mass_mul_eq_traverse rank p (fun out => (overlap m rank out : ℝ)) A
  · refine ⟨treeA, treeB, treeA_correct, treeB_correct, fun p hp0 hp1 => ?_⟩
    have hA_exp : expected treeA 1 p = 1 - p := by
      unfold expected
      have htrav : ∀ rank : Order 2,
          ∑ out : Order 2, treeA.mass rank p out * (overlap 1 rank out : ℝ) =
            treeA.traverse rank p (fun out => (overlap 1 rank out : ℝ)) :=
        fun rank => sum_mass_mul_eq_traverse rank p _ treeA
      simp_rw [htrav]
      rw [univ_order2, Finset.sum_pair one_ne_swap2, card_order2]
      have hlt1 : (1 : Order 2) 0 < (1 : Order 2) 1 := by decide
      have hlt2 : ¬ (swap2 0 < swap2 1) := by decide
      simp [treeA, OMA.S_mo_226377.Tree.traverse, hlt1, hlt2, overlap_vals]
      ring
    have hB_exp : expected treeB 1 p = 1 - 3 * p ^ 2 + 2 * p ^ 3 := by
      unfold expected
      have htrav : ∀ rank : Order 2,
          ∑ out : Order 2, treeB.mass rank p out * (overlap 1 rank out : ℝ) =
            treeB.traverse rank p (fun out => (overlap 1 rank out : ℝ)) :=
        fun rank => sum_mass_mul_eq_traverse rank p _ treeB
      simp_rw [htrav]
      rw [univ_order2, Finset.sum_pair one_ne_swap2, card_order2]
      have hlt1 : (1 : Order 2) 0 < (1 : Order 2) 1 := by decide
      have hlt2 : ¬ (swap2 0 < swap2 1) := by decide
      simp [treeB, OMA.S_mo_226377.Tree.traverse, hlt1, hlt2, overlap_vals]
      ring
    refine ⟨hA_exp, hB_exp, ?_⟩
    rw [hA_exp, hB_exp]
    have hdiff : (1 - 3 * p ^ 2 + 2 * p ^ 3) - (1 - p) = p * (1 - p) * (1 - 2 * p) := by ring
    have hpos : 0 < p * (1 - p) * (1 - 2 * p) :=
      mul_pos (mul_pos hp0 (by linarith)) (by linarith)
    linarith
