import OMAStatements.S_mo_41520
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_41520

private lemma energy_disjoint {V W : Type*}
    (E : Finset (V × V)) (F : Finset (W × W)) (s : V ⊕ W → Bool) :
    energy (disjoint E F) s =
      energy E (fun v => s (Sum.inl v)) + energy F (fun w => s (Sum.inr w)) := by
  classical
  unfold energy disjoint
  have hdisj : Disjoint
      (E.map ((Function.Embedding.inl : V ↪ V ⊕ W).prodMap Function.Embedding.inl))
      (F.map ((Function.Embedding.inr : W ↪ V ⊕ W).prodMap Function.Embedding.inr)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map] at hx1 hx2
    rcases hx1 with ⟨⟨v1, v2⟩, _, h1⟩
    rcases hx2 with ⟨⟨w1, w2⟩, _, h2⟩
    have heq := h1.trans h2.symm
    cases heq
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

private lemma magnetization_sum {V W : Type*} [Fintype V] [Fintype W] (s : V ⊕ W → Bool) :
    magnetization s =
      magnetization (fun v => s (Sum.inl v)) + magnetization (fun w => s (Sum.inr w)) := by
  unfold magnetization
  exact Fintype.sum_sum_type (fun x => spin (s x))

private lemma partition_disjoint {V W : Type*} [Fintype V] [Fintype W]
    (E : Finset (V × V)) (F : Finset (W × W)) (J h : ℝ) :
    partition (disjoint E F) J h = partition E J h * partition F J h := by
  classical
  unfold partition
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let e : ((V → Bool) × (W → Bool)) ≃ (V ⊕ W → Bool) := Equiv.sumArrowEquivProdArrow V W Bool |>.symm
  have hcomp :
      (∑ s : V ⊕ W → Bool, Real.exp (J * energy (disjoint E F) s + h * magnetization s)) =
        ∑ p : (V → Bool) × (W → Bool),
          Real.exp (J * energy (disjoint E F) (e p) + h * magnetization (e p)) :=
    (Equiv.sum_comp e (fun s => Real.exp (J * energy (disjoint E F) s + h * magnetization s))).symm
  refine (by convert hcomp : _ = ∑ p : (V → Bool) × (W → Bool),
      Real.exp (J * energy (disjoint E F) (e p) + h * magnetization (e p))).trans ?_
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have hE : energy (disjoint E F) (e p) = energy E p.1 + energy F p.2 :=
    energy_disjoint E F (e p)
  have hM : magnetization (e p) = magnetization p.1 + magnetization p.2 :=
    magnetization_sum (e p)
  rw [hE, hM, ← Real.exp_add]
  congr 1
  ring

private lemma partition_unit (J h : ℝ) :
    partition (∅ : Finset (Unit × Unit)) J h = Real.exp h + Real.exp (-h) := by
  classical
  unfold partition
  let e : Bool ≃ (Unit → Bool) :=
    { toFun := fun b _ => b
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => by funext u; cases u; rfl }
  have hcomp :
      (∑ s : Unit → Bool,
        Real.exp (J * energy (∅ : Finset (Unit × Unit)) s + h * magnetization s)) =
      ∑ b : Bool,
        Real.exp (J * energy (∅ : Finset (Unit × Unit)) (e b) + h * magnetization (e b)) :=
    (Equiv.sum_comp e
      (fun s => Real.exp (J * energy (∅ : Finset (Unit × Unit)) s + h * magnetization s))).symm
  refine (by convert hcomp : _ = ∑ b : Bool,
      Real.exp (J * energy (∅ : Finset (Unit × Unit)) (e b) + h * magnetization (e b))).trans ?_
  simp [e, energy, magnetization, spin]

private lemma partition_oneEdge_gadget (J : ℝ) :
    partition ({(false, true)} : Finset (Bool × Bool)) J 0 =
      2 * Real.exp J + 2 * Real.exp (-J) := by
  classical
  unfold partition
  let e : (Bool × Bool) ≃ (Bool → Bool) :=
    { toFun := fun p b => if b then p.2 else p.1
      invFun := fun f => (f false, f true)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun f => by funext b; cases b <;> rfl }
  have hcomp :
      (∑ s : Bool → Bool,
        Real.exp (J * energy ({(false, true)} : Finset (Bool × Bool)) s + 0 * magnetization s)) =
      ∑ p : Bool × Bool,
        Real.exp (J * energy ({(false, true)} : Finset (Bool × Bool)) (e p) +
          0 * magnetization (e p)) :=
    (Equiv.sum_comp e
      (fun s => Real.exp (J * energy ({(false, true)} : Finset (Bool × Bool)) s +
        0 * magnetization s))).symm
  refine (by convert hcomp : _ = ∑ p : Bool × Bool,
      Real.exp (J * energy ({(false, true)} : Finset (Bool × Bool)) (e p) +
        0 * magnetization (e p))).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp [e, energy, spin]
  ring

private lemma differentiableAt_partition_h {V : Type*} [Fintype V]
    (E : Finset (V × V)) (J h : ℝ) :
    DifferentiableAt ℝ (partition E J) h := by
  classical
  unfold partition
  refine DifferentiableAt.fun_sum (fun s _ => ?_)
  exact ((differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))).exp

private lemma differentiableAt_partition_J {V : Type*} [Fintype V]
    (E : Finset (V × V)) (J : ℝ) :
    DifferentiableAt ℝ (fun x => partition E x 0) J := by
  classical
  unfold partition
  refine DifferentiableAt.fun_sum (fun s _ => ?_)
  exact ((differentiableAt_id.mul (differentiableAt_const _)).add (differentiableAt_const _)).exp

private theorem w_main : ∀ (V : Type) [Fintype V] (E : Finset (V × V)),
    (∀ J h : ℝ, h ≠ 0 →
      partition E J h =
        (deriv (partition (isolated E) J) h -
          (Real.exp h + Real.exp (-h)) * deriv (partition E J) h) /
        (Real.exp h - Real.exp (-h))) ∧
    (∀ J : ℝ, J ≠ 0 →
      partition E J 0 =
        (deriv (fun x => partition (oneEdge E) x 0) J -
          (2 * Real.exp J + 2 * Real.exp (-J)) * deriv (fun x => partition E x 0) J) /
        (2 * Real.exp J - 2 * Real.exp (-J))) ∧
    partition E 0 0 = 2 ^ Fintype.card V := by
  intro V _ E
  refine ⟨?_, ?_, ?_⟩
  · intro J h hh
    have hfun : partition (isolated E) J =
        fun x => (Real.exp x + Real.exp (-x)) * partition E J x := by
      ext x
      rw [isolated, partition_disjoint, partition_unit, mul_comm]
    have hd1 : HasDerivAt (fun x => Real.exp x + Real.exp (-x))
        (Real.exp h - Real.exp (-h)) h := by
      have hpos := Real.hasDerivAt_exp h
      have hneg : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-h)) h := by
        convert (hasDerivAt_neg h).exp using 1
        ring
      have := hpos.fun_add hneg
      rwa [← sub_eq_add_neg] at this
    have hd2 : HasDerivAt (fun x => partition E J x) (deriv (partition E J) h) h :=
      (differentiableAt_partition_h E J h).hasDerivAt
    have hdprod := (hd1.fun_mul hd2).deriv
    rw [← hfun] at hdprod
    have hden_ne : Real.exp h - Real.exp (-h) ≠ 0 := by
      intro h0
      have heq : Real.exp h = Real.exp (-h) := sub_eq_zero.1 h0
      have := Real.exp_injective heq
      exact hh (by linarith)
    rw [hdprod, eq_div_iff hden_ne]
    ring
  · intro J hJ
    have hfun : (fun x => partition (oneEdge E) x 0) =
        fun x => (2 * Real.exp x + 2 * Real.exp (-x)) * partition E x 0 := by
      ext x
      rw [oneEdge, partition_disjoint, partition_oneEdge_gadget, mul_comm]
    have hd1 : HasDerivAt (fun x => 2 * Real.exp x + 2 * Real.exp (-x))
        (2 * Real.exp J - 2 * Real.exp (-J)) J := by
      have hpos := (Real.hasDerivAt_exp J).const_mul 2
      have hneg : HasDerivAt (fun x => 2 * Real.exp (-x)) (-(2 * Real.exp (-J))) J := by
        have h0 := ((hasDerivAt_neg J).exp).const_mul 2
        rwa [show 2 * (Real.exp (-J) * -1) = -(2 * Real.exp (-J)) by ring] at h0
      have := hpos.fun_add hneg
      rwa [← sub_eq_add_neg] at this
    have hd2 : HasDerivAt (fun x => partition E x 0) (deriv (fun x => partition E x 0) J) J :=
      (differentiableAt_partition_J E J).hasDerivAt
    have hdprod := (hd1.fun_mul hd2).deriv
    rw [← hfun] at hdprod
    have hden_ne : 2 * Real.exp J - 2 * Real.exp (-J) ≠ 0 := by
      intro h0
      have heq : Real.exp J = Real.exp (-J) := by linarith
      have := Real.exp_injective heq
      exact hJ (by linarith)
    rw [hdprod, eq_div_iff hden_ne]
    ring
  · classical
    unfold partition
    simp

end OMA.S_mo_41520

theorem OMA.solution : type_of% @OMA.S_mo_41520.main := OMA.S_mo_41520.w_main
