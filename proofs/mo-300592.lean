import OMAStatements.S_mo_300592
import Mathlib
open OMA.S_mo_300592
private def move (p : ℕ) (hp : 0 < p) (i : ℕ) (hi : i ≤ p) : Equiv.Perm (Slot p) :=
  if h : i = p then 1 else Equiv.swap ⟨i, by omega⟩ ⟨i+1, by omega⟩ * move p hp (i+1) (by omega)
termination_by p-i
private lemma move_spec (p : ℕ) (hp : 0 < p) (i : ℕ) (hi : i ≤ p) :
    (∀ j, move p hp i hi j = deletion hp ⟨i,by omega⟩ j) ∧
    ((Equiv.Perm.sign (move p hp i hi) : ℤ) : ℝ) = (-1:ℝ)^(p-i) := by
  rw [move]
  split
  · subst i
    constructor
    · intro j; apply Fin.ext; simp [deletion]; split_ifs <;> omega
    · simp
  · rename_i hn
    obtain ⟨ih, sh⟩ := move_spec p hp (i+1) (by omega)
    constructor
    · intro j
      rw [Equiv.Perm.mul_apply, ih]
      apply Fin.ext
      simp only [Equiv.swap_apply_def, deletion, Fin.mk.injEq]
      split_ifs <;> simp_all <;> omega
    · have ne : (⟨i, by omega⟩ : Slot p) ≠ ⟨i+1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
      rw [map_mul, Equiv.Perm.sign_swap ne, Units.val_mul, Int.cast_mul, sh, show p-i = (p-(i+1))+1 by omega, pow_succ]
      simp
termination_by p-i
theorem OMA.solution : type_of% @OMA.S_mo_300592.main := by
  classical
  intro p hp he V _ _ R h x
  let f := fun σ : Equiv.Perm (Slot p) => ((Equiv.Perm.sign σ : ℤ) : ℝ) * R.val (x ∘ σ)
  let m := fun i : Fin (p+1) => move p hp i (by omega)
  have loc (a : Equiv.Perm (Slot p)) : ∑ i, f (a * m i) = 0 := by
    have e (i : Fin (p+1)) : f (a * m i) = ((Equiv.Perm.sign a : ℤ) : ℝ) * ((-1:ℝ)^(p-i.val) * R.val ((x ∘ a) ∘ deletion hp i)) := by
      obtain ⟨eq,sg⟩ := move_spec p hp i.val (by omega)
      simp [f,m,map_mul,sg, Equiv.Perm.coe_mul, Function.comp_assoc, funext eq, mul_assoc]
    simp_rw [e]
    rw [← Finset.mul_sum,h,mul_zero]
  have hh := Finset.sum_eq_zero (s := Finset.univ) (fun a _ => loc a)
  rw [Finset.sum_comm] at hh
  have reind (i : Fin (p+1)) : (∑ a, f (a * m i)) = ∑ a, f a := Equiv.sum_comp (Equiv.mulRight (m i)) f
  simp_rw [reind] at hh
  have hs : (∑ a : Equiv.Perm (Slot p), f a) = 0 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hh
    apply (mul_eq_zero.mp hh).resolve_left
    positivity
  exact hs
