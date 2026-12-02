import OMAStatements.S_mo_409078
import Mathlib

open Equiv in
theorem OMA.solution : type_of% @OMA.S_mo_409078.main := by
  intro m n k counts
  classical
  have : Finite (OMA.S_mo_409078.Colorings m n k counts) := by
    unfold OMA.S_mo_409078.Colorings; infer_instance
  have hG : Nat.card (OMA.S_mo_409078.Perms m n) = m.factorial * n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin]
  rw [← hG, ← Nat.card_prod,
    ← Nat.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup (OMA.S_mo_409078.Perms m n)
      (OMA.S_mo_409078.Colorings m n k counts)), Nat.card_sigma]
  refine Finset.sum_congr rfl (fun g _ => Nat.card_congr ?_)
  refine Equiv.subtypeEquivRight (fun A => ?_)
  rw [MulAction.mem_fixedBy]
  constructor
  · intro h x
    have := congrArg (fun B : OMA.S_mo_409078.Colorings m n k counts => B.val
      (OMA.S_mo_409078.permute g x)) h
    simpa [HSMul.hSMul, SMul.smul, OMA.S_mo_409078.act] using this.symm
  · intro h
    apply Subtype.ext
    funext x
    show A.val ((OMA.S_mo_409078.permute g).symm x) = A.val x
    have := h ((OMA.S_mo_409078.permute g).symm x)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
