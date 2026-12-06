import OMAReductions.R_mo_55007_R1

namespace OMA.P15Mo55007

open OMA.S_mo_55007

noncomputable def psi (M k : ℕ) [NeZero M] : AddChar (Fin k → ZMod M) ℂ where
  toFun a := ZMod.stdAddChar (∑ i, a i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

theorem psi_apply (M k : ℕ) [NeZero M] (a : Fin k → ZMod M) :
    psi M k a = ZMod.stdAddChar (∑ i, a i) := rfl

theorem psi_prim (M k : ℕ) [NeZero M] : (psi M k).IsPrimitive := by
  intro b hb h0
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hb (funext hc)
  have h1 := congrArg (fun f : AddChar (Fin k → ZMod M) ℂ => f (Pi.single j 1)) h0
  simp only [AddChar.mulShift_apply, AddChar.one_apply, psi_apply] at h1
  have h2 : ∑ i, (b * (Pi.single j (1 : ZMod M) : Fin k → ZMod M)) i = b j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_apply, hij]
    · simp
  rw [h2, ← (ZMod.stdAddChar (N := M)).map_zero_eq_one] at h1
  exact hj (ZMod.injective_stdAddChar h1)

noncomputable def chi (M k : ℕ) [NeZero M] (b : Fin k → ZMod M) : R M k →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin k → ZMod M) (AddChar.toMonoidHom ((psi M k).mulShift b))

theorem chi_apply (M k : ℕ) [NeZero M] (b : Fin k → ZMod M) (w : R M k) :
    chi M k b w = ∑ a, w.coeff a * psi M k (b * a) := by
  rw [chi, AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · simp [smul_eq_mul, AddChar.mulShift_apply]
  · simp

theorem sep (M k : ℕ) (hM : 0 < M) (u v : R M k)
    (h : ∀ χ : R M k →ₐ[ℂ] ℂ, χ u = χ v) : u = v := by
  have : NeZero M := ⟨by omega⟩
  classical
  have hw : ∀ b, chi M k b (u - v) = 0 := by
    intro b
    rw [map_sub, h, sub_self]
  rw [← sub_eq_zero, ← AddMonoidAlgebra.coeff_eq_zero]
  ext c
  have key : ∑ b, psi M k (-(b * c)) * chi M k b (u - v) =
      (Fintype.card (Fin k → ZMod M) : ℂ) * (u - v).coeff c := by
    simp_rw [chi_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ a b : Fin k → ZMod M, psi M k (-(b * c)) * ((u - v).coeff a * psi M k (b * a)) =
        (u - v).coeff a * psi M k (b * (a - c)) := by
      intro a b
      rw [show b * (a - c) = b * a + -(b * c) by ring, AddChar.map_add_eq_mul]
      ring
    simp_rw [e, ← Finset.mul_sum]
    have s : ∀ a : Fin k → ZMod M, ∑ b, psi M k (b * (a - c)) =
        if a - c = 0 then (Fintype.card (Fin k → ZMod M) : ℂ) else 0 :=
      fun a => by rw [AddChar.sum_mulShift _ (psi_prim M k)]; push_cast; rfl
    simp_rw [s, mul_ite, mul_zero, sub_eq_zero]
    rw [Finset.sum_ite_eq' Finset.univ c]
    simp [mul_comm]
  simp only [hw, mul_zero, Finset.sum_const_zero] at key
  have hc : (Fintype.card (Fin k → ZMod M) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have k2 := key.symm
  rw [mul_eq_zero] at k2
  rw [Finsupp.coe_zero, Pi.zero_apply]
  exact k2.resolve_left hc

end OMA.P15Mo55007

theorem OMA.solution : OMA.R_mo_55007_R1.H1 := by
  intro M k hM u v h
  exact OMA.P15Mo55007.sep M k hM u v h
