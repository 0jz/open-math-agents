import OMAStatements.S_mo_480781
import Mathlib

namespace OMA.W264
open OMA.S_mo_480781

theorem ext3 (x y : H ℤ) (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2 = y.2.2) : x = y :=
  Prod.ext h1 (Prod.ext h2 h3)
theorem mul_def (x y : H ℤ) : x * y = bch x y := rfl
theorem one_def : (1 : H ℤ) = vec 0 0 0 := rfl
theorem inv_def (x : H ℤ) : x⁻¹ = vec (-x.1) (-x.2.1) (-x.2.2) := rfl
theorem sub_def (x y : H ℤ) : x - y = vec (x.1 - y.1) (x.2.1 - y.2.1) (x.2.2 - y.2.2) := rfl
theorem zsmul_def (n : ℤ) (x : H ℤ) : n • x = vec (n * x.1) (n * x.2.1) (n * x.2.2) := rfl
theorem zero_def : (0 : H ℤ) = vec 0 0 0 := rfl

theorem npow_def (x : H ℤ) (n : ℕ) :
    x ^ n = vec ((n:ℤ) * x.1) ((n:ℤ) * x.2.1) ((n:ℤ) * x.2.2) := by
  induction n with
  | zero =>
    rw [pow_zero, one_def]
    apply ext3 <;> simp [vec]
  | succ k ih =>
    rw [pow_succ, ih, mul_def]
    apply ext3 <;> simp only [bch, vec] <;> push_cast <;> ring

theorem zpow_def (x : H ℤ) (n : ℤ) :
    x ^ n = vec (n * x.1) (n * x.2.1) (n * x.2.2) := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, npow_def]
  | negSucc k =>
    rw [zpow_negSucc, npow_def, inv_def]
    apply ext3 <;> simp only [Int.negSucc_eq, vec] <;> push_cast <;> ring

theorem gp : groupProperties := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x
    rw [zpow_def, zsmul_def]
  · intro x
    rw [zpow_def, zpow_def, zpow_def, mul_def, mul_def]
    apply ext3 <;> simp only [bch, vec] <;> ring
  · intro x y z
    rw [zero_def]
    apply ext3 <;> simp [bracket, vec]
  · intro x y
    rw [zsmul_def, sub_def, sub_def, mul_def]
    apply ext3 <;> simp only [bch, bracket, vec] <;> ring

theorem rank_part (p : ℕ) [Fact p.Prime] (A : Type) [LieRing A] [LieAlgebra (ZMod p) A]
    (ψ : H (ZMod p) →ₗ⁅ZMod p⁆ A) (h : ψ ((0:ZMod p),(0:ZMod p),(2:ZMod p)) ≠ 0) :
    (2 : Cardinal) ≤ Module.rank (ZMod p) A := by
  set e1 : H (ZMod p) := ((1:ZMod p),(0:ZMod p),(0:ZMod p))
  set e2 : H (ZMod p) := ((0:ZMod p),(1:ZMod p),(0:ZMod p))
  have hb : ⁅e1, e2⁆ = (((0:ZMod p),(0:ZMod p),(2:ZMod p)) : H (ZMod p)) := by
    change bracket e1 e2 = _
    simp [bracket, e1, e2] <;> rfl
  have hne : ⁅ψ e1, ψ e2⁆ ≠ 0 := by
    rw [← LieHom.map_lie, hb]; exact h
  have hli : LinearIndependent (ZMod p) ![ψ e1, ψ e2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    constructor
    · have h1 : ⁅s • ψ e1 + t • ψ e2, ψ e2⁆ = 0 := by rw [hst, zero_lie]
      rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_right hne
    · have h1 : ⁅ψ e1, s • ψ e1 + t • ψ e2⁆ = 0 := by rw [hst, lie_zero]
      rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, zero_add] at h1
      exact (smul_eq_zero.mp h1).resolve_right hne
  have := hli.cardinal_le_rank
  simpa using this

end OMA.W264

open OMA.S_mo_480781 OMA.W264 in
theorem OMA.solution : type_of% @OMA.S_mo_480781.main := by
  refine ⟨gp, ?_⟩
  intro p hpF hp2
  intro w
  have hp := hpF.out
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h3 : (2:ℤ) = p • v.2.2 := congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) hv
    rw [nsmul_eq_mul] at h3
    have hd : (p:ℤ) ∣ 2 := ⟨_, h3⟩
    have hd' : p ∣ 2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num) hd'
    omega
  · intro A _ _ ψ h
    exact rank_part p A ψ h
  · letI : LieRing (ZMod (p^3)) := LieRing.ofAssociativeRing
    refine ⟨{ toFun := fun x => ((x.1 : ℤ) : ZMod (p^3))
              map_add' := ?_
              map_smul' := ?_
              map_lie' := ?_ }, ?_, ?_, ?_⟩
    · intro x y
      change (((x.1 + y.1 : ℤ)) : ZMod (p^3)) = _
      push_cast; rfl
    · intro m x
      change (((m * x.1 : ℤ)) : ZMod (p^3)) = m • ((x.1 : ℤ) : ZMod (p^3))
      rw [zsmul_eq_mul]; push_cast; rfl
    · intro x y
      change (((0 : ℤ)) : ZMod (p^3)) = ((x.1 : ℤ) : ZMod (p^3)) * ((y.1 : ℤ) : ZMod (p^3)) - ((y.1 : ℤ) : ZMod (p^3)) * ((x.1 : ℤ) : ZMod (p^3))
      rw [mul_comm, sub_self]; simp
    · change (((p • (p : ℤ) : ℤ)) : ZMod (p^3)) ≠ 0
      rw [nsmul_eq_mul]
      have e : (((p : ℤ) * (p : ℤ) : ℤ) : ZMod (p^3)) = ((p * p : ℕ) : ZMod (p^3)) := by push_cast; rfl
      rw [e, Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have hpos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
      have := Nat.le_of_dvd hpos hd
      have h3 : p * p < p ^ 3 := by
        have : p ^ 3 = p * p * p := by ring
        rw [this]
        nlinarith [hp.two_le]
      omega
    · exact Nat.card_zmod _
    · rw [Nat.card_zmod]
      exact Nat.pow_lt_pow_right hp.one_lt (by norm_num)
