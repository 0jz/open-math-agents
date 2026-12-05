import OMAStatements.S_mo_50940
import Mathlib

open OMA.S_mo_50940

noncomputable def OMA.tw (p : Nat.Primes) : ℚˣ :=
  Units.mk0 ((p : ℕ) : ℚ) (Nat.cast_ne_zero.mpr p.2.ne_zero)

theorem OMA.c4tw (t : ℚˣ) : (branchModel 0 1 (-1) t).c₄ = 48 * (t : ℚ) ^ 2 := by
  simp [branchModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem OMA.ell (t : ℚˣ) : (branchModel 0 1 (-1) t).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  have h : (branchModel 0 1 (-1) t).Δ = 64 * (t : ℚ) ^ 6 := by
    simp [branchModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [h]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 t.ne_zero)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50940.main) := by
  intro h
  have hfin := h 0 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  have hinj : Function.Injective
      (fun p : Nat.Primes => curveClass (branchModel 0 1 (-1) (OMA.tw p))) := by
    intro p q hpq
    by_contra hne
    have hrel : branchModel 0 1 (-1) (OMA.tw p) ∈
        MulAction.orbit (WeierstrassCurve.VariableChange ℚ) (branchModel 0 1 (-1) (OMA.tw q)) :=
      MulAction.orbitRel_apply.mp (Quotient.exact hpq)
    obtain ⟨C, hC⟩ := MulAction.mem_orbit_iff.mp hrel
    have h4 := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄, OMA.c4tw, OMA.c4tw] at h4
    have hq : (OMA.tw q : ℚ) = ((q : ℕ) : ℚ) := rfl
    have hp : (OMA.tw p : ℚ) = ((p : ℕ) : ℚ) := rfl
    rw [hq, hp] at h4
    have h5 : ((C.u⁻¹ : ℚˣ) : ℚ) ^ 4 * ((q : ℕ) : ℚ) ^ 2 = ((p : ℕ) : ℚ) ^ 2 := by
      linarith
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hpq' : (p : ℕ) ≠ (q : ℕ) := fun e => hne (Subtype.ext e)
    have h6 := congrArg (padicValRat (p : ℕ)) h5
    rw [padicValRat.mul (pow_ne_zero 4 (Units.ne_zero _))
        (pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.2.ne_zero)),
      padicValRat.pow, padicValRat.pow, padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat,
      padicValNat_primes hpq', padicValNat_self] at h6
    push_cast at h6
    omega
  have hsub : Set.range (fun p : Nat.Primes => curveClass (branchModel 0 1 (-1) (OMA.tw p)))
      ⊆ fixedBranchClasses 0 1 (-1) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨OMA.tw p, OMA.ell _, rfl⟩
  exact (Set.infinite_range_of_injective hinj).mono hsub hfin
