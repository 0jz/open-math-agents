import OMAStatements.S_mo_247188
import Mathlib

namespace OMA.W261d

open OMA.S_mo_247188

def TT : AddSubgroup ((n : ℕ) → ZMod (2 ^ n)) where
  carrier := {f | ∃ N : ℕ, (2 ^ N : ℤ) • f = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    have e1 : (2 ^ (N + M) : ℤ) • f = (2 ^ M : ℤ) • ((2 ^ N : ℤ) • f) := by
      rw [smul_smul, pow_add, mul_comm]
    have e2 : (2 ^ (N + M) : ℤ) • g = (2 ^ N : ℤ) • ((2 ^ M : ℤ) • g) := by
      rw [smul_smul, pow_add]
    rw [smul_add, e1, e2, hN, hM]; simp
  neg_mem' := by
    rintro f ⟨N, hN⟩
    exact ⟨N, by rw [smul_neg, hN, neg_zero]⟩

instance : Module ℤᵐᵒᵖ TT :=
  Module.compHom TT ((RingHom.id ℤ).fromOpposite (fun x y => Commute.all x y))

instance : IsCentralScalar ℤ TT := ⟨fun _ _ => rfl⟩

abbrev RR : Type := TrivSqZeroExt ℤ TT

theorem two_pow_eq (N : ℕ) : ((2 : RR) ^ N) = TrivSqZeroExt.inl ((2 : ℤ) ^ N) := by
  have h : TrivSqZeroExt.inlHom ℤ TT ((2 : ℤ) ^ N) = (2 : RR) ^ N := by
    rw [map_pow, map_ofNat]
  rw [← h]
  rfl

theorem two_pow_fst (N : ℕ) : ((2 : RR) ^ N).fst = 2 ^ N := by
  rw [two_pow_eq, TrivSqZeroExt.fst_inl]

theorem kill (y : RR) (N : ℕ) (h0 : y.fst = 0) (hN : (2 ^ N : ℤ) • (y.snd : (n : ℕ) → ZMod (2 ^ n)) = 0) :
    (2 : RR) ^ N * y = 0 := by
  rw [two_pow_eq]
  ext1
  · simp [h0]
  · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero,
      add_zero, TrivSqZeroExt.snd_zero]
    apply Subtype.ext
    simpa using hN

def pp : Ideal RR := RingHom.ker (TrivSqZeroExt.fstHom ℤ ℤ TT).toRingHom

theorem mem_pp (r : RR) : r ∈ pp ↔ r.fst = 0 := by
  unfold pp
  rw [RingHom.mem_ker]
  rfl

theorem pp_prime : pp.IsPrime := RingHom.ker_isPrime _

def aa : Ideal RR := Ideal.span {(2 : RR)}

theorem in_right : pp ∈ Ass RR (RR ⧸ torsion aa RR) := by
  refine ⟨pp_prime, Submodule.Quotient.mk (1 : RR), fun r => ?_⟩
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero, mem_pp]
  constructor
  · intro h0
    obtain ⟨N, hN⟩ := r.snd.2
    refine ⟨N, fun s hs => ?_⟩
    unfold aa at hs
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hs
    obtain ⟨c, rfl⟩ := hs
    rw [smul_eq_mul, mul_comm _ c, mul_assoc, kill r N h0 hN, mul_zero]
  · rintro ⟨n, hn⟩
    have h := hn ((2 : RR) ^ n) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
    have h2 := congrArg TrivSqZeroExt.fst h
    rw [smul_eq_mul, TrivSqZeroExt.fst_mul, two_pow_fst, TrivSqZeroExt.fst_zero] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (by positivity)
    · exact h3

def sig (n : ℕ) : TT := ⟨Pi.single n 1, n, by
  rw [← Pi.single_smul]
  have : (2 ^ n : ℤ) • (1 : ZMod (2 ^ n)) = 0 := by
    rw [zsmul_eq_mul, mul_one]
    have := ZMod.natCast_self (2 ^ n)
    push_cast at this ⊢
    exact this
  rw [this, Pi.single_zero]⟩

theorem not_left : pp ∉ Ass RR RR := by
  rintro ⟨_, x, hx⟩
  have h1 : ∀ σ : TT, x.fst • σ = 0 := by
    intro σ
    have := (hx (TrivSqZeroExt.inr σ)).mp (by rw [mem_pp]; simp)
    have h2 := congrArg TrivSqZeroExt.snd this
    simpa using h2
  have hx0 : x.fst = 0 := by
    by_contra hne
    have h2 := h1 (sig x.fst.natAbs)
    have h3 := congrArg (fun σ : TT => (σ : (n : ℕ) → ZMod (2 ^ n)) x.fst.natAbs) h2
    simp only [sig, AddSubgroup.coe_zsmul, Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, mul_one,
      ZeroMemClass.coe_zero, Pi.zero_apply] at h3
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    have h4 : ((2 ^ x.fst.natAbs : ℕ) : ℤ) ∣ x.fst := h3
    rw [Int.natCast_dvd] at h4
    have h5 := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) h4
    have h6 := Nat.lt_two_pow_self (n := x.fst.natAbs)
    omega
  obtain ⟨N, hN⟩ := x.snd.2
  have h7 := (hx ((2 : RR) ^ N)).mpr (by rw [smul_eq_mul]; exact kill x N hx0 hN)
  rw [mem_pp, two_pow_fst] at h7
  exact absurd h7 (by positivity)

end OMA.W261d

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247188.main) := by
  intro h
  have h1 := h OMA.W261d.RR OMA.W261d.aa OMA.W261d.RR ⟨{2}, by simp [OMA.W261d.aa]⟩
  have h2 : OMA.W261d.pp ∈ OMA.S_mo_247188.Ass OMA.W261d.RR OMA.W261d.RR \ {p | OMA.W261d.aa ≤ p} := by
    rw [h1]; exact OMA.W261d.in_right
  exact OMA.W261d.not_left h2.1
