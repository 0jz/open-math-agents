import OMAStatements.S_mo_419963
import Mathlib

open TrivSqZeroExt

namespace Aux419963

variable {k : Type*} [Field k]

lemma mem_span_inr (m : k × k) (x : OMA.S_mo_419963.A k) :
    x ∈ Ideal.span {(inr m : OMA.S_mo_419963.A k)} ↔ ∃ c : k, x = inr (c • m) := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a.fst, TrivSqZeroExt.ext ?_ ?_⟩
    · simp
    · simp
  · rintro ⟨c, rfl⟩
    exact ⟨inl c, inl_mul_inr _ _⟩

lemma isAtom_span_inr (m : k × k) (hm : m ≠ 0) :
    IsAtom (Ideal.span {(inr m : OMA.S_mo_419963.A k)}) := by
  constructor
  · rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    have h2 := congrArg TrivSqZeroExt.snd h
    exact hm (by simpa using h2)
  · intro I hI
    by_contra hne
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨c, rfl⟩ := (mem_span_inr m x).mp (hI.le hxI)
    have hc : c ≠ 0 := by
      rintro rfl
      exact hx0 (by simp)
    have hmem : (inr m : OMA.S_mo_419963.A k) ∈ I := by
      have h2 := I.mul_mem_left (inl c⁻¹) hxI
      rwa [inl_mul_inr, smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    exact lt_irrefl _ (lt_of_lt_of_le hI ((Ideal.span_singleton_le_iff_mem I).mpr hmem))

end Aux419963

theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  have hU : OMA.S_mo_419963.U k
      = Ideal.span {(inr ((1 : k), (0 : k)) : OMA.S_mo_419963.A k)} := rfl
  have hV : OMA.S_mo_419963.V k
      = Ideal.span {(inr ((0 : k), (1 : k)) : OMA.S_mo_419963.A k)} := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU]
    exact Aux419963.isAtom_span_inr _ (by simp)
  · rw [hV]
    exact Aux419963.isAtom_span_inr _ (by simp)
  · rw [hU, hV, Submodule.disjoint_def]
    intro x hxU hxV
    obtain ⟨c, rfl⟩ := (Aux419963.mem_span_inr _ x).mp hxU
    obtain ⟨d, hd⟩ := (Aux419963.mem_span_inr _ _).mp hxV
    have h := inr_injective hd
    simp [Prod.ext_iff] at h
    simp [h.1]
  · rintro ⟨e, he, himg⟩
    have hfst : e.fst * e.fst = e.fst := by
      have h := congrArg TrivSqZeroExt.fst he.eq
      rwa [TrivSqZeroExt.fst_mul] at h
    have hfst2 : e.fst * (e.fst - 1) = 0 := by rw [mul_sub, hfst, mul_one, sub_self]
    rcases mul_eq_zero.mp hfst2 with h0 | h1
    · have hu : OMA.S_mo_419963.u k ∈ (OMA.S_mo_419963.U k : Set (OMA.S_mo_419963.A k)) :=
        Ideal.mem_span_singleton_self _
      rw [← himg] at hu
      obtain ⟨x, hx, hxe⟩ := hu
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [hU] at hy
      rw [hV] at hz
      obtain ⟨c, rfl⟩ := (Aux419963.mem_span_inr _ y).mp hy
      obtain ⟨d, rfl⟩ := (Aux419963.mem_span_inr _ z).mp hz
      have h := congrArg TrivSqZeroExt.snd hxe
      simp [h0, OMA.S_mo_419963.u, Prod.ext_iff] at h
    · have h1' : e.fst = 1 := sub_eq_zero.mp h1
      have hv : OMA.S_mo_419963.v k * e ∈ (fun x : OMA.S_mo_419963.A k => x * e) ''
          ((OMA.S_mo_419963.U k ⊔ OMA.S_mo_419963.V k : Ideal (OMA.S_mo_419963.A k)) :
            Set (OMA.S_mo_419963.A k)) :=
        ⟨_, Ideal.mem_sup_right (Ideal.mem_span_singleton_self _), rfl⟩
      rw [himg] at hv
      have hv' : OMA.S_mo_419963.v k * e ∈ OMA.S_mo_419963.U k := hv
      rw [hU] at hv'
      obtain ⟨c, hc⟩ := (Aux419963.mem_span_inr _ _).mp hv'
      have h := congrArg TrivSqZeroExt.snd hc
      simp [h1', OMA.S_mo_419963.v, Prod.ext_iff] at h
