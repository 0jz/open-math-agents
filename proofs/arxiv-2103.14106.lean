import OMAStatements.S_arxiv_2103_14106
import Mathlib

open OMA.S_arxiv_2103_14106

private lemma hf (K : Type) [Field K] (n d : ℕ) :
    hilbert K n d = (n + d - 1).choose d := by
  classical
  let s : Set (Fin n →₀ ℕ) := {p | (p.sum fun _ => id) = d}
  let b := (MvPolynomial.basisMonomials (Fin n) K).repr
  let H := MvPolynomial.homogeneousSubmodule (Fin n) K d
  have he : H.map b.toLinearMap = Finsupp.supported K K s := by
    ext q
    obtain ⟨p,rfl⟩ := b.surjective q
    rw [Submodule.mem_map_equiv]
    simp only [LinearEquiv.symm_apply_apply]
    rw [Finsupp.mem_supported]
    change p.IsHomogeneous d ↔ ↑p.support ⊆ s
    constructor
    · intro h m hm
      have hh := h (MvPolynomial.mem_support_iff.mp hm)
      simpa [s, Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using hh
    · intro h m hm
      have hh := h (MvPolynomial.mem_support_iff.mpr hm)
      simpa [s, Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using hh
  let e : Sym (Fin n) d ≃ s := Sym.equivNatSum (Fin n) d
  let : Fintype s := Fintype.ofEquiv _ e
  change Module.finrank K H = _
  rw [(b.submoduleMap H).finrank_eq, he, (Finsupp.supportedEquivFinsupp (M := K) (R := K) s).finrank_eq, Module.finrank_finsupp, ← Fintype.card_congr e, Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main := by
  intro K _ n d hn hd
  constructor
  · exact hf K n d
  · rw [hf K n (d+1)]
    congr 1 <;> omega
