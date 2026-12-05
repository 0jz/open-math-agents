import OMAStatements.S_mo_267977

namespace OMA.S_mo_267977

open scoped Pointwise

lemma prime_subset_nonunits_aux {H : Type*} [Monoid H] {P : Set H}
    (hp : IsPrimeMonoidIdeal P) : P ⊆ nonunits H := by
  intro x hx
  change ¬ IsUnit x
  rintro ⟨u, rfl⟩
  have h1 : (1 : H) ∈ P := by simpa using (hp.2.1 (↑u⁻¹ : H) (↑u : H) hx).1
  apply hp.1
  apply Set.eq_univ_of_forall
  intro a
  simpa using (hp.2.1 a 1 h1).1

lemma nonunits_subset_prime_aux {H : Type*} [Monoid H] {P : Set H}
    (hp : IsPrimeMonoidIdeal P) {k : ℕ} (hk : 0 < k) (hs : nonunits H ^ k ⊆ P) :
    nonunits H ⊆ P := by
  intro x hx
  by_contra hn
  have hmem : ∀ n : ℕ, x ^ n ∈ nonunits H ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact Set.mul_mem_mul ih hx
  have hnot : ∀ n : ℕ, x ^ (n + 1) ∉ P := by
    intro n
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      rw [pow_succ]
      exact hp.2.2 _ _ ih hn
  exact hnot (k - 1) (by simpa [Nat.sub_add_cancel hk] using hs (hmem k))

lemma coheight_le_one_aux (H : Type*) [Monoid H] (k : ℕ+) : coheight H k ≤ 1 := by
  unfold coheight
  apply sSup_le
  rintro m ⟨n, rfl, p, hp, hc⟩
  have hn : (n : ℕ) ≤ 1 := by
    by_contra! h
    let i : Fin (n : ℕ) := ⟨0, n.pos⟩
    let j : Fin (n : ℕ) := ⟨1, h⟩
    have he : i.castSucc = 0 := rfl
    have he' : i.succ = j.castSucc := rfl
    have hs := (hc i).2.le
    rw [he, hp] at hs
    have hM := nonunits_subset_prime_aux (hc i).1 k.pos hs
    have hlt := (hc j).2
    rw [← he'] at hlt
    exact (not_le_of_gt hlt) ((prime_subset_nonunits_aux (hc j).1).trans hM)
  exact_mod_cast hn

lemma coheight_zero_aux (H : Type*) [Monoid H] (k : ℕ+)
    (hk : nonunits H ⊆ nonunits H ^ (k : ℕ)) : coheight H k = 0 := by
  apply le_antisymm _ zero_le
  unfold coheight
  apply sSup_le
  rintro m ⟨n, rfl, p, hp, hc⟩
  let i : Fin (n : ℕ) := ⟨0, n.pos⟩
  have he : i.castSucc = 0 := rfl
  have hlt := (hc i).2
  rw [he, hp] at hlt
  exact ((not_le_of_gt hlt) ((prime_subset_nonunits_aux (hc i).1).trans hk)).elim

abbrev TwoElt := WithZero (PUnit : Type)

lemma witness_aux : (nonunits TwoElt).Nonempty ∧ coheight TwoElt 2 ≠ 1 := by
  have hz : (0 : TwoElt) ∈ nonunits TwoElt := not_isUnit_zero
  refine ⟨⟨0, hz⟩, ?_⟩
  have h : coheight TwoElt 2 = 0 := by
    apply coheight_zero_aux
    intro x hx
    cases x with
    | none =>
      change (0 : TwoElt) ∈ nonunits TwoElt ^ (2 : ℕ)
      simpa [pow_two] using Set.mul_mem_mul hz hz
    | some x =>
      cases x
      exact (hx isUnit_one).elim
  rw [h]
  exact zero_ne_one

end OMA.S_mo_267977

open OMA.S_mo_267977

theorem OMA.solution : type_of% @OMA.S_mo_267977.main := by
  refine ⟨?_, ?_, coheight_le_one_aux⟩
  · intro H hH
    have hb : ∀ a ∈ values H, a ≤ 1 := by
      rintro a ⟨k, rfl⟩
      exact coheight_le_one_aux H k
    refine ⟨⟨1, ?_⟩, ⟨?_⟩⟩
    · intro a ha
      simpa using hb a ha
    · intro a ha b hb' z hz
      rcases Order.le_one_iff.mp (hz.2.trans (hb b hb')) with rfl | rfl
      · simpa [le_antisymm hz.1 zero_le] using ha
      · simpa [le_antisymm (hb b hb') hz.2] using hb'
  · refine ⟨TwoElt, inferInstance, witness_aux.1, 2, ?_, witness_aux.2⟩
    decide
