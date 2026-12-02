import OMAStatements.S_mo_48705
import Mathlib

open Polynomial

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

noncomputable section
open Classical in
local instance (q : (ZMod 7)[X]) [Fact (Irreducible q)] : Finite (AdjoinRoot q) :=
  Finite.of_equiv _ (AdjoinRoot.powerBasis (Fact.out : Irreducible q).ne_zero).basis.equivFun.toEquiv.symm

private lemma factor_large (q : (ZMod 7)[X]) (hq : Irreducible q)
    (hd : q ∣ X^6 + C 2) (hs : q.natDegree ≤ 3) : False := by
  letI : Fact (Irreducible q) := ⟨hq⟩
  let K := AdjoinRoot q
  let x : K := AdjoinRoot.root q
  have hz : (AdjoinRoot.mk q) (X^6 + C 2) = 0 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk, map_mul, AdjoinRoot.mk_self, zero_mul]
  have hx : x^6 = algebraMap (ZMod 7) K 5 := by
    have he : x^6 + algebraMap (ZMod 7) K 2 = 0 := by simpa [x,K] using hz
    rw [eq_neg_of_add_eq_zero_left he, ← map_neg]
    congr 1
  have hne : x ≠ 0 := by
    intro h
    have := (algebraMap (ZMod 7) K).injective.ne (by decide : (5 : ZMod 7) ≠ 0)
    simp_all
  letI := Fintype.ofFinite K
  have hc : Fintype.card K = 7 ^ q.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card, (AdjoinRoot.powerBasis hq.ne_zero).finrank]
    rfl
  have hp := FiniteField.pow_card_sub_one_eq_one x hne
  rw [hc] at hp
  have hh (n : ℕ) (hn : 7^q.natDegree - 1 = 6*n) : (5 : ZMod 7)^n = 1 := by
    apply (algebraMap (ZMod 7) K).injective
    simpa only [map_pow, map_one, ← hx, ← pow_mul, ← hn] using hp
  have hpos := hq.natDegree_pos
  interval_cases q.natDegree
  · exact (by decide : (5 : ZMod 7)^1 ≠ 1) (hh 1 (by decide))
  · exact (by decide : (5 : ZMod 7)^8 ≠ 1) (hh 8 (by decide))
  · exact (by decide : (5 : ZMod 7)^57 ≠ 1) (hh 57 (by decide))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro h
  apply h 0 2
  simp only [map_zero, zero_mul, add_zero]
  have hm : (X^6 + C (2 : ZMod 7)).Monic := monic_X_pow_add_C _ (by decide)
  have hn : (X^6 + C (2 : ZMod 7)).natDegree = 6 := by compute_degree <;> decide
  apply (hm.irreducible_iff_lt_natDegree_lt (by intro hc; simp [hc] at hn)).2
  intro q hq hs hd
  simp only [Finset.mem_Ioc, hn] at hs
  obtain ⟨r,hr,hrq⟩ := WfDvdMonoid.exists_irreducible_factor (show ¬ IsUnit q by intro hu; have := natDegree_eq_zero_of_isUnit hu; omega) hq.ne_zero
  exact factor_large r hr (dvd_trans hrq hd) (le_trans (natDegree_le_of_dvd hrq hq.ne_zero) hs.2)
