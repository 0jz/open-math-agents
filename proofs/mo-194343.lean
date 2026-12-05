import OMAStatements.S_mo_194343

open scoped NumberField
open OMA.S_mo_194343

namespace OMA

theorem prime_dvd_mo194343 {K : Type} [Field K] [NumberField K]
    (x : 𝓞 K) {l : ℕ} (hl : l.Prime) :
    (∃ P : Ideal (𝓞 K), P.IsPrime ∧
      P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ) ∧ x ∈ P) ↔
      l ∣ (Algebra.norm ℤ x).natAbs := by
  rw [← Ideal.absNorm_span_singleton]
  constructor
  · rintro ⟨P, _, hcon, hx⟩
    have hd := Int.absNorm_under_dvd_absNorm P
    rw [hcon, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] at hd
    exact hd.trans (Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  · intro hd
    obtain ⟨P, hP, hcon, hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hl _ hd
    exact ⟨P, hP.isPrime, hcon, Ideal.dvd_iff_le.mp hdiv (Ideal.subset_span (Set.mem_singleton x))⟩

theorem no_cyclotomic_prime_mo194343 {K : Type} [Field K] {p : ℕ}
    (hp : p.Prime) {z : 𝓞 K} (hz : IsPrimitiveRoot z p) : ¬ Occurs (p := p) z p := by
  classical
  rintro ⟨I, hI, P, hP, hcon, hmem⟩
  let : P.IsPrime := hP
  let π := Ideal.Quotient.mk P
  let : CharP (𝓞 K ⧸ P) p := by
    constructor
    intro n
    rw [← Int.cast_natCast, ← map_intCast π, Ideal.Quotient.eq_zero_iff_mem]
    change (n : ℤ) ∈ P.under ℤ ↔ _
    rw [hcon, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
  let : Fact p.Prime := ⟨hp⟩
  have hv : (π z) ^ p = 1 := by simpa only [map_pow, map_one] using congrArg π hz.pow_eq_one
  have hv1 : π z = 1 := by
    have hzero : (π z - 1) ^ p = 0 := by simp [sub_pow_char, hv]
    by_contra hn
    exact pow_ne_zero _ (sub_ne_zero.mpr hn) hzero
  have hsum : π (rootSum z I) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hcard : (I.card : 𝓞 K ⧸ P) = 0 := by
    simpa [rootSum, map_sum, map_pow, hv1] using hsum
  have hd := (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) p I.card).mp hcard
  have hle : I.card ≤ p - 1 := by simpa using Finset.card_le_univ I
  have hpos : 0 < I.card := by
    by_contra! hn
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    exact hI (by simp [he, rootSum])
  have := Nat.le_of_dvd hpos hd
  omega

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_194343.main := by
  classical
  intro p hp _ K _ _ _ z hz
  refine ⟨?_, OMA.no_cyclotomic_prime_mo194343 hp hz⟩
  intro l hl
  unfold normProduct
  let s := Finset.univ.filter fun I : Finset (Fin (p - 1)) => rootSum z I ≠ 0
  let f := fun I : Finset (Fin (p - 1)) => (Algebra.norm ℤ (rootSum z I)).natAbs
  change Occurs z l ↔ l ∣ s.prod f
  constructor
  · rintro ⟨I, hI, hP⟩
    have hm : I ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩
    exact ((OMA.prime_dvd_mo194343 (rootSum z I) hl).mp hP).trans (Finset.dvd_prod_of_mem f hm)
  · intro hd
    have hprime : Prime l := Nat.prime_iff.mp hl
    obtain ⟨I, hm, hdiv⟩ := hprime.exists_mem_finset_dvd hd
    exact ⟨I, (Finset.mem_filter.mp hm).2, (OMA.prime_dvd_mo194343 (rootSum z I) hl).mpr hdiv⟩
