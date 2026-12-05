import OMAStatements.S_oeis_a087481

namespace OMA.S_oeis_a087481
open Polynomial

lemma bits_coeff (n b i : ℕ) :
    (polynomialOfBits n b).coeff i =
      (if n = i then 1 else 0) + (if i < n then (if b.testBit i then 1 else -1) else 0) := by
  classical
  simp [polynomialOfBits, coeff_add, coeff_X_pow, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases h : i = n
  · subst i
    rfl
  · simp [h, Ne.symm h]

lemma bits_sign (n b : ℕ) : IsSignPolynomial n (polynomialOfBits n b) := by
  have hc : (polynomialOfBits n b).coeff n = 1 := by simp [bits_coeff]
  have hd : (polynomialOfBits n b).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    simp [bits_coeff, hi.ne, not_lt_of_ge hi.le]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hd hc,
    le_antisymm hd (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)), ?_⟩
  intro i hi
  rw [bits_coeff, if_neg hi.ne.symm, if_pos hi, zero_add]
  split <;> simp

lemma bits_bijective (n : ℕ) : Function.Bijective
    (fun b : Fin (2 ^ n) => (⟨polynomialOfBits n b.val, bits_sign n b.val⟩ :
      {p : Polynomial ℤ // IsSignPolynomial n p})) := by
  constructor
  · intro b c h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · have he := congrArg (fun p : {p : Polynomial ℤ // IsSignPolynomial n p} => p.val.coeff i) h
      change (polynomialOfBits n b.val).coeff i = (polynomialOfBits n c.val).coeff i at he
      simp only [bits_coeff, if_neg hi.ne.symm, if_pos hi, zero_add] at he
      cases hb : b.val.testBit i <;> cases hc : c.val.testBit i <;> simp_all
    · have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (b.isLt.trans_le hpow), Nat.testBit_lt_two_pow (c.isLt.trans_le hpow)]
  · intro ⟨p, hm, hd, hs⟩
    let f : Fin n → Bool := fun i => decide (p.coeff i = 1)
    refine ⟨⟨Nat.ofBits f, Nat.ofBits_lt_two_pow f⟩, ?_⟩
    apply Subtype.ext
    ext i
    change (polynomialOfBits n (Nat.ofBits f)).coeff i = p.coeff i
    rw [bits_coeff]
    rcases lt_trichotomy i n with hi | rfl | hi
    · rw [if_neg hi.ne.symm, if_pos hi, zero_add, Nat.testBit_ofBits_lt f i hi]
      rcases hs i hi with h | h
      · simp [f, h]
      · simp [f, h]
    · simpa [hd] using (show 1 = p.coeff p.natDegree from hm.symm)
    · rw [coeff_eq_zero_of_natDegree_lt (hd ▸ hi)]
      simp [hi.ne, not_lt_of_ge hi.le]

lemma sign_mod_two (n : ℕ) (p : Polynomial ℤ) (hp : IsSignPolynomial n p) :
    p.map (Int.castRingHom (ZMod 2)) = (Finset.range (n + 1)).sum (fun i => X ^ i) := by
  rcases hp with ⟨hm, hd, hs⟩
  ext i
  rw [coeff_map]
  simp only [finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  rcases lt_trichotomy i n with hi | rfl | hi
  · rw [if_pos (by omega : i < n + 1)]
    rcases hs i hi with h | h
    · rw [h, map_one]
    · rw [h, map_neg, map_one]
      decide
  · have hc : p.coeff i = 1 := hd ▸ hm.coeff_natDegree
    rw [if_pos (by omega : i < i + 1), hc, map_one]
  · rw [if_neg (by omega : ¬i < n + 1), coeff_eq_zero_of_natDegree_lt (hd ▸ hi), map_zero]

lemma sign_irreducible (n : ℕ) (p : Polynomial ℤ) (hp : IsSignPolynomial n p)
    (h : n = 1 ∨ (1 < n ∧ Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n)) :
    Irreducible p := by
  rcases h with hn | ⟨hn, hprime, hord⟩
  · apply (hp.1.irreducible_iff_natDegree).mpr
    have hd : p.natDegree = 1 := hp.2.1.trans hn
    refine ⟨?_, ?_⟩
    · intro h
      simp [h] at hd
    · intro f g hf hg hfg
      have hh := natDegree_mul hf.ne_zero hg.ne_zero
      rw [hfg, hd] at hh
      omega
  · let : Fact (Nat.Prime (n + 1)) := ⟨hprime⟩
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) p hp.1
    rw [sign_mod_two n p hp, ← cyclotomic_prime]
    have hnd : ¬2 ∣ n + 1 := by
      intro h
      rcases (Nat.dvd_prime hprime).mp h with h | h <;> omega
    refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hnd dvd_rfl ?_
    rw [natDegree_cyclotomic, Nat.totient_prime hprime, ← orderOf_units]
    simpa using hord.symm

end OMA.S_oeis_a087481

open OMA.S_oeis_a087481

theorem OMA.solution : type_of% @OMA.S_oeis_a087481.main := by
  classical
  intro n _
  let e := Equiv.ofBijective _ (bits_bijective n)
  have hcard : Nat.card {p : Polynomial ℤ // IsSignPolynomial n p} = 2 ^ n := by
    simpa using Nat.card_congr e.symm
  refine ⟨hcard, ?_, ?_⟩
  · unfold a
    exact Nat.card_congr ((e.subtypeEquivOfSubtype (p := fun x => Irreducible x.val)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (IsSignPolynomial n) Irreducible)).symm
  · intro hn
    rw [← hcard]
    unfold a
    exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (IsSignPolynomial n) Irreducible).symm.trans
      (Equiv.subtypeUnivEquiv fun p => sign_irreducible n p.val p.property hn))
