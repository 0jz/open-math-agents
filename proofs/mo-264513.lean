import OMAStatements.S_mo_264513
import Mathlib

namespace MathieuAux
open OMA.S_mo_264513
variable {K : Type*} [Field K] [CharP K 2] {z : K}

private lemma orth (hz : IsPrimitiveRoot z 23) (t : ℕ) :
    (∑ j : Fin 23, (z ^ t) ^ j.val) = if 23 ∣ t then 1 else 0 := by
  split_ifs with h
  · rw [(hz.pow_eq_one_iff_dvd t).2 h]
    simpa using CharP.cast_eq_mod K 2 23
  · rw [Fin.sum_univ_eq_sum_range]
    apply (hz.pow_of_coprime t _).geom_sum_eq_zero (by decide)
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 23)).2 h).symm

private lemma wave (z : K) (j m : ℕ) : (z ^ j) ^ m = (z ^ m) ^ j := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]

private lemma weighted (hz : IsPrimitiveRoot z 23) (a : Fin 11 → K) (t : ℕ) :
    (∑ j : Fin 23, linearized a (z ^ j.val) * (z ^ t) ^ j.val) =
    ∑ i, a i * (if 23 ∣ 2 ^ i.val + t then 1 else 0) := by
  unfold linearized
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← orth hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, wave z j.val, ← mul_pow, ← pow_add]

private lemma moments (hz : IsPrimitiveRoot z 23) (a : Fin 11 → K)
    (h : ∀ j : Fin 23, linearized a (z ^ j.val) ^ 23 = 1) (k : Fin 23) (hk : k ≠ 0) :
    (∑ j : Fin 23, linearized a (z ^ j.val) ^ k.val) = 0 := by
  let y := fun j : Fin 23 => linearized a (z ^ j.val)
  have h1 : ∑ j, y j = 0 := by
    have hn : ∀ i : Fin 11, ¬23 ∣ 2 ^ i.val := by decide
    simpa [y, hn] using weighted hz a 0
  have h5 : ∑ j, (y j) ^ 5 = 0 := by
    have he (j : Fin 23) : (y j) ^ 5 = ∑ i : Fin 11, a i ^ 4 * (y j * (z ^ (2 ^ i.val * 4)) ^ j.val) := by
      calc
        _ = y j * (linearized a (z ^ j.val)) ^ (2 ^ 2) := by dsimp [y]; ring
        _ = _ := by
          unfold linearized
          rw [sum_pow_char_pow, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_pow, ← pow_mul, wave z j.val]
          ring
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_sum, weighted hz a]
    have hn : ∀ i l : Fin 11, ¬23 ∣ 2 ^ l.val + 2 ^ i.val * 4 := by decide
    simp only [hn, if_false, mul_zero, Finset.sum_const_zero]
  have cover : ∀ k : Fin 23, k ≠ 0 → ∃ m : Fin 11,
      k.val = 2 ^ m.val % 23 ∨ k.val = (5 * 2 ^ m.val) % 23 := by decide
  obtain ⟨m,hm|hm⟩ := cover k hk
  · change (∑ j, y j ^ k.val) = 0
    have he (j : Fin 23) : y j ^ k.val = y j ^ (2 ^ m.val) := by
      rw [hm]; exact (pow_eq_pow_mod _ (h j)).symm
    simp_rw [he]
    rw [← sum_pow_char_pow, h1, zero_pow (by positivity)]
  · change (∑ j, y j ^ k.val) = 0
    have he (j : Fin 23) : y j ^ k.val = (y j ^ 5) ^ (2 ^ m.val) := by
      rw [hm, ← pow_mul]; exact (pow_eq_pow_mod _ (h j)).symm
    simp_rw [he]
    rw [← sum_pow_char_pow, h5, zero_pow (by positivity)]

 theorem solve (hz : IsPrimitiveRoot z 23) (a : Fin 11 → K)
    (h : ∀ j : Fin 23, linearized a (z ^ j.val) ^ 23 = 1) :
    (∀ i : Fin 11, a i ^ 2048 = a i) ∧ ∃ σ : Equiv.Perm (Fin 23), ∀ j : Fin 23,
      linearized a (z ^ j.val) = z ^ (σ j).val := by
  classical
  have he (j : Fin 23) : ∃ b : Fin 23, linearized a (z ^ j.val) = z ^ b.val := by
    obtain ⟨n,hn,hh⟩ := hz.eq_pow_of_pow_eq_one (h j)
    exact ⟨⟨n,hn⟩,hh.symm⟩
  choose f hf using he
  constructor
  · intro l
    let t := 23 - (2 ^ l.val % 23)
    have hc : (∑ j : Fin 23, linearized a (z ^ j.val) * (z ^ t) ^ j.val) = a l := by
      rw [weighted hz a]
      have hn : ∀ l i : Fin 11, (23 ∣ 2 ^ i.val + (23 - 2 ^ l.val % 23)) ↔ i = l := by decide
      simp [t, hn, mul_ite]
    have hz' : z ^ 2048 = z := by simpa using pow_eq_pow_mod 2048 hz.pow_eq_one
    have hz'' : z ^ (2 ^ 11) = z := by norm_num [show (2 : ℕ)^11 = 2048 by norm_num]; exact hz'
    rw [← hc, show 2048 = 2 ^ 11 by decide, sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [hf, mul_pow, wave z (f j).val, wave (z ^ t) j.val, wave z t, hz'']
  · have sur : Function.Surjective f := by
      intro b
      by_contra! hn
      let u := z ^ (23 - b.val)
      let y := fun j : Fin 23 => linearized a (z ^ j.val)
      have hj (j : Fin 23) : (∑ k : Fin 23, (y j * u) ^ k.val) = 0 := by
        have nd : ∀ p b : Fin 23, p ≠ b → ¬23 ∣ p.val + (23 - b.val) := by decide
        dsimp [y,u]
        rw [hf, ← pow_add, orth hz, if_neg (nd _ _ (hn j))]
      have hz0 : (∑ k : Fin 23, ∑ j : Fin 23, (y j * u) ^ k.val) = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j _
        exact hj j
      have hk0 : (∑ k : Fin 23, ∑ j : Fin 23, (y j * u) ^ k.val) = 1 := by
        rw [Finset.sum_eq_single (0 : Fin 23)]
        · simpa using CharP.cast_eq_mod K 2 23
        · intro k _ hk
          simp_rw [mul_pow]
          rw [← Finset.sum_mul]
          rw [show (∑ j : Fin 23, y j ^ k.val) = 0 by simpa [y] using moments hz a h k hk]
          simp
        · norm_num
      exact zero_ne_one (hz0.symm.trans hk0)
    exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur, sur⟩, hf⟩
end MathieuAux

theorem OMA.solution : type_of% @OMA.S_mo_264513.main := by
  intro K _ _ z hz a
  refine ⟨MathieuAux.solve hz a, ?_⟩
  rintro ⟨_,σ,h⟩ j
  rw [h, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
