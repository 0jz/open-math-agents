import OMAStatements.S_mo_203462
import Mathlib

namespace OMA.W295

open MvPolynomial

theorem lin (K : Type) [Field K] (p q : Fin 3 → K) (h : ∀ c : K, p ≠ c • q) :
    ∃ L : MvPolynomial (Fin 3) K, L.IsHomogeneous 1 ∧ eval q L = 0 ∧ eval p L ≠ 0 := by
  have hp : p ∉ Submodule.span K {q} := by
    intro hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    exact h c hc.symm
  obtain ⟨f, hfp, hle⟩ := Submodule.exists_le_ker_of_notMem hp
  have hfq : f q = 0 := hle (Submodule.mem_span_singleton_self q)
  have hev : ∀ v : Fin 3 → K, eval v (∑ k, C (f (Pi.single k 1)) * X k) = f v := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    simp only [map_sum, map_mul, eval_C, eval_X, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  refine ⟨∑ k, C (f (Pi.single k 1)) * X k, ?_, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro k _
    exact (isHomogeneous_X K k).C_mul _
  · rw [hev]; exact hfq
  · rw [hev]; exact hfp

end OMA.W295

theorem OMA.solution : type_of% @OMA.S_mo_203462.main := by
  classical
  intro K _ d m hm p hp0 hpp y
  have h1 : ∀ i j : Fin m, i ≠ j → ∃ L : MvPolynomial (Fin 3) K,
      L.IsHomogeneous 1 ∧ MvPolynomial.eval (p j) L = 0 ∧ MvPolynomial.eval (p i) L ≠ 0 :=
    fun i j hij => OMA.W295.lin K (p i) (p j) (hpp i j hij)
  have h2 : ∀ i : Fin m, ∃ L : MvPolynomial (Fin 3) K,
      L.IsHomogeneous 1 ∧ MvPolynomial.eval (0 : Fin 3 → K) L = 0 ∧ MvPolynomial.eval (p i) L ≠ 0 :=
    fun i => OMA.W295.lin K (p i) 0 (fun c => by simpa using hp0 i)
  choose! L hLh hL0 hLne using h1
  choose L' hL'h _ hL'ne using h2
  let G : Fin m → MvPolynomial (Fin 3) K := fun i =>
    (∏ j ∈ Finset.univ.erase i, L i j) * (L' i) ^ (d + 1 - m)
  have hGh : ∀ i, (G i).IsHomogeneous d := by
    intro i
    have a := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase i) (L i) (fun _ => 1)
      (fun j hj => hLh i j (Finset.ne_of_mem_erase hj).symm)
    have b := (hL'h i).pow (d + 1 - m)
    have c := a.mul b
    have e : (∑ j ∈ Finset.univ.erase i, 1) + 1 * (d + 1 - m) = d := by
      have hm1 : 1 ≤ m := Nat.one_le_of_lt i.2 |>.trans (le_refl _) |> fun h => by omega
      simp [Finset.card_erase_of_mem]
      omega
    rw [e] at c
    exact c
  have hGii : ∀ i, MvPolynomial.eval (p i) (G i) ≠ 0 := by
    intro i
    simp only [G, map_mul, map_prod, map_pow]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => hLne i j (Finset.ne_of_mem_erase hj).symm)
      (pow_ne_zero _ (hL'ne i))
  have hGik : ∀ i k, i ≠ k → MvPolynomial.eval (p k) (G i) = 0 := by
    intro i k hik
    simp only [G, map_mul, map_prod, map_pow]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩) (hL0 i k hik), zero_mul]
  refine ⟨∑ i, MvPolynomial.C (y i / MvPolynomial.eval (p i) (G i)) * G i, ?_, ?_⟩
  · apply MvPolynomial.IsHomogeneous.sum
    intro i _
    exact (hGh i).C_mul _
  · intro k
    rw [map_sum, Finset.sum_eq_single k]
    · simp only [map_mul, MvPolynomial.eval_C]
      exact div_mul_cancel₀ _ (hGii k)
    · intro i _ hik
      simp only [map_mul, hGik i k hik, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
