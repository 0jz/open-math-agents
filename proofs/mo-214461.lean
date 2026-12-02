import OMAStatements.S_mo_214461
import Mathlib

namespace OMA.W223e
open OMA.S_mo_214461

theorem inv_erase {N p : ℕ} (family : Fin N → Fin p) (A : Finset (Fin N)) (x : Fin N)
    (hx : x ∈ A) :
    inventory (A.erase x) family =
      fun t => if t = family x then inventory A family t - 1 else inventory A family t := by
  funext t
  unfold inventory
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem]
    rw [Finset.mem_filter]; exact ⟨hx, h.symm⟩
  · rw [Finset.erase_eq_of_notMem]
    rw [Finset.mem_filter]; rintro ⟨-, h2⟩; exact h h2.symm

theorem gen {N p : ℕ} (family : Fin N → Fin p) : ∀ (k : ℕ) (A : Finset (Fin N)) (i : Fin p)
    (s : ℤ), ((words k A).filter (fun w => changes family i w = s)).card =
      count k (inventory A family) i s := by
  intro k
  induction k with
  | zero =>
    intro A i s
    simp only [words, count]
    by_cases hs : s = 0
    · subst hs
      have ht : ∀ w ∈ ({[]} : Finset (List (Fin N))), changes family i w = 0 := by
        intro w hw
        rw [Finset.mem_singleton] at hw
        subst hw
        rfl
      rw [if_pos rfl, Finset.filter_true_of_mem ht]
      rfl
    · rw [if_neg hs]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw
      rw [Finset.mem_singleton] at hw
      subst hw
      exact fun h => hs (h.symm.trans rfl)
  | succ k ih =>
    intro A i s
    simp only [words, count]
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · have hterm : ∀ x ∈ A, (Finset.filter (fun w => changes family i w = s)
          (Finset.image (List.cons x) (words k (A.erase x)))).card =
          count k (inventory (A.erase x) family) (family x)
            (s - if i = family x then 0 else 1) := by
        intro x hx
        rw [Finset.filter_image, Finset.card_image_of_injective _ (List.cons_injective)]
        rw [← ih (A.erase x) (family x) (s - if i = family x then 0 else 1)]
        congr 1
        apply Finset.filter_congr
        intro w _
        simp only [changes]
        constructor
        · intro h; rw [← h]; ring
        · intro h; rw [h]; ring
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_fiberwise A family]
      apply Finset.sum_congr rfl
      intro j _
      have hc : ∀ x ∈ A.filter (fun x => family x = j),
          count k (inventory (A.erase x) family) (family x)
            (s - if i = family x then 0 else 1) =
          count k (fun t => if t = j then inventory A family t - 1 else inventory A family t) j
            (s - if i = j then 0 else 1) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [inv_erase family A x hx.1, hx.2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
      rfl
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter, Finset.mem_image] at hw1 hw2
      obtain ⟨⟨a, -, rfl⟩, -⟩ := hw1
      obtain ⟨⟨b, -, hb⟩, -⟩ := hw2
      exact hxy (List.cons.inj hb).1.symm

theorem aux :
    ∀ (N p q s : ℕ) (family : Fin N → Fin p) (first : Fin N), q ≤ N →
      ((words q Finset.univ).filter (fun w =>
        w.head? = some first ∧ changes family (family first) w = (s : ℤ))).card =
      (match q with
       | 0 => 0
       | k + 1 => count k (inventory (Finset.univ.erase first) family) (family first) s) := by
  intro N p q s family first _
  cases q with
  | zero =>
    simp [words]
  | succ k =>
    show _ = count k _ _ _
    rw [← gen family k (Finset.univ.erase first) (family first) s]
    refine Eq.trans ?_ (Finset.card_image_of_injective _ (List.cons_injective (a := first)))
    congr 1
    ext w
    simp only [words, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨x, w', hw', hw⟩, hh, hc⟩
      subst hw
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      refine ⟨w', ⟨hw', ?_⟩, rfl⟩
      simpa [changes] using hc
    · rintro ⟨w', ⟨hw', hc⟩, hw⟩
      subst hw
      refine ⟨⟨first, w', hw', rfl⟩, rfl, ?_⟩
      simpa [changes] using hc

end OMA.W223e

theorem OMA.solution : type_of% @OMA.S_mo_214461.main := OMA.W223e.aux
