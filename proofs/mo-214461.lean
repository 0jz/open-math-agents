import OMAStatements.S_mo_214461

namespace OMA.S_mo_214461

open scoped BigOperators

variable {N p : ℕ}

lemma inventory_erase (family : Fin N → Fin p) (A : Finset (Fin N))
    (x : Fin N) (hx : x ∈ A) :
    inventory (A.erase x) family = fun j =>
      if j = family x then inventory A family j - 1 else inventory A family j := by
  funext j
  unfold inventory
  rw [Finset.filter_erase]
  by_cases h : j = family x
  · subst j
    have hm : x ∈ A.filter (fun y => family y = family x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
    rw [if_pos rfl, Finset.card_erase_of_mem hm]
  · rw [if_neg h, Finset.erase_eq_of_notMem]
    simp [Ne.symm h]

lemma changes_cons_iff (family : Fin N → Fin p) (i : Fin p) (x : Fin N)
    (w : List (Fin N)) (s : ℤ) :
    changes family i (x :: w) = s ↔
      changes family (family x) w = s - (if i = family x then 0 else 1) := by
  rw [changes, add_comm, eq_sub_iff_add_eq]

lemma count_words (family : Fin N → Fin p) (k : ℕ) (A : Finset (Fin N))
    (i : Fin p) (s : ℤ) :
    ((words k A).filter (fun w => changes family i w = s)).card =
      count k (inventory A family) i s := by
  induction k generalizing A i s with
  | zero =>
    by_cases h : s = 0
    · subst s
      have he : (words 0 A).filter (fun w => changes family i w = 0) = {[]} := by
        ext w
        simp only [words, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.left, fun hw => ⟨hw, by subst w; rfl⟩⟩
      simp [he, count]
    · simp [words, changes, count, h, Ne.symm h]
  | succ k ih =>
    let C := fun x : Fin N => ((words k (A.erase x)).filter (fun w =>
      changes family (family x) w = s - (if i = family x then 0 else 1))).image (List.cons x)
    have split : (words (k + 1) A).filter (fun w => changes family i w = s) =
        A.biUnion C := by
      ext w
      simp only [words, C, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, v, hv, rfl⟩, hs⟩
        exact ⟨x, hx, v, ⟨hv, (changes_cons_iff family i x v s).mp hs⟩, rfl⟩
      · rintro ⟨x, hx, v, ⟨hv, hs⟩, rfl⟩
        exact ⟨⟨x, hx, v, hv, rfl⟩, (changes_cons_iff family i x v s).mpr hs⟩
    have hd : (A : Set (Fin N)).PairwiseDisjoint C := by
      intro x _ y _ hxy
      apply Finset.disjoint_left.mpr
      intro w hx hy
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hx
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hy
      exact hxy (List.cons.inj (hv.trans hu.symm)).1
    let g := fun j : Fin p => count k (fun t => if t = j then inventory A family t - 1
      else inventory A family t) j (s - (if i = j then 0 else 1))
    rw [split, Finset.card_biUnion hd, count]
    change (∑ x ∈ A, (C x).card) = ∑ j : Fin p, inventory A family j * g j
    calc
      _ = ∑ x ∈ A, g (family x) := by
        apply Finset.sum_congr rfl
        intro x hx
        dsimp only [C, g]
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih,
          inventory_erase family A x hx]
      _ = _ := by
        rw [← Finset.sum_fiberwise' A family g]
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_const_nat (fun _ _ => rfl)

end OMA.S_mo_214461

open OMA.S_mo_214461 in
theorem OMA.solution : type_of% @OMA.S_mo_214461.main := by
  intro N p q s family first _
  cases q with
  | zero => simp [words]
  | succ k =>
    have h : (words (k + 1) Finset.univ).filter (fun w =>
        w.head? = some first ∧ changes family (family first) w = (s : ℤ)) =
        ((words k (Finset.univ.erase first)).filter (fun w =>
          changes family (family first) w = (s : ℤ))).image (List.cons first) := by
      ext w
      simp only [words, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, _, v, hv, rfl⟩, hx, hs⟩
        have he : x = first := Option.some.inj hx
        subst x
        exact ⟨v, ⟨hv, by simpa [changes] using hs⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hs⟩, rfl⟩
        exact ⟨⟨first, Finset.mem_univ _, v, hv, rfl⟩, rfl, by simpa [changes] using hs⟩
    rw [h, Finset.card_image_of_injective _ (fun _ _ he => (List.cons.inj he).2), count_words]
