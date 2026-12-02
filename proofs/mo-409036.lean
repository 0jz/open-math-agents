import OMAStatements.S_mo_409036
import Mathlib

namespace OMA.P_mo_409036

open OMA.S_mo_409036
open scoped BigOperators Cardinal

private lemma prod_generating_eq {G : Type*} [AddCommGroup G] [DecidableEq G] (s : Finset G) :
    (∏ x ∈ s, (1 + Polynomial.monomial 1 (AddMonoidAlgebra.single x (1 : ℕ)))) =
      ∑ A ∈ s.powerset, Polynomial.monomial A.card (AddMonoidAlgebra.single (∑ x ∈ A, x) (1 : ℕ)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Polynomial.monomial_zero_left, ← AddMonoidAlgebra.one_def]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, add_mul, one_mul, Finset.mul_sum]
    have hmul : (∑ A ∈ s.powerset,
        Polynomial.monomial 1 (AddMonoidAlgebra.single a (1 : ℕ)) *
          Polynomial.monomial A.card (AddMonoidAlgebra.single (∑ x ∈ A, x) (1 : ℕ))) =
        ∑ A ∈ s.powerset,
          Polynomial.monomial (A.card + 1)
            (AddMonoidAlgebra.single (a + ∑ x ∈ A, x) (1 : ℕ)) := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Polynomial.monomial_mul_monomial, AddMonoidAlgebra.single_mul_single, mul_one, add_comm 1]
    rw [hmul, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hA hA'
      rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
    rw [Finset.sum_union hdisj]
    congr 1
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset G)) := by
      intro A hA B hB hab
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
      ext x
      have hx := Finset.ext_iff.mp hab x
      simp only [Finset.mem_insert] at hx
      by_cases hxa : x = a
      · subst hxa; simp [haA, haB]
      · simpa [hxa] using hx
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun A hA => ?_
    have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
    rw [Finset.card_insert_of_notMem haA, Finset.sum_insert haA]

private lemma coeff_generating {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) :
    (generating (G := G)).coeff k =
      ∑ A ∈ (Finset.univ : Finset G).powersetCard k,
        AddMonoidAlgebra.single (∑ x ∈ A, x) (1 : ℕ) := by
  unfold generating
  rw [prod_generating_eq (Finset.univ : Finset G), Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [← Finset.sum_filter, Finset.powersetCard_eq_filter]

private lemma finite_part (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Nat.card (Triples G k) = (((generating (G := G)).coeff k) ^ 3).coeff 0 := by
  classical
  set P : Finset (Finset G) := (Finset.univ : Finset G).powersetCard k
  rw [coeff_generating k, pow_succ, pow_succ, pow_one]
  simp only [Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, mul_one,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  set S : Finset (Finset G × Finset G × Finset G) :=
    (P ×ˢ (P ×ˢ P)).filter (fun p => total p = 0)
  have hcard : Nat.card (Triples G k) = S.card := by
    have heq : Triples G k ≃ {p // p ∈ S} :=
      { toFun := fun ⟨p, h1, h2, h3, ht⟩ =>
          ⟨p, Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1⟩,
              Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩,
                Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h3⟩⟩⟩, ht⟩⟩
        invFun := fun ⟨p, hp⟩ =>
          ⟨p,
            (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2,
            (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1).2,
            (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2).2,
            (Finset.mem_filter.mp hp).2⟩
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard, Finset.card_filter]
  simp only [Finset.sum_product, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => ?_
  have heq_tot : total (A, B, C) = (∑ x ∈ C, x) + (∑ x ∈ B, x) + (∑ x ∈ A, x) := by
    unfold total
    abel
  simp [heq_tot]

private lemma infinite_part (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ) :
    Cardinal.mk (Triples G k) = if k = 0 then 1 else Cardinal.mk G := by
  classical
  split_ifs with hk
  · subst hk
    letI : Unique (Triples G 0) :=
      { default := ⟨(∅, ∅, ∅), by simp [total]⟩
        uniq := fun ⟨⟨A, B, C⟩, hA, hB, hC, _⟩ => by
          ext : 1
          simp only [Finset.card_eq_zero] at hA hB hC
          simp [hA, hB, hC] }
    rw [Cardinal.mk_congr (Equiv.equivPUnit (Triples G 0)), Cardinal.mk_punit]
  · apply le_antisymm
    · have h1 : Cardinal.mk (Triples G k) ≤ Cardinal.mk (Finset G × Finset G × Finset G) :=
        Cardinal.mk_le_of_injective Subtype.val_injective
      have hfin : Cardinal.mk (Finset G) = Cardinal.mk G :=
        Cardinal.mk_finset_of_infinite G
      have hinf : ℵ₀ ≤ Cardinal.mk G := Cardinal.aleph0_le_mk G
      calc Cardinal.mk (Triples G k)
          ≤ Cardinal.mk (Finset G × Finset G × Finset G) := h1
        _ = Cardinal.mk (Finset G) * (Cardinal.mk (Finset G) * Cardinal.mk (Finset G)) := by
            simp [Cardinal.mk_prod, Cardinal.lift_id]
        _ = Cardinal.mk G * (Cardinal.mk G * Cardinal.mk G) := by rw [hfin]
        _ = Cardinal.mk G := by
            rw [Cardinal.mul_eq_self hinf, Cardinal.mul_eq_self hinf]
    · obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq G (k - 1)
      have hex : ∀ g : {x : G // x ∉ S}, ∃ h : G,
          h ∉ S ∧ -(g.1 + h + 3 • ∑ x ∈ S, x) ∉ S := by
        intro g
        set bad : Finset G := S ∪ S.image (fun u => -(u + g.1 + 3 • ∑ x ∈ S, x))
        obtain ⟨h, hh⟩ := Infinite.exists_notMem_finset bad
        refine ⟨h, fun hS => hh (Finset.mem_union_left _ hS), fun hS => hh ?_⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-(g.1 + h + 3 • ∑ x ∈ S, x), hS, ?_⟩)
        abel
      choose hfun hh1 hh2 using hex
      set emb : {x : G // x ∉ S} → Triples G k := fun g =>
        ⟨(insert g.1 S, insert (hfun g) S, insert (-(g.1 + hfun g + 3 • ∑ x ∈ S, x)) S), by
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem g.2, hScard]; omega
          · rw [Finset.card_insert_of_notMem (hh1 g), hScard]; omega
          · rw [Finset.card_insert_of_notMem (hh2 g), hScard]; omega
          · unfold total
            rw [Finset.sum_insert g.2, Finset.sum_insert (hh1 g), Finset.sum_insert (hh2 g)]
            abel⟩
      have hemb_inj : Function.Injective emb := by
        intro g1 g2 heq
        have h1 : insert g1.1 S = insert g2.1 S := congrArg (fun p => p.1.1) heq
        have hmem : g1.1 ∈ insert g2.1 S := h1 ▸ Finset.mem_insert_self g1.1 S
        rcases Finset.mem_insert.mp hmem with h | h
        · exact Subtype.ext h
        · exact absurd h g1.2
      have hmk_compl : Cardinal.mk {x : G // x ∉ S} = Cardinal.mk G := by
        have hsum : Cardinal.mk {x : G // x ∈ (S : Set G)} + Cardinal.mk {x : G // x ∉ S} =
            Cardinal.mk G := by
          have h := Cardinal.mk_congr (Equiv.sumCompl (· ∈ (S : Set G)))
          simpa [Cardinal.mk_sum, Cardinal.lift_id] using h
        have hlt : Cardinal.mk {x : G // x ∈ (S : Set G)} < ℵ₀ :=
          Cardinal.lt_aleph0_of_finite _
        have hinf : ℵ₀ ≤ Cardinal.mk G := Cardinal.aleph0_le_mk G
        have hinf_compl : ℵ₀ ≤ Cardinal.mk {x : G // x ∉ S} := by
          by_contra hnot
          have hfin_c : Cardinal.mk {x : G // x ∉ S} < ℵ₀ := lt_of_not_ge hnot
          have hadd : Cardinal.mk {x : G // x ∈ (S : Set G)} + Cardinal.mk {x : G // x ∉ S} < ℵ₀ :=
            Cardinal.add_lt_aleph0 hlt hfin_c
          rw [hsum] at hadd
          exact not_le_of_gt hadd hinf
        rw [← hsum, Cardinal.add_eq_right hinf_compl (le_trans (le_of_lt hlt) hinf_compl)]
      calc Cardinal.mk G
          = Cardinal.mk {x : G // x ∉ S} := hmk_compl.symm
        _ ≤ Cardinal.mk (Triples G k) := Cardinal.mk_le_of_injective hemb_inj

end OMA.P_mo_409036

theorem OMA.solution : type_of% @OMA.S_mo_409036.main :=
  ⟨OMA.P_mo_409036.finite_part, OMA.P_mo_409036.infinite_part⟩
