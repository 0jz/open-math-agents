import OMAStatements.S_mo_409036
import Mathlib

open OMA.S_mo_409036

namespace OMAaux

lemma prod_mon {G : Type} [AddCommGroup G] [DecidableEq G] (t : Finset G) :
    ∏ i ∈ t, (Polynomial.monomial 1 (AddMonoidAlgebra.single i (1 : ℕ)) :
        Polynomial (AddMonoidAlgebra ℕ G)) =
      Polynomial.monomial t.card (AddMonoidAlgebra.single (∑ i ∈ t, i) 1) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Finset.sum_empty]
    rw [← AddMonoidAlgebra.one_def, Polynomial.monomial_zero_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Polynomial.monomial_mul_monomial,
      AddMonoidAlgebra.single_mul_single, Finset.card_insert_of_notMem ha, Finset.sum_insert ha,
      add_comm 1 s.card, mul_one]

lemma gen_coeff {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) :
    (generating (G := G)).coeff k =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset G),
        AddMonoidAlgebra.single (∑ x ∈ S, x) (1 : ℕ) := by
  have h : (generating (G := G)) = ∑ S ∈ (Finset.univ : Finset G).powerset,
      ∏ i ∈ S, (Polynomial.monomial 1 (AddMonoidAlgebra.single i (1 : ℕ)) :
        Polynomial (AddMonoidAlgebra ℕ G)) := Finset.prod_one_add _
  rw [h, Polynomial.finsetSum_coeff]
  simp only [prod_mon, Polynomial.coeff_monomial]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext S
  simp [Finset.mem_powersetCard]

lemma cube {G : Type} [AddCommGroup G] [DecidableEq G] (P : Finset (Finset G)) :
    (∑ S ∈ P, AddMonoidAlgebra.single (∑ x ∈ S, x) (1 : ℕ)) ^ 3 =
      ∑ p ∈ P ×ˢ P ×ˢ P, AddMonoidAlgebra.single (total p) (1 : ℕ) := by
  simp only [Finset.sum_product, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum,
    AddMonoidAlgebra.single_mul_single, total, mul_one]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  congr 1
  abel

lemma finite_part (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Nat.card (Triples G k) = (((generating (G := G)).coeff k) ^ 3).coeff 0 := by
  classical
  rw [gen_coeff, cube, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_boole, Nat.cast_id, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro p
  simp [Finset.mem_powersetCard, and_assoc]

lemma infinite_part (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ) :
    Cardinal.mk (Triples G k) = if k = 0 then 1 else Cardinal.mk G := by
  classical
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    have : Nonempty (Triples G 0) := ⟨⟨(∅, ∅, ∅), by simp [total]⟩⟩
    have : Subsingleton (Triples G 0) := by
      refine ⟨fun p q => Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
      · exact (Finset.card_eq_zero.mp p.2.1).trans (Finset.card_eq_zero.mp q.2.1).symm
      · exact (Finset.card_eq_zero.mp p.2.2.1).trans (Finset.card_eq_zero.mp q.2.2.1).symm
      · exact (Finset.card_eq_zero.mp p.2.2.2.1).trans (Finset.card_eq_zero.mp q.2.2.2.1).symm
    exact Cardinal.mk_eq_one _
  · rw [if_neg hk]
    apply le_antisymm
    · refine (Cardinal.mk_subtype_le _).trans ?_
      have h1 : Cardinal.mk (Finset G) = Cardinal.mk G := Cardinal.mk_finset_of_infinite G
      have h2 : Cardinal.mk G * Cardinal.mk G = Cardinal.mk G :=
        Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G)
      simp only [Cardinal.mk_prod, Cardinal.lift_id, h1, h2, le_refl]
    · obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq G (k - 1)
      set t : G := ∑ x ∈ T, x with ht
      have key : ∀ x : ((↑T : Set G)ᶜ : Set G), ∃ q : Triples G k, q.1.1 = insert x.1 T := by
        rintro ⟨x, hx⟩
        have hx' : x ∉ T := fun h => hx (Finset.mem_coe.mpr h)
        obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
          (T ∪ T.image (fun w => -(x + t) - t - t - w))
        rw [Finset.mem_union, not_or] at hy
        obtain ⟨hy1, hy2⟩ := hy
        have hz : -(x + t) - (y + t) - t ∉ T := by
          intro hz
          apply hy2
          rw [Finset.mem_image]
          exact ⟨_, hz, by abel⟩
        refine ⟨⟨(insert x T, insert y T, insert (-(x + t) - (y + t) - t) T), ?_, ?_, ?_, ?_⟩, rfl⟩
        · simp only [Finset.card_insert_of_notMem hx', hT]; omega
        · simp only [Finset.card_insert_of_notMem hy1, hT]; omega
        · simp only [Finset.card_insert_of_notMem hz, hT]; omega
        · simp only [total, Finset.sum_insert hx', Finset.sum_insert hy1, Finset.sum_insert hz,
            ← ht]
          abel
      choose f hf using key
      rw [← Cardinal.mk_compl_finset_of_infinite T]
      refine Cardinal.mk_le_of_injective (f := f) ?_
      intro x1 x2 h
      have h1 : insert x1.1 T = insert x2.1 T := by rw [← hf x1, ← hf x2, h]
      have hx1 : x1.1 ∉ T := fun h => x1.2 (Finset.mem_coe.mpr h)
      have : x1.1 ∈ insert x2.1 T := by rw [← h1]; exact Finset.mem_insert_self _ _
      rw [Finset.mem_insert] at this
      exact Subtype.ext (this.resolve_right hx1)

end OMAaux

theorem OMA.solution : type_of% @OMA.S_mo_409036.main := by
  exact ⟨fun G _ _ k => OMAaux.finite_part G k, fun G _ _ k => OMAaux.infinite_part G k⟩
