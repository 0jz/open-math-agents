import OMAStatements.S_mo_451943
import Mathlib

open Set OMA.S_mo_451943

private def relS {α : Type} (s t : Set α) : Prop := ∃ u : Finset α, ∀ x, x ∉ u → (x ∈ s ↔ x ∈ t)

private noncomputable def repS {α : Type} (s : Set α) := (Quot.mk relS s).out

private lemma closeS {α : Type} (s : Set α) : relS s (repS s) := by
  classical
  let R : Setoid (Set α) := ⟨relS, ⟨fun _ => ⟨∅, by simp⟩, by rintro a b ⟨u,h⟩; exact ⟨u,fun x hx => (h x hx).symm⟩, by rintro a b c ⟨u,h⟩ ⟨v,k⟩; exact ⟨u ∪ v, fun x hx => (h x (by aesop)).trans (k x (by aesop))⟩⟩⟩
  apply @Quotient.exact _ R
  exact (Quot.out_eq _).symm

private def diffS {α : Type} (s : Set α) := {x | ¬ (x ∈ s ↔ x ∈ repS s)}

private lemma finS {α : Type} (s : Set α) : (diffS s).Finite := by
  obtain ⟨u,h⟩ := closeS s
  exact u.finite_toSet.subset (fun x hx => Classical.byContradiction (fun hn => hx (h x hn)))

theorem OMA.solution : type_of% @OMA.S_mo_451943.main := by
  classical
  intro α A hA
  let S := {s ∈ Big A | Even (diffS s).ncard}
  refine ⟨S, fun _ h => h.1, ?_⟩
  intro B hB hm
  obtain ⟨hBA, ⟨e⟩⟩ := hB
  haveI : Infinite A := hA.to_subtype
  haveI : Infinite B := Infinite.of_injective e.symm e.symm.injective
  obtain ⟨b,hb⟩ := (Set.infinite_coe_iff.mp (inferInstance : Infinite B)).nonempty
  let C := B \ {b}
  have hCB : C ⊆ B := diff_subset
  have hC : C ∈ Big A := by
    refine ⟨hCB.trans hBA, ?_⟩
    apply Cardinal.eq.mp
    rw [← Cardinal.mk_congr e]
    have hi := (Set.infinite_coe_iff.mp (inferInstance : Infinite B)).diff (Set.finite_singleton b)
    haveI : Infinite C := hi.to_subtype
    have he := Cardinal.mk_sdiff_add_mk (Set.singleton_subset_iff.mpr hb)
    rw [Cardinal.mk_singleton] at he
    change Cardinal.mk C + 1 = Cardinal.mk B at he
    rwa [Cardinal.add_one_eq (Cardinal.aleph0_le_mk C)] at he
  have hr : repS C = repS B := congrArg Quot.out (Quot.sound (r := relS) (a := C) (b := B) ⟨{b}, by simp [C]; aesop⟩)
  have hh : Even (diffS C).ncard ↔ Even (diffS B).ncard := by
    rcases hm with hn | hy
    · have n₁ := hn B Subset.rfl
      have n₂ := hn C hCB
      change ¬ (_ ∧ _) at n₁ n₂
      tauto
    · exact iff_of_true (hy C hCB hC).2 (hy B Subset.rfl ⟨hBA,⟨e⟩⟩).2
  by_cases h : b ∈ repS B
  · have eq : diffS C = insert b (diffS B) := by ext x; by_cases hx : x = b <;> simp_all [diffS,C,Set.ext_iff]
    have hn : b ∉ diffS B := by simp [diffS,h,hb]
    rw [eq, Set.ncard_insert_of_notMem hn (finS B), Nat.even_add_one] at hh
    tauto
  · have eq : diffS B = insert b (diffS C) := by ext x; by_cases hx : x = b <;> simp_all [diffS,C,Set.ext_iff]
    have hn : b ∉ diffS C := by simp [diffS,hr,C,h]
    rw [eq, Set.ncard_insert_of_notMem hn (finS C), Nat.even_add_one] at hh
    tauto
