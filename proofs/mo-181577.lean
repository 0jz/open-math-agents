import OMAStatements.S_mo_181577
import Mathlib

open OMA.S_mo_181577 Finset Polynomial

private lemma shellSize {F : Type} [Fintype F] [DecidableEq F] {n : ℕ} (r : Fin n → F) (e : ℕ) :
    (univ.filter (fun x : Fin n → F => hammingDist x r = e)).card = n.choose e * (Fintype.card F - 1)^e := by
  classical
  let supp := fun x : Fin n → F => univ.filter (fun i => x i ≠ r i)
  let fiber := fun s : Finset (Fin n) => Fintype.piFinset (fun i => if i ∈ s then univ.erase (r i) else {r i})
  have hf (s : Finset (Fin n)) (x : Fin n → F) : x ∈ fiber s ↔ supp x = s := by
    simp only [fiber, Fintype.mem_piFinset]
    constructor
    · intro h
      ext i
      specialize h i
      by_cases hi : i ∈ s <;> simpa [supp, hi] using h
    · intro h i
      rw [← h]
      by_cases hi : x i = r i <;> simp [supp, hi]
  have hc (s : Finset (Fin n)) : (fiber s).card = (Fintype.card F - 1)^s.card := by
    simp only [fiber, Fintype.card_piFinset]
    simp [apply_ite]
  have he : univ.filter (fun x : Fin n → F => hammingDist x r = e) = (univ.powersetCard e).biUnion fiber := by
    ext x
    simp [hf, supp, hammingDist]
  rw [he, card_biUnion]
  · simp only [hc]
    calc
      _ = ∑ _s ∈ (univ : Finset (Fin n)).powersetCard e, (Fintype.card F - 1)^e := by
        apply sum_congr rfl
        intro s hs
        rw [(mem_powersetCard.mp hs).2]
      _ = _ := by simp
  · intro a ha b hb hab
    exact Finset.disjoint_left.mpr (fun _ hx hy => hab (((hf a _).mp hx).symm.trans ((hf b _).mp hy)))

private lemma ballSize {F : Type} [Fintype F] [DecidableEq F] {n : ℕ} (r : Fin n → F) (e : ℕ) :
    (univ.filter (fun x : Fin n → F => hammingDist x r ≤ e)).card = ∑ i ∈ range (e+1), n.choose i * (Fintype.card F - 1)^i := by
  classical
  let b := fun i => univ.filter (fun x : Fin n → F => hammingDist x r = i)
  have he : univ.filter (fun x : Fin n → F => hammingDist x r ≤ e) = (range (e+1)).biUnion b := by
    ext x
    simp [b]
  rw [he, card_biUnion]
  · exact sum_congr rfl fun i _ => shellSize r i
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hij ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

private lemma ncardFilter {A : Type} [Fintype A] (s : Set A) [DecidablePred (· ∈ s)] : s.ncard = (univ.filter (fun x => x ∈ s)).card := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext
  simp

private lemma numPairs {A : Type} [Fintype A] (C : Set A) (P : A → A → Prop) [DecidableRel P] (v : ℕ)
    (h : ∀ c, (univ.filter (fun r => P c r)).card = v) :
    (∑ r : A, Set.ncard {c : A | c ∈ C ∧ P c r}) = C.ncard * v := by
  classical
  simp only [ncardFilter, Finset.card_filter, Set.mem_setOf_eq]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply sum_congr rfl
  intro c hc
  by_cases hm : c ∈ C
  · have hr := h c
    rw [Finset.card_filter] at hr
    simp only [hm, true_and, if_true, one_mul]
    exact hr
  · simp [hm]

private lemma codeSize {F : Type} [Field F] [Fintype F] (n k : ℕ) (α : Fin n → F) (hα : Function.Injective α) (hk : k+1 ≤ n) :
    (RS n k α).ncard = (Fintype.card F)^(k+1) := by
  classical
  let ev := fun p : degreeLT F (k+1) => fun i => p.val.eval (α i)
  have he : RS n k α = Set.range ev := by
    ext c
    constructor
    · rintro ⟨p, hp, hc⟩
      exact ⟨⟨p, mem_degreeLT.mpr hp⟩, (funext hc).symm⟩
    · rintro ⟨p,rfl⟩
      exact ⟨p, mem_degreeLT.mp p.property, fun _ => rfl⟩
  have hinj : Function.Injective ev := by
    intro p q hpq
    apply Subtype.ext
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (univ : Finset (Fin n)) hα.injOn
    · apply lt_of_lt_of_le (mem_degreeLT.mp p.property)
      exact_mod_cast (show k+1 ≤ (univ : Finset (Fin n)).card by simpa using hk)
    · apply lt_of_lt_of_le (mem_degreeLT.mp q.property)
      exact_mod_cast (show k+1 ≤ (univ : Finset (Fin n)).card by simpa using hk)
    · exact fun i _ => congrFun hpq i
  rw [he, Set.ncard_range_of_injective hinj]
  rw [Nat.card_congr (Polynomial.degreeLTEquiv F (k+1)).toEquiv]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  classical
  intro F _ _ _ n k e α hα hk
  have hc := codeSize n k α hα hk
  have hcard : 1 ≤ Fintype.card F := Fintype.card_pos
  constructor
  · have hh := numPairs (RS n k α) (fun c r => hammingDist c r ≤ e) _ (fun c => by simpa only [hammingDist_comm c] using ballSize c e)
    rw [hc] at hh
    have hh' := congrArg (fun z : ℕ => (z : ℚ)) hh
    norm_num [Nat.cast_sub hcard] at hh'
    rw [hh']
  · have hh := numPairs (RS n k α) (fun c r => hammingDist c r = e) _ (fun c => by simpa only [hammingDist_comm c] using shellSize c e)
    rw [hc] at hh
    have hh' := congrArg (fun z : ℕ => (z : ℚ)) hh
    norm_num [Nat.cast_sub hcard] at hh'
    rw [hh']
