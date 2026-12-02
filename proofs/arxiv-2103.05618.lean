import OMAStatements.S_arxiv_2103_05618
import Mathlib
open MvPolynomial OMA.S_arxiv_2103_05618
private lemma degSub {K A B : Type} [Field K] (g : A → MvPolynomial B K) (hg : ∀ a, (g a).totalDegree ≤ 1) (f : MvPolynomial A K) : (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun a ha => (totalDegree_pow _ _).trans ?_) (le_totalDegree hm)
  simpa using Nat.mul_le_mul_left (m a) (hg a)
private lemma boundDim (K : Type) [Field K] (n d : ℕ) : Module.finrank K (restrictTotalDegree (Fin n) K d) ≤ (n+d).choose d := by
  classical
  let S := {m : Fin n →₀ ℕ // m.sum (fun _ e => e) ≤ d}
  let E : restrictTotalDegree (Fin n) K d →ₗ[K] (S → K) := LinearMap.pi fun m => (lcoeff K m.val).comp (restrictTotalDegree (Fin n) K d).subtype
  have inj : Function.Injective E := by
    intro a b h
    apply Subtype.ext
    ext m
    by_cases hm : m.sum (fun _ e => e) ≤ d
    · exact congrFun h (⟨m, hm⟩ : S)
    · have hz (p : restrictTotalDegree (Fin n) K d) : coeff m p.val = 0 := by
        by_contra hn
        exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans ((mem_restrictTotalDegree _ _ _).mp p.property))
      rw [hz a, hz b]
  let G (m : S) : Sym (Option (Fin n)) d := ⟨m.1.toMultiset.map some + Multiset.replicate (d - m.1.toMultiset.card) none, by simp [Finsupp.card_toMultiset]; exact Nat.add_sub_of_le m.2⟩
  have hG : Function.Injective G := by
    intro a b h
    apply Subtype.ext
    ext i
    have := congrArg (fun z : Sym (Option (Fin n)) d => z.val.count (some i)) h
    simpa [G, Multiset.count_map_eq_count', Option.some_injective, Multiset.count_replicate] using this
  letI := Fintype.ofInjective G hG
  refine (LinearMap.finrank_le_finrank_of_injective inj).trans ?_
  rw [Module.finrank_pi]
  simpa [Sym.card_sym_eq_choose, Nat.add_comm, Nat.add_assoc] using Fintype.card_le_of_injective G hG

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_05618.main := by
  classical
  intro K _ n r d V hV f hf i
  let L : restrictTotalDegree (Fin n) K d →ₗ[K] (V → K) := LinearMap.pi fun x => (aeval x.val).toLinearMap.comp (restrictTotalDegree (Fin n) K d).subtype
  have h : Submodule.span K (Set.range (flatteningColumn (V := V) f i)) ≤ L.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    let g : Fin (r+1) × Fin n → MvPolynomial (Fin n) K := fun p => i.insertNth (α := fun _ => MvPolynomial (Fin n) K) (X p.2) (fun j => C ((y j).val p.2)) p.1
    refine ⟨⟨aeval g f, (mem_restrictTotalDegree _ _ _).mpr ((degSub _ ?_ _).trans hf)⟩, ?_⟩
    · rintro ⟨j,k⟩; induction j using i.succAboveCases <;> simp [g]
    · funext x
      change aeval x.val (aeval g f) = aeval _ f
      change ((aeval x.val).comp (aeval g)) f = _
      congr 1
      ext ⟨j,k⟩
      induction j using i.succAboveCases <;> simp [g]
  exact (Submodule.finrank_mono h).trans ((LinearMap.finrank_range_le L).trans (boundDim K n d))
