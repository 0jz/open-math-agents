import OMAStatements.S_mo_186126
import Mathlib

namespace Work
open OMA.S_mo_186126 OMA.S_mo_186126.CorridorCount OMA.S_mo_186126.CorridorGrid OMA.S_mo_186126.CorridorSampling
open scoped Classical
variable {E : Type*} [DecidableEq E]

noncomputable def fam (S : Finset (Finset E)) (r d : List E) := S.filter fun T => fits T r d

noncomputable def safe (S : Finset (Finset E)) (bs : List (List E × List E)) :=
 S.filter fun T => ∀ b ∈ bs, ¬ fits T b.1 b.2

private lemma ordinary (r c : ℕ) : ordinaryTreeCount r c = fun d => ((fam (trees r c) [] d).card : ℤ) := by
 funext d; unfold ordinaryTreeCount fam trees; congr 2; ext T; simp [fits, Finset.subset_iff]; aesop

private lemma good {r c : ℕ} : safe (trees r c) (patterns r c) = corridorFreeTrees r c := by
 classical
 ext T
 simp only [safe, corridorFreeTrees, Finset.mem_filter, and_congr_right_iff]
 intro ht
 have sub := (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)
 have adj (v w : Cell r c) : (edgeGraph T).Adj v w ↔ s(v,w) ∈ T := by
   simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
   have hg (h : s(v,w) ∈ T) : (grid r c).Adj v w := by simpa [gridEdges] using sub h
   aesop (add safe forward SimpleGraph.Adj.ne)
 have gg (v w : Cell r c) (h : s(v,w) ∈ T) : (grid r c).Adj v w := by simpa [gridEdges] using sub h
 simp only [patterns, List.forall_mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, hasCorridor, adj]
 have hp (v a b : Cell r c) : fits T (pattern v a b).1 (pattern v a b).2 ↔ ∀ w, s(v,w) ∈ T ↔ w = a ∨ w = b := by
   simp only [pattern, fits, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
   constructor
   · rintro ⟨⟨ha,hb⟩,hn⟩ w
     constructor
     · intro hw; by_contra! h; exact hn w ⟨gg v w hw,h⟩ hw
     · rintro (rfl|rfl) <;> assumption
   · intro h; exact ⟨⟨(h a).2 (Or.inl rfl),(h b).2 (Or.inr rfl)⟩,fun w hw hm => (h w).1 hm |>.elim hw.2.1 hw.2.2⟩
 simp only [hp]; constructor
 · intro h ⟨v,a,b,ho,hw⟩; exact h (v,a,b) ho hw
 · intro h t ho hw; exact h ⟨_,_,_,ho,hw⟩

private lemma split (S : Finset (Finset E)) (r d : List E) (e : E) :
 (fam S r d).card = (fam S r (e::d)).card + (fam S (e::r) d).card := by
 classical
 have h := Finset.card_filter_add_card_filter_not (s := fam S r d) (fun T => e ∉ T)
 have a : (fam S r d).filter (fun T => e ∉ T) = fam S r (e::d) := by
   ext T
   unfold fam
   rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
   simp only [fits, List.forall_mem_cons]; tauto
 have b : (fam S r d).filter (fun T => ¬ e ∉ T) = fam S (e::r) d := by
   ext T
   unfold fam
   rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
   simp only [fits, List.forall_mem_cons]; tauto
 rw [a,b] at h; omega

private lemma forced (S : Finset (Finset E)) (r d : List E) :
 force (fun d => ((fam S [] d).card : ℤ)) r d = (fam S r d).card := by
 induction r generalizing d with
 | nil => rfl
 | cons e r ih => simp only [force, ih]; have h := split S r d e; omega

private lemma avoided (S : Finset (Finset E)) (bs : List (List E × List E)) (r d : List E) :
 avoid (fun d => ((fam S [] d).card : ℤ)) bs r d = (fam (safe S bs) r d).card := by
 classical
 induction bs generalizing r d with
 | nil => simpa [avoid, safe] using forced S r d
 | cons b bs ih =>
   simp only [avoid, ih]
   have h := Finset.card_filter_add_card_filter_not (s := fam (safe S bs) r d) (fun T => fits T b.1 b.2)
   have a : (fam (safe S bs) r d).filter (fun T => fits T b.1 b.2) = fam (safe S bs) (b.1 ++ r) (b.2 ++ d) := by ext T; unfold fam; rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]; simp only [fits,List.forall_mem_append]; tauto
   have z : (fam (safe S bs) r d).filter (fun T => ¬ fits T b.1 b.2) = fam (safe S (b::bs)) r d := by ext T; unfold fam safe; simp only [Finset.mem_filter]; simp only [List.forall_mem_cons]; tauto
   rw [a,z] at h; omega

private lemma counted (r c : ℕ) (a d : List (Edge r c)) : corridorCount r c a d = (fam (corridorFreeTrees r c) a d).card := by
 unfold corridorCount; rw [ordinary, avoided, good]

private lemma ranks (S : Finset (Finset E)) (es r d : List E) (T : Finset E) (ht : T ∈ fam S r d)
 (hc : ∀ e ∈ T, e ∈ r ∨ e ∈ es) : ∃ i < (fam S r d).card, decode (fun a b => (fam S a b).card) es r d i = T := by
 classical
 induction es generalizing r d with
 | nil =>
   refine ⟨0, Finset.card_pos.mpr ⟨_,ht⟩, ?_⟩
   ext e; simp only [decode,List.mem_toFinset]; have hf := (Finset.mem_filter.mp ht).2; constructor
   · exact hf.1 e
   · simpa using hc e
 | cons e es ih =>
   have hf := (Finset.mem_filter.mp ht)
   have hs := split S r d e
   by_cases he : e ∈ T
   · have hm : T ∈ fam S (e::r) d := by simpa [fam, fits, hf.1, he] using hf.2
     obtain ⟨j,hj,hv⟩ := ih (e::r) d hm (by intro x hx; specialize hc x hx; simp_all; tauto)
     refine ⟨(fam S r (e::d)).card + j, by omega, ?_⟩
     simpa [decode] using hv
   · have hm : T ∈ fam S r (e::d) := by simpa [fam,fits,hf.1,he] using hf.2
     obtain ⟨j,hj,hv⟩ := ih r (e::d) hm (by intro x hx; specialize hc x hx; simp_all; aesop)
     exact ⟨j, by omega, by simpa [decode,hj] using hv⟩



end Work

open Work OMA.S_mo_186126.CorridorCount OMA.S_mo_186126.CorridorGrid OMA.S_mo_186126.CorridorSampling

theorem OMA.solution : type_of% @OMA.S_mo_186126.main := by
 classical
 intro r c
 refine ⟨Work.counted r c, ?_⟩
 let S := corridorFreeTrees r c
 let f := fun i : Fin S.card => decode (fun a b => (Work.fam S a b).card) (gridEdges r c).toList [] [] i.val
 have hr (T : ↥S) : ∃ i, f i = T.val := by
   obtain ⟨j,hj,hv⟩ := Work.ranks S (gridEdges r c).toList [] [] T.val (by simpa [Work.fam,fits] using T.property) (by intro e he; simp only [List.not_mem_nil,false_or,Finset.mem_toList]; exact (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp T.property).1).1) he)
   exact ⟨⟨j,by simpa [Work.fam,fits] using hj⟩,hv⟩
 choose g hg using hr
 have inj : Function.Injective g := fun a b h => Subtype.ext ((hg a).symm.trans ((congrArg f h).trans (hg b)))
 let B := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨inj, by simp⟩)
 refine ⟨B.symm, ?_⟩
 intro i
 simp only [Work.counted, Int.toNat_natCast]
 have h := hg (B.symm i)
 change f (B (B.symm i)) = _ at h
 simpa using h.symm

 namespace Work

end Work
