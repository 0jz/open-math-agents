import OMAStatements.S_mo_442036
import Mathlib
open Set Topology OMA.S_mo_442036
open scoped Manifold
namespace OMA
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
private lemma polyInter {P Q : Set X} (h : Poly E P) (k : Poly E Q) : Poly E (P ∩ Q) := by
  classical
  obtain ⟨p,c,W,w,s,F,f,e⟩ := h
  obtain ⟨q,d,Z,z,t,G,g,b⟩ := k
  have a := closure_mono (inter_subset_left : P ∩ Q ⊆ P)
  have a' := closure_mono (inter_subset_right : P ∩ Q ⊆ Q)
  refine ⟨p.inter q,c.of_isClosed_subset isClosed_closure a,W ∩ Z,w.inter z,subset_inter (a.trans s) (a'.trans t),F ∪ G,?_,?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact (f i hi).mono inter_subset_left
    · exact (g i hi).mono inter_subset_right
  · rw [e,b]; ext; simp only [mem_inter_iff,mem_setOf_eq,Finset.mem_union]; aesop
private lemma polyStein {P : Set X} (h : Poly E P) : SteinOpen E P := by
  classical
  obtain ⟨p,c,W,w,s,F,f,e⟩ := h
  refine ⟨p,?_⟩
  intro L hL hLP
  have pw := subset_closure.trans s
  have lt1 (i) (hi : i ∈ F) (x) (hx : x ∈ P) : ‖i x‖ < 1 := by rw [e] at hx; exact hx.2 i hi
  have bound (i) (hi : i ∈ F) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ L, ‖i x‖ < r := by
    by_cases hn : L.Nonempty
    · obtain ⟨x,hx,hm⟩ := hL.exists_isMaxOn hn (((f i hi).continuousOn.norm).mono (hLP.trans pw))
      obtain ⟨r,hr,hr'⟩ := exists_between (lt1 i hi x (hLP hx))
      exact ⟨r,lt_of_le_of_lt (norm_nonneg _) hr,hr',fun y hy => (hm hy).trans_lt hr⟩
    · exact ⟨1/2,by norm_num,by norm_num,fun x hx => (hn ⟨x,hx⟩).elim⟩
  choose r hr hr' hb using bound
  let D := {x ∈ P | ∀ i : F, ‖i.val x‖ < r i i.property}
  have dP : D ⊆ P := fun _ hx => hx.1
  have dW := (closure_mono dP).trans s
  have dc (i : F) : ContinuousOn (fun x => ‖i.val x‖) W := (f _ i.property).continuousOn.norm
  have dcl : closure D ⊆ P := by
    intro x hx
    rw [e]; refine ⟨dW hx,?_⟩
    intro i hi
    have hh := (dc ⟨i,hi⟩).continuousWithinAt (dW hx)
    have hh' := hh.mono (dP.trans pw)
    haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact (le_of_tendsto hh' (by filter_upwards [self_mem_nhdsWithin] with y hy using (hy.2 ⟨i,hi⟩).le)).trans_lt (hr' i hi)
  have op : IsOpen D := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    have ev (i : F) : ∀ᶠ y in 𝓝 x, ‖i.val y‖ < r i i.property := ((dc i).continuousWithinAt (pw hx.1) |>.continuousAt (w.mem_nhds (pw hx.1))).eventually_lt continuousAt_const (hx.2 i)
    filter_upwards [p.mem_nhds hx.1, Filter.eventually_all.mpr ev] with y hy hh using ⟨hy,hh⟩
  refine ⟨D,⟨op,c.of_isClosed_subset isClosed_closure (closure_mono dP),P,p,dcl,?_⟩,fun x hx => ⟨hLP hx,fun i => hb _ _ x hx⟩,dcl⟩
  let g (i : F) := fun x => (i.val x) / (r i i.property : ℂ)
  refine ⟨Finset.univ.image g,?_,?_⟩
  · intro j hj; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact ((f _ i.property).mono pw).div_const _
  · ext x
    change (x ∈ P ∧ ∀ i : F, ‖i.val x‖ < _) ↔ x ∈ P ∧ ∀ j ∈ Finset.univ.image g, ‖j x‖ < 1
    simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies,g,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr _ _),div_lt_one (hr _ _)]
end OMA
theorem OMA.solution : type_of% @OMA.S_mo_442036.main := by
  classical
  intro E X _ _ _ _ _ _ _ _ _hEmb hX K hK hF O hO hKO
  obtain ⟨F,hF,rfl⟩ := hF
  let K := ⋂₀ F
  obtain ⟨P,hP,kP,_⟩ := hX.2 K hK (subset_univ _)
  have ex (U : F) := (hF U U.property).2 K hK (sInter_subset_of_mem U.property)
  choose Q hQ kQ qU using ex
  let C := closure P ∩ Oᶜ
  have cC : IsCompact C := hP.2.1.inter_right hO.isClosed_compl
  have cov : C ⊆ ⋃ U : F, (closure (Q U))ᶜ := by
    intro x hx; by_contra hn
    simp only [mem_iUnion,mem_compl_iff,not_exists,not_not] at hn
    exact hx.2 (hKO (fun U hu => qU ⟨U,hu⟩ (hn ⟨U,hu⟩)))
  obtain ⟨t,ht⟩ := cC.elim_finite_subcover _ (fun i => isClosed_closure.isOpen_compl) cov
  have aux (t : Finset F) : ∃ V : Set X, Poly E V ∧ K ⊆ V ∧ V ⊆ P ∧ ∀ i ∈ t, V ⊆ Q i := by
    induction t using Finset.induction_on with
    | empty => exact ⟨P,hP,kP,Subset.rfl,by simp⟩
    | insert i t _ ih =>
      obtain ⟨V,v,kv,vp,vq⟩ := ih
      exact ⟨V ∩ Q i,OMA.polyInter v (hQ i),subset_inter kv (kQ i),inter_subset_left.trans vp,by intro j hj; rcases Finset.mem_insert.mp hj with rfl|hj; exact inter_subset_right; exact inter_subset_left.trans (vq _ hj)⟩
  obtain ⟨V,v,kv,vp,vq⟩ := aux t
  refine ⟨V,OMA.polyStein v,kv,?_⟩
  intro x hx; by_contra hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht ⟨subset_closure (vp hx),hn⟩)
  obtain ⟨hit,hi⟩ := mem_iUnion.mp hi
  exact hi (subset_closure (vq i hit hx))
