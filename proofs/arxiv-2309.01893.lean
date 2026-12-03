import OMAStatements.S_arxiv_2309_01893
import Mathlib
open Set
private lemma liftExists {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {g k : ℝ → ℝ} (hg : ContinuousOn g (Icc c d)) (hk : StrictMonoOn k (Icc a b) ∨ StrictAntiOn k (Icc a b)) (ha : g c = k a) (hb : g d = k b) (x : Icc a b) : ∃ y : Icc c d, g y = k x := by
  have C : c ∈ Icc c d := left_mem_Icc.mpr hcd
  have D : d ∈ Icc c d := right_mem_Icc.mpr hcd
  have h : k x ∈ g '' Icc c d := by
    rcases hk with h|h
    · apply isPreconnected_Icc.intermediate_value C D hg
      rw [ha,hb]; exact ⟨h.monotoneOn (left_mem_Icc.mpr hab) x.2 x.2.1, h.monotoneOn x.2 (right_mem_Icc.mpr hab) x.2.2⟩
    · apply isPreconnected_Icc.intermediate_value D C hg
      rw [ha,hb]; exact ⟨h.antitoneOn x.2 (right_mem_Icc.mpr hab) x.2.2, h.antitoneOn (left_mem_Icc.mpr hab) x.2 x.2.1⟩
  rcases h with ⟨y,hy,he⟩; exact ⟨⟨y,hy⟩,he⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893.main := by
  classical
  intro f g k a b c d hab hcd hf hg hk mg mk ha hb hs
  let A : Icc a b := ⟨a,le_rfl,hab⟩; let B : Icc a b := ⟨b,hab,le_rfl⟩
  let C : Icc c d := ⟨c,le_rfl,hcd⟩; let D : Icc c d := ⟨d,hcd,le_rfl⟩
  choose Y hY using liftExists hab hcd hg mk ha hb
  have ig : InjOn g (Icc c d) := mg.elim (fun h => h.injOn) (fun h => h.injOn)
  have ik : InjOn k (Icc a b) := mk.elim (fun h => h.injOn) (fun h => h.injOn)
  have emb := hg.restrict.isClosedEmbedding (show Function.Injective ((Icc c d).restrict g) from fun i j h => Subtype.ext (ig i.2 j.2 h))
  have cy : Continuous Y := emb.isEmbedding.continuous_iff.mpr (by convert hk.restrict using 1; ext z; exact hY z)
  have ya : Y A = C := Subtype.ext (ig (Y A).2 C.2 ((hY A).trans ha.symm))
  have yb : Y B = D := Subtype.ext (ig (Y B).2 D.2 ((hY B).trans hb.symm))
  let F := fun x : Icc a b => f (x.1, (Y x).1)
  have cf : Continuous F := hf.comp (continuous_subtype_val.prodMk (continuous_subtype_val.comp cy))
  have fa : F A = f (a,c) := by simp [F,ya,A,C]
  have fb : F B = f (b,d) := by simp [F,yb,B,D]
  letI : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hz : (0 : ℝ) ∈ range F := by
    rcases mul_neg_iff.mp hs with h|h
    · apply intermediate_value_univ B A cf; rw [fa,fb]; exact ⟨le_of_lt h.2,le_of_lt h.1⟩
    · apply intermediate_value_univ A B cf; rw [fa,fb]; exact ⟨le_of_lt h.1,le_of_lt h.2⟩
  obtain ⟨x,hx⟩ := hz
  have xa : x.1 ≠ a := by intro e; have t : x = A := Subtype.ext e; rw [t,fa] at hx; simp [hx] at hs
  have xb : x.1 ≠ b := by intro e; have t : x = B := Subtype.ext e; rw [t,fb] at hx; simp [hx] at hs
  have yc : (Y x).1 ≠ c := by intro e; apply xa; apply ik x.2 A.2; rw [← hY x, e, ha]
  have yd : (Y x).1 ≠ d := by intro e; apply xb; apply ik x.2 B.2; rw [← hY x, e, hb]
  exact ⟨x, ⟨lt_of_le_of_ne x.2.1 xa.symm, lt_of_le_of_ne x.2.2 xb⟩, Y x, ⟨lt_of_le_of_ne (Y x).2.1 yc.symm, lt_of_le_of_ne (Y x).2.2 yd⟩, hx, sub_eq_zero.mpr (hY x).symm⟩
