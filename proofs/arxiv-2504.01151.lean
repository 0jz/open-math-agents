import OMAStatements.S_arxiv_2504_01151
import Mathlib
open OMA.S_arxiv_2504_01151 Set
noncomputable section
private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev ch (x : S2) := @stereographic' (EuclideanSpace ℝ (Fin 3)) _ _ 2 ⟨by simp⟩ x
private lemma src (x : S2) : (ch x).source = {x}ᶜ := by simp [ch]
private lemma tgt (x : S2) : (ch x).target = univ := by simp [ch]
private lemma invcont (x : S2) : Continuous (ch x).symm := by
  apply continuousOn_univ.mp
  rw [← tgt x]; exact (ch x).continuousOn_symm
private lemma ineq (x : S2) (t : Plane) : (ch x).symm t ≠ x := by
  have h := (ch x).map_target (show t ∈ (ch x).target by rw [tgt]; trivial)
  simpa [src] using h
private lemma leftinv {x a : S2} (h : a ≠ x) : (ch x).symm (ch x a) = a := (ch x).left_inv (by simpa [src] using h)
private lemma loc (f : C(S2,Circle)) {x a : S2} (ha : a ≠ x) : ∃ g : S2 → ℝ, ContinuousOn g {x}ᶜ ∧ g a = (f a : ℂ).arg ∧ ∀ b, b ≠ x → Circle.exp (g b) = f b := by
  obtain ⟨g, ⟨hg,h⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (f.comp ⟨_,invcont x⟩) (ch x a) (f a : ℂ).arg (by simpa [leftinv ha] using Circle.exp_arg (f a))
  refine ⟨fun b => g (ch x b), g.continuous.comp_continuousOn (by simpa [src] using (ch x).continuousOn), hg, ?_⟩
  intro b hb
  simpa [Function.comp_def,leftinv hb] using congrFun h (ch x b)
private lemma overlap (x y : S2) (hy : y ≠ x) : IsPreconnected ({x}ᶜ ∩ {y}ᶜ : Set S2) := by
  have hp := (isPathConnected_compl_singleton_of_one_lt_rank (E := Plane) (by rw [← Module.finrank_eq_rank]; norm_num [Plane]) (ch x y)).isConnected.isPreconnected
  have hi := hp.image (ch x).symm (invcont x).continuousOn
  convert hi using 1
  ext b
  constructor
  · rintro ⟨hb,hb'⟩
    refine ⟨ch x b, ?_, leftinv hb⟩
    intro he
    apply hb'
    change ch x b = ch x y at he
    simpa [leftinv hb,leftinv hy] using congrArg (ch x).symm he
  · rintro ⟨t,ht,rfl⟩
    refine ⟨ineq x t, ?_⟩
    intro he
    apply ht
    change (ch x).symm t = y at he
    rw [← he]; exact ((ch x).right_inv (by rw [tgt]; trivial)).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_01151.main := by
  classical
  intro f
  let x : S2 := ⟨EuclideanSpace.single 0 1, by simp [Metric.mem_sphere, dist_zero_right]⟩
  let y := (ch x).symm 0
  have hy : y ≠ x := ineq _ _
  obtain ⟨t,ht⟩ := exists_ne (ch x y)
  let a := (ch x).symm t
  have ha : a ≠ x := ineq _ _
  have hb : a ≠ y := by
    intro e; apply ht; rw [← e]; exact ((ch x).right_inv (by rw [tgt]; trivial)).symm
  obtain ⟨g,hg,ga,gf⟩ := loc f ha
  obtain ⟨k,hk,ka,kf⟩ := loc f hb
  have eqg := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (overlap x y hy) (hg.mono inter_subset_left) (hk.mono inter_subset_right) (fun b h => (gf b h.1).trans (kf b h.2).symm) (a := a) ⟨ha,hb⟩ (ga.trans ka.symm)
  let G := fun b => if b = x then k b else g b
  have eg : EqOn G g {x}ᶜ := fun b h => if_neg h
  have ek : EqOn G k {y}ᶜ := by
    intro b h; by_cases e : b = x
    · exact if_pos e
    · exact (if_neg e).trans (eqg ⟨e,h⟩)
  have cg : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro b
    by_cases e : b = x
    · exact (hk.congr ek).continuousAt (isOpen_compl_singleton.mem_nhds (by simpa [e] using hy.symm))
    · exact (hg.congr eg).continuousAt (isOpen_compl_singleton.mem_nhds e)
  refine ⟨⟨fun b => G b / (2 * Real.pi), cg.div_const _⟩, fun b => ?_⟩
  change f b = Circle.exp (_ * (G b / _))
  rw [show 2 * Real.pi * (G b / (2 * Real.pi)) = G b by field_simp]
  by_cases e : b = x
  · subst b; simpa [G] using (kf x hy.symm).symm
  · rw [eg e]; exact (gf b e).symm
