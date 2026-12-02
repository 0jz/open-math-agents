import OMAStatements.S_mo_492262
import Mathlib

namespace W232B

theorem key {X : Type*} [TopologicalSpace X] [T35Space X] (C U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hcov : Cᶜ = U ∪ V)
    (x : StoneCech X) (hxC : x ∉ closure (stoneCechUnit '' C))
    (hxU : x ∈ closure (stoneCechUnit '' U))
    (hxV : x ∈ closure (stoneCechUnit '' V)) : False := by
  classical
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure : IsClosed (closure (stoneCechUnit '' C))) (isClosed_singleton (x := x))
    (Set.disjoint_singleton_right.mpr hxC)
  let M : StoneCech X → ℝ := fun b => max (f b - 1/2) 0
  have hMc : Continuous M := (f.continuous.sub continuous_const).max continuous_const
  let gr : X → ℝ := fun y => if y ∈ U then M (stoneCechUnit y) else - M (stoneCechUnit y)
  have hMι : Continuous (fun z => M (stoneCechUnit z)) := hMc.comp continuous_stoneCechUnit
  have hgr : Continuous gr := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hyU : y ∈ U
    · have : gr =ᶠ[nhds y] fun z => M (stoneCechUnit z) := by
        filter_upwards [hU.mem_nhds hyU] with z hz
        simp only [gr, if_pos hz]
      exact hMι.continuousAt.congr this.symm
    by_cases hyV : y ∈ V
    · have : gr =ᶠ[nhds y] fun z => - M (stoneCechUnit z) := by
        filter_upwards [hV.mem_nhds hyV] with z hz
        have : z ∉ U := fun h => Set.disjoint_left.mp hUV h hz
        simp only [gr, if_neg this]
      exact hMι.neg.continuousAt.congr this.symm
    · have hyC : y ∈ C := by
        by_contra h
        have h' : y ∈ Cᶜ := h
        rw [hcov] at h'
        rcases h' with h' | h'
        · exact hyU h'
        · exact hyV h'
      have hfy : f (stoneCechUnit y) = 0 := hf0 (subset_closure ⟨y, hyC, rfl⟩)
      have hev : ∀ᶠ z in nhds y, f (stoneCechUnit z) < 1/2 :=
        (f.continuous.comp continuous_stoneCechUnit).continuousAt.eventually_lt
          continuousAt_const (by simp [hfy])
      have : gr =ᶠ[nhds y] fun _ => (0 : ℝ) := by
        filter_upwards [hev] with z hz
        have hm : M (stoneCechUnit z) = 0 := by
          simp only [M]
          exact max_eq_right (by linarith)
        simp only [gr, hm, neg_zero, ite_self]
      exact continuousAt_const.congr this.symm
  let g : X → Set.Icc (-1 : ℝ) 1 := fun y => Set.projIcc (-1) 1 (by norm_num) (gr y)
  have hg : Continuous g := continuous_projIcc.comp hgr
  let G := stoneCechExtend hg
  have hG : Continuous G := continuous_stoneCechExtend hg
  have hGι : ∀ y, G (stoneCechUnit y) = g y := fun y => congrFun (stoneCechExtend_extends hg) y
  have h1 : Set.EqOn G (fun b => Set.projIcc (-1) 1 (by norm_num) (M b))
      (closure (stoneCechUnit '' U)) := by
    refine Set.EqOn.closure ?_ hG (continuous_projIcc.comp hMc)
    rintro _ ⟨y, hy, rfl⟩
    rw [hGι]
    simp only [g, gr, if_pos hy]
  have h2 : Set.EqOn G (fun b => Set.projIcc (-1) 1 (by norm_num) (- M b))
      (closure (stoneCechUnit '' V)) := by
    refine Set.EqOn.closure ?_ hG (continuous_projIcc.comp hMc.neg)
    rintro _ ⟨y, hy, rfl⟩
    have : y ∉ U := fun h => Set.disjoint_left.mp hUV h hy
    rw [hGι]
    simp only [g, gr, if_neg this]
  have hMx : M x = 1/2 := by
    have : f x = 1 := hf1 rfl
    simp only [M, this]
    norm_num
  have e := (h1 hxU).symm.trans (h2 hxV)
  simp only [hMx] at e
  have e2 := congrArg Subtype.val e
  rw [Set.projIcc_of_mem _ (by norm_num), Set.projIcc_of_mem _ (by norm_num)] at e2
  norm_num at e2

theorem opn {X : Type*} [TopologicalSpace X] [T35Space X] (C U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hcov : Cᶜ = U ∪ V) :
    IsOpen (closure (stoneCechUnit '' U) \ closure (stoneCechUnit '' C)) := by
  have : closure (stoneCechUnit '' U) \ closure (stoneCechUnit '' C) =
      (closure (stoneCechUnit '' C) ∪ closure (stoneCechUnit '' V))ᶜ := by
    ext x
    constructor
    · rintro ⟨hxU, hxC⟩ h
      rcases h with h | h
      · exact hxC h
      · exact key C U V hU hV hUV hcov x hxC hxU h
    · intro h
      simp only [Set.mem_compl_iff, Set.mem_union, not_or] at h
      refine ⟨?_, h.1⟩
      have hx : x ∈ closure (Set.range (stoneCechUnit : X → StoneCech X)) :=
        denseRange_stoneCechUnit x
      have hsub : Set.range (stoneCechUnit : X → StoneCech X) ⊆
          (stoneCechUnit '' C ∪ stoneCechUnit '' U) ∪ stoneCechUnit '' V := by
        rintro _ ⟨y, rfl⟩
        by_cases hy : y ∈ C
        · exact Or.inl (Or.inl ⟨y, hy, rfl⟩)
        · have h' : y ∈ Cᶜ := hy
          rw [hcov] at h'
          rcases h' with h' | h'
          · exact Or.inl (Or.inr ⟨y, h', rfl⟩)
          · exact Or.inr ⟨y, h', rfl⟩
      have := closure_mono hsub hx
      rw [closure_union, closure_union] at this
      rcases this with (h3 | h3) | h3
      · exact absurd h3 h.1
      · exact h3
      · exact absurd h3 h.2
  rw [this]
  exact (isClosed_closure.union isClosed_closure).isOpen_compl

end W232B

theorem OMA.solution : type_of% @OMA.S_mo_492262.main := by
  intro X _ _ A B C U V _ hU hV hUV hcov _ _
  exact ⟨W232B.opn C U V hU hV hUV hcov,
    W232B.opn C V U hV hU hUV.symm (by rw [hcov, Set.union_comm])⟩
