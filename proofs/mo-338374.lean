import OMAStatements.S_mo_338374
import Mathlib

namespace OMAaux

open OMA.S_mo_338374

theorem split_iso {G S : Type} [Group G] [Group S] (p : G →* S) (s : S →* G)
    (hs : Function.RightInverse s p) :
    ∃ φ : S →* MulAut p.ker, Nonempty (p.ker ⋊[φ] S ≃* G) := by
  have hc : ∀ g : S, p.ker.subtype.comp ((MulAut.conjNormal.comp s : S →* MulAut p.ker) g).toMonoidHom
      = (MulAut.conj (s g)).toMonoidHom.comp p.ker.subtype := by
    intro g
    ext n
    simp
  refine ⟨MulAut.conjNormal.comp s, ⟨MulEquiv.ofBijective
    (SemidirectProduct.lift p.ker.subtype s hc) ⟨?_, ?_⟩⟩⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : (x.left : G) * s x.right = 1 := hx
    have h2 : x.right = 1 := by
      have := congrArg p h1
      rw [map_mul, hs x.right, map_one] at this
      have h3 : p (x.left : G) = 1 := x.left.2
      rw [h3, one_mul] at this
      exact this
    have h4 : x.left = 1 := by
      rw [h2, map_one, mul_one] at h1
      exact Subtype.ext h1
    ext
    · rw [h4]; rfl
    · rw [h2]; rfl
  · intro g
    have hk : g * (s (p g))⁻¹ ∈ p.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs (p g), mul_inv_cancel]
    refine ⟨⟨⟨g * (s (p g))⁻¹, hk⟩, p g⟩, ?_⟩
    change g * (s (p g))⁻¹ * s (p g) = g
    rw [inv_mul_cancel_right]

theorem gen_of_split : ∀ G : GrpCat.{0}, HasSplitSeries G → Generated G := by
  intro G h
  induction h with
  | simple G hf hs => exact Generated.simple G hf hs
  | iso e _ ih => exact Generated.iso e ih
  | @peel G S p s hs hf hS _ ih =>
    obtain ⟨φ, ⟨e⟩⟩ := split_iso p s hs
    exact Generated.iso (G := GrpCat.of (p.ker ⋊[φ] S)) e
      (Generated.semidirect (H := GrpCat.of p.ker) (K := S) φ ih (Generated.simple _ hf hS))

theorem split_semidirect : ∀ K : GrpCat.{0}, HasSplitSeries K →
    ∀ (H : GrpCat.{0}) (φ : K →* MulAut H), HasSplitSeries H →
      HasSplitSeries (GrpCat.of (H ⋊[φ] K)) := by
  intro K hK
  induction hK with
  | simple K hf hs =>
    intro H φ hH
    refine HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := K)
      SemidirectProduct.rightHom SemidirectProduct.inr ?_ hf hs ?_
    · intro k
      simp
    · have e : H ≃* (SemidirectProduct.rightHom : H ⋊[φ] K →* K).ker :=
        (MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
          (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)
      exact HasSplitSeries.iso (G := H) (H := GrpCat.of _) e hH
  | @iso K' K e _ ih =>
    intro H φ hH
    have e' : H ⋊[φ.comp e.toMonoidHom] K' ≃* H ⋊[φ] K :=
      SemidirectProduct.congr (MulEquiv.refl _) e (by intro g; ext; simp)
    exact HasSplitSeries.iso (G := GrpCat.of _) (H := GrpCat.of _) e' (ih H _ hH)
  | @peel K S p s hs hf hS _ ih =>
    intro H φ hH
    refine HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := S)
      (p.comp SemidirectProduct.rightHom) (SemidirectProduct.inr.comp s) ?_ hf hS ?_
    · intro x
      simp [hs x]
    · have hc : ∀ g : p.ker, (MonoidHom.id H).comp ((φ.comp p.ker.subtype) g).toMonoidHom
          = (φ (p.ker.subtype g)).toMonoidHom.comp (MonoidHom.id H) := by
        intro g
        rfl
      have hinj : Function.Injective
          (SemidirectProduct.map (φ₁ := φ.comp p.ker.subtype) (φ₂ := φ)
            (MonoidHom.id H) p.ker.subtype hc) := by
        intro x y hxy
        have h1 := congrArg SemidirectProduct.left hxy
        have h2 := congrArg SemidirectProduct.right hxy
        simp only [SemidirectProduct.map_left, SemidirectProduct.map_right] at h1 h2
        ext
        · exact h1
        · exact congrArg Subtype.val (Subtype.ext h2)
      have hr : (SemidirectProduct.map (φ₁ := φ.comp p.ker.subtype) (φ₂ := φ)
            (MonoidHom.id H) p.ker.subtype hc).range
          = (p.comp (SemidirectProduct.rightHom : H ⋊[φ] K →* K)).ker := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          rw [MonoidHom.mem_ker]
          change p (y.right : K) = 1
          exact y.right.2
        · intro hx
          rw [MonoidHom.mem_ker] at hx
          refine ⟨⟨x.left, ⟨x.right, hx⟩⟩, ?_⟩
          ext <;> rfl
      exact HasSplitSeries.iso (G := GrpCat.of _) (H := GrpCat.of _)
        ((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hr)) (ih H _ hH)

theorem split_of_gen : ∀ G : GrpCat.{0}, Generated G → HasSplitSeries G := by
  intro G h
  induction h with
  | simple G hf hs => exact HasSplitSeries.simple G hf hs
  | iso e _ ih => exact HasSplitSeries.iso e ih
  | semidirect φ _ _ ihH ihK => exact split_semidirect _ ihK _ φ ihH

end OMAaux

theorem OMA.solution : type_of% @OMA.S_mo_338374.main := by
  intro G
  exact ⟨OMAaux.split_of_gen G, OMAaux.gen_of_split G⟩
