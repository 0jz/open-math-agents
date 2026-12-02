import OMAStatements.S_mo_358467
import Mathlib
open Module

theorem OMA.solution : type_of% @OMA.S_mo_358467.main := by
  classical
  intro n L _ _ _ c hc hb H hL hH hs
  let I := H.toSubmodule ⊓ H.toSubmodule.map c.toLinearMap
  have hi : finrank ℂ I = 1 := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq H.toSubmodule (H.toSubmodule.map c.toLinearMap)
    rw [hs, finrank_top] at he
    let M := H.toSubmodule.map c.toLinearMap
    let e := Submodule.equivMapOfInjective c.toLinearMap c.injective H.toSubmodule
    let r : H ≃ₗ[ℝ] M := { e.toEquiv with
      map_add' := e.map_add
      map_smul' := by
        intro a v
        change e ((a : ℂ) • v) = (a : ℂ) • e v
        rw [e.map_smulₛₗ]; congr 1; exact Complex.conj_ofReal a }
    have hr := r.finrank_eq
    have h1 := Module.finrank_mul_finrank ℝ ℂ H
    have h2 := Module.finrank_mul_finrank ℝ ℂ M
    rw [Complex.finrank_real_complex] at h1 h2
    change finrank ℂ L + finrank ℂ I = finrank ℂ H + finrank ℂ M at he
    omega
  have dimker (f : H →ₗ[ℂ] ℂ) (u : H) (hfu : f u ≠ 0) : finrank ℂ (LinearMap.ker f) = n := by
    have hr := LinearMap.finrank_range_add_finrank_ker f
    have ht : LinearMap.range f = ⊤ := by
      apply top_unique
      rintro y _
      refine ⟨y • (f u)⁻¹ • u, ?_⟩
      simp [map_smul, hfu]
    rw [ht] at hr
    simp at hr
    omega
  constructor
  · rintro ⟨K,hK,hd,hdis⟩
    haveI : Nontrivial I := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega : 0 < finrank ℂ I)
    obtain ⟨w,hw⟩ := exists_ne (0 : I)
    have hn : (w : L) ≠ 0 := fun h => hw (Subtype.ext h)
    have hwspan : ℂ ∙ (w : L) = I := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr w.property) (by rw [hi,finrank_span_singleton hn])
    let u : H := ⟨w,w.property.1⟩
    have hnot : (u : L) ∉ K := by
      intro hu
      have hik : I ≤ K.toSubmodule := hwspan ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr hu
      obtain ⟨v,hv,he⟩ := w.property.2
      have hvI : v ∈ I := ⟨hv,⟨w,w.property.1,by change c w = v; rw [← he]; exact hc v⟩⟩
      exact hn (Submodule.disjoint_def.mp hdis (w : L) hu ⟨v,hik hvI,he⟩)
    let P : Submodule ℂ H := K.toSubmodule.comap H.incl.toLinearMap
    obtain ⟨f,hfu,hpf⟩ := Submodule.exists_le_ker_of_notMem (show u ∉ P from hnot)
    have heq : P = LinearMap.ker f := by
      apply Submodule.eq_of_le_of_finrank_le hpf
      rw [dimker f u hfu, ← hd]
      let e : P ≃ₗ[ℂ] K := { toFun := fun x => ⟨x.val.val,x.property⟩, invFun := fun x => ⟨⟨x,hK x.property⟩,x.property⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact e.finrank_eq.ge
    refine ⟨u,f,w.property.2,hfu,?_⟩
    intro x y
    have hm (z : H) : f u • z - f z • u ∈ P := by rw [heq]; change f _ = 0; simp [mul_comm]
    have hz := K.lie_mem (hm x) (hm y)
    change ⁅f u • x - f x • u, f u • y - f y • u⁆ ∈ P at hz
    rw [heq] at hz
    change f _ = 0 at hz
    simp only [sub_lie,lie_sub,smul_lie,lie_smul,lie_self,map_sub,map_smul,smul_eq_mul,map_zero,mul_zero] at hz
    apply mul_left_cancel₀ hfu
    linear_combination hz
  · rintro ⟨u,f,hum,hfu,hid⟩
    have closed : ∀ {x y : H}, f x = 0 → f y = 0 → f ⁅x,y⁆ = 0 := by
      intro x y hx hy
      change f x = 0 at hx
      change f y = 0 at hy
      have h := hid x y
      rw [hx,hy,zero_mul,zero_mul,add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hfu
    let D : LieSubalgebra ℂ H := { LinearMap.ker f with lie_mem' := closed }
    let K := D.map H.incl
    have hK : K ≤ H := by rintro _ ⟨x,_,rfl⟩; exact x.property
    have hd : finrank ℂ K = finrank ℂ D := (Submodule.equivMapOfInjective H.incl.toLinearMap Subtype.val_injective D).finrank_eq.symm
    refine ⟨K,hK,hd.trans (dimker f u hfu),?_⟩
    have hnot : (u : L) ∉ K := by
      rintro ⟨v,hv,e⟩
      have : v = u := Subtype.ext e
      exact hfu (this ▸ hv)
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have hxI : x ∈ I := ⟨hK hx, Submodule.map_mono (show K.toSubmodule ≤ H.toSubmodule from hK) hy⟩
    by_contra hn
    have hspan : ℂ ∙ x = I := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hxI) (by rw [hi,finrank_span_singleton hn])
    exact hnot (((Submodule.span_singleton_le_iff_mem _ _).mpr hx : ℂ ∙ x ≤ K.toSubmodule) (by rw [hspan]; exact ⟨u.property,hum⟩))
