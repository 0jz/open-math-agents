import OMAStatements.S_mo_321684
import Mathlib

noncomputable def cexT (x : OMA.S_mo_321684.U) : OMA.S_mo_321684.V ≃ₗ[ℂ] OMA.S_mo_321684.V where
  toFun v := (v.1 + v.2 / x.1, v.2)
  invFun v := (v.1 - v.2 / x.1, v.2)
  map_add' v w := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
    · simp
  map_smul' c v := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring
    · simp
  left_inv v := by
    refine Prod.ext ?_ ?_ <;> simp
  right_inv v := by
    refine Prod.ext ?_ ?_ <;> simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) := by
  intro h
  have c1 : Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V => cexT p.1 p.2) := by
    change Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V =>
      ((p.2.1 + p.2.2 / (p.1 : ℂ), p.2.2) : OMA.S_mo_321684.V))
    exact Continuous.prodMk (Continuous.add (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop) (fun p => p.1.2))) (by fun_prop)
  have c2 : Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V => (cexT p.1).symm p.2) := by
    change Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V =>
      ((p.2.1 - p.2.2 / (p.1 : ℂ), p.2.2) : OMA.S_mo_321684.V))
    exact Continuous.prodMk (Continuous.sub (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop) (fun p => p.1.2))) (by fun_prop)
  have c3 : ∀ (x : OMA.S_mo_321684.U) (z : ℂ), cexT x (z, 0) = (z, 0) := by
    intro x z
    change ((z + 0 / (x : ℂ), 0) : OMA.S_mo_321684.V) = (z, 0)
    simp
  have c4 : ∀ (x : OMA.S_mo_321684.U) (v : OMA.S_mo_321684.V), (cexT x v).2 = v.2 := by
    intro x v
    rfl
  obtain ⟨a, b, ha, hb, h2, hT⟩ := h cexT c1 c2 c3 c4
  have hα : Continuous (fun x : ℂ => (a x 1).1) :=
    continuous_fst.comp (ha.comp (Continuous.prodMk continuous_id continuous_const))
  have hβ : Continuous (fun x : ℂ => (b x 1).1) :=
    continuous_fst.comp (hb.comp (Continuous.prodMk continuous_id continuous_const))
  have hg : Continuous (fun x : ℂ => x * ((b x 1).1 - (a x 1).1)) :=
    continuous_id.mul (hβ.sub hα)
  have heq : Set.EqOn (fun x : ℂ => x * ((b x 1).1 - (a x 1).1)) (fun _ => 1) {0}ᶜ := by
    intro x hx
    have hx0 : x ≠ 0 := hx
    have e := hT ⟨x, hx0⟩ 1
    have e1 := congrArg Prod.fst e
    have a2 := (h2 x 1).1
    change (a x 1).1 + (a x 1).2 / x = (b x 1).1 at e1
    rw [a2] at e1
    show x * ((b x 1).1 - (a x 1).1) = 1
    rw [← e1, add_sub_cancel_left, mul_one_div_cancel hx0]
  have h1 := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hg continuous_const heq
  have h0 := congrFun h1 0
  simp at h0
