import OMAStatements.S_mo_14253

namespace OMA.Mo14253

open OMA.S_mo_14253

def generatorAction (j : Fin 2) : Function.End (Fin 3) :=
  fun i =>
    if j = 0 then
      if i = 0 then 1 else if i = 1 then 0 else 2
    else
      if i = 2 then 0 else i

def action : M →* Function.End (Fin 3) :=
  PresentedMonoid.lift generatorAction (by
    have hs : generatorAction 0 * generatorAction 0 = 1 := by
      funext i
      fin_cases i <;> rfl
    have hp : generatorAction 1 * generatorAction 1 = generatorAction 1 := by
      funext i
      fin_cases i <;> rfl
    intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [map_mul, map_one, FreeMonoid.lift_eval_of] using hs
    · simpa only [map_mul, FreeMonoid.lift_eval_of] using hp)

lemma action_of (j : Fin 2) : action (PresentedMonoid.of rels j) = generatorAction j :=
  rfl

lemma distinctAt (i : Fin 3) {x y : M}
    (h : (show Fin 3 → Fin 3 from action x) i ≠ (show Fin 3 → Fin 3 from action y) i) :
    x ≠ y :=
  fun heq => h (congrArg (fun z : M => (show Fin 3 → Fin 3 from action z) i) heq)

abbrev firstProduct : M := g1 * g2

abbrev secondProduct : M := g2 * g1

end OMA.Mo14253

open OMA.S_mo_14253 OMA.Mo14253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  intro ⟨g3, span⟩
  have hfirstOne : firstProduct ≠ 1 := by
    apply distinctAt 0
    simp only [firstProduct, map_mul, map_one, action_of]
    decide +kernel
  have hfirstG1 : firstProduct ≠ g1 := by
    apply distinctAt 2
    simp only [firstProduct, map_mul, action_of]
    decide +kernel
  have hfirstG2 : firstProduct ≠ g2 := by
    apply distinctAt 0
    simp only [firstProduct, map_mul, action_of]
    decide +kernel
  have hsecondOne : secondProduct ≠ 1 := by
    apply distinctAt 0
    simp only [secondProduct, map_mul, map_one, action_of]
    decide +kernel
  have hsecondG1 : secondProduct ≠ g1 := by
    apply distinctAt 2
    simp only [secondProduct, map_mul, action_of]
    decide +kernel
  have hsecondG2 : secondProduct ≠ g2 := by
    apply distinctAt 0
    simp only [secondProduct, map_mul, action_of]
    decide +kernel
  have hsecondFirst : secondProduct ≠ firstProduct := by
    apply distinctAt 2
    simp only [secondProduct, firstProduct, map_mul, action_of]
    decide +kernel
  obtain ⟨a, b, c, d, hx⟩ := span (MonoidAlgebra.single firstProduct 1)
  obtain ⟨a', b', c', d', hy⟩ := span (MonoidAlgebra.single secondProduct 1)
  have hxFirst := congrArg (fun r : MonoidAlgebra ℝ M => r.coeff firstProduct) hx
  have hxSecond := congrArg (fun r : MonoidAlgebra ℝ M => r.coeff secondProduct) hx
  have hySecond := congrArg (fun r : MonoidAlgebra ℝ M => r.coeff secondProduct) hy
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.one_def, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (b := (1 : ℝ)) hfirstOne,
    Finsupp.single_eq_of_ne (b := (1 : ℝ)) hfirstG1,
    Finsupp.single_eq_of_ne (b := (1 : ℝ)) hfirstG2,
    Finsupp.single_eq_of_ne (b := (1 : ℝ)) hsecondOne,
    Finsupp.single_eq_of_ne (b := (1 : ℝ)) hsecondG1,
    Finsupp.single_eq_of_ne (b := (1 : ℝ)) hsecondG2,
    Finsupp.single_eq_of_ne (b := (1 : ℝ)) hsecondFirst, smul_eq_mul, mul_zero, zero_add]
    at hxFirst hxSecond hySecond
  rcases mul_eq_zero.mp hxSecond.symm with hd | hg
  · simp [hd] at hxFirst
  · simp [hg] at hySecond
