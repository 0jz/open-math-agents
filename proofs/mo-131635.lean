import OMAStatements.S_mo_131635

open CategoryTheory CategoryTheory.Limits OMA.S_mo_131635

namespace OMA

universe u v
variable {C : Type u} [Category.{v} C] {A B : C}

lemma diagram_contract_slide {d e : Diagram A B} (h : Slide A B d e) :
    d.contract = e.contract := by
  cases h <;> simp only [Diagram.contract, Category.assoc]

def expandContracted (d : Contracted A B) : Diagram A B :=
  ⟨d.ends, d.ends.U, d.ends.V, 𝟙 _, d.left, 𝟙 _, d.right⟩

lemma diagram_normal_form (d : Diagram A B) :
    Quot.mk (Slide A B) (expandContracted d.contract) = Quot.mk (Slide A B) d := by
  rcases d with ⟨o, X, Y, p, q, r, s⟩
  calc
    _ = Quot.mk (Slide A B) ⟨o, X, o.V, p, q, 𝟙 _, r ≫ s⟩ := by
      apply Quot.sound
      simpa only [expandContracted, Diagram.contract, Category.id_comp] using
        (Slide.left (o := o) (𝟙 o.U) p q (𝟙 o.V) (r ≫ s))
    _ = _ := by
      apply Quot.sound
      simpa only [Category.id_comp] using (Slide.right (o := o) p q (𝟙 o.V) r s)

def diagram_coend_equiv (A B : C) : Quot (Slide A B) ≃ Contracted A B where
  toFun := Quot.lift Diagram.contract (fun _ _ h => diagram_contract_slide h)
  invFun := fun d => Quot.mk _ (expandContracted d)
  left_inv := by
    intro z
    induction z using Quot.ind with
    | mk d => exact diagram_normal_form d
  right_inv := by
    rintro ⟨o, p, q⟩
    change (expandContracted (Contracted.mk o p q)).contract = _
    simp only [expandContracted, Diagram.contract, Category.id_comp]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_131635.main := by
  intro C cat pb
  refine ⟨OMA.diagram_coend_equiv, fun _ _ _ => rfl, ?_⟩
  intro A A' B B' a b d
  change (d.postcompose a b).contract.pullbackSpan = d.contract.pullbackSpan.postcompose a b
  simp only [Diagram.postcompose, Diagram.contract, Contracted.pullbackSpan,
    Span.postcompose, Category.assoc]
