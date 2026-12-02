import OMAStatements.S_mo_343158
import Mathlib

-- Proof against a statement another account has sent (pull request 131481); not merged yet.

open QuaternionGroup

lemma OMA.mo343158_sq : ∀ y : QuaternionGroup 2, y * y = 1 → y = 1 ∨ y = a 2 := by
  decide

lemma OMA.mo343158_center (z : QuaternionGroup 2) :
    z ∈ Subgroup.center (QuaternionGroup 2) ↔ ∀ g : QuaternionGroup 2, g * z = z * g := by
  rw [Subgroup.mem_center_iff]

theorem OMA.solution : type_of% @OMA.S_mo_343158.main := by
  rintro ⟨f, hf⟩
  set Z := Subgroup.center (QuaternionGroup 2)
  let q : QuaternionGroup 2 → QuaternionGroup 2 ⧸ Z := QuotientGroup.mk
  have hnot : ∀ u v : QuaternionGroup 2, (∃ g : QuaternionGroup 2, g * (u⁻¹ * v) ≠ (u⁻¹ * v) * g) →
      q u ≠ q v := by
    intro u v ⟨g, hg⟩ h
    have h' : u⁻¹ * v ∈ Z := QuotientGroup.eq.mp h
    exact hg (((OMA.mo343158_center _).mp h') g)
  have hsq : ∀ u : QuaternionGroup 2, u * u ∈ Z → q u * q u = 1 := by
    intro u hu
    show q (u * u) = q 1
    exact QuotientGroup.eq.mpr (by simpa using Z.inv_mem hu)
  have hz : ∀ u : QuaternionGroup 2, u * u = a 2 → u * u ∈ Z := by
    intro u hu
    rw [hu, OMA.mo343158_center]
    decide
  have img : ∀ u : QuaternionGroup 2, u * u = a 2 → q u ≠ 1 → f (q u) = a 2 := by
    intro u hu hne
    have h1 : f (q u) * f (q u) = 1 := by rw [← map_mul, hsq u (hz u hu), map_one]
    rcases OMA.mo343158_sq _ h1 with h | h
    · exact absurd (hf (h.trans (map_one f).symm)) hne
    · exact h
  have e1 : f (q (a 1)) = a 2 := img (a 1) (by decide) (by
    rw [← QuotientGroup.mk_one]; exact hnot _ _ ⟨xa 0, by decide⟩)
  have e2 : f (q (xa 0)) = a 2 := img (xa 0) (by decide) (by
    rw [← QuotientGroup.mk_one]; exact hnot _ _ ⟨a 1, by decide⟩)
  have hne : q (a 1) ≠ q (xa 0) := hnot _ _ ⟨a 1, by decide⟩
  exact hne (hf (e1.trans e2.symm))
