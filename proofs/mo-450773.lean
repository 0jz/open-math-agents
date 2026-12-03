import OMAStatements.S_mo_450773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hleft hright
  constructor
  · intro x hx
    have hbx : b x ≠ 0 := by
      intro hb
      apply hx
      exact b.injective (by simpa using hb)
    have hm : Function.Bijective (fun z : A => b x * z) := hleft (b x) hbx
    exact a.bijective.comp (hm.comp c.bijective)
  · intro y hy
    have hcy : c y ≠ 0 := by
      intro hc
      apply hy
      exact c.injective (by simpa using hc)
    have hm : Function.Bijective (fun z : A => z * c y) := hright (c y) hcy
    exact a.bijective.comp (hm.comp b.bijective)
