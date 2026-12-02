import OMAStatements.S_mo_30702
import Mathlib

private lemma bis_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : b*c*(1-(a/(b+c))^2) = a*b*(1-(c/(a+b))^2)) : a = c := by
  field_simp at h
  have hz : (c-a) * (b*(a+b+c)*(a*c^2+(a^2+3*a*b+b^2)*c+b^2*(a+b))) = 0 := by
    by_contra h_c; push_neg at h_c
    grind
  have hp : 0 < b*(a+b+c)*(a*c^2+(a^2+3*a*b+b^2)*c+b^2*(a+b)) := by positivity
  rcases mul_eq_zero.mp hz with he | he
  · linarith
  · linarith

theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  refine ⟨⟨?_, ?_⟩, bis_eq ha hb hc⟩
  · intro h
    simp [bis_eq ha hb hc h]
  · intro h
    have hp : 0 < a*c^2+(a^2+3*a*b+b^2)*c+b^2*(a+b) := by positivity
    have he := (mul_eq_zero.mp h).resolve_right (ne_of_gt hp)
    rw [sub_eq_zero.mp he]
    ring
