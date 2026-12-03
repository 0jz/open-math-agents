import OMAStatements.S_mo_29067
import Mathlib

open Set

private lemma badInterval {X : Type} [LinearOrder X] [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] {a b : X} (h : a < b) (ho : IsOpen ({a} : Set X)) : False := by
  have hm : a ∈ closure (Ioo a b) := by rw [closure_Ioo h.ne]; exact ⟨le_rfl, h.le⟩
  obtain ⟨z, hz, hz'⟩ := (mem_closure_iff.mp hm) _ ho (mem_singleton a)
  have hz0 : z = a := hz
  exact (ne_of_gt hz'.1) hz0

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hs hinj
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  have hn : a ≠ b := by intro h; subst b; omega
  have ho (x : X) : IsOpen ({x} : Set X) := by
    have he : f ⁻¹' {f x} = {x} := by ext y; exact hinj.eq_iff
    rw [← he]
    exact hf.isOpen_preimage _ (isOpen_discrete _)
  rcases lt_or_gt_of_ne hn with h | h
  · exact badInterval h (ho a)
  · exact badInterval h (ho b)
