import OMAStatements.S_mo_314446
import Mathlib
open OMA.S_mo_314446
private abbrev s : G := Equiv.swap 0 1
private lemma compS {n} (g h : G) (f : C n) : shift g (shift h f) = shift (h*g) f := by
  funext x
  change f (fun j => h * (g * x j)) = f (fun j => (h*g) * x j)
  simp only [mul_assoc]
private lemma twoCos : ∀ g : G, (g ∈ alternatingGroup (Fin 3) ∧ s*g*s ∈ alternatingGroup (Fin 3)) ∨ (g*s ∈ alternatingGroup (Fin 3) ∧ s*g ∈ alternatingGroup (Fin 3)) := by
  simp only [Equiv.Perm.mem_alternatingGroup]
  decide
theorem OMA.solution : type_of% @OMA.S_mo_314446.main := by
  rintro k n hk hn ⟨e⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (e.symm 1)
  refine ⟨a, ?_⟩
  rintro ⟨b, hb, db⟩
  have ss : s*s = 1 := by decide
  have flip (g : G) (hg : g*s ∈ alternatingGroup (Fin 3)) : shift g b = shift s b := by
    have h := congrArg (shift s) (hb _ hg)
    simpa [compS, mul_assoc, ss] using h
  have hi : invC ⊤ (b + shift s b) := by
    intro g _
    change shift g b + shift g (shift s b) = b + shift s b
    rw [compS]
    rcases twoCos g with ⟨u,v⟩ | ⟨u,v⟩
    · rw [hb _ u, flip _ v]
    · rw [hb _ v, flip _ u, add_comm]
  have da : shift s a.val = a.val := a.property.1 s trivial
  have hd : d (b + shift s b) = (a+a).val := by
    change d (b + shift s b) = a.val + a.val
    calc
      _ = d b + shift s (d b) := by funext x; simp [d, shift, mul_add, Finset.sum_add_distrib, Function.comp_def]
      _ = _ := by rw [db, da]
  have hz : (QuotientAddGroup.mk (a+a) : Coh ⊤ n) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,hi,hd⟩
  change QuotientAddGroup.mk a + QuotientAddGroup.mk a = (0 : Coh ⊤ n) at hz
  rw [ha] at hz
  have h := congrArg e hz
  simp only [map_add, AddEquiv.apply_symm_apply, map_zero] at h
  exact (by decide : ¬ (1+1 = (0 : ZMod 6))) h
