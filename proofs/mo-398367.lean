import OMAStatements.S_mo_398367
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_398367.main := by
  intro E _ _ X hX x₀ _ m hm
  classical
  have hfg : (Submodule.span ℝ (Set.range fun x : X => x.1 - x₀.1)).FG :=
    Module.Finite.iff_fg.mp inferInstance
  obtain ⟨s', hsub, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  choose g hg using fun v : s' => hsub (Finset.mem_coe.mpr v.2)
  have hg' : ∀ v : s', (g v : E) - x₀ = v := hg
  obtain ⟨e⟩ : Nonempty (s' ≃ Fin s'.card) := ⟨s'.equivFin⟩
  refine ⟨s'.card + 3, Nat.le_add_left 3 _,
    Fin.append (fun i => g (e.symm i)) (fun _ : Fin 3 => x₀), ?_⟩
  have key2 : ∀ S : Set X, S = ∅ → m S = 0 := fun S h => by rw [h]; exact MeasureTheory.measure_empty
  apply key2
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨y, hne, hd⟩
  apply hne
  have h0 : dist x x₀ = dist y x₀ := by
    have h := hd (Fin.natAdd s'.card 0)
    simpa only [Fin.append_right] using h
  have hv : ∀ v : s', dist x (g v) = dist y (g v) := fun v => by
    have h := hd (Fin.castAdd 3 (e v))
    simpa only [Fin.append_left, Equiv.symm_apply_apply] using h
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h0
  have key : ∀ v : s', inner ℝ ((x : E) - (y : E)) (v : E) = 0 := by
    intro v
    have h1 := hv v
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h1
    have e1 : (x : E) - (g v : E) = ((x : E) - x₀) - (v : E) := by rw [← hg' v]; abel
    have e2 : (y : E) - (g v : E) = ((y : E) - x₀) - (v : E) := by rw [← hg' v]; abel
    rw [e1, e2] at h1
    have n1 := norm_sub_sq_real ((x : E) - x₀) (v : E)
    have n2 := norm_sub_sq_real ((y : E) - x₀) (v : E)
    rw [h1, h0] at n1
    have e3 : (x : E) - (y : E) = ((x : E) - x₀) - ((y : E) - x₀) := by abel
    rw [e3, inner_sub_left]
    linarith
  have hw : (x : E) - (y : E) ∈ Submodule.span ℝ (↑s' : Set E) := by
    rw [← hspan]
    have hx' : (x : E) - x₀ ∈ Submodule.span ℝ (Set.range fun x : X => x.1 - x₀.1) :=
      Submodule.subset_span ⟨x, rfl⟩
    have hy' : (y : E) - x₀ ∈ Submodule.span ℝ (Set.range fun x : X => x.1 - x₀.1) :=
      Submodule.subset_span ⟨y, rfl⟩
    have h := Submodule.sub_mem _ hx' hy'
    rwa [sub_sub_sub_cancel_right] at h
  have horth : ∀ z ∈ Submodule.span ℝ (↑s' : Set E), inner ℝ ((x : E) - (y : E)) z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem v hv => exact key ⟨v, hv⟩
    | zero => exact inner_zero_right _
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul c u _ hu => rw [inner_smul_right, hu, mul_zero]
  have hzero : (x : E) - (y : E) = 0 := inner_self_eq_zero.mp (horth _ hw)
  exact Subtype.ext (sub_eq_zero.mp hzero).symm
