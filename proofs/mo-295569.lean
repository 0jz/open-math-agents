import OMAStatements.S_mo_295569
import Mathlib

open scoped Manifold ContDiff

noncomputable def OMA.cv : Fin 3 → ℝ := fun _ => 1

noncomputable def OMA.cf : ℝ → (Fin 3 → ℝ) := fun x => x ^ 3 • OMA.cv

theorem OMA.cf_contMDiff : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin 3 → ℝ)) ∞ OMA.cf := by
  apply ContDiff.contMDiff
  unfold OMA.cf
  fun_prop

theorem OMA.cf_emb : Topology.IsEmbedding (fun x : (Set.univ : Set ℝ) => OMA.cf x) := by
  have h1 : Topology.IsEmbedding (fun x : ℝ => x ^ 3) := by
    apply StrictMono.isEmbedding_of_ordConnected
    · exact Odd.strictMono_pow (by decide)
    · exact (isPreconnected_range (by fun_prop)).ordConnected
  have h2 : Topology.IsEmbedding (fun y : ℝ => y • OMA.cv) := by
    refine Function.LeftInverse.isEmbedding (f := fun w : Fin 3 → ℝ => w 0) ?_
      (by fun_prop) (by fun_prop)
    intro y
    simp [OMA.cv]
  exact (h2.comp h1).comp Topology.IsEmbedding.subtypeVal

theorem OMA.cf_deriv : HasDerivAt (fun x : ℝ => x ^ 3 • OMA.cv) (0 : Fin 3 → ℝ) 0 := by
  have h := (hasDerivAt_pow 3 (0 : ℝ)).smul_const OMA.cv
  simpa using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295569.main) := by
  intro h
  obtain ⟨g, hg, -, hinj, heq, -⟩ := h ℝ (Fin 3 → ℝ) ℝ (Fin 3 → ℝ) (by simp)
    Set.univ isClosed_univ OMA.cf OMA.cf_contMDiff OMA.cf_emb
  have hgf : g = OMA.cf := funext fun x => heq (Set.mem_univ x)
  have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) OMA.cf 0 = fderiv ℝ OMA.cf 0 :=
    mfderiv_eq_fderiv
  have h1 : fderiv ℝ OMA.cf 0 (1 : ℝ) = fderiv ℝ OMA.cf 0 (0 : ℝ) := by
    rw [map_zero]
    exact OMA.cf_deriv.deriv
  have hinj0 := hinj 0
  rw [hgf, hm] at hinj0
  have h10 : (1 : ℝ) = 0 := hinj0 h1
  exact one_ne_zero h10
