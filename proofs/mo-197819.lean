import OMAStatements.S_mo_197819

open OMA.S_mo_197819
open Set Topology

namespace OMA

abbrev Plane := Fin 2 → ℝ

lemma smoothDiff (f : Smooth Plane) : Differentiable ℝ (f : Plane → ℝ) :=
  (contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp)

lemma jetContinuous (k : ℕ) :
    @Continuous (Smooth Plane) _ (weakWhitneyTopology Plane) _
      (fun f => iteratedFDeriv ℝ k (f : Plane → ℝ) (0 : Plane)) := by
  letI := weakWhitneyTopology Plane
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let U : Set (Smooth Plane) := {g | ∀ x ∈ ({0} : Set Plane),
    ‖iteratedFDeriv ℝ k (g : Plane → ℝ) x - iteratedFDeriv ℝ k (f : Plane → ℝ) x‖ < ε}
  have hU : IsOpen U := TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨f, {0}, k, ε, isCompact_singleton, hε, rfl⟩
  filter_upwards [hU.mem_nhds (show f ∈ U by simpa [U] using hε)] with g hg
  exact (dist_eq_norm _ _).trans_lt (hg 0 (mem_singleton 0))

abbrev diag : Plane := fun _ => 1

lemma diagDeriv (f : Smooth Plane) :
    HasDerivAt (fun t : ℝ => f (t • diag)) (lineDeriv ℝ (f : Plane → ℝ) 0 diag) 0 := by
  have hf := ((smoothDiff f) 0).lineDifferentiableAt (v := diag) |>.hasLineDerivAt
  simpa [HasLineDerivAt] using hf

noncomputable def diagIdeal : Ideal (Smooth Plane) where
  carrier := {f | f 0 = 0 ∧ lineDeriv ℝ (f : Plane → ℝ) 0 diag = 0}
  zero_mem' := by
    change (0 : ℝ) = 0 ∧ lineDeriv ℝ (fun _ : Plane => (0 : ℝ)) 0 diag = 0
    exact ⟨rfl, (show HasLineDerivAt ℝ (fun _ : Plane => (0 : ℝ)) 0 0 diag from
      hasDerivAt_const 0 0).lineDeriv⟩
  add_mem' := by
    intro a b ha hb
    change a 0 = 0 ∧ lineDeriv ℝ (a : Plane → ℝ) 0 diag = 0 at ha
    change b 0 = 0 ∧ lineDeriv ℝ (b : Plane → ℝ) 0 diag = 0 at hb
    refine ⟨by change a 0 + b 0 = 0; simp [ha.1, hb.1], ?_⟩
    apply HasLineDerivAt.lineDeriv
    change HasDerivAt (fun t : ℝ => a (0 + t • diag) + b (0 + t • diag)) 0 0
    simpa [ha.2, hb.2] using (diagDeriv a).fun_add (diagDeriv b)
  smul_mem' := by
    intro a b hb
    change b 0 = 0 ∧ lineDeriv ℝ (b : Plane → ℝ) 0 diag = 0 at hb
    refine ⟨by change a 0 * b 0 = 0; simp [hb.1], ?_⟩
    apply HasLineDerivAt.lineDeriv
    change HasDerivAt (fun t : ℝ => a (0 + t • diag) * b (0 + t • diag)) 0 0
    simpa [hb.1, hb.2] using (diagDeriv a).fun_mul (diagDeriv b)

lemma diagIdeal_closed : @IsClosed (Smooth Plane) (weakWhitneyTopology Plane)
    (diagIdeal : Set (Smooth Plane)) := by
  letI := weakWhitneyTopology Plane
  have h₀ : Continuous (fun f : Smooth Plane => f 0) := by
    simpa using (jetContinuous 0).eval_const (fun _ : Fin 0 => (0 : Plane))
  have h₁ : Continuous (fun f : Smooth Plane => lineDeriv ℝ (f : Plane → ℝ) 0 diag) := by
    simpa [iteratedFDeriv_one_apply, DifferentiableAt.lineDeriv_eq_fderiv (smoothDiff _ _)] using
      (jetContinuous 1).eval_const (fun _ : Fin 1 => diag)
  exact (isClosed_eq h₀ continuous_const).inter (isClosed_eq h₁ continuous_const)

noncomputable def coord (i : Fin 2) : Smooth Plane :=
  ⟨(ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ),
    contMDiff_iff_contDiff.mpr (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).contDiff⟩

@[simp] lemma coord_apply (i : Fin 2) (p : Plane) : coord i p = p i := rfl

lemma diag_diff_mem : coord 0 - coord 1 ∈ diagIdeal := by
  change (0 : ℝ) - 0 = 0 ∧ lineDeriv ℝ (fun x : Plane => x 0 - x 1) 0 diag = 0
  refine ⟨sub_zero _, HasLineDerivAt.lineDeriv ?_⟩
  change HasDerivAt (fun t : ℝ => (0 + t • diag : Plane) 0 - (0 + t • diag : Plane) 1) 0 0
  simpa [diag] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

lemma diag_sq_mem : coord 0 * coord 0 ∈ diagIdeal := by
  change (0 : ℝ) * 0 = 0 ∧ lineDeriv ℝ (fun x : Plane => x 0 * x 0) 0 diag = 0
  refine ⟨mul_zero _, HasLineDerivAt.lineDeriv ?_⟩
  change HasDerivAt (fun t : ℝ => (0 + t • diag : Plane) 0 * (0 + t • diag : Plane) 0) 0 0
  simpa [diag, id] using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))

lemma diag_coord_not_mem : coord 0 ∉ diagIdeal := by
  intro h
  have hd : lineDeriv ℝ (fun x : Plane => x 0) 0 diag = 1 := by
    apply HasLineDerivAt.lineDeriv
    change HasDerivAt (fun t : ℝ => (0 + t • diag : Plane) 0) 1 0
    simp only [zero_add, Pi.smul_apply, diag, smul_eq_mul, mul_one]
    exact hasDerivAt_id (0 : ℝ)
  have hzero : lineDeriv ℝ (fun x : Plane => x 0) 0 diag = 0 := h.2
  exact one_ne_zero (hd.symm.trans hzero)

lemma partial_plane (β : Fin 2 → ℕ) (f : Plane → ℝ) :
    mixedPartial β f =
      (fun (h : Plane → ℝ) x => lineDeriv ℝ h x (Pi.single (0 : Fin 2) (1 : ℝ)))^[β 0]
      ((fun (h : Plane → ℝ) x => lineDeriv ℝ h x (Pi.single (1 : Fin 2) (1 : ℝ)))^[β 1] f) := by
  unfold mixedPartial
  rw [show List.ofFn (fun k : Fin 2 => k) = [0, 1] by decide]
  rfl

lemma diff_single (p : Plane) (j : Fin 2) :
    lineDeriv ℝ (fun x : Plane => x 0 - x 1) p (Pi.single j (1 : ℝ)) =
      (Pi.single j (1 : ℝ) : Plane) 0 - (Pi.single j (1 : ℝ) : Plane) 1 := by
  let L := (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)
  exact ((L.hasFDerivAt (x := p)).hasLineDerivAt (Pi.single j (1 : ℝ))).lineDeriv

lemma diag_vanishing (p : Plane) (α : Fin 2 → ℕ)
    (h : (diagIdeal : Set (Smooth Plane)) ⊆ vanishingSet p α) :
    coord 0 ∈ vanishingSet p α := by
  have hd := (h diag_diff_mem).2
  have hz0 : α 0 = 0 := by
    by_contra hn
    have H := hd (0 : Fin 2) 1 (by omega)
    rw [partial_plane] at H
    simp [show ¬ ((1 : Fin 2) < 0) by decide, show (1 : Fin 2) ≠ 0 by decide] at H
    change lineDeriv ℝ (fun x : Plane => x 0 - x 1) p (Pi.single (0 : Fin 2) (1 : ℝ)) = 0 at H
    rw [diff_single] at H
    norm_num [Pi.single_eq_of_ne, show (1 : Fin 2) ≠ 0 by decide,
      show (0 : Fin 2) ≠ 1 by decide] at H
  have hz1 : α 1 = 0 := by
    by_contra hn
    have H := hd (1 : Fin 2) 1 (by omega)
    rw [partial_plane] at H
    simp [hz0, show (0 : Fin 2) < 1 by decide] at H
    change lineDeriv ℝ (fun x : Plane => x 0 - x 1) p (Pi.single (1 : Fin 2) (1 : ℝ)) = 0 at H
    rw [diff_single] at H
    norm_num [Pi.single_eq_of_ne, show (1 : Fin 2) ≠ 0 by decide,
      show (0 : Fin 2) ≠ 1 by decide] at H
  have hz (k : Fin 2) : α k = 0 := by
    fin_cases k <;> assumption
  have hp : coord 0 p = 0 := by
    have hv := (h diag_sq_mem).1
    change coord 0 p * coord 0 p = 0 at hv
    exact (mul_eq_zero.mp hv).elim id id
  refine ⟨hp, fun j i hi => ?_⟩
  have hi0 : i = 0 := by rw [hz] at hi; omega
  simp [partial_plane, hz, hi0, hp]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197819.main) := by
  intro h
  obtain ⟨S, hS⟩ := h.2 2 diagIdeal diagIdeal_closed
  apply diag_coord_not_mem
  rw [← SetLike.mem_coe, hS]
  simp only [Set.mem_iInter]
  rintro ⟨p, α⟩ hp
  apply diag_vanishing
  intro f hf
  rw [hS] at hf
  exact Set.mem_iInter.mp (Set.mem_iInter.mp hf (p, α)) hp