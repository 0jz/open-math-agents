import OMAStatements.S_mo_436293
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

open scoped BigOperators DirectSum Function
open Module.End

namespace OMA.S_mo_436293

noncomputable section

open scoped Classical

variable {n : ℕ} {ν μ : Shape n}

private theorem relabel_mul (σ τ : Equiv.Perm (Fin n)) (s : Tabloid ν) :
    relabel σ (relabel τ s) = relabel (σ * τ) s := by
  apply Subtype.ext
  rfl

private theorem relabel_one (s : Tabloid ν) :
    relabel (1 : Equiv.Perm (Fin n)) s = s := by
  apply Subtype.ext
  rfl

private def relabelEquiv (ν : Shape n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Tabloid ν) where
  toFun := relabel σ
  invFun := relabel σ⁻¹
  left_inv t := by rw [relabel_mul, inv_mul_cancel, relabel_one]
  right_inv t := by rw [relabel_mul, mul_inv_cancel, relabel_one]

private theorem action_mul (σ τ : Equiv.Perm (Fin n)) :
    permutationAction ν (σ * τ) = permutationAction ν σ * permutationAction ν τ := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro t
  change v (relabel (σ * τ)⁻¹ t) = v (relabel τ⁻¹ (relabel σ⁻¹ t))
  rw [relabel_mul, mul_inv_rev]

private theorem action_apply (σ : Equiv.Perm (Fin n))
    (v : PermutationModule ν) (s : Tabloid ν) :
    permutationAction ν σ v s = v (relabel σ⁻¹ s) := rfl

private theorem action_swap_symmetric (i j : Fin n) :
    (permutationAction ν (Equiv.swap i j)).IsSymmetric := by
  intro v w
  simp only [PiLp.inner_apply, action_apply, Equiv.swap_inv]
  let e := relabelEquiv ν (Equiv.swap i j)
  calc
    (∑ t, inner ℂ (v (relabel (Equiv.swap i j) t)) (w t)) =
        ∑ t, inner ℂ (v (e t)) (w (relabel (Equiv.swap i j) (e t))) := by
          apply Finset.sum_congr rfl
          intro t _
          change _ = inner ℂ (v (relabel (Equiv.swap i j) t))
            (w (relabel (Equiv.swap i j) (relabel (Equiv.swap i j) t)))
          rw [relabel_mul, Equiv.swap_mul_self, relabel_one]
    _ = _ := Equiv.sum_comp e (fun t => inner ℂ (v t) (w (relabel (Equiv.swap i j) t)))

private theorem jm_symmetric (i : Fin n) : (jucysMurphy ν i).IsSymmetric := by
  apply LinearMap.isSymmetric_sum
  intro j _
  exact action_swap_symmetric _ _

private theorem swap_preserves_prefix {i j : Fin n} (k : {k : Fin n // k < i})
    (hij : i < j) (a : Fin n) :
    Equiv.swap k.val i a < j ↔ a < j := by
  rw [Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · simp [h₁, hij, k.property.trans hij]
  · simp [h₂, hij, k.property.trans hij]
  · rfl

private theorem action_swap_comm_jm {i j : Fin n} (k : {k : Fin n // k < i})
    (hij : i < j) :
    Commute (permutationAction ν (Equiv.swap k.val i)) (jucysMurphy ν j) := by
  change _ * _ = _ * _
  rw [jucysMurphy, Finset.mul_sum, Finset.sum_mul]
  simp only [← action_mul]
  let σ := Equiv.swap k.val i
  have hσ : σ j = j := Equiv.swap_apply_of_ne_of_ne (k.property.trans hij).ne' hij.ne'
  let e : Equiv.Perm {a : Fin n // a < j} := σ.subtypePerm (swap_preserves_prefix k hij)
  calc
    (∑ a : {a : Fin n // a < j}, permutationAction ν (σ * Equiv.swap a.val j)) =
        ∑ a : {a : Fin n // a < j}, permutationAction ν (Equiv.swap (e a).val j * σ) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Equiv.mul_swap_eq_swap_mul, hσ]
          rfl
    _ = _ := Equiv.sum_comp e (fun a => permutationAction ν (Equiv.swap a.val j * σ))

private theorem jm_commute : Pairwise (Commute on (jucysMurphy ν)) := by
  intro i j hij
  have aux : ∀ {a b : Fin n}, a < b → Commute (jucysMurphy ν a) (jucysMurphy ν b) := by
    intro a b hab
    change _ * _ = _ * _
    rw [jucysMurphy, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => action_swap_comm_jm c hab)
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux h
  · exact (aux h).symm

private theorem jm_internal (ν : Shape n) : DirectSum.IsInternal (joint ν) := by
  classical
  exact LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute jm_symmetric jm_commute

private theorem jm_eigenBasis (ν : Shape n) (h : DirectSum.IsInternal (joint ν)) :
    ∃ B : Module.Basis (Σ a : Fin n → ℂ, Fin (Module.finrank ℂ (joint ν a)))
        ℂ (PermutationModule ν),
      ∀ a j i, jucysMurphy ν i (B ⟨a, j⟩) = a i • B ⟨a, j⟩ := by
  classical
  let b := fun a => Module.finBasis ℂ (joint ν a)
  refine ⟨h.collectedBasis b, ?_⟩
  intro a j i
  simp only [DirectSum.IsInternal.collectedBasis_coe]
  exact mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (b a j).property i)

private theorem project_mem (h : DirectSum.IsInternal (joint ν)) (a : Fin n → ℂ)
    (v : PermutationModule ν) : project h a v ∈ joint ν a := by
  exact (DirectSum.component ℂ (Fin n → ℂ) (fun b => joint ν b) a
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap (joint ν)) h).symm v)).property

private theorem project_of_mem (h : DirectSum.IsInternal (joint ν))
    {a : Fin n → ℂ} {v : PermutationModule ν} (hv : v ∈ joint ν a) :
    project h a v = v := by
  classical
  change ((LinearEquiv.ofBijective (DirectSum.coeLinearMap (joint ν)) h).symm v a :
    PermutationModule ν) = v
  rw [h.ofBijective_coeLinearMap_of_mem hv]

private theorem project_of_mem_ne (h : DirectSum.IsInternal (joint ν))
    {a b : Fin n → ℂ} (hab : b ≠ a) {v : PermutationModule ν}
    (hv : v ∈ joint ν b) : project h a v = 0 := by
  classical
  change ((LinearEquiv.ofBijective (DirectSum.coeLinearMap (joint ν)) h).symm v a :
    PermutationModule ν) = 0
  rw [h.ofBijective_coeLinearMap_of_mem_ne hab hv]
  rfl

private theorem project_span (h : DirectSum.IsInternal (joint ν)) (a : Fin n → ℂ)
    {ι : Type} (B : Module.Basis ι ℂ (PermutationModule ν)) :
    Submodule.span ℂ (Set.range fun i => project h a (B i)) = joint ν a := by
  change Submodule.span ℂ (Set.range (project h a ∘ B)) = joint ν a
  rw [Set.range_comp, ← Submodule.map_span, B.span_eq, Submodule.map_top]
  apply le_antisymm
  · rintro v ⟨w, rfl⟩
    exact project_mem h a w
  · intro v hv
    exact ⟨v, project_of_mem h hv⟩

private theorem rowCounts_relabel (σ : Equiv.Perm (Fin n)) (s : Tabloid μ)
    (t : Tabloid ν) (i j : ℕ) :
    rowCounts (relabel σ s) t i j = rowCounts s (relabel σ⁻¹ t) i j := by
  unfold rowCounts
  apply Finset.card_equiv σ.symm
  intro a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (s.val (σ.symm a) = i ∧ t.val a = j) ↔
    (s.val (σ.symm a) = i ∧ t.val (σ (σ.symm a)) = j)
  rw [σ.apply_symm_apply]

private theorem james_permutation (T : SemistandardYoungTableau μ.val)
    (σ : Equiv.Perm (Fin n)) (v : PermutationModule μ) :
    jamesMap (ν := ν) T (permutationAction μ σ v) =
      permutationAction ν σ (jamesMap T v) := by
  classical
  apply PiLp.ext
  intro t
  change (∑ s : Tabloid μ,
      if ∀ i j, rowCounts s t i j = tableauRowCounts T i j then v (relabel σ⁻¹ s) else 0) =
    ∑ s : Tabloid μ, if ∀ i j, rowCounts s (relabel σ⁻¹ t) i j = tableauRowCounts T i j
      then v s else 0
  let e := relabelEquiv μ σ
  rw [← Equiv.sum_comp e (fun s => if ∀ i j, rowCounts s t i j = tableauRowCounts T i j
    then v (relabel σ⁻¹ s) else 0)]
  apply Finset.sum_congr rfl
  intro s _
  dsimp [e, relabelEquiv]
  simp only [rowCounts_relabel, relabel_mul, inv_mul_cancel, relabel_one]

private theorem james_jm (T : SemistandardYoungTableau μ.val)
    (i : Fin n) (v : PermutationModule μ) :
    jamesMap (ν := ν) T (jucysMurphy μ i v) =
      jucysMurphy ν i (jamesMap T v) := by
  simp only [jucysMurphy, LinearMap.sum_apply, map_sum, james_permutation]

private theorem james_joint (T : SemistandardYoungTableau μ.val) {a : Fin n → ℂ}
    {v : PermutationModule μ} (hv : v ∈ joint μ a) : jamesMap (ν := ν) T v ∈ joint ν a := by
  apply (Submodule.mem_iInf _).mpr
  intro i
  apply mem_eigenspace_iff.mpr
  rw [← james_jm, mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i), map_smul]

private theorem project_james
    (hμ : DirectSum.IsInternal (joint μ)) (hν : DirectSum.IsInternal (joint ν))
    (T : SemistandardYoungTableau μ.val) (a : Fin n → ℂ) (v : PermutationModule μ) :
    project hν a (jamesMap T v) = jamesMap T (project hμ a v) := by
  classical
  obtain ⟨w, rfl⟩ := hμ.surjective v
  change project hν a (jamesMap T (DirectSum.coeLinearMap (joint μ) w)) =
    jamesMap T (project hμ a (DirectSum.coeLinearMap (joint μ) w))
  induction w using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of b x =>
      rw [DirectSum.coeLinearMap_of]
      have hx := james_joint (ν := ν) T x.property
      by_cases hba : b = a
      · subst b
        rw [project_of_mem hν hx, project_of_mem hμ x.property]
      · rw [project_of_mem_ne hν hba hx, project_of_mem_ne hμ hba x.property, map_zero]

end

end OMA.S_mo_436293

open OMA.S_mo_436293 in
theorem OMA.solution : type_of% @OMA.S_mo_436293.main := by
  classical
  intro n
  refine ⟨jm_internal, fun ν => jm_eigenBasis ν (jm_internal ν), ?_, ?_⟩
  · exact fun ν a _ B => project_span (jm_internal ν) a B
  · intro μ ν T _ a v
    exact ⟨fun hv => james_joint T hv, project_james (jm_internal μ) (jm_internal ν) T a v⟩
