import OMAStatements.S_mo_281615
import Mathlib

open OMA.S_mo_281615
open scoped unitInterval

private lemma path_snd_const {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z]
    [TotallyDisconnectedSpace Z] (p : C(I, V × Z)) (t : I) :
    (p t).2 = (p 0).2 := by
  have hconn : IsPreconnected (Set.range (fun s : I => (p s).2)) :=
    isPreconnected_range (continuous_snd.comp p.continuous)
  exact TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _) hconn
    (Set.mem_range_self t) (Set.mem_range_self 0)

theorem OMA.solution : type_of% @OMA.S_mo_281615.main := by
  intro V Z _ _ _ _ U hU
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨p, hpU, rfl⟩
  let Φ : V × V × Z → C(I, V × Z) := fun q =>
    ⟨fun t =>
      ((p t).1 + (1 - (t : ℝ)) • (q.1 - (p 0).1) + (t : ℝ) • (q.2.1 - (p 1).1), q.2.2),
      by fun_prop⟩
  have hΦ_cont : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry Φ ?_
    change Continuous (fun x : (V × V × Z) × I =>
      ((p x.2).1 + (1 - (x.2 : ℝ)) • (x.1.1 - (p 0).1) + (x.2 : ℝ) • (x.1.2.1 - (p 1).1),
        x.1.2.2))
    fun_prop
  let ψ : (V × Z) × (V × Z) → V × V × Z := fun w => (w.1.1, w.2.1, w.1.2)
  have hψ_cont : Continuous ψ := by fun_prop
  let O : Set (Set.range (endpoints (X := V × Z))) :=
    Subtype.val ⁻¹' (ψ ⁻¹' (Φ ⁻¹' U))
  refine ⟨O, ?_, (hU.preimage hΦ_cont).preimage hψ_cont |>.preimage continuous_subtype_val, ?_⟩
  · rintro ⟨⟨⟨v0, z0⟩, ⟨v1, z1⟩⟩, ⟨q, hq⟩⟩ hw
    have hz : z1 = z0 := by
      have h1 : (q 1).2 = (q 0).2 := path_snd_const q 1
      have hq0 : q 0 = (v0, z0) := congrArg Prod.fst hq
      have hq1 : q 1 = (v1, z1) := congrArg Prod.snd hq
      rw [hq1, hq0] at h1
      exact h1
    refine ⟨Φ (v0, v1, z0), hw, ?_⟩
    apply Subtype.ext
    change endpoints (Φ (v0, v1, z0)) = ((v0, z0), (v1, z1))
    unfold endpoints
    ext <;> simp [Φ, hz]
  · change Φ ((p 0).1, (p 1).1, (p 0).2) ∈ U
    have hpeq : Φ ((p 0).1, (p 1).1, (p 0).2) = p := by
      ext t
      · simp [Φ]
      · simp [Φ, path_snd_const p t]
    rwa [hpeq]
