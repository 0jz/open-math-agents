import OMAStatements.S_mo_218464
import Mathlib

namespace W275b

open Classical in
noncomputable def F (p : Ultrafilter ℕ+) (x : ℕ → Bool) (i : ℕ) : Bool :=
  decide ({n : ℕ+ | x ((n : ℕ) + i) = true} ∈ p)

lemma F_mem (p : Ultrafilter ℕ+) (x : ℕ → Bool) (i : ℕ) :
    F p x i = true ↔ {n : ℕ+ | x ((n : ℕ) + i) = true} ∈ p := by
  unfold F; simp

lemma F_cont (x : ℕ → Bool) (i : ℕ) : Continuous (fun p : Ultrafilter ℕ+ => F p x i) := by
  rw [continuous_discrete_rng]
  intro b
  have h1 : (fun p : Ultrafilter ℕ+ => F p x i) ⁻¹' {true} =
      {p : Ultrafilter ℕ+ | {n : ℕ+ | x ((n : ℕ) + i) = true} ∈ p} := by
    ext p; simp [F_mem]
  cases b
  · have h2 : (fun p : Ultrafilter ℕ+ => F p x i) ⁻¹' {false} =
        ({p : Ultrafilter ℕ+ | {n : ℕ+ | x ((n : ℕ) + i) = true} ∈ p})ᶜ := by
      ext p; simp [← F_mem]
    rw [h2]
    exact (ultrafilter_isClosed_basic _).isOpen_compl
  · rw [h1]; exact ultrafilter_isOpen_basic _

end W275b

open Classical W275b in
theorem OMA.solution : type_of% @OMA.S_mo_218464.main := by
  let e : cantorSet ≃ₜ (ℕ → Bool) := cantorSetHomeomorphNatToBool
  refine ⟨fun p c => e.symm (F p (e c)), ?_, ?_⟩
  · refine Topology.IsClosedEmbedding.isEmbedding ?_
    · apply Continuous.isClosedEmbedding
      · refine continuous_pi fun c => e.symm.continuous.comp ?_
        exact continuous_pi fun i => F_cont (e c) i
      · intro p q hpq
        have hF : ∀ x, F p x = F q x := by
          intro x
          have := congrFun hpq (e.symm x)
          simpa using congrArg e this
        ext S
        let x : ℕ → Bool := fun k => decide (∃ n ∈ S, (n : ℕ) = k)
        have hS : {n : ℕ+ | x ((n : ℕ) + 0) = true} = S := by
          ext n; simp [x]
        have := congrFun (hF x) 0
        rw [← hS]
        rw [← F_mem, ← F_mem, this]
  · intro p q
    funext c
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    congr 1
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [F_mem, F_mem]
    have h1 : {n : ℕ+ | F q (e c) ((n:ℕ) + i) = true} =
        {n : ℕ+ | {m : ℕ+ | e c ((m:ℕ) + ((n:ℕ) + i)) = true} ∈ q} := by
      ext n; simp [F_mem]
    rw [h1]
    show {n : ℕ+ | {m : ℕ+ | e c (((n + m : ℕ+) : ℕ) + i) = true} ∈ q} ∈ p ↔ _
    have h2 : ∀ n m : ℕ+, ((n + m : ℕ+) : ℕ) + i = (m:ℕ) + ((n:ℕ) + i) := by
      intro n m; rw [PNat.add_coe]; ring
    simp only [h2]
