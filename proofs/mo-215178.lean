import OMAStatements.S_mo_215178
import Mathlib

namespace OMA.S_mo_215178

open Filter Topology

private lemma mk_zero_ne_mk_one :
    (Quot.mk RelationOnSimplex ⟨0, by norm_num⟩ : Coequalizer) ≠
      Quot.mk RelationOnSimplex ⟨1, by norm_num⟩ := by
  intro heq
  let ind : Coequalizer → Prop :=
    Quot.lift (fun x : Simplex => x.1 = 0) (fun x y h => by
      simp only [RelationOnSimplex, half, Subtype.ext_iff] at h
      exact propext ⟨fun hx => by linarith, fun hy => by linarith⟩)
  have h0 : ind (Quot.mk RelationOnSimplex ⟨0, by norm_num⟩) := rfl
  rw [heq] at h0
  exact one_ne_zero h0

private noncomputable def invPowTwo (k : ℕ) : Simplex :=
  ⟨(1 / 2 : ℝ) ^ k, by
    refine ⟨by positivity, ?_⟩
    exact pow_le_one₀ (by norm_num) (by norm_num)⟩

private lemma mk_invPowTwo_eq_one (k : ℕ) :
    (Quot.mk RelationOnSimplex (invPowTwo k) : Coequalizer) =
      Quot.mk RelationOnSimplex ⟨1, by norm_num⟩ := by
  induction k with
  | zero =>
    exact congrArg (Quot.mk RelationOnSimplex) (Subtype.ext (by simp [invPowTwo]))
  | succ k ih =>
    have hrel : RelationOnSimplex (invPowTwo k) (invPowTwo (k + 1)) := by
      apply Subtype.ext
      simp only [half, invPowTwo, pow_succ, div_eq_mul_inv]
      ring
    exact (Quot.sound hrel).symm.trans ih

private theorem w_main : ¬ T1Space Coequalizer := by
  intro hT1
  let q1 : Coequalizer := Quot.mk RelationOnSimplex ⟨1, by norm_num⟩
  have hclosed_q1 : IsClosed ({q1} : Set Coequalizer) := isClosed_singleton
  have hcont : Continuous (Quot.mk RelationOnSimplex : Simplex → Coequalizer) :=
    continuous_quot_mk
  have hclosed_pre : IsClosed ((Quot.mk RelationOnSimplex : Simplex → Coequalizer) ⁻¹' {q1}) :=
    hclosed_q1.preimage hcont
  have hmem_seq : ∀ k : ℕ, invPowTwo k ∈
      (Quot.mk RelationOnSimplex : Simplex → Coequalizer) ⁻¹' {q1} := fun k =>
    mk_invPowTwo_eq_one k
  have htend : Tendsto invPowTwo atTop (𝓝 (⟨0, by norm_num⟩ : Simplex)) := by
    rw [tendsto_subtype_rng]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmem0 : (⟨0, by norm_num⟩ : Simplex) ∈
      (Quot.mk RelationOnSimplex : Simplex → Coequalizer) ⁻¹' {q1} :=
    hclosed_pre.mem_of_tendsto htend (Eventually.of_forall hmem_seq)
  exact mk_zero_ne_mk_one hmem0

end OMA.S_mo_215178

theorem OMA.solution : type_of% @OMA.S_mo_215178.main := OMA.S_mo_215178.w_main
