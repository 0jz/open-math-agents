import OMAStatements.S_mo_215178
import Mathlib

open OMA.S_mo_215178 Filter Topology

private def z : Simplex := ⟨0, by norm_num⟩
private noncomputable def s (n : ℕ) : Simplex := ⟨(1/2 : ℝ)^n, pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
private lemma seqeq (n : ℕ) : Quot.mk RelationOnSimplex (s n) = Quot.mk RelationOnSimplex (s 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans (Quot.sound (r := RelationOnSimplex) (a := s n) (b := s (n+1)) ?_).symm ih
    apply Subtype.ext
    change (1/2 : ℝ)^n / 2 = (1/2 : ℝ)^(n+1)
    rw [pow_succ]; ring

private def test : Coequalizer → Prop := Quot.lift (fun x : Simplex => x.val = 0) (by
  intro a b h
  change half a = b at h
  subst b
  apply propext
  change a.val = 0 ↔ a.val / 2 = 0
  constructor <;> intro h <;> linarith)

theorem OMA.solution : type_of% @OMA.S_mo_215178.main := by
  intro h
  have hs : Tendsto s atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hc := (isClosed_singleton (x := Quot.mk RelationOnSimplex (s 0))).preimage continuous_quot_mk
  have he := hc.mem_of_tendsto hs (Eventually.of_forall seqeq)
  change Quot.mk RelationOnSimplex z = Quot.mk RelationOnSimplex (s 0) at he
  have ht := congrArg test he
  change ((0:ℝ) = 0) = ((1/2 : ℝ)^0 = 0) at ht
  norm_num at ht
