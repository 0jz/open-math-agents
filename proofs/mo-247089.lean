import OMAStatements.S_mo_247089
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

open NumberField OMA.S_mo_247089
open scoped NumberField

namespace OMA.S_mo_247089

section

variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [Field K] [NumberField K]

private lemma finite_congruenceQuotient (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [NumberField K] : Finite (𝓞 K ⧸ congruenceIdeal p K) := by
  apply Ideal.finiteQuotientOfFreeOfNeBot
  exact mt Ideal.span_singleton_eq_bot.mp
    (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

private lemma logExponent_pos (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    0 < logExponent p K := by
  let _ := finite_congruenceQuotient p K
  exact Nat.mul_pos Nat.card_pos (NumberField.Units.torsionOrder_pos K)

private lemma embedInteger_norm_le_one (σ : Embeddings p K) (x : 𝓞 K) :
    ‖σ (algebraMap (𝓞 K) K x)‖ ≤ 1 := by
  have hint : IsIntegral ℤ (σ (algebraMap (𝓞 K) K x)) :=
    (RingOfIntegers.isIntegral_coe x).map_of_comp_eq (RingHom.id ℤ) σ.toRingHom
      (RingHom.ext_int _ _)
  have hv := (PadicComplexInt.integers p).isIntegral_iff_v_le_one.mp
    (hint.tower_top (A := 𝓞_ℂ_[p]))
  rw [PadicComplex.norm_eq_norm]
  exact Valued.toNormedField.norm_le_one_iff.mpr hv

private lemma embedUnit_norm (σ : Embeddings p K) (u : (𝓞 K)ˣ) :
    ‖embedUnit σ u‖ = 1 := by
  have h₁ := embedInteger_norm_le_one σ (u : 𝓞 K)
  have h₂ := embedInteger_norm_le_one σ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  have hmul : embedUnit σ u * embedUnit σ u⁻¹ = 1 := by
    simp only [embedUnit, ← map_mul, Units.mul_inv, map_one]
  have hprod : ‖embedUnit σ u‖ * ‖embedUnit σ u⁻¹‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  refine le_antisymm h₁ ?_
  calc
    1 = ‖embedUnit σ u‖ * ‖embedUnit σ u⁻¹‖ := hprod.symm
    _ ≤ ‖embedUnit σ u‖ := mul_le_of_le_one_right (norm_nonneg _) h₂

private lemma padicComplex_norm_natCast (m : ℕ) :
    ‖(m : ℂ_[p])‖ = ‖(m : ℚ_[p])‖ := by
  simpa only [map_natCast, PadicComplex.coe_natCast] using
    PadicComplex.norm_extends' p (m : ℚ_[p])

private lemma embedUnit_pow_sub_one_small (σ : Embeddings p K) (u : (𝓞 K)ˣ) :
    ‖embedUnit σ u ^ logExponent p K - 1‖ ≤ 1 / 8 := by
  let I := congruenceIdeal p K
  let q := Ideal.Quotient.mk I
  let _ := finite_congruenceQuotient p K
  have hq : (Units.map q.toMonoidHom u) ^ logExponent p K = 1 := by
    change (Units.map q.toMonoidHom u) ^
      (Nat.card ((𝓞 K ⧸ I)ˣ) * NumberField.Units.torsionOrder K) = 1
    rw [pow_mul, pow_card_eq_one', one_pow]
  have hz : q ((u : 𝓞 K) ^ logExponent p K - 1) = 0 := by
    have h := congrArg (fun v : (𝓞 K ⧸ I)ˣ => (v : 𝓞 K ⧸ I)) hq
    simpa [map_sub, map_pow] using sub_eq_zero.mpr h
  have hm : (u : 𝓞 K) ^ logExponent p K - 1 ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp hz
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hm
  let f : 𝓞 K →+* ℂ_[p] := σ.toRingHom.comp (algebraMap (𝓞 K) K)
  have heq : embedUnit σ u ^ logExponent p K - 1 = (p : ℂ_[p]) ^ 3 * f z := by
    simpa [f, embedUnit] using congrArg f hz
  have hp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [padicComplex_norm_natCast, Padic.norm_p]
  have hple : ‖(p : ℂ_[p])‖ ≤ 1 / 2 := by
    rw [hp, ← one_div]
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    exact one_div_le_one_div_of_le (by norm_num) h
  rw [heq, norm_mul, norm_pow]
  calc
    ‖(p : ℂ_[p])‖ ^ 3 * ‖f z‖ ≤ ‖(p : ℂ_[p])‖ ^ 3 :=
      mul_le_of_le_one_right (by positivity) (embedInteger_norm_le_one σ z)
    _ ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hple 3
    _ = 1 / 8 := by norm_num

private lemma inv_norm_natCast_le (m : ℕ) (hm : 0 < m) :
    ‖(m : ℂ_[p])‖⁻¹ ≤ (m : ℝ) := by
  rw [padicComplex_norm_natCast,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm.ne'),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd hm (pow_padicValNat_dvd (p := p) (n := m))

private lemma logTerm_norm_le (t : ℂ_[p]) (ht : ‖t‖ ≤ 1 / 8) (n : ℕ) :
    ‖logTerm p t n‖ ≤ ‖t‖ * (1 / 4 : ℝ) ^ n := by
  have hn : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (show n + 1 ≤ 2 ^ n by
      simpa using (Nat.choose_succ_le_two_pow n 1))
  have hd : ‖((n + 1 : ℕ) : ℂ_[p])‖⁻¹ ≤ (2 : ℝ) ^ n := by
    exact (inv_norm_natCast_le (n + 1) (Nat.succ_pos n)).trans (by exact_mod_cast hn)
  have hbase : 2 * ‖t‖ ≤ 1 / 4 := by linarith
  rw [logTerm, norm_div, norm_mul, norm_pow, norm_neg, div_eq_mul_inv]
  calc
    ‖t‖ ^ n * ‖t‖ * ‖((n + 1 : ℕ) : ℂ_[p])‖⁻¹ ≤ ‖t‖ ^ n * ‖t‖ * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = ‖t‖ * (2 * ‖t‖) ^ n := by rw [mul_pow]; ring
    _ ≤ ‖t‖ * (1 / 4 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (norm_nonneg _)

private lemma logSeries_eq_zero_iff (t : ℂ_[p]) (ht : ‖t‖ ≤ 1 / 8) :
    (∑' n : ℕ, logTerm p t n) = 0 ↔ t = 0 := by
  have hgeo := summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hs : Summable (fun n : ℕ => ‖logTerm p t n‖) :=
    (hgeo.mul_left ‖t‖).of_nonneg_of_le (fun _ => norm_nonneg _) (logTerm_norm_le t ht)
  have htail : Summable (fun n : ℕ => ‖logTerm p t (n + 1)‖) :=
    (summable_nat_add_iff 1).mpr hs
  have hle : ‖∑' n : ℕ, logTerm p t (n + 1)‖ ≤ ‖t‖ / 3 := by
    refine (norm_tsum_le_tsum_norm htail).trans ?_
    have hm : ∀ n : ℕ, ‖logTerm p t (n + 1)‖ ≤ (‖t‖ * (1 / 4)) * (1 / 4 : ℝ) ^ n := by
      intro n
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using logTerm_norm_le t ht (n + 1)
    refine (htail.tsum_mono (hgeo.mul_left (‖t‖ * (1 / 4))) hm).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  constructor
  · intro hz
    have hsplit := hs.of_norm.tsum_eq_zero_add
    rw [hz, show logTerm p t 0 = t by simp [logTerm]] at hsplit
    have heq : t = -(∑' n : ℕ, logTerm p t (n + 1)) := eq_neg_of_add_eq_zero_left hsplit.symm
    have hn : ‖t‖ ≤ ‖t‖ / 3 := by
      calc
        ‖t‖ = ‖∑' n : ℕ, logTerm p t (n + 1)‖ := by
          simpa only [norm_neg] using congrArg norm heq
        _ ≤ ‖t‖ / 3 := hle
    exact norm_le_zero_iff.mp (by linarith [norm_nonneg t])
  · rintro rfl
    simp [logTerm]

private lemma embedUnit_log_eq_zero_iff (σ : Embeddings p K) (u : (𝓞 K)ˣ) :
    unitLog p K (embedUnit σ u) = 0 ↔ IsOfFinOrder u := by
  have hpos := logExponent_pos p K
  have hcast : (logExponent p K : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [unitLog, div_eq_zero_iff, or_iff_left hcast,
    logSeries_eq_zero_iff _ (embedUnit_pow_sub_one_small σ u), sub_eq_zero]
  have hpow : embedUnit σ u ^ logExponent p K = 1 ↔ u ^ logExponent p K = 1 := by
    let f : 𝓞 K →+* ℂ_[p] := σ.toRingHom.comp (algebraMap (𝓞 K) K)
    have hf : Function.Injective f :=
      σ.injective.comp RingOfIntegers.coe_injective
    change f (u : 𝓞 K) ^ logExponent p K = 1 ↔ u ^ logExponent p K = 1
    rw [← map_pow, ← map_one f, hf.eq_iff]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      (Units.ext_iff (u := u ^ logExponent p K) (v := 1)).symm
  rw [hpow]
  constructor
  · intro h
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hpos, h⟩
  · intro h
    have ht : u ∈ NumberField.Units.torsion K := (CommGroup.mem_torsion u).mpr h
    have hr := (NumberField.Units.rootsOfUnity_eq_torsion K).symm ▸ ht
    have hu := (mem_rootsOfUnity _ _).mp hr
    rw [logExponent, Nat.mul_comm, pow_mul, hu, one_pow]

private lemma fundSystem_not_torsion (i : Fin (NumberField.Units.rank K)) :
    ¬ IsOfFinOrder (NumberField.Units.fundSystem K i) := by
  intro ht
  have hz := (NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff).mpr
    ((CommGroup.mem_torsion (NumberField.Units.fundSystem K i)).mpr ht)
  rw [NumberField.Units.logEmbedding_fundSystem] at hz
  exact (NumberField.Units.basisUnitLattice K).ne_zero i (Subtype.ext hz)

private lemma regulator_rank_pos_iff :
    0 < (regulatorMatrix p K).rank ↔ 0 < NumberField.Units.rank K := by
  constructor
  · have h := (regulatorMatrix p K).rank_le_card_width
    rw [Fintype.card_fin] at h
    exact fun hp => hp.trans_le h
  · intro h
    let i : Fin (NumberField.Units.rank K) := ⟨0, h⟩
    let σ : Embeddings p K := IsAlgClosed.lift
    let M := regulatorMatrix p K
    have hentry : M σ i ≠ 0 := fun hz =>
      fundSystem_not_torsion i ((embedUnit_log_eq_zero_iff σ _).mp hz)
    rw [Matrix.rank_eq_finrank_span_cols]
    let S := Submodule.span ℂ_[p] (Set.range M.col)
    let _ : Module.Finite ℂ_[p] S :=
      Module.Finite.of_fg (Submodule.fg_span (Set.finite_range M.col))
    apply Module.finrank_pos_iff.mpr
    let c : S := ⟨M.col i, Submodule.subset_span ⟨i, rfl⟩⟩
    refine (nontrivial_iff_exists_ne (0 : S)).mpr ⟨c, ?_⟩
    intro hz
    exact hentry (congrFun (congrArg Subtype.val hz) σ)

end

end OMA.S_mo_247089

theorem OMA.solution : type_of% @OMA.S_mo_247089.main := by
  intro p hp K hK hnum
  refine ⟨fun σ u => ⟨embedUnit_norm σ u, embedUnit_log_eq_zero_iff σ u⟩, ?_⟩
  let A : Matrix (Embeddings p K) (Fin (NumberField.Units.rank K)) ℚ := fun _ _ => 1
  have hA : (A.map fun a => unitLog p K (a : ℂ_[p])) = 0 := by
    ext σ i
    change unitLog p K ((1 : ℚ) : ℂ_[p]) = 0
    simp [unitLog, logTerm]
  refine ⟨A, fun σ i => ?_, ?_, ?_⟩
  · simp [A, embedUnit_norm]
  · rw [hA, Matrix.rank_zero]
  · rw [hA, Matrix.rank_zero, regulator_rank_pos_iff]
