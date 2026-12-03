import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H3_R1

open Nat Set Filter
open scoped Topology Classical

namespace OMA.E417H3

theorem D_eq (n : ℕ) (c : ℕ) :
    totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ (c : ℝ) * n} =
      ↑((Finset.Icc 1 (c * n)).image totient) := by
  ext k
  simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_Icc, Set.mem_Icc]
  constructor
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    exact ⟨m, ⟨h1, by exact_mod_cast h2⟩, rfl⟩
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    exact ⟨m, ⟨h1, by exact_mod_cast h2⟩, rfl⟩

end OMA.E417H3

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1.H1 := by
  rintro ⟨M, hM1, hM⟩
  intro D W
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  refine ⟨1 / (M : ℝ), by positivity, ?_⟩
  rw [Filter.frequently_atTop]
  intro X
  obtain ⟨n, hn, hn1, hc⟩ := hM ⌈X⌉₊
  refine ⟨n, le_trans (Nat.le_ceil X) (by exact_mod_cast hn), ?_⟩
  have hD : D n = ↑((Finset.Icc 1 n).image totient) := by
    have := OMA.E417H3.D_eq n 1
    simp only [Nat.cast_one, one_mul] at this
    exact this
  have hD2 : D (2 * n) = ↑((Finset.Icc 1 (2 * n)).image totient) := by
    have := OMA.E417H3.D_eq n 2
    simp only [Nat.cast_ofNat] at this
    exact this
  have hset : ((W n \ D n) ∩ {k : ℕ | (n : ℝ) / 2 < (k : ℝ)}) =
      ↑((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter
        (fun k => n < 2 * k ∧ k ≤ n)) := by
    show (({k : ℕ | (k : ℝ) ≤ n} ∩ D (2 * n)) \ D n) ∩ {k : ℕ | (n : ℝ) / 2 < (k : ℝ)} = _
    rw [hD, hD2]
    ext k
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.coe_filter,
      Finset.mem_coe, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨h2, h3⟩, ?_, by exact_mod_cast h1⟩
      have : (n : ℝ) < 2 * (k : ℝ) := by linarith
      exact_mod_cast this
    · rintro ⟨⟨h2, h3⟩, h4, h1⟩
      refine ⟨⟨⟨by exact_mod_cast h1, h2⟩, h3⟩, ?_⟩
      have : (n : ℝ) < 2 * (k : ℝ) := by exact_mod_cast h4
      linarith
  rw [hset, hD, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hpos : (0 : ℝ) < (((Finset.Icc 1 n).image totient).card : ℝ) := by
    have : 0 < ((Finset.Icc 1 n).image totient).card :=
      Finset.card_pos.mpr ((Finset.nonempty_Icc.mpr hn1).image _)
    exact_mod_cast this
  rw [le_div_iff₀ hpos, div_mul_eq_mul_div, one_mul, div_le_iff₀ hMpos]
  have : (((Finset.Icc 1 n).image totient).card : ℝ) ≤ (M : ℝ) *
      (((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter
        (fun k => n < 2 * k ∧ k ≤ n)).card : ℝ) := by exact_mod_cast hc
  linarith
