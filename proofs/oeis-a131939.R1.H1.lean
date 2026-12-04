import OMAReductions.R_oeis_a131939_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a131939_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · refine ⟨27, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 0).all (fun k => (Nat.primeFactorsList (28 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 28) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 28 + (j - 28) = j by omega] at hk
  · refine ⟨18, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 1).all (fun k => (Nat.primeFactorsList (19 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 19) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 19 + (j - 19) = j by omega] at hk
  · refine ⟨63, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 2).all (fun k => (Nat.primeFactorsList (64 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 64) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 64 + (j - 64) = j by omega] at hk
  · refine ⟨8, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 3).all (fun k => (Nat.primeFactorsList (9 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 9) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 9 + (j - 9) = j by omega] at hk
  · refine ⟨45, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 4).all (fun k => (Nat.primeFactorsList (46 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 46) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 46 + (j - 46) = j by omega] at hk
  · refine ⟨12, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 5).all (fun k => (Nat.primeFactorsList (13 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 13) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 13 + (j - 13) = j by omega] at hk
  · refine ⟨20, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 6).all (fun k => (Nat.primeFactorsList (21 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 21) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 21 + (j - 21) = j by omega] at hk
  · refine ⟨130, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 7).all (fun k => (Nat.primeFactorsList (131 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 131) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 131 + (j - 131) = j by omega] at hk
  · refine ⟨138, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 8).all (fun k => (Nat.primeFactorsList (139 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 139) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 139 + (j - 139) = j by omega] at hk
  · refine ⟨154, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 9).all (fun k => (Nat.primeFactorsList (155 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 155) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 155 + (j - 155) = j by omega] at hk
  · refine ⟨52, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 10).all (fun k => (Nat.primeFactorsList (53 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 53) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 53 + (j - 53) = j by omega] at hk
  · refine ⟨30, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 11).all (fun k => (Nat.primeFactorsList (31 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 31) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 31 + (j - 31) = j by omega] at hk
  · refine ⟨561, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 12).all (fun k => (Nat.primeFactorsList (562 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 562) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 562 + (j - 562) = j by omega] at hk
  · refine ⟨78, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 13).all (fun k => (Nat.primeFactorsList (79 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 79) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 79 + (j - 79) = j by omega] at hk
  · refine ⟨1194, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 14).all (fun k => (Nat.primeFactorsList (1195 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 1195) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 1195 + (j - 1195) = j by omega] at hk
  · refine ⟨1930, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 15).all (fun k => (Nat.primeFactorsList (1931 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 1931) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 1931 + (j - 1931) = j by omega] at hk
  · refine ⟨4277, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 16).all (fun k => (Nat.primeFactorsList (4278 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 4278) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 4278 + (j - 4278) = j by omega] at hk
  · refine ⟨292, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 17).all (fun k => (Nat.primeFactorsList (293 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 293) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 293 + (j - 293) = j by omega] at hk
  · refine ⟨5343, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 18).all (fun k => (Nat.primeFactorsList (5344 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 5344) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 5344 + (j - 5344) = j by omega] at hk
  · refine ⟨26353, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, by unfold OMA.S_oeis_a131939.IsThreeAlmostPrime; decide +kernel, fun j h1 h2 => ?_⟩
    have hall : (List.range 19).all (fun k => (Nat.primeFactorsList (26354 + k)).length != 3) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall (j - 26354) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hk
    rwa [show 26354 + (j - 26354) = j by omega] at hk
