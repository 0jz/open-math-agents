import OMAStatements.S_mo_331681
import Mathlib

open OMA.S_mo_331681

universe u v

theorem aux_prepend_single {k : Type u} {F : Type v} [Field k] {n : ℕ} (a : F)
    (t : Tuples F n) (c : k) :
    prepend (k := k) a (Finsupp.single t c) = Finsupp.single ((a, t) : Tuples F (n+1)) c := by
  simp [prepend, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem aux_bdry_single {k : Type u} {F : Type v} [Field k] (n : ℕ)
    (t : Tuples F (n+2)) (c : k) :
    boundary (n+1) (Finsupp.single t c) =
      c • (Finsupp.single t.2 (1 : k) - prepend t.1 (boundary n (Finsupp.single t.2 1))) := by
  simp [boundary, Finsupp.linearCombination_single]

theorem aux_bdry0_single {k : Type u} {F : Type v} [Field k]
    (s : Tuples F 1) (c : k) :
    boundary (k := k) (F := F) 0 (Finsupp.single s c) = Finsupp.single PUnit.unit c := by
  simp [boundary, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem aux_A {k : Type u} {F : Type v} [Field k] (n : ℕ) (a : F) (z : Chains k F (n+1)) :
    boundary (n+1) (prepend a z) = z - prepend a (boundary n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single t c =>
    rw [aux_prepend_single, aux_bdry_single]
    have e : (Finsupp.single t c : Chains k F (n+1)) = c • Finsupp.single t 1 :=
      (Finsupp.smul_single_one t c).symm
    rw [e]
    simp only [map_smul, smul_sub]

theorem aux_B {k : Type u} {F : Type v} [Field k] (n : ℕ) (z : Chains k F (n+2)) :
    boundary n (boundary (n+1) z) = 0 := by
  induction n with
  | zero =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg, add_zero]
    | single t c =>
      rw [aux_bdry_single, map_smul, map_sub, aux_bdry0_single, aux_prepend_single,
        aux_bdry0_single, sub_self, smul_zero]
  | succ m ih =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg, add_zero]
    | single t c =>
      rw [aux_bdry_single, map_smul, map_sub, aux_A, ih]
      simp

theorem aux_main {k : Type u} {F : Type v} [Field k] (a0 : F) :
    Function.Surjective (boundary (k := k) (F := F) 0) ∧
    ∀ n : ℕ, LinearMap.range (boundary (k := k) (F := F) (n+1)) =
      LinearMap.ker (boundary (k := k) (F := F) n) := by
  refine ⟨?_, ?_⟩
  · intro y
    refine ⟨Finsupp.single ((a0, PUnit.unit) : Tuples F 1) (y PUnit.unit), ?_⟩
    simp only [boundary, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    ext
    exact Finsupp.single_eq_same
  · intro n
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      exact LinearMap.mem_ker.2 (aux_B n z)
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      exact ⟨prepend a0 z, by rw [aux_A, hz, map_zero, sub_zero]⟩

theorem OMA.solution : type_of% @OMA.S_mo_331681.main := by
  intro k B C _ _ _ π hπ c
  obtain ⟨b0, hb0⟩ := hπ c
  exact aux_main ⟨b0, hb0⟩
