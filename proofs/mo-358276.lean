import OMAStatements.S_mo_358276
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358276.main) := by
  intro h
  have hS : OMA.S_mo_358276.uncutInterior 1 1 = OMA.S_mo_358276.openCube 1 1 := by
    ext x
    constructor
    · intro hx
      exact hx.1
    · intro hx
      refine ⟨hx, ?_⟩
      intro p hp _ hmem
      have hr : Set.range p = {p 0} := by
        ext q
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          rw [Subsingleton.elim i 0]
        · intro hq
          exact ⟨0, hq.symm⟩
      rw [hr, AffineSubspace.mem_affineSpan_singleton] at hmem
      obtain ⟨a, ha, _⟩ := hp 0
      have h0 : x 0 ∈ Set.Ioo (0 : ℝ) ((1 : ℕ) : ℝ) := hx 0 (Set.mem_univ _)
      have hx0 : x 0 = (a 0 : ℝ) := by
        rw [hmem]
        exact (ha 0).2
      have ha1 : a 0 ≤ 1 := (ha 0).1
      rw [hx0] at h0
      obtain ⟨h1, h2⟩ := h0
      have h3 : (0 : ℕ) < a 0 := by exact_mod_cast h1
      have h4 : a 0 < 1 := by exact_mod_cast h2
      omega
  have hconv : Convex ℝ (OMA.S_mo_358276.openCube 1 1) :=
    convex_pi (fun _ _ => convex_Ioo _ _)
  have hne : (OMA.S_mo_358276.openCube 1 1).Nonempty :=
    ⟨fun _ => 1 / 2, fun i _ => by
      show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < ((1 : ℕ) : ℝ)
      norm_num⟩
  have hconn : IsConnected (OMA.S_mo_358276.uncutInterior 1 1) := by
    rw [hS]
    exact ⟨hne, hconv.isPreconnected⟩
  haveI hcs : ConnectedSpace (OMA.S_mo_358276.uncutInterior 1 1) := Subtype.connectedSpace hconn
  have hcard : OMA.S_mo_358276.regionCount 1 1 = 1 := by
    unfold OMA.S_mo_358276.regionCount
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩
  have hdvd := h 1 1 le_rfl le_rfl
  rw [hcard] at hdvd
  norm_num at hdvd
