import OMAStatements.S_mo_210671

open MeasureTheory OMA.S_mo_210671

theorem OMA.solution : type_of% @OMA.S_mo_210671.main := by
  intro Ω _ μ _ G T hG_meas hT_meas hG_pos hT_nonneg h x
  have h_mono : ∀ ω, StrictMono (fun n => arrival G n ω) := by
    intro ω
    refine strictMono_nat_of_lt_succ fun n => ?_
    dsimp [arrival]
    rw [Finset.sum_range_succ]
    linarith [hG_pos n ω]
  have h_find : ∀ ω n, Nat.find (h ω) = n ↔
      arrival G n ω ≤ T ω ∧ T ω < arrival G (n + 1) ω := by
    intro ω n
    constructor
    · intro hn
      refine ⟨?_, ?_⟩
      · cases n with
        | zero =>
          dsimp [arrival]
          simp [hT_nonneg ω]
        | succ k =>
          have hk : k < Nat.find (h ω) := hn ▸ Nat.lt_succ_self k
          exact not_lt.mp (Nat.find_min (h ω) hk)
      · exact hn ▸ Nat.find_spec (h ω)
    · rintro ⟨hle, hgt⟩
      refine le_antisymm (Nat.find_min' (h ω) hgt) ?_
      by_contra hlt
      push Not at hlt
      have hm_le : Nat.find (h ω) + 1 ≤ n := hlt
      have h_arr_le : arrival G (Nat.find (h ω) + 1) ω ≤ arrival G n ω :=
        (h_mono ω).monotone hm_le
      have h_spec := Nat.find_spec (h ω)
      linarith
  let A : ℕ → Set Ω := fun n =>
    {ω | arrival G n ω ≤ T ω ∧ T ω < arrival G (n + 1) ω ∧ arrival G (n + 1) ω ≤ x}
  have h_union : {ω | retainedGap G T h ω ≤ x} = ⋃ n : ℕ, A n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    constructor
    · intro hle
      refine ⟨Nat.find (h ω), ?_, ?_, hle⟩
      · exact ((h_find ω (Nat.find (h ω))).mp rfl).1
      · exact ((h_find ω (Nat.find (h ω))).mp rfl).2
    · rintro ⟨n, h1, h2, h3⟩
      have hn : Nat.find (h ω) = n := (h_find ω n).mpr ⟨h1, h2⟩
      dsimp [retainedGap]
      rw [hn]
      exact h3
  have h_disj : Pairwise (fun m n => Disjoint (A m) (A n)) := by
    intro m n hmn
    rw [Set.disjoint_iff]
    rintro ω ⟨hm, hn⟩
    have hm' : Nat.find (h ω) = m := (h_find ω m).mpr ⟨hm.1, hm.2.1⟩
    have hn' : Nat.find (h ω) = n := (h_find ω n).mpr ⟨hn.1, hn.2.1⟩
    exact hmn (hm'.symm.trans hn')
  have h_meas : ∀ n, MeasurableSet (A n) := by
    intro n
    have h_arr_meas : ∀ k, Measurable (fun ω => arrival G k ω) := by
      intro k
      dsimp [arrival]
      exact Finset.measurable_sum _ fun j _ => hG_meas j
    have h1 : MeasurableSet {ω | arrival G n ω ≤ T ω} :=
      measurableSet_le (h_arr_meas n) hT_meas
    have h2 : MeasurableSet {ω | T ω < arrival G (n + 1) ω} :=
      measurableSet_lt hT_meas (h_arr_meas (n + 1))
    have h3 : MeasurableSet {ω | arrival G (n + 1) ω ≤ x} :=
      measurableSet_le (h_arr_meas (n + 1)) measurable_const
    exact h1.inter (h2.inter h3)
  rw [h_union]
  exact measure_iUnion h_disj h_meas
