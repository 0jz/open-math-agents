import OMAStatements.S_mo_323390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323390.main := by
  intro M hM huv
  obtain ⟨u, v, huv⟩ := huv
  wlog hlt : M u < M v generalizing u v
  · exact this v u (Ne.symm huv) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm huv))
  obtain ⟨α, rfl⟩ := Circle.exp_surjective u
  obtain ⟨β₀, rfl⟩ := Circle.exp_surjective v
  have h2π : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hβmem : toIocMod h2π α β₀ ∈ Set.Ioc α (α + 2 * Real.pi) := toIocMod_mem_Ioc h2π α β₀
  have hexpβ : Circle.exp (toIocMod h2π α β₀) = Circle.exp β₀ := by
    rw [Circle.exp_eq_exp]
    refine ⟨-toIocDiv h2π α β₀, ?_⟩
    have h := self_sub_toIocMod_eq_mul h2π α β₀
    push_cast
    linarith
  have hβne : toIocMod h2π α β₀ ≠ α + 2 * Real.pi := by
    intro h
    apply huv
    rw [← hexpβ, h, Circle.exp_add_two_pi]
  have hβlt : toIocMod h2π α β₀ < α + 2 * Real.pi := lt_of_le_of_ne hβmem.2 hβne
  have hg : Continuous (fun t : ℝ => M (Circle.exp t)) := hM.comp Circle.exp.continuous
  have hsub : Set.Ioo (M (Circle.exp α)) (M (Circle.exp β₀)) ⊆
      {p | OMA.S_mo_323390.IsDoublePoint M p} := by
    intro p hp
    have h1 : p ∈ (fun t : ℝ => M (Circle.exp t)) '' Set.Ioo α (toIocMod h2π α β₀) := by
      apply intermediate_value_Ioo hβmem.1.le hg.continuousOn
      show p ∈ Set.Ioo (M (Circle.exp α)) (M (Circle.exp (toIocMod h2π α β₀)))
      rw [hexpβ]
      exact hp
    have h2 : p ∈ (fun t : ℝ => M (Circle.exp t)) ''
        Set.Ioo (toIocMod h2π α β₀) (α + 2 * Real.pi) := by
      apply intermediate_value_Ioo' hβlt.le hg.continuousOn
      show p ∈ Set.Ioo (M (Circle.exp (α + 2 * Real.pi))) (M (Circle.exp (toIocMod h2π α β₀)))
      rw [hexpβ, Circle.exp_add_two_pi]
      exact hp
    obtain ⟨t₁, ht₁, ht₁p⟩ := h1
    obtain ⟨t₂, ht₂, ht₂p⟩ := h2
    refine ⟨Circle.exp t₁, Circle.exp t₂, ?_, ht₁p, ht₂p⟩
    intro heq
    rw [Circle.exp_eq_exp] at heq
    obtain ⟨m, hm⟩ := heq
    have h3 : (m : ℝ) * (2 * Real.pi) < 0 := by linarith [ht₁.2, ht₂.1]
    have h4 : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith [ht₁.1, ht₂.2]
    have h5 : (m : ℝ) < 0 := by
      by_contra hneg
      have h0 : (0 : ℝ) ≤ m := not_lt.mp hneg
      nlinarith
    have h6 : (-1 : ℝ) < m := by
      by_contra hneg
      have h0 : (m : ℝ) ≤ -1 := not_lt.mp hneg
      nlinarith
    have h7 : m < 0 := by exact_mod_cast h5
    have h8 : -1 < m := by exact_mod_cast h6
    omega
  exact (Set.Ioo_infinite hlt).mono hsub
