import OMAStatements.S_arxiv_2403_10350

open OMA.S_arxiv_2403_10350

namespace OMA.ConeCounterexample

def wedge (a : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 < x 0 ∧ x 0 < a * x 1 ∧ |x 2| < x 0}

lemma wedge_cone (a : ℝ) : IsCone (wedge a) := by
  constructor
  · simp [wedge]
  · intro x hx r hr
    obtain ⟨h0, h1, h2⟩ := hx
    change 0 < (r • x) 0 ∧ (r • x) 0 < a * (r • x) 1 ∧ |(r • x) 2| < (r • x) 0
    simp only [Pi.smul_apply, smul_eq_mul]
    refine ⟨mul_pos hr h0, ?_, ?_⟩
    · rw [mul_left_comm a]
      exact mul_lt_mul_of_pos_left h1 hr
    · rw [abs_mul, abs_of_pos hr]
      exact mul_lt_mul_of_pos_left h2 hr

lemma wedge_separated : ∀ x ∈ wedge (-1), -x ∉ wedge 1 := by
  intro x hx hy
  have h0 : 0 < x 0 := hx.1
  have h1 : 0 < -(x 0) := hy.1
  linarith

def shift : Fin 3 → ℤ := fun i => if i = 0 then 2 else 0

def points (m : ℕ) : Fin 3 → ℤ :=
  fun i => if i = 0 then 1 else if i = 1 then (m : ℤ) + 2 else 0

lemma points_injective : Function.Injective points := by
  intro a b h
  have h' := congrFun h 1
  norm_num [points] at h'
  omega

lemma points_witness (m : ℕ) :
    latticeVector (shift - points m) ∈ wedge (-1) ∧ latticeVector (points m) ∈ wedge 1 := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h : (1 : ℝ) < (m : ℝ) + 2 := by linarith
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [wedge, latticeVector, points, shift, Pi.sub_apply, h20, h21, h]

end OMA.ConeCounterexample

open OMA.ConeCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_10350.main) := by
  intro h
  obtain ⟨C, _, hC⟩ := h 3 (by norm_num) _ _ (wedge_cone (-1)) (wedge_cone 1) wedge_separated
  obtain ⟨s, hs, _⟩ := hC shift
  apply (Set.infinite_range_of_injective points_injective)
  refine s.finite_toSet.subset ?_
  rintro _ ⟨m, rfl⟩
  exact (hs _).2 (points_witness m)
