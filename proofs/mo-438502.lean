import OMAStatements.S_mo_438502

open Matrix

namespace OMA.Sol438502

open OMA.S_mo_438502

abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ
abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

def SA : SL2 := ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩
def SB : SL2 := ⟨!![1, 0; -1, 1], by norm_num [Matrix.det_fin_two]⟩

lemma braid : SA * SB * SA = SB * SA * SB := by
  apply Subtype.ext
  show (!![1, 1; 0, 1] * !![1, 0; -1, 1] * !![1, 1; 0, 1] : M2) =
    !![1, 0; -1, 1] * !![1, 1; 0, 1] * !![1, 0; -1, 1]
  simp only [Matrix.mul_fin_two]
  norm_num

/-- The representation `B3 → SL(2, ℤ)`. -/
def ρ : B3 →* SL2 :=
  PresentedGroup.toGroup (f := ![SA, SB]) (by
    intro r hr
    simp only [rels, Set.mem_singleton_iff] at hr
    subst hr
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [braid, mul_inv_cancel])

/-- The exponent sum. -/
def ε : B3 →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    simp only [rels, Set.mem_singleton_iff] at hr
    subst hr
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one])

def E (x : B3) : ℤ := Multiplicative.toAdd (ε x)

lemma E_mul (x y : B3) : E (x * y) = E x + E y := by simp [E]
lemma E_inv (x : B3) : E x⁻¹ = - E x := by simp [E]
lemma E_one : E 1 = 0 := by simp [E]
lemma E_s1 : E s1 = 1 := by simp [E, ε, s1, PresentedGroup.toGroup.of]
lemma E_s2 : E s2 = 1 := by simp [E, ε, s2, PresentedGroup.toGroup.of]

lemma ρs1 : ((ρ s1 : SL2) : M2) = !![1, 1; 0, 1] := by
  simp [ρ, s1, PresentedGroup.toGroup.of, SA]
lemma ρs2 : ((ρ s2 : SL2) : M2) = !![1, 0; -1, 1] := by
  simp [ρ, s2, PresentedGroup.toGroup.of, SB]
lemma ρs1inv : ((ρ s1⁻¹ : SL2) : M2) = !![1, -1; 0, 1] := by
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, ρs1, Matrix.adjugate_fin_two_of]; simp

def B : B3 := s1 * s2⁻¹ * s1 * s2⁻¹ * s1

lemma ρB : ((ρ B : SL2) : M2) = !![5, 8; 3, 5] := by
  simp only [B, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, ρs1, ρs2, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  norm_num

lemma E_B : E B = 1 := by simp only [B, E_mul, E_inv, E_s1, E_s2]; norm_num

def Q (x : B3) : ℤ := 3 * (ρ x : M2) 0 0 ^ 2 - 8 * (ρ x : M2) 1 0 ^ 2

lemma hQ (x : B3) : Q x ≠ -9 ∧ Q x ≠ 7 ∧ Q x ≠ 8 := by
  have h8 : ∀ p r : ZMod 8, 3 * p ^ 2 - 8 * r ^ 2 ≠ -9 ∧ 3 * p ^ 2 - 8 * r ^ 2 ≠ 7 := by
    decide
  have h3 : ∀ p r : ZMod 3, 3 * p ^ 2 - 8 * r ^ 2 ≠ 8 := by decide
  unfold Q
  generalize (ρ x : M2) 0 0 = p
  generalize (ρ x : M2) 1 0 = r
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (Int.cast : ℤ → ZMod 8) h
    push_cast at this
    exact (h8 p r).1 this
  · have := congrArg (Int.cast : ℤ → ZMod 8) h
    push_cast at this
    exact (h8 p r).2 this
  · have := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at this
    exact h3 p r this

lemma trace_par (M Y : M2) (hM : M.det = 1) (k : ℤ) :
    trace (M * !![1, k; 0, 1] * M.adjugate * Y) = Y 0 0 + Y 1 1 +
      k * (-(M 0 0 * M 1 0) * Y 0 0 + M 0 0 ^ 2 * Y 1 0 - M 1 0 ^ 2 * Y 0 1 +
        M 0 0 * M 1 0 * Y 1 1) := by
  rw [Matrix.det_fin_two] at hM
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (Y 0 0 + Y 1 1) * hM

lemma trace_conj (g a : B3) :
    trace ((ρ (g * a * g⁻¹) : SL2) : M2) = trace ((ρ a : SL2) : M2) := by
  rw [map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Matrix.adjugate_mul, (ρ g).det_coe, one_smul, Matrix.one_mul]

lemma trace_parB (g x : B3) (k : ℤ) (hx : ((ρ x : SL2) : M2) = !![1, k; 0, 1]) :
    trace ((ρ (g * x * g⁻¹ * B) : SL2) : M2) = 10 + k * Q g := by
  simp only [map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  rw [hx, trace_par _ _ (ρ g).det_coe, ρB]
  simp only [Q, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

lemma trace_parBinv (g x : B3) (k : ℤ) (hx : ((ρ x : SL2) : M2) = !![1, k; 0, 1]) :
    trace ((ρ (g * x * g⁻¹ * B⁻¹) : SL2) : M2) = 10 - k * Q g := by
  simp only [map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  rw [hx, trace_par _ _ (ρ g).det_coe, ρB, Matrix.adjugate_fin_two_of]
  simp only [Q, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

lemma tr_one : trace ((ρ 1 : SL2) : M2) = 2 := by simp
lemma tr_s1 : trace ((ρ s1 : SL2) : M2) = 2 := by rw [ρs1]; simp [Matrix.trace_fin_two]
lemma tr_s1inv : trace ((ρ s1⁻¹ : SL2) : M2) = 2 := by
  rw [ρs1inv]; simp [Matrix.trace_fin_two]
lemma tr_s1s2 : trace ((ρ (s1 * s2) : SL2) : M2) = 1 := by
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, ρs1, ρs2, Matrix.mul_fin_two]
  simp [Matrix.trace_fin_two]
lemma tr_s1is2i : trace ((ρ (s1⁻¹ * s2⁻¹) : SL2) : M2) = 1 := by
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, ρs1inv, map_inv,
    Matrix.SpecialLinearGroup.coe_inv, ρs2, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  simp [Matrix.trace_fin_two]
lemma tr_s1s2i : trace ((ρ (s1 * s2⁻¹) : SL2) : M2) = 3 := by
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, ρs1, map_inv,
    Matrix.SpecialLinearGroup.coe_inv, ρs2, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  simp [Matrix.trace_fin_two]

theorem main' : ¬ ∃ c : B3, TrivialClosure c ∧
    TrivialClosure (c * (s1 * s2⁻¹ * s1 * s2⁻¹ * s1)) := by
  rintro ⟨c, ⟨g, a, ha, rfl⟩, ⟨g', a', ha', hcb⟩⟩
  change g * a * g⁻¹ * B = g' * a' * g'⁻¹ at hcb
  have hb : g * a * g⁻¹ = g' * a' * g'⁻¹ * B⁻¹ := by rw [← hcb]; group
  have he := congrArg E hcb
  simp only [E_mul, E_inv, E_B] at he
  have h1 := congrArg (fun x => trace ((ρ x : SL2) : M2)) hcb
  have h2 := congrArg (fun x => trace ((ρ x : SL2) : M2)) hb
  simp only [trace_conj] at h1 h2
  have q1 := hQ g
  have q2 := hQ g'
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try simp only [E_mul, E_inv, E_one, E_s1, E_s2] at he
    try rw [trace_parB g s1 1 ρs1] at h1
    try rw [trace_parB g s1⁻¹ (-1) ρs1inv] at h1
    try rw [trace_parBinv g' s1 1 ρs1] at h2
    try rw [trace_parBinv g' s1⁻¹ (-1) ρs1inv] at h2
    try simp only [tr_one, tr_s1, tr_s1inv, tr_s1s2, tr_s1is2i, tr_s1s2i] at h1 h2
    omega

end OMA.Sol438502

theorem OMA.solution : type_of% @OMA.S_mo_438502.main := OMA.Sol438502.main'
