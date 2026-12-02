import OMAStatements.S_mo_293474
import Mathlib

open OMA.S_mo_293474 Finset

private lemma card_fiber_sum {G H : Type} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H) :
    ∑ h : H, ((fiber F h).card : ℝ) = (Fintype.card G : ℝ) := by
  have hnat : ∑ h : H, (fiber F h).card = Fintype.card G := by
    simpa [fiber] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G))
        (t := (Finset.univ : Finset H)) (f := F) (fun _ _ => Finset.mem_univ _)).symm
  exact_mod_cast hnat

private lemma observed_le_sqrt_energy {G H : Type} [Fintype G] [Fintype H] [DecidableEq H]
    (F : G → H) (r : G → ℝ) :
    observed F r ≤ Real.sqrt ((Fintype.card G : ℝ) * energy F r) := by
  have hnonneg : 0 ≤ observed F r := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  let u : H → ℝ := fun h => Real.sqrt ((fiber F h).card : ℝ)
  let v : H → ℝ := fun h => |push F r h| / Real.sqrt ((fiber F h).card : ℝ)
  have huv : ∀ h : H, |push F r h| = u h * v h := by
    intro h
    by_cases hcard : (fiber F h).card = 0
    · have hempty : fiber F h = ∅ := Finset.card_eq_zero.mp hcard
      simp [u, v, push, hempty]
    · have hpos : (0 : ℝ) < Real.sqrt ((fiber F h).card : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hcard)
      simp only [u, v]
      field_simp [hpos.ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset H) u v
  have h1 : ∑ h : H, |push F r h| = ∑ h : H, u h * v h :=
    Finset.sum_congr rfl (fun h _ => huv h)
  have h2 : ∑ h : H, u h ^ 2 = (Fintype.card G : ℝ) := by
    have : ∀ h : H, u h ^ 2 = ((fiber F h).card : ℝ) := fun h =>
      Real.sq_sqrt (Nat.cast_nonneg _)
    simp_rw [this]
    exact card_fiber_sum F
  have h3 : ∑ h : H, v h ^ 2 = energy F r := by
    unfold energy
    apply Finset.sum_congr rfl
    intro h _
    simp only [v, div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold observed
  rw [h1, ← h2, ← h3]
  exact hcs

private lemma energy_le_sum_sq {G H : Type} [Fintype G] [Fintype H] [DecidableEq H]
    (F : G → H) (r : G → ℝ) :
    energy F r ≤ ∑ g : G, r g ^ 2 := by
  have hpart : ∑ g : G, r g ^ 2 = ∑ h : H, ∑ g ∈ fiber F h, r g ^ 2 := by
    simpa [fiber] using
      (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G))
        (t := (Finset.univ : Finset H)) (g := F) (fun _ _ => Finset.mem_univ _)
        (f := fun g => r g ^ 2)).symm
  rw [hpart]
  unfold energy
  apply Finset.sum_le_sum
  intro h _
  by_cases hcard : (fiber F h).card = 0
  · have hempty : fiber F h = ∅ := Finset.card_eq_zero.mp hcard
    simp [push, hempty]
  · have hpos : (0 : ℝ) < ((fiber F h).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard
    rw [div_le_iff₀ hpos, mul_comm]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (fiber F h) (fun _ => (1 : ℝ)) r
    simpa [push] using hcs

private lemma energy_eq_gram {G H I : Type} [Fintype G] [Fintype H] [DecidableEq H] [Fintype I]
    (F : G → H) (r : G → ℝ) (a : I → ℝ) (φ : I → G → ℝ)
    (hr : ∀ g, r g = ∑ i, a i * φ i g) :
    energy F r = ∑ i, ∑ j, a i * a j * gram F φ i j := by
  have hpush : ∀ h : H, push F r h = ∑ i, a i * push F (φ i) h := by
    intro h
    unfold push
    simp_rw [hr]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
  unfold energy gram
  calc
    ∑ h : H, push F r h ^ 2 / ((fiber F h).card : ℝ)
        = ∑ h : H, (∑ i, a i * push F (φ i) h) * (∑ j, a j * push F (φ j) h) /
            ((fiber F h).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro h _
          rw [sq, hpush h]
    _ = ∑ h : H, ∑ i, ∑ j,
          a i * a j * (push F (φ i) h * push F (φ j) h / ((fiber F h).card : ℝ)) := by
          apply Finset.sum_congr rfl
          intro h _
          rw [Finset.sum_mul, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = ∑ i, ∑ j, a i * a j *
          ∑ h : H, push F (φ i) h * push F (φ j) h / ((fiber F h).card : ℝ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_293474.main := by
  intro G H _ _ _ _ _ Q F c k _ _ _ _ l
  dsimp only
  set d := discrepancy Q k
  set r : G → ℝ := fun g => d g - l g
  refine ⟨?_, energy_le_sum_sq F r, fun I _ a φ hr => energy_eq_gram F r a φ hr⟩
  have htri : observed F d ≤ observed F l + observed F r := by
    unfold observed
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    have hadd : push F d h = push F l h + push F r h := by
      unfold push
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      simp [r]
    rw [hadd]
    exact abs_add_le _ _
  linarith [observed_le_sqrt_energy F r]
