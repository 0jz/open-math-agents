import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2

/-! A dense projection onto the first two coordinates gives two anchors with many common neighbors. -/

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2.R3.H2.R2
-- Credit: @asieke
-- H1 := ∀ δ : ℝ, 0 < δ → ∃ N₁ : ℕ,     ∀ (S : Finset ℝ²) (T₁ : Finset (S × S × S)),       N₁ ≤ S.card → ExplicitDisjoint T₁ → (δ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →       (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →       ∃ x₁ x₂ : S, x₁ ≠ x₂ ∧         (δ ^ 2 / 6000) * (S.card : ℝ) ≤           (S.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁))).card

open SimpleGraph.TripartiteFromTriangles
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2.H1 := by
  classical
  intro δ hδ
  let b : ℝ := δ ^ 2 / 6000
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / b)
  refine ⟨N, ?_⟩
  intro S T hsize hdisjoint hdense _
  let n : ℝ := S.card
  have hn : (N : ℝ) ≤ n := Nat.cast_le.mpr hsize
  have hlarge : 1 < b * n := by
    simpa only [mul_comm n b] using (div_lt_iff₀ hb).mp (lt_of_lt_of_le hN hn)
  have hnpos : 0 < n := lt_trans (by positivity : 0 < 1 / b) (lt_of_lt_of_le hN hn)
  let vertices := S.attach
  let adjacent (x y : S) : Prop := ∃ w, (x, y, w) ∈ T
  let weight (x y : S) : ℝ := if adjacent x y then 1 else 0
  let degree (y : S) : ℝ := ∑ x ∈ vertices, weight x y
  let codegree (x z : S) : ℝ := (vertices.filter (fun y => adjacent x y ∧ adjacent z y)).card
  have hcard : (vertices.card : ℝ) = n := by simp [vertices, n]

  let project (e : S × S × S) : S × S := (e.1, e.2.1)
  have hinj : Set.InjOn project (T : Set (S × S × S)) := by
    rintro ⟨x, y, w⟩ he ⟨x', y', w'⟩ he' hp
    change (x, y) = (x', y') at hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rw [hdisjoint.inj₂ he he']
  have hprojection : (vertices ×ˢ vertices).filter (fun p => adjacent p.1 p.2) =
      T.image project := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, vertices, Finset.mem_attach, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(x, y, w), hw, rfl⟩
    · rintro ⟨⟨x', y', w⟩, he, hp⟩
      change (x', y') = (x, y) at hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨w, he⟩
  have hdegrees : ∑ y ∈ vertices, degree y = (T.card : ℝ) := by
    calc
      _ = ∑ p ∈ vertices ×ˢ vertices, weight p.1 p.2 :=
        (Finset.sum_product_right' vertices vertices weight).symm
      _ = ((T.image project).card : ℝ) := by
        rw [← hprojection, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        simp only [weight, Nat.cast_one]
      _ = _ := by rw [Finset.card_image_of_injOn hinj]

  have hcodegree (x z : S) : codegree x z = ∑ y ∈ vertices, weight x y * weight z y := by
    dsimp only [codegree]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : adjacent x y <;> by_cases hz : adjacent z y <;> simp [weight, hx, hz]
  -- Count ordered pairs of first vertices with a common second vertex.
  have hcount : ∑ y ∈ vertices, degree y ^ 2 =
      ∑ x ∈ vertices, ∑ z ∈ vertices, codegree x z := by
    simp only [degree, pow_two, Finset.sum_mul_sum, hcodegree]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

  have hcs := sq_sum_le_card_mul_sum_sq (s := vertices) (f := degree)
  rw [hdegrees, hcard, hcount] at hcs
  have hsquare : ((δ / 54) * n ^ 2) ^ 2 ≤ (T.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdense 2
  have hlower : (δ / 54) ^ 2 * n ^ 3 ≤ ∑ x ∈ vertices, ∑ z ∈ vertices, codegree x z := by
    apply (mul_le_mul_iff_right₀ hnpos).mp
    rw [show n * ((δ / 54) ^ 2 * n ^ 3) = ((δ / 54) * n ^ 2) ^ 2 by ring]
    exact hsquare.trans hcs

  change ∃ x z : S, x ≠ z ∧ b * n ≤ codegree x z
  by_contra hnone
  -- The extra allowance of n applies only to the diagonal.
  have hbound (x z : S) : codegree x z ≤ b * n + (if x = z then n else 0) := by
    by_cases h : x = z
    · have hdiag : codegree x z ≤ n := by
        rw [← hcard]
        exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
      simpa only [if_pos h] using hdiag.trans (le_add_of_nonneg_left (by positivity : 0 ≤ b * n))
    · have hlt : codegree x z < b * n := lt_of_not_ge (fun hge => hnone ⟨x, z, h, hge⟩)
      simpa only [if_neg h, add_zero] using hlt.le
  have hupper : (∑ x ∈ vertices, ∑ z ∈ vertices, codegree x z) ≤ n * (n * (b * n) + n) := by
    calc
      _ ≤ ∑ x ∈ vertices, ∑ z ∈ vertices, (b * n + (if x = z then n else 0)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hbound x z
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq, vertices, n, mul_add]
  have hsmall : n * (n * (b * n) + n) < 2 * b * n ^ 3 := by
    have h := mul_lt_mul_of_pos_left hlarge (sq_pos_of_pos hnpos)
    linarith only [h, show n * (n * (b * n) + n) = b * n ^ 3 + n ^ 2 by ring,
      show n ^ 2 * (b * n) = b * n ^ 3 by ring]
  have hcoeff : 2 * b * n ^ 3 ≤ (δ / 54) ^ 2 * n ^ 3 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [b]
    nlinarith only [sq_nonneg δ]
  exact (not_lt_of_ge (hlower.trans hupper)) (hsmall.trans_le hcoeff)
