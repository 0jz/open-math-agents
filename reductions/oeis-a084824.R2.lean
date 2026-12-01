import OMAStatements.S_oeis_a084824

/-!
# Certified packings for all 34 volumes in OEIS A084824

Credit: @mdunn416

The table proposes maximum counts. We prove that every listed count is
attainable and that the counts at volumes 1 through 11 are optimal. The
remaining hypotheses ask only whether one more sphere can fit at the last
volume of each constant run. A packing with more spheres or in a smaller
cube would give one of these excluded packings by restriction.

The 18 integer coordinate sets below were rounded from the configurations
in Eckard Specht's Packomania collection (including work by the packing
authors credited there). For each set, Lean verifies all pairwise squared
distances and wall constraints using integers. No assumed numerical bound
on a packing radius enters the proof.

For the volume-12 exclusion, J. Schaer's ten-point theorem gives a route:
in the unit center cube the minimum pair distance among ten points is
at most 3/4. This published result is not used as a Lean assumption here.
See J. Schaer, “The densest packing of ten congruent spheres in a cube”, Intuitive
Geometry, Colloq. Math. Soc. János Bolyai 63 (1994), pp. 403–424.

Sources: https://oeis.org/A084824 and https://packomania.com/scu/scu.html
-/

namespace OMA.R_oeis_a084824_R2

open OMA.S_oeis_a084824

-- Integer certificates for the published Packomania sphere centers, rounded on a grid.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem packing_certificates (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ 34) :
    ∃ D L : ℕ, ∃ c : Fin (data.getD (n - 1) 0) → Fin 3 → ℕ,
      0 < D ∧ L ^ 3 ≤ n * D ^ 3 ∧ (∀ i t, c i t + D ≤ L) ∧
      ∀ i j, i ≠ j → (D : ℤ) ^ 2 ≤ ∑ t, ((c i t : ℤ) - (c j t : ℤ)) ^ 2 := by
  let cert (k v : ℕ) : Prop := ∃ D L : ℕ, ∃ c : Fin k → Fin 3 → ℕ,
    0 < D ∧ L ^ 3 ≤ v * D ^ 3 ∧ (∀ i t, c i t + D ≤ L) ∧
    ∀ i j, i ≠ j → (D : ℤ) ^ 2 ≤ ∑ t, ((c i t : ℤ) - (c j t : ℤ)) ^ 2
  have extend {k a b : ℕ} (hab : a ≤ b) : cert k a → cert k b := by
    rintro ⟨D, L, c, hD, hL, hB, hS⟩
    exact ⟨D, L, c, hD, hL.trans (Nat.mul_le_mul_right _ hab), hB, hS⟩
  have p1 : cert 1 1 := by
    let c : Fin 1 → Fin 3 → ℕ := ![
      ![0, 0, 0]]
    refine ⟨1, 1, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p2 : cert 2 4 := by
    let c : Fin 2 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![7, 7, 7]]
    refine ⟨12, 19, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p4 : cert 4 5 := by
    let c : Fin 4 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![17, 17, 0], ![17, 0, 17], ![0, 17, 17]]
    refine ⟨24, 41, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p5 : cert 5 7 := by
    let c : Fin 5 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![5, 10, 0], ![10, 0, 5], ![0, 5, 10],
      ![10, 10, 10]]
    refine ⟨11, 21, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p8 : cert 8 8 := by
    let c : Fin 8 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
      ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]
    refine ⟨1, 2, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p9 : cert 9 11 := by
    let c : Fin 9 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![6, 0, 0], ![0, 6, 0], ![6, 6, 0],
      ![3, 3, 3], ![0, 0, 6], ![6, 0, 6], ![0, 6, 6],
      ![6, 6, 6]]
    refine ⟨5, 11, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p10 : cert 10 13 := by
    let c : Fin 10 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![3, 0, 0], ![0, 4, 0], ![3, 4, 0],
      ![1, 2, 2], ![4, 2, 2], ![0, 0, 4], ![3, 0, 4],
      ![0, 4, 4], ![3, 4, 4]]
    refine ⟨3, 7, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p11 : cert 11 14 := by
    let c : Fin 11 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![111, 86, 0], ![0, 196, 0], ![196, 196, 0],
      ![196, 0, 69], ![13, 98, 98], ![111, 196, 110], ![0, 0, 196],
      ![139, 0, 196], ![196, 127, 196], ![0, 196, 196]]
    refine ⟨139, 335, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p14 : cert 14 15 := by
    let c : Fin 14 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![10, 0, 0], ![5, 5, 0], ![0, 10, 0],
      ![10, 10, 0], ![5, 0, 5], ![0, 5, 5], ![10, 5, 5],
      ![5, 10, 5], ![0, 0, 10], ![10, 0, 10], ![5, 5, 10],
      ![0, 10, 10], ![10, 10, 10]]
    refine ⟨7, 17, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p15 : cert 15 18 := by
    let c : Fin 15 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![5, 0, 0], ![8, 4, 0], ![0, 5, 0],
      ![4, 8, 0], ![8, 8, 3], ![8, 0, 4], ![0, 8, 4],
      ![4, 4, 4], ![0, 0, 5], ![4, 0, 8], ![8, 3, 8],
      ![0, 4, 8], ![3, 8, 8], ![8, 8, 8]]
    refine ⟨5, 13, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p18 : cert 18 19 := by
    let c : Fin 18 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![20, 0, 0], ![10, 15, 0], ![30, 15, 0],
      ![0, 30, 0], ![20, 30, 0], ![10, 0, 15], ![30, 0, 15],
      ![0, 15, 15], ![20, 15, 15], ![10, 30, 15], ![30, 30, 15],
      ![0, 0, 30], ![20, 0, 30], ![10, 15, 30], ![30, 15, 30],
      ![0, 30, 30], ![20, 30, 30]]
    refine ⟨18, 48, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p19 : cert 19 21 := by
    let c : Fin 19 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![30, 0, 0], ![51, 21, 0], ![0, 29, 0],
      ![22, 50, 0], ![51, 51, 1], ![26, 25, 15], ![0, 51, 20],
      ![49, 1, 25], ![15, 0, 25], ![51, 35, 26], ![27, 51, 32],
      ![0, 24, 33], ![1, 49, 51], ![50, 51, 51], ![0, 1, 51],
      ![30, 0, 51], ![51, 20, 51], ![23, 29, 51]]
    refine ⟨29, 80, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p21 : cert 21 23 := by
    let c : Fin 21 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![44, 0, 0], ![0, 44, 0], ![44, 44, 0],
      ![22, 10, 1], ![22, 34, 1], ![1, 22, 10], ![43, 22, 10],
      ![10, 1, 22], ![34, 1, 22], ![22, 22, 22], ![10, 43, 22],
      ![34, 43, 22], ![1, 22, 34], ![43, 22, 34], ![22, 10, 43],
      ![22, 34, 43], ![0, 0, 44], ![44, 0, 44], ![0, 44, 44],
      ![44, 44, 44]]
    refine ⟨24, 68, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p23 : cert 23 25 := by
    let c : Fin 23 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![47, 11, 0], ![81, 45, 0], ![11, 47, 0],
      ![45, 81, 0], ![92, 92, 0], ![92, 0, 13], ![0, 92, 13],
      ![57, 0, 46], ![10, 10, 46], ![92, 35, 46], ![0, 57, 46],
      ![82, 82, 46], ![35, 92, 46], ![46, 46, 58], ![92, 0, 79],
      ![0, 92, 79], ![0, 0, 92], ![47, 11, 92], ![81, 45, 92],
      ![11, 47, 92], ![45, 81, 92], ![92, 92, 92]]
    refine ⟨48, 140, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p24 : cert 24 26 := by
    let c : Fin 24 → Fin 3 → ℕ := ![
      ![34, 0, 0], ![0, 9, 0], ![25, 34, 0], ![0, 59, 0],
      ![60, 33, 0], ![68, 68, 0], ![33, 68, 8], ![68, 0, 9],
      ![0, 34, 25], ![8, 0, 33], ![43, 0, 34], ![68, 25, 34],
      ![34, 34, 34], ![0, 68, 34], ![68, 60, 35], ![34, 68, 43],
      ![68, 0, 59], ![0, 35, 60], ![0, 0, 68], ![35, 8, 68],
      ![68, 34, 68], ![34, 43, 68], ![9, 68, 68], ![59, 68, 68]]
    refine ⟨35, 103, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p27 : cert 27 27 := by
    let c : Fin 27 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![0, 0, 1], ![0, 0, 2], ![0, 1, 0],
      ![0, 1, 1], ![0, 1, 2], ![0, 2, 0], ![0, 2, 1],
      ![0, 2, 2], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2],
      ![1, 1, 0], ![1, 1, 1], ![1, 1, 2], ![1, 2, 0],
      ![1, 2, 1], ![1, 2, 2], ![2, 0, 0], ![2, 0, 1],
      ![2, 0, 2], ![2, 1, 0], ![2, 1, 1], ![2, 1, 2],
      ![2, 2, 0], ![2, 2, 1], ![2, 2, 2]]
    refine ⟨1, 3, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p32 : cert 32 31 := by
    let c : Fin 32 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![34, 0, 0], ![17, 17, 0], ![51, 17, 0],
      ![0, 34, 0], ![34, 34, 0], ![17, 51, 0], ![51, 51, 0],
      ![17, 0, 17], ![51, 0, 17], ![0, 17, 17], ![34, 17, 17],
      ![17, 34, 17], ![51, 34, 17], ![0, 51, 17], ![34, 51, 17],
      ![0, 0, 34], ![34, 0, 34], ![17, 17, 34], ![51, 17, 34],
      ![0, 34, 34], ![34, 34, 34], ![17, 51, 34], ![51, 51, 34],
      ![17, 0, 51], ![51, 0, 51], ![0, 17, 51], ![34, 17, 51],
      ![17, 34, 51], ![51, 34, 51], ![0, 51, 51], ![34, 51, 51]]
    refine ⟨24, 75, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p33 : cert 33 34 := by
    let c : Fin 33 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![130, 0, 0], ![291, 34, 0], ![187, 117, 0],
      ![0, 130, 0], ![100, 214, 0], ![205, 291, 0], ![291, 194, 14],
      ![0, 291, 34], ![97, 97, 97], ![214, 0, 100], ![287, 291, 101],
      ![197, 195, 104], ![109, 291, 105], ![291, 105, 109], ![0, 187, 117],
      ![0, 0, 130], ![117, 0, 187], ![14, 291, 194], ![104, 197, 195],
      ![291, 202, 196], ![195, 104, 197], ![196, 291, 202], ![291, 0, 205],
      ![0, 100, 214], ![291, 101, 287], ![202, 196, 291], ![291, 291, 291],
      ![101, 287, 291], ![34, 0, 291], ![194, 14, 291], ![105, 109, 291],
      ![0, 205, 291]]
    refine ⟨130, 421, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  change cert (data.getD (n - 1) 0) n
  interval_cases n
  · exact extend (by decide) p1
  · exact extend (by decide) p1
  · exact extend (by decide) p1
  · exact extend (by decide) p2
  · exact extend (by decide) p4
  · exact extend (by decide) p4
  · exact extend (by decide) p5
  · exact extend (by decide) p8
  · exact extend (by decide) p8
  · exact extend (by decide) p8
  · exact extend (by decide) p9
  · exact extend (by decide) p9
  · exact extend (by decide) p10
  · exact extend (by decide) p11
  · exact extend (by decide) p14
  · exact extend (by decide) p14
  · exact extend (by decide) p14
  · exact extend (by decide) p15
  · exact extend (by decide) p18
  · exact extend (by decide) p18
  · exact extend (by decide) p19
  · exact extend (by decide) p19
  · exact extend (by decide) p21
  · exact extend (by decide) p21
  · exact extend (by decide) p23
  · exact extend (by decide) p24
  · exact extend (by decide) p27
  · exact extend (by decide) p27
  · exact extend (by decide) p27
  · exact extend (by decide) p27
  · exact extend (by decide) p32
  · exact extend (by decide) p32
  · exact extend (by decide) p32
  · exact extend (by decide) p33

/-- Divide the certified integer coordinates by D and put a half-unit margin
between the grid origin and each face. The last two hypotheses are the wall
and separation checks on the integer grid. -/
theorem packable_of_certificate {n k D L : ℕ} (c : Fin k → Fin 3 → ℕ)
    (hD : 0 < D) (hvol : L ^ 3 ≤ n * D ^ 3) (hwall : ∀ i t, c i t + D ≤ L)
    (hsep : ∀ i j, i ≠ j → (D : ℤ) ^ 2 ≤ ∑ t, ((c i t : ℤ) - (c j t : ℤ)) ^ 2) :
    Packable ((n : ℝ) ^ (1 / 3 : ℝ)) k := by
  have hpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hedge : (L : ℝ) / D ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).1
    have cube : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
      simpa only [one_div, Nat.cast_ofNat] using
        Real.rpow_inv_natCast_pow (x := (n : ℝ)) (by positivity) (by decide : (3 : ℕ) ≠ 0)
    rw [cube, div_pow]
    apply (div_le_iff₀ (by positivity)).2
    exact_mod_cast hvol
  let center (i : Fin k) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun t ↦ 1 / 2 + (c i t : ℝ) / D)
  refine ⟨center, ?_, ?_⟩
  · intro i t
    change 1 / 2 ≤ 1 / 2 + (c i t : ℝ) / D ∧
      1 / 2 + (c i t : ℝ) / D ≤ (n : ℝ) ^ (1 / 3 : ℝ) - 1 / 2
    have hw : (c i t : ℝ) + D ≤ L := by exact_mod_cast hwall i t
    have hfrac : (c i t : ℝ) / D + 1 ≤ (L : ℝ) / D := by
      apply (le_div_iff₀ hpos).2
      field_simp [hpos.ne']
      linarith
    constructor
    · linarith [div_nonneg (Nat.cast_nonneg (c i t)) hpos.le]
    · linarith
  · intro i j hij
    have hz : (D : ℝ) ^ 2 ≤ ∑ t, ((c i t : ℝ) - (c j t : ℝ)) ^ 2 := by
      exact_mod_cast hsep i j hij
    apply (sq_le_sq₀ (by norm_num) dist_nonneg).1
    rw [one_pow, EuclideanSpace.dist_sq_eq]
    calc
      (1 : ℝ) ≤ (∑ t, ((c i t : ℝ) - (c j t : ℝ)) ^ 2) / (D : ℝ) ^ 2 :=
        (le_div_iff₀ (by positivity)).2 (by simpa using hz)
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro t _
        rw [Real.dist_eq, sq_abs]
        change ((c i t : ℝ) - (c j t : ℝ)) ^ 2 / (D : ℝ) ^ 2 =
          (1 / 2 + (c i t : ℝ) / D - (1 / 2 + (c j t : ℝ) / D)) ^ 2
        rw [← div_pow, sub_div]
        ring

theorem packable_mono {n m k j : ℕ} (hnm : n ≤ m) (hjk : j ≤ k)
    (h : Packable ((n : ℝ) ^ (1 / 3 : ℝ)) k) :
    Packable ((m : ℝ) ^ (1 / 3 : ℝ)) j := by
  obtain ⟨c, hw, hs⟩ := h
  have he : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnm) (by norm_num)
  refine ⟨fun i ↦ c (Fin.castLE hjk i), fun i t ↦
    ⟨(hw _ t).1, (hw _ t).2.trans (sub_le_sub_right he _)⟩, ?_⟩
  exact fun i j hne ↦ hs _ _ (fun h => hne (Fin.castLE_injective hjk h))

theorem table_packable (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ 34) :
    Packable ((n : ℝ) ^ (1 / 3 : ℝ)) (data.getD (n - 1) 0) := by
  obtain ⟨D, L, c, hD, hvol, hwall, hsep⟩ := packing_certificates n hn hN
  exact packable_of_certificate c hD hvol hwall hsep

theorem value_of_attained_bound {n b : ℕ}
    (attained : Packable ((n : ℝ) ^ (1 / 3 : ℝ)) b)
    (upper : ∀ k, Packable ((n : ℝ) ^ (1 / 3 : ℝ)) k → k ≤ b) : a n = b :=
  le_antisymm (csSup_le ⟨_, attained⟩ (fun k hk ↦ upper k hk))
    (le_csSup ⟨_, fun k hk ↦ upper k hk⟩ attained)

/-- The total squared spread of points in an interval of radius r is at most
twice the squared radius times the square of the number of points. -/
private lemma coordinate_spread {k : ℕ} (x : Fin k → ℝ) {r : ℝ}
    (hx : ∀ i, (x i)^2 ≤ r^2) :
    (∑ i, ∑ j, (x i - x j)^2) ≤ 2 * k * (k * r^2) := by
  have pair (i j : Fin k) :
      (x i - x j)^2 = (x i)^2 + (x j)^2 - 2 * (x i * x j) := by ring
  have energy : (∑ i, (x i)^2) ≤ k * r^2 := calc
    _ ≤ ∑ _ : Fin k, r^2 := Finset.sum_le_sum fun i _ => hx i
    _ = _ := by simp
  have cross : (∑ i, ∑ j, x i * x j) = (∑ i, x i)^2 := by
    rw [pow_two, Fintype.sum_mul_sum]
  simp_rw [pair, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hprod : (∑ i, x i * ∑ j, x j) = (∑ i, x i)^2 := by
    simpa only [Finset.mul_sum] using cross
  rw [hprod]
  nlinarith only [sq_nonneg (∑ i, x i), mul_le_mul_of_nonneg_left energy
    (by positivity : (0 : ℝ) ≤ k)]

/-- Squared distances counted over ordered pairs give a packing bound
for a cube of centers whose half-side is at most r. -/
lemma packable_spread {e r : ℝ} {k : ℕ} (he : e ≤ 1 + 2*r)
    (h : Packable e k) : (k : ℝ) * (k - 1) ≤ 6 * k * (k * r^2) := by
  classical
  obtain ⟨c, hw, hs⟩ := h
  let x (i : Fin k) (t : Fin 3) := c i t - (1/2+r)
  have hx (i : Fin k) (t : Fin 3) : (x i t)^2 ≤ r^2 := by
    obtain ⟨hl, hu⟩ := hw i t
    have hb : 0 ≤ (r - x i t) * (r + x i t) :=
      mul_nonneg (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    nlinarith only [hb]
  have hdiff (i j : Fin k) : dist (c i) (c j)^2 = ∑ t, (x i t - x j t)^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    apply Finset.sum_congr rfl
    intro t _
    rw [Real.dist_eq, sq_abs]
    dsimp [x]
    ring
  have lower (i j : Fin k) : 1 - (if j = i then 1 else 0) ≤ dist (c i) (c j)^2 := by
    by_cases heq : j = i
    · simp [heq]
    · simpa [heq] using (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) dist_nonneg).2
        (hs i j (Ne.symm heq))
  calc
    _ = ∑ i : Fin k, ∑ j : Fin k, (1 - (if j = i then 1 else 0) : ℝ) := by
      simp [Finset.sum_sub_distrib]; ring
    _ ≤ ∑ i, ∑ j, dist (c i) (c j)^2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => lower i j
    _ = ∑ t : Fin 3, ∑ i, ∑ j, (x i t - x j t)^2 := by
      simp_rw [hdiff, Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))
        (t := (Finset.univ : Finset (Fin 3)))]
    _ ≤ ∑ _ : Fin 3, 2 * k * (k * r^2) := Finset.sum_le_sum fun t _ =>
      coordinate_spread (fun i => x i t) (fun i => hx i t)
    _ = _ := by simp; ring

private lemma edge_le_of_volume {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (hn : (n : ℝ) ≤ a^3) :
    (n : ℝ) ^ (1/3 : ℝ) ≤ a := by
  apply (pow_le_pow_iff_left₀ (by positivity) ha (by decide : 3 ≠ 0)).1
  have cube : ((n : ℝ) ^ (1/3 : ℝ)) ^ 3 = n := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := (n : ℝ)) (by positivity) (by decide : 3 ≠ 0)
  rw [cube]
  exact hn

lemma packable_le_one_of_volume_le_three {n k : ℕ} (hn : n ≤ 3)
    (h : Packable ((n : ℝ) ^ (1/3 : ℝ)) k) : k ≤ 1 := by
  have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  have bound := packable_spread (r := 1/4)
    (edge_le_of_volume (by norm_num) (by linarith : (n : ℝ) ≤ (1 + 2*(1/4:ℝ))^3)) h
  by_contra! hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith only [bound, mul_nonneg (sub_nonneg.mpr hk') (Nat.cast_nonneg k), hk']

lemma packable_le_two_of_volume_le_four {n k : ℕ} (hn : n ≤ 4)
    (h : Packable ((n : ℝ) ^ (1/3 : ℝ)) k) : k ≤ 2 := by
  have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have bound := packable_spread (r := 3/10)
    (edge_le_of_volume (by norm_num) (by linarith : (n : ℝ) ≤ (1 + 2*(3/10:ℝ))^3)) h
  by_contra! hk
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith only [bound, mul_nonneg (sub_nonneg.mpr hk') (Nat.cast_nonneg k), hk']

lemma packable_le_eight {e : ℝ} {k : ℕ} (he : e ≤ 4309 / 2000)
    (h : Packable e k) : k ≤ 8 := by
  classical
  obtain ⟨c, hwall, hsep⟩ := h
  let cell (i : Fin k) (t : Fin 3) : Bool := decide (c i t ≤ e / 2)
  have hinj : Function.Injective cell := by
    intro i j hcell
    by_contra hij
    have hcoord (t : Fin 3) : dist (c i t) (c j t) ≤ 2309 / 4000 := by
      have hs := congrFun hcell t
      obtain ⟨hil, hir⟩ := hwall i t
      obtain ⟨hjl, hjr⟩ := hwall j t
      rw [Real.dist_eq, abs_le]
      by_cases hi : c i t ≤ e / 2 <;> by_cases hj : c j t ≤ e / 2
      all_goals simp [cell, hi, hj] at hs
      all_goals constructor <;> linarith
    have hd : dist (c i) (c j) ^ 2 ≤ 3 * (2309 / 4000 : ℝ)^2 := calc
      _ = ∑ t : Fin 3, dist (c i t) (c j t)^2 := EuclideanSpace.dist_sq_eq _ _
      _ ≤ ∑ _t : Fin 3, (2309 / 4000 : ℝ)^2 := Finset.sum_le_sum fun t _ ↦
        (sq_le_sq₀ dist_nonneg (by norm_num)).2 (hcoord t)
      _ = _ := by norm_num
    have hge := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) dist_nonneg).2 (hsep i j hij)
    linarith
  simpa using Fintype.card_le_of_injective cell hinj

lemma packable_le_eight_of_volume_le_ten {n k : ℕ} (hn : n ≤ 10)
    (h : Packable ((n : ℝ) ^ ((1 : ℝ) / 3)) k) : k ≤ 8 := by
  refine packable_le_eight ?_ h
  apply le_of_lt
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  have hc : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = n := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := (n : ℝ)) (by positivity) (by decide : (3 : ℕ) ≠ 0)
  rw [hc]
  have hn' : (n : ℝ) ≤ 10 := by exact_mod_cast hn
  linarith

private lemma choose_cell (g : ℕ) (hg : 0 < g) {W y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ g * W) :
    ∃ q : Fin g, (q.val : ℝ) * W ≤ y ∧ y ≤ (q.val + 1 : ℝ) * W := by
  induction g with
  | zero => omega
  | succ g ih =>
    by_cases h : (g : ℝ) * W ≤ y
    · exact ⟨Fin.last g, h, by simpa using hy'⟩
    · have hg' : 0 < g := by
        by_contra! hzero
        have : g = 0 := by omega
        subst g
        simp at h
        linarith
      obtain ⟨q, hlo, hhi⟩ := ih hg' (le_of_lt (lt_of_not_ge h))
      exact ⟨q.castSucc, hlo, hhi⟩

/-- Round each center into one of g³ boxes. A pair of boxes bounds each
coordinate difference by one more than the distance between their indices. -/
theorem packing_cells {e W : ℝ} {k g : ℕ} (hg : 0 < g) (hW : 0 < W) (he : e ≤ 1 + W)
    (h : Packable e k) : ∃ b : Fin k → Fin 3 → Fin g, ∀ i j, i ≠ j →
      (g : ℝ)^2 ≤ W^2 * ∑ t, ((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2 := by
  classical
  obtain ⟨c, hw, hs⟩ := h
  have intervals (i : Fin k) (t : Fin 3) : ∃ q : Fin g,
      (q.val : ℝ) * W ≤ (g : ℝ) * (c i t - 1/2) ∧
      (g : ℝ) * (c i t - 1/2) ≤ (q.val + 1 : ℝ) * W := by
    obtain ⟨hleft, hright⟩ := hw i t
    exact choose_cell g hg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by
      exact mul_le_mul_of_nonneg_left (show c i t - 1/2 ≤ W by linarith) (Nat.cast_nonneg g))
  choose b hlo hhi using intervals
  refine ⟨b, ?_⟩
  intro i j hij
  have hcoord (t : Fin 3) : (g : ℝ) * dist (c i t) (c j t) ≤
      W * ((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ) := by
    let a := (b i t).val
    let d := (b j t).val
    have h₁ : (a : ℝ) ≤ d + (Nat.dist a d : ℝ) := by exact_mod_cast Nat.dist_tri_right' a d
    have h₂ : (d : ℝ) ≤ a + (Nat.dist a d : ℝ) := by exact_mod_cast Nat.dist_tri_right a d
    change (g : ℝ) * dist (c i t) (c j t) ≤ W * ((Nat.dist a d + 1 : ℕ) : ℝ)
    rw [Real.dist_eq, show (g : ℝ) * |c i t - c j t| = |(g : ℝ) * (c i t - c j t)| by
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (g : ℝ) from Nat.cast_nonneg g)], abs_le]
    push_cast
    have li : (a : ℝ) * W ≤ (g : ℝ) * (c i t - 1/2) := hlo i t
    have lj : (d : ℝ) * W ≤ (g : ℝ) * (c j t - 1/2) := hlo j t
    have ui : (g : ℝ) * (c i t - 1/2) ≤ (a + 1 : ℝ) * W := hhi i t
    have uj : (g : ℝ) * (c j t - 1/2) ≤ (d + 1 : ℝ) * W := hhi j t
    constructor
    · nlinarith only [li, uj, mul_le_mul_of_nonneg_right h₂ hW.le]
    · nlinarith only [lj, ui, mul_le_mul_of_nonneg_right h₁ hW.le]
  have hsquare : (1 : ℝ) ≤ dist (c i) (c j)^2 := by
    simpa using (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) dist_nonneg).2 (hs i j hij)
  calc
    (g : ℝ)^2 ≤ (g : ℝ)^2 * dist (c i) (c j)^2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsquare (sq_nonneg (g : ℝ))
    _ = ∑ t, ((g : ℝ) * dist (c i t) (c j t))^2 := by
      rw [EuclideanSpace.dist_sq_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ ∑ t, (W * ((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ))^2 :=
      Finset.sum_le_sum fun t _ => (sq_le_sq₀ (by positivity) (by positivity)).2 (hcoord t)
    _ = _ := by simp only [mul_pow, Finset.mul_sum]

private theorem packing_quarter_cells {e W : ℝ} {k : ℕ} (hW : 0 < W)
    (he : e ≤ 1 + W) (h : Packable e k) : ∃ b : Fin k → Fin 3 → Fin 4, ∀ i j, i ≠ j →
      16 ≤ W^2 * ∑ t, ((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2 := by
  simpa only [Nat.cast_ofNat, show (4 : ℝ)^2 = 16 by norm_num] using
    (packing_cells (g := 4) (by decide) hW he h)

-- Encode a quarter cube with coordinates (x,y,z) as 16x + 4y + z.
-- Reflecting each axis puts the first center in one of eight anchor cubes.
-- For each anchor, a row of bit masks colors its possible neighbors:
-- bit v in mask c means that cube v may be given color c.
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 4096 in
theorem quarter_grid_exclusions :
    (∀ b : Fin 5 → Fin 3 → Fin 4, ∃ i j, i ≠ j ∧
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < 24) ∧
    (∀ b : Fin 6 → Fin 3 → Fin 4, ∃ i j, i ≠ j ∧
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < 20) := by
  let enc (p : Fin 3 → Fin 4) : Fin 64 :=
    ⟨(p 0).val * 16 + (p 1).val * 4 + (p 2).val, by have := (p 0).isLt; have := (p 1).isLt; have := (p 2).isLt; omega⟩
  let weight (a b : Fin 64) : ℕ :=
    (Nat.dist (a.val / 16) (b.val / 16) + 1)^2 +
    (Nat.dist (a.val / 4 % 4) (b.val / 4 % 4) + 1)^2 +
    (Nat.dist (a.val % 4) (b.val % 4) + 1)^2
  have digits (p : Fin 3 → Fin 4) :
      (enc p).val / 16 = (p 0).val ∧ (enc p).val / 4 % 4 = (p 1).val ∧
      (enc p).val % 4 = (p 2).val := by
    dsimp [enc]
    have := (p 0).isLt
    have := (p 1).isLt
    have := (p 2).isLt
    omega
  have hweight (p q : Fin 3 → Fin 4) :
      (∑ t, (Nat.dist (p t).val (q t).val + 1)^2) = weight (enc p) (enc q) := by
    obtain ⟨a,b,c⟩ := digits p
    obtain ⟨d,e,f⟩ := digits q
    simp only [weight, Fin.sum_univ_three, a,b,c,d,e,f]
  let flip (a x : Fin 4) : Fin 4 := if a < 2 then x else ⟨3 - x.val, by omega⟩
  have hflip : ∀ a x y, Nat.dist (flip a x).val (flip a y).val = Nat.dist x.val y.val := by
    decide
  let anchor : Fin 8 → Fin 64 := ![0, 1, 4, 5, 16, 17, 20, 21]
  have anchors : ∀ x y z : Fin 4, ∃ r, (flip x x).val * 16 + (flip y y).val * 4 +
      (flip z z).val = (anchor r).val := by decide
  have rule (k T : ℕ) (mask : Fin 8 → Fin k → ℕ)
      (cover : ∀ r v, T ≤ weight (anchor r) v → ∃ c, (mask r c).testBit v.val = true)
      (indep : ∀ r c (u : Fin 64), (mask r c).testBit u.val = true →
        ∀ v : Fin 64, (mask r c).testBit v.val = true → weight u v < T) :
      ∀ b : Fin (k + 2) → Fin 3 → Fin 4, ∃ i j, i ≠ j ∧
        (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < T := by
    intro b
    by_contra! bad
    let box (i : Fin (k + 2)) := enc (fun t => flip (b 0 t) (b i t))
    obtain ⟨r, hr⟩ := anchors (b 0 0) (b 0 1) (b 0 2)
    have h0 : box 0 = anchor r := Fin.ext hr
    have far (i j : Fin (k + 2)) (h : i ≠ j) : T ≤ weight (box i) (box j) := by
      dsimp only [box]
      rw [← hweight (fun t => flip (b 0 t) (b i t)) (fun t => flip (b 0 t) (b j t))]
      simpa only [hflip] using bad i j h
    choose col hc using fun i : Fin (k + 1) =>
      cover r (box i.succ) (by rw [← h0]; exact far 0 i.succ (Fin.succ_ne_zero i).symm)
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by simp)
    have hj := hc j
    rw [← heq] at hj
    exact (Nat.not_lt_of_ge (far i.succ j.succ (fun h => hne (Fin.succ_injective _ h))))
      (indep r (col i) (box i.succ) (hc i) (box j.succ) hj)
  constructor
  · let mask : Fin 8 → Fin 3 → ℕ := ![
      ![0x8000ec80e880c800, 0xeec000800000000, 0x7100100000000000],
      ![0x4000e000d0008000, 0x8ec8080000000000, 0x3110100000000000],
      ![0x800888088088000, 0xf640400000000000, 0x8e000800000000],
      ![0x48d000000000000, 0xf800800000000000, 0x100000000000000],
      ![0x888888008000080, 0xf400600040000000, 0x8000e800],
      ![0x3000500000001000, 0xc800800080008000, 0x4000],
      ![0x88080800000008, 0xc800800080008000, 0x800],
      ![0x8000000000000000, 0x0, 0x0]]
    apply rule 3 24 mask
    · dsimp only [mask, anchor, weight]
      decide +kernel
    · dsimp only [mask, weight]
      decide +kernel
  · let mask : Fin 8 → Fin 4 → ℕ := ![
      ![0x8400cc00e880, 0x7310320010000000, 0x8ce00c800080000, 0x8420480020800000],
      ![0x60006000d000, 0x66d000000000000, 0xc8808c8088000000, 0x3110110010000000],
      ![0x88008808808, 0x1761000000000000, 0xe800e400c0000000, 0x8e000c00080000],
      ![0xec80c80080000000, 0x4e000800000000, 0x1310100000000000, 0x1000000000000],
      ![0x8088808800008, 0x1000700060001000, 0xeec0840000000000, 0x8000ec80],
      ![0xc000c000e800, 0x1000300010001000, 0xec80080000000000, 0x100000000000000],
      ![0x88008008888, 0x4000c00080004000, 0x88c000800080000, 0xa400000000000000],
      ![0x8808000000000000, 0x800000008000, 0x5000000000000000, 0x0]]
    apply rule 4 20 mask
    · dsimp only [mask, anchor, weight]
      decide +kernel
    · dsimp only [mask, weight]
      decide +kernel

/- Ten occupied boxes force two of them into the same octant. Their local
coordinates must be opposite corners. For each corner pair the common
neighbors admit a seven-coloring, so eight further boxes cannot be mutually far. -/
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem eighth_grid_exclusion (b : Fin 10 → Fin 3 → Fin 8) :
    ∃ i j, i ≠ j ∧ (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < 43 := by
  let enc (p : Fin 3 → Fin 8) : Fin 512 :=
    ⟨(p 0).val*64 + (p 1).val*8 + (p 2).val, by
      have := (p 0).isLt; have := (p 1).isLt; have := (p 2).isLt; omega⟩
  let weight (a b : Fin 512) : ℕ :=
    (Nat.dist (a.val/64) (b.val/64)+1)^2 +
    (Nat.dist (a.val/8%8) (b.val/8%8)+1)^2 + (Nat.dist (a.val%8) (b.val%8)+1)^2
  have digits (p : Fin 3 → Fin 8) :
      (enc p).val/64 = (p 0).val ∧ (enc p).val/8%8 = (p 1).val ∧ (enc p).val%8 = (p 2).val := by
    dsimp [enc]
    have := (p 0).isLt; have := (p 1).isLt; have := (p 2).isLt
    omega
  have hw (p q : Fin 3 → Fin 8) : weight (enc p) (enc q) =
      (∑ t, (Nat.dist (p t).val (q t).val + 1)^2) := by
    obtain ⟨a,b,c⟩ := digits p
    obtain ⟨d,e,f⟩ := digits q
    simp only [weight, Fin.sum_univ_three, a,b,c,d,e,f]
  let flip (a x : Fin 8) : Fin 8 := if a < 4 then x else ⟨7-x.val, by omega⟩
  have hf : ∀ a x y, Nat.dist (flip a x).val (flip a y).val = Nat.dist x.val y.val := by decide
  have low : ∀ a x : Fin 8, decide (a<4) = decide (x<4) → (flip a x).val < 4 := by decide
  let first : Fin 4 → Fin 512 := ![0,3,24,27]
  let last : Fin 4 → Fin 512 := ![219,216,195,192]
  have corners : ∀ a b c d e f : Fin 4,
      43 ≤ (Nat.dist a.val d.val+1)^2+(Nat.dist b.val e.val+1)^2+(Nat.dist c.val f.val+1)^2 →
      ∃ r, ((first r).val=a.val*64+b.val*8+c.val ∧ (last r).val=d.val*64+e.val*8+f.val) ∨
           ((last r).val=a.val*64+b.val*8+c.val ∧ (first r).val=d.val*64+e.val*8+f.val) := by
    decide +kernel
  let classes : Fin 4 → Fin 7 → List (Fin 512) := ![
    ![[6, 7, 15, 23, 39, 71, 79, 135],
      [48, 56, 57, 58, 60, 120, 121, 184],
      [384, 448, 449, 450, 452, 456, 457, 464],
      [47, 54, 55, 61, 62, 63, 111, 119, 125, 126, 127, 183, 190, 191, 255, 311, 318, 319],
      [263, 327, 335, 390, 391, 399, 407, 423, 453, 454, 455, 461, 462, 463, 470, 471, 479, 487],
      [312, 376, 377, 432, 440, 441, 442, 480, 488, 489, 496, 497, 498, 504, 505, 506, 507, 508],
      [367, 375, 381, 382, 383, 431, 438, 439, 444, 445, 446, 447, 486, 493, 494, 495, 500, 501, 502, 503, 509, 510, 511]],
    ![[51, 52, 53, 57, 58, 59, 60, 61, 62, 108, 109, 116, 117, 122, 123, 124, 125, 126, 180, 181, 187, 188, 189, 252, 253, 315, 316],
      [332, 333, 387, 388, 389, 396, 397, 404, 405, 449, 450, 451, 452, 453, 454, 458, 459, 460, 461, 462, 467, 468, 469, 476, 477, 483, 484],
      [372, 378, 379, 380, 428, 435, 436, 441, 442, 443, 444, 445, 490, 491, 492, 497, 498, 499, 500, 501, 504, 505, 506, 507, 508, 509],
      [39, 45, 46, 47, 54, 55, 63, 95, 102, 103, 110, 111, 118, 119, 127, 159, 165, 166, 167, 173, 174, 175, 182, 183, 190, 191, 223, 230, 231, 237, 238, 239, 245, 246, 247, 254, 255, 295, 302, 303, 310, 311],
      [207, 215, 263, 270, 271, 277, 278, 279, 286, 287, 325, 326, 327, 334, 335, 341, 342, 343, 349, 350, 351, 358, 359, 390, 391, 398, 399, 406, 407, 413, 414, 415, 422, 423, 455, 463, 470, 471, 478, 479],
      [293, 294, 301, 308, 309, 317, 318, 319, 357, 364, 365, 366, 367, 373, 374, 375, 381, 382, 383, 420, 421, 429, 430, 431, 437, 438, 439, 446, 447, 485, 486, 487, 493, 494, 495, 502, 503, 510, 511],
      [151, 222]],
    ![[15, 23, 30, 31, 38, 39, 46, 47, 55, 87, 95, 101, 102, 103, 109, 110, 111, 119, 159, 166, 167, 174, 175, 231, 239, 287, 295],
      [343, 351, 358, 359, 399, 407, 414, 415, 421, 422, 423, 431, 455, 462, 463, 469, 470, 471, 476, 477, 478, 479, 484, 485, 486, 487, 494, 495],
      [353, 360, 361, 408, 416, 417, 418, 424, 425, 426, 432, 456, 464, 465, 472, 473, 474, 480, 481, 482, 483, 488, 489, 490, 491, 496, 497],
      [45, 53, 54, 60, 61, 62, 63, 116, 117, 118, 123, 124, 125, 126, 127, 172, 173, 180, 181, 182, 183, 187, 188, 189, 190, 191, 237, 238, 244, 245, 246, 247, 251, 252, 253, 254, 255, 309, 310, 316, 317, 318],
      [249, 250, 298, 305, 306, 307, 312, 313, 314, 315, 362, 363, 368, 369, 370, 371, 372, 376, 377, 378, 379, 380, 427, 433, 434, 435, 436, 440, 441, 442, 443, 444, 498, 499, 504, 505, 506, 507, 508],
      [294, 300, 301, 302, 303, 308, 311, 319, 357, 364, 365, 366, 367, 373, 374, 375, 381, 382, 383, 420, 428, 429, 430, 437, 438, 439, 445, 446, 447, 492, 493, 500, 501, 502, 503, 509, 510, 511],
      [186, 243]],
    ![[63, 119, 126, 127, 175, 183, 189, 190, 191, 231, 239, 246, 247, 252, 253, 254, 255, 295, 302, 303, 309, 310, 311, 316, 317, 318, 319, 375, 382, 383],
      [71, 135, 143, 198, 199, 207, 215, 262, 263, 269, 270, 271, 278, 279, 287, 325, 326, 327, 333, 334, 335, 342, 343, 351, 390, 391, 399],
      [120, 184, 185, 240, 248, 249, 250, 297, 304, 305, 306, 312, 313, 314, 315, 360, 361, 368, 369, 370, 376, 377, 378, 379, 432, 440, 441],
      [340, 341, 349, 350, 389, 396, 397, 398, 404, 405, 406, 407, 412, 413, 414, 415, 421, 422, 452, 453, 454, 455, 459, 460, 461, 462, 463, 467, 468, 469, 470, 471, 475, 476, 477, 478, 479, 484, 485, 486, 487],
      [354, 362, 363, 371, 417, 418, 419, 424, 425, 426, 427, 428, 433, 434, 435, 436, 442, 443, 473, 474, 480, 481, 482, 483, 488, 489, 490, 491, 492, 496, 497, 498, 499, 500, 504, 505, 506, 507, 508],
      [294, 301, 308, 356, 357, 358, 359, 364, 365, 366, 367, 372, 373, 374, 380, 381, 420, 423, 429, 430, 431, 437, 438, 439, 444, 445, 446, 447, 493, 494, 495, 501, 502, 503, 509, 510, 511],
      [411, 466]]]
  have cover : ∀ r v, 43 ≤ weight (first r) v → 43 ≤ weight (last r) v →
      ∃ c, v ∈ classes r c := by
    dsimp only [first,last,classes,weight]
    decide +kernel
  have indep : ∀ r c, ((classes r c).all fun u =>
      (classes r c).all fun v => decide (weight u v < 43)) = true := by
    dsimp only [classes,weight]
    decide +kernel
  classical
  by_contra! bad
  let oct (i : Fin 10) (t : Fin 3) : Bool := decide (b i t < 4)
  obtain ⟨l,m,hlm,hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt oct (by decide)
  let p (i : Fin 10) (t : Fin 3) := flip (b l t) (b i t)
  let box (i : Fin 10) := enc (p i)
  have far (i j : Fin 10) (h : i ≠ j) : 43 ≤ weight (box i) (box j) := by
    change 43 ≤ weight (enc (p i)) (enc (p j))
    rw [hw]
    simpa only [p,hf] using bad i j h
  let lc (t : Fin 3) : Fin 4 := ⟨(p l t).val, low _ _ rfl⟩
  let mc (t : Fin 3) : Fin 4 := ⟨(p m t).val, low _ _ (congrFun hsame t)⟩
  have hlmw := far l m hlm
  change 43 ≤ weight (enc (p l)) (enc (p m)) at hlmw
  rw [hw,Fin.sum_univ_three] at hlmw
  obtain ⟨r,hanchor⟩ := corners (lc 0) (lc 1) (lc 2) (mc 0) (mc 1) (mc 2) hlmw
  let rest : Finset (Fin 10) := (Finset.univ.erase l).erase m
  have memm : m ∈ (Finset.univ.erase l : Finset (Fin 10)) := by simp [hlm.symm]
  have room : rest.card = 8 := by
    simp only [rest,Finset.card_erase_of_mem memm,Finset.card_erase_of_mem (Finset.mem_univ l)]
    decide
  have assign (u : rest) : ∃ c, box u ∈ classes r c := by
    have hu := u.property
    simp only [rest,Finset.mem_erase,Finset.mem_univ,and_true] at hu
    have leftDist := far l u hu.2.symm
    have rightDist := far m u hu.1.symm
    rcases hanchor with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · apply cover r
      · rw [show first r = box l from Fin.ext h1]; exact leftDist
      · rw [show last r = box m from Fin.ext h2]; exact rightDist
    · apply cover r
      · rw [show first r = box m from Fin.ext h2]; exact rightDist
      · rw [show last r = box l from Fin.ext h1]; exact leftDist
  choose col hc using assign
  obtain ⟨u,v,huv,hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by
    simp only [Fintype.card_coe,room,Fintype.card_fin]; decide)
  have h := hc v
  rw [← hcol] at h
  exact (Nat.not_lt_of_ge (far u v (fun he => huv (Subtype.ext he)))) (of_decide_eq_true ((List.all_eq_true.mp (List.all_eq_true.mp (indep r (col u)) _ (hc u))) _ h))

private lemma edge_le_one_add {x W : ℝ} (hx : 0 ≤ x) (hW : 0 ≤ W)
    (h : x ≤ (1 + W)^3) : x ^ (1/3 : ℝ) ≤ 1 + W := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  have hc : (x ^ (1/3 : ℝ)) ^ 3 = x := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := x) hx (by decide : (3 : ℕ) ≠ 0)
  rwa [hc]

private lemma excluded_by_grid {k T : ℕ} {W e : ℝ} (hW : 0 < W) (he : e ≤ 1 + W)
    (hlimit : W^2 * (T : ℝ) < 16)
    (hex : ∀ b : Fin k → Fin 3 → Fin 4, ∃ i j, i ≠ j ∧
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < T + 1) : ¬ Packable e k := by
  intro h
  obtain ⟨b, hb⟩ := packing_quarter_cells hW he h
  obtain ⟨i, j, hij, hsmall⟩ := hex b
  have hcast : (∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2)) ≤ (T : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp hsmall
  exact hlimit.not_ge ((hb i j hij).trans (mul_le_mul_of_nonneg_left hcast (sq_nonneg W)))

theorem no_five_at_six : ¬ Packable ((6 : ℝ) ^ (1/3 : ℝ)) 5 :=
  excluded_by_grid (T := 23) (W := 818/1000) (by norm_num)
    (edge_le_one_add (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    quarter_grid_exclusions.1

theorem no_six_at_seven : ¬ Packable ((7 : ℝ) ^ (1/3 : ℝ)) 6 :=
  excluded_by_grid (T := 19) (W := 913/1000) (by norm_num)
    (edge_le_one_add (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    quarter_grid_exclusions.2

theorem packable_count_le_64 {n k : ℕ} (hn : n ≤ 34)
    (h : Packable ((n : ℝ) ^ (1/3 : ℝ)) k) : k ≤ 64 := by
  have hn' : (n : ℝ) ≤ 34 := by exact_mod_cast hn
  have hedge : (n : ℝ) ^ (1/3 : ℝ) ≤ 1 + 9/4 :=
    edge_le_one_add (by positivity) (by norm_num) (by linarith)
  obtain ⟨b, hb⟩ := packing_quarter_cells (W := 9/4) (by norm_num) hedge h
  have hinj : Function.Injective b := by
    intro i j heq
    by_contra hij
    have hbad := hb i j hij
    rw [heq] at hbad
    norm_num at hbad
  simpa using Fintype.card_le_of_injective b hinj

/-- The eight-by-eight-by-eight grid excludes ten centers at volume eleven. -/
theorem no_ten_at_eleven : ¬ Packable ((11 : ℝ) ^ (1/3 : ℝ)) 10 := by
  intro h
  have he : (11 : ℝ) ^ (1/3 : ℝ) ≤ 1 + 153/125 :=
    edge_le_one_add (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b,hb⟩ := packing_cells (g := 8) (W := 153/125) (by decide) (by norm_num) he h
  obtain ⟨i,j,hij,hclose⟩ := eighth_grid_exclusion b
  have hcast : (∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2)) ≤ 42 := by
    exact_mod_cast (by omega :
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) ≤ 42)
  have limit : (153/125 : ℝ)^2 * 42 < 64 := by norm_num
  have lower : 64 ≤ (153/125 : ℝ)^2 *
      ∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2) := by
    simpa only [Nat.cast_ofNat, show (8 : ℝ)^2 = 64 by norm_num] using hb i j hij
  exact limit.not_ge (lower.trans (mul_le_mul_of_nonneg_left hcast (sq_nonneg _)))

/-- Nine centers attain the maximum at volume eleven. -/
theorem exact_at_eleven : a 11 = data.getD 10 0 := by
  apply value_of_attained_bound (table_packable 11 (by decide) (by decide))
  intro k hk
  change k ≤ 9
  by_contra! hlarge
  exact no_ten_at_eleven (packable_mono (by decide : 11 ≤ 11) (by omega) hk)

/-- A finite box bound makes the supremum an upper bound on every
achievable count. In particular it bounds all 34 explicit constructions. -/
theorem table_lower_bound {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 34) :
    data.getD (n - 1) 0 ≤ a n := by
  exact le_csSup (s := {k : ℕ | Packable ((n : ℝ) ^ (1/3 : ℝ)) k})
    ⟨64, fun _ hk ↦ packable_count_le_64 hN hk⟩ (table_packable n hn hN)

/-- Exact maxima at each integer volume from 1 through 10. -/
theorem exact_small_volumes {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 10) :
    a n = data.getD (n - 1) 0 := by
  apply value_of_attained_bound (table_packable n hn (by omega))
  intro k hp
  have le4 (h : n ≤ 6) : k ≤ 4 := by
    by_contra! hk
    exact no_five_at_six (packable_mono h (by omega) hp)
  have le5 (h : n ≤ 7) : k ≤ 5 := by
    by_contra! hk
    exact no_six_at_seven (packable_mono h (by omega) hp)
  interval_cases n <;> first
    | exact packable_le_one_of_volume_le_three (by decide) hp
    | exact packable_le_two_of_volume_le_four (by decide) hp
    | exact le4 (by decide)
    | exact le5 (by decide)
    | exact packable_le_eight_of_volume_le_ten (by decide) hp

/-- At the end of each remaining constant run through volume 18, rule out
the first count above the OEIS entry. -/
def H1 : Prop := ∀ v ∈ ([12, 13, 14, 17, 18] : List ℕ),
  ¬ Packable ((v : ℝ) ^ (1 / 3 : ℝ)) (data.getD (v - 1) 0 + 1)

/-- The corresponding exclusions for the eight remaining larger volumes. -/
def H2 : Prop := ∀ v ∈ ([20, 22, 24, 25, 26, 30, 33, 34] : List ℕ),
  ¬ Packable ((v : ℝ) ^ (1 / 3 : ℝ)) (data.getD (v - 1) 0 + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084824.main := by
  intro small large n hn hN
  by_cases hsmall : n ≤ 10
  · exact exact_small_volumes hn hsmall
  by_cases h11 : n = 11
  · subst n; exact exact_at_eleven
  have intervals : ∀ i : Fin 24, ∃ j : Fin 35, i.val + 11 ≤ j.val ∧
      data.getD (i.val + 10) 0 = data.getD (j.val - 1) 0 ∧
      (j.val ∈ ([12, 13, 14, 17, 18] : List ℕ) ∨
       j.val ∈ ([20, 22, 24, 25, 26, 30, 33, 34] : List ℕ)) := by decide
  obtain ⟨j, hnj, hcount, hcase⟩ := intervals ⟨n - 11, by omega⟩
  change n - 11 + 11 ≤ j.val at hnj
  change data.getD (n - 11 + 10) 0 = data.getD (j.val - 1) 0 at hcount
  rw [show n - 11 + 10 = n - 1 by omega] at hcount
  have excluded : ¬ Packable ((j.val : ℝ) ^ (1 / 3 : ℝ)) (data.getD (j.val - 1) 0 + 1) :=
    hcase.elim (small _) (large _)
  apply value_of_attained_bound (table_packable n hn hN)
  intro k hk
  by_contra h
  exact excluded (packable_mono (by omega : n ≤ j.val) (by omega) hk)

end OMA.R_oeis_a084824_R2
