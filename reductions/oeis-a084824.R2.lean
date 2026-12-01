import OMAStatements.S_oeis_a084824

/-!
# Certified packings for all 34 volumes in OEIS A084824

Credit: @mdunn416

The table proposes maximum counts. We prove that every listed count is
attainable and that the counts at volumes 1 through 12 are optimal. The
remaining hypotheses ask only whether one more sphere can fit at the last
volume of each constant run. A packing with more spheres or in a smaller
cube would give one of these excluded packings by restriction.

The 18 integer coordinate sets below were rounded from the configurations
in Eckard Specht's Packomania collection (including work by the packing
authors credited there). For each set, Lean verifies all pairwise squared
distances and wall constraints using integers. No assumed numerical bound
on a packing radius enters the proof.

At volume 12 we give an independent finite-grid proof. As a literature
comparison, J. Schaer's ten-point theorem bounds the minimum pair
distance in the unit center cube by 3/4.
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


/- For volume twelve, use 16 cells per axis. Three centers in one octant
force a close pair. Of the remaining octant occupancies, each contains one
of six forbidden patterns up to an isometry of the cube.

The six certificates below consist solely of integer-interval cuts and
leaf inequalities. A code less than 100 selects a pair of centers by its
two decimal digits. A code 100 + 16*q + m splits the q-th coordinate
after m. Each leaf excludes the indicated pair even at its greatest
possible coordinate separations. The kernel checks both children of
every cut. -/

-- Each row selects a center, each column its grid coordinate.
private lemma score_upper {a b l h m n : ℕ}
    (hal : l ≤ a) (hah : a ≤ h) (hbl : m ≤ b) (hbh : b ≤ n) :
    (Nat.dist a b + 1)^2 ≤ (max (h-m) (n-l) + 1)^2 := by
  apply Nat.pow_le_pow_left
  simp only [Nat.dist]
  omega

-- Given a feasible configuration, some box on the pending stack still contains it.
private theorem six_obstructions (pat : List ℕ) (w : List ℕ) (p : ℕ → ℕ)
    (far : ∀ i j, i < j → j < pat.length →
      154 ≤ (Nat.dist (p (3*i)) (p (3*j))+1)^2 +
        (Nat.dist (p (3*i+1)) (p (3*j+1))+1)^2 +
        (Nat.dist (p (3*i+2)) (p (3*j+2))+1)^2)
    (inside : ∀ q, q < 3*pat.length →
      8 * (pat[q/3]! / 2^(q%3) % 2) ≤ p q ∧
      p q ≤ 8 * (pat[q/3]! / 2^(q%3) % 2) + 7) :
    let init (q : ℕ) := (8 * (pat[q/3]! / 2^(q%3) % 2), 8 * (pat[q/3]! / 2^(q%3) % 2) + 7)
    let part (s : ℕ → ℕ × ℕ) (i j t : ℕ) :=
      (max ((s (3*i+t)).2 - (s (3*j+t)).1) ((s (3*j+t)).2 - (s (3*i+t)).1) + 1)^2
    let step (stack : List (ℕ → ℕ × ℕ)) (code : ℕ) :=
      match stack with
      | [] => []
      | s :: tail =>
        if code < 100 then
          let i := code%10
          let j := code/10
          if i < j ∧ j < pat.length ∧ part s i j 0 + part s i j 1 + part s i j 2 < 154
          then tail else stack
        else
          let q := (code-100)/16
          let m := (code-100)%16
          Function.update s q ((s q).1, min (s q).2 m) ::
            Function.update s q (max (s q).1 (m+1), (s q).2) :: tail
    (w.foldl step [init]).isEmpty = false := by
  intro init part step
  let fits (s : ℕ → ℕ × ℕ) := ∀ q, q < 3 * pat.length →
    (s q).1 ≤ p q ∧ p q ≤ (s q).2
  let live (st : List (ℕ → ℕ × ℕ)) := ∃ s ∈ st, fits s
  have advance (st : List (ℕ → ℕ × ℕ)) (tok : ℕ) (h : live st) : live (step st tok) := by
    obtain ⟨u,hu,good⟩ := h
    rcases st with _ | ⟨s,tail⟩
    · simp at hu
    · simp only [List.mem_cons] at hu
      dsimp only [step]
      split_ifs with htok hbad
      · rcases hu with rfl | hu
        · obtain ⟨hij,hj,hscore⟩ := hbad
          have bound (t : ℕ) (ht : t ≤ 2) :
              (Nat.dist (p (3*(tok%10)+t)) (p (3*(tok/10)+t))+1)^2 ≤ part u (tok%10) (tok/10) t := by
            obtain ⟨ha,hb⟩ := good (3*(tok%10)+t) (by omega)
            obtain ⟨hc,hd⟩ := good (3*(tok/10)+t) (by omega)
            exact score_upper ha hb hc hd
          have h0 := bound 0 (by decide)
          simp only [Nat.add_zero] at h0
          have h1 := bound 1 (by decide)
          have h2 := bound 2 (by decide)
          have hf := far _ _ hij hj
          omega
        · exact ⟨u,hu,good⟩
      · exact ⟨u,List.mem_cons.mpr hu,good⟩
      · rcases hu with rfl | hu
        · let k := (tok-100)/16
          let m := (tok-100)%16
          by_cases hh : p k ≤ m
          · refine ⟨_,List.mem_cons_self,?_⟩
            intro q hq
            by_cases hqk : q = k
            · subst q
              simpa [k,m] using And.intro (good k hq).1 (le_min (good k hq).2 hh)
            · simpa [Function.update_of_ne hqk,k] using good q hq
          · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
            intro q hq
            by_cases hqk : q = k
            · subst q
              simpa [k,m] using And.intro (max_le (good k hq).1 (Nat.succ_le_of_lt (by omega : m < p k))) (good k hq).2
            · simpa [Function.update_of_ne hqk,k] using good q hq
        · exact ⟨u,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu),good⟩
  have all (xs : List ℕ) (st : List (ℕ → ℕ × ℕ)) (h : live st) : live (xs.foldl step st) := by
    induction xs generalizing st with
    | nil => exact h
    | cons k ks ih => exact ih _ (advance st k h)
  obtain ⟨u,hum,_⟩ := all w [init] ⟨init, by simp, inside⟩
  cases he : w.foldl step [init] with
  | nil => simp [he] at hum
  | cons => rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem interval_patterns : ∀ pat ∈ ([[6,6,7,7],[3,3,5,5,6,6,7],[1,2,3,3,4,5,5,6,6],[1,1,2,2,4,4,7,7],[0,1,2,3,4,5,5,6,6,7],[0,1,2,3,3,4,4,5,6,7]] : List (List ℕ)), ∀ p : ℕ → ℕ,
      (∀ i j, i < j → j < pat.length →
        154 ≤ (Nat.dist (p (3*i)) (p (3*j))+1)^2 +
          (Nat.dist (p (3*i+1)) (p (3*j+1))+1)^2 +
          (Nat.dist (p (3*i+2)) (p (3*j+2))+1)^2) →
      (∀ q, q < 3*pat.length → 8 * (pat[q/3]! / 2^(q%3) % 2) ≤ p q ∧
        p q ≤ 8 * (pat[q/3]! / 2^(q%3) % 2) + 7) → False := by
  intro pat hp p far inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · have hh := six_obstructions [6,6,7,7] (List.flatten [
        [151,104,10,205,20,253,30,150,271,226,32,268,287,242,32,284,175,128,10,143,192,10,208,20,254,30,32,20,126,143,30,190,208,20,254,30,32,10,10,32,236,290,32,175,128,10,143,20],
        [190,208,20,254,30,32,10,126,143,192,10,208,20,254,30,32,30,10,32,32,220,274,32,287,242,32,284,175,128,10,143,30,190,208,20,254,30,32,10,126,143,192,10,208,20,254,30,32],
        [20,10,32,236,290,32,175,128,10,143,192,10,208,20,254,30,32,30,126,143,20,190,208,20,254,30,32,10,10,32,32,10,102,152,10,205,21,253,31,271,226,32,268,287,242,32,284,175],
        [128,10,191,31,142,208,21,254,31,32,10,126,191,144,10,208,21,254,31,32,21,10,32,236,290,32,175,128,10,191,144,10,208,21,254,31,32,31,126,191,21,142,208,21,254,31,32,10],
        [10,32,32,220,274,32,287,242,32,284,175,128,10,191,144,10,208,21,254,31,32,21,126,191,31,142,208,21,254,31,32,10,10,32,236,290,32,175,128,10,191,21,142,208,21,254,31,32],
        [10,126,191,144,10,208,21,254,31,32,31,10,32,32,10]]) p far inside
    revert hh
    decide +kernel
  · have hh := six_obstructions [3,3,5,5,6,6,7] (List.flatten [
        [159,112,10,158,175,128,10,174,183,136,10,429,60,182,255,208,32,254,263,216,32,413,62,431,60,236,20,262,414,62,432,60,287,240,32,399,416,62,286,298,346,367,321,54,295,344,54,381],
        [51,65,64,317,343,296,54,333,41,64,65,54,65,64,32,62,238,217,32,20,32,32,214,284,31,413,63,431,60,264,32,285,31,415,63,399,287,242,32,418,63,252,318,43,366,53,54,32],
        [63,60,32,32,206,256,32,263,216,32,237,21,415,62,399,432,60,239,290,32,260,418,62,204,318,42,366,52,54,32,32,62,60,214,264,32,413,63,431,60,284,30,414,63,432,60,288,241],
        [32,286,265,32,30,32,238,399,416,63,298,346,367,321,54,295,344,54,381,51,65,64,317,343,296,54,333,41,64,65,54,65,64,63,32,32,32,10,134,184,10,429,61,255,208,32,266,284],
        [31,254,263,216,32,239,21,286,415,62,260,173,31,156,334,41,382,51,54,10,31,32,213,289,31,237,414,63,186,157,113,10,173,129,10,133,265,252,210,32,264,32,31,32,31,10,10,10],
        [31,32,32,32,31,206,218,236,21,256,32,263,216,32,242,21,285,415,62,185,156,114,10,172,21,10,10,21,32,214,286,31,238,289,32,414,63,212,173,21,156,334,41,382,51,54,10,21],
        [32,32,21,32,10,10,126,176,10,183,136,10,429,60,182,255,208,32,218,236,20,254,263,216,32,242,20,285,415,62,137,156,114,10,124,20,10,10,20,32,214,286,30,238,289,32,414,63],
        [212,125,20,156,114,10,178,10,180,138,10,20,10,10,20,32,32,32,20,206,266,284,30,256,32,263,216,32,239,20,286,415,62,260,125,30,156,114,10,178,10,180,138,10,30,10,10,30],
        [32,213,289,30,237,414,63,138,157,113,10,125,177,10,181,265,204,258,32,264,32,30,32,30,10,10,10,30,32,32,30,32,10,134,184,10,429,61,255,208,32,254,263,216,32,237,20,415],
        [62,399,61,432,61,239,290,32,260,418,62,252,210,32,218,32,62,32,32,62,214,264,32,413,63,431,61,284,31,414,63,432,61,288,241,32,286,265,32,31,32,238,399,63,416,63,343,296],
        [54,335,41,322,43,64,294,382,51,368,53,318,334,385,51,344,54,65,54,54,54,32,32,32,206,256,32,263,216,32,413,62,431,61,236,21,262,414,62,432,61,287,240,32,399,62,416,62],
        [286,343,296,54,335,41,322,42,64,294,382,51,368,52,318,334,385,51,344,54,65,54,54,54,32,238,217,32,21,32,32,214,284,30,413,63,431,61,264,32,285,30,415,63,399,61,287,242],
        [32,418,63,204,258,32,212,266,32,63,32,32,63,32,32,10,10,10,110,160,10,175,128,10,174,183,136,10,429,60,182,255,208,32,254,263,216,32,237,21,415,62,399,60,432,60,239,290],
        [32,260,418,62,252,210,32,218,32,62,32,32,62,214,264,32,413,63,431,60,284,30,414,63,432,60,288,241,32,286,265,32,30,32,238,399,63,416,63,343,296,54,335,40,322,43,64,294],
        [382,50,368,53,318,334,385,50,344,54,65,54,54,54,32,32,32,206,256,32,263,216,32,413,62,431,60,236,20,262,414,62,432,60,287,240,32,399,62,416,62,286,343,296,54,335,40,322],
        [42,64,294,382,50,368,52,318,334,385,50,344,54,65,54,54,54,32,238,217,32,20,32,32,214,284,31,413,63,431,60,264,32,285,31,415,63,399,60,287,242,32,418,63,204,258,32,212],
        [266,32,63,32,32,63,32,32,10,134,184,10,429,61,255,208,32,218,236,21,254,263,216,32,242,21,285,415,62,185,108,162,10,172,21,10,10,21,32,214,286,31,238,289,32,414,63,212],
        [173,21,108,162,10,130,10,132,186,10,21,10,10,21,32,32,32,21,206,266,284,31,256,32,263,216,32,239,21,286,415,62,260,173,31,108,162,10,130,10,132,186,10,31,10,10,31,32],
        [213,289,31,237,414,63,186,109,161,10,173,129,10,133,265,204,258,32,264,32,31,32,31,10,10,10,31,32,32,31,32,10,10,126,176,10,183,136,10,429,60,182,255,208,32,266,284,30],
        [254,263,216,32,239,20,286,415,62,260,125,30,108,334,40,382,50,54,10,30,32,213,289,30,237,414,63,138,109,161,10,125,177,10,181,265,252,210,32,264,32,30,32,30,10,10,10,30],
        [32,32,32,30,206,218,236,20,256,32,263,216,32,242,20,285,415,62,137,108,162,10,124,20,10,10,20,32,214,286,30,238,289,32,414,63,212,125,20,108,334,40,382,50,54,10,20,32],
        [32,20,32,10,134,184,10,429,61,255,208,32,254,263,216,32,413,62,431,61,236,21,262,414,62,432,61,287,240,32,399,416,62,286,298,346,367,321,54,295,344,54,381,50,65,64,317,343],
        [296,54,333,40,64,65,54,65,64,32,62,238,217,32,21,32,32,214,284,30,413,63,431,61,264,32,285,30,415,63,399,287,242,32,418,63,252,318,43,366,53,54,32,63,61,32,32,206],
        [256,32,263,216,32,237,20,415,62,399,432,61,239,290,32,260,418,62,204,318,42,366,52,54,32,32,62,61,214,264,32,413,63,431,61,284,31,414,63,432,61,288,241,32,286,265,32,31],
        [32,238,399,416,63,298,346,367,321,54,295,344,54,381,50,65,64,317,343,296,54,333,40,64,65,54,65,64,63,32,32,32,10,10,10]]) p far inside
    revert hh
    decide +kernel
  · have hh := six_obstructions [1,2,3,3,4,5,5,6,6] (List.flatten [
        [255,208,32,154,254,153,271,224,32,122,270,121,279,232,32,278,399,352,65,298,398,297,407,360,65,380,52,406,431,384,65,136,118,135,111,30,430,134,487,440,87,486,511,464,87,312,294,476],
        [72,311,335,64,510,527,480,87,184,150,183,175,31,310,526,182,113,116,269,30,148,253,31,30,31,30,177,148,253,31,116,269,30,31,30,31,337,292,397,64,132,429,60,64,60,64,117,133],
        [149,181,210,253,269,225,32,277,252,31,30,32,31,32,226,253,269,277,252,31,30,32,31,32,234,253,269,277,252,31,30,32,31,32,253,269,277,252,31,30,252,148,268,114,30,116,132,178],
        [31,180,405,428,60,293,396,64,354,65,362,65,386,52,429,60,65,64,63,31,30,30,31,31,32,31,269,30,32,485,81,508,525,81,84,81,253,31,269,30,31,396,405,60,429,60,64,60],
        [252,269,30,31,30,81,87,84,81,31,81,84,87,84,64,84,462,477,73,313,295,442,525,182,175,31,81,81,87,75,64,74,87,87,438,488,87,511,464,87,525,83,314,296,510,313,295,490],
        [477,182,175,31,71,71,87,85,64,84,87,64,84,462,311,335,64,294,479,528,87,184,150,183,175,31,310,512,87,478,182,113,116,269,30,148,253,31,30,31,30,177,148,253,31,116,269,30],
        [31,30,31,337,292,397,64,132,429,60,64,60,64,117,133,149,181,210,253,269,225,32,277,252,31,30,32,31,32,226,253,269,277,252,31,30,32,31,32,234,253,269,277,252,31,30,32,31],
        [32,253,269,277,252,31,30,252,148,268,114,30,116,132,178,31,180,405,428,60,293,396,64,354,65,362,65,386,52,429,60,65,64,63,31,30,30,31,31,32,31,269,30,32,437,71,460,477],
        [71,74,71,253,31,269,30,31,396,405,60,429,60,64,60,252,269,30,31,30,71,87,74,71,31,71,74,64,74,87,87,60,65,60,30,60,382,137,119,361,65,52,30,50,65,65,358,428],
        [63,408,65,429,63,432,386,65,295,396,309,462,76,510,86,87,64,65,64,382,135,111,30,119,50,30,50,65,65,64,65,64,350,297,400,65,407,360,65,381,53,406,431,136,118,384,65,135],
        [111,30,132,430,60,65,60,60,30,60,382,434,65,137,119,276,295,348,309,462,75,510,85,87,54,65,54,53,30,50,65,65,358,408,65,428,62,432,385,65,430,137,119,409,65,62,30,60],
        [65,382,135,111,30,118,134,487,440,87,486,511,464,87,312,294,476,72,311,335,54,510,527,480,87,184,150,183,175,31,310,526,182,113,116,269,30,148,253,31,30,31,30,177,148,253,31,116],
        [269,30,31,30,31,337,292,349,54,132,381,50,54,50,54,117,133,149,181,210,253,269,225,32,277,252,31,30,32,31,32,226,253,269,277,252,31,30,32,31,32,234,253,269,277,252,31,30],
        [32,31,32,253,269,277,252,31,30,252,148,268,114,30,116,132,178,31,180,357,380,50,293,348,54,402,65,410,65,434,62,381,50,65,54,53,31,30,30,31,31,32,31,269,30,32,485,81],
        [508,525,81,84,81,253,31,269,30,31,348,357,50,381,50,54,50,252,269,30,31,30,81,87,84,81,31,81,84,87,84,54,84,462,477,73,313,295,442,525,182,175,31,81,81,87,76,54],
        [74,87,87,438,488,87,511,464,87,525,83,314,296,510,313,295,490,477,182,175,31,71,71,87,86,54,84,87,54,84,462,311,335,54,294,479,528,87,184,150,183,175,31,310,512,87,478,182],
        [113,116,269,30,148,253,31,30,31,30,177,148,253,31,116,269,30,31,30,31,337,292,349,54,132,381,50,54,50,54,117,133,149,181,210,253,269,225,32,277,252,31,30,32,31,32,226,253],
        [269,277,252,31,30,32,31,32,234,253,269,277,252,31,30,32,31,32,253,269,277,252,31,30,252,148,268,114,30,116,132,178,31,180,357,380,50,293,348,54,402,65,410,65,434,62,381,50],
        [65,54,53,31,30,30,31,31,32,31,269,30,32,437,71,460,477,71,74,71,253,31,269,30,31,348,357,50,381,50,54,50,252,269,30,31,30,71,87,74,71,31,71,74,54,74,87,87],
        [50,30,50,65,65,54,65,32,230,280,32,399,352,65,410,428,63,298,398,297,407,360,65,383,53,430,135,404,269,63,151,252,181,478,73,526,83,87,31,32,31,63,60,65,357,433,63,381],
        [134,111,118,109,353,50,133,282,117,268,30,151,252,176,31,182,149,210,32,226,32,228,116,269,30,32,30,32,31,31,32,31,30,63,50,50,30,50,50,65,65,64,65,64,63,350,297,362],
        [380,53,400,65,407,360,65,386,53,429,134,111,118,281,116,269,30,32,30,53,30,60,60,65,358,430,63,382,135,433,65,356,269,53,151,252,181,478,73,526,83,87,31,32,31,53,50,65],
        [65,53,54,65,32,30,32,30,222,121,272,32,279,232,32,278,399,352,65,362,380,52,298,398,297,407,360,65,386,52,429,134,111,60,118,233,116,221,20,32,20,52,20,60,65,358,430,62],
        [382,135,433,65,356,221,52,252,151,210,32,274,32,177,276,181,31,234,32,52,32,31,31,32,52,50,65,65,64,65,64,52,350,297,410,428,62,400,65,407,360,65,383,52,430,135,404,221],
        [62,252,151,210,32,274,32,177,276,181,31,234,32,62,32,31,31,32,62,60,65,357,433,62,381,134,111,50,118,113,50,349,133,296,234,117,220,20,252,151,210,32,274,32,177,276,181,31],
        [116,221,20,32,20,32,31,31,32,20,62,54,50,50,20,50,65,65,62,54,65,32,230,280,32,399,352,65,298,398,297,407,360,65,381,52,406,431,136,118,384,65,135,111,132,430,60,65],
        [60,20,60,20,60,382,434,65,137,119,228,396,295,337,354,65,404,309,64,362,65,52,65,64,64,65,52,20,50,65,65,358,408,65,428,63,432,385,65,430,137,119,409,65,63,20,60,65],
        [382,135,111,118,134,487,440,87,479,73,466,76,510,526,183,311,482,73,281,151,175,81,148,253,31,32,31,31,73,84,81,87,87,438,526,83,512,86,462,478,183,311,529,83,490,282,152,253],
        [151,175,71,148,180,252,31,210,32,220,108,116,274,32,177,228,133,20,354,50,357,50,381,50,65,32,31,20,20,32,31,31,31,32,31,83,83,74,71,87,87,87,50,20,20,50,65,65],
        [64,65,64,350,297,400,65,407,360,65,380,53,406,431,384,65,136,118,135,111,430,134,487,440,87,479,73,466,75,510,526,183,311,482,73,281,151,175,81,148,253,31,32,31,31,73,84,81],
        [87,87,438,526,83,512,85,462,478,183,311,529,83,490,282,152,253,151,175,71,148,180,252,31,210,32,220,108,116,274,32,177,228,133,20,402,60,405,60,429,60,65,32,31,20,20,32,31],
        [31,31,32,31,83,83,74,71,87,87,87,60,65,20,60,20,60,382,137,119,361,65,53,20,50,65,65,358,428,62,408,65,429,62,432,386,65,348,295,337,402,65,356,309,54,410,65,430],
        [62,65,65,54,54,65,382,135,111,119,50,20,20,50,65,65,54,65,32,20,32,31,32,31,206,153,256,32,271,224,32,122,270,121,279,232,32,278,399,352,65,298,398,297,407,360,65,381],
        [53,406,431,136,118,384,65,135,111,132,430,60,65,60,30,60,30,60,382,434,65,137,119,276,396,295,337,354,65,404,309,64,362,65,53,65,64,64,65,53,30,50,65,65,358,408,65,428],
        [62,432,385,65,430,137,119,409,65,62,30,60,65,382,135,111,118,134,487,440,87,479,72,466,76,510,526,183,311,482,72,233,151,175,81,148,205,21,32,21,21,72,84,81,87,87,438,526],
        [82,512,86,462,478,183,311,529,82,490,234,152,205,151,175,71,148,180,204,21,258,32,268,108,116,226,32,177,276,133,30,354,50,357,50,381,50,65,32,21,30,30,32,21,21,21,32,21],
        [82,82,74,71,87,87,87,50,30,30,50,65,65,64,65,64,350,297,400,65,407,360,65,380,52,406,431,384,65,136,118,135,111,430,134,487,440,87,479,72,466,75,510,526,183,311,482,72],
        [233,151,175,81,148,205,21,32,21,21,72,84,81,87,87,438,526,82,512,85,462,478,183,311,529,82,490,234,152,205,151,175,71,148,180,204,21,258,32,268,108,116,226,32,177,276,133,30],
        [402,60,405,60,429,60,65,32,21,30,30,32,21,21,21,32,21,82,82,74,71,87,87,87,60,65,30,60,30,60,382,137,119,361,65,52,30,50,65,65,358,428,63,408,65,429,63,432],
        [386,65,348,295,337,402,65,356,309,54,410,65,430,63,65,65,54,54,65,382,135,111,119,50,30,30,50,65,65,54,65,32,230,280,32,399,352,65,362,380,53,298,398,297,407,360,65,386],
        [53,429,134,111,60,118,281,116,269,30,32,30,53,30,60,65,358,430,63,382,135,433,65,356,269,53,204,151,258,32,226,32,177,228,181,21,282,32,53,32,21,21,32,53,50,65,65,64],
        [65,64,53,350,297,410,428,63,400,65,407,360,65,383,53,430,135,404,269,63,204,151,258,32,226,32,177,228,181,21,282,32,63,32,21,21,32,63,60,65,357,433,63,381,134,111,50,118],
        [113,50,349,133,296,282,117,268,30,204,151,258,32,226,32,177,228,181,21,116,269,30,32,30,32,21,21,32,30,63,54,50,50,30,50,65,65,63,54,65,32,30,32,30,222,121,272,32],
        [279,232,32,278,399,352,65,410,428,62,298,398,297,407,360,65,383,52,430,135,404,221,62,151,204,181,478,72,526,82,87,21,32,21,62,60,65,357,433,62,381,134,111,118,109,353,50,133],
        [234,117,220,20,151,204,176,21,182,149,258,32,274,32,276,116,221,20,32,20,32,21,21,32,21,20,62,50,50,20,50,50,65,65,64,65,64,62,350,297,362,380,52,400,65,407,360,65],
        [386,52,429,134,111,118,233,116,221,20,32,20,52,20,60,60,65,358,430,62,382,135,433,65,356,221,52,151,204,181,478,72,526,82,87,21,32,21,52,50,65,65,52,54,65,32,230,280],
        [32,399,352,65,298,398,297,407,360,65,380,53,406,431,384,65,136,118,135,111,20,430,134,487,440,87,486,511,464,87,312,294,476,73,311,335,64,510,527,480,87,184,150,183,175,21,310,526],
        [182,113,116,221,20,148,205,21,20,21,20,177,148,205,21,116,221,20,21,20,21,337,292,397,64,132,429,60,64,60,64,117,133,149,181,205,221,229,204,21,20,258,32,274,32,282,32,204],
        [148,220,114,20,116,132,178,21,180,405,428,60,293,396,64,354,65,362,65,386,53,429,60,65,64,62,21,20,20,21,21,32,21,221,20,32,485,81,508,525,81,84,81,205,21,221,20,21],
        [396,405,60,429,60,64,60,204,221,20,21,20,81,87,84,81,21,81,84,87,84,64,84,462,477,72,313,295,442,525,182,175,21,81,81,87,75,64,74,87,87,438,488,87,511,464,87,525],
        [82,314,296,510,313,295,490,477,182,175,21,71,71,87,85,64,84,87,64,84,462,311,335,64,294,479,528,87,184,150,183,175,21,310,512,87,478,182,113,116,221,20,148,205,21,20,21,20],
        [177,148,205,21,116,221,20,21,20,21,337,292,397,64,132,429,60,64,60,64,117,133,149,181,205,221,229,204,21,20,258,32,274,32,282,32,204,148,220,114,20,116,132,178,21,180,405,428],
        [60,293,396,64,354,65,362,65,386,53,429,60,65,64,62,21,20,20,21,21,32,21,221,20,32,437,71,460,477,71,74,71,205,21,221,20,21,396,405,60,429,60,64,60,204,221,20,21],
        [20,71,87,74,71,21,71,74,64,74,87,87,60,65,60,20,60,382,137,119,361,65,53,20,50,65,65,358,428,62,408,65,429,62,432,386,65,295,396,309,462,76,510,86,87,64,65,64],
        [382,135,111,20,119,50,20,50,65,65,64,65,64,350,297,400,65,407,360,65,381,52,406,431,136,118,384,65,135,111,20,132,430,60,65,60,60,20,60,382,434,65,137,119,228,295,348,309],
        [462,75,510,85,87,54,65,54,52,20,50,65,65,358,408,65,428,63,432,385,65,430,137,119,409,65,63,20,60,65,382,135,111,20,118,134,487,440,87,486,511,464,87,312,294,476,73,311],
        [335,54,510,527,480,87,184,150,183,175,21,310,526,182,113,116,221,20,148,205,21,20,21,20,177,148,205,21,116,221,20,21,20,21,337,292,349,54,132,381,50,54,50,54,117,133,149,181],
        [205,221,229,204,21,20,258,32,274,32,282,32,204,148,220,114,20,116,132,178,21,180,357,380,50,293,348,54,402,65,410,65,434,63,381,50,65,54,52,21,20,20,21,21,32,21,221,20],
        [32,485,81,508,525,81,84,81,205,21,221,20,21,348,357,50,381,50,54,50,204,221,20,21,20,81,87,84,81,21,81,84,87,84,54,84,462,477,72,313,295,442,525,182,175,21,81,81],
        [87,76,54,74,87,87,438,488,87,511,464,87,525,82,314,296,510,313,295,490,477,182,175,21,71,71,87,86,54,84,87,54,84,462,311,335,54,294,479,528,87,184,150,183,175,21,310,512],
        [87,478,182,113,116,221,20,148,205,21,20,21,20,177,148,205,21,116,221,20,21,20,21,337,292,349,54,132,381,50,54,50,54,117,133,149,181,205,221,229,204,21,20,258,32,274,32,282],
        [32,204,148,220,114,20,116,132,178,21,180,357,380,50,293,348,54,402,65,410,65,434,63,381,50,65,54,52,21,20,20,21,21,32,21,221,20,32,437,71,460,477,71,74,71,205,21,221],
        [20,21,348,357,50,381,50,54,50,204,221,20,21,20,71,87,74,71,21,71,74,54,74,87,87,50,20,50,65,65,54,65,32,20,32,21,32]]) p far inside
    revert hh
    decide +kernel
  · have hh := six_obstructions [1,1,2,2,4,4,7,7] (List.flatten [
        [159,112,10,158,167,120,10,166,183,136,10,182,247,200,32,246,271,224,32,270,279,232,32,278,343,296,54,342,359,312,54,332,40,358,383,336,54,382,447,400,76,478,72,464,74,414,434,60],
        [76,76,398,431,62,418,64,462,482,70,76,76,76,54,334,297,54,40,54,54,310,333,41,380,53,361,54,381,53,340,298,54,308,334,41,382,338,54,245,53,202,32,268,53,32,54,54,54],
        [54,54,294,344,54,359,312,54,333,43,381,51,356,292,346,54,314,54,334,43,382,51,54,54,54,310,380,50,360,54,384,337,54,382,345,54,50,54,334,447,400,76,478,72,464,75,414,434],
        [60,76,76,398,431,62,418,65,462,482,70,76,76,76,54,54,54,32,230,280,32,343,296,54,362,380,53,342,359,312,54,335,43,382,356,269,53,244,202,32,226,32,228,282,32,53,32,32],
        [53,54,309,385,53,333,41,54,54,54,53,294,314,332,43,344,54,359,312,54,338,43,381,51,54,310,382,53,334,385,54,308,269,43,244,202,32,226,32,228,282,32,43,32,32,43,54,54],
        [43,54,32,32,222,272,32,279,232,32,201,276,114,20,244,220,20,32,32,32,20,230,164,221,21,282,32,244,202,32,21,32,21,32,32,32,198,248,32,271,224,32,270,279,232,32,164,269],
        [31,276,196,250,32,31,32,32,31,230,249,282,32,312,360,54,53,43,30,32,32,222,272,32,279,232,32,278,343,296,54,362,380,52,342,359,312,54,335,42,382,356,221,52,196,250,32,274],
        [32,276,234,32,52,32,32,52,54,309,385,52,333,41,54,54,54,52,294,314,332,42,344,54,359,312,54,338,42,381,51,54,310,382,52,334,385,54,308,221,42,196,250,32,274,32,276,234],
        [32,42,32,32,42,54,54,42,54,32,230,280,32,343,296,54,342,359,312,54,332,40,358,383,336,54,382,447,400,76,478,73,464,74,414,434,60,76,76,398,431,63,418,64,462,482,70,76],
        [76,76,54,334,297,54,40,54,54,310,333,41,380,52,361,54,381,52,340,298,54,308,334,41,382,338,54,197,52,250,32,220,52,32,54,54,54,54,54,294,344,54,359,312,54,333,42,381],
        [51,356,292,346,54,314,54,334,42,382,51,54,54,54,310,380,50,360,54,384,337,54,382,345,54,50,54,334,447,400,76,478,73,464,75,414,434,60,76,76,398,431,63,418,65,462,482,70],
        [76,76,76,54,54,54,32,32,32,10,134,184,10,247,200,32,246,271,224,32,270,279,232,32,278,343,296,54,335,41,382,362,342,336,54,359,312,54,340,157,51,114,10,164,122,10,132,186],
        [10,51,10,10,51,309,185,156,41,10,41,54,51,53,54,294,382,51,334,384,54,314,344,54,359,312,54,276,333,43,54,43,310,292,157,41,114,10,164,122,10,132,186,10,41,10,10,41],
        [54,43,54,54,32,230,280,32,343,296,54,335,41,382,356,312,54,340,157,51,114,10,164,122,10,132,186,10,51,10,10,51,53,54,294,382,51,334,308,360,54,292,157,41,114,10,164,122],
        [10,132,186,10,41,10,10,41,43,54,54,32,32,222,272,32,279,232,32,164,221,21,276,244,202,32,21,32,32,21,230,201,282,32,114,20,244,220,20,32,32,20,32,32,32,198,248,32],
        [271,224,32,270,279,232,32,249,276,114,30,196,268,30,32,32,32,30,230,164,269,31,282,32,398,63,446,73,76,31,32,32,222,272,32,279,232,32,278,343,296,54,335,41,382,356,312,54],
        [340,157,51,114,10,164,122,10,132,186,10,51,10,10,51,52,54,294,382,51,334,308,360,54,292,157,41,114,10,164,122,10,132,186,10,41,10,10,41,42,54,54,32,230,280,32,343,296],
        [54,335,41,382,362,342,336,54,359,312,54,340,157,51,114,10,164,122,10,132,186,10,51,10,10,51,309,185,156,41,10,41,54,51,52,54,294,382,51,334,384,54,314,344,54,359,312,54],
        [228,333,42,54,42,310,292,157,41,114,10,164,122,10,132,186,10,41,10,10,41,54,42,54,54,32,32,32,10,10,118,168,10,183,136,10,182,247,200,32,223,21,270,246,224,32,279,232],
        [32,244,157,31,114,10,116,170,10,31,10,31,230,169,156,21,10,21,32,32,32,198,270,31,222,272,32,248,32,279,232,32,169,156,31,10,31,230,196,157,21,114,10,116,170,10,21,10],
        [21,32,32,32,10,134,184,10,247,200,32,223,21,270,246,224,32,279,232,32,169,156,21,10,21,230,244,157,31,114,10,116,170,10,31,10,31,32,32,32,198,270,31,222,272,32,248,32],
        [279,232,32,196,157,21,114,10,116,170,10,21,10,21,230,169,156,31,10,31,32,32,32,10,10,10,110,160,10,167,120,10,166,183,136,10,182,247,200,32,223,20,270,246,224,32,279,232],
        [32,121,108,20,10,20,230,244,109,30,162,10,164,122,10,30,10,30,32,32,32,198,270,30,222,272,32,248,32,279,232,32,196,109,20,162,10,164,122,10,20,10,20,230,121,108,30,10],
        [30,32,32,32,10,134,184,10,247,200,32,223,20,270,246,224,32,279,232,32,244,109,30,162,10,164,122,10,30,10,30,230,121,108,20,10,20,32,32,32,198,270,30,222,272,32,248,32],
        [279,232,32,121,108,30,10,30,230,196,109,20,162,10,164,122,10,20,10,20,32,32,32,10,10,118,168,10,183,136,10,182,247,200,32,246,271,224,32,270,279,232,32,278,343,296,54,335],
        [40,382,362,342,336,54,359,312,54,340,109,50,162,10,116,170,10,180,138,10,50,10,10,50,309,137,108,40,10,40,54,50,53,54,294,382,50,334,384,54,314,344,54,359,312,54,276,333],
        [43,54,43,310,292,109,40,162,10,116,170,10,180,138,10,40,10,10,40,54,43,54,54,32,230,280,32,343,296,54,335,40,382,356,312,54,340,109,50,162,10,116,170,10,180,138,10,50],
        [10,10,50,53,54,294,382,50,334,308,360,54,292,109,40,162,10,116,170,10,180,138,10,40,10,10,40,43,54,54,32,32,222,272,32,279,232,32,116,221,20,276,244,202,32,20,32,32],
        [20,230,201,282,32,162,21,244,220,21,32,32,21,32,32,32,198,248,32,271,224,32,270,279,232,32,249,276,162,31,196,268,31,32,32,32,31,230,116,269,30,282,32,398,63,446,73,76],
        [30,32,32,222,272,32,279,232,32,278,343,296,54,335,40,382,356,312,54,340,109,50,162,10,116,170,10,180,138,10,50,10,10,50,52,54,294,382,50,334,308,360,54,292,109,40,162,10],
        [116,170,10,180,138,10,40,10,10,40,42,54,54,32,230,280,32,343,296,54,335,40,382,362,342,336,54,359,312,54,340,109,50,162,10,116,170,10,180,138,10,50,10,10,50,309,137,108],
        [40,10,40,54,50,52,54,294,382,50,334,384,54,314,344,54,359,312,54,228,333,42,54,42,310,292,109,40,162,10,116,170,10,180,138,10,40,10,10,40,54,42,54,54,32,32,32,10],
        [134,184,10,247,200,32,246,271,224,32,270,279,232,32,278,343,296,54,342,359,312,54,332,41,358,383,336,54,382,447,400,76,478,72,464,74,414,434,61,76,76,398,431,62,418,64,462,482],
        [71,76,76,76,54,334,297,54,41,54,54,310,333,40,380,53,361,54,381,53,340,298,54,308,334,40,382,338,54,245,53,202,32,268,53,32,54,54,54,54,54,294,344,54,359,312,54,333],
        [43,381,50,356,292,346,54,314,54,334,43,382,50,54,54,54,310,380,51,360,54,384,337,54,382,345,54,51,54,334,447,400,76,478,72,464,75,414,434,61,76,76,398,431,62,418,65,462],
        [482,71,76,76,76,54,54,54,32,230,280,32,343,296,54,362,380,53,342,359,312,54,335,43,382,356,269,53,244,202,32,226,32,228,282,32,53,32,32,53,54,309,385,53,333,40,54,54],
        [54,53,294,314,332,43,344,54,359,312,54,338,43,381,50,54,310,382,53,334,385,54,308,269,43,244,202,32,226,32,228,282,32,43,32,32,43,54,54,43,54,32,32,222,272,32,279,232],
        [32,201,276,162,21,244,220,21,32,32,32,21,230,116,221,20,282,32,244,202,32,20,32,20,32,32,32,198,248,32,271,224,32,270,279,232,32,116,269,30,276,196,250,32,30,32,32,30],
        [230,249,282,32,312,360,54,53,43,31,32,32,222,272,32,279,232,32,278,343,296,54,362,380,52,342,359,312,54,335,42,382,356,221,52,196,250,32,274,32,276,234,32,52,32,32,52,54],
        [309,385,52,333,40,54,54,54,52,294,314,332,42,344,54,359,312,54,338,42,381,50,54,310,382,52,334,385,54,308,221,42,196,250,32,274,32,276,234,32,42,32,32,42,54,54,42,54],
        [32,230,280,32,343,296,54,342,359,312,54,332,41,358,383,336,54,382,447,400,76,478,73,464,74,414,434,61,76,76,398,431,63,418,64,462,482,71,76,76,76,54,334,297,54,41,54,54],
        [310,333,40,380,52,361,54,381,52,340,298,54,308,334,40,382,338,54,197,52,250,32,220,52,32,54,54,54,54,54,294,344,54,359,312,54,333,42,381,50,356,292,346,54,314,54,334,42],
        [382,50,54,54,54,310,380,51,360,54,384,337,54,382,345,54,51,54,334,447,400,76,478,73,464,75,414,434,61,76,76,398,431,63,418,65,462,482,71,76,76,76,54,54,54,32,32,32],
        [10,10,10]]) p far inside
    revert hh
    decide +kernel
  · have hh := six_obstructions [0,1,2,3,4,5,5,6,6,7] (List.flatten [
        [399,352,65,298,398,297,407,360,65,557,95,406,431,384,65,186,430,185,487,440,87,541,97,559,95,486,511,464,87,312,294,544,97,575,479,97,526,233,311,335,64,510,310,480,87,282,560,95],
        [103,122,138,159,167,61,182,269,31,280,271,31,279,199,223,82,230,254,32,277,573,93,361,396,338,64,292,428,170,61,258,31,156,61,31,64,64,65,95,93,82,222,21,256,32,276,574,93],
        [361,396,338,64,292,428,170,61,225,21,156,21,31,64,64,65,95,93,93,93,61,167,182,199,223,82,230,255,271,119,136,279,134,101,117,161,165,269,31,197,253,32,180,429,61,292,397,64],
        [61,64,61,32,31,165,197,225,253,32,269,31,228,525,82,308,509,84,82,84,82,253,269,277,337,292,397,64,180,429,61,64,61,64,573,133,181,252,229,32,485,82,508,525,82,84,82,31],
        [396,405,61,429,61,64,61,181,252,229,32,485,82,508,525,82,84,82,31,396,405,61,429,61,64,61,361,396,292,428,405,61,63,64,64,65,95,337,292,397,64,180,429,61,64,61,64,573],
        [133,181,229,293,309,354,397,405,428,61,64,63,65,362,397,405,428,61,64,63,65,545,562,93,386,95,441,484,508,84,87,87,97,95,485,84,509,83,87,397,64,429,61,64,485,82,508,83],
        [82,396,405,61,63,61,181,229,293,309,354,397,405,428,60,64,63,65,362,397,405,428,60,64,63,65,545,562,93,386,95,441,484,508,84,87,87,97,95,485,84,509,83,87,397,64,429,61],
        [64,485,82,508,83,82,396,405,61,63,61,361,396,292,428,63,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,181,353,65,405,396,309,64,485,84,509,84,87,61,65,61,64],
        [64,65,95,93,253,32,269,31,32,253,269,31,32,31,224,20,161,165,269,31,197,253,32,180,429,61,292,397,64,61,64,61,32,31,165,197,253,269,225,32,277,337,292,397,64,180,429,61],
        [64,61,64,573,133,100,252,30,181,31,396,405,61,429,61,64,61,30,508,80,524,80,484,228,442,87,466,87,482,87,546,97,561,353,396,292,428,60,64,64,65,95,97,82,87,361,396,292],
        [428,405,61,63,64,64,65,95,337,292,397,64,180,429,61,64,61,64,573,133,181,229,293,309,354,397,405,428,61,64,63,65,362,397,405,428,61,64,63,65,545,562,93,386,95,441,484,508],
        [84,87,87,97,95,485,84,509,83,87,397,64,429,61,64,485,82,508,83,82,396,405,61,63,61,100,252,30,118,268,30,546,93,562,93,162,31,164,181,196,226,32,229,405,428,61,293,396],
        [64,354,65,362,65,95,64,63,32,32,31,31,30,30,361,396,292,428,63,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,181,353,65,405,396,309,64,485,84,509,84,87,61],
        [65,61,64,64,65,95,93,253,32,269,31,32,253,269,31,32,31,160,10,117,165,197,225,253,32,269,31,228,525,82,308,509,84,82,84,82,253,269,161,31,277,337,292,397,64,180,429,61],
        [64,61,64,573,133,102,252,30,181,31,396,405,61,429,61,64,61,30,396,60,428,60,354,65,404,180,362,65,386,65,545,562,95,441,484,508,293,84,64,87,87,97,95,61,65,361,396,292],
        [428,60,64,64,65,95,337,292,397,64,180,429,61,64,61,64,573,133,181,229,293,309,354,397,405,428,60,64,63,65,362,397,405,428,60,64,63,65,545,562,93,386,95,441,484,508,84,87],
        [87,97,95,485,84,509,83,87,397,64,429,61,64,485,82,508,83,82,396,405,61,63,61,102,252,30,116,268,30,546,93,562,93,162,31,164,181,196,226,32,229,396,60,428,60,354,65,404],
        [362,65,95,65,32,32,31,31,30,30,361,396,292,428,60,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,133,161,61,181,353,65,405,102,396,60,61,60,65,61,60,64,64],
        [65,95,93,253,32,269,31,32,253,269,31,32,31,224,20,165,197,253,269,30,32,269,31,278,572,93,362,397,337,64,293,429,133,161,61,181,353,65,405,396,309,64,485,84,509,84,87,61],
        [65,61,60,64,64,65,95,93,253,32,269,31,32,253,269,30,32,31,337,40,102,118,161,165,269,31,197,253,32,180,429,61,292,397,64,61,64,61,32,31,165,197,225,253,32,269,31,228],
        [525,82,308,509,84,82,84,82,253,269,277,573,101,117,181,252,229,32,485,82,508,525,80,84,82,31,396,405,60,429,60,64,61,485,80,509,80,87,397,60,429,60,65,361,396,100,429,60],
        [64,60,65,95,573,101,117,181,229,293,309,135,338,40,354,397,428,60,405,64,63,65,362,397,428,60,405,64,63,65,545,562,93,386,95,441,484,508,80,87,87,97,95,40,485,84,509,83],
        [87,397,64,429,61,64,485,82,508,83,82,396,405,60,63,61,485,80,509,80,87,397,60,429,60,65,361,396,100,429,60,64,60,65,95,32,269,31,278,572,93,362,397,101,428,60,292,354],
        [65,404,309,64,386,65,485,84,509,84,87,65,64,60,65,95,93,253,32,269,31,32,253,269,31,32,31,80,60,268,63,253,484,280,197,225,32,525,83,308,509,84,83,84,32,83,83,93],
        [40,133,226,20,120,524,80,309,508,84,484,442,87,572,279,466,87,482,87,546,97,561,253,101,269,30,32,30,93,97,93,97,87,84,20,80,279,196,254,32,277,573,93,361,396,338,64,292],
        [428,162,61,136,180,354,65,404,165,61,309,64,386,65,485,84,509,84,87,65,61,60,64,64,65,95,93,32,93,279,270,31,277,573,93,361,396,338,64,292,428,162,61,136,180,354,65,404],
        [165,61,272,31,309,64,386,65,485,84,509,84,87,65,61,60,64,64,65,95,93,93,82,253,32,280,268,31,254,32,269,31,278,572,93,362,397,337,64,293,429,161,61,181,353,65,405,385],
        [65,561,95,442,485,309,292,396,64,165,61,271,31,162,61,180,428,61,64,61,64,84,87,97,65,61,64,64,65,95,93,93,61,269,31,280,270,31,184,271,31,279,199,223,82,230,254,32],
        [169,273,31,277,573,93,361,396,338,64,292,428,181,136,161,61,257,354,65,404,309,64,386,65,485,84,509,84,87,65,31,60,61,64,64,65,95,93,31,82,254,32,169,273,31,277,573,93],
        [361,396,338,64,292,428,181,136,161,61,257,223,230,119,133,201,117,221,20,32,20,32,60,20,82,32,31,60,61,64,64,65,95,93,31,93,51,93,40,80,136,158,10,119,133,106,428,60],
        [293,396,64,354,65,404,362,65,572,279,386,65,545,269,166,181,253,30,31,61,31,93,95,93,95,65,64,60,60,222,20,167,182,159,10,199,230,223,20,255,269,30,280,271,30,197,253,32],
        [277,573,93,361,396,338,64,134,292,428,162,61,121,60,105,20,30,64,64,60,65,95,93,32,93,279,270,31,277,573,93,361,396,338,64,134,292,428,162,61,121,60,197,105,20,165,225,20],
        [404,61,60,10,20,64,64,60,65,95,93,93,82,225,20,121,253,32,134,105,161,10,280,268,31,255,32,278,270,31,573,93,361,396,338,64,292,428,60,64,64,65,95,93,93,10,60,20],
        [61,161,10,105,224,20,269,31,134,280,122,270,31,202,252,32,271,31,278,201,231,254,32,573,93,361,396,338,64,292,428,404,121,60,20,60,64,64,65,95,82,32,93,32,20,93,80,10],
        [60,93,84,87,84,82,87,95,64,84,462,313,295,512,87,527,480,87,441,524,231,311,335,64,308,293,461,74,87,74,74,74,82,87,75,478,233,404,461,76,530,87,231,484,442,87,76,87],
        [72,76,72,87,64,74,87,87,438,488,87,541,98,559,95,511,464,87,314,296,510,313,295,527,480,87,404,509,86,232,524,197,229,254,83,436,490,87,86,87,82,82,87,82,86,478,233,489],
        [530,87,311,335,64,308,293,509,84,87,84,84,84,85,72,87,64,84,87,64,84,462,311,335,64,294,479,528,87,575,544,98,234,310,512,87,478,233,282,560,95,103,122,138,159,167,61,182],
        [269,31,280,271,31,279,199,223,72,230,254,32,277,573,93,361,396,338,64,292,428,170,61,258,31,156,61,31,64,64,65,95,93,72,222,21,256,32,276,574,93,361,396,338,64,292,428,170],
        [61,225,21,156,21,31,64,64,65,95,93,93,93,61,167,182,199,223,72,230,255,271,119,136,279,134,101,117,161,165,269,31,197,253,32,180,429,61,292,397,64,61,64,61,32,31,165,197],
        [225,253,32,269,31,228,477,72,308,461,74,72,74,72,253,269,277,337,292,397,64,180,429,61,64,61,64,573,133,181,252,229,32,437,72,460,477,72,74,72,31,396,405,61,429,61,64,61],
        [181,252,229,32,437,72,460,477,72,74,72,31,396,405,61,429,61,64,61,361,396,292,428,405,61,63,64,64,65,95,337,292,397,64,180,429,61,64,61,64,573,133,181,229,293,309,354,397],
        [405,428,61,64,63,65,362,397,405,428,61,64,63,65,545,562,93,386,95,489,436,460,74,87,87,98,95,437,74,461,73,87,397,64,429,61,64,437,72,460,73,72,396,405,61,63,61,181],
        [229,293,309,354,397,405,428,60,64,63,65,362,397,405,428,60,64,63,65,545,562,93,386,95,489,436,460,74,87,87,98,95,437,74,461,73,87,397,64,429,61,64,437,72,460,73,72,396],
        [405,61,63,61,361,396,292,428,63,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,181,353,65,405,396,309,64,437,74,461,74,87,61,65,61,64,64,65,95,93,253,32,269],
        [31,32,253,269,31,32,31,224,20,161,165,269,31,197,253,32,180,429,61,292,397,64,61,64,61,32,31,165,197,253,269,225,32,277,337,292,397,64,180,429,61,64,61,64,573,133,100,252],
        [30,181,31,396,405,61,429,61,64,61,30,460,70,476,70,436,228,490,87,514,87,530,87,546,98,561,353,396,292,428,60,64,64,65,95,98,72,87,361,396,292,428,405,61,63,64,64,65],
        [95,337,292,397,64,180,429,61,64,61,64,573,133,181,229,293,309,354,397,405,428,61,64,63,65,362,397,405,428,61,64,63,65,545,562,93,386,95,489,436,460,74,87,87,98,95,437,74],
        [461,73,87,397,64,429,61,64,437,72,460,73,72,396,405,61,63,61,100,252,30,118,268,30,546,93,562,93,162,31,164,181,196,226,32,229,405,428,61,293,396,64,354,65,362,65,95,64],
        [63,32,32,31,31,30,30,361,396,292,428,63,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,181,353,65,405,396,309,64,437,74,461,74,87,61,65,61,64,64,65,95,93],
        [253,32,269,31,32,253,269,31,32,31,160,10,117,165,197,225,253,32,269,31,228,477,72,308,461,74,72,74,72,253,269,161,31,277,337,292,397,64,180,429,61,64,61,64,573,133,102,252],
        [30,181,31,396,405,61,429,61,64,61,30,396,60,428,60,354,65,404,180,362,65,386,65,545,562,95,489,436,460,293,74,64,87,87,98,95,61,65,361,396,292,428,60,64,64,65,95,337],
        [292,397,64,180,429,61,64,61,64,573,133,181,229,293,309,354,397,405,428,60,64,63,65,362,397,405,428,60,64,63,65,545,562,93,386,95,489,436,460,74,87,87,98,95,437,74,461,73],
        [87,397,64,429,61,64,437,72,460,73,72,396,405,61,63,61,102,252,30,116,268,30,546,93,562,93,162,31,164,181,196,226,32,229,396,60,428,60,354,65,404,362,65,95,65,32,32,31],
        [31,30,30,361,396,292,428,60,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,133,161,61,181,353,65,405,102,396,60,61,60,65,61,60,64,64,65,95,93,253,32,269,31],
        [32,253,269,31,32,31,224,20,165,197,253,269,30,32,269,31,278,572,93,362,397,337,64,293,429,133,161,61,181,353,65,405,396,309,64,437,74,461,74,87,61,65,61,60,64,64,65,95],
        [93,253,32,269,31,32,253,269,30,32,31,337,40,102,118,161,165,269,31,197,253,32,180,429,61,292,397,64,61,64,61,32,31,165,197,225,253,32,269,31,228,477,72,308,461,74,72,74],
        [72,253,269,277,573,101,117,181,252,229,32,437,72,460,477,70,74,72,31,396,405,60,429,60,64,61,437,70,461,70,87,397,60,429,60,65,361,396,100,429,60,64,60,65,95,573,101,117],
        [181,229,293,309,135,338,40,354,397,428,60,405,64,63,65,362,397,428,60,405,64,63,65,545,562,93,386,95,489,436,460,70,87,87,98,95,40,437,74,461,73,87,397,64,429,61,64,437],
        [72,460,73,72,396,405,60,63,61,437,70,461,70,87,397,60,429,60,65,361,396,100,429,60,64,60,65,95,32,269,31,278,572,93,362,397,101,428,60,292,354,65,404,309,64,386,65,437],
        [74,461,74,87,65,64,60,65,95,93,253,32,269,31,32,253,269,31,32,31,70,60,268,63,253,436,280,197,225,32,477,73,308,461,74,73,74,32,73,73,93,40,133,226,20,120,476,70],
        [309,460,74,436,490,87,572,279,514,87,530,87,546,98,561,253,101,269,30,32,30,93,98,93,98,87,74,20,70,279,196,254,32,277,573,93,361,396,338,64,292,428,162,61,136,180,354,65],
        [404,165,61,309,64,386,65,437,74,461,74,87,65,61,60,64,64,65,95,93,32,93,279,270,31,277,573,93,361,396,338,64,292,428,162,61,136,180,354,65,404,165,61,272,31,309,64,386],
        [65,437,74,461,74,87,65,61,60,64,64,65,95,93,93,72,253,32,280,268,31,254,32,269,31,278,572,93,362,397,337,64,293,429,161,61,181,353,65,405,385,65,561,95,490,437,309,292],
        [396,64,165,61,271,31,162,61,180,428,61,64,61,64,74,87,98,65,61,64,64,65,95,93,93,61,269,31,280,270,31,184,271,31,279,199,223,72,230,254,32,169,273,31,277,573,93,361],
        [396,338,64,292,428,181,136,161,61,257,354,65,404,309,64,386,65,437,74,461,74,87,65,31,60,61,64,64,65,95,93,31,72,254,32,169,273,31,277,573,93,361,396,338,64,292,428,181],
        [136,161,61,257,223,230,119,133,201,117,221,20,32,20,32,60,20,72,32,31,60,61,64,64,65,95,93,31,93,51,93,40,70,136,158,10,119,133,106,428,60,293,396,64,354,65,404,362],
        [65,572,279,386,65,545,269,166,181,253,30,31,61,31,93,95,93,95,65,64,60,60,222,20,167,182,159,10,199,230,223,20,255,269,30,280,271,30,197,253,32,277,573,93,361,396,338,64],
        [134,292,428,162,61,121,60,105,20,30,64,64,60,65,95,93,32,93,279,270,31,277,573,93,361,396,338,64,134,292,428,162,61,121,60,197,105,20,165,225,20,404,61,60,10,20,64,64],
        [60,65,95,93,93,72,225,20,121,253,32,134,105,161,10,280,268,31,255,32,278,270,31,573,93,361,396,338,64,292,428,60,64,64,65,95,93,93,10,60,20,61,161,10,105,224,20,269],
        [31,134,280,122,270,31,202,252,32,271,31,278,201,231,254,32,573,93,361,396,338,64,292,428,404,121,60,20,60,64,64,65,95,72,32,93,32,20,93,70,10,60,93,72,87,74,72,98],
        [74,64,74,87,87,61,65,61,382,185,432,65,487,440,87,541,97,559,95,486,511,464,87,312,294,544,97,575,95,479,528,87,234,311,335,138,510,310,478,233,560,95,103,135,119,132,334,40],
        [292,397,64,434,64,354,65,404,309,64,84,65,64,40,222,20,230,223,20,199,120,226,20,133,333,40,292,397,64,354,65,404,362,65,578,95,380,161,169,183,157,10,165,181,434,65,308,509],
        [84,484,530,84,442,87,466,87,476,72,87,87,84,51,51,51,51,51,65,65,64,40,20,72,72,40,157,10,183,119,135,159,10,167,104,162,10,133,333,40,292,397,64,354,65,181,404,362],
        [65,578,95,380,51,65,65,51,64,40,10,51,40,221,20,231,167,199,255,280,269,30,278,197,253,32,135,159,10,223,20,271,30,196,254,32,182,230,277,476,73,485,441,87,578,97,546,97],
        [276,477,73,97,73,87,73,72,51,32,104,40,158,10,270,30,120,40,222,20,271,30,332,40,106,223,20,196,254,32,293,309,121,40,442,70,578,97,466,70,136,160,10,225,20,273,30,73],
        [70,40,40,32,50,32,73,73,268,53,282,135,159,10,223,20,182,230,272,278,165,270,31,105,121,161,10,225,20,134,332,40,293,396,64,353,65,181,380,51,404,362,65,95,65,51,64,40],
        [20,161,10,121,10,258,30,197,225,20,106,196,122,162,10,164,226,20,271,30,181,133,10,229,277,332,40,353,50,380,50,293,396,64,404,362,65,95,65,64,30,20,132,229,20,277,30,353],
        [362,51,53,51,10,10,20,20,30,20,31,53,280,278,105,121,161,10,225,20,134,332,40,293,396,64,353,65,166,181,380,51,404,362,65,95,65,51,51,64,40,20,161,10,165,121,10,197],
        [225,20,133,257,273,30,333,577,361,180,381,51,65,51,95,181,106,229,20,442,72,465,477,72,87,72,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,578,95,380,51,65,65],
        [64,333,577,361,180,381,51,65,51,95,181,106,229,20,442,72,465,477,72,87,72,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,578,95,380,51,65,65,64,257,273,30,333],
        [577,361,180,381,51,65,51,95,181,229,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,485,84,509,84,87,308,397,64,405,64,65,40],
        [106,196,122,292,308,162,10,164,226,20,256,30,274,30,134,180,228,332,40,353,50,380,50,396,64,404,362,65,95,65,20,10,40,10,40,40,20,20,30,442,72,465,70,72,353,361,51,50],
        [51,292,397,64,354,65,404,362,65,578,95,380,50,65,65,64,333,577,361,180,381,51,65,51,95,181,229,274,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396,64],
        [362,65,95,64,65,65,485,84,509,84,87,308,397,64,405,64,65,40,293,309,354,380,50,396,405,64,65,65,380,51,362,396,405,64,65,65,53,485,84,509,84,87,308,397,64,405,64,65],
        [40,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,485,84,509,84,87,308,397,64,405,64,65,40,293,309,354,380,50,396,405,64,65],
        [65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,485,84,509,84,87,308,397,64,405,64,65,40,442,72,465,70,72,353,361,51,50,51,292,397,64,354,65,404,362,65,578,95],
        [380,50,65,65,64,20,10,577,93,256,73,105,121,161,10,225,20,134,332,40,293,396,64,353,65,166,181,380,51,404,362,65,95,65,51,51,64,40,20,161,10,165,121,10,197,225,20,133],
        [333,181,106,229,20,442,72,465,477,72,87,72,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,257,274,53,381,53,65,53,65,64,333,181,229,258,442,476,72,484,508,293,84],
        [308,397,64,405,64,65,40,87,87,73,274,362,380,51,396,292,434,64,354,65,404,309,64,485,84,509,84,87,65,64,65,53,293,309,354,380,50,396,405,64,65,65,380,51,362,396,405,64],
        [65,65,53,485,84,509,84,87,308,397,64,405,64,65,40,442,72,465,70,72,353,361,51,50,51,292,397,64,354,65,404,362,65,257,274,53,381,53,65,53,65,64,20,10,93,72,51,104],
        [40,158,10,120,40,222,20,332,40,106,223,20,293,309,121,40,442,70,578,97,466,70,136,160,10,197,225,20,477,70,97,20,70,40,40,50,53,223,20,72,159,10,51,72,51,72,87,84],
        [87,40,64,84,72,97,64,84,462,313,295,512,87,527,480,87,404,461,76,524,231,484,197,82,442,87,76,87,82,87,76,478,233,441,530,87,231,311,335,308,293,461,74,87,74,74,64,74],
        [72,75,72,87,64,74,87,87,438,488,87,541,98,559,95,511,464,87,314,296,510,313,295,527,480,87,489,232,524,225,82,120,229,311,335,135,308,293,509,84,82,84,84,40,64,84,82,80],
        [87,82,85,478,233,404,509,86,530,87,436,490,87,86,87,86,72,87,64,84,87,64,84,462,311,335,294,479,74,526,575,98,544,98,233,138,310,512,87,480,87,560,95,103,135,119,132,334],
        [40,292,397,64,434,64,354,65,404,309,64,74,65,64,40,222,20,230,223,20,199,120,226,20,133,333,40,292,397,64,354,65,404,362,65,578,95,380,161,169,183,157,10,165,181,434,65,308],
        [461,74,436,482,74,490,87,514,87,524,82,87,87,74,51,51,51,51,51,65,65,64,40,20,82,82,40,157,10,183,119,135,159,10,167,104,162,10,133,333,40,292,397,64,354,65,181,404],
        [362,65,578,95,380,51,65,65,51,64,40,10,51,40,221,20,231,167,199,255,280,269,30,278,197,253,32,135,159,10,223,20,271,30,196,254,32,182,230,277,524,83,437,489,87,578,98,546],
        [98,276,525,83,98,83,87,83,82,51,32,104,40,158,10,270,30,120,40,222,20,271,30,332,40,106,223,20,196,254,32,293,309,121,40,490,80,578,98,514,80,136,160,10,225,20,273,30],
        [83,80,40,40,32,50,32,83,83,268,53,282,135,159,10,223,20,182,230,272,278,165,270,31,105,121,161,10,225,20,134,332,40,293,396,64,353,65,181,380,51,404,362,65,95,65,51,64],
        [40,20,161,10,121,10,258,30,197,225,20,106,196,122,162,10,164,226,20,271,30,181,133,10,229,277,332,40,353,50,380,50,293,396,64,404,362,65,95,65,64,30,20,132,229,20,277,30],
        [353,362,51,53,51,10,10,20,20,30,20,31,53,280,278,105,121,161,10,225,20,134,332,40,293,396,64,353,65,166,181,380,51,404,362,65,95,65,51,51,64,40,20,161,10,165,121,10],
        [197,225,20,133,257,273,30,333,577,361,180,381,51,65,51,95,181,106,229,20,490,82,513,525,82,87,82,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,578,95,380,51,65],
        [65,64,333,577,361,180,381,51,65,51,95,181,106,229,20,490,82,513,525,82,87,82,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,578,95,380,51,65,65,64,257,273,30],
        [333,577,361,180,381,51,65,51,95,181,229,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,437,74,461,74,87,308,397,64,405,64,65],
        [40,106,196,122,292,308,162,10,164,226,20,256,30,274,30,134,180,228,332,40,353,50,380,50,396,64,404,362,65,95,65,20,10,40,10,40,40,20,20,30,490,82,513,80,82,353,361,51],
        [50,51,292,397,64,354,65,404,362,65,578,95,380,50,65,65,64,333,577,361,180,381,51,65,51,95,181,229,274,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396],
        [64,362,65,95,64,65,65,437,74,461,74,87,308,397,64,405,64,65,40,293,309,354,380,50,396,405,64,65,65,380,51,362,396,405,64,65,65,53,437,74,461,74,87,308,397,64,405,64],
        [65,40,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,437,74,461,74,87,308,397,64,405,64,65,40,293,309,354,380,50,396,405,64],
        [65,65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,437,74,461,74,87,308,397,64,405,64,65,40,490,82,513,80,82,353,361,51,50,51,292,397,64,354,65,404,362,65,578],
        [95,380,50,65,65,64,20,10,577,93,256,83,105,121,161,10,225,20,134,332,40,293,396,64,353,65,166,181,380,51,404,362,65,95,65,51,51,64,40,20,161,10,165,121,10,197,225,20],
        [133,333,181,106,229,20,490,82,513,525,82,87,82,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,257,274,53,381,53,65,53,65,64,333,181,229,258,490,524,82,436,460,293],
        [74,308,397,64,405,64,65,40,87,87,83,274,362,380,51,396,292,434,64,354,65,404,309,64,437,74,461,74,87,65,64,65,53,293,309,354,380,50,396,405,64,65,65,380,51,362,396,405],
        [64,65,65,53,437,74,461,74,87,308,397,64,405,64,65,40,490,82,513,80,82,353,361,51,50,51,292,397,64,354,65,404,362,65,257,274,53,381,53,65,53,65,64,20,10,93,82,51],
        [104,40,158,10,120,40,222,20,332,40,106,223,20,293,309,121,40,490,80,578,98,514,80,136,160,10,197,225,20,525,80,98,20,80,40,40,50,53,223,20,82,159,10,51,82,51,74,40],
        [82,87,64,64,74,87,87,51,65,65,358,408,65,557,96,431,384,65,186,430,185,487,440,87,463,76,510,311,543,97,486,464,87,527,480,87,484,397,86,183,354,65,356,410,65,86,65,61],
        [86,478,233,409,183,295,335,292,397,64,65,64,84,64,61,76,72,87,87,84,87,438,510,86,462,311,542,98,512,87,488,87,543,98,527,480,87,409,183,295,335,292,397,64,65,64,74,64],
        [61,86,478,233,436,397,76,183,354,65,356,410,65,76,65,61,76,72,87,74,87,87,61,65,61,382,185,432,65,487,440,87,463,76,510,311,543,97,486,464,87,527,480,87,409,295,335,84],
        [292,397,64,65,64,64,76,478,233,484,397,86,354,65,356,410,65,86,65,86,72,87,87,84,87,438,510,86,462,311,542,98,512,87,488,87,543,98,527,480,87,436,397,76,354,65,356,410],
        [65,76,65,76,478,233,409,295,335,74,292,397,64,65,64,64,86,72,87,74,87,87,51,65,65,64,65,64,350,297,400,65,407,360,65,557,95,406,431,384,65,186,430,185,487,440,87,463],
        [75,510,311,543,97,486,464,87,527,480,87,361,295,335,84,292,349,54,65,54,54,75,478,233,484,349,85,402,65,404,362,65,85,65,85,72,87,87,84,87,438,510,85,462,311,542,98,512],
        [87,488,87,543,98,527,480,87,436,349,75,402,65,404,362,65,75,65,75,478,233,361,295,335,74,292,349,54,65,54,54,85,72,87,74,87,87,61,65,61,382,185,432,65,487,440,87,463],
        [75,510,311,543,97,486,464,87,527,480,87,484,349,85,183,402,65,404,362,65,85,65,51,85,478,233,361,183,295,335,292,349,54,65,54,84,54,51,75,72,87,87,84,87,438,510,85,462],
        [311,542,98,512,87,488,87,543,98,527,480,87,361,183,295,335,292,349,54,65,54,74,54,51,85,478,233,436,349,75,183,402,65,404,362,65,75,65,51,75,72,87,74,87,87,51,65,65],
        [358,408,65,557,96,431,384,65,186,430,185,487,440,87,541,97,559,96,486,511,464,87,312,294,544,97,575,96,479,528,87,234,311,335,138,510,310,478,233,560,96,103,135,119,132,334,40,292],
        [349,54,386,54,402,65,356,309,54,84,65,54,40,222,20,230,223,20,199,120,226,20,133,333,40,292,349,54,402,65,356,410,65,578,96,428,161,169,183,157,10,165,181,386,65,308,509,84],
        [484,530,84,442,87,466,87,476,72,87,87,84,61,61,61,61,61,65,65,54,40,20,72,72,40,157,10,183,119,135,159,10,167,104,162,10,133,333,40,292,349,54,402,65,181,356,410,65],
        [578,96,428,61,65,65,61,54,40,10,61,40,221,20,231,167,199,255,280,269,30,278,197,253,32,135,159,10,223,20,271,30,196,254,32,182,230,277,476,73,485,441,87,578,97,546,97,276],
        [477,73,97,73,87,73,72,61,32,104,40,158,10,270,30,120,40,222,20,271,30,332,40,293,348,54,106,223,20,196,254,32,309,121,40,442,70,578,97,466,70,136,160,10,225,20,273,30],
        [73,70,40,32,60,54,32,73,73,268,63,282,135,159,10,223,20,182,230,272,278,165,270,31,105,121,161,10,225,20,134,332,40,293,348,54,401,65,181,428,61,356,410,65,96,65,61,54],
        [40,20,161,10,121,10,258,30,197,225,20,106,196,122,162,10,164,226,20,271,30,181,133,10,229,277,332,40,293,348,54,401,60,428,60,356,410,65,96,65,54,30,20,132,229,20,277,30],
        [401,410,61,63,61,10,10,20,20,30,20,31,63,280,278,105,121,161,10,225,20,134,332,40,293,348,54,401,65,166,181,428,61,356,410,65,96,65,61,61,54,40,20,161,10,165,121,10],
        [197,225,20,133,257,273,30,333,577,409,180,429,61,65,61,96,181,106,229,20,442,72,465,477,72,87,72,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,578,96,428,61,65],
        [65,54,333,577,409,180,429,61,65,61,96,181,106,229,20,442,72,465,477,72,87,72,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,578,96,428,61,65,65,54,257,273,30],
        [333,577,409,180,429,61,65,61,96,181,229,277,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,96,54,54,402,65,410,65,428,60,65,402,65,356,410,65,428,60,65],
        [65,485,84,509,84,87,308,349,54,357,54,65,40,106,196,122,292,308,162,10,164,226,20,256,30,274,30,134,180,228,332,40,348,54,401,60,428,60,356,410,65,96,65,20,10,40,10,40],
        [40,20,20,30,442,72,465,70,72,401,409,61,60,61,292,349,54,402,65,356,410,65,578,96,428,60,65,65,54,333,577,409,180,429,61,65,61,96,181,229,274,277,293,309,349,385,54,357],
        [292,348,54,332,386,54,401,65,428,61,410,65,96,54,54,402,65,410,65,428,60,65,402,65,356,410,65,428,60,65,65,485,84,509,84,87,308,349,54,357,54,65,40,293,309,349,385,54],
        [357,292,348,54,332,386,54,401,65,428,61,410,65,63,54,54,402,65,410,65,63,402,65,356,410,65,63,65,485,84,509,84,87,308,349,54,357,54,65,40,277,293,309,349,385,54,357,292],
        [348,54,332,386,54,401,65,428,61,410,65,96,54,54,402,65,410,65,428,60,65,402,65,356,410,65,428,60,65,65,485,84,509,84,87,308,349,54,357,54,65,40,293,309,349,385,54,357],
        [292,348,54,332,386,54,401,65,428,61,410,65,96,54,54,402,65,410,65,429,63,65,402,65,356,410,65,429,63,65,65,485,84,509,84,87,308,349,54,357,54,65,40,442,72,465,70,72],
        [401,409,61,60,61,292,349,54,402,65,356,410,65,578,96,428,60,65,65,54,20,10,577,93,256,73,105,121,161,10,225,20,134,332,40,293,348,54,401,65,166,181,428,61,356,410,65,96],
        [65,61,61,54,40,20,161,10,165,121,10,197,225,20,133,333,181,106,229,20,442,72,465,477,72,87,72,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,257,274,63,429,63],
        [65,63,65,54,333,181,229,258,442,476,72,484,508,293,84,308,349,54,357,54,65,40,87,87,73,274,410,428,61,348,292,386,54,402,65,356,309,54,485,84,509,84,87,65,54,65,63,293],
        [309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,63,54,54,402,65,410,65,63,402,65,356,410,65,63,65,485,84,509,84,87,308,349,54,357,54,65,40,442,72,465,70],
        [72,401,409,61,60,61,292,349,54,402,65,356,410,65,257,274,63,429,63,65,63,65,54,20,10,93,72,61,104,40,158,10,120,40,222,20,332,40,293,348,54,106,223,20,309,121,40,442],
        [70,578,97,466,70,136,160,10,197,225,20,477,70,97,20,70,40,60,54,63,223,20,72,159,10,61,72,61,72,87,84,87,40,54,84,72,97,54,84,462,313,295,512,87,527,480,87,356],
        [461,75,524,231,484,197,82,442,87,75,87,82,87,75,478,233,441,530,87,231,311,335,308,293,461,74,87,74,74,54,74,72,76,72,87,54,74,87,87,438,488,87,541,98,559,96,511,464],
        [87,314,296,510,313,295,527,480,87,489,232,524,225,82,120,229,311,335,135,308,293,509,84,82,84,84,40,54,84,82,80,87,82,86,478,233,356,509,85,530,87,436,490,87,85,87,85,72],
        [87,54,84,87,54,84,462,311,335,294,479,74,526,575,98,544,98,233,138,310,512,87,480,87,560,96,103,135,119,132,334,40,292,349,54,386,54,402,65,356,309,54,74,65,54,40,222,20],
        [230,223,20,199,120,226,20,133,333,40,292,349,54,402,65,356,410,65,578,96,428,161,169,183,157,10,165,181,386,65,308,461,74,436,482,74,490,87,514,87,524,82,87,87,74,61,61,61],
        [61,61,65,65,54,40,20,82,82,40,157,10,183,119,135,159,10,167,104,162,10,133,333,40,292,349,54,402,65,181,356,410,65,578,96,428,61,65,65,61,54,40,10,61,40,221,20,231],
        [167,199,255,280,269,30,278,197,253,32,135,159,10,223,20,271,30,196,254,32,182,230,277,524,83,437,489,87,578,98,546,98,276,525,83,98,83,87,83,82,61,32,104,40,158,10,270,30],
        [120,40,222,20,271,30,332,40,293,348,54,106,223,20,196,254,32,309,121,40,490,80,578,98,514,80,136,160,10,225,20,273,30,83,80,40,32,60,54,32,83,83,268,63,282,135,159,10],
        [223,20,182,230,272,278,165,270,31,105,121,161,10,225,20,134,332,40,293,348,54,401,65,181,428,61,356,410,65,96,65,61,54,40,20,161,10,121,10,258,30,197,225,20,106,196,122,162],
        [10,164,226,20,271,30,181,133,10,229,277,332,40,293,348,54,401,60,428,60,356,410,65,96,65,54,30,20,132,229,20,277,30,401,410,61,63,61,10,10,20,20,30,20,31,63,280,278],
        [105,121,161,10,225,20,134,332,40,293,348,54,401,65,166,181,428,61,356,410,65,96,65,61,61,54,40,20,161,10,165,121,10,197,225,20,133,257,273,30,333,577,409,180,429,61,65,61],
        [96,181,106,229,20,490,82,513,525,82,87,82,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,578,96,428,61,65,65,54,333,577,409,180,429,61,65,61,96,181,106,229,20],
        [490,82,513,525,82,87,82,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,578,96,428,61,65,65,54,257,273,30,333,577,409,180,429,61,65,61,96,181,229,277,293,309,349],
        [385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,96,54,54,402,65,410,65,428,60,65,402,65,356,410,65,428,60,65,65,437,74,461,74,87,308,349,54,357,54,65,40,106,196],
        [122,292,308,162,10,164,226,20,256,30,274,30,134,180,228,332,40,348,54,401,60,428,60,356,410,65,96,65,20,10,40,10,40,40,20,20,30,490,82,513,80,82,401,409,61,60,61,292],
        [349,54,402,65,356,410,65,578,96,428,60,65,65,54,333,577,409,180,429,61,65,61,96,181,229,274,277,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,96,54,54],
        [402,65,410,65,428,60,65,402,65,356,410,65,428,60,65,65,437,74,461,74,87,308,349,54,357,54,65,40,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,63,54],
        [54,402,65,410,65,63,402,65,356,410,65,63,65,437,74,461,74,87,308,349,54,357,54,65,40,277,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,96,54,54,402],
        [65,410,65,428,60,65,402,65,356,410,65,428,60,65,65,437,74,461,74,87,308,349,54,357,54,65,40,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,96,54,54],
        [402,65,410,65,429,63,65,402,65,356,410,65,429,63,65,65,437,74,461,74,87,308,349,54,357,54,65,40,490,82,513,80,82,401,409,61,60,61,292,349,54,402,65,356,410,65,578,96],
        [428,60,65,65,54,20,10,577,93,256,83,105,121,161,10,225,20,134,332,40,293,348,54,401,65,166,181,428,61,356,410,65,96,65,61,61,54,40,20,161,10,165,121,10,197,225,20,133],
        [333,181,106,229,20,490,82,513,525,82,87,82,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,257,274,63,429,63,65,63,65,54,333,181,229,258,490,524,82,436,460,293,74],
        [308,349,54,357,54,65,40,87,87,83,274,410,428,61,348,292,386,54,402,65,356,309,54,437,74,461,74,87,65,54,65,63,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61],
        [410,65,63,54,54,402,65,410,65,63,402,65,356,410,65,63,65,437,74,461,74,87,308,349,54,357,54,65,40,490,82,513,80,82,401,409,61,60,61,292,349,54,402,65,356,410,65,257],
        [274,63,429,63,65,63,65,54,20,10,93,82,61,104,40,158,10,120,40,222,20,332,40,293,348,54,106,223,20,309,121,40,490,80,578,98,514,80,136,160,10,197,225,20,525,80,98,20],
        [80,40,60,54,63,223,20,82,159,10,61,82,61,74,40,82,87,54,54,74,87,87,61,65,61,382,185,432,65,487,440,87,541,97,559,96,486,511,464,87,312,294,544,97,575,479,97,526],
        [233,311,335,54,510,310,480,87,282,560,96,103,122,138,159,167,51,182,269,31,280,271,31,279,199,223,82,230,254,32,277,573,93,409,348,338,54,292,380,170,51,258,31,156,51,31,54,54],
        [65,96,93,82,222,21,256,32,276,574,93,409,348,338,54,292,380,170,51,225,21,156,21,31,54,54,65,96,93,93,93,51,167,182,199,223,82,230,255,271,119,136,279,134,101,117,161,165],
        [269,31,197,253,32,180,381,51,292,349,54,51,54,51,32,31,165,197,225,253,32,269,31,228,525,82,308,509,84,82,84,82,253,269,277,337,292,349,54,180,381,51,54,51,54,573,133,181],
        [252,229,32,485,82,508,525,82,84,82,31,348,357,51,381,51,54,51,181,252,229,32,485,82,508,525,82,84,82,31,348,357,51,381,51,54,51,409,348,292,380,357,51,53,54,54,65,96],
        [337,292,349,54,180,381,51,54,51,54,573,133,181,229,293,309,349,357,380,51,54,53,381,51,65,485,84,509,83,87,349,54,381,51,54,485,82,508,83,82,348,357,51,53,51,181,229,293],
        [309,349,357,380,50,54,53,381,51,65,485,84,509,83,87,349,54,381,51,54,485,82,508,83,82,348,357,51,53,51,409,348,292,380,53,54,54,65,96,32,269,31,278,572,93,410,349,337],
        [54,293,381,181,401,65,357,348,309,54,485,84,509,84,87,51,65,51,54,54,65,96,93,253,32,269,31,32,253,269,31,32,31,224,20,161,165,269,31,197,253,32,180,381,51,292,349,54],
        [51,54,51,32,31,165,197,253,269,225,32,277,337,292,349,54,180,381,51,54,51,54,573,133,100,252,30,181,31,348,357,51,381,51,54,51,30,508,80,524,80,484,228,442,87,466,87,482],
        [87,546,97,561,401,348,292,380,50,54,54,65,96,97,82,87,409,348,292,380,357,51,53,54,54,65,96,337,292,349,54,180,381,51,54,51,54,573,133,181,229,293,309,349,357,380,51,54],
        [53,381,51,65,485,84,509,83,87,349,54,381,51,54,485,82,508,83,82,348,357,51,53,51,100,252,30,118,268,30,546,93,562,93,162,31,164,181,196,226,32,229,357,380,51,293,348,54],
        [402,65,410,65,96,54,53,32,32,31,31,30,30,409,348,292,380,53,54,54,65,96,32,269,31,278,572,93,410,349,337,54,293,381,181,401,65,357,348,309,54,485,84,509,84,87,51,65],
        [51,54,54,65,96,93,253,32,269,31,32,253,269,31,32,31,160,10,117,165,197,225,253,32,269,31,228,525,82,308,509,84,82,84,82,253,269,161,31,277,337,292,349,54,180,381,51,54],
        [51,54,573,133,102,252,30,181,31,348,357,51,381,51,54,51,30,348,50,380,50,402,65,356,180,410,65,434,65,545,562,96,441,484,508,293,84,54,87,87,97,96,51,65,409,348,292,380],
        [50,54,54,65,96,337,292,349,54,180,381,51,54,51,54,573,133,181,229,293,309,349,357,380,50,54,53,381,51,65,485,84,509,83,87,349,54,381,51,54,485,82,508,83,82,348,357,51],
        [53,51,102,252,30,116,268,30,546,93,562,93,162,31,164,181,196,226,32,229,348,50,380,50,402,65,356,410,65,96,65,32,32,31,31,30,30,409,348,292,380,50,54,54,65,96,32,269],
        [31,278,572,93,410,349,337,54,293,381,133,161,51,181,401,65,357,102,348,50,51,50,65,51,50,54,54,65,96,93,253,32,269,31,32,253,269,31,32,31,224,20,165,197,253,269,30,32],
        [269,31,278,572,93,410,349,337,54,293,381,133,161,51,181,401,65,357,348,309,54,485,84,509,84,87,51,65,51,50,54,54,65,96,93,253,32,269,31,32,253,269,30,32,31,337,40,102],
        [118,161,165,269,31,197,253,32,180,381,51,292,349,54,51,54,51,32,31,165,197,225,253,32,269,31,228,525,82,308,509,84,82,84,82,253,269,277,573,101,117,181,252,229,32,485,82,508],
        [525,80,84,82,31,348,357,50,381,50,54,51,485,80,509,80,87,349,50,381,50,65,409,348,100,381,50,54,50,65,96,573,101,117,181,229,293,309,135,338,40,349,380,50,357,54,53,381],
        [51,65,40,485,84,509,83,87,349,54,381,51,54,485,82,508,83,82,348,357,50,53,51,485,80,509,80,87,349,50,381,50,65,409,348,100,381,50,54,50,65,96,32,269,31,278,572,93],
        [410,349,101,380,50,292,402,65,356,309,54,434,65,485,84,509,84,87,65,54,50,65,96,93,253,32,269,31,32,253,269,31,32,31,80,50,268,53,253,484,280,197,225,32,525,83,308,509],
        [84,83,84,32,83,83,93,40,133,226,20,120,524,80,309,508,84,484,442,87,572,279,466,87,482,87,546,97,561,253,101,269,30,32,30,93,97,93,97,87,84,20,80,279,196,254,32,277],
        [573,93,409,348,338,54,292,380,162,51,136,180,402,65,356,165,51,309,54,434,65,485,84,509,84,87,65,51,50,54,54,65,96,93,32,93,279,270,31,277,573,93,409,348,338,54,292,380],
        [162,51,136,180,402,65,356,165,51,272,31,309,54,434,65,485,84,509,84,87,65,51,50,54,54,65,96,93,93,82,253,32,280,268,31,254,32,269,31,278,572,93,410,349,337,54,293,381],
        [161,51,181,401,65,357,433,65,561,96,442,485,309,292,348,54,165,51,271,31,162,51,180,380,51,54,51,54,84,87,97,65,51,54,54,65,96,93,93,51,269,31,280,270,31,184,271,31],
        [279,199,223,82,230,254,32,169,273,31,277,573,93,409,348,338,54,292,380,181,136,161,51,257,402,65,356,309,54,434,65,485,84,509,84,87,65,31,50,51,54,54,65,96,93,31,82,254],
        [32,169,273,31,277,573,93,409,348,338,54,292,380,181,136,161,51,257,223,230,119,133,201,117,221,20,32,20,32,50,20,82,32,31,50,51,54,54,65,96,93,31,93,61,93,40,80,136],
        [158,10,119,133,106,380,50,293,348,54,402,65,356,410,65,572,279,434,65,545,269,166,181,253,30,31,51,31,93,96,93,96,65,54,50,50,222,20,167,182,159,10,199,230,223,20,255,269],
        [30,280,271,30,197,253,32,277,573,93,409,348,338,54,134,292,380,162,51,121,50,105,20,30,54,54,50,65,96,93,32,93,279,270,31,277,573,93,409,348,338,54,134,292,380,162,51,121],
        [50,197,105,20,165,225,20,356,51,50,10,20,54,54,50,65,96,93,93,82,225,20,121,253,32,134,105,161,10,280,268,31,255,32,278,270,31,573,93,409,348,338,54,292,380,50,54,54],
        [65,96,93,93,10,50,20,51,161,10,105,224,20,269,31,134,280,122,270,31,202,252,32,271,31,278,201,231,254,32,573,93,409,348,338,54,292,380,356,121,50,20,50,54,54,65,96,82],
        [32,93,32,20,93,80,10,50,93,84,87,84,82,87,96,54,84,462,313,295,512,87,527,480,87,441,524,231,311,335,54,308,293,461,74,87,74,74,74,82,87,76,478,233,356,461,75,530],
        [87,231,484,442,87,75,87,72,75,72,87,54,74,87,87,438,488,87,541,98,559,96,511,464,87,314,296,510,313,295,527,480,87,356,509,85,232,524,197,229,254,83,436,490,87,85,87,82],
        [82,87,82,85,478,233,489,530,87,311,335,54,308,293,509,84,87,84,84,84,86,72,87,54,84,87,54,84,462,311,335,54,294,479,528,87,575,544,98,234,310,512,87,478,233,282,560,96],
        [103,122,138,159,167,51,182,269,31,280,271,31,279,199,223,72,230,254,32,277,573,93,409,348,338,54,292,380,170,51,258,31,156,51,31,54,54,65,96,93,72,222,21,256,32,276,574,93],
        [409,348,338,54,292,380,170,51,225,21,156,21,31,54,54,65,96,93,93,93,51,167,182,199,223,72,230,255,271,119,136,279,134,101,117,161,165,269,31,197,253,32,180,381,51,292,349,54],
        [51,54,51,32,31,165,197,225,253,32,269,31,228,477,72,308,461,74,72,74,72,253,269,277,337,292,349,54,180,381,51,54,51,54,573,133,181,252,229,32,437,72,460,477,72,74,72,31],
        [348,357,51,381,51,54,51,181,252,229,32,437,72,460,477,72,74,72,31,348,357,51,381,51,54,51,409,348,292,380,357,51,53,54,54,65,96,337,292,349,54,180,381,51,54,51,54,573],
        [133,181,229,293,309,349,357,380,51,54,53,381,51,65,437,74,461,73,87,349,54,381,51,54,437,72,460,73,72,348,357,51,53,51,181,229,293,309,349,357,380,50,54,53,381,51,65,437],
        [74,461,73,87,349,54,381,51,54,437,72,460,73,72,348,357,51,53,51,409,348,292,380,53,54,54,65,96,32,269,31,278,572,93,410,349,337,54,293,381,181,401,65,357,348,309,54,437],
        [74,461,74,87,51,65,51,54,54,65,96,93,253,32,269,31,32,253,269,31,32,31,224,20,161,165,269,31,197,253,32,180,381,51,292,349,54,51,54,51,32,31,165,197,253,269,225,32],
        [277,337,292,349,54,180,381,51,54,51,54,573,133,100,252,30,181,31,348,357,51,381,51,54,51,30,460,70,476,70,436,228,490,87,514,87,530,87,546,98,561,401,348,292,380,50,54,54],
        [65,96,98,72,87,409,348,292,380,357,51,53,54,54,65,96,337,292,349,54,180,381,51,54,51,54,573,133,181,229,293,309,349,357,380,51,54,53,381,51,65,437,74,461,73,87,349,54],
        [381,51,54,437,72,460,73,72,348,357,51,53,51,100,252,30,118,268,30,546,93,562,93,162,31,164,181,196,226,32,229,357,380,51,293,348,54,402,65,410,65,96,54,53,32,32,31,31],
        [30,30,409,348,292,380,53,54,54,65,96,32,269,31,278,572,93,410,349,337,54,293,381,181,401,65,357,348,309,54,437,74,461,74,87,51,65,51,54,54,65,96,93,253,32,269,31,32],
        [253,269,31,32,31,160,10,117,165,197,225,253,32,269,31,228,477,72,308,461,74,72,74,72,253,269,161,31,277,337,292,349,54,180,381,51,54,51,54,573,133,102,252,30,181,31,348,357],
        [51,381,51,54,51,30,348,50,380,50,402,65,356,180,410,65,434,65,545,562,96,489,436,460,293,74,54,87,87,98,96,51,65,409,348,292,380,50,54,54,65,96,337,292,349,54,180,381],
        [51,54,51,54,573,133,181,229,293,309,349,357,380,50,54,53,381,51,65,437,74,461,73,87,349,54,381,51,54,437,72,460,73,72,348,357,51,53,51,102,252,30,116,268,30,546,93,562],
        [93,162,31,164,181,196,226,32,229,348,50,380,50,402,65,356,410,65,96,65,32,32,31,31,30,30,409,348,292,380,50,54,54,65,96,32,269,31,278,572,93,410,349,337,54,293,381,133],
        [161,51,181,401,65,357,102,348,50,51,50,65,51,50,54,54,65,96,93,253,32,269,31,32,253,269,31,32,31,224,20,165,197,253,269,30,32,269,31,278,572,93,410,349,337,54,293,381],
        [133,161,51,181,401,65,357,348,309,54,437,74,461,74,87,51,65,51,50,54,54,65,96,93,253,32,269,31,32,253,269,30,32,31,337,40,102,118,161,165,269,31,197,253,32,180,381,51],
        [292,349,54,51,54,51,32,31,165,197,225,253,32,269,31,228,477,72,308,461,74,72,74,72,253,269,277,573,101,117,181,252,229,32,437,72,460,477,70,74,72,31,348,357,50,381,50,54],
        [51,437,70,461,70,87,349,50,381,50,65,409,348,100,381,50,54,50,65,96,573,101,117,181,229,293,309,135,338,40,349,380,50,357,54,53,381,51,65,40,437,74,461,73,87,349,54,381],
        [51,54,437,72,460,73,72,348,357,50,53,51,437,70,461,70,87,349,50,381,50,65,409,348,100,381,50,54,50,65,96,32,269,31,278,572,93,410,349,101,380,50,292,402,65,356,309,54],
        [434,65,437,74,461,74,87,65,54,50,65,96,93,253,32,269,31,32,253,269,31,32,31,70,50,268,53,253,436,280,197,225,32,477,73,308,461,74,73,74,32,73,73,93,40,133,226,20],
        [120,476,70,309,460,74,436,490,87,572,279,514,87,530,87,546,98,561,253,101,269,30,32,30,93,98,93,98,87,74,20,70,279,196,254,32,277,573,93,409,348,338,54,292,380,162,51,136],
        [180,402,65,356,165,51,309,54,434,65,437,74,461,74,87,65,51,50,54,54,65,96,93,32,93,279,270,31,277,573,93,409,348,338,54,292,380,162,51,136,180,402,65,356,165,51,272,31],
        [309,54,434,65,437,74,461,74,87,65,51,50,54,54,65,96,93,93,72,253,32,280,268,31,254,32,269,31,278,572,93,410,349,337,54,293,381,161,51,181,401,65,357,433,65,561,96,490],
        [437,309,292,348,54,165,51,271,31,162,51,180,380,51,54,51,54,74,87,98,65,51,54,54,65,96,93,93,51,269,31,280,270,31,184,271,31,279,199,223,72,230,254,32,169,273,31,277],
        [573,93,409,348,338,54,292,380,181,136,161,51,257,402,65,356,309,54,434,65,437,74,461,74,87,65,31,50,51,54,54,65,96,93,31,72,254,32,169,273,31,277,573,93,409,348,338,54],
        [292,380,181,136,161,51,257,223,230,119,133,201,117,221,20,32,20,32,50,20,72,32,31,50,51,54,54,65,96,93,31,93,61,93,40,70,136,158,10,119,133,106,380,50,293,348,54,402],
        [65,356,410,65,572,279,434,65,545,269,166,181,253,30,31,51,31,93,96,93,96,65,54,50,50,222,20,167,182,159,10,199,230,223,20,255,269,30,280,271,30,197,253,32,277,573,93,409],
        [348,338,54,134,292,380,162,51,121,50,105,20,30,54,54,50,65,96,93,32,93,279,270,31,277,573,93,409,348,338,54,134,292,380,162,51,121,50,197,105,20,165,225,20,356,51,50,10],
        [20,54,54,50,65,96,93,93,72,225,20,121,253,32,134,105,161,10,280,268,31,255,32,278,270,31,573,93,409,348,338,54,292,380,50,54,54,65,96,93,93,10,50,20,51,161,10,105],
        [224,20,269,31,134,280,122,270,31,202,252,32,271,31,278,201,231,254,32,573,93,409,348,338,54,292,380,356,121,50,20,50,54,54,65,96,72,32,93,32,20,93,70,10,50,93,72,87],
        [74,72,98,74,54,74,87,87,51,65,65,54,65]]) p far inside
    revert hh
    decide +kernel
  · have hh := six_obstructions [0,1,2,3,3,4,4,5,6,7] (List.flatten [
        [303,256,43,202,302,201,319,272,43,170,318,169,327,280,43,573,93,326,391,344,65,445,75,390,407,360,65,509,85,380,54,406,431,384,65,138,430,137,103,119,60,222,20,134,101,300,40,122],
        [168,257,43,317,100,301,40,183,41,166,274,43,324,282,43,545,558,95,578,93,541,486,562,95,93,98,93,93,43,41,40,43,41,40,40,60,118,158,10,134,106,117,316,40,200,301,105,132],
        [429,60,388,346,65,558,95,576,93,542,95,404,362,65,545,95,559,95,93,65,65,60,40,43,42,40,40,60,40,60,65,60,382,137,433,65,325,389,345,65,447,75,405,361,65,457,489,511],
        [85,324,381,54,455,487,541,95,575,93,557,95,577,93,388,346,65,317,54,199,300,54,43,42,65,85,75,54,85,75,65,65,54,50,65,65,358,408,65,509,86,431,384,65,138,430,137,103],
        [119,134,159,183,41,166,186,102,156,10,477,71,447,75,165,316,41,200,301,199,257,43,273,43,325,229,42,223,62,281,43,234,198,524,82,574,93,455,479,71,75,558,97,542,486,527,82,512],
        [86,577,93,559,478,450,71,458,71,73,97,98,98,93,42,62,43,42,43,42,41,10,51,41,183,166,223,230,42,62,231,198,455,479,448,75,180,478,71,345,388,356,410,65,428,116,101,60],
        [132,225,62,229,386,65,450,75,453,75,485,86,511,86,525,86,557,97,542,98,577,93,559,97,543,98,93,62,60,60,65,65,65,75,71,75,556,97,574,93,479,446,76,487,527,86,512,86],
        [543,560,449,577,97,457,477,162,71,180,447,75,71,71,75,97,458,182,476,71,557,97,575,93,485,541,98,578,97,456,559,97,281,300,226,42,196,316,162,41,101,117,164,258,43,274,43,324],
        [181,41,71,43,41,40,40,42,42,43,93,97,98,71,73,576,93,484,542,98,258,93,281,300,226,42,196,316,162,41,101,117,164,274,43,324,181,41,229,42,477,71,561,450,97,458,71,73],
        [93,43,41,40,40,42,42,43,93,98,559,97,93,541,98,576,93,558,97,282,301,225,42,197,317,161,41,165,257,43,545,527,512,86,489,229,525,82,559,450,97,542,98,97,98,82,98,98],
        [93,41,42,42,43,93,448,75,559,97,543,488,512,86,525,82,485,527,86,576,93,542,98,258,93,281,300,226,42,196,316,162,41,101,117,164,274,43,324,181,41,229,42,561,97,93,43,41],
        [40,40,42,42,43,93,98,98,93,42,526,82,200,224,62,455,479,448,75,180,478,71,345,388,356,410,65,199,62,232,42,62,65,65,75,71,75,556,97,574,93,479,446,76,487,512,86,529],
        [82,233,199,410,118,133,428,60,388,346,65,356,386,65,225,62,409,65,197,62,485,86,513,86,82,65,65,60,60,62,42,82,543,98,559,97,93,448,75,559,97,543,486,512,86,529,82,233],
        [576,93,542,98,258,93,281,300,197,316,162,41,101,117,164,274,43,324,181,41,561,97,93,43,41,40,40,43,42,43,93,82,98,93,32,41,478,71,448,75,168,479,71,455,75,558,97,576],
        [93,559,97,543,488,512,86,487,527,86,484,542,98,258,93,281,300,199,316,101,117,221,42,274,43,324,229,42,223,62,232,196,225,42,561,97,93,42,82,43,40,40,43,42,43,93,98,98],
        [98,93,31,60,60,118,158,10,136,183,166,161,10,105,135,104,162,10,117,316,40,200,301,116,317,40,231,42,224,62,526,82,198,258,43,274,43,324,282,43,545,561,575,93,489,528,82,511],
        [86,233,196,300,42,43,42,82,98,93,93,43,42,40,43,42,40,10,60,10,41,478,71,448,75,479,71,455,75,558,97,576,93,559,97,543,488,512,86,487,527,86,484,542,98,258,93,281],
        [300,116,317,40,43,40,43,93,98,98,98,93,50,40,60,65,60,382,137,432,65,103,119,134,159,182,41,51,183,166,223,231,42,198,234,118,220,20,525,82,511,86,197,300,42,160,41,165],
        [316,41,258,43,274,43,324,282,43,545,561,575,93,301,222,42,233,42,488,82,529,82,544,98,556,452,476,71,97,97,93,43,93,93,43,41,42,20,62,42,231,198,455,479,75,448,75,487],
        [527,512,86,228,526,82,409,388,346,65,482,75,356,380,100,117,50,132,161,51,181,434,65,450,75,453,75,485,86,514,86,541,98,558,97,577,93,543,98,559,97,93,51,50,50,65,65,65],
        [86,82,86,540,98,574,93,527,510,85,559,544,513,577,98,489,525,226,82,228,196,511,86,82,82,82,86,98,490,230,524,82,541,98,575,93,453,557,97,578,98,488,543,98,281,300,226,42],
        [196,316,162,41,101,117,164,258,43,274,43,324,181,41,229,42,82,43,41,40,40,42,42,43,93,98,97,82,83,576,93,452,558,97,274,93,281,300,226,42,196,316,162,41,101,117,164,258],
        [43,324,181,41,229,42,525,82,545,514,98,490,82,83,93,43,41,40,40,42,42,43,93,97,543,98,93,512,86,543,98,559,576,93,452,558,97,274,93,281,300,226,42,196,316,162,41,101],
        [117,164,258,43,324,181,41,229,42,545,98,93,43,41,40,40,42,42,43,93,97,93,556,97,574,93,479,448,75,458,182,476,71,346,102,133,380,50,388,356,410,65,434,65,485,86,511,86],
        [529,345,65,450,75,457,75,559,97,543,487,524,82,86,98,93,86,65,65,50,50,75,71,73,559,97,543,488,512,86,525,82,485,527,228,409,388,346,65,356,380,100,117,50,132,161,51,181],
        [434,65,447,75,514,86,576,93,541,98,281,300,226,42,196,82,42,43,93,51,50,50,65,65,65,86,82,86,98,98,93,42,526,82,512,86,200,527,82,487,86,542,98,576,93,543,98,559],
        [456,448,75,477,71,453,479,75,558,97,274,93,281,300,258,43,316,162,41,101,117,164,324,181,41,545,98,93,43,41,40,40,43,43,93,97,97,93,32,41,478,71,168,160,51,223,231,42],
        [198,234,118,220,20,525,82,511,86,197,300,42,257,43,317,167,273,43,325,281,43,346,102,133,380,50,388,356,410,65,489,86,544,98,557,452,450,75,97,97,93,65,65,50,50,51,43,41],
        [43,42,20,62,42,231,198,455,448,75,481,71,185,167,346,102,133,380,50,388,356,410,65,434,65,485,86,511,86,529,161,51,345,65,165,51,450,75,453,75,71,86,65,65,50,50,51,41],
        [71,558,97,576,93,559,97,543,488,512,86,525,82,485,527,228,409,388,346,65,167,51,184,41,51,65,86,82,86,98,98,93,42,526,82,512,86,200,527,82,487,86,542,98,576,93,458,479],
        [71,557,97,545,98,559,453,448,75,185,481,71,281,300,258,43,316,165,101,117,274,43,324,578,93,449,162,71,345,132,381,50,65,50,75,97,43,40,40,41,43,43,93,71,97,93,97,32],
        [31,50,222,20,102,136,159,182,41,51,183,166,231,198,225,20,121,135,120,226,20,101,300,40,160,41,165,316,41,258,43,274,43,324,282,43,545,561,575,93,197,301,133,40,229,42,20,43],
        [42,93,93,43,41,40,20,50,20,42,526,82,512,86,527,82,487,86,542,98,576,93,543,98,559,456,448,75,477,71,453,479,75,558,97,274,93,281,300,135,40,225,20,120,50,40,43,93],
        [97,97,93,41,478,71,168,160,51,231,198,225,20,121,135,120,226,20,101,300,40,257,43,317,100,301,40,166,274,43,324,282,43,545,561,575,93,457,480,71,447,75,185,164,161,41,316,41],
        [43,41,71,97,93,93,43,41,40,43,40,20,50,20,42,526,82,512,86,527,82,487,86,542,98,576,93,458,479,71,557,97,545,98,559,453,448,75,185,481,71,281,300,135,40,225,20,120],
        [50,40,43,93,71,97,93,97,31,60,40,118,50,40,50,65,65,65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,103,119,134,159,182,41,61,183,166,223,231,42,198],
        [234,118,220,20,525,82,511,85,197,300,42,160,41,165,316,41,258,43,274,43,324,282,43,545,561,575,93,301,222,42,233,42,488,82,529,82,544,98,556,452,476,71,97,97,93,43,93,93],
        [43,41,42,20,52,42,231,198,455,479,76,448,76,487,527,512,85,228,526,82,361,340,394,65,482,76,404,428,100,117,60,132,161,61,181,386,65,450,76,453,76,485,85,514,85,541,98,558],
        [97,577,93,543,98,559,97,93,61,60,60,65,65,65,85,82,85,540,98,574,93,527,510,86,559,544,513,577,98,489,525,226,82,228,196,511,85,82,82,82,85,98,490,230,524,82,541,98],
        [575,93,453,557,97,578,98,488,543,98,281,300,226,42,196,316,162,41,101,117,164,258,43,274,43,324,181,41,229,42,82,43,41,40,40,42,42,43,93,98,97,82,83,576,93,452,558,97],
        [274,93,281,300,226,42,196,316,162,41,101,117,164,258,43,324,181,41,229,42,525,82,545,514,98,490,82,83,93,43,41,40,40,42,42,43,93,97,543,98,93,512,85,543,98,559,576,93],
        [452,558,97,274,93,281,300,226,42,196,316,162,41,101,117,164,258,43,324,181,41,229,42,545,98,93,43,41,40,40,42,42,43,93,97,93,556,97,574,93,479,448,76,458,182,476,71,394],
        [102,133,428,60,340,404,362,65,386,65,485,85,511,85,529,393,65,450,76,457,76,559,97,543,487,524,82,85,98,93,85,65,65,60,60,76,71,73,559,97,543,488,512,85,525,82,485,527],
        [228,361,340,394,65,404,428,100,117,60,132,161,61,181,386,65,447,76,514,85,576,93,541,98,281,300,226,42,196,82,42,43,93,61,60,60,65,65,65,85,82,85,98,98,93,42,526,82],
        [512,85,200,527,82,487,85,542,98,576,93,543,98,559,456,448,76,477,71,453,479,76,558,97,274,93,281,300,258,43,316,162,41,101,117,164,324,181,41,545,98,93,43,41,40,40,43,43],
        [93,97,97,93,32,41,478,71,168,160,61,223,231,42,198,234,118,220,20,525,82,511,85,197,300,42,257,43,317,167,273,43,325,281,43,394,102,133,428,60,340,404,362,65,489,85,544,98],
        [557,452,450,76,97,97,93,65,65,60,60,61,43,41,43,42,20,52,42,231,198,455,448,76,481,71,185,167,394,102,133,428,60,340,404,362,65,386,65,485,85,511,85,529,161,61,393,65],
        [165,61,450,76,453,76,71,85,65,65,60,60,61,41,71,558,97,576,93,559,97,543,488,512,85,525,82,485,527,228,361,340,394,65,167,61,184,41,61,65,85,82,85,98,98,93,42,526],
        [82,512,85,200,527,82,487,85,542,98,576,93,458,479,71,557,97,545,98,559,453,448,76,185,481,71,281,300,258,43,316,165,101,117,274,43,324,578,93,449,162,71,393,132,429,60,65,60],
        [76,97,43,40,40,41,43,43,93,71,97,93,97,32,31,60,222,20,102,136,159,182,41,61,183,166,231,198,225,20,121,135,120,226,20,101,300,40,160,41,165,316,41,258,43,274,43,324],
        [282,43,545,561,575,93,197,301,133,40,229,42,20,43,42,93,93,43,41,40,20,60,20,42,526,82,512,85,527,82,487,85,542,98,576,93,543,98,559,456,448,76,477,71,453,479,76,558],
        [97,274,93,281,300,135,40,225,20,120,60,40,43,93,97,97,93,41,478,71,168,160,61,231,198,225,20,121,135,120,226,20,101,300,40,257,43,317,100,301,40,166,274,43,324,282,43,545],
        [561,575,93,457,480,71,447,76,185,164,161,41,316,41,43,41,71,97,93,93,43,41,40,43,40,20,60,20,42,526,82,512,85,527,82,487,85,542,98,576,93,458,479,71,557,97,545,98],
        [559,453,448,76,185,481,71,281,300,135,40,225,20,120,60,40,43,93,71,97,93,97,31,50,40,118,60,40,60,65,60,382,137,432,65,103,119,134,159,183,41,166,186,102,156,10,477,71],
        [447,76,165,316,41,200,301,199,257,43,273,43,325,229,42,223,52,281,43,234,198,524,82,574,93,455,479,71,76,558,97,542,486,527,82,512,85,577,93,559,478,450,71,458,71,73,97,98],
        [98,93,42,52,43,42,43,42,41,10,61,41,183,166,223,230,42,52,231,198,455,479,448,76,180,478,71,393,340,404,362,65,380,116,101,50,132,225,52,229,434,65,450,76,453,76,485,85],
        [511,85,525,85,557,97,542,98,577,93,559,97,543,98,93,52,50,50,65,65,65,76,71,76,556,97,574,93,479,446,75,487,527,85,512,85,543,560,449,577,97,457,477,162,71,180,447,76],
        [71,71,76,97,458,182,476,71,557,97,575,93,485,541,98,578,97,456,559,97,281,300,226,42,196,316,162,41,101,117,164,258,43,274,43,324,181,41,71,43,41,40,40,42,42,43,93,97],
        [98,71,73,576,93,484,542,98,258,93,281,300,226,42,196,316,162,41,101,117,164,274,43,324,181,41,229,42,477,71,561,450,97,458,71,73,93,43,41,40,40,42,42,43,93,98,559,97],
        [93,541,98,576,93,558,97,282,301,225,42,197,317,161,41,165,257,43,545,527,512,85,489,229,525,82,559,450,97,542,98,97,98,82,98,98,93,41,42,42,43,93,448,76,559,97,543,488],
        [512,85,525,82,485,527,85,576,93,542,98,258,93,281,300,226,42,196,316,162,41,101,117,164,274,43,324,181,41,229,42,561,97,93,43,41,40,40,42,42,43,93,98,98,93,42,526,82],
        [200,224,52,455,479,448,76,180,478,71,393,340,404,362,65,199,52,232,42,52,65,65,76,71,76,556,97,574,93,479,446,75,487,512,85,529,82,233,199,362,118,133,380,50,340,394,65,404],
        [434,65,225,52,361,65,197,52,485,85,513,85,82,65,65,50,50,52,42,82,543,98,559,97,93,448,76,559,97,543,486,512,85,529,82,233,576,93,542,98,258,93,281,300,197,316,162,41],
        [101,117,164,274,43,324,181,41,561,97,93,43,41,40,40,43,42,43,93,82,98,93,32,41,478,71,448,76,168,479,71,455,76,558,97,576,93,559,97,543,488,512,85,487,527,85,484,542],
        [98,258,93,281,300,199,316,101,117,221,42,274,43,324,229,42,223,52,232,196,225,42,561,97,93,42,82,43,40,40,43,42,43,93,98,98,98,93,31,50,50,118,158,10,136,183,166,161],
        [10,105,135,104,162,10,117,316,40,200,301,116,317,40,231,42,224,52,526,82,198,258,43,274,43,324,282,43,545,561,575,93,489,528,82,511,85,233,196,300,42,43,42,82,98,93,93,43],
        [42,40,43,42,40,10,50,10,41,478,71,448,76,479,71,455,76,558,97,576,93,559,97,543,488,512,85,487,527,85,484,542,98,258,93,281,300,116,317,40,43,40,43,93,98,98,98,93],
        [60,40,50,65,65,358,408,65,509,86,428,64,432,385,65,430,137,325,341,393,65,447,76,357,409,65,457,489,511,86,324,429,64,455,487,541,96,575,93,557,96,577,93,340,394,65,317,64],
        [199,300,64,43,42,65,86,76,64,86,76,65,65,64,60,65,382,137,103,119,50,222,20,134,101,300,40,122,168,257,43,317,100,301,40,183,41,166,274,43,324,282,43,545,558,96,578,93],
        [541,486,562,96,93,98,93,93,43,41,40,43,41,40,40,50,118,158,10,134,106,117,316,40,200,301,105,132,381,50,340,394,65,558,96,576,93,542,96,356,410,65,545,96,559,96,93,65],
        [65,50,40,43,42,40,40,50,40,50,65,65,65,43,278,328,43,573,94,391,344,65,445,75,390,407,360,65,385,54,430,137,509,85,330,168,200,301,199,257,43,317,157,41,221,42,167,273],
        [43,277,329,105,121,133,159,41,223,42,166,198,300,119,103,60,116,225,42,361,404,388,429,60,65,60,65,54,40,40,43,42,41,60,40,40,54,43,41,43,42,43,42,41,54,60,65,358],
        [408,65,509,86,431,384,65,138,430,137,389,300,64,168,257,43,317,167,273,43,277,329,43,185,557,94,575,94,388,301,64,183,457,477,74,449,75,559,94,166,258,43,316,181,429,64,346,65],
        [75,41,43,41,74,41,64,41,43,41,43,41,64,60,65,60,382,137,357,316,54,200,301,199,257,43,273,43,277,329,43,233,541,94,575,94,356,317,54,231,489,525,84,513,86,543,94,198],
        [300,229,381,54,434,65,388,346,65,54,65,42,43,42,84,42,54,42,43,42,43,42,54,50,65,65,65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,405,316,64,200],
        [301,199,257,43,273,43,277,329,43,233,541,94,575,94,404,317,64,231,489,525,84,513,85,543,94,198,300,229,429,64,340,394,65,64,65,42,43,42,84,42,64,42,43,42,43,42,64,60],
        [65,60,382,137,341,300,54,168,257,43,317,167,273,43,277,329,43,185,557,94,575,94,340,301,54,183,457,477,74,449,76,559,94,166,258,43,316,181,381,54,434,65,394,65,76,41,43,41],
        [74,41,54,41,43,41,43,41,54,50,65,65,432,64,358,382,137,408,65,509,86,330,168,200,301,199,257,43,317,157,41,221,42,434,64,167,273,43,277,329,105,121,133,159,41,223,42,166],
        [198,300,119,103,50,116,225,42,381,50,409,65,64,40,40,43,42,41,50,40,40,64,43,41,43,42,43,42,41,64,50,65,65,65,43,41,43,41,270,169,320,43,327,280,43,573,93,326],
        [391,344,65,445,75,390,407,360,65,509,85,406,431,384,65,138,430,137,103,119,60,222,20,198,134,223,20,231,42,526,82,512,85,527,82,487,232,530,82,121,225,20,196,301,42,321,43,42],
        [42,20,82,85,60,42,156,10,168,119,159,10,183,134,105,161,10,166,132,429,60,388,346,65,558,95,404,362,65,544,95,576,93,561,95,386,65,447,75,457,477,71,453,449,75,481,489,511],
        [85,529,104,117,60,221,20,232,197,223,20,231,42,82,42,82,10,85,85,75,75,75,65,65,60,31,10,60,31,220,20,200,136,183,159,10,166,231,223,20,42,525,82,511,85,455,477,71],
        [447,75,478,71,448,75,487,527,82,512,85,543,560,95,485,541,98,575,93,362,389,345,65,453,562,95,405,429,385,65,481,182,449,75,361,479,180,388,346,65,75,65,71,75,95,71,75,65],
        [65,75,65,95,98,559,93,576,93,224,134,122,106,160,10,221,20,199,233,196,105,20,162,10,164,121,10,20,10,20,82,42,10,40,197,120,60,20,20,198,232,530,82,196,301,42,324,258],
        [43,268,180,161,105,164,282,31,481,73,562,93,322,43,225,132,122,10,20,20,42,31,10,31,31,43,42,42,82,42,527,222,197,133,514,85,542,98,576,93,105,20,161,10,121,10,20,20],
        [20,82,85,480,73,75,31,159,165,134,477,71,447,75,106,120,10,222,20,198,184,10,268,31,122,105,157,10,479,71,455,482,71,449,71,185,10,71,75,10,40,42,10,10,31,31,50,42],
        [31,60,65,60,382,137,346,433,65,136,257,53,389,405,361,65,511,85,381,121,525,85,135,345,119,221,52,199,233,197,527,85,300,42,269,281,43,53,43,42,52,42,50,53,50,50,65,65],
        [65,50,53,50,65,65,358,408,65,509,86,431,384,65,138,430,137,103,119,134,159,183,101,157,10,167,100,158,10,166,223,230,198,116,222,20,196,301,42,322,42,258,43,268,478,73,448,75],
        [456,164,181,133,10,228,325,42,43,20,31,31,73,43,42,20,42,62,231,42,198,526,82,225,62,410,118,133,428,60,388,346,65,356,386,65,447,75,453,75,479,73,458,75,73,65,65,60],
        [60,62,42,31,10,31,10,166,186,102,156,10,477,71,447,75,165,268,31,301,200,257,43,321,43,325,281,43,456,479,71,455,75,482,73,450,75,73,73,43,42,43,31,10,51,31,183,166],
        [223,230,198,116,222,20,196,301,42,322,42,258,43,268,180,478,73,448,75,456,161,164,282,31,453,479,73,75,73,31,31,73,31,43,42,20,42,62,231,42,198,526,82,225,62,410,118,133],
        [428,60,388,346,65,356,386,65,447,75,453,75,479,73,458,75,73,65,65,60,60,62,42,31,31,60,60,156,10,168,119,159,10,183,166,105,161,10,135,104,162,10,134,223,230,198,117,221],
        [20,196,301,42,258,43,268,31,43,42,20,42,62,231,42,198,526,82,225,62,410,234,197,300,42,257,43,165,268,31,322,43,324,282,43,543,456,448,75,478,73,576,93,487,529,82,512,86],
        [345,65,75,98,73,93,43,31,42,62,62,42,60,10,60,10,31,31,134,220,20,122,157,10,167,200,183,160,10,106,221,20,166,199,133,428,60,234,222,20,198,389,345,65,357,409,65,232],
        [196,301,42,258,43,268,180,478,73,456,75,447,75,73,31,43,42,62,65,65,42,62,60,42,31,10,159,164,478,71,448,75,105,185,10,455,71,481,73,558,97,222,20,269,31,198,300,233],
        [42,528,82,226,62,487,82,544,98,578,93,562,97,456,196,321,40,42,42,97,43,42,10,31,31,42,31,40,60,31,60,65,60,382,137,432,65,103,119,134,159,182,101,157,10,167,100,158],
        [10,166,181,380,51,389,345,65,447,75,180,381,51,455,75,481,73,558,97,356,410,65,434,65,485,86,511,86,529,541,98,575,93,561,97,457,450,75,388,346,65,75,65,97,86,65,51,65],
        [51,31,10,31,10,51,183,166,223,231,198,116,222,20,196,301,42,322,42,258,43,268,180,478,73,161,164,282,31,454,448,75,481,73,324,229,42,525,82,511,86,545,557,93,488,527,82,487],
        [86,544,98,562,93,98,98,93,43,73,31,31,31,43,42,20,42,200,524,82,510,86,455,479,75,448,75,487,527,82,86,541,98,575,93,557,97,543,98,559,93,576,93,528,198,234,118,220],
        [20,525,82,511,86,489,514,82,221,116,132,233,20,62,20,20,82,98,20,62,513,82,232,42,82,512,86,488,546,98,388,409,346,65,482,75,356,380,100,117,50,221,20,132,161,51,181,434],
        [65,450,75,453,75,514,86,529,196,234,20,62,82,86,51,50,50,65,65,86,86,98,480,73,558,97,446,76,487,527,82,86,543,98,576,93,561,97,457,447,75,282,165,268,31,300,258,43],
        [322,43,324,182,199,269,161,180,482,73,102,164,281,31,73,31,10,31,31,43,42,31,43,43,31,73,97,32,231,42,198,526,82,512,86,527,82,487,86,542,98,576,93,543,98,559,93,488],
        [546,98,233,196,301,42,258,43,268,180,478,73,161,164,282,31,93,31,31,31,43,42,82,98,42,31,31,50,222,20,198,223,20,231,42,526,82,512,86,136,527,82,487,86,542,98,576,93],
        [543,98,559,93,488,546,98,233,121,225,20,196,301,42,258,43,268,478,73,161,184,167,322,43,324,282,43,93,42,31,51,31,43,42,20,82,98,60,42,119,50,134,156,10,220,20,168,122],
        [157,10,167,200,133,380,50,186,158,10,166,185,159,10,183,106,160,10,221,20,199,389,345,65,447,75,357,453,75,479,73,409,65,433,65,458,448,75,510,86,556,97,231,223,20,42,526,82],
        [488,86,544,98,513,86,559,93,576,93,527,222,196,234,20,62,20,82,98,73,65,65,42,10,31,31,31,51,50,42,31,40,31,50,50,65,65,65,342,392,65,445,76,407,360,65,509,85],
        [406,431,384,65,138,430,137,103,119,134,159,182,101,157,10,167,100,158,10,166,181,428,61,341,393,65,447,76,180,429,61,455,76,481,73,558,97,404,362,65,386,65,485,85,511,85,529,541],
        [98,575,93,561,97,457,450,76,340,394,65,76,65,97,85,65,61,65,61,31,10,31,10,61,183,166,223,231,198,116,222,20,196,301,42,322,42,258,43,268,180,478,73,161,164,282,31,454],
        [448,76,481,73,324,229,42,525,82,511,85,545,557,93,488,527,82,487,85,544,98,562,93,98,98,93,43,73,31,31,31,43,42,20,42,200,524,82,510,85,455,479,76,448,76,487,527,82],
        [85,541,98,575,93,557,97,543,98,559,93,576,93,528,198,234,118,220,20,525,82,511,85,489,514,82,221,116,132,233,20,52,20,20,82,98,20,52,513,82,232,42,82,512,85,488,546,98],
        [340,361,394,65,482,76,404,428,100,117,60,221,20,132,161,61,181,386,65,450,76,453,76,514,85,529,196,234,20,52,82,85,61,60,60,65,65,85,85,98,480,73,558,97,446,75,487,527],
        [82,85,543,98,576,93,561,97,457,447,76,282,165,268,31,300,258,43,322,43,324,182,199,269,161,180,482,73,102,164,281,31,73,31,10,31,31,43,42,31,43,43,31,73,97,32,231,42],
        [198,526,82,512,85,527,82,487,85,542,98,576,93,543,98,559,93,488,546,98,233,196,301,42,258,43,268,180,478,73,161,164,282,31,93,31,31,31,43,42,82,98,42,31,31,60,222,20],
        [198,223,20,231,42,526,82,512,85,136,527,82,487,85,542,98,576,93,543,98,559,93,488,546,98,233,121,225,20,196,301,42,258,43,268,478,73,161,184,167,322,43,324,282,43,93,42,31],
        [61,31,43,42,20,82,98,50,42,119,60,134,156,10,220,20,168,122,157,10,167,200,133,428,60,186,158,10,166,185,159,10,183,106,160,10,221,20,199,341,393,65,447,76,405,453,76,479],
        [73,361,65,385,65,458,448,76,510,85,556,97,231,223,20,42,526,82,488,85,544,98,513,85,559,93,576,93,527,222,196,234,20,52,20,82,98,73,65,65,42,10,31,31,31,61,60,42],
        [31,40,31,60,60,65,60,382,137,432,65,103,119,134,159,183,101,157,10,167,100,158,10,166,223,230,198,116,222,20,196,301,42,322,42,258,43,268,478,73,448,76,456,164,181,133,10,228],
        [325,42,43,20,31,31,73,43,42,20,42,52,231,42,198,526,82,225,52,362,118,133,380,50,340,394,65,404,434,65,447,76,453,76,479,73,458,76,73,65,65,50,50,52,42,31,10,31],
        [10,166,186,102,156,10,477,71,447,76,165,268,31,301,200,257,43,321,43,325,281,43,456,479,71,455,76,482,73,450,76,73,73,43,42,43,31,10,61,31,183,166,223,230,198,116,222,20],
        [196,301,42,322,42,258,43,268,180,478,73,448,76,456,161,164,282,31,453,479,73,76,73,31,31,73,31,43,42,20,42,52,231,42,198,526,82,225,52,362,118,133,380,50,340,394,65,404],
        [434,65,447,76,453,76,479,73,458,76,73,65,65,50,50,52,42,31,31,50,50,156,10,168,119,159,10,183,166,105,161,10,135,104,162,10,134,223,230,198,117,221,20,196,301,42,258,43],
        [268,31,43,42,20,42,52,231,42,198,526,82,225,52,362,234,197,300,42,257,43,165,268,31,322,43,324,282,43,543,456,448,76,478,73,576,93,487,529,82,512,85,393,65,76,98,73,93],
        [43,31,42,52,52,42,50,10,50,10,31,31,134,220,20,122,157,10,167,200,183,160,10,106,221,20,166,199,133,380,50,234,222,20,198,341,393,65,405,361,65,232,196,301,42,258,43,268],
        [180,478,73,456,76,447,76,73,31,43,42,52,65,65,42,52,50,42,31,10,159,164,478,71,448,76,105,185,10,455,71,481,73,558,97,222,20,269,31,198,300,233,42,528,82,226,52,487],
        [82,544,98,578,93,562,97,456,196,321,40,42,42,97,43,42,10,31,31,42,31,40,50,31,50,65,65,358,408,65,509,86,431,384,65,138,430,137,394,136,257,63,341,357,409,65,511,86],
        [429,121,525,86,135,393,119,221,62,199,233,197,386,65,527,86,300,42,269,281,43,63,43,42,62,42,60,63,60,60,65,65,65,60,63,60,65,60,382,137,432,65,103,119,50,222,20,198],
        [134,223,20,231,42,526,82,512,86,527,82,487,232,530,82,121,225,20,196,301,42,321,43,42,42,20,82,86,50,42,156,10,168,119,159,10,183,134,105,161,10,166,132,381,50,340,394,65],
        [558,96,356,410,65,544,96,576,93,561,96,434,65,447,76,457,477,71,453,449,76,481,489,511,86,529,104,117,50,221,20,232,197,223,20,231,42,82,42,82,10,86,86,76,76,76,65,65],
        [50,31,10,50,31,220,20,200,136,183,159,10,166,231,223,20,42,525,82,511,86,455,477,71,447,76,478,71,448,76,487,527,82,512,86,543,560,96,485,541,98,575,93,410,341,393,65,453],
        [562,96,357,381,433,65,481,182,449,76,409,479,180,340,394,65,76,65,71,76,96,71,76,65,65,76,65,96,98,559,93,576,93,224,134,122,106,160,10,221,20,199,233,196,105,20,162,10],
        [164,121,10,20,10,20,82,42,10,40,197,120,50,20,20,198,232,530,82,196,301,42,324,258,43,268,180,161,105,164,282,31,481,73,562,93,322,43,225,132,122,10,20,20,42,31,10,31],
        [31,43,42,42,82,42,527,222,197,133,514,86,542,98,576,93,105,20,161,10,121,10,20,20,20,82,86,480,73,76,31,159,165,134,477,71,447,76,106,120,10,222,20,198,184,10,268,31],
        [122,105,157,10,479,71,455,482,71,449,71,185,10,71,76,10,40,42,10,10,31,31,60,42,31,50,65,65,65,43,278,328,43,573,94,391,344,65,445,75,390,407,360,65,509,85,406,431],
        [384,65,138,430,137,103,119,60,222,20,198,134,223,20,231,120,226,20,404,132,429,60,388,101,60,157,10,167,346,65,558,95,576,94,542,95,362,65,545,95,561,95,386,65,447,75,457,481],
        [184,159,10,183,31,71,71,75,75,31,65,60,60,20,42,60,42,156,10,168,119,159,10,183,31,134,478,71,448,75,166,479,71,455,184,482,71,105,161,10,257,164,269,31,43,31,31,10],
        [71,75,31,60,220,20,200,136,183,159,10,31,477,71,447,75,231,223,20,198,455,479,71,448,75,487,525,82,511,85,526,82,512,85,543,560,95,94,557,97,575,94,558,97,576,94,160,134],
        [106,122,157,10,224,20,167,185,164,104,159,10,482,71,121,10,20,10,10,71,31,20,30,104,60,10,166,184,482,71,164,269,31,276,300,228,196,330,42,529,84,258,43,161,105,322,43,225],
        [135,20,60,42,10,31,42,42,43,31,31,71,31,528,84,85,479,158,165,133,450,75,558,97,576,94,105,121,10,20,10,10,10,71,75,42,223,197,134,525,82,511,85,104,20,157,10,122],
        [158,10,166,479,71,455,185,160,10,482,71,164,269,31,300,42,43,31,71,75,31,20,20,42,42,50,42,31,60,65,60,382,137,362,433,65,136,321,54,389,345,65,447,75,405,381,105,477],
        [75,135,361,103,157,51,167,185,165,479,75,268,31,301,329,43,54,43,31,51,31,50,54,50,50,65,65,65,50,54,50,65,65,358,408,65,509,86,431,384,65,138,430,137,103,119,134,159],
        [183,166,100,158,10,258,31,164,269,31,300,526,84,199,322,43,225,231,222,20,196,229,276,181,31,330,43,486,512,86,529,84,477,71,447,75,541,94,561,456,479,71,455,75,560,97,546,94],
        [97,97,94,84,43,42,42,62,42,42,43,31,10,31,168,476,71,446,75,223,230,117,221,20,199,116,222,20,198,229,428,62,389,345,65,186,357,453,75,409,65,485,86,526,84,511,86,228],
        [429,62,386,65,487,86,529,84,542,98,557,97,575,94,545,98,489,514,86,388,346,65,448,75,455,75,560,97,481,185,102,156,10,166,101,157,10,478,71,450,75,456,75,97,10,31,10,51],
        [75,65,98,62,65,51,65,62,42,20,42,20,62,231,198,455,479,71,75,557,97,575,94,487,527,86,512,86,541,98,559,97,543,94,576,94,480,166,186,102,156,10,477,71,447,75,457,450],
        [71,157,100,132,185,10,51,10,10,71,97,10,51,449,71,184,31,71,448,75,456,562,97,345,388,356,410,65,530,86,428,116,101,60,157,10,132,225,62,229,386,65,450,75,481,164,186,10],
        [51,71,75,62,60,60,65,65,65,75,97,528,84,545,98,559,97,489,511,86,330,197,300,42,258,43,268,322,43,276,577,94,167,230,301,225,228,530,84,118,196,329,42,84,42,20,42,42],
        [43,42,31,43,43,42,84,98,42,42,41,183,31,166,478,71,448,75,479,71,455,75,558,97,576,94,559,97,543,94,456,562,97,185,164,269,31,300,526,84,199,258,43,322,43,225,231,222],
        [20,196,229,276,330,43,94,43,42,42,62,42,42,43,31,71,97,31,60,60,156,10,168,119,159,10,183,31,478,71,448,75,166,136,479,71,455,75,558,97,576,94,559,97,543,94,456,562],
        [97,185,105,161,10,164,269,31,300,526,84,199,258,43,276,322,43,225,231,330,43,94,62,42,31,42,43,31,10,71,97,50,31,134,220,20,106,221,20,199,133,428,60,234,222,20,198,233],
        [223,20,231,122,157,10,224,20,167,389,345,65,357,409,65,485,86,526,84,511,86,385,65,446,75,490,527,84,512,86,540,98,183,159,10,31,478,71,456,75,560,97,449,75,543,94,576,94],
        [479,158,164,186,10,51,10,71,97,84,65,65,31,20,42,42,42,62,60,42,30,60,31,60,65,60,382,137,432,65,103,119,134,159,182,166,100,158,10,258,31,164,269,31,300,526,84,512],
        [86,488,199,322,43,225,276,181,31,51,43,42,42,84,43,31,10,31,51,183,31,166,478,71,161,51,346,102,133,380,50,388,356,410,65,434,65,485,86,526,84,514,86,489,86,544,98,530],
        [84,86,65,65,50,50,51,31,50,222,20,198,223,20,231,121,225,20,135,120,226,20,134,159,182,166,101,157,10,164,269,31,300,228,526,84,512,86,488,196,133,20,321,43,42,42,84,42],
        [43,31,10,31,51,183,31,166,478,71,161,51,346,186,165,268,31,301,229,197,329,42,489,525,84,513,86,487,527,84,86,84,84,42,42,43,31,51,51,31,50,20,50,20,42,42,119,50],
        [134,156,10,220,20,106,221,20,199,168,183,159,10,31,160,51,478,71,166,346,161,51,186,165,268,31,301,231,224,20,197,229,122,329,42,489,525,84,513,86,487,527,84,86,84,84,20,42],
        [42,42,43,31,51,51,31,31,42,30,50,50,65,65,65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,103,119,134,159,182,166,100,158,10,258,31,164,269,31,300,526],
        [84,512,85,488,199,322,43,225,276,181,31,61,43,42,42,84,43,31,10,31,61,183,31,166,478,71,161,61,394,102,133,428,60,340,404,362,65,386,65,485,85,526,84,514,85,489,85,544],
        [98,530,84,85,65,65,60,60,61,31,60,222,20,198,223,20,231,121,225,20,135,120,226,20,134,159,182,166,101,157,10,164,269,31,300,228,526,84,512,85,488,196,133,20,321,43,42,42],
        [84,42,43,31,10,31,61,183,31,166,478,71,161,61,394,186,165,268,31,301,229,197,329,42,489,525,84,513,85,487,527,84,85,84,84,42,42,43,31,61,61,31,60,20,60,20,42,42],
        [119,60,134,156,10,220,20,106,221,20,199,168,183,159,10,31,160,61,478,71,166,394,161,61,186,165,268,31,301,231,224,20,197,229,122,329,42,489,525,84,513,85,487,527,84,85,84,84],
        [20,42,42,42,43,31,61,61,31,31,42,30,60,60,65,60,382,137,432,65,103,119,134,159,183,166,100,158,10,258,31,164,269,31,300,526,84,199,322,43,225,231,222,20,196,229,276,181],
        [31,330,43,486,512,85,529,84,477,71,447,76,541,94,561,456,479,71,455,76,560,97,546,94,97,97,94,84,43,42,42,52,42,42,43,31,10,31,168,476,71,446,76,223,230,117,221,20],
        [199,116,222,20,198,229,380,52,341,393,65,186,405,453,76,361,65,485,85,526,84,511,85,228,381,52,434,65,487,85,529,84,542,98,557,97,575,94,545,98,489,514,85,340,394,65,448,76],
        [455,76,560,97,481,185,102,156,10,166,101,157,10,478,71,450,76,456,76,97,10,31,10,61,76,65,98,52,65,61,65,52,42,20,42,20,52,231,198,455,479,71,76,557,97,575,94,487],
        [527,85,512,85,541,98,559,97,543,94,576,94,480,166,186,102,156,10,477,71,447,76,457,450,71,157,100,132,185,10,61,10,10,71,97,10,61,449,71,184,31,71,448,76,456,562,97,393],
        [340,404,362,65,530,85,380,116,101,50,157,10,132,225,52,229,434,65,450,76,481,164,186,10,61,71,76,52,50,50,65,65,65,76,97,528,84,545,98,559,97,489,511,85,330,197,300,42],
        [258,43,268,322,43,276,577,94,167,230,301,225,228,530,84,118,196,329,42,84,42,20,42,42,43,42,31,43,43,42,84,98,42,42,41,183,31,166,478,71,448,76,479,71,455,76,558,97],
        [576,94,559,97,543,94,456,562,97,185,164,269,31,300,526,84,199,258,43,322,43,225,231,222,20,196,229,276,330,43,94,43,42,42,52,42,42,43,31,71,97,31,50,50,156,10,168,119],
        [159,10,183,31,478,71,448,76,166,136,479,71,455,76,558,97,576,94,559,97,543,94,456,562,97,185,105,161,10,164,269,31,300,526,84,199,258,43,276,322,43,225,231,330,43,94,52,42],
        [31,42,43,31,10,71,97,60,31,134,220,20,106,221,20,199,133,380,50,234,222,20,198,233,223,20,231,122,157,10,224,20,167,341,393,65,405,361,65,485,85,526,84,511,85,433,65,446],
        [76,490,527,84,512,85,540,98,183,159,10,31,478,71,456,76,560,97,449,76,543,94,576,94,479,158,164,186,10,61,10,71,97,84,65,65,31,20,42,42,42,52,50,42,30,50,31,50],
        [65,65,358,408,65,509,86,431,384,65,138,430,137,410,136,321,64,341,393,65,447,76,357,429,105,477,76,135,409,103,157,61,167,185,165,386,65,479,76,268,31,301,329,43,64,43,31,61],
        [31,60,64,60,60,65,65,65,60,64,60,65,60,382,137,432,65,103,119,50,222,20,198,134,223,20,231,120,226,20,356,132,381,50,340,101,50,157,10,167,394,65,558,96,576,94,542,96],
        [410,65,545,96,561,96,434,65,447,76,457,481,184,159,10,183,31,71,71,76,76,31,65,50,50,20,42,50,42,156,10,168,119,159,10,183,31,134,478,71,448,76,166,479,71,455,184,482],
        [71,105,161,10,257,164,269,31,43,31,31,10,71,76,31,50,220,20,200,136,183,159,10,31,477,71,447,76,231,223,20,198,455,479,71,448,76,487,525,82,511,86,526,82,512,86,543,560],
        [96,94,557,97,575,94,558,97,576,94,160,134,106,122,157,10,224,20,167,185,164,104,159,10,482,71,121,10,20,10,10,71,31,20,30,104,50,10,166,184,482,71,164,269,31,276,300,228],
        [196,330,42,529,84,258,43,161,105,322,43,225,135,20,50,42,10,31,42,42,43,31,31,71,31,528,84,86,479,158,165,133,450,76,558,97,576,94,105,121,10,20,10,10,10,71,76,42],
        [223,197,134,525,82,511,86,104,20,157,10,122,158,10,166,479,71,455,185,160,10,482,71,164,269,31,300,42,43,31,71,76,31,20,20,42,42,60,42,31,50,65,65,65,43,31,43,42],
        [43,42,254,201,304,43,319,272,43,170,318,169,327,280,43,573,93,326,391,344,65,445,75,390,407,360,65,509,85,406,431,384,65,138,430,137,103,119,60,222,20,198,134,223,20,231,120,226],
        [20,404,132,429,60,388,101,60,157,10,167,346,65,558,95,576,93,542,95,362,65,545,95,561,95,386,65,447,75,457,481,184,159,10,183,41,71,71,75,75,41,65,60,60,20,32,60,32],
        [156,10,168,119,159,10,183,41,134,478,71,448,75,166,479,71,455,184,482,71,105,161,10,305,164,317,41,43,41,41,10,71,75,41,60,220,20,200,136,183,159,10,41,477,71,447,75,231],
        [223,20,198,455,479,71,448,75,487,525,82,511,85,526,82,512,85,543,560,95,93,557,97,575,93,558,97,576,93,160,134,106,122,157,10,224,20,167,185,164,104,159,10,482,71,121,10,20],
        [10,10,71,41,20,40,104,60,10,166,184,482,71,164,317,41,324,252,228,196,282,32,529,83,306,43,161,105,274,43,225,135,20,60,32,10,41,32,32,43,41,41,71,41,528,83,85,479],
        [158,165,133,450,75,558,97,576,93,105,121,10,20,10,10,10,71,75,32,223,197,134,525,82,511,85,104,20,157,10,122,158,10,166,479,71,455,185,160,10,482,71,164,317,41,252,32,43],
        [41,71,75,41,20,20,32,32,50,32,41,60,65,60,382,137,362,433,65,136,273,53,389,345,65,447,75,405,381,105,477,75,135,361,103,157,51,167,185,165,479,75,316,41,253,281,43,53],
        [43,41,51,41,50,53,50,50,65,65,65,50,53,50,65,65,358,408,65,509,86,431,384,65,138,430,137,103,119,134,159,183,166,100,158,10,306,41,164,317,41,252,526,83,199,274,43,225],
        [231,222,20,196,229,324,181,41,282,43,486,512,86,529,83,477,71,447,75,541,93,561,456,479,71,455,75,560,97,546,93,97,97,93,83,43,32,32,62,32,32,43,41,10,41,168,476,71],
        [446,75,223,230,117,221,20,199,116,222,20,198,229,428,62,389,345,65,186,357,453,75,409,65,485,86,526,83,511,86,228,429,62,386,65,487,86,529,83,542,98,557,97,575,93,545,98,489],
        [514,86,388,346,65,448,75,455,75,560,97,481,185,102,156,10,166,101,157,10,478,71,450,75,456,75,97,10,41,10,51,75,65,98,62,65,51,65,62,32,20,32,20,62,231,198,455,479],
        [71,75,557,97,575,93,487,527,86,512,86,541,98,559,97,543,93,576,93,480,166,186,102,156,10,477,71,447,75,457,450,71,157,100,132,185,10,51,10,10,71,97,10,51,449,71,184,41],
        [71,448,75,456,562,97,345,388,356,410,65,530,86,428,116,101,60,157,10,132,225,62,229,386,65,450,75,481,164,186,10,51,71,75,62,60,60,65,65,65,75,97,528,83,545,98,559,97],
        [489,511,86,282,197,252,32,306,43,316,274,43,324,577,93,230,167,253,225,228,530,83,118,196,281,32,83,32,20,32,32,43,41,32,43,43,32,83,98,32,32,31,183,41,166,478,71,448],
        [75,479,71,455,75,558,97,576,93,559,97,543,93,456,562,97,185,164,317,41,252,526,83,199,306,43,274,43,225,231,222,20,196,229,324,282,43,93,43,32,32,62,32,32,43,41,71,97],
        [41,60,60,156,10,168,119,159,10,183,41,478,71,448,75,166,136,479,71,455,75,558,97,576,93,559,97,543,93,456,562,97,185,105,161,10,164,317,41,252,526,83,199,306,43,324,274,43],
        [225,231,282,43,93,62,32,41,32,43,41,10,71,97,50,41,134,220,20,200,106,221,20,199,133,428,60,234,222,20,198,233,223,20,231,122,157,10,224,20,167,389,345,65,357,409,65,485],
        [86,526,83,511,86,385,65,446,75,490,527,83,512,86,540,98,183,159,10,41,478,71,456,75,560,97,449,75,543,93,576,93,479,158,164,186,10,51,10,71,97,83,65,65,41,20,32,32],
        [32,62,60,32,40,32,60,41,60,65,60,382,137,432,65,103,119,134,159,182,166,100,158,10,306,41,164,317,41,252,526,83,512,86,488,199,274,43,225,324,181,41,51,43,32,32,83,43],
        [41,10,41,51,183,41,166,478,71,161,51,346,102,133,380,50,388,356,410,65,434,65,485,86,526,83,514,86,489,86,544,98,530,83,86,65,65,50,50,51,41,50,222,20,198,223,20,231],
        [121,225,20,135,120,226,20,134,159,182,166,101,157,10,164,317,41,252,228,526,83,512,86,488,196,133,20,273,43,32,32,83,32,43,41,10,41,51,183,41,166,478,71,161,51,346,186,165],
        [316,41,253,229,197,281,32,489,525,83,513,86,487,527,83,86,83,83,32,32,43,41,51,51,41,50,20,50,20,32,32,119,50,134,156,10,220,20,200,106,221,20,199,168,183,159,10,41],
        [160,51,478,71,166,346,161,51,186,165,316,41,253,231,224,20,197,229,122,281,32,489,525,83,513,86,487,527,83,86,83,83,20,32,32,32,43,41,51,51,41,41,32,40,32,50,50,65],
        [65,65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,103,119,134,159,182,166,100,158,10,306,41,164,317,41,252,526,83,512,85,488,199,274,43,225,324,181,41,61,43],
        [32,32,83,43,41,10,41,61,183,41,166,478,71,161,61,394,102,133,428,60,340,404,362,65,386,65,485,85,526,83,514,85,489,85,544,98,530,83,85,65,65,60,60,61,41,60,222,20],
        [198,223,20,231,121,225,20,135,120,226,20,134,159,182,166,101,157,10,164,317,41,252,228,526,83,512,85,488,196,133,20,273,43,32,32,83,32,43,41,10,41,61,183,41,166,478,71,161],
        [61,394,186,165,316,41,253,229,197,281,32,489,525,83,513,85,487,527,83,85,83,83,32,32,43,41,61,61,41,60,20,60,20,32,32,119,60,134,156,10,220,20,200,106,221,20,199,168],
        [183,159,10,41,160,61,478,71,166,394,161,61,186,165,316,41,253,231,224,20,197,229,122,281,32,489,525,83,513,85,487,527,83,85,83,83,20,32,32,32,43,41,61,61,41,41,32,40],
        [32,60,60,65,60,382,137,432,65,103,119,134,159,183,166,100,158,10,306,41,164,317,41,252,526,83,199,274,43,225,231,222,20,196,229,324,181,41,282,43,486,512,85,529,83,477,71,447],
        [76,541,93,561,456,479,71,455,76,560,97,546,93,97,97,93,83,43,32,32,52,32,32,43,41,10,41,168,476,71,446,76,223,230,117,221,20,199,116,222,20,198,229,380,52,341,393,65],
        [186,405,453,76,361,65,485,85,526,83,511,85,228,381,52,434,65,487,85,529,83,542,98,557,97,575,93,545,98,489,514,85,340,394,65,448,76,455,76,560,97,481,185,102,156,10,166,101],
        [157,10,478,71,450,76,456,76,97,10,41,10,61,76,65,98,52,65,61,65,52,32,20,32,20,52,231,198,455,479,71,76,557,97,575,93,487,527,85,512,85,541,98,559,97,543,93,576],
        [93,480,166,186,102,156,10,477,71,447,76,457,450,71,157,100,132,185,10,61,10,10,71,97,10,61,449,71,184,41,71,448,76,456,562,97,393,340,404,362,65,530,85,380,116,101,50,157],
        [10,132,225,52,229,434,65,450,76,481,164,186,10,61,71,76,52,50,50,65,65,65,76,97,528,83,545,98,559,97,489,511,85,282,197,252,32,306,43,316,274,43,324,577,93,230,167,253],
        [225,228,530,83,118,196,281,32,83,32,20,32,32,43,41,32,43,43,32,83,98,32,32,31,183,41,166,478,71,448,76,479,71,455,76,558,97,576,93,559,97,543,93,456,562,97,185,164],
        [317,41,252,526,83,199,306,43,274,43,225,231,222,20,196,229,324,282,43,93,43,32,32,52,32,32,43,41,71,97,41,50,50,156,10,168,119,159,10,183,41,478,71,448,76,166,136,479],
        [71,455,76,558,97,576,93,559,97,543,93,456,562,97,185,105,161,10,164,317,41,252,526,83,199,306,43,324,274,43,225,231,282,43,93,52,32,41,32,43,41,10,71,97,60,41,134,220],
        [20,200,106,221,20,199,133,380,50,234,222,20,198,233,223,20,231,122,157,10,224,20,167,341,393,65,405,361,65,485,85,526,83,511,85,433,65,446,76,490,527,83,512,85,540,98,183,159],
        [10,41,478,71,456,76,560,97,449,76,543,93,576,93,479,158,164,186,10,61,10,71,97,83,65,65,41,20,32,32,32,52,50,32,40,32,50,41,50,65,65,358,408,65,509,86,431,384],
        [65,138,430,137,410,136,273,63,341,393,65,447,76,357,429,105,477,76,135,409,103,157,61,167,185,165,386,65,479,76,316,41,253,281,43,63,43,41,61,41,60,63,60,60,65,65,65,60],
        [63,60,65,60,382,137,432,65,103,119,50,222,20,198,134,223,20,231,120,226,20,356,132,381,50,340,101,50,157,10,167,394,65,558,96,576,93,542,96,410,65,545,96,561,96,434,65,447],
        [76,457,481,184,159,10,183,41,71,71,76,76,41,65,50,50,20,32,50,32,156,10,168,119,159,10,183,41,134,478,71,448,76,166,479,71,455,184,482,71,105,161,10,305,164,317,41,43],
        [41,41,10,71,76,41,50,220,20,200,136,183,159,10,41,477,71,447,76,231,223,20,198,455,479,71,448,76,487,525,82,511,86,526,82,512,86,543,560,96,93,557,97,575,93,558,97,576],
        [93,160,134,106,122,157,10,224,20,167,185,164,104,159,10,482,71,121,10,20,10,10,71,41,20,40,104,50,10,166,184,482,71,164,317,41,324,252,228,196,282,32,529,83,306,43,161,105],
        [274,43,225,135,20,50,32,10,41,32,32,43,41,41,71,41,528,83,86,479,158,165,133,450,76,558,97,576,93,105,121,10,20,10,10,10,71,76,32,223,197,134,525,82,511,86,104,20],
        [157,10,122,158,10,166,479,71,455,185,160,10,482,71,164,317,41,252,32,43,41,71,76,41,20,20,32,32,60,32,41,50,65,65,65,43,278,328,43,573,94,391,344,65,445,75,390,407],
        [360,65,509,85,406,431,384,65,138,430,137,103,119,60,222,20,198,134,223,20,231,32,526,82,512,85,527,82,487,232,530,82,121,225,20,196,253,32,273,43,32,32,20,82,85,60,32,156],
        [10,168,119,159,10,183,134,105,161,10,166,132,429,60,388,346,65,558,95,404,362,65,544,95,576,94,561,95,386,65,447,75,457,477,71,453,449,75,481,489,511,85,529,104,117,60,221,20],
        [232,197,223,20,231,32,82,32,82,10,85,85,75,75,75,65,65,60,41,10,60,41,220,20,200,136,183,159,10,166,231,223,20,32,525,82,511,85,455,477,71,447,75,478,71,448,75,487],
        [527,82,512,85,543,560,95,485,541,98,575,94,362,389,345,65,453,562,95,405,429,385,65,481,182,449,75,361,479,180,388,346,65,75,65,71,75,95,71,75,65,65,75,65,95,98,559,94],
        [576,94,224,134,122,106,160,10,221,20,199,233,196,105,20,162,10,164,121,10,20,10,20,82,32,10,30,197,120,60,20,20,198,232,530,82,196,253,32,276,306,43,316,180,161,105,164,330],
        [41,481,74,562,94,274,43,225,132,122,10,20,20,32,41,10,41,41,43,32,32,82,32,527,222,197,133,514,85,542,98,576,94,105,20,161,10,121,10,20,20,20,82,85,480,74,75,41],
        [159,165,134,477,71,447,75,106,120,10,222,20,198,184,10,122,105,157,10,317,41,252,233,32,528,82,487,82,85,43,10,30,32,10,10,41,41,50,32,41,60,65,60,382,137,346,433,65],
        [136,305,54,389,405,361,65,511,85,381,121,525,85,135,345,119,221,52,199,233,197,527,85,252,32,317,329,43,54,43,32,52,32,50,54,50,50,65,65,65,50,54,50,65,65,358,408,65],
        [509,86,431,384,65,138,430,137,103,119,134,159,183,101,157,10,167,100,158,10,166,223,230,198,116,222,20,196,253,32,274,32,306,43,316,478,74,448,75,456,164,181,133,10,228,277,32,43],
        [20,41,41,74,43,32,20,32,62,231,32,198,526,82,225,62,410,118,133,428,60,388,346,65,356,386,65,447,75,453,75,479,74,458,75,74,65,65,60,60,62,32,41,10,41,10,166,186],
        [102,156,10,477,71,447,75,165,316,41,253,200,305,43,273,43,277,329,43,456,479,71,455,75,482,74,450,75,74,74,43,32,43,41,10,51,41,183,166,223,230,198,116,222,20,196,253,32],
        [274,32,306,43,316,180,478,74,448,75,456,161,164,330,41,453,479,74,75,74,41,41,74,41,43,32,20,32,62,231,32,198,526,82,225,62,410,118,133,428,60,388,346,65,356,386,65,447],
        [75,453,75,479,74,458,75,74,65,65,60,60,62,32,41,41,60,60,156,10,168,119,159,10,183,166,105,161,10,135,104,162,10,134,223,230,198,117,221,20,196,253,32,306,43,316,41,43],
        [32,20,32,62,231,32,198,526,82,225,62,410,234,197,252,32,305,43,165,316,41,274,43,276,330,43,543,456,448,75,478,74,576,94,487,529,82,512,86,345,65,75,98,74,94,43,41,32],
        [62,62,32,60,10,60,10,41,41,134,220,20,122,157,10,200,167,183,160,10,106,221,20,199,166,133,428,60,234,222,20,198,389,345,65,357,409,65,232,196,253,32,306,43,316,180,478,74],
        [456,75,447,75,74,41,43,32,62,65,65,32,62,60,41,32,10,159,164,478,71,448,75,105,185,10,455,71,481,74,558,97,222,20,198,317,41,252,233,32,528,82,226,62,487,82,544,98],
        [578,94,562,97,456,196,273,30,32,32,97,43,32,10,41,41,41,32,30,60,41,60,65,60,382,137,432,65,103,119,134,159,182,101,157,10,167,100,158,10,166,181,380,51,389,345,65,447],
        [75,180,381,51,455,75,481,74,558,97,356,410,65,434,65,485,86,511,86,529,541,98,575,94,561,97,457,450,75,388,346,65,75,65,97,86,65,51,65,51,41,10,41,10,51,183,166,223],
        [231,198,116,222,20,196,253,32,274,32,306,43,316,180,478,74,161,164,330,41,454,448,75,481,74,276,229,32,525,82,511,86,545,557,94,488,527,82,487,86,544,98,562,94,98,98,94,43],
        [74,41,41,41,43,32,20,32,200,524,82,510,86,455,479,75,448,75,487,527,82,86,541,98,575,94,557,97,543,98,559,94,576,94,528,198,234,118,220,20,525,82,511,86,489,514,82,221],
        [116,132,233,20,62,20,20,82,98,20,62,513,82,232,32,82,512,86,488,546,98,388,409,346,65,482,75,356,380,100,117,50,221,20,132,161,51,181,434,65,450,75,453,75,514,86,529,196],
        [234,20,62,82,86,51,50,50,65,65,86,86,98,480,74,558,97,446,76,487,527,82,86,543,98,576,94,561,97,457,447,75,330,165,316,41,252,306,43,274,43,276,199,182,317,161,180,482],
        [74,102,164,329,41,74,41,10,41,41,43,41,32,43,43,41,74,97,42,231,32,198,526,82,512,86,527,82,487,86,542,98,576,94,543,98,559,94,488,546,98,233,196,253,32,306,43,316],
        [180,478,74,161,164,330,41,94,41,41,41,43,32,82,98,32,41,41,50,222,20,198,223,20,231,32,526,82,512,86,136,527,82,487,86,542,98,576,94,543,98,559,94,488,546,98,233,121],
        [225,20,196,253,32,306,43,316,478,74,161,184,167,274,43,276,330,43,94,32,41,51,41,43,32,20,82,98,60,32,119,50,134,156,10,220,20,122,157,10,167,200,133,380,50,186,158,10],
        [166,185,159,10,183,106,160,10,221,20,199,389,345,65,447,75,357,453,75,479,74,409,65,433,65,458,448,75,510,86,556,97,231,223,20,32,526,82,488,86,544,98,513,86,559,94,576,94],
        [527,222,196,234,20,62,20,82,98,74,65,65,32,10,41,41,41,51,50,32,41,30,50,50,65,65,65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,103,119,134,159],
        [182,101,157,10,167,100,158,10,166,181,428,61,341,393,65,447,76,180,429,61,455,76,481,74,558,97,404,362,65,386,65,485,85,511,85,529,541,98,575,94,561,97,457,450,76,340,394,65],
        [76,65,97,85,65,61,65,61,41,10,41,10,61,183,166,223,231,198,116,222,20,196,253,32,274,32,306,43,316,180,478,74,161,164,330,41,454,448,76,481,74,276,229,32,525,82,511,85],
        [545,557,94,488,527,82,487,85,544,98,562,94,98,98,94,43,74,41,41,41,43,32,20,32,200,524,82,510,85,455,479,76,448,76,487,527,82,85,541,98,575,94,557,97,543,98,559,94],
        [576,94,528,198,234,118,220,20,525,82,511,85,489,514,82,221,116,132,233,20,52,20,20,82,98,20,52,513,82,232,32,82,512,85,488,546,98,340,361,394,65,482,76,404,428,100,117,60],
        [221,20,132,161,61,181,386,65,450,76,453,76,514,85,529,196,234,20,52,82,85,61,60,60,65,65,85,85,98,480,74,558,97,446,75,487,527,82,85,543,98,576,94,561,97,457,447,76],
        [330,165,316,41,252,306,43,274,43,276,199,182,317,161,180,482,74,102,164,329,41,74,41,10,41,41,43,41,32,43,43,41,74,97,42,231,32,198,526,82,512,85,527,82,487,85,542,98],
        [576,94,543,98,559,94,488,546,98,233,196,253,32,306,43,316,180,478,74,161,164,330,41,94,41,41,41,43,32,82,98,32,41,41,60,222,20,198,223,20,231,32,526,82,512,85,136,527],
        [82,487,85,542,98,576,94,543,98,559,94,488,546,98,233,121,225,20,196,253,32,306,43,316,478,74,161,184,167,274,43,276,330,43,94,32,41,61,41,43,32,20,82,98,50,32,119,60],
        [134,156,10,220,20,122,157,10,167,200,133,428,60,186,158,10,166,185,159,10,183,106,160,10,221,20,199,341,393,65,447,76,405,453,76,479,74,361,65,385,65,458,448,76,510,85,556,97],
        [231,223,20,32,526,82,488,85,544,98,513,85,559,94,576,94,527,222,196,234,20,52,20,82,98,74,65,65,32,10,41,41,41,61,60,32,41,30,60,60,65,60,382,137,432,65,103,119],
        [134,159,183,101,157,10,167,100,158,10,166,223,230,198,116,222,20,196,253,32,274,32,306,43,316,478,74,448,76,456,164,181,133,10,228,277,32,43,20,41,41,74,43,32,20,32,52,231],
        [32,198,526,82,225,52,362,118,133,380,50,340,394,65,404,434,65,447,76,453,76,479,74,458,76,74,65,65,50,50,52,32,41,10,41,10,166,186,102,156,10,477,71,447,76,165,316,41],
        [253,200,305,43,273,43,277,329,43,456,479,71,455,76,482,74,450,76,74,74,43,32,43,41,10,61,41,183,166,223,230,198,116,222,20,196,253,32,274,32,306,43,316,180,478,74,448,76],
        [456,161,164,330,41,453,479,74,76,74,41,41,74,41,43,32,20,32,52,231,32,198,526,82,225,52,362,118,133,380,50,340,394,65,404,434,65,447,76,453,76,479,74,458,76,74,65,65],
        [50,50,52,32,41,41,50,50,156,10,168,119,159,10,183,166,105,161,10,135,104,162,10,134,223,230,198,117,221,20,196,253,32,306,43,316,41,43,32,20,32,52,231,32,198,526,82,225],
        [52,362,234,197,252,32,305,43,165,316,41,274,43,276,330,43,543,456,448,76,478,74,576,94,487,529,82,512,85,393,65,76,98,74,94,43,41,32,52,52,32,50,10,50,10,41,41,134],
        [220,20,122,157,10,200,167,183,160,10,106,221,20,199,166,133,380,50,234,222,20,198,341,393,65,405,361,65,232,196,253,32,306,43,316,180,478,74,456,76,447,76,74,41,43,32,52,65],
        [65,32,52,50,41,32,10,159,164,478,71,448,76,105,185,10,455,71,481,74,558,97,222,20,198,317,41,252,233,32,528,82,226,52,487,82,544,98,578,94,562,97,456,196,273,30,32,32],
        [97,43,32,10,41,41,41,32,30,50,41,50,65,65,358,408,65,509,86,431,384,65,138,430,137,394,136,305,64,341,357,409,65,511,86,429,121,525,86,135,393,119,221,62,199,233,197,386],
        [65,527,86,252,32,317,329,43,64,43,32,62,32,60,64,60,60,65,65,65,60,64,60,65,60,382,137,432,65,103,119,50,222,20,198,134,223,20,231,32,526,82,512,86,527,82,487,232],
        [530,82,121,225,20,196,253,32,273,43,32,32,20,82,86,50,32,156,10,168,119,159,10,183,134,105,161,10,166,132,381,50,340,394,65,558,96,356,410,65,544,96,576,94,561,96,434,65],
        [447,76,457,477,71,453,449,76,481,489,511,86,529,104,117,50,221,20,232,197,223,20,231,32,82,32,82,10,86,86,76,76,76,65,65,50,41,10,50,41,220,20,200,136,183,159,10,166],
        [231,223,20,32,525,82,511,86,455,477,71,447,76,478,71,448,76,487,527,82,512,86,543,560,96,485,541,98,575,94,410,341,393,65,453,562,96,357,381,433,65,481,182,449,76,409,479,180],
        [340,394,65,76,65,71,76,96,71,76,65,65,76,65,96,98,559,94,576,94,224,134,122,106,160,10,221,20,199,233,196,105,20,162,10,164,121,10,20,10,20,82,32,10,30,197,120,50],
        [20,20,198,232,530,82,196,253,32,276,306,43,316,180,161,105,164,330,41,481,74,562,94,274,43,225,132,122,10,20,20,32,41,10,41,41,43,32,32,82,32,527,222,197,133,514,86,542],
        [98,576,94,105,20,161,10,121,10,20,20,20,82,86,480,74,76,41,159,165,134,477,71,447,76,106,120,10,222,20,198,184,10,122,105,157,10,317,41,252,233,32,528,82,487,82,86,43],
        [10,30,32,10,10,41,41,60,32,41,50,65,65,65,43,41,43,41,270,169,320,43,327,280,43,573,93,326,391,344,65,445,75,390,407,360,65,385,53,430,137,509,85,282,168,200,253,199],
        [305,43,269,157,31,221,32,167,321,43,325,281,105,121,133,159,31,223,32,166,198,252,119,103,60,116,225,32,361,404,388,429,60,65,60,65,53,30,30,43,32,31,60,30,30,53,43,31],
        [43,32,43,32,31,53,60,65,358,408,65,509,86,431,384,65,138,430,137,389,252,63,168,305,43,269,167,321,43,325,281,43,185,557,93,575,93,388,253,63,183,457,477,73,449,75,559,93],
        [166,306,43,268,181,429,63,346,65,75,31,43,31,73,31,63,31,43,31,43,31,63,60,65,60,382,137,357,268,53,200,253,199,305,43,321,43,325,281,43,233,541,93,575,93,356,269,53],
        [231,489,525,83,513,86,543,93,198,252,229,381,53,434,65,388,346,65,53,65,32,43,32,83,32,53,32,43,32,43,32,53,50,65,65,65,342,392,65,445,76,407,360,65,509,85,406,431],
        [384,65,138,430,137,405,268,63,200,253,199,305,43,321,43,325,281,43,233,541,93,575,93,404,269,63,231,489,525,83,513,85,543,93,198,252,229,429,63,340,394,65,63,65,32,43,32,83],
        [32,63,32,43,32,43,32,63,60,65,60,382,137,341,252,53,168,305,43,269,167,321,43,325,281,43,185,557,93,575,93,340,253,53,183,457,477,73,449,76,559,93,166,306,43,268,181,381],
        [53,434,65,394,65,76,31,43,31,73,31,53,31,43,31,43,31,53,50,65,65,432,63,358,382,137,408,65,509,86,282,168,200,253,199,305,43,269,157,31,221,32,434,63,167,321,43,325],
        [281,105,121,133,159,31,223,32,166,198,252,119,103,50,116,225,32,381,50,409,65,63,30,30,43,32,31,50,30,30,63,43,31,43,32,43,32,31,63,50,65,65,65,43,278,328,43,573],
        [94,391,344,65,445,75,390,407,360,65,509,85,380,53,406,431,384,65,138,430,137,103,119,60,222,20,134,101,252,30,122,168,305,43,269,100,253,30,183,31,166,322,43,276,330,43,545,558],
        [95,578,94,541,486,562,95,94,98,94,94,43,31,30,43,31,30,30,60,118,158,10,134,106,117,268,30,200,253,105,132,429,60,388,346,65,558,95,576,94,542,95,404,362,65,545,95,559],
        [95,94,65,65,60,30,43,32,30,30,60,30,60,65,60,382,137,433,65,277,389,345,65,447,75,405,361,65,457,489,511,85,276,381,53,455,487,541,95,575,94,557,95,577,94,388,346,65],
        [269,53,199,252,53,43,32,65,85,75,53,85,75,65,65,53,50,65,65,358,408,65,509,86,431,384,65,138,430,137,103,119,134,159,183,31,166,186,102,156,10,477,71,447,75,165,268,31],
        [200,253,199,305,43,321,43,277,229,32,223,62,329,43,234,198,524,82,574,94,455,479,71,75,558,97,542,486,527,82,512,86,577,94,559,478,450,71,458,71,74,97,98,98,94,32,62,43],
        [32,43,32,31,10,51,31,183,166,223,230,32,62,231,198,455,479,448,75,180,478,71,345,388,356,410,65,428,116,101,60,132,225,62,229,386,65,450,75,453,75,485,86,511,86,525,86,557],
        [97,542,98,577,94,559,97,543,98,94,62,60,60,65,65,65,75,71,75,556,97,574,94,479,446,76,487,527,86,512,86,543,560,449,577,97,457,477,162,71,180,447,75,71,71,75,97,458],
        [182,476,71,557,97,575,94,485,541,98,578,97,456,559,97,329,252,226,32,196,268,162,31,101,117,164,306,43,322,43,276,181,31,71,43,31,30,30,32,32,43,94,97,98,71,74,576,94],
        [484,542,98,306,94,329,252,226,32,196,268,162,31,101,117,164,322,43,276,181,31,229,32,477,71,561,450,97,458,71,74,94,43,31,30,30,32,32,43,94,98,559,97,94,541,98,576,94],
        [558,97,330,253,225,32,197,269,161,31,165,305,43,545,527,512,86,489,229,525,82,559,450,97,542,98,97,98,82,98,98,94,31,32,32,43,94,448,75,559,97,543,488,512,86,525,82,485],
        [527,86,576,94,542,98,306,94,329,252,226,32,196,268,162,31,101,117,164,322,43,276,181,31,229,32,561,97,94,43,31,30,30,32,32,43,94,98,98,94,32,526,82,200,224,62,455,479],
        [448,75,180,478,71,345,388,356,410,65,199,62,232,32,62,65,65,75,71,75,556,97,574,94,479,446,76,487,512,86,529,82,233,199,410,118,133,428,60,388,346,65,356,386,65,225,62,409],
        [65,197,62,485,86,513,86,82,65,65,60,60,62,32,82,543,98,559,97,94,448,75,559,97,543,486,512,86,529,82,233,576,94,542,98,306,94,329,252,197,268,162,31,101,117,164,322,43],
        [276,181,31,561,97,94,43,31,30,30,43,32,43,94,82,98,94,42,31,478,71,448,75,168,479,71,455,75,558,97,576,94,559,97,543,488,512,86,487,527,86,484,542,98,306,94,329,252],
        [199,268,101,117,221,32,322,43,276,229,32,223,62,232,196,225,32,561,97,94,32,82,43,30,30,43,32,43,94,98,98,98,94,41,60,60,118,158,10,136,183,166,161,10,105,135,104,162],
        [10,117,268,30,200,253,116,269,30,231,32,224,62,526,82,198,306,43,322,43,276,330,43,545,561,575,94,489,528,82,511,86,233,196,252,32,43,32,82,98,94,94,43,32,30,43,32,30],
        [10,60,10,31,478,71,448,75,479,71,455,75,558,97,576,94,559,97,543,488,512,86,487,527,86,484,542,98,306,94,329,252,116,269,30,43,30,43,94,98,98,98,94,50,30,60,65,60],
        [382,137,432,65,103,119,134,159,182,31,51,183,166,223,231,32,198,234,118,220,20,525,82,511,86,197,252,32,160,31,165,268,31,306,43,322,43,276,330,43,545,561,575,94,253,222,32,233],
        [32,488,82,529,82,544,98,556,452,476,71,97,97,94,43,94,94,43,31,32,20,62,32,231,198,455,479,75,448,75,487,527,512,86,228,526,82,409,388,346,65,482,75,356,380,100,117,50],
        [132,161,51,181,434,65,450,75,453,75,485,86,514,86,541,98,558,97,577,94,543,98,559,97,94,51,50,50,65,65,65,86,82,86,540,98,574,94,527,510,85,559,544,513,577,98,489,525],
        [226,82,228,196,511,86,82,82,82,86,98,490,230,524,82,541,98,575,94,453,557,97,578,98,488,543,98,329,252,226,32,196,268,162,31,101,117,164,306,43,322,43,276,181,31,229,32,82],
        [43,31,30,30,32,32,43,94,98,97,82,84,576,94,452,558,97,322,94,329,252,226,32,196,268,162,31,101,117,164,306,43,276,181,31,229,32,525,82,545,514,98,490,82,84,94,43,31],
        [30,30,32,32,43,94,97,543,98,94,512,86,543,98,559,576,94,452,558,97,322,94,329,252,226,32,196,268,162,31,101,117,164,306,43,276,181,31,229,32,545,98,94,43,31,30,30,32],
        [32,43,94,97,94,556,97,574,94,479,448,75,458,182,476,71,346,102,133,380,50,388,356,410,65,434,65,485,86,511,86,529,345,65,450,75,457,75,559,97,543,487,524,82,86,98,94,86],
        [65,65,50,50,75,71,74,559,97,543,488,512,86,525,82,485,527,228,409,388,346,65,356,380,100,117,50,132,161,51,181,434,65,447,75,514,86,576,94,541,98,329,252,226,32,196,82,32],
        [43,94,51,50,50,65,65,65,86,82,86,98,98,94,32,526,82,512,86,200,527,82,487,86,542,98,576,94,543,98,559,456,448,75,477,71,453,479,75,558,97,322,94,329,252,306,43,268],
        [162,31,101,117,164,276,181,31,545,98,94,43,31,30,30,43,43,94,97,97,94,42,31,478,71,168,160,51,223,231,32,198,234,118,220,20,525,82,511,86,197,252,32,305,43,269,167,321],
        [43,277,329,43,346,102,133,380,50,388,356,410,65,489,86,544,98,557,452,450,75,97,97,94,65,65,50,50,51,43,31,43,32,20,62,32,231,198,455,448,75,481,71,185,167,346,102,133],
        [380,50,388,356,410,65,434,65,485,86,511,86,529,161,51,345,65,165,51,450,75,453,75,71,86,65,65,50,50,51,31,71,558,97,576,94,559,97,543,488,512,86,525,82,485,527,228,409],
        [388,346,65,167,51,184,31,51,65,86,82,86,98,98,94,32,526,82,512,86,200,527,82,487,86,542,98,576,94,458,479,71,557,97,545,98,559,453,448,75,185,481,71,329,252,306,43,268],
        [165,101,117,322,43,276,578,94,449,162,71,345,132,381,50,65,50,75,97,43,30,30,31,43,43,94,71,97,94,97,42,41,50,222,20,102,136,159,182,31,51,183,166,231,198,225,20,121],
        [135,120,226,20,101,252,30,160,31,165,268,31,306,43,322,43,276,330,43,545,561,575,94,197,253,133,30,229,32,20,43,32,94,94,43,31,30,20,50,20,32,526,82,512,86,527,82,487],
        [86,542,98,576,94,543,98,559,456,448,75,477,71,453,479,75,558,97,322,94,329,252,135,30,225,20,120,50,30,43,94,97,97,94,31,478,71,168,160,51,231,198,225,20,121,135,120,226],
        [20,101,252,30,305,43,269,100,253,30,166,322,43,276,330,43,545,561,575,94,457,480,71,447,75,185,164,161,31,268,31,43,31,71,97,94,94,43,31,30,43,30,20,50,20,32,526,82],
        [512,86,527,82,487,86,542,98,576,94,458,479,71,557,97,545,98,559,453,448,75,185,481,71,329,252,135,30,225,20,120,50,30,43,94,71,97,94,97,41,60,30,118,50,30,50,65,65],
        [65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,103,119,134,159,182,31,61,183,166,223,231,32,198,234,118,220,20,525,82,511,85,197,252,32,160,31,165,268,31,306],
        [43,322,43,276,330,43,545,561,575,94,253,222,32,233,32,488,82,529,82,544,98,556,452,476,71,97,97,94,43,94,94,43,31,32,20,52,32,231,198,455,479,76,448,76,487,527,512,85],
        [228,526,82,361,340,394,65,482,76,404,428,100,117,60,132,161,61,181,386,65,450,76,453,76,485,85,514,85,541,98,558,97,577,94,543,98,559,97,94,61,60,60,65,65,65,85,82,85],
        [540,98,574,94,527,510,86,559,544,513,577,98,489,525,226,82,228,196,511,85,82,82,82,85,98,490,230,524,82,541,98,575,94,453,557,97,578,98,488,543,98,329,252,226,32,196,268,162],
        [31,101,117,164,306,43,322,43,276,181,31,229,32,82,43,31,30,30,32,32,43,94,98,97,82,84,576,94,452,558,97,322,94,329,252,226,32,196,268,162,31,101,117,164,306,43,276,181],
        [31,229,32,525,82,545,514,98,490,82,84,94,43,31,30,30,32,32,43,94,97,543,98,94,512,85,543,98,559,576,94,452,558,97,322,94,329,252,226,32,196,268,162,31,101,117,164,306],
        [43,276,181,31,229,32,545,98,94,43,31,30,30,32,32,43,94,97,94,556,97,574,94,479,448,76,458,182,476,71,394,102,133,428,60,340,404,362,65,386,65,485,85,511,85,529,393,65],
        [450,76,457,76,559,97,543,487,524,82,85,98,94,85,65,65,60,60,76,71,74,559,97,543,488,512,85,525,82,485,527,228,361,340,394,65,404,428,100,117,60,132,161,61,181,386,65,447],
        [76,514,85,576,94,541,98,329,252,226,32,196,82,32,43,94,61,60,60,65,65,65,85,82,85,98,98,94,32,526,82,512,85,200,527,82,487,85,542,98,576,94,543,98,559,456,448,76],
        [477,71,453,479,76,558,97,322,94,329,252,306,43,268,162,31,101,117,164,276,181,31,545,98,94,43,31,30,30,43,43,94,97,97,94,42,31,478,71,168,160,61,223,231,32,198,234,118],
        [220,20,525,82,511,85,197,252,32,305,43,269,167,321,43,277,329,43,394,102,133,428,60,340,404,362,65,489,85,544,98,557,452,450,76,97,97,94,65,65,60,60,61,43,31,43,32,20],
        [52,32,231,198,455,448,76,481,71,185,167,394,102,133,428,60,340,404,362,65,386,65,485,85,511,85,529,161,61,393,65,165,61,450,76,453,76,71,85,65,65,60,60,61,31,71,558,97],
        [576,94,559,97,543,488,512,85,525,82,485,527,228,361,340,394,65,167,61,184,31,61,65,85,82,85,98,98,94,32,526,82,512,85,200,527,82,487,85,542,98,576,94,458,479,71,557,97],
        [545,98,559,453,448,76,185,481,71,329,252,306,43,268,165,101,117,322,43,276,578,94,449,162,71,393,132,429,60,65,60,76,97,43,30,30,31,43,43,94,71,97,94,97,42,41,60,222],
        [20,102,136,159,182,31,61,183,166,231,198,225,20,121,135,120,226,20,101,252,30,160,31,165,268,31,306,43,322,43,276,330,43,545,561,575,94,197,253,133,30,229,32,20,43,32,94,94],
        [43,31,30,20,60,20,32,526,82,512,85,527,82,487,85,542,98,576,94,543,98,559,456,448,76,477,71,453,479,76,558,97,322,94,329,252,135,30,225,20,120,60,30,43,94,97,97,94],
        [31,478,71,168,160,61,231,198,225,20,121,135,120,226,20,101,252,30,305,43,269,100,253,30,166,322,43,276,330,43,545,561,575,94,457,480,71,447,76,185,164,161,31,268,31,43,31,71],
        [97,94,94,43,31,30,43,30,20,60,20,32,526,82,512,85,527,82,487,85,542,98,576,94,458,479,71,557,97,545,98,559,453,448,76,185,481,71,329,252,135,30,225,20,120,60,30,43],
        [94,71,97,94,97,41,50,30,118,60,30,60,65,60,382,137,432,65,103,119,134,159,183,31,166,186,102,156,10,477,71,447,76,165,268,31,200,253,199,305,43,321,43,277,229,32,223,52],
        [329,43,234,198,524,82,574,94,455,479,71,76,558,97,542,486,527,82,512,85,577,94,559,478,450,71,458,71,74,97,98,98,94,32,52,43,32,43,32,31,10,61,31,183,166,223,230,32],
        [52,231,198,455,479,448,76,180,478,71,393,340,404,362,65,380,116,101,50,132,225,52,229,434,65,450,76,453,76,485,85,511,85,525,85,557,97,542,98,577,94,559,97,543,98,94,52,50],
        [50,65,65,65,76,71,76,556,97,574,94,479,446,75,487,527,85,512,85,543,560,449,577,97,457,477,162,71,180,447,76,71,71,76,97,458,182,476,71,557,97,575,94,485,541,98,578,97],
        [456,559,97,329,252,226,32,196,268,162,31,101,117,164,306,43,322,43,276,181,31,71,43,31,30,30,32,32,43,94,97,98,71,74,576,94,484,542,98,306,94,329,252,226,32,196,268,162],
        [31,101,117,164,322,43,276,181,31,229,32,477,71,561,450,97,458,71,74,94,43,31,30,30,32,32,43,94,98,559,97,94,541,98,576,94,558,97,330,253,225,32,197,269,161,31,165,305],
        [43,545,527,512,85,489,229,525,82,559,450,97,542,98,97,98,82,98,98,94,31,32,32,43,94,448,76,559,97,543,488,512,85,525,82,485,527,85,576,94,542,98,306,94,329,252,226,32],
        [196,268,162,31,101,117,164,322,43,276,181,31,229,32,561,97,94,43,31,30,30,32,32,43,94,98,98,94,32,526,82,200,224,52,455,479,448,76,180,478,71,393,340,404,362,65,199,52],
        [232,32,52,65,65,76,71,76,556,97,574,94,479,446,75,487,512,85,529,82,233,199,362,118,133,380,50,340,394,65,404,434,65,225,52,361,65,197,52,485,85,513,85,82,65,65,50,50],
        [52,32,82,543,98,559,97,94,448,76,559,97,543,486,512,85,529,82,233,576,94,542,98,306,94,329,252,197,268,162,31,101,117,164,322,43,276,181,31,561,97,94,43,31,30,30,43,32],
        [43,94,82,98,94,42,31,478,71,448,76,168,479,71,455,76,558,97,576,94,559,97,543,488,512,85,487,527,85,484,542,98,306,94,329,252,199,268,101,117,221,32,322,43,276,229,32,223],
        [52,232,196,225,32,561,97,94,32,82,43,30,30,43,32,43,94,98,98,98,94,41,50,50,118,158,10,136,183,166,161,10,105,135,104,162,10,117,268,30,200,253,116,269,30,231,32,224],
        [52,526,82,198,306,43,322,43,276,330,43,545,561,575,94,489,528,82,511,85,233,196,252,32,43,32,82,98,94,94,43,32,30,43,32,30,10,50,10,31,478,71,448,76,479,71,455,76],
        [558,97,576,94,559,97,543,488,512,85,487,527,85,484,542,98,306,94,329,252,116,269,30,43,30,43,94,98,98,98,94,60,30,50,65,65,358,408,65,509,86,428,63,432,385,65,430,137],
        [277,341,393,65,447,76,357,409,65,457,489,511,86,276,429,63,455,487,541,96,575,94,557,96,577,94,340,394,65,269,63,199,252,63,43,32,65,86,76,63,86,76,65,65,63,60,65,382],
        [137,103,119,50,222,20,134,101,252,30,122,168,305,43,269,100,253,30,183,31,166,322,43,276,330,43,545,558,96,578,94,541,486,562,96,94,98,94,94,43,31,30,43,31,30,30,50,118],
        [158,10,134,106,117,268,30,200,253,105,132,381,50,340,394,65,558,96,576,94,542,96,356,410,65,545,96,559,96,94,65,65,50,30,43,32,30,30,50,30,50,65,65,65,43,31,43,32],
        [43]]) p far inside
    revert hh
    decide +kernel


private theorem select_centers {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (a : α → γ) (b : β → γ) (shift : γ ↪ γ)
    (h : ∀ o, Fintype.card {i // a i = o} ≤ Fintype.card {i // b i = shift o}) :
    ∃ f : α ↪ β, ∀ i, b (f i) = shift (a i) := by
  classical
  let em (o : γ) : {i // a i = o} ↪ {i // b i = shift o} :=
    (Function.Embedding.nonempty_of_card_le (h o)).some
  let mid : (Σ o, {i // a i = o}) ↪ (Σ o, {i // b i = o}) :=
    Function.Embedding.sigmaMap shift em
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.toEmbedding.trans (mid.trans (Equiv.sigmaFiberEquiv b).toEmbedding), ?_⟩
  intro i
  exact (em (a i) ⟨i,rfl⟩).property

private theorem at_most_two {box : Fin 10 → Fin 3 → Fin 16}
    (far : ∀ i j, i ≠ j → 154 ≤ ∑ t, (Nat.dist (box i t).val (box j t).val + 1)^2) :
    let oct (i : Fin 10) : Fin 8 :=
      ⟨(box i 0).val/8 + 2*((box i 1).val/8) + 4*((box i 2).val/8), by
        have := (box i 0).isLt; have := (box i 1).isLt; have := (box i 2).isLt; omega⟩
    ∀ o, Fintype.card {i // oct i = o} ≤ 2 := by
  intro oct o
  let half (i : {j // oct j = o}) : Fin 2 :=
    ⟨(box i 0).val%8/4, by omega⟩
  have inj : Function.Injective half := by
    intro i j hh
    by_contra hne
    have hi := i.property
    have hj := j.property
    have ho := congrArg Fin.val (hi.trans hj.symm)
    have hx := congrArg Fin.val hh
    have closeX : ∀ a d : Fin 16, a.val/8 = d.val/8 → a.val%8/4 = d.val%8/4 →
        (Nat.dist a.val d.val+1)^2 ≤ 16 := by decide
    have closeYZ : ∀ a d : Fin 16, a.val/8 = d.val/8 → (Nat.dist a.val d.val+1)^2 ≤ 64 := by decide
    dsimp [oct] at ho
    dsimp [half] at hx
    have bounds (b : Fin 10) (t : Fin 3) := (box b t).isLt
    have e0 : (box i 0).val/8 = (box j 0).val/8 := by
      have := bounds i 0; have := bounds j 0; omega
    have e1 : (box i 1).val/8 = (box j 1).val/8 := by
      have := bounds i 1; have := bounds j 1; omega
    have e2 : (box i 2).val/8 = (box j 2).val/8 := by omega
    have hg := far i j (fun e => hne (Subtype.ext e))
    rw [Fin.sum_univ_three] at hg
    have c0 := closeX _ _ e0 hx
    have c1 := closeYZ _ _ e1
    have c2 := closeYZ _ _ e2
    omega
  simpa using Fintype.card_le_of_injective half inj

private theorem count_sum {α : Type*} [Fintype α] (oct : α → Fin 8) :
    ∑ o, Fintype.card {i // oct i = o} = Fintype.card α := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv oct)



set_option maxHeartbeats 200000000 in
set_option maxRecDepth 24000 in
private theorem sixteenth_grid_of_patterns
    (deny : ∀ pat ∈ ([[6,6,7,7],[3,3,5,5,6,6,7],[1,2,3,3,4,5,5,6,6],[1,1,2,2,4,4,7,7],[0,1,2,3,4,5,5,6,6,7],[0,1,2,3,3,4,4,5,6,7]] : List (List ℕ)), ∀ p : ℕ → ℕ,
      (∀ i j, i < j → j < pat.length →
        154 ≤ (Nat.dist (p (3*i)) (p (3*j))+1)^2 +
          (Nat.dist (p (3*i+1)) (p (3*j+1))+1)^2 +
          (Nat.dist (p (3*i+2)) (p (3*j+2))+1)^2) →
      (∀ q, q < 3*pat.length → 8 * (pat[q/3]! / 2^(q%3) % 2) ≤ p q ∧
        p q ≤ 8 * (pat[q/3]! / 2^(q%3) % 2) + 7) → False)
    (b : Fin 10 → Fin 3 → Fin 16) :
    ∃ i j, i ≠ j ∧ (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < 154 := by
  by_contra! far
  let oct (a : Fin 3 → Fin 16) : Fin 8 :=
    ⟨(a 0).val/8 + 2*((a 1).val/8) + 4*((a 2).val/8), by
      have := (a 0).isLt; have := (a 1).isLt; have := (a 2).isLt; omega⟩
  let cnt (o : Fin 8) : Fin 3 :=
    ⟨Fintype.card {i // oct (b i) = o}, Nat.lt_succ_of_le (at_most_two far o)⟩
  have total : ∑ o, (cnt o).val = 10 := by
    simpa [cnt] using count_sum (fun i => oct (b i))
  let num := (cnt 0).val+3*((cnt 1).val+3*((cnt 2).val+3*((cnt 3).val+
    3*((cnt 4).val+3*((cnt 5).val+3*((cnt 6).val+3*(cnt 7).val))))))
  have bounds := fun i => (cnt i).isLt
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ : (cnt 0).val<3 ∧ (cnt 1).val<3 ∧ (cnt 2).val<3 ∧ (cnt 3).val<3 ∧
      (cnt 4).val<3 ∧ (cnt 5).val<3 ∧ (cnt 6).val<3 ∧ (cnt 7).val<3 :=
    ⟨bounds _,bounds _,bounds _,bounds _,bounds _,bounds _,bounds _,bounds _⟩
  let idx : Fin 6561 := ⟨num, by dsimp [num]; omega⟩
  have digit (o : Fin 8) : idx.val/3^o.val%3 = (cnt o).val := by
    fin_cases o
    · change num / 1 % 3 = (cnt 0).val
      dsimp only [num]; omega
    · change num / 3 % 3 = (cnt 1).val
      dsimp only [num]; omega
    · change num / 9 % 3 = (cnt 2).val
      dsimp only [num]; omega
    · change num / 27 % 3 = (cnt 3).val
      dsimp only [num]; omega
    · change num / 81 % 3 = (cnt 4).val
      dsimp only [num]; omega
    · change num / 243 % 3 = (cnt 5).val
      dsimp only [num]; omega
    · change num / 729 % 3 = (cnt 6).val
      dsimp only [num]; omega
    · change num / 2187 % 3 = (cnt 7).val
      dsimp only [num]; omega
  let src (r : Fin 48) (o : Fin 8) : Fin 8 :=
    ⟨([16434824,14570689,11788826,9924691,6852524,4988389,2206526,342391,16362248,14498113,7070252,5206117,11571098,9706963,2279102,414967,16205392,12477122,13882393,10154123,6623092,2894822,4300093,571823,16096528,12368258,6804532,3076262,13700953,9972683,4408957,680687,15673952,8217412,13350953,5894413,10882802,3426262,8559803,1103263,15637664,8181124,10991666,3535126,13242089,5785549,8596091,1139551] : List ℕ)[r.val]! / 8^o.val % 8, Nat.mod_lt _ (by decide)⟩
  let pats : List (List ℕ) := [[6,6,7,7],[3,3,5,5,6,6,7],[1,2,3,3,4,5,5,6,6],[1,1,2,2,4,4,7,7],[0,1,2,3,4,5,5,6,6,7],[0,1,2,3,3,4,4,5,6,7]]
  let tag (u : Fin 46) := ([0,2,4,6,16,18,20,22,32,34,36,38,48,49,50,51,52,53,54,55,96,97,98,99,100,101,102,103,144,145,192,193,196,197,200,201,204,205,216,217,220,221,240,241,242,243] : List ℕ)[u.val]!
  let rot (u : Fin 46) : Fin 48 := ⟨tag u % 48, Nat.mod_lt _ (by decide)⟩
  let req (u : Fin 46) := ([5832,4185,2091,4560,4252,3388] : List ℕ)[tag u/48]!
  let pat (u : Fin 46) := pats[tag u/48]!
  have shape : ∀ u, pat u ∈ pats := by decide +kernel
  have demand : ∀ (u : Fin 46) (o : Fin 8),
      Fintype.card {i : Fin (pat u).length // (pat u)[i.val]! % 8 = o.val} = req u/3^o.val%3 := by
    decide +kernel
  have cover : ∀ x : Fin 6561, (∑ o : Fin 8, x.val/3^o.val%3) = 10 →
      ∃ u : Fin 46, ∀ o : Fin 8, req u/3^o.val%3 ≤ x.val/3^(src (rot u) o).val%3 := by
    decide +kernel
  obtain ⟨u,hu⟩ := cover idx (by simpa only [digit] using total)
  let r := rot u
  let desired (i : Fin (pat u).length) : Fin 8 := ⟨(pat u)[i.val]! % 8, Nat.mod_lt _ (by decide)⟩
  have inj : ∀ v : Fin 48, Function.Injective (src v) := by
    change ∀ v a d, src v a = src v d → a = d
    decide +kernel
  have need (o : Fin 8) : Fintype.card {i // desired i = o} ≤ Fintype.card {j // oct (b j) = src r o} := by
    have eqcard : Fintype.card {i // desired i = o} =
        Fintype.card {i : Fin (pat u).length // (pat u)[i.val]! % 8 = o.val} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Fin.ext_iff)
    rw [eqcard,demand]
    exact (hu o).trans_eq (digit (src r o))
  obtain ⟨sel,hsel⟩ := select_centers desired (fun i => oct (b i)) ⟨src r,inj r⟩ need
  let perm : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
  let ax (v : Fin 48) := perm ⟨v.val/8, (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).2 v.isLt⟩
  let bit (v : Fin 48) (t : Fin 3) := decide (v.val/2^t.val%2 = 1)
  let flip (rev : Bool) (a : Fin 16) : Fin 16 := if rev then ⟨15-a.val, lt_of_le_of_lt (Nat.sub_le _ _) (by decide : 15 < 16)⟩ else a
  have flipdist : ∀ f a d, Nat.dist (flip f a).val (flip f d).val = Nat.dist a.val d.val := by decide
  have octbit (x : Fin 3 → Fin 16) (t : Fin 3) :
      (oct x).val/2^t.val%2 = (x t).val/8 := by
    have := (x 0).isLt; have := (x 1).isLt; have := (x 2).isLt
    fin_cases t
    · change ((x 0).val/8 + 2*((x 1).val/8) + 4*((x 2).val/8)) / 1 % 2 = (x 0).val/8
      omega
    · change ((x 0).val/8 + 2*((x 1).val/8) + 4*((x 2).val/8)) / 2 % 2 = (x 1).val/8
      omega
    · change ((x 0).val/8 + 2*((x 1).val/8) + 4*((x 2).val/8)) / 4 % 2 = (x 2).val/8
      omega
  have srcbit : ∀ v o t, (src v o).val/2^(ax v t).val%2 =
      if bit v t then 1-(o.val/2^t.val%2) else o.val/2^t.val%2 := by decide +kernel
  have fliprange : ∀ (f : Bool) (a : Fin 16) (n : Fin 2),
      a.val/8 = (if f then 1-n.val else n.val) →
      8*n.val ≤ (flip f a).val ∧ (flip f a).val ≤ 8*n.val+7 := by decide
  let cell (i : Fin (pat u).length) (t : Fin 3) := flip (bit r t) (b (sel i) (ax r t))
  have raw : ∀ (v : Fin 46) (i : Fin (pat v).length), (pat v)[i.val]! < 8 := by decide +kernel
  have cellrange (i : Fin (pat u).length) (t : Fin 3) :
      8*((pat u)[i.val]! / 2^t.val%2) ≤ (cell i t).val ∧
      (cell i t).val ≤ 8*((pat u)[i.val]! / 2^t.val%2)+7 := by
    have ho := congrArg Fin.val (hsel i)
    change (oct (b (sel i))).val = (src r (desired i)).val at ho
    have hh := srcbit r (desired i) t
    rw [← ho,octbit] at hh
    have hd : (desired i).val = (pat u)[i.val]! := Nat.mod_eq_of_lt (raw u i)
    rw [hd] at hh
    exact fliprange _ _ ⟨(pat u)[i.val]! / 2^t.val % 2,Nat.mod_lt _ (by decide)⟩ hh
  have reorder (v : Fin 6) (f : Fin 3 → ℕ) : ∑ t, f (perm v t) = ∑ t, f t := by
    fin_cases v <;> simp [perm,Fin.sum_univ_three] <;> omega
  have cellfar (i j : Fin (pat u).length) (hij : i ≠ j) :
      154 ≤ ∑ t, (Nat.dist (cell i t).val (cell j t).val + 1)^2 := by
    simp only [cell,flipdist]
    exact (far _ _ (sel.injective.ne hij)).trans_eq (reorder _ (fun t =>
      (Nat.dist (b (sel i) t).val (b (sel j) t).val + 1)^2)).symm
  let p (q : ℕ) := if h : q/3 < (pat u).length then (cell ⟨q/3,h⟩ ⟨q%3,Nat.mod_lt _ (by decide)⟩).val else 0
  have atcell (i : Fin (pat u).length) (t : Fin 3) : p (3*i.val+t.val) = (cell i t).val := by
    have d : (3*i.val+t.val)/3 = i.val := by omega
    have m : (3*i.val+t.val)%3 = t.val := by omega
    simp [p,d,m]
  apply deny (pat u) (shape u) p
  · intro i j hij hj
    let a : Fin (pat u).length := ⟨i, by omega⟩
    let d : Fin (pat u).length := ⟨j,hj⟩
    have hf := cellfar a d (Fin.ne_of_val_ne (Nat.ne_of_lt hij))
    rw [Fin.sum_univ_three] at hf
    have eq0 (k : Fin (pat u).length) : p (3*k.val) = (cell k 0).val := by simpa using atcell k 0
    simpa only [← eq0,← atcell,Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 by decide,a,d] using hf
  · intro q hq
    let i : Fin (pat u).length := ⟨q/3,by omega⟩
    let t : Fin 3 := ⟨q%3,Nat.mod_lt _ (by decide)⟩
    simpa [p,i,t,show q / 3 < (pat u).length by omega] using cellrange i t

/-- The sixteen-by-sixteen-by-sixteen grid excludes ten centers at volume twelve. -/
theorem no_ten_at_twelve : ¬ Packable ((12 : ℝ) ^ (1/3 : ℝ)) 10 := by
  intro h
  have he : (12 : ℝ) ^ (1/3 : ℝ) ≤ 1 + 128943/100000 :=
    edge_le_one_add (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b,hb⟩ := packing_cells (g := 16) (W := 128943/100000) (by decide) (by norm_num) he h
  obtain ⟨i,j,hij,hclose⟩ := sixteenth_grid_of_patterns interval_patterns b
  have hcast : (∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2)) ≤ 153 := by
    exact_mod_cast (by omega :
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) ≤ 153)
  have limit : (128943/100000 : ℝ)^2 * 153 < 256 := by norm_num
  have lower : 256 ≤ (128943/100000 : ℝ)^2 *
      ∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2) := by
    simpa only [Nat.cast_ofNat, show (16 : ℝ)^2 = 256 by norm_num] using hb i j hij
  exact limit.not_ge (lower.trans (mul_le_mul_of_nonneg_left hcast (sq_nonneg _)))

/-- Nine centers attain the maximum at volume twelve. -/
theorem exact_at_twelve : a 12 = data.getD 11 0 := by
  apply value_of_attained_bound (table_packable 12 (by decide) (by decide))
  intro k hk
  change k ≤ 9
  by_contra! hlarge
  exact no_ten_at_twelve (packable_mono (by decide : 12 ≤ 12) (by omega) hk)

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
def H1 : Prop := ∀ v ∈ ([13, 14, 17, 18] : List ℕ),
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
  by_cases h12 : n = 12
  · subst n; exact exact_at_twelve
  have intervals : ∀ i : Fin 22, ∃ j : Fin 35, i.val + 13 ≤ j.val ∧
      data.getD (i.val + 12) 0 = data.getD (j.val - 1) 0 ∧
      (j.val ∈ ([13, 14, 17, 18] : List ℕ) ∨
       j.val ∈ ([20, 22, 24, 25, 26, 30, 33, 34] : List ℕ)) := by decide
  obtain ⟨j, hnj, hcount, hcase⟩ := intervals ⟨n - 13, by omega⟩
  change n - 13 + 13 ≤ j.val at hnj
  change data.getD (n - 13 + 12) 0 = data.getD (j.val - 1) 0 at hcount
  rw [show n - 13 + 12 = n - 1 by omega] at hcount
  have excluded : ¬ Packable ((j.val : ℝ) ^ (1 / 3 : ℝ)) (data.getD (j.val - 1) 0 + 1) :=
    hcase.elim (small _) (large _)
  apply value_of_attained_bound (table_packable n hn hN)
  intro k hk
  by_contra h
  exact excluded (packable_mono (by omega : n ≤ j.val) (by omega) hk)

end OMA.R_oeis_a084824_R2
