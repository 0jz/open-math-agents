import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R8.H2.R2.H1`: Localizing marked four-point secants into four vertical strips

We prove `OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2.H1`: given `δ > 0`, every sufficiently large
five-free planar point set `S` with a marked subset `T ⊆ S` and a family `A` of at least
`δ * |S| ^ 2` four-point lines each meeting `T` yields four `x`-separated subsets
`B : Fin 4 → Finset ℝ²` of `S` with `B j ⊆ T` for some `j : Fin 4` and a set `E : Finset (ℝ × ℝ)`
of at least `ε * |S| ^ 2` non-vertical lines `y = m * x + c` meeting all four strips `B i`.

## Proof outline
1. **Vertical multiplicity bound (`vertical_card_le_four`)**: Because `NonCollinearFor 5 (S : Set ℝ²)`,
   at most `4` points of `S` can share any single `x`-coordinate.
2. **Ordered `x`-blocks**: Order the distinct `x`-coordinates `X = S.image (· 0)` via
   `ord = X.orderEmbOfFin rfl` (`r = X.card ≤ S.card`). Fix `M = ⌈128 / δ⌉₊ + 1` and
   `q = r / M + 1`, and partition `S` into `M` consecutive `x`-blocks `block b` (`b : Fin M`).
   Distinct blocks are strictly separated in `x`-coordinate (`b₁ < b₂ → p 0 < p' 0`), and every
   block has cardinality at most `4 * q`.
3. **Removing same-block lines**: Any line in `A` with two points of `S` in the same `block b` is
   determined by that pair, so at most `16 * M * q ^ 2` lines in `A` have two points in a common
   block. For `S.card ≥ M`, `M * q ≤ 2 * S.card` and `64 / M ≤ δ / 2`, leaving a subfamily
   `A_good ⊆ A` of size at least `(δ / 2) * S.card ^ 2` whose four points in `S` lie in four
   strictly increasing blocks `bs : Fin 4 → Fin M`.
4. **Non-vertical equations and pigeonhole**: Every `L ∈ A_good` has strictly increasing
   `x`-coordinates on its four points, so `L` has a unique slope-intercept equation
   `p 1 = m * p 0 + c`, and contains a marked point in `T` at one of the four block indices
   `j : Fin 4`. Pigeonholing `A_good` over `(bs, j) ∈ (Fin 4 → Fin M) × Fin 4` (size `4 * M ^ 4`)
   produces a non-empty class `A'` of size at least `(δ / (8 * M ^ 4)) * S.card ^ 2`, yielding
   `B i` (intersected with `T` at `i = j`) and `E = A'.image lineParams` with `|E| = |A'|`.
-/

namespace Erdos101VerticalStripLocalization

open EuclideanGeometry
open scoped Classical Finset BigOperators
open OMA.R_Erdos101_erdos_101_R1 (four_points line_through)

/-- In a five-free planar set, at most four points can share the same `x`-coordinate. -/
lemma vertical_card_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²)) (x : ℝ) :
    (S.filter (fun p => p 0 = x)).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (S.filter (fun p => p 0 = x)).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h5
  have hUS : U ⊆ S := hUsub.trans (Finset.filter_subset _ _)
  have hU_x : ∀ p ∈ U, p 0 = x := fun p hp => (Finset.mem_filter.mp (hUsub hp)).2
  have hU_col : Collinear ℝ (U : Set ℝ²) := by
    have hgt1 : 1 < U.card := by omega
    obtain ⟨p₀, hp₀U, p₁, hp₁U, hne⟩ := Finset.one_lt_card.mp hgt1
    have hyne : p₁ 1 - p₀ 1 ≠ 0 := by
      intro h0
      apply hne
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]
        exact (hU_x p₀ hp₀U).trans (hU_x p₁ hp₁U).symm
      · simp only [Fin.mk_one, Fin.isValue]
        linarith
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p₀, p₁ - p₀, fun p hp => ?_⟩
    refine ⟨(p 1 - p₀ 1) / (p₁ 1 - p₀ 1), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, hU_x p hp, hU_x p₀ hp₀U, hU_x p₁ hp₁U]
      ring
    · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      field_simp [hyne]
      ring
  exact hnc (U : Set ℝ²) (Finset.coe_subset.mpr hUS) U.finite_toSet
    (by rw [Set.ncard_coe_finset, hUcard]) hU_col

/-- Non-vertical line equation in `ℝ²`: when `a 0 ≠ b 0`, membership in `line[ℝ, a, b]` is
equivalent to `p 1 = m * p 0 + c`. -/
lemma mem_line_iff_slope_intercept {a b : ℝ²} (habx : a 0 ≠ b 0) :
    let m : ℝ := (b 1 - a 1) / (b 0 - a 0)
    let c : ℝ := a 1 - m * a 0
    ∀ p : ℝ², p ∈ line[ℝ, a, b] ↔ p 1 = m * p 0 + c := by
  intro m c p
  have hdx : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr habx.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    dsimp only [m, c]
    field_simp [hdx]
    ring
  · intro hp
    refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hdx]
      ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [hp]
      dsimp only [m, c]
      field_simp [hdx]
      ring

/-- Main proof of `OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2.H1`. -/
theorem main_proof : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2.H1 := by
  intro δ hδ
  let M : ℕ := ⌈128 / δ⌉₊ + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_lb : 128 / δ ≤ (M : ℝ) := by
    calc
      128 / δ ≤ (⌈128 / δ⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
  let ε : ℝ := δ / (8 * (M : ℝ) ^ 4)
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, M, ?_⟩
  intro S T A hSN hTS hnc hA_card hA_props
  have hS_pos : 0 < S.card := lt_of_lt_of_le hM_pos hSN
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp hS_pos
  let X : Finset ℝ := S.image (fun p => p 0)
  have hX_nonempty : X.Nonempty := hS_nonempty.image _
  let r : ℕ := X.card
  have hr_pos : 0 < r := Finset.card_pos.mpr hX_nonempty
  have hr_le_S : r ≤ S.card := Finset.card_image_le
  let ord : Fin r ↪o ℝ := X.orderEmbOfFin rfl
  let q : ℕ := r / M + 1
  have hq_pos : 0 < q := Nat.succ_pos _
  have hr_lt_Mq : r < M * q := by
    have hdm := Nat.div_add_mod r M
    have hml := Nat.mod_lt r hM_pos
    dsimp only [q]
    rw [mul_add, mul_one]
    omega
  have hx_exists : ∀ p ∈ S, ∃ idx : Fin r, ord idx = p 0 := by
    intro p hp
    have hpX : p 0 ∈ (X : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp)
    rw [← Finset.range_orderEmbOfFin X rfl] at hpX
    exact hpX
  let xIdx : ℝ² → Fin r := fun p =>
    if h : ∃ idx : Fin r, ord idx = p 0 then h.choose else ⟨0, hr_pos⟩
  have hord_xIdx : ∀ p ∈ S, ord (xIdx p) = p 0 := by
    intro p hp
    dsimp only [xIdx]
    rw [dif_pos (hx_exists p hp)]
    exact (hx_exists p hp).choose_spec
  let blkIdx : ℝ² → Fin M := fun p =>
    ⟨(xIdx p).val / q, Nat.div_lt_of_lt_mul (lt_trans (xIdx p).isLt (by rw [mul_comm]; exact hr_lt_Mq))⟩
  let block : Fin M → Finset ℝ² := fun b => S.filter (fun p => blkIdx p = b)
  have hblock_sub : ∀ b : Fin M, block b ⊆ S := fun b => Finset.filter_subset _ _
  have hblock_sep : ∀ b₁ b₂ : Fin M, b₁ < b₂ → ∀ p ∈ block b₁, ∀ p' ∈ block b₂, p 0 < p' 0 := by
    intro b₁ b₂ hlt p hp p' hp'
    obtain ⟨hpS, hpb₁⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp'S, hp'b₂⟩ := Finset.mem_filter.mp hp'
    have hdiv_lt : (xIdx p).val / q < (xIdx p').val / q := by
      have h1 : (xIdx p).val / q = b₁.val := congrArg Fin.val hpb₁
      have h2 : (xIdx p').val / q = b₂.val := congrArg Fin.val hp'b₂
      rw [h1, h2]
      exact hlt
    have hidx_lt : xIdx p < xIdx p' := by
      by_contra hle
      have hle' : (xIdx p').val ≤ (xIdx p).val := not_lt.mp hle
      exact (not_lt.mpr (Nat.div_le_div_right hle')) hdiv_lt
    rw [← hord_xIdx p hpS, ← hord_xIdx p' hp'S]
    exact ord.strictMono hidx_lt
  have hblock_card : ∀ b : Fin M, (block b).card ≤ 4 * q := by
    intro b
    let idxs : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => i.val / q = b.val)
    have hidxs_card : idxs.card ≤ q := by
      have hinj : Set.InjOn (fun i : Fin r => i.val - b.val * q) (idxs : Set (Fin r)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁.val / q = b.val := (Finset.mem_filter.mp hi₁).2
        have h2 : i₂.val / q = b.val := (Finset.mem_filter.mp hi₂).2
        have hlo1 : b.val * q ≤ i₁.val := by
          rw [← h1, mul_comm]; exact Nat.mul_div_le i₁.val q
        have hlo2 : b.val * q ≤ i₂.val := by
          rw [← h2, mul_comm]; exact Nat.mul_div_le i₂.val q
        apply Fin.ext
        dsimp only at heq
        omega
      have himg : idxs.image (fun i : Fin r => i.val - b.val * q) ⊆ Finset.range q := by
        intro t ht
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
        have h1 : i.val / q = b.val := (Finset.mem_filter.mp hi).2
        have hdm := Nat.div_add_mod i.val q
        have hml := Nat.mod_lt i.val hq_pos
        rw [h1, mul_comm q b.val] at hdm
        rw [Finset.mem_range]
        omega
      calc
        idxs.card = (idxs.image (fun i : Fin r => i.val - b.val * q)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range q).card := Finset.card_le_card himg
        _ = q := Finset.card_range q
    have hsub_b : block b ⊆ idxs.biUnion (fun i => S.filter (fun p => p 0 = ord i)) := by
      intro p hp
      obtain ⟨hpS, hpb⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_biUnion.mpr ⟨xIdx p, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val hpb⟩
      · exact Finset.mem_filter.mpr ⟨hpS, (hord_xIdx p hpS).symm⟩
    calc
      (block b).card ≤ (idxs.biUnion (fun i => S.filter (fun p => p 0 = ord i))).card :=
        Finset.card_le_card hsub_b
      _ ≤ ∑ i ∈ idxs, (S.filter (fun p => p 0 = ord i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ idxs, 4 := Finset.sum_le_sum (fun i _ => vertical_card_le_four hnc (ord i))
      _ = 4 * idxs.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * q := Nat.mul_le_mul_left 4 hidxs_card
  -- Step 2: Discard lines having two points of S in the same x-block.
  let sameBlockLines : Finset (AffineSubspace ℝ ℝ²) :=
    (Finset.univ : Finset (Fin M)).biUnion
      (fun b => (block b ×ˢ block b).image (fun u => line[ℝ, u.1, u.2]))
  have hsame_card_nat : sameBlockLines.card ≤ 16 * M * q ^ 2 := by
    calc
      sameBlockLines.card ≤
          ∑ b : Fin M, ((block b ×ˢ block b).image (fun u => line[ℝ, u.1, u.2])).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ b : Fin M, (block b ×ˢ block b).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ∑ b : Fin M, (block b).card * (block b).card :=
        Finset.sum_congr rfl (fun b _ => Finset.card_product _ _)
      _ ≤ ∑ _b : Fin M, (4 * q) * (4 * q) :=
        Finset.sum_le_sum (fun b _ => Nat.mul_le_mul (hblock_card b) (hblock_card b))
      _ = M * ((4 * q) * (4 * q)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = 16 * M * q ^ 2 := by ring
  have hMq_le_2S : M * q ≤ 2 * S.card := by
    have h1 : M * (r / M) ≤ r := Nat.mul_div_le r M
    dsimp only [q]
    rw [mul_add, mul_one]
    omega
  have hsame_card_real : (sameBlockLines.card : ℝ) ≤ (δ / 2) * (S.card : ℝ) ^ 2 := by
    have h1_nat : M * sameBlockLines.card ≤ 64 * S.card ^ 2 := by
      calc
        M * sameBlockLines.card ≤ M * (16 * M * q ^ 2) := Nat.mul_le_mul_left M hsame_card_nat
        _ = 16 * (M * q) ^ 2 := by ring
        _ ≤ 16 * (2 * S.card) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hMq_le_2S 2)
        _ = 64 * S.card ^ 2 := by ring
    have h1_r : (M : ℝ) * (sameBlockLines.card : ℝ) ≤ 64 * (S.card : ℝ) ^ 2 := by
      exact_mod_cast h1_nat
    have h64 : (64 : ℝ) ≤ (δ / 2) * (M : ℝ) := by
      have h128 : (128 : ℝ) ≤ (M : ℝ) * δ := (div_le_iff₀ hδ).mp hM_lb
      linarith
    have hS2_nn : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
    have h2_r : (M : ℝ) * (sameBlockLines.card : ℝ) ≤ (M : ℝ) * ((δ / 2) * (S.card : ℝ) ^ 2) := by
      calc
        (M : ℝ) * (sameBlockLines.card : ℝ) ≤ 64 * (S.card : ℝ) ^ 2 := h1_r
        _ ≤ ((δ / 2) * (M : ℝ)) * (S.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h64 hS2_nn
        _ = (M : ℝ) * ((δ / 2) * (S.card : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_left h2_r hM_real_pos
  let Agood : Finset (AffineSubspace ℝ ℝ²) := A \ sameBlockLines
  have hAgood_card : (δ / 2) * (S.card : ℝ) ^ 2 ≤ (Agood.card : ℝ) := by
    have hsub_card : A.card ≤ Agood.card + sameBlockLines.card := by
      have h1 : A ⊆ Agood ∪ sameBlockLines := by
        intro L hL
        by_cases hs : L ∈ sameBlockLines
        · exact Finset.mem_union_right _ hs
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL, hs⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have hsub_r : (A.card : ℝ) ≤ (Agood.card : ℝ) + (sameBlockLines.card : ℝ) := by
      exact_mod_cast hsub_card
    linarith
  -- Step 3: On every L ∈ Agood, extract 4 strictly increasing blocks, marked index j, and (m, c).
  have hgood_blk_inj : ∀ L ∈ Agood,
      Set.InjOn blkIdx ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    intro L hL p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    obtain ⟨hLA, hLnot⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hp₁S, hp₁L⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂S, hp₂L⟩ := Finset.mem_filter.mp hp₂
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hA_props L hLA).1
    have hLeq : line[ℝ, p₁, p₂] = L := line_through hL4 hp₁L hp₂L hne
    apply hLnot
    refine Finset.mem_biUnion.mpr ⟨blkIdx p₁, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_product.mpr ?_, hLeq⟩
    exact ⟨Finset.mem_filter.mpr ⟨hp₁S, rfl⟩, Finset.mem_filter.mpr ⟨hp₂S, heq.symm⟩⟩
  have hgood_spec : ∀ L ∈ Agood,
      ∃ (bs : Fin 4 → Fin M) (j : Fin 4) (mc : ℝ × ℝ),
        StrictMono bs ∧
        (∀ i : Fin 4, ∃ p ∈ block (bs i), p ∈ L) ∧
        (∃ p ∈ block (bs j) ∩ T, p ∈ L) ∧
        (∀ p : ℝ², p ∈ L ↔ p 1 = mc.1 * p 0 + mc.2) := by
    intro L hL
    obtain ⟨hLA, _⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hL4, pT, hpTT, hpTL⟩ := hA_props L hLA
    let PL : Finset ℝ² := S.filter (fun p => p ∈ L)
    have hPL_card : PL.card = 4 := four_points hL4
    let BL : Finset (Fin M) := PL.image blkIdx
    have hBL_card : BL.card = 4 := by
      rw [Finset.card_image_of_injOn (hgood_blk_inj L hL), hPL_card]
    let bsEmb : Fin 4 ↪o Fin M := BL.orderEmbOfFin hBL_card
    have hpt_at : ∀ i : Fin 4, ∃ p ∈ block (bsEmb i), p ∈ L := by
      intro i
      have hiBL : bsEmb i ∈ BL := Finset.orderEmbOfFin_mem BL hBL_card i
      obtain ⟨p, hpPL, hpb⟩ := Finset.mem_image.mp hiBL
      obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hpPL
      exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hpb⟩, hpL⟩
    have hpT_BL : blkIdx pT ∈ (BL : Set (Fin M)) := by
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨pT, ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨hTS hpTT, hpTL⟩
    rw [← Finset.range_orderEmbOfFin BL hBL_card] at hpT_BL
    obtain ⟨j, hj⟩ := hpT_BL
    have hj_wit : ∃ p ∈ block (bsEmb j) ∩ T, p ∈ L :=
      ⟨pT, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hTS hpTT, hj.symm⟩, hpTT⟩, hpTL⟩
    obtain ⟨p₀, hp₀_blk, hp₀L⟩ := hpt_at 0
    obtain ⟨p₁, hp₁_blk, hp₁L⟩ := hpt_at 1
    have hlt01 : p₀ 0 < p₁ 0 :=
      hblock_sep (bsEmb 0) (bsEmb 1) (bsEmb.strictMono (by decide)) p₀ hp₀_blk p₁ hp₁_blk
    have hxne : p₀ 0 ≠ p₁ 0 := ne_of_lt hlt01
    have hpne : p₀ ≠ p₁ := fun h => hxne (congrArg (fun p : ℝ² => p 0) h)
    have hLeq : line[ℝ, p₀, p₁] = L := line_through hL4 hp₀L hp₁L hpne
    let m : ℝ := (p₁ 1 - p₀ 1) / (p₁ 0 - p₀ 0)
    let c : ℝ := p₀ 1 - m * p₀ 0
    refine ⟨bsEmb, j, (m, c), bsEmb.strictMono, hpt_at, hj_wit, ?_⟩
    intro p
    rw [← hLeq]
    exact mem_line_iff_slope_intercept hxne p
  -- Step 4: Pigeonhole over K = (Fin 4 → Fin M) × Fin 4.
  let K := (Fin 4 → Fin M) × Fin 4
  have hK_card : Fintype.card K = 4 * M ^ 4 := by
    dsimp only [K]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]
  let sig : AffineSubspace ℝ ℝ² → K := fun L =>
    if h : L ∈ Agood then
      ((hgood_spec L h).choose, (hgood_spec L h).choose_spec.choose)
    else (fun _ => ⟨0, hM_pos⟩, 0)
  let lineParams : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L =>
    if h : L ∈ Agood then
      (hgood_spec L h).choose_spec.choose_spec.choose
    else (0, 0)
  have hK_nonempty : (Finset.univ : Finset K).Nonempty :=
    ⟨(fun _ => ⟨0, hM_pos⟩, 0), Finset.mem_univ _⟩
  obtain ⟨⟨bs, j⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset K)
    (fun k => (Agood.filter (fun L => sig L = k)).card) hK_nonempty
  let A' : Finset (AffineSubspace ℝ ℝ²) := Agood.filter (fun L => sig L = (bs, j))
  have hAgood_le_A' : Agood.card ≤ (4 * M ^ 4) * A'.card := by
    calc
      Agood.card = ∑ k ∈ (Finset.univ : Finset K), (Agood.filter (fun L => sig L = k)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _k ∈ (Finset.univ : Finset K), A'.card :=
        Finset.sum_le_sum (fun k hk => hmax k hk)
      _ = (Fintype.card K) * A'.card := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (4 * M ^ 4) * A'.card := by rw [hK_card]
  have hA'_pos : 0 < A'.card := by
    have hAgood_pos_r : (0 : ℝ) < (Agood.card : ℝ) := by
      have hS2_pos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
      have hhalf_pos : (0 : ℝ) < δ / 2 := by positivity
      exact lt_of_lt_of_le (mul_pos hhalf_pos hS2_pos) hAgood_card
    have hAgood_pos : 0 < Agood.card := Nat.cast_pos.mp hAgood_pos_r
    by_contra h0
    have hA'0 : A'.card = 0 := by omega
    rw [hA'0, mul_zero] at hAgood_le_A'
    omega
  obtain ⟨L₀, hL₀A'⟩ := Finset.card_pos.mp hA'_pos
  obtain ⟨hL₀good, hL₀sig⟩ := Finset.mem_filter.mp hL₀A'
  have hbs_mono : StrictMono bs := by
    have hspec₀ := (hgood_spec L₀ hL₀good).choose_spec.choose_spec.choose_spec
    have hbs_eq : (hgood_spec L₀ hL₀good).choose = bs := by
      have h1 := congrArg Prod.fst hL₀sig
      dsimp only [sig] at h1
      rw [dif_pos hL₀good] at h1
      exact h1
    rw [← hbs_eq]
    exact hspec₀.1
  let B : Fin 4 → Finset ℝ² := fun i =>
    if i = j then block (bs i) ∩ T else block (bs i)
  let E : Finset (ℝ × ℝ) := A'.image lineParams
  have hparams_inj : Set.InjOn lineParams (A' : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have h1good : L₁ ∈ Agood := (Finset.mem_filter.mp hL₁).1
    have h2good : L₂ ∈ Agood := (Finset.mem_filter.mp hL₂).1
    have hiff1 := (hgood_spec L₁ h1good).choose_spec.choose_spec.choose_spec.2.2.2
    have hiff2 := (hgood_spec L₂ h2good).choose_spec.choose_spec.choose_spec.2.2.2
    dsimp only [lineParams] at heq
    rw [dif_pos h1good, dif_pos h2good] at heq
    ext p
    rw [hiff1 p, hiff2 p, heq]
  have hE_card_eq : E.card = A'.card := Finset.card_image_of_injOn hparams_inj
  have hE_card_lb : ε * (S.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    rw [hE_card_eq]
    have hle_r : (Agood.card : ℝ) ≤ (4 * (M : ℝ) ^ 4) * (A'.card : ℝ) := by
      exact_mod_cast hAgood_le_A'
    have h4M4_pos : (0 : ℝ) < 4 * (M : ℝ) ^ 4 := by positivity
    have h1 : (δ / 2) * (S.card : ℝ) ^ 2 ≤ (4 * (M : ℝ) ^ 4) * (A'.card : ℝ) :=
      hAgood_card.trans hle_r
    have h2 : (4 * (M : ℝ) ^ 4) * (ε * (S.card : ℝ) ^ 2) = (δ / 2) * (S.card : ℝ) ^ 2 := by
      dsimp only [ε]
      field_simp [hM_real_pos.ne']
      ring
    exact le_of_mul_le_mul_left (h2.symm ▸ h1) h4M4_pos
  refine ⟨B, j, E, ?_, ?_, ?_, hE_card_lb, ?_⟩
  · intro i
    dsimp only [B]
    split_ifs
    · exact Finset.inter_subset_left.trans (hblock_sub (bs i))
    · exact hblock_sub (bs i)
  · dsimp only [B]
    rw [if_pos rfl]
    exact Finset.inter_subset_right
  · intro i k hik p hp p' hp'
    have hp_blk : p ∈ block (bs i) := by
      dsimp only [B] at hp
      split_ifs at hp
      · exact (Finset.mem_inter.mp hp).1
      · exact hp
    have hp'_blk : p' ∈ block (bs k) := by
      dsimp only [B] at hp'
      split_ifs at hp'
      · exact (Finset.mem_inter.mp hp').1
      · exact hp'
    exact hblock_sep (bs i) (bs k) (hbs_mono hik) p hp_blk p' hp'_blk
  · intro e he i
    obtain ⟨L, hLA', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hLgood, hLsig⟩ := Finset.mem_filter.mp hLA'
    have hbs_eq : (hgood_spec L hLgood).choose = bs := by
      have h1 := congrArg Prod.fst hLsig
      dsimp only [sig] at h1
      rw [dif_pos hLgood] at h1
      exact h1
    have hj_eq : (hgood_spec L hLgood).choose_spec.choose = j := by
      have h2 := congrArg Prod.snd hLsig
      dsimp only [sig] at h2
      rw [dif_pos hLgood] at h2
      exact h2
    have hspec := (hgood_spec L hLgood).choose_spec.choose_spec.choose_spec
    have hpar_eq : lineParams L = (hgood_spec L hLgood).choose_spec.choose_spec.choose := by
      dsimp only [lineParams]
      rw [dif_pos hLgood]
    rw [hpar_eq]
    dsimp only [B]
    split_ifs with hij
    · subst hij
      obtain ⟨p, hp_mem, hpL⟩ := hspec.2.2.1
      rw [hj_eq] at hp_mem
      rw [hbs_eq] at hp_mem
      exact ⟨p, hp_mem, (hspec.2.2.2 p).mp hpL⟩
    · obtain ⟨p, hp_mem, hpL⟩ := hspec.2.1 i
      rw [hbs_eq] at hp_mem
      exact ⟨p, hp_mem, (hspec.2.2.2 p).mp hpL⟩

end Erdos101VerticalStripLocalization

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2.H1 :=
  Erdos101VerticalStripLocalization.main_proof
