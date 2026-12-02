import OMAStatements.S_mo_155708

/-!
# Disproof of `mo-155708` (Separating unit disks by circles)

Proves `¬ type_of% @OMA.S_mo_155708.main`: for every threshold `D > 2`, there exists `n ≥ 2` and
`2n` points in `ℝ²` at pairwise distance at least `D` that admit no separating circle with `n`
points at distance `≤ r - 1` and `n` points at distance `≥ r + 1`.

## Proof Outline
Fix `D > 2`, set `d = ⌈D⌉ ≥ 3`, `Q = 100 (8d + 1)²`, and consider the finite `N × N` grid
`Γ = Fin N × Fin N` (`N = 12 d M`) embedded in `[0, N/4]²` at spacing `1/4`.
Under the uniform distribution on `ω : Γ → Fin Q`:
1. Raw points `R(ω) = {g | ω g = 0}` are independent Bernoulli(`1/Q`); isolated points
   `I(ω) = {g ∈ R(ω) | ∀ g' ≠ g, dist (φ g) (φ g') < d → ω g' ≠ 0}` deterministically have
   pairwise distance `≥ d ≥ D`.
2. By Markov's inequality on conflicting pairs, `P(|R \ I| ≥ |Γ| / (20Q)) ≤ 1/5`.
3. Every candidate separating circle `(o, r)` is approximated uniformly on `[0, N/4]²` within `< 1/2`
   by a 1-Lipschitz function `ψ` from an explicit finite net `NetIdx` of size `O(N⁶)` (rounded
   circles for `r ≤ N²/2`, and rounded half-planes via the sagitta bound for `r > N²/2`).
4. By a direct exponential-moment (`Fintype.prod_sum`) Chernoff bound, every net half-set
   `H(ψ) = {g | ψ (φ g) ≤ 0}` satisfies `||R ∩ H| - |H|/Q| < |Γ|/(20Q)` with failure probability
   `≤ 2 exp(-N² / (2000Q))`.
5. Whenever `0.30 N² ≤ |H(ψ)| ≤ 0.70 N²`, a row/column projection and discrete 1/4-step walk along
   `Γ` yield `T ≥ M / 4` grid points `u_t` with `|ψ (φ u_t)| ≤ 1/4` whose `d`-balls are pairwise
   disjoint; coordinate-block independence (`sum_prod_disjoint_blocks`) gives probability
   `≤ 4 exp(-T / (2Q))` that at most one `u_t` is isolated.
6. For sufficiently large `M`, the union bound is `< 1`, yielding an `ω` whose isolated set `I(ω)`
   (trimmed by at most one point to even size `2n ≥ 4`) foils every separating circle.
-/

open scoped BigOperators
open OMA.S_mo_155708

namespace OMA.D_mo_155708

/-! ### 1. Planar grid geometry -/

private noncomputable def mkPt (x y : ℝ) : Point :=
  WithLp.toLp 2 ![x, y]

private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

private lemma dist_sq_eq (p q : Point) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs]

private lemma abs_coord0_sub_le_dist (p q : Point) : |p 0 - q 0| ≤ dist p q := by
  have hsq : |p 0 - q 0| ^ 2 ≤ dist p q ^ 2 := by
    rw [sq_abs, dist_sq_eq]
    nlinarith [sq_nonneg (p 1 - q 1)]
  nlinarith [abs_nonneg (p 0 - q 0), dist_nonneg (x := p) (y := q)]

private lemma abs_coord1_sub_le_dist (p q : Point) : |p 1 - q 1| ≤ dist p q := by
  have hsq : |p 1 - q 1| ^ 2 ≤ dist p q ^ 2 := by
    rw [sq_abs, dist_sq_eq]
    nlinarith [sq_nonneg (p 0 - q 0)]
  nlinarith [abs_nonneg (p 1 - q 1), dist_nonneg (x := p) (y := q)]

private def dot2 (u v : Point) : ℝ :=
  u 0 * v 0 + u 1 * v 1

private noncomputable def phi {N : ℕ} (g : Fin N × Fin N) : Point :=
  mkPt ((g.1.val : ℝ) / 4) ((g.2.val : ℝ) / 4)

private lemma dist_phi_row_step {N : ℕ} (x₁ x₂ y : Fin N)
    (hstep : x₁.val + 1 = x₂.val ∨ x₂.val + 1 = x₁.val) :
    dist (phi (x₁, y)) (phi (x₂, y)) = 1 / 4 := by
  have hsq : dist (phi (x₁, y)) (phi (x₂, y)) ^ 2 = (1 / 4 : ℝ) ^ 2 := by
    rw [dist_sq_eq]
    simp only [phi, mkPt_zero, mkPt_one, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
    rcases hstep with h | h
    · have h' : (x₂.val : ℝ) = (x₁.val : ℝ) + 1 := by exact_mod_cast h.symm
      rw [h']; ring
    · have h' : (x₁.val : ℝ) = (x₂.val : ℝ) + 1 := by exact_mod_cast h.symm
      rw [h']; ring
  nlinarith [dist_nonneg (x := phi (x₁, y)) (y := phi (x₂, y))]

private lemma dist_phi_col_step {N : ℕ} (x y₁ y₂ : Fin N)
    (hstep : y₁.val + 1 = y₂.val ∨ y₂.val + 1 = y₁.val) :
    dist (phi (x, y₁)) (phi (x, y₂)) = 1 / 4 := by
  have hsq : dist (phi (x, y₁)) (phi (x, y₂)) ^ 2 = (1 / 4 : ℝ) ^ 2 := by
    rw [dist_sq_eq]
    simp only [phi, mkPt_zero, mkPt_one, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
    rcases hstep with h | h
    · have h' : (y₂.val : ℝ) = (y₁.val : ℝ) + 1 := by exact_mod_cast h.symm
      rw [h']; ring
    · have h' : (y₁.val : ℝ) = (y₂.val : ℝ) + 1 := by exact_mod_cast h.symm
      rw [h']; ring
  nlinarith [dist_nonneg (x := phi (x, y₁)) (y := phi (x, y₂))]

private lemma dist_phi_ge_of_fst {N d : ℕ} (g₁ g₂ : Fin N × Fin N)
    (h : g₁.1.val + 12 * d ≤ g₂.1.val ∨ g₂.1.val + 12 * d ≤ g₁.1.val) :
    3 * (d : ℝ) ≤ dist (phi g₁) (phi g₂) := by
  have h0 := abs_coord0_sub_le_dist (phi g₁) (phi g₂)
  simp only [phi, mkPt_zero] at h0
  rcases h with h | h
  · have h' : (g₁.1.val : ℝ) + 12 * (d : ℝ) ≤ (g₂.1.val : ℝ) := by exact_mod_cast h
    have habs : 3 * (d : ℝ) ≤ |(g₁.1.val : ℝ) / 4 - (g₂.1.val : ℝ) / 4| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    exact habs.trans h0
  · have h' : (g₂.1.val : ℝ) + 12 * (d : ℝ) ≤ (g₁.1.val : ℝ) := by exact_mod_cast h
    have habs : 3 * (d : ℝ) ≤ |(g₁.1.val : ℝ) / 4 - (g₂.1.val : ℝ) / 4| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    exact habs.trans h0

private lemma dist_phi_ge_of_snd {N d : ℕ} (g₁ g₂ : Fin N × Fin N)
    (h : g₁.2.val + 12 * d ≤ g₂.2.val ∨ g₂.2.val + 12 * d ≤ g₁.2.val) :
    3 * (d : ℝ) ≤ dist (phi g₁) (phi g₂) := by
  have h1 := abs_coord1_sub_le_dist (phi g₁) (phi g₂)
  simp only [phi, mkPt_one] at h1
  rcases h with h | h
  · have h' : (g₁.2.val : ℝ) + 12 * (d : ℝ) ≤ (g₂.2.val : ℝ) := by exact_mod_cast h
    have habs : 3 * (d : ℝ) ≤ |(g₁.2.val : ℝ) / 4 - (g₂.2.val : ℝ) / 4| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    exact habs.trans h1
  · have h' : (g₂.2.val : ℝ) + 12 * (d : ℝ) ≤ (g₁.2.val : ℝ) := by exact_mod_cast h
    have habs : 3 * (d : ℝ) ≤ |(g₁.2.val : ℝ) / 4 - (g₂.2.val : ℝ) / 4| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    exact habs.trans h1

private noncomputable def gridBall (N d : ℕ) (g : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  by
    classical
    exact Finset.univ.filter (fun g' => dist (phi g) (phi g') < (d : ℝ))

private lemma mem_gridBall_self {N d : ℕ} (hd : 0 < d) (g : Fin N × Fin N) :
    g ∈ gridBall N d g := by
  classical
  simp only [gridBall, Finset.mem_filter, Finset.mem_univ, true_and, dist_self]
  exact_mod_cast hd

private lemma card_gridBall_le (N d : ℕ) (g : Fin N × Fin N) :
    (gridBall N d g).card ≤ (8 * d + 1) ^ 2 := by
  classical
  let box : Finset (ℕ × ℕ) :=
    Finset.Icc (g.1.val - 4 * d) (g.1.val + 4 * d) ×ˢ
    Finset.Icc (g.2.val - 4 * d) (g.2.val + 4 * d)
  have hcard_box : box.card ≤ (8 * d + 1) ^ 2 := by
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine (Finset.card_le_card_of_injOn (fun g' : Fin N × Fin N => (g'.1.val, g'.2.val))
    ?_ ?_).trans hcard_box
  · intro g' hg'
    simp only [Finset.mem_coe, gridBall, Finset.mem_filter, Finset.mem_univ, true_and] at hg'
    have h0 := (abs_coord0_sub_le_dist (phi g) (phi g')).trans_lt hg'
    have h1 := (abs_coord1_sub_le_dist (phi g) (phi g')).trans_lt hg'
    simp only [phi, mkPt_zero, mkPt_one] at h0 h1
    rw [abs_lt] at h0 h1
    have ha1 : (g.1.val : ℝ) - 4 * (d : ℝ) < (g'.1.val : ℝ) := by linarith
    have ha2 : (g'.1.val : ℝ) < (g.1.val : ℝ) + 4 * (d : ℝ) := by linarith
    have hb1 : (g.2.val : ℝ) - 4 * (d : ℝ) < (g'.2.val : ℝ) := by linarith
    have hb2 : (g'.2.val : ℝ) < (g.2.val : ℝ) + 4 * (d : ℝ) := by linarith
    have ha1' : g.1.val ≤ g'.1.val + 4 * d := by
      have : (g.1.val : ℝ) ≤ (g'.1.val : ℝ) + 4 * (d : ℝ) := by linarith
      exact_mod_cast this
    have ha2' : g'.1.val ≤ g.1.val + 4 * d := by
      have : (g'.1.val : ℝ) ≤ (g.1.val : ℝ) + 4 * (d : ℝ) := by linarith
      exact_mod_cast this
    have hb1' : g.2.val ≤ g'.2.val + 4 * d := by
      have : (g.2.val : ℝ) ≤ (g'.2.val : ℝ) + 4 * (d : ℝ) := by linarith
      exact_mod_cast this
    have hb2' : g'.2.val ≤ g.2.val + 4 * d := by
      have : (g'.2.val : ℝ) ≤ (g.2.val : ℝ) + 4 * (d : ℝ) := by linarith
      exact_mod_cast this
    simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by omega, ha2'⟩, ⟨by omega, hb2'⟩⟩
  · intro g₁ _ g₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)

private lemma gridBall_disjoint {N d : ℕ} {g₁ g₂ : Fin N × Fin N}
    (hdist : 3 * (d : ℝ) ≤ dist (phi g₁) (phi g₂)) :
    Disjoint (gridBall N d g₁) (gridBall N d g₂) := by
  classical
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  simp only [gridBall, Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
  have htri : dist (phi g₁) (phi g₂) ≤ dist (phi g₁) (phi g) + dist (phi g) (phi g₂) :=
    dist_triangle _ _ _
  rw [dist_comm (phi g) (phi g₂)] at htri
  linarith

/-! ### 2. Finite probability on `α → Fin Q` -/

private noncomputable def prob {α : Type*} [Fintype α] [DecidableEq α] (Q : ℕ)
    (P : (α → Fin Q) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Q : ℝ) ^ Fintype.card α

private lemma prob_nonneg {α : Type*} [Fintype α] [DecidableEq α] (Q : ℕ) (P : (α → Fin Q) → Prop) :
    0 ≤ prob Q P := by
  classical
  unfold prob
  positivity

private lemma prob_mono {α : Type*} [Fintype α] [DecidableEq α] (Q : ℕ)
    {P₁ P₂ : (α → Fin Q) → Prop} (h : ∀ ω, P₁ ω → P₂ ω) :
    prob Q P₁ ≤ prob Q P₂ := by
  classical
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.cast_le]
  apply Finset.card_le_card
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

private lemma prob_or_le {α : Type*} [Fintype α] [DecidableEq α] (Q : ℕ)
    (P₁ P₂ : (α → Fin Q) → Prop) :
    prob Q (fun ω => P₁ ω ∨ P₂ ω) ≤ prob Q P₁ + prob Q P₂ := by
  classical
  unfold prob
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
  exact hω

private lemma prob_biUnion_le {α ι : Type*} [Fintype α] [DecidableEq α] (Q : ℕ) (s : Finset ι)
    (E : ι → (α → Fin Q) → Prop) :
    prob Q (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, prob Q (E i) := by
  classical
  unfold prob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_sum, Nat.cast_le]
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hω ⊢
  exact hω

private lemma exists_of_prob_lt_one {α : Type*} [Fintype α] [DecidableEq α] {Q : ℕ} (hQ : 0 < Q)
    {P : (α → Fin Q) → Prop} (hlt : prob Q P < 1) :
    ∃ ω : α → Fin Q, ¬ P ω := by
  classical
  by_contra hall
  have h1 : ∀ ω : α → Fin Q, P ω := fun ω => by
    by_contra hnp
    exact hall ⟨ω, hnp⟩
  have hfilt : Finset.univ.filter P = Finset.univ := Finset.filter_true_of_mem (fun ω _ => h1 ω)
  have hpos : (0 : ℝ) < (Q : ℝ) ^ Fintype.card α := by positivity
  have hprob : prob Q P = 1 := by
    unfold prob
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp [div_self hpos.ne']
  linarith

private lemma prob_markov {α : Type*} [Fintype α] [DecidableEq α] {Q : ℕ} (hQ : 0 < Q)
    (f : (α → Fin Q) → ℝ) (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    prob Q (fun ω => t ≤ f ω) ≤
      (∑ ω : α → Fin Q, f ω) / (t * (Q : ℝ) ^ Fintype.card α) := by
  classical
  unfold prob
  have hpos : (0 : ℝ) < (Q : ℝ) ^ Fintype.card α := by positivity
  rw [div_le_div_iff₀ hpos (mul_pos ht hpos)]
  have hsum : ((Finset.univ.filter (fun ω => t ≤ f ω)).card : ℝ) * t ≤
      ∑ ω : α → Fin Q, f ω := by
    calc ((Finset.univ.filter (fun ω => t ≤ f ω)).card : ℝ) * t
        = ∑ _ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), t := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), f ω :=
          Finset.sum_le_sum (fun ω hω => (Finset.mem_filter.mp hω).2)
      _ ≤ ∑ ω : α → Fin Q, f ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun ω _ _ => hf ω)
  nlinarith

/-! ### 3. Exponential bounds and Chernoff / block independence -/

private lemma exp_pos_fiftieth : Real.exp (1 / 50 : ℝ) ≤ 1 + 1 / 50 + 1 / 2000 := by
  have h1 : (1 - 1 / 50 : ℝ) ≤ Real.exp (-(1 / 50 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 50 : ℝ))
    linarith
  rw [Real.exp_neg] at h1
  have hpos : (0 : ℝ) < 1 - 1 / 50 := by norm_num
  have h2 : Real.exp (1 / 50 : ℝ) ≤ (1 - 1 / 50 : ℝ)⁻¹ := by
    rw [← inv_inv (Real.exp (1 / 50 : ℝ))]
    exact inv_anti₀ hpos h1
  linarith [show (1 - 1 / 50 : ℝ)⁻¹ ≤ 1 + 1 / 50 + 1 / 2000 by norm_num]

private lemma exp_neg_fiftieth : Real.exp (-(1 / 50 : ℝ)) ≤ 1 - 1 / 50 + 1 / 2000 := by
  have h1 : ∑ i ∈ Finset.range 3, (1 / 50 : ℝ) ^ i / i.factorial ≤ Real.exp (1 / 50 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  have hlo : (1 + 1 / 50 + 1 / 5000 : ℝ) ≤ Real.exp (1 / 50 : ℝ) := by norm_num at h1; linarith
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < 1 + 1 / 50 + 1 / 5000 := by norm_num
  have h2 : (Real.exp (1 / 50 : ℝ))⁻¹ ≤ (1 + 1 / 50 + 1 / 5000 : ℝ)⁻¹ := inv_anti₀ hpos hlo
  linarith [show (1 + 1 / 50 + 1 / 5000 : ℝ)⁻¹ ≤ 1 - 1 / 50 + 1 / 2000 by norm_num]

private lemma bernoulli_pow_ge (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]

private lemma exp_neg_le_factorial_div {u : ℝ} (hu : 0 < u) (k : ℕ) :
    Real.exp (-u) ≤ (k.factorial : ℝ) / u ^ k := by
  have h1 : u ^ k / (k.factorial : ℝ) ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu.le (k + 1)
    have hterm : u ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), u ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => u ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hterm.trans hsum
  rw [Real.exp_neg]
  have hpos : 0 < u ^ k / (k.factorial : ℝ) := by positivity
  have hinv := inv_anti₀ hpos h1
  rwa [inv_div] at hinv

private def rawCount {α : Type*} [Fintype α] {Q : ℕ} [NeZero Q]
    (H : Finset α) (ω : α → Fin Q) : ℕ :=
  (H.filter (fun x => ω x = 0)).card

private lemma sum_exp_rawCount {α : Type*} [Fintype α] [DecidableEq α] {Q : ℕ} [NeZero Q]
    (H : Finset α) (t : ℝ) :
    ∑ ω : α → Fin Q, Real.exp (t * (rawCount H ω : ℝ)) =
      (Q : ℝ) ^ Fintype.card α * (1 + (Real.exp t - 1) / (Q : ℝ)) ^ H.card := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  let h : α → Fin Q → ℝ := fun x q =>
    if x ∈ H then (if q = 0 then Real.exp t else 1) else 1
  have hprod : ∀ ω : α → Fin Q,
      Real.exp (t * (rawCount H ω : ℝ)) = ∏ x : α, h x (ω x) := by
    intro ω
    have h1 : ∏ x : α, h x (ω x) =
        ∏ x ∈ H, (if ω x = 0 then Real.exp t else 1) := by
      rw [← Finset.prod_subset (Finset.subset_univ H)]
      · refine Finset.prod_congr rfl (fun x hx => ?_)
        simp [h, hx]
      · intro x _ hxH
        simp [h, hxH]
    rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [rawCount]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum h]
  have hrow : ∀ x : α, ∑ q : Fin Q, h x q =
      (Q : ℝ) * (if x ∈ H then 1 + (Real.exp t - 1) / (Q : ℝ) else 1) := by
    intro x
    by_cases hx : x ∈ H
    · simp only [h, hx, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin Q))]
      simp only [↓reduceIte]
      have hrest : ∑ q ∈ Finset.univ.erase (0 : Fin Q), (if q = 0 then Real.exp t else 1) =
          ((Q : ℝ) - 1) := by
        have heq : ∑ q ∈ Finset.univ.erase (0 : Fin Q), (if q = 0 then Real.exp t else 1) =
            ∑ _q ∈ Finset.univ.erase (0 : Fin Q), (1 : ℝ) :=
          Finset.sum_congr rfl (fun q hq => if_neg (Finset.ne_of_mem_erase hq))
        rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        have hQ1 : 1 ≤ Q := NeZero.pos Q
        simp only [nsmul_eq_mul, mul_one, Nat.cast_sub hQ1, Nat.cast_one]
      rw [hrest]
      field_simp [hQpos.ne']
      ring
    · simp only [h, hx, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have hfilt : (Finset.univ.filter (fun x : α => x ∈ H)) = H := by
    ext x; simp
  rw [hfilt]

private lemma prob_rawCount_dev {α : Type*} [Fintype α] [DecidableEq α] {Q : ℕ} [NeZero Q]
    (H : Finset α) :
    prob Q (fun ω : α → Fin Q =>
      (Fintype.card α : ℝ) / (20 * (Q : ℝ)) ≤
        |(rawCount H ω : ℝ) - (H.card : ℝ) / (Q : ℝ)|) ≤
      2 * Real.exp (-(Fintype.card α : ℝ) / (2000 * (Q : ℝ))) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  have hHle : (H.card : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast Finset.card_le_univ H
  have hsplit : ∀ ω : α → Fin Q,
      ((Fintype.card α : ℝ) / (20 * (Q : ℝ)) ≤
        |(rawCount H ω : ℝ) - (H.card : ℝ) / (Q : ℝ)|) →
      ((H.card : ℝ) / (Q : ℝ) + (Fintype.card α : ℝ) / (20 * (Q : ℝ)) ≤ (rawCount H ω : ℝ)) ∨
      ((rawCount H ω : ℝ) ≤ (H.card : ℝ) / (Q : ℝ) - (Fintype.card α : ℝ) / (20 * (Q : ℝ))) := by
    intro ω h
    rw [le_abs] at h
    rcases h with h | h <;> [left; right] <;> linarith
  have hup : prob Q (fun ω : α → Fin Q =>
      (H.card : ℝ) / (Q : ℝ) + (Fintype.card α : ℝ) / (20 * (Q : ℝ)) ≤ (rawCount H ω : ℝ)) ≤
      Real.exp (-(Fintype.card α : ℝ) / (2000 * (Q : ℝ))) := by
    let t : ℝ := 1 / 50
    let thr : ℝ := Real.exp (t * ((H.card : ℝ) / (Q : ℝ) + (Fintype.card α : ℝ) / (20 * (Q : ℝ))))
    have hmono : prob Q (fun ω : α → Fin Q =>
        (H.card : ℝ) / (Q : ℝ) + (Fintype.card α : ℝ) / (20 * (Q : ℝ)) ≤ (rawCount H ω : ℝ)) ≤
        prob Q (fun ω : α → Fin Q => thr ≤ Real.exp (t * (rawCount H ω : ℝ))) :=
      prob_mono Q (fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (by positivity)))
    have hthr_pos : 0 < thr := Real.exp_pos _
    have hmk := prob_markov (NeZero.pos Q)
      (fun ω : α → Fin Q => Real.exp (t * (rawCount H ω : ℝ)))
      (fun ω => (Real.exp_pos _).le) hthr_pos
    rw [sum_exp_rawCount] at hmk
    have hQpow : (0 : ℝ) < (Q : ℝ) ^ Fintype.card α := by positivity
    have h1 : (1 + (Real.exp t - 1) / (Q : ℝ)) ^ H.card ≤
        Real.exp ((H.card : ℝ) * ((Real.exp t - 1) / (Q : ℝ))) := by
      rw [Real.exp_nat_mul]
      have hbase : 0 ≤ 1 + (Real.exp t - 1) / (Q : ℝ) := by
        have : 1 ≤ Real.exp t := Real.one_le_exp (by positivity)
        positivity
      exact pow_le_pow_left₀ hbase (by linarith [Real.add_one_le_exp ((Real.exp t - 1) / (Q : ℝ))]) _
    have hcancel : (Q : ℝ) ^ Fintype.card α * (1 + (Real.exp t - 1) / (Q : ℝ)) ^ H.card /
        (thr * (Q : ℝ) ^ Fintype.card α) =
        (1 + (Real.exp t - 1) / (Q : ℝ)) ^ H.card / thr := by
      field_simp [hQpow.ne', hthr_pos.ne']
    rw [hcancel] at hmk
    refine (hmono.trans hmk).trans ?_
    calc (1 + (Real.exp t - 1) / (Q : ℝ)) ^ H.card / thr
        ≤ Real.exp ((H.card : ℝ) * ((Real.exp t - 1) / (Q : ℝ))) / thr :=
          div_le_div_of_nonneg_right h1 hthr_pos.le
      _ = Real.exp ((H.card : ℝ) * ((Real.exp t - 1) / (Q : ℝ)) -
            t * ((H.card : ℝ) / (Q : ℝ) + (Fintype.card α : ℝ) / (20 * (Q : ℝ)))) := by
          rw [← Real.exp_sub]
      _ ≤ Real.exp (-(Fintype.card α : ℝ) / (2000 * (Q : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hexp : Real.exp t - 1 - t ≤ 1 / 2000 := by
            dsimp only [t]; linarith [exp_pos_fiftieth]
          have hterm1 : (H.card : ℝ) / (Q : ℝ) * (Real.exp t - 1 - t) ≤
              (Fintype.card α : ℝ) / (Q : ℝ) * (1 / 2000) := by
            calc (H.card : ℝ) / (Q : ℝ) * (Real.exp t - 1 - t)
                ≤ (H.card : ℝ) / (Q : ℝ) * (1 / 2000) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
              _ ≤ (Fintype.card α : ℝ) / (Q : ℝ) * (1 / 2000) :=
                  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hHle hQpos.le) (by norm_num)
          have hrew : (H.card : ℝ) * ((Real.exp t - 1) / (Q : ℝ)) -
              t * ((H.card : ℝ) / (Q : ℝ) + (Fintype.card α : ℝ) / (20 * (Q : ℝ))) =
              (H.card : ℝ) / (Q : ℝ) * (Real.exp t - 1 - t) -
              (Fintype.card α : ℝ) / (Q : ℝ) * (1 / 1000) := by
            dsimp only [t]; ring
          rw [hrew]
          have : -(Fintype.card α : ℝ) / (2000 * (Q : ℝ)) =
              (Fintype.card α : ℝ) / (Q : ℝ) * (1 / 2000) -
              (Fintype.card α : ℝ) / (Q : ℝ) * (1 / 1000) := by ring
          linarith
  have hlo : prob Q (fun ω : α → Fin Q =>
      (rawCount H ω : ℝ) ≤ (H.card : ℝ) / (Q : ℝ) - (Fintype.card α : ℝ) / (20 * (Q : ℝ))) ≤
      Real.exp (-(Fintype.card α : ℝ) / (2000 * (Q : ℝ))) := by
    let t : ℝ := -(1 / 50)
    let thr : ℝ := Real.exp (t * ((H.card : ℝ) / (Q : ℝ) - (Fintype.card α : ℝ) / (20 * (Q : ℝ))))
    have hmono : prob Q (fun ω : α → Fin Q =>
        (rawCount H ω : ℝ) ≤ (H.card : ℝ) / (Q : ℝ) - (Fintype.card α : ℝ) / (20 * (Q : ℝ))) ≤
        prob Q (fun ω : α → Fin Q => thr ≤ Real.exp (t * (rawCount H ω : ℝ))) :=
      prob_mono Q (fun ω hω => Real.exp_le_exp.mpr (by dsimp only [t]; linarith))
    have hthr_pos : 0 < thr := Real.exp_pos _
    have hmk := prob_markov (NeZero.pos Q)
      (fun ω : α → Fin Q => Real.exp (t * (rawCount H ω : ℝ)))
      (fun ω => (Real.exp_pos _).le) hthr_pos
    rw [sum_exp_rawCount] at hmk
    have hQpow : (0 : ℝ) < (Q : ℝ) ^ Fintype.card α := by positivity
    have h1 : (1 + (Real.exp t - 1) / (Q : ℝ)) ^ H.card ≤
        Real.exp ((H.card : ℝ) * ((Real.exp t - 1) / (Q : ℝ))) := by
      rw [Real.exp_nat_mul]
      have hbase : 0 ≤ 1 + (Real.exp t - 1) / (Q : ℝ) := by
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast NeZero.pos Q
        have hexp0 : 0 < Real.exp t := Real.exp_pos t
        rw [show (1 : ℝ) + (Real.exp t - 1) / (Q : ℝ) = ((Q : ℝ) - 1 + Real.exp t) / (Q : ℝ) by
          field_simp [hQpos.ne']; ring]
        positivity
      exact pow_le_pow_left₀ hbase (by linarith [Real.add_one_le_exp ((Real.exp t - 1) / (Q : ℝ))]) _
    have hcancel : (Q : ℝ) ^ Fintype.card α * (1 + (Real.exp t - 1) / (Q : ℝ)) ^ H.card /
        (thr * (Q : ℝ) ^ Fintype.card α) =
        (1 + (Real.exp t - 1) / (Q : ℝ)) ^ H.card / thr := by
      field_simp [hQpow.ne', hthr_pos.ne']
    rw [hcancel] at hmk
    refine (hmono.trans hmk).trans ?_
    calc (1 + (Real.exp t - 1) / (Q : ℝ)) ^ H.card / thr
        ≤ Real.exp ((H.card : ℝ) * ((Real.exp t - 1) / (Q : ℝ))) / thr :=
          div_le_div_of_nonneg_right h1 hthr_pos.le
      _ = Real.exp ((H.card : ℝ) * ((Real.exp t - 1) / (Q : ℝ)) -
            t * ((H.card : ℝ) / (Q : ℝ) - (Fintype.card α : ℝ) / (20 * (Q : ℝ)))) := by
          rw [← Real.exp_sub]
      _ ≤ Real.exp (-(Fintype.card α : ℝ) / (2000 * (Q : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hexp : Real.exp t - 1 - t ≤ 1 / 2000 := by
            dsimp only [t]; linarith [exp_neg_fiftieth]
          have hterm1 : (H.card : ℝ) / (Q : ℝ) * (Real.exp t - 1 - t) ≤
              (Fintype.card α : ℝ) / (Q : ℝ) * (1 / 2000) := by
            calc (H.card : ℝ) / (Q : ℝ) * (Real.exp t - 1 - t)
                ≤ (H.card : ℝ) / (Q : ℝ) * (1 / 2000) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
              _ ≤ (Fintype.card α : ℝ) / (Q : ℝ) * (1 / 2000) :=
                  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hHle hQpos.le) (by norm_num)
          have hrew : (H.card : ℝ) * ((Real.exp t - 1) / (Q : ℝ)) -
              t * ((H.card : ℝ) / (Q : ℝ) - (Fintype.card α : ℝ) / (20 * (Q : ℝ))) =
              (H.card : ℝ) / (Q : ℝ) * (Real.exp t - 1 - t) -
              (Fintype.card α : ℝ) / (Q : ℝ) * (1 / 1000) := by
            dsimp only [t]; ring
          rw [hrew]
          have : -(Fintype.card α : ℝ) / (2000 * (Q : ℝ)) =
              (Fintype.card α : ℝ) / (Q : ℝ) * (1 / 2000) -
              (Fintype.card α : ℝ) / (Q : ℝ) * (1 / 1000) := by ring
          linarith
  calc prob Q (fun ω : α → Fin Q =>
          (Fintype.card α : ℝ) / (20 * (Q : ℝ)) ≤
            |(rawCount H ω : ℝ) - (H.card : ℝ) / (Q : ℝ)|)
      ≤ prob Q (fun ω : α → Fin Q =>
          ((H.card : ℝ) / (Q : ℝ) + (Fintype.card α : ℝ) / (20 * (Q : ℝ)) ≤ (rawCount H ω : ℝ)) ∨
          ((rawCount H ω : ℝ) ≤ (H.card : ℝ) / (Q : ℝ) - (Fintype.card α : ℝ) / (20 * (Q : ℝ)))) :=
        prob_mono Q hsplit
    _ ≤ prob Q _ + prob Q _ := prob_or_le Q _ _
    _ ≤ _ := by linarith

private def extendFin {α : Type*} [DecidableEq α] {Q : ℕ} [NeZero Q]
    (S : Finset α) (ω : S → Fin Q) (a : α) : Fin Q :=
  if ha : a ∈ S then ω ⟨a, ha⟩ else 0

private lemma sum_split_subset {α : Type*} [DecidableEq α] {Q : ℕ}
    (A S : Finset α) (hAS : A ⊆ S)
    (f : (S → Fin Q) → ℝ) (g : (A → Fin Q) → ℝ) (h : ((S \ A : Finset α) → Fin Q) → ℝ)
    (hfg : ∀ ω : S → Fin Q,
      f ω = g (fun x => ω ⟨x.val, hAS x.property⟩) *
            h (fun x => ω ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)) :
    ∑ ω : S → Fin Q, f ω =
      (∑ τ : A → Fin Q, g τ) * (∑ σ : (S \ A : Finset α) → Fin Q, h σ) := by
  let e : (S → Fin Q) ≃ (A → Fin Q) × ((S \ A : Finset α) → Fin Q) :=
    { toFun := fun ω => (fun x => ω ⟨x.val, hAS x.property⟩,
                         fun x => ω ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)
      invFun := fun p x =>
        if hx : x.val ∈ A then p.1 ⟨x.val, hx⟩
        else p.2 ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
      left_inv := fun ω => by
        funext x
        by_cases hx : x.val ∈ A <;> simp [hx]
      right_inv := fun p => by
        apply Prod.ext
        · funext x
          simp [x.property]
        · funext x
          have hna : x.val ∉ A := (Finset.mem_sdiff.mp x.property).2
          simp [hna] }
  rw [Fintype.sum_equiv e f (fun p => g p.1 * h p.2) (fun ω => hfg ω)]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

private lemma sum_prod_disjoint_blocks {α : Type*} [DecidableEq α] {Q T : ℕ} [NeZero Q]
    (B : Fin T → Finset α) (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (F : Fin T → (α → Fin Q) → ℝ)
    (hloc : ∀ t ω₁ ω₂, (∀ x ∈ B t, ω₁ x = ω₂ x) → F t ω₁ = F t ω₂)
    (s : Finset (Fin T)) :
    ∀ S : Finset α, (∀ t ∈ s, B t ⊆ S) →
      ∑ ω : S → Fin Q, ∏ t ∈ s, F t (extendFin S ω) =
        (Q : ℝ) ^ (S.card - ∑ t ∈ s, (B t).card) *
          ∏ t ∈ s, ∑ τ : B t → Fin Q, F t (extendFin (B t) τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro S _
    simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_empty, Nat.sub_zero,
      Nat.cast_pow]
  | @insert t₀ s ht₀ ih =>
    intro S hsub
    have hB0 : B t₀ ⊆ S := hsub t₀ (Finset.mem_insert_self _ _)
    have hsub' : ∀ t ∈ s, B t ⊆ S \ B t₀ := by
      intro t ht x hx
      refine Finset.mem_sdiff.mpr ⟨hsub t (Finset.mem_insert_of_mem ht) hx, ?_⟩
      have hne : t ≠ t₀ := fun h => ht₀ (h ▸ ht)
      exact Finset.disjoint_left.mp (hdisj hne) hx
    have hcard_disj : ∑ t ∈ s, (B t).card ≤ (S \ B t₀).card := by
      calc ∑ t ∈ s, (B t).card
          = (s.biUnion B).card :=
            (Finset.card_biUnion (fun i _ j _ hij => hdisj hij)).symm
        _ ≤ (S \ B t₀).card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub')
    have hcard_sdiff : (S \ B t₀).card = S.card - (B t₀).card := Finset.card_sdiff_of_subset hB0
    have hsplit := sum_split_subset (B t₀) S hB0
      (fun ω => ∏ t ∈ insert t₀ s, F t (extendFin S ω))
      (fun τ => F t₀ (extendFin (B t₀) τ))
      (fun σ => ∏ t ∈ s, F t (extendFin (S \ B t₀) σ))
      (fun ω => by
        rw [Finset.prod_insert ht₀]
        congr 1
        · apply hloc t₀
          intro x hx
          simp [extendFin, hx, hB0 hx]
        · refine Finset.prod_congr rfl (fun t ht => hloc t _ _ (fun x hx => ?_))
          have hx' : x ∈ S \ B t₀ := hsub' t ht hx
          simp [extendFin, hx', (Finset.mem_sdiff.mp hx').1])
    rw [hsplit, ih (S \ B t₀) hsub', Finset.prod_insert ht₀, Finset.sum_insert ht₀]
    rw [hcard_sdiff, Nat.sub_sub]
    ring

private lemma prob_at_most_one_nice {α : Type*} [Fintype α] [DecidableEq α] {Q T : ℕ}
    [NeZero Q] (hQ2 : 2 ≤ Q)
    (u : Fin T → α) (B : Fin T → Finset α)
    (hu : ∀ t, u t ∈ B t)
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hBcard : ∀ t, 3 * ((B t).card - 1) ≤ Q) :
    prob Q (fun ω : α → Fin Q =>
      (Finset.univ.filter (fun t : Fin T =>
        ω (u t) = 0 ∧ ∀ g ∈ (B t).erase (u t), ω g ≠ 0)).card ≤ 1) ≤
      4 * Real.exp (-(T : ℝ) / (2 * (Q : ℝ))) := by
  classical
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  let E : Fin T → (α → Fin Q) → Prop :=
    fun t ω => ω (u t) = 0 ∧ ∀ g ∈ (B t).erase (u t), ω g ≠ 0
  let F : Fin T → (α → Fin Q) → ℝ := fun t ω => if E t ω then (1 / 4 : ℝ) else 1
  let W : (α → Fin Q) → ℝ := fun ω => ∏ t : Fin T, F t ω
  have hW_nonneg : ∀ ω, 0 ≤ W ω := fun ω =>
    Finset.prod_nonneg (fun t _ => by dsimp only [F]; split_ifs <;> norm_num)
  have hW_ge : ∀ ω, (Finset.univ.filter (fun t : Fin T => E t ω)).card ≤ 1 → (1 / 4 : ℝ) ≤ W ω := by
    intro ω hle
    dsimp only [W, F]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hpow : (1 / 4 : ℝ) ^ 1 ≤ (1 / 4 : ℝ) ^ (Finset.univ.filter (fun t => E t ω)).card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    simpa using hpow
  have hmono : prob Q (fun ω => (Finset.univ.filter (fun t => E t ω)).card ≤ 1) ≤
      prob Q (fun ω => (1 / 4 : ℝ) ≤ W ω) := prob_mono Q hW_ge
  have hmk := prob_markov (NeZero.pos Q) W hW_nonneg (by norm_num : (0 : ℝ) < 1 / 4)
  have hloc : ∀ t ω₁ ω₂, (∀ x ∈ B t, ω₁ x = ω₂ x) → F t ω₁ = F t ω₂ := by
    intro t ω₁ ω₂ hEq
    dsimp only [F, E]
    have hiff : (ω₁ (u t) = 0 ∧ ∀ g ∈ (B t).erase (u t), ω₁ g ≠ 0) ↔
        (ω₂ (u t) = 0 ∧ ∀ g ∈ (B t).erase (u t), ω₂ g ≠ 0) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← hEq (u t) (hu t), h1],
          fun g hg => by rw [← hEq g (Finset.mem_of_mem_erase hg)]; exact h2 g hg⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [hEq (u t) (hu t), h1],
          fun g hg => by rw [hEq g (Finset.mem_of_mem_erase hg)]; exact h2 g hg⟩
    simp only [hiff]
  -- Evaluate sum of W over α → Fin Q via sum_prod_disjoint_blocks on S = Finset.univ
  let eUniv : (α → Fin Q) ≃ (↥(Finset.univ : Finset α) → Fin Q) :=
    { toFun := fun ω x => ω x.val
      invFun := fun ω a => ω ⟨a, Finset.mem_univ a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsumW : ∑ ω : α → Fin Q, W ω =
      (Q : ℝ) ^ (Fintype.card α - ∑ t : Fin T, (B t).card) *
        ∏ t : Fin T, ∑ τ : B t → Fin Q, F t (extendFin (B t) τ) := by
    have h1 : ∑ ω : α → Fin Q, W ω =
        ∑ ω : ↥(Finset.univ : Finset α) → Fin Q, ∏ t : Fin T, F t (extendFin Finset.univ ω) := by
      refine Fintype.sum_equiv eUniv W _ (fun ω => ?_)
      refine Finset.prod_congr rfl (fun t _ => hloc t _ _ (fun x _ => ?_))
      simp [extendFin, eUniv]
    rw [h1, sum_prod_disjoint_blocks B hdisj F hloc Finset.univ Finset.univ
      (fun t _ => Finset.subset_univ _), Finset.card_univ]
  -- Bound each single-block sum
  have hblock : ∀ t : Fin T,
      ∑ τ : B t → Fin Q, F t (extendFin (B t) τ) ≤
        (Q : ℝ) ^ (B t).card * Real.exp (-(1 : ℝ) / (2 * (Q : ℝ))) := by
    intro t
    have hnice_cnt : ∑ τ : B t → Fin Q, (if E t (extendFin (B t) τ) then (1 : ℝ) else 0) =
        ((Q : ℝ) - 1) ^ ((B t).card - 1) := by
      let h : B t → Fin Q → ℝ := fun x q =>
        if x.val = u t then (if q = 0 then 1 else 0) else (if q = 0 then 0 else 1)
      have hprod : ∀ τ : B t → Fin Q,
          (if E t (extendFin (B t) τ) then (1 : ℝ) else 0) = ∏ x : B t, h x (τ x) := by
        intro τ
        by_cases hE : E t (extendFin (B t) τ)
        · rw [if_pos hE]
          symm
          apply Finset.prod_eq_one
          intro x _
          dsimp only [h]
          by_cases hxu : x.val = u t
          · rw [if_pos hxu]
            have h0 : τ x = 0 := by
              have := hE.1
              simp only [extendFin, hu t, ↓reduceDIte] at this
              have hx_eq : x = ⟨u t, hu t⟩ := Subtype.ext hxu
              rwa [hx_eq]
            simp [h0]
          · rw [if_neg hxu]
            have hne : τ x ≠ 0 := by
              have := hE.2 x.val (Finset.mem_erase.mpr ⟨hxu, x.property⟩)
              simpa [extendFin, x.property] using this
            simp [hne]
        · rw [if_neg hE]
          symm
          apply Finset.prod_eq_zero_iff.mpr
          by_cases h0 : τ ⟨u t, hu t⟩ = 0
          · have hex : ∃ g ∈ (B t).erase (u t), extendFin (B t) τ g = 0 := by
              by_contra hall
              apply hE
              refine ⟨by simpa [extendFin, hu t] using h0, fun g hg h0' => hall ⟨g, hg, h0'⟩⟩
            obtain ⟨g, hg, hg0⟩ := hex
            refine ⟨⟨g, Finset.mem_of_mem_erase hg⟩, Finset.mem_univ _, ?_⟩
            have hne : g ≠ u t := Finset.ne_of_mem_erase hg
            have hτ0 : τ ⟨g, Finset.mem_of_mem_erase hg⟩ = 0 := by
              simpa [extendFin, Finset.mem_of_mem_erase hg] using hg0
            simp [h, hne, hτ0]
          · refine ⟨⟨u t, hu t⟩, Finset.mem_univ _, ?_⟩
            simp [h, h0]
      simp_rw [hprod]
      rw [← Fintype.prod_sum h]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨u t, hu t⟩ : B t))]
      have hfirst : ∑ q : Fin Q, h ⟨u t, hu t⟩ q = 1 := by
        simp [h]
      have hrest : ∀ x ∈ Finset.univ.erase (⟨u t, hu t⟩ : B t),
          ∑ q : Fin Q, h x q = (Q : ℝ) - 1 := by
        intro x hx
        have hne : x.val ≠ u t := fun heq => Finset.ne_of_mem_erase hx (Subtype.ext heq)
        simp only [h, hne, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin Q))]
        simp only [↓reduceIte, zero_add]
        have hones : ∑ q ∈ Finset.univ.erase (0 : Fin Q), (if q = 0 then (0 : ℝ) else 1) =
            ∑ _q ∈ Finset.univ.erase (0 : Fin Q), (1 : ℝ) :=
          Finset.sum_congr rfl (fun q hq => if_neg (Finset.ne_of_mem_erase hq))
        rw [hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        have hQ1 : 1 ≤ Q := NeZero.pos Q
        simp only [nsmul_eq_mul, mul_one, Nat.cast_sub hQ1, Nat.cast_one]
      rw [hfirst, one_mul, Finset.prod_congr rfl hrest, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
    have hF_eq : ∑ τ : B t → Fin Q, F t (extendFin (B t) τ) =
        (Q : ℝ) ^ (B t).card - (3 / 4 : ℝ) * ((Q : ℝ) - 1) ^ ((B t).card - 1) := by
      have hstep : ∀ τ : B t → Fin Q,
          F t (extendFin (B t) τ) =
            1 - (3 / 4 : ℝ) * (if E t (extendFin (B t) τ) then 1 else 0) := by
        intro τ; dsimp only [F]; split_ifs <;> ring
      simp_rw [hstep]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hnice_cnt, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_pow]
    rw [hF_eq]
    have hB1 : 1 ≤ (B t).card := Finset.one_le_card.mpr ⟨u t, hu t⟩
    have hQpow : (0 : ℝ) < (Q : ℝ) ^ (B t).card := by positivity
    have hfactor : ((Q : ℝ) - 1) ^ ((B t).card - 1) =
        (Q : ℝ) ^ (B t).card * (1 / (Q : ℝ)) * (1 - 1 / (Q : ℝ)) ^ ((B t).card - 1) := by
      have h1 : (Q : ℝ) - 1 = (Q : ℝ) * (1 - 1 / (Q : ℝ)) := by field_simp [hQpos.ne']
      rw [h1, mul_pow]
      have hexp : (Q : ℝ) ^ (B t).card = (Q : ℝ) ^ ((B t).card - 1) * (Q : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hB1]
      rw [hexp]
      field_simp [hQpos.ne']
    rw [hfactor]
    have hbern : (2 / 3 : ℝ) ≤ (1 - 1 / (Q : ℝ)) ^ ((B t).card - 1) := by
      have hb := bernoulli_pow_ge (1 / (Q : ℝ)) (by positivity)
        (by rw [div_le_one hQpos]; exact_mod_cast NeZero.pos Q) ((B t).card - 1)
      have h3 : (((B t).card - 1 : ℕ) : ℝ) / (Q : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hQpos (by norm_num)]
        have hB_le : (3 : ℝ) * (((B t).card - 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hBcard t
        linarith
      have : (((B t).card - 1 : ℕ) : ℝ) * (1 / (Q : ℝ)) ≤ 1 / 3 := by
        rw [mul_one_div]; exact h3
      linarith
    have hmain : (Q : ℝ) ^ (B t).card -
        (3 / 4 : ℝ) * ((Q : ℝ) ^ (B t).card * (1 / (Q : ℝ)) *
          (1 - 1 / (Q : ℝ)) ^ ((B t).card - 1)) ≤
        (Q : ℝ) ^ (B t).card * (1 - 1 / (2 * (Q : ℝ))) := by
      have hmul : (3 / 4 : ℝ) * ((Q : ℝ) ^ (B t).card * (1 / (Q : ℝ)) * (2 / 3 : ℝ)) ≤
          (3 / 4 : ℝ) * ((Q : ℝ) ^ (B t).card * (1 / (Q : ℝ)) *
            (1 - 1 / (Q : ℝ)) ^ ((B t).card - 1)) := by
        gcongr
      have heq : (3 / 4 : ℝ) * ((Q : ℝ) ^ (B t).card * (1 / (Q : ℝ)) * (2 / 3 : ℝ)) =
          (Q : ℝ) ^ (B t).card * (1 / (2 * (Q : ℝ))) := by ring
      linarith
    exact hmain.trans (mul_le_mul_of_nonneg_left
      (by have h := Real.add_one_le_exp (-(1 : ℝ) / (2 * (Q : ℝ)))
          linarith [show -(1 : ℝ) / (2 * (Q : ℝ)) + 1 = 1 - 1 / (2 * (Q : ℝ)) by ring]) hQpow.le)
  have hsum_le : ∑ t : Fin T, (B t).card ≤ Fintype.card α := by
    calc ∑ t : Fin T, (B t).card
        = (Finset.univ.biUnion B).card :=
          (Finset.card_biUnion (fun i _ j _ hij => hdisj hij)).symm
      _ ≤ Fintype.card α := Finset.card_le_univ _
  have hprod_le : ∏ t : Fin T, ∑ τ : B t → Fin Q, F t (extendFin (B t) τ) ≤
      (Q : ℝ) ^ (∑ t : Fin T, (B t).card) * Real.exp (-(T : ℝ) / (2 * (Q : ℝ))) := by
    calc ∏ t : Fin T, ∑ τ : B t → Fin Q, F t (extendFin (B t) τ)
        ≤ ∏ t : Fin T, ((Q : ℝ) ^ (B t).card * Real.exp (-(1 : ℝ) / (2 * (Q : ℝ)))) :=
          Finset.prod_le_prod
            (fun t _ => Finset.sum_nonneg (fun τ _ => by dsimp only [F]; split_ifs <;> norm_num))
            (fun t _ => hblock t)
      _ = (∏ t : Fin T, (Q : ℝ) ^ (B t).card) *
            (∏ _t : Fin T, Real.exp (-(1 : ℝ) / (2 * (Q : ℝ)))) := Finset.prod_mul_distrib
      _ = (Q : ℝ) ^ (∑ t : Fin T, (B t).card) * Real.exp (-(T : ℝ) / (2 * (Q : ℝ))) := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_nat_mul]
          congr 2; ring
  have hW_tot : ∑ ω : α → Fin Q, W ω ≤
      (Q : ℝ) ^ Fintype.card α * Real.exp (-(T : ℝ) / (2 * (Q : ℝ))) := by
    rw [hsumW]
    calc (Q : ℝ) ^ (Fintype.card α - ∑ t : Fin T, (B t).card) *
            ∏ t : Fin T, ∑ τ : B t → Fin Q, F t (extendFin (B t) τ)
        ≤ (Q : ℝ) ^ (Fintype.card α - ∑ t : Fin T, (B t).card) *
            ((Q : ℝ) ^ (∑ t : Fin T, (B t).card) * Real.exp (-(T : ℝ) / (2 * (Q : ℝ)))) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (Q : ℝ) ^ Fintype.card α * Real.exp (-(T : ℝ) / (2 * (Q : ℝ))) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hsum_le]
  refine (hmono.trans hmk).trans ?_
  have hQpow : (0 : ℝ) < (Q : ℝ) ^ Fintype.card α := by positivity
  calc (∑ ω : α → Fin Q, W ω) / ((1 / 4 : ℝ) * (Q : ℝ) ^ Fintype.card α)
      ≤ ((Q : ℝ) ^ Fintype.card α * Real.exp (-(T : ℝ) / (2 * (Q : ℝ)))) /
          ((1 / 4 : ℝ) * (Q : ℝ) ^ Fintype.card α) :=
        div_le_div_of_nonneg_right hW_tot (by positivity)
    _ = 4 * Real.exp (-(T : ℝ) / (2 * (Q : ℝ))) := by
        field_simp [hQpow.ne']

/-! ### 4. Markov bound on conflicting (bad) raw points -/

private noncomputable def isIsolated {N d Q : ℕ} [NeZero Q]
    (ω : Fin N × Fin N → Fin Q) (g : Fin N × Fin N) : Prop :=
  ω g = 0 ∧ ∀ g' ∈ (gridBall N d g).erase g, ω g' ≠ 0

private noncomputable def badCount (N d Q : ℕ) [NeZero Q]
    (ω : Fin N × Fin N → Fin Q) : ℕ := by
  classical
  exact (Finset.univ.filter (fun g : Fin N × Fin N =>
    ω g = 0 ∧ ∃ g' ∈ (gridBall N d g).erase g, ω g' = 0)).card

private lemma sum_pair_zero {α : Type*} [Fintype α] [DecidableEq α] {Q : ℕ} [NeZero Q]
    {g₁ g₂ : α} (hne : g₁ ≠ g₂) :
    ∑ ω : α → Fin Q, (if ω g₁ = 0 ∧ ω g₂ = 0 then (1 : ℝ) else 0) =
      (Q : ℝ) ^ (Fintype.card α - 2) := by
  let h : α → Fin Q → ℝ := fun x q =>
    if x = g₁ ∨ x = g₂ then (if q = 0 then 1 else 0) else 1
  have hprod : ∀ ω : α → Fin Q,
      (if ω g₁ = 0 ∧ ω g₂ = 0 then (1 : ℝ) else 0) = ∏ x : α, h x (ω x) := by
    intro ω
    by_cases h12 : ω g₁ = 0 ∧ ω g₂ = 0
    · rw [if_pos h12]
      symm
      apply Finset.prod_eq_one
      intro x _
      dsimp only [h]
      by_cases hx : x = g₁ ∨ x = g₂
      · rcases hx with rfl | rfl <;> simp [h12.1, h12.2]
      · simp [hx]
    · rw [if_neg h12]
      symm
      apply Finset.prod_eq_zero_iff.mpr
      by_cases h1 : ω g₁ = 0
      · have h2 : ω g₂ ≠ 0 := fun h2 => h12 ⟨h1, h2⟩
        exact ⟨g₂, Finset.mem_univ _, by simp [h, h2]⟩
      · exact ⟨g₁, Finset.mem_univ _, by simp [h, h1]⟩
  simp_rw [hprod]
  rw [← Fintype.prod_sum h]
  have hpair_sub : ({g₁, g₂} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_sdiff hpair_sub]
  have hpair_prod : ∏ x ∈ ({g₁, g₂} : Finset α), ∑ q : Fin Q, h x q = 1 := by
    rw [Finset.prod_pair hne]
    simp [h]
  have hrest_prod : ∏ x ∈ Finset.univ \ ({g₁, g₂} : Finset α), ∑ q : Fin Q, h x q =
      (Q : ℝ) ^ (Fintype.card α - 2) := by
    have h1 : ∀ x ∈ Finset.univ \ ({g₁, g₂} : Finset α), ∑ q : Fin Q, h x q = (Q : ℝ) := by
      intro x hx
      have hnot : ¬ (x = g₁ ∨ x = g₂) := by
        have := (Finset.mem_sdiff.mp hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
        tauto
      simp [h, hnot]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_sdiff_of_subset hpair_sub,
      Finset.card_univ, Finset.card_pair hne]
  rw [hpair_prod, mul_one, hrest_prod]

private lemma prob_badCount_le {N d Q : ℕ} [NeZero Q]
    (hN2 : 2 ≤ N) (hQ : Q = 100 * (8 * d + 1) ^ 2) :
    prob Q (fun ω : Fin N × Fin N → Fin Q =>
      ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) ≤ (badCount N d Q ω : ℝ)) ≤ 1 / 5 := by
  classical
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  have hNpos : (0 : ℝ) < ((N ^ 2 : ℕ) : ℝ) := by positivity
  have hcard : Fintype.card (Fin N × Fin N) = N ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  have hle_sum : ∀ ω : Fin N × Fin N → Fin Q,
      (badCount N d Q ω : ℝ) ≤
        ∑ g : Fin N × Fin N, ∑ g' ∈ (gridBall N d g).erase g,
          (if ω g = 0 ∧ ω g' = 0 then (1 : ℝ) else 0) := by
    intro ω
    unfold badCount
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro g _
    split_ifs with h
    · rw [Nat.cast_one]
      obtain ⟨hg0, g', hg', hg'0⟩ := h
      have h1 : (1 : ℝ) = (if ω g = 0 ∧ ω g' = 0 then (1 : ℝ) else 0) := by simp [hg0, hg'0]
      calc (1 : ℝ) = (if ω g = 0 ∧ ω g' = 0 then (1 : ℝ) else 0) := h1
        _ ≤ _ := Finset.single_le_sum (f := fun x => if ω g = 0 ∧ ω x = 0 then (1 : ℝ) else 0)
            (fun x _ => by split_ifs <;> norm_num) hg'
    · rw [Nat.cast_zero]
      exact Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num)
  have htot : ∑ ω : Fin N × Fin N → Fin Q, (badCount N d Q ω : ℝ) ≤
      (N ^ 2 : ℝ) * ((8 * d + 1 : ℝ) ^ 2) * (Q : ℝ) ^ (N ^ 2 - 2) := by
    calc ∑ ω : Fin N × Fin N → Fin Q, (badCount N d Q ω : ℝ)
        ≤ ∑ ω : Fin N × Fin N → Fin Q, ∑ g : Fin N × Fin N,
            ∑ g' ∈ (gridBall N d g).erase g, (if ω g = 0 ∧ ω g' = 0 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum (fun ω _ => hle_sum ω)
      _ = ∑ g : Fin N × Fin N, ∑ g' ∈ (gridBall N d g).erase g,
            ∑ ω : Fin N × Fin N → Fin Q, (if ω g = 0 ∧ ω g' = 0 then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun g _ => Finset.sum_comm)
      _ = ∑ g : Fin N × Fin N, ∑ _g' ∈ (gridBall N d g).erase g, (Q : ℝ) ^ (N ^ 2 - 2) := by
          refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun g' hg' => ?_))
          rw [sum_pair_zero (Finset.ne_of_mem_erase hg').symm, hcard]
      _ = ∑ g : Fin N × Fin N, (((gridBall N d g).erase g).card : ℝ) * (Q : ℝ) ^ (N ^ 2 - 2) := by
          refine Finset.sum_congr rfl (fun g _ => by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ∑ _g : Fin N × Fin N, ((8 * d + 1 : ℝ) ^ 2) * (Q : ℝ) ^ (N ^ 2 - 2) := by
          apply Finset.sum_le_sum
          intro g _
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : ((gridBall N d g).erase g).card ≤ (8 * d + 1) ^ 2 :=
            (Finset.card_erase_le).trans (card_gridBall_le N d g)
          exact_mod_cast h1
      _ = (N ^ 2 : ℝ) * ((8 * d + 1 : ℝ) ^ 2) * (Q : ℝ) ^ (N ^ 2 - 2) := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
  have hmk := prob_markov (NeZero.pos Q)
    (fun ω : Fin N × Fin N → Fin Q => (badCount N d Q ω : ℝ))
    (fun ω => Nat.cast_nonneg _)
    (by positivity : (0 : ℝ) < ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)))
  refine hmk.trans ?_
  rw [hcard]
  have h2le : 2 ≤ N ^ 2 := by nlinarith
  have hQpow_split : (Q : ℝ) ^ (N ^ 2) = (Q : ℝ) ^ (N ^ 2 - 2) * (Q : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel h2le]
  have hQcast : (Q : ℝ) = 100 * (8 * (d : ℝ) + 1) ^ 2 := by exact_mod_cast hQ
  have hden : 0 < ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) * (Q : ℝ) ^ (N ^ 2) := by positivity
  calc (∑ ω : Fin N × Fin N → Fin Q, (badCount N d Q ω : ℝ)) /
          (((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) * (Q : ℝ) ^ (N ^ 2))
      ≤ ((N ^ 2 : ℝ) * ((8 * d + 1 : ℝ) ^ 2) * (Q : ℝ) ^ (N ^ 2 - 2)) /
          (((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) * (Q : ℝ) ^ (N ^ 2)) :=
        div_le_div_of_nonneg_right htot hden.le
    _ = 1 / 5 := by
        rw [hQpow_split, Nat.cast_pow]
        have hQpow_ne : (Q : ℝ) ^ (N ^ 2 - 2) ≠ 0 := by positivity
        have hN2_ne : (N : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hQpos.ne', hQpow_ne, hN2_ne]
        rw [hQcast]
        ring

/-! ### 5. Discrete walk & row/column harvest for any 1-Lipschitz function -/

private lemma walk_row {N : ℕ} (ψ : Point → ℝ)
    (hlip : ∀ p q, |ψ p - ψ q| ≤ dist p q)
    (y x₁ x₂ : Fin N) (h₁ : ψ (phi (x₁, y)) ≤ 0) (h₂ : 0 < ψ (phi (x₂, y))) :
    ∃ x : Fin N, |ψ (phi (x, y))| ≤ 1 / 4 := by
  have hwalk_inc : ∀ k (a b : Fin N), b.val = a.val + k →
      ψ (phi (a, y)) ≤ 0 → 0 < ψ (phi (b, y)) → ∃ x : Fin N, |ψ (phi (x, y))| ≤ 1 / 4 := by
    intro k
    induction k with
    | zero =>
      intro a b hab ha hb
      have : a = b := Fin.ext (by omega)
      subst this; linarith
    | succ k ih =>
      intro a b hab ha hb
      let a' : Fin N := ⟨a.val + 1, by omega⟩
      by_cases ha' : ψ (phi (a', y)) ≤ 0
      · exact ih a' b (by simp [a']; omega) ha' hb
      · have hpos : 0 < ψ (phi (a', y)) := lt_of_not_ge ha'
        have hdiff := hlip (phi (a', y)) (phi (a, y))
        rw [dist_phi_row_step a' a y (Or.inr (by simp [a']))] at hdiff
        rw [abs_le] at hdiff
        refine ⟨a', abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hwalk_dec : ∀ k (a b : Fin N), a.val = b.val + k →
      ψ (phi (a, y)) ≤ 0 → 0 < ψ (phi (b, y)) → ∃ x : Fin N, |ψ (phi (x, y))| ≤ 1 / 4 := by
    intro k
    induction k with
    | zero =>
      intro a b hab ha hb
      have : a = b := Fin.ext (by omega)
      subst this; linarith
    | succ k ih =>
      intro a b hab ha hb
      let b' : Fin N := ⟨b.val + 1, by omega⟩
      by_cases hb' : ψ (phi (b', y)) ≤ 0
      · have hdiff := hlip (phi (b, y)) (phi (b', y))
        rw [dist_phi_row_step b b' y (Or.inl (by simp [b']))] at hdiff
        rw [abs_le] at hdiff
        exact ⟨b, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact ih a b' (by simp [b']; omega) ha (lt_of_not_ge hb')
  rcases le_total x₁.val x₂.val with hle | hle
  · exact hwalk_inc (x₂.val - x₁.val) x₁ x₂ (by omega) h₁ h₂
  · exact hwalk_dec (x₁.val - x₂.val) x₁ x₂ (by omega) h₁ h₂

private lemma walk_col {N : ℕ} (ψ : Point → ℝ)
    (hlip : ∀ p q, |ψ p - ψ q| ≤ dist p q)
    (x y₁ y₂ : Fin N) (h₁ : ψ (phi (x, y₁)) ≤ 0) (h₂ : 0 < ψ (phi (x, y₂))) :
    ∃ y : Fin N, |ψ (phi (x, y))| ≤ 1 / 4 := by
  have hwalk_inc : ∀ k (a b : Fin N), b.val = a.val + k →
      ψ (phi (x, a)) ≤ 0 → 0 < ψ (phi (x, b)) → ∃ y : Fin N, |ψ (phi (x, y))| ≤ 1 / 4 := by
    intro k
    induction k with
    | zero =>
      intro a b hab ha hb
      have : a = b := Fin.ext (by omega)
      subst this; linarith
    | succ k ih =>
      intro a b hab ha hb
      let a' : Fin N := ⟨a.val + 1, by omega⟩
      by_cases ha' : ψ (phi (x, a')) ≤ 0
      · exact ih a' b (by simp [a']; omega) ha' hb
      · have hpos : 0 < ψ (phi (x, a')) := lt_of_not_ge ha'
        have hdiff := hlip (phi (x, a')) (phi (x, a))
        rw [dist_phi_col_step x a' a (Or.inr (by simp [a']))] at hdiff
        rw [abs_le] at hdiff
        refine ⟨a', abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hwalk_dec : ∀ k (a b : Fin N), a.val = b.val + k →
      ψ (phi (x, a)) ≤ 0 → 0 < ψ (phi (x, b)) → ∃ y : Fin N, |ψ (phi (x, y))| ≤ 1 / 4 := by
    intro k
    induction k with
    | zero =>
      intro a b hab ha hb
      have : a = b := Fin.ext (by omega)
      subst this; linarith
    | succ k ih =>
      intro a b hab ha hb
      let b' : Fin N := ⟨b.val + 1, by omega⟩
      by_cases hb' : ψ (phi (x, b')) ≤ 0
      · have hdiff := hlip (phi (x, b)) (phi (x, b'))
        rw [dist_phi_col_step x b b' (Or.inl (by simp [b']))] at hdiff
        rw [abs_le] at hdiff
        exact ⟨b, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact ih a b' (by simp [b']; omega) ha (lt_of_not_ge hb')
  rcases le_total y₁.val y₂.val with hle | hle
  · exact hwalk_inc (y₂.val - y₁.val) y₁ y₂ (by omega) h₁ h₂
  · exact hwalk_dec (y₁.val - y₂.val) y₁ y₂ (by omega) h₁ h₂

private lemma mixed_rows_or_cols {N : ℕ} (H : Finset (Fin N × Fin N))
    (hlo : 3 * N ^ 2 ≤ 10 * H.card) (hhi : 10 * H.card ≤ 7 * N ^ 2) :
    3 * N ≤ 10 * (Finset.univ.filter (fun y : Fin N =>
      (∃ x : Fin N, (x, y) ∈ H) ∧ (∃ x : Fin N, (x, y) ∉ H))).card ∨
    3 * N ≤ 10 * (Finset.univ.filter (fun x : Fin N =>
      (∃ y : Fin N, (x, y) ∈ H) ∧ (∃ y : Fin N, (x, y) ∉ H))).card := by
  classical
  let fullR := Finset.univ.filter (fun y : Fin N => ∀ x : Fin N, (x, y) ∈ H)
  let emptyR := Finset.univ.filter (fun y : Fin N => ∀ x : Fin N, (x, y) ∉ H)
  let mixR := Finset.univ.filter (fun y : Fin N =>
    (∃ x : Fin N, (x, y) ∈ H) ∧ (∃ x : Fin N, (x, y) ∉ H))
  by_cases hfe : fullR.Nonempty ∧ emptyR.Nonempty
  · right
    obtain ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := hfe
    have h1 := (Finset.mem_filter.mp hy₁).2
    have h2 := (Finset.mem_filter.mp hy₂).2
    have hall : Finset.univ.filter (fun x : Fin N =>
        (∃ y : Fin N, (x, y) ∈ H) ∧ (∃ y : Fin N, (x, y) ∉ H)) = Finset.univ :=
      Finset.filter_true_of_mem (fun x _ => ⟨⟨y₁, h1 x⟩, ⟨y₂, h2 x⟩⟩)
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega
  · left
    by_cases hf : fullR.Nonempty
    · have he : emptyR = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => hfe ⟨hf, h⟩)
      -- Every element outside H lies in mixR
      have hsub : (Finset.univ \ H) ⊆ Finset.univ ×ˢ mixR := by
        intro g hg
        have hgH : g ∉ H := (Finset.mem_sdiff.mp hg).2
        refine Finset.mem_product.mpr ⟨Finset.mem_univ g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ g.2, ?_, ⟨g.1, hgH⟩⟩⟩
        by_contra hnone
        have hmem : g.2 ∈ emptyR := Finset.mem_filter.mpr
          ⟨Finset.mem_univ g.2, fun x hx => hnone ⟨x, hx⟩⟩
        rw [he] at hmem
        exact Finset.notMem_empty _ hmem
      have hcard : N ^ 2 - H.card ≤ N * mixR.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, ← sq, Finset.card_product, Finset.card_univ,
          Fintype.card_fin] at h1
        exact h1
      have hN0 : N = 0 ∨ 0 < N := Nat.eq_zero_or_pos N
      rcases hN0 with rfl | hpos
      · omega
      · have hsub' : 3 * N ^ 2 ≤ 10 * (N ^ 2 - H.card) := by omega
        have hmul : 10 * (N ^ 2 - H.card) ≤ 10 * (N * mixR.card) := by omega
        have hstep : 3 * N * N ≤ (10 * mixR.card) * N := by nlinarith
        exact Nat.le_of_mul_le_mul_right hstep hpos
    · have hf0 : fullR = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
      -- Every element of H lies in mixR
      have hsub : H ⊆ Finset.univ ×ˢ mixR := by
        intro g hg
        refine Finset.mem_product.mpr ⟨Finset.mem_univ g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ g.2, ⟨g.1, hg⟩, ?_⟩⟩
        by_contra hnone
        have hmem : g.2 ∈ fullR := Finset.mem_filter.mpr ⟨Finset.mem_univ g.2, fun x => by
          by_contra hx; exact hnone ⟨x, hx⟩⟩
        rw [hf0] at hmem
        exact Finset.notMem_empty _ hmem
      have hcard : H.card ≤ N * mixR.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have hN0 : N = 0 ∨ 0 < N := Nat.eq_zero_or_pos N
      rcases hN0 with rfl | hpos
      · omega
      · have hstep : 3 * N * N ≤ (10 * mixR.card) * N := by nlinarith
        exact Nat.le_of_mul_le_mul_right hstep hpos

private lemma harvest_separated_points {d M : ℕ} (hd : 0 < d) (hM : 4 ≤ M)
    (ψ : Point → ℝ) (hlip : ∀ p q, |ψ p - ψ q| ≤ dist p q)
    (hlo : 3 * (12 * d * M) ^ 2 ≤
      10 * (Finset.univ.filter (fun g : Fin (12 * d * M) × Fin (12 * d * M) => ψ (phi g) ≤ 0)).card)
    (hhi : 10 * (Finset.univ.filter (fun g : Fin (12 * d * M) × Fin (12 * d * M) => ψ (phi g) ≤ 0)).card ≤
      7 * (12 * d * M) ^ 2) :
    ∃ u : Fin (M / 4) → Fin (12 * d * M) × Fin (12 * d * M),
      (∀ t, |ψ (phi (u t))| ≤ 1 / 4) ∧
      Pairwise (fun i j => Disjoint (gridBall (12 * d * M) d (u i)) (gridBall (12 * d * M) d (u j))) := by
  classical
  set N := 12 * d * M with hN_def
  let H := Finset.univ.filter (fun g : Fin N × Fin N => ψ (phi g) ≤ 0)
  have h12d : 0 < 12 * d := by omega
  have hpigeon : ∀ S : Finset (Fin N), 3 * N ≤ 10 * S.card →
      ∃ r : Fin (12 * d), M / 4 ≤ (S.filter (fun i => i.val % (12 * d) = r.val)).card := by
    intro S hS
    by_contra hlt
    have hall : ∀ r : Fin (12 * d), (S.filter (fun i => i.val % (12 * d) = r.val)).card < M / 4 :=
      fun r => lt_of_not_ge (fun h => hlt ⟨r, h⟩)
    have hsum : ∑ r : Fin (12 * d), (S.filter (fun i => i.val % (12 * d) = r.val)).card = S.card := by
      have hfib := Finset.sum_fiberwise S (fun i : Fin N => (⟨i.val % (12 * d), Nat.mod_lt _ h12d⟩ : Fin (12 * d))) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
      rw [← hfib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      congr 1; ext i; simp [Fin.ext_iff]
    have hbd : S.card < (12 * d) * (M / 4) := by
      rw [← hsum]
      calc ∑ r : Fin (12 * d), (S.filter (fun i => i.val % (12 * d) = r.val)).card
          < ∑ _r : Fin (12 * d), (M / 4) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, h12d⟩, Finset.mem_univ _⟩ (fun r _ => hall r)
        _ = (12 * d) * (M / 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h4 : 4 * (M / 4) ≤ M := Nat.mul_div_le M 4
    have hmul : 4 * S.card < 4 * ((12 * d) * (M / 4)) := by omega
    have h12dm : 4 * ((12 * d) * (M / 4)) ≤ 12 * d * M := by nlinarith only [h4]
    have hltM : 4 * S.card < 12 * d * M := lt_of_lt_of_le hmul h12dm
    omega
  rcases mixed_rows_or_cols H hlo hhi with hrows | hcols
  · let S := Finset.univ.filter (fun y : Fin N =>
      (∃ x : Fin N, (x, y) ∈ H) ∧ (∃ x : Fin N, (x, y) ∉ H))
    obtain ⟨r, hr⟩ := hpigeon S hrows
    let Sr := S.filter (fun y => y.val % (12 * d) = r.val)
    have hSr : M / 4 ≤ Sr.card := hr
    let emb : Fin (M / 4) → Fin N := fun t => Sr.orderEmbOfFin rfl (Fin.castLE hSr t)
    have hemb_mem : ∀ t, emb t ∈ Sr := fun t => Finset.orderEmbOfFin_mem Sr rfl _
    have hemb_inj : Function.Injective emb :=
      (Sr.orderEmbOfFin rfl).injective.comp (Fin.castLE_injective hSr)
    have hex : ∀ y ∈ Sr, ∃ x : Fin N, |ψ (phi (x, y))| ≤ 1 / 4 := by
      intro y hy
      have hyS := (Finset.mem_filter.mp hy).1
      obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := (Finset.mem_filter.mp hyS).2
      have h1 : ψ (phi (x₁, y)) ≤ 0 := (Finset.mem_filter.mp hx₁).2
      have h2 : 0 < ψ (phi (x₂, y)) := lt_of_not_ge (fun h => hx₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      exact walk_row ψ hlip y x₁ x₂ h1 h2
    choose xOf hxOf using hex
    refine ⟨fun t => (xOf (emb t) (hemb_mem t), emb t),
      fun t => hxOf (emb t) (hemb_mem t), ?_⟩
    intro i j hij
    apply gridBall_disjoint
    apply dist_phi_ge_of_snd
    have hne : emb i ≠ emb j := fun h => hij (hemb_inj h)
    have hmod_i : (emb i).val % (12 * d) = r.val := (Finset.mem_filter.mp (hemb_mem i)).2
    have hmod_j : (emb j).val % (12 * d) = r.val := (Finset.mem_filter.mp (hemb_mem j)).2
    have hne_val : (emb i).val ≠ (emb j).val := fun h => hne (Fin.ext h)
    dsimp only
    have hdiv1 := Nat.div_add_mod (emb i).val (12 * d)
    have hdiv2 := Nat.div_add_mod (emb j).val (12 * d)
    rw [hmod_i] at hdiv1; rw [hmod_j] at hdiv2
    have hqne : (emb i).val / (12 * d) ≠ (emb j).val / (12 * d) := by
      intro hq; rw [hq] at hdiv1; omega
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · have : (12 * d) * ((emb i).val / (12 * d)) + 12 * d ≤ (12 * d) * ((emb j).val / (12 * d)) := by nlinarith
      omega
    · have : (12 * d) * ((emb j).val / (12 * d)) + 12 * d ≤ (12 * d) * ((emb i).val / (12 * d)) := by nlinarith
      omega
  · let S := Finset.univ.filter (fun x : Fin N =>
      (∃ y : Fin N, (x, y) ∈ H) ∧ (∃ y : Fin N, (x, y) ∉ H))
    obtain ⟨r, hr⟩ := hpigeon S hcols
    let Sr := S.filter (fun x => x.val % (12 * d) = r.val)
    have hSr : M / 4 ≤ Sr.card := hr
    let emb : Fin (M / 4) → Fin N := fun t => Sr.orderEmbOfFin rfl (Fin.castLE hSr t)
    have hemb_mem : ∀ t, emb t ∈ Sr := fun t => Finset.orderEmbOfFin_mem Sr rfl _
    have hemb_inj : Function.Injective emb :=
      (Sr.orderEmbOfFin rfl).injective.comp (Fin.castLE_injective hSr)
    have hex : ∀ x ∈ Sr, ∃ y : Fin N, |ψ (phi (x, y))| ≤ 1 / 4 := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      obtain ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := (Finset.mem_filter.mp hxS).2
      have h1 : ψ (phi (x, y₁)) ≤ 0 := (Finset.mem_filter.mp hy₁).2
      have h2 : 0 < ψ (phi (x, y₂)) := lt_of_not_ge (fun h => hy₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      exact walk_col ψ hlip x y₁ y₂ h1 h2
    choose yOf hyOf using hex
    refine ⟨fun t => (emb t, yOf (emb t) (hemb_mem t)),
      fun t => hyOf (emb t) (hemb_mem t), ?_⟩
    intro i j hij
    apply gridBall_disjoint
    apply dist_phi_ge_of_fst
    have hne : emb i ≠ emb j := fun h => hij (hemb_inj h)
    have hmod_i : (emb i).val % (12 * d) = r.val := (Finset.mem_filter.mp (hemb_mem i)).2
    have hmod_j : (emb j).val % (12 * d) = r.val := (Finset.mem_filter.mp (hemb_mem j)).2
    have hne_val : (emb i).val ≠ (emb j).val := fun h => hne (Fin.ext h)
    dsimp only
    have hdiv1 := Nat.div_add_mod (emb i).val (12 * d)
    have hdiv2 := Nat.div_add_mod (emb j).val (12 * d)
    rw [hmod_i] at hdiv1; rw [hmod_j] at hdiv2
    have hqne : (emb i).val / (12 * d) ≠ (emb j).val / (12 * d) := by
      intro hq; rw [hq] at hdiv1; omega
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · have : (12 * d) * ((emb i).val / (12 * d)) + 12 * d ≤ (12 * d) * ((emb j).val / (12 * d)) := by nlinarith
      omega
    · have : (12 * d) * ((emb j).val / (12 * d)) + 12 * d ≤ (12 * d) * ((emb i).val / (12 * d)) := by nlinarith
      omega

/-! ### 6. Finite 1-Lipschitz net for all circles on `[0, N/4]²` -/

private abbrev NetIdx (N : ℕ) :=
  (Fin (20 * N ^ 2 + 1) × Fin (20 * N ^ 2 + 1) × Fin (8 * N ^ 2 + 1)) ⊕
  (Fin (32 * N + 1) × Fin (32 * N + 1) × Fin (8 * N + 1))

private lemma card_netIdx_le {N : ℕ} (hN : 12 ≤ N) :
    Fintype.card (NetIdx N) ≤ 5000 * N ^ 6 := by
  simp only [NetIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 : (20 * N ^ 2 + 1) ≤ 21 * N ^ 2 := by nlinarith
  have h2 : (8 * N ^ 2 + 1) ≤ 9 * N ^ 2 := by nlinarith
  have h3 : (32 * N + 1) ≤ 33 * N := by omega
  have h4 : (8 * N + 1) ≤ 9 * N := by omega
  have ha : (20 * N ^ 2 + 1) * ((20 * N ^ 2 + 1) * (8 * N ^ 2 + 1)) ≤ 3969 * N ^ 6 := by
    calc (20 * N ^ 2 + 1) * ((20 * N ^ 2 + 1) * (8 * N ^ 2 + 1))
        ≤ (21 * N ^ 2) * ((21 * N ^ 2) * (9 * N ^ 2)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h2)
      _ = 3969 * N ^ 6 := by ring
  have hb : (32 * N + 1) * ((32 * N + 1) * (8 * N + 1)) ≤ 1000 * N ^ 6 := by
    have hN3 : 1000 ≤ N ^ 3 := by nlinarith
    calc (32 * N + 1) * ((32 * N + 1) * (8 * N + 1))
        ≤ (33 * N) * ((33 * N) * (9 * N)) := Nat.mul_le_mul h3 (Nat.mul_le_mul h3 h4)
      _ = 9801 * N ^ 3 := by ring
      _ ≤ 1000 * N ^ 6 := by nlinarith
  omega

private noncomputable def netFn (N : ℕ) (idx : NetIdx N) (p : Point) : ℝ :=
  match idx with
  | Sum.inl (a, b, c) =>
    let ox : ℝ := ((a.val : ℝ) - (10 * N ^ 2 : ℝ)) / 8
    let oy : ℝ := ((b.val : ℝ) - (10 * N ^ 2 : ℝ)) / 8
    let r' : ℝ := (c.val : ℝ) / 8
    dist p (mkPt ox oy) - r'
  | Sum.inr (a, b, c) =>
    let ux : ℝ := ((a.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))
    let uy : ℝ := ((b.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))
    let s' : ℝ := ((c.val : ℝ) - (4 * N : ℝ)) / 8
    let p₀ : Point := mkPt ((N : ℝ) / 8) ((N : ℝ) / 8)
    let normU : ℝ := Real.sqrt (ux ^ 2 + uy ^ 2)
    if normU ≤ 1 then s' - dot2 (mkPt ux uy) (p - p₀)
    else s' - dot2 (mkPt (ux / normU) (uy / normU)) (p - p₀)

private lemma netFn_lipschitz (N : ℕ) (idx : NetIdx N) (p q : Point) :
    |netFn N idx p - netFn N idx q| ≤ dist p q := by
  rcases idx with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · simp only [netFn, sub_sub_sub_cancel_right]
    exact abs_dist_sub_le p q _
  · dsimp only [netFn]
    have hdot_lip : ∀ u : Point, u 0 ^ 2 + u 1 ^ 2 ≤ 1 →
        |(dot2 u (q - mkPt ((N : ℝ) / 8) ((N : ℝ) / 8))) -
         (dot2 u (p - mkPt ((N : ℝ) / 8) ((N : ℝ) / 8)))| ≤ dist p q := by
      intro u hu
      have hdiff : dot2 u (q - mkPt ((N : ℝ) / 8) ((N : ℝ) / 8)) -
          dot2 u (p - mkPt ((N : ℝ) / 8) ((N : ℝ) / 8)) =
          u 0 * (q 0 - p 0) + u 1 * (q 1 - p 1) := by
        simp only [dot2, PiLp.sub_apply]
        ring
      rw [hdiff]
      have hcs : (u 0 * (q 0 - p 0) + u 1 * (q 1 - p 1)) ^ 2 ≤
          (u 0 ^ 2 + u 1 ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
        nlinarith [sq_nonneg (u 0 * (q 1 - p 1) - u 1 * (q 0 - p 0))]
      have hsq : (u 0 * (q 0 - p 0) + u 1 * (q 1 - p 1)) ^ 2 ≤ dist p q ^ 2 := by
        rw [dist_sq_eq]
        nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
      have habs : |u 0 * (q 0 - p 0) + u 1 * (q 1 - p 1)| ^ 2 ≤ dist p q ^ 2 := by
        rwa [sq_abs]
      nlinarith [abs_nonneg (u 0 * (q 0 - p 0) + u 1 * (q 1 - p 1)),
        dist_nonneg (x := p) (y := q)]
    split_ifs with hle
    · simpa [sub_sub_sub_cancel_left] using hdot_lip (mkPt _ _) (by
        simp only [mkPt_zero, mkPt_one]
        nlinarith [Real.sq_sqrt (show 0 ≤ (((a.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))) ^ 2 +
          (((b.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))) ^ 2 by positivity),
          Real.sqrt_nonneg ((((a.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))) ^ 2 +
          (((b.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))) ^ 2)])
    · have hgt : 1 < Real.sqrt ((((a.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))) ^ 2 +
          (((b.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))) ^ 2) := lt_of_not_ge hle
      have hnorm_pos : 0 < Real.sqrt ((((a.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))) ^ 2 +
          (((b.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))) ^ 2) := by linarith
      simpa [sub_sub_sub_cancel_left] using hdot_lip (mkPt _ _) (by
        simp only [mkPt_zero, mkPt_one]
        set ux := ((a.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))
        set uy := ((b.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))
        have hsq : Real.sqrt (ux ^ 2 + uy ^ 2) ^ 2 = ux ^ 2 + uy ^ 2 :=
          Real.sq_sqrt (by positivity)
        rw [div_pow ux, div_pow uy, ← add_div, hsq, div_self (by nlinarith)])

private lemma round_to_grid_int {K : ℕ} {x : ℝ} (hlo : -(K : ℝ) ≤ x) (hhi : x ≤ (K : ℝ)) :
    ∃ a : Fin (2 * K + 1), |x - ((a.val : ℝ) - (K : ℝ))| ≤ 1 := by
  let m : ℕ := Int.toNat ⌊x + (K : ℝ)⌋
  have hnonneg : (0 : ℤ) ≤ ⌊x + (K : ℝ)⌋ := Int.floor_nonneg.mpr (by linarith)
  have hm_eq : (m : ℝ) = (⌊x + (K : ℝ)⌋ : ℝ) := by
    have : (m : ℤ) = ⌊x + (K : ℝ)⌋ := Int.toNat_of_nonneg hnonneg
    exact_mod_cast this
  have hle1 : (m : ℝ) ≤ x + (K : ℝ) := hm_eq ▸ Int.floor_le _
  have hlt1 : x + (K : ℝ) < (m : ℝ) + 1 := hm_eq ▸ Int.lt_floor_add_one _
  have hm_lt : m < 2 * K + 1 := by
    have : (m : ℝ) < (2 * K + 1 : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨⟨m, hm_lt⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma trunc_towards_zero {K : ℕ} (hK : 0 < K) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ a : Fin (2 * K + 1),
      |((a.val : ℝ) - (K : ℝ)) / (K : ℝ)| ≤ |x| ∧
      |x - ((a.val : ℝ) - (K : ℝ)) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [abs_le] at hx
  by_cases hx0 : 0 ≤ x
  · let m : ℕ := Nat.floor ((K : ℝ) * x)
    have hm_le : (m : ℝ) ≤ (K : ℝ) * x := Nat.floor_le (by positivity)
    have hm_lt : (K : ℝ) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmK : m ≤ K := by
      have : (m : ℝ) ≤ (K : ℝ) := by nlinarith
      exact_mod_cast this
    refine ⟨⟨K + m, by omega⟩, ?_, ?_⟩
    · have hval : (((K + m : ℕ) : ℝ) - (K : ℝ)) / (K : ℝ) = (m : ℝ) / (K : ℝ) := by
        push_cast; ring
      rw [hval, abs_of_nonneg (by positivity), abs_of_nonneg hx0, div_le_iff₀ hKpos]
      linarith
    · have hval : (((K + m : ℕ) : ℝ) - (K : ℝ)) / (K : ℝ) = (m : ℝ) / (K : ℝ) := by
        push_cast; ring
      rw [hval, abs_le]
      constructor
      · rw [show x - (m : ℝ) / (K : ℝ) = ((K : ℝ) * x - (m : ℝ)) / (K : ℝ) by field_simp [hKpos.ne']]
        have : (0 : ℝ) ≤ ((K : ℝ) * x - (m : ℝ)) / (K : ℝ) := div_nonneg (by linarith) hKpos.le
        linarith [show (0 : ℝ) < 1 / (K : ℝ) by positivity]
      · rw [show x - (m : ℝ) / (K : ℝ) = ((K : ℝ) * x - (m : ℝ)) / (K : ℝ) by field_simp [hKpos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hKpos.le
  · have hxneg : x < 0 := lt_of_not_ge hx0
    let m : ℕ := Nat.floor ((K : ℝ) * (-x))
    have hm_le : (m : ℝ) ≤ (K : ℝ) * (-x) := Nat.floor_le (by nlinarith)
    have hm_lt : (K : ℝ) * (-x) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmK : m ≤ K := by
      have : (m : ℝ) ≤ (K : ℝ) := by nlinarith
      exact_mod_cast this
    refine ⟨⟨K - m, by omega⟩, ?_, ?_⟩
    · have hval : (((K - m : ℕ) : ℝ) - (K : ℝ)) / (K : ℝ) = -((m : ℝ) / (K : ℝ)) := by
        rw [Nat.cast_sub hmK]; ring
      rw [hval, abs_neg, abs_of_nonneg (by positivity), abs_of_neg hxneg, div_le_iff₀ hKpos]
      linarith
    · have hval : (((K - m : ℕ) : ℝ) - (K : ℝ)) / (K : ℝ) = -((m : ℝ) / (K : ℝ)) := by
        rw [Nat.cast_sub hmK]; ring
      rw [hval, abs_le]
      constructor
      · rw [show x - -((m : ℝ) / (K : ℝ)) = ((m : ℝ) - (K : ℝ) * (-x)) / (K : ℝ) by
          field_simp [hKpos.ne']; ring]
        rw [show -(1 / (K : ℝ)) = (-1) / (K : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hKpos.le
      · rw [show x - -((m : ℝ) / (K : ℝ)) = ((m : ℝ) - (K : ℝ) * (-x)) / (K : ℝ) by
          field_simp [hKpos.ne']; ring]
        have : ((m : ℝ) - (K : ℝ) * (-x)) / (K : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hKpos.le
        linarith [show (0 : ℝ) < 1 / (K : ℝ) by positivity]

private lemma exists_net_approx_large {N : ℕ} (hN : 12 ≤ N)
    (o : Point) (r : ℝ) (hr_big : (N : ℝ) ^ 2 / 2 < r)
    (hL_bounds : |dist o (mkPt ((N : ℝ) / 8) ((N : ℝ) / 8)) - r| ≤ (N : ℝ) / 4)
    (hphi_box : ∀ g : Fin N × Fin N,
      0 ≤ phi g 0 ∧ phi g 0 ≤ (N : ℝ) / 4 ∧ 0 ≤ phi g 1 ∧ phi g 1 ≤ (N : ℝ) / 4)
    (hphi_p0 : ∀ g : Fin N × Fin N, dist (phi g) (mkPt ((N : ℝ) / 8) ((N : ℝ) / 8)) ≤ (N : ℝ) / 4) :
    ∃ idx : NetIdx N, ∀ g : Fin N × Fin N,
      |(dist (phi g) o - r) - netFn N idx (phi g)| < 1 / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let p₀ : Point := mkPt ((N : ℝ) / 8) ((N : ℝ) / 8)
  have hN12 : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set L : ℝ := dist o p₀ with hL_def
  have hL_ge : (N : ℝ) ^ 2 / 4 ≤ L := by
    rw [abs_le] at hL_bounds
    nlinarith only [hL_bounds.1, hr_big, hN12]
  have hL_pos : 0 < L := by nlinarith only [hL_ge, hN12]
  let u : Point := mkPt ((o 0 - p₀ 0) / L) ((o 1 - p₀ 1) / L)
  have hu_norm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    simp only [u, mkPt_zero, mkPt_one]
    rw [div_pow, div_pow, ← add_div, ← dist_sq_eq o p₀, ← hL_def, div_self (by positivity)]
  have hu0_le : |u 0| ≤ 1 := by
    have h1 : u 0 ^ 2 ≤ 1 := by nlinarith only [hu_norm, sq_nonneg (u 1)]
    rw [← sq_abs] at h1
    nlinarith only [h1, abs_nonneg (u 0)]
  have hu1_le : |u 1| ≤ 1 := by
    have h1 : u 1 ^ 2 ≤ 1 := by nlinarith only [hu_norm, sq_nonneg (u 0)]
    rw [← sq_abs] at h1
    nlinarith only [h1, abs_nonneg (u 1)]
  obtain ⟨a, ha_le, ha_err⟩ := trunc_towards_zero (K := 16 * N) (by omega) hu0_le
  obtain ⟨b, hb_le, hb_err⟩ := trunc_towards_zero (K := 16 * N) (by omega) hu1_le
  have hs_le : |8 * (L - r)| ≤ (4 * N : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith only [hL_bounds]
  obtain ⟨c, hc⟩ := round_to_grid_int (K := 4 * N) (x := 8 * (L - r))
    (by push_cast; rw [abs_le] at hs_le; linarith only [hs_le.1])
    (by push_cast; rw [abs_le] at hs_le; linarith only [hs_le.2])
  let a' : Fin (32 * N + 1) := ⟨a.val, by omega⟩
  let b' : Fin (32 * N + 1) := ⟨b.val, by omega⟩
  let c' : Fin (8 * N + 1) := ⟨c.val, by omega⟩
  refine ⟨Sum.inr (a', b', c'), fun g => ?_⟩
  set ux : ℝ := ((a.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))
  set uy : ℝ := ((b.val : ℝ) - (16 * N : ℝ)) / (16 * (N : ℝ))
  set s' : ℝ := ((c.val : ℝ) - (4 * N : ℝ)) / 8
  have hu'_sq : ux ^ 2 + uy ^ 2 ≤ 1 := by
    have h1 : ux ^ 2 ≤ u 0 ^ 2 := by
      rw [← sq_abs ux, ← sq_abs (u 0)]
      have ha' : |ux| ≤ |u 0| := by simpa [ux] using ha_le
      nlinarith only [ha', abs_nonneg ux, abs_nonneg (u 0)]
    have h2 : uy ^ 2 ≤ u 1 ^ 2 := by
      rw [← sq_abs uy, ← sq_abs (u 1)]
      have hb' : |uy| ≤ |u 1| := by simpa [uy] using hb_le
      nlinarith only [hb', abs_nonneg uy, abs_nonneg (u 1)]
    linarith only [h1, h2, hu_norm]
  have hnorm_le : Real.sqrt (ux ^ 2 + uy ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt hu'_sq).trans (by simp)
  have hnet_eq : netFn N (Sum.inr (a', b', c')) (phi g) = s' - dot2 (mkPt ux uy) (phi g - p₀) := by
    dsimp only [netFn]
    rw [if_pos hnorm_le]
  rw [hnet_eq]
  have hvp : dist (phi g) p₀ ≤ (N : ℝ) / 4 := hphi_p0 g
  have hdot_abs : |dot2 u (phi g - p₀)| ≤ dist (phi g) p₀ := by
    have hcs : (dot2 u (phi g - p₀)) ^ 2 ≤
        (u 0 ^ 2 + u 1 ^ 2) * ((phi g 0 - p₀ 0) ^ 2 + (phi g 1 - p₀ 1) ^ 2) := by
      simp only [dot2, PiLp.sub_apply]
      have hid : (u 0 * (phi g 0 - p₀ 0) + u 1 * (phi g 1 - p₀ 1)) ^ 2 +
          (u 0 * (phi g 1 - p₀ 1) - u 1 * (phi g 0 - p₀ 0)) ^ 2 =
          (u 0 ^ 2 + u 1 ^ 2) * ((phi g 0 - p₀ 0) ^ 2 + (phi g 1 - p₀ 1) ^ 2) := by ring
      linarith only [hid, sq_nonneg (u 0 * (phi g 1 - p₀ 1) - u 1 * (phi g 0 - p₀ 0))]
    rw [hu_norm, one_mul, ← dist_sq_eq (phi g) p₀, ← sq_abs] at hcs
    nlinarith only [hcs, abs_nonneg (dot2 u (phi g - p₀)), dist_nonneg (x := phi g) (y := p₀)]
  have hL_sub_pos : L / 2 ≤ L - dot2 u (phi g - p₀) := by
    rw [abs_le] at hdot_abs
    nlinarith only [hdot_abs.2, hvp, hL_ge, hN12]
  have hsag : |dist (phi g) o - (L - dot2 u (phi g - p₀))| ≤ 1 / 4 := by
    have hsq_id : dist (phi g) o ^ 2 - (L - dot2 u (phi g - p₀)) ^ 2 =
        dist (phi g) p₀ ^ 2 - (dot2 u (phi g - p₀)) ^ 2 := by
      rw [dist_sq_eq (phi g) o, dist_sq_eq (phi g) p₀]
      simp only [dot2, u, mkPt_zero, mkPt_one, PiLp.sub_apply]
      have hL2 : (o 0 - p₀ 0) ^ 2 + (o 1 - p₀ 1) ^ 2 = L ^ 2 := (dist_sq_eq o p₀).symm
      have hcalc : (phi g 0 - o 0) ^ 2 + (phi g 1 - o 1) ^ 2 =
          ((phi g 0 - p₀ 0) ^ 2 + (phi g 1 - p₀ 1) ^ 2) +
          ((o 0 - p₀ 0) ^ 2 + (o 1 - p₀ 1) ^ 2) -
          2 * ((o 0 - p₀ 0) * (phi g 0 - p₀ 0) + (o 1 - p₀ 1) * (phi g 1 - p₀ 1)) := by ring
      rw [hcalc, hL2]
      field_simp [hL_pos.ne']
      ring
    have hnonneg : 0 ≤ dist (phi g) o ^ 2 - (L - dot2 u (phi g - p₀)) ^ 2 := by
      rw [hsq_id]
      have : |dot2 u (phi g - p₀)| ^ 2 ≤ dist (phi g) p₀ ^ 2 := by
        nlinarith only [hdot_abs, abs_nonneg (dot2 u (phi g - p₀)), dist_nonneg (x := phi g) (y := p₀)]
      rw [sq_abs] at this
      linarith only [this]
    have hupper : dist (phi g) o ^ 2 - (L - dot2 u (phi g - p₀)) ^ 2 ≤ ((N : ℝ) / 4) ^ 2 := by
      rw [hsq_id]
      have h1 : dist (phi g) p₀ ^ 2 ≤ ((N : ℝ) / 4) ^ 2 := by
        nlinarith only [hvp, dist_nonneg (x := phi g) (y := p₀), hNpos]
      linarith only [h1, sq_nonneg (dot2 u (phi g - p₀))]
    have hsum_ge : L ≤ dist (phi g) o + (L - dot2 u (phi g - p₀)) := by
      have hdist_ge : L / 2 ≤ dist (phi g) o := by
        have : L ≤ dist (phi g) o + dist (phi g) p₀ := by
          rw [hL_def, dist_comm o p₀]
          calc dist p₀ o ≤ dist p₀ (phi g) + dist (phi g) o := dist_triangle _ _ _
            _ = dist (phi g) o + dist (phi g) p₀ := by rw [dist_comm p₀ (phi g), add_comm]
        nlinarith only [this, hvp, hL_ge, hN12]
      linarith only [hdist_ge, hL_sub_pos]
    have hdiff_nonneg : 0 ≤ dist (phi g) o - (L - dot2 u (phi g - p₀)) := by
      nlinarith only [hnonneg, hsum_ge, hL_pos]
    have hdiff_le : dist (phi g) o - (L - dot2 u (phi g - p₀)) ≤ 1 / 4 := by
      have hfac : (dist (phi g) o - (L - dot2 u (phi g - p₀))) *
          (dist (phi g) o + (L - dot2 u (phi g - p₀))) ≤ ((N : ℝ) / 4) ^ 2 := by
        have hring : (dist (phi g) o - (L - dot2 u (phi g - p₀))) *
            (dist (phi g) o + (L - dot2 u (phi g - p₀))) =
            dist (phi g) o ^ 2 - (L - dot2 u (phi g - p₀)) ^ 2 := by ring
        linarith only [hupper, hring]
      have h1 : (N : ℝ) ^ 2 / 4 ≤ dist (phi g) o + (L - dot2 u (phi g - p₀)) := hL_ge.trans hsum_ge
      have h2 : (dist (phi g) o - (L - dot2 u (phi g - p₀))) * ((N : ℝ) ^ 2 / 4) ≤ ((N : ℝ) / 4) ^ 2 :=
        (mul_le_mul_of_nonneg_left h1 hdiff_nonneg).trans hfac
      have hN2pos : 0 < (N : ℝ) ^ 2 := by positivity
      nlinarith only [h2, hN2pos]
    exact abs_le.mpr ⟨by linarith only [hdiff_nonneg], hdiff_le⟩
  have hdot_err : |dot2 u (phi g - p₀) - dot2 (mkPt ux uy) (phi g - p₀)| ≤ 1 / 16 := by
    have hrew : dot2 u (phi g - p₀) - dot2 (mkPt ux uy) (phi g - p₀) =
        (u 0 - ux) * (phi g 0 - p₀ 0) + (u 1 - uy) * (phi g 1 - p₀ 1) := by
      simp only [dot2, mkPt_zero, mkPt_one, PiLp.sub_apply]; ring
    rw [hrew]
    have h0 : |u 0 - ux| ≤ 1 / (16 * (N : ℝ)) := by simpa [ux] using ha_err
    have h1 : |u 1 - uy| ≤ 1 / (16 * (N : ℝ)) := by simpa [uy] using hb_err
    have hv0 : |phi g 0 - p₀ 0| ≤ (N : ℝ) / 8 := by
      have hb := hphi_box g; simp only [p₀, mkPt_zero]; rw [abs_le]; constructor <;> linarith only [hb.1, hb.2.1]
    have hv1 : |phi g 1 - p₀ 1| ≤ (N : ℝ) / 8 := by
      have hb := hphi_box g; simp only [p₀, mkPt_one]; rw [abs_le]; constructor <;> linarith only [hb.2.2.1, hb.2.2.2]
    calc |(u 0 - ux) * (phi g 0 - p₀ 0) + (u 1 - uy) * (phi g 1 - p₀ 1)|
        ≤ |(u 0 - ux) * (phi g 0 - p₀ 0)| + |(u 1 - uy) * (phi g 1 - p₀ 1)| := abs_add_le _ _
      _ = |u 0 - ux| * |phi g 0 - p₀ 0| + |u 1 - uy| * |phi g 1 - p₀ 1| := by
          rw [abs_mul, abs_mul]
      _ ≤ (1 / (16 * (N : ℝ))) * ((N : ℝ) / 8) + (1 / (16 * (N : ℝ))) * ((N : ℝ) / 8) :=
          add_le_add (mul_le_mul h0 hv0 (abs_nonneg _) (by positivity))
                     (mul_le_mul h1 hv1 (abs_nonneg _) (by positivity))
      _ = 1 / 64 := by field_simp [hNpos.ne']; ring
      _ ≤ 1 / 16 := by norm_num
  have hs_err : |(L - r) - s'| ≤ 1 / 8 := by
    rw [show (L - r) - s' = (8 * (L - r) - ((c.val : ℝ) - ((4 * N : ℕ) : ℝ))) / 8 by
      dsimp only [s']; push_cast; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    exact div_le_div_of_nonneg_right hc (by norm_num)
  have htri : |(dist (phi g) o - r) - (s' - dot2 (mkPt ux uy) (phi g - p₀))| ≤
      |dist (phi g) o - (L - dot2 u (phi g - p₀))| +
      |(L - r) - s'| +
      |dot2 u (phi g - p₀) - dot2 (mkPt ux uy) (phi g - p₀)| := by
    have hrew : (dist (phi g) o - r) - (s' - dot2 (mkPt ux uy) (phi g - p₀)) =
        (dist (phi g) o - (L - dot2 u (phi g - p₀))) + ((L - r) - s') -
        (dot2 u (phi g - p₀) - dot2 (mkPt ux uy) (phi g - p₀)) := by ring
    rw [hrew]
    calc |(dist (phi g) o - (L - dot2 u (phi g - p₀))) + ((L - r) - s') -
          (dot2 u (phi g - p₀) - dot2 (mkPt ux uy) (phi g - p₀))|
        ≤ |(dist (phi g) o - (L - dot2 u (phi g - p₀))) + ((L - r) - s')| +
          |dot2 u (phi g - p₀) - dot2 (mkPt ux uy) (phi g - p₀)| := abs_sub _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  linarith only [htri, hsag, hs_err, hdot_err]

private lemma exists_net_approx {N : ℕ} (hN : 12 ≤ N)
    (o : Point) (r : ℝ) (hr : 0 < r)
    (g₁ g₂ : Fin N × Fin N) (hg₁ : dist (phi g₁) o ≤ r) (hg₂ : r ≤ dist (phi g₂) o) :
    ∃ idx : NetIdx N, ∀ g : Fin N × Fin N,
      |(dist (phi g) o - r) - netFn N idx (phi g)| < 1 / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hphi_box : ∀ g : Fin N × Fin N,
      0 ≤ phi g 0 ∧ phi g 0 ≤ (N : ℝ) / 4 ∧ 0 ≤ phi g 1 ∧ phi g 1 ≤ (N : ℝ) / 4 := by
    intro g
    simp only [phi, mkPt_zero, mkPt_one]
    have h1 : (g.1.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast g.1.isLt.le
    have h2 : (g.2.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast g.2.isLt.le
    exact ⟨by positivity, by linarith, by positivity, by linarith⟩
  let p₀ : Point := mkPt ((N : ℝ) / 8) ((N : ℝ) / 8)
  have hphi_p0 : ∀ g : Fin N × Fin N, dist (phi g) p₀ ≤ (N : ℝ) / 4 := by
    intro g
    have hb := hphi_box g
    have hsq : dist (phi g) p₀ ^ 2 ≤ ((N : ℝ) / 4) ^ 2 := by
      rw [dist_sq_eq]
      simp only [p₀, mkPt_zero, mkPt_one]
      have h0 : (phi g 0 - (N : ℝ) / 8) ^ 2 ≤ ((N : ℝ) / 8) ^ 2 := by nlinarith
      have h1 : (phi g 1 - (N : ℝ) / 8) ^ 2 ≤ ((N : ℝ) / 8) ^ 2 := by nlinarith
      nlinarith
    nlinarith [dist_nonneg (x := phi g) (y := p₀)]
  have hL_bounds : |dist o p₀ - r| ≤ (N : ℝ) / 4 := by
    have h1 : dist o p₀ ≤ r + (N : ℝ) / 4 := by
      calc dist o p₀ ≤ dist o (phi g₁) + dist (phi g₁) p₀ := dist_triangle _ _ _
        _ = dist (phi g₁) o + dist (phi g₁) p₀ := by rw [dist_comm]
        _ ≤ r + (N : ℝ) / 4 := add_le_add hg₁ (hphi_p0 g₁)
    have h2 : r ≤ dist o p₀ + (N : ℝ) / 4 := by
      calc r ≤ dist (phi g₂) o := hg₂
        _ ≤ dist (phi g₂) p₀ + dist p₀ o := dist_triangle _ _ _
        _ = dist o p₀ + dist (phi g₂) p₀ := by rw [dist_comm p₀ o, add_comm]
        _ ≤ dist o p₀ + (N : ℝ) / 4 := by linarith [hphi_p0 g₂]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hr_small : r ≤ (N : ℝ) ^ 2 / 2
  · -- Case 1: bounded radius
    have hdist0 : dist o p₀ ≤ (N : ℝ) ^ 2 := by
      rw [abs_le] at hL_bounds
      have hN12 : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have ho0 : |o 0| ≤ (10 * N ^ 2 : ℝ) / 8 := by
      have h := abs_coord0_sub_le_dist o p₀
      simp only [p₀, mkPt_zero] at h
      have hN12 : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [abs_le] at h ⊢
      constructor <;> nlinarith
    have ho1 : |o 1| ≤ (10 * N ^ 2 : ℝ) / 8 := by
      have h := abs_coord1_sub_le_dist o p₀
      simp only [p₀, mkPt_one] at h
      have hN12 : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [abs_le] at h ⊢
      constructor <;> nlinarith
    obtain ⟨a, ha⟩ := round_to_grid_int (K := 10 * N ^ 2) (x := 8 * o 0)
      (by push_cast; rw [abs_le] at ho0; linarith)
      (by push_cast; rw [abs_le] at ho0; linarith)
    obtain ⟨b, hb⟩ := round_to_grid_int (K := 10 * N ^ 2) (x := 8 * o 1)
      (by push_cast; rw [abs_le] at ho1; linarith)
      (by push_cast; rw [abs_le] at ho1; linarith)
    let cnat : ℕ := Nat.floor (8 * r)
    have hc_le : (cnat : ℝ) ≤ 8 * r := Nat.floor_le (by positivity)
    have hc_lt : 8 * r < (cnat : ℝ) + 1 := Nat.lt_floor_add_one _
    have hc_bound : cnat < 8 * N ^ 2 + 1 := by
      have : (cnat : ℝ) < (8 * N ^ 2 + 1 : ℝ) := by nlinarith
      exact_mod_cast this
    let c : Fin (8 * N ^ 2 + 1) := ⟨cnat, hc_bound⟩
    let a' : Fin (20 * N ^ 2 + 1) := ⟨a.val, by omega⟩
    let b' : Fin (20 * N ^ 2 + 1) := ⟨b.val, by omega⟩
    refine ⟨Sum.inl (a', b', c), fun g => ?_⟩
    dsimp only [netFn]
    set o' : Point := mkPt (((a.val : ℝ) - (10 * N ^ 2 : ℝ)) / 8)
                           (((b.val : ℝ) - (10 * N ^ 2 : ℝ)) / 8)
    have hdo : dist o o' ≤ 1 / 4 := by
      have hsq : dist o o' ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [dist_sq_eq]
        simp only [o', mkPt_zero, mkPt_one]
        have hx : |o 0 - ((a.val : ℝ) - (10 * N ^ 2 : ℝ)) / 8| ≤ 1 / 8 := by
          rw [show o 0 - ((a.val : ℝ) - (10 * N ^ 2 : ℝ)) / 8 =
            (8 * o 0 - ((a.val : ℝ) - ((10 * N ^ 2 : ℕ) : ℝ))) / 8 by push_cast; ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          exact div_le_div_of_nonneg_right ha (by norm_num)
        have hy : |o 1 - ((b.val : ℝ) - (10 * N ^ 2 : ℝ)) / 8| ≤ 1 / 8 := by
          rw [show o 1 - ((b.val : ℝ) - (10 * N ^ 2 : ℝ)) / 8 =
            (8 * o 1 - ((b.val : ℝ) - ((10 * N ^ 2 : ℕ) : ℝ))) / 8 by push_cast; ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          exact div_le_div_of_nonneg_right hb (by norm_num)
        rw [abs_le] at hx hy
        nlinarith
      nlinarith [dist_nonneg (x := o) (y := o')]
    have hdr : |r - (c.val : ℝ) / 8| ≤ 1 / 8 := by
      rw [abs_le]; constructor <;> linarith
    have h1 : |dist (phi g) o - dist (phi g) o'| ≤ dist o o' := by
      rw [dist_comm (phi g) o, dist_comm (phi g) o']
      exact abs_dist_sub_le o o' (phi g)
    have h2 : |(dist (phi g) o - r) - (dist (phi g) o' - (c.val : ℝ) / 8)| ≤
        |dist (phi g) o - dist (phi g) o'| + |r - (c.val : ℝ) / 8| := by
      rw [show (dist (phi g) o - r) - (dist (phi g) o' - (c.val : ℝ) / 8) =
        (dist (phi g) o - dist (phi g) o') - (r - (c.val : ℝ) / 8) by ring]
      exact abs_sub _ _
    linarith
  · -- Case 2: huge circle (sagitta bound)
    exact exists_net_approx_large hN o r (lt_of_not_ge hr_small) hL_bounds hphi_box hphi_p0

/-! ### 7. Main assembly & contradiction -/

section
open Classical

private lemma exists_good_config (d : ℕ) (hd3 : 3 ≤ d) :
    ∃ (M : ℕ), 100 * (100 * (8 * d + 1) ^ 2) + 100 ≤ M ∧
      ∃ ω : (Fin (12 * d * M) × Fin (12 * d * M)) → Fin (100 * (8 * d + 1) ^ 2),
        ¬ ((((12 * d * M) ^ 2 : ℕ) : ℝ) / (20 * ((100 * (8 * d + 1) ^ 2 : ℕ) : ℝ)) ≤
            (badCount (12 * d * M) d (100 * (8 * d + 1) ^ 2) ω : ℝ)) ∧
        ¬ ((((12 * d * M) ^ 2 : ℕ) : ℝ) / (20 * ((100 * (8 * d + 1) ^ 2 : ℕ) : ℝ)) ≤
            |(rawCount (Finset.univ : Finset (Fin (12 * d * M) × Fin (12 * d * M))) ω : ℝ) -
              (((12 * d * M) ^ 2 : ℕ) : ℝ) / ((100 * (8 * d + 1) ^ 2 : ℕ) : ℝ)|) ∧
        (∀ idx : NetIdx (12 * d * M),
          ¬ ((((12 * d * M) ^ 2 : ℕ) : ℝ) / (20 * ((100 * (8 * d + 1) ^ 2 : ℕ) : ℝ)) ≤
            |(rawCount (Finset.univ.filter (fun g : Fin (12 * d * M) × Fin (12 * d * M) =>
                netFn (12 * d * M) idx (phi g) ≤ 0)) ω : ℝ) -
              ((Finset.univ.filter (fun g : Fin (12 * d * M) × Fin (12 * d * M) =>
                netFn (12 * d * M) idx (phi g) ≤ 0)).card : ℝ) /
                ((100 * (8 * d + 1) ^ 2 : ℕ) : ℝ)|)) ∧
        (∀ idx : NetIdx (12 * d * M),
          ¬ ((3 * (12 * d * M) ^ 2 ≤
                10 * (Finset.univ.filter (fun g : Fin (12 * d * M) × Fin (12 * d * M) =>
                  netFn (12 * d * M) idx (phi g) ≤ 0)).card ∧
              10 * (Finset.univ.filter (fun g : Fin (12 * d * M) × Fin (12 * d * M) =>
                netFn (12 * d * M) idx (phi g) ≤ 0)).card ≤ 7 * (12 * d * M) ^ 2) ∧
            (Finset.univ.filter (fun g : Fin (12 * d * M) × Fin (12 * d * M) =>
              isIsolated (d := d) ω g ∧ |netFn (12 * d * M) idx (phi g)| ≤ 1 / 4)).card ≤ 1)) := by
  let Q : ℕ := 100 * (8 * d + 1) ^ 2
  have hQ2 : 2 ≤ Q := by dsimp only [Q]; nlinarith
  have : NeZero Q := ⟨by omega⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  -- Choose M large enough for the union bound to be strictly less than 1
  let C_num : ℝ := 10 ^ 12 * (12 * (d : ℝ)) ^ 6 * (16 * (Q : ℝ)) ^ 7
  obtain ⟨M0, hM0⟩ := exists_nat_gt C_num
  let M : ℕ := M0 + 100 * Q + 100
  have hM4 : 4 ≤ M := by omega
  have hM_gt : C_num < (M : ℝ) :=
    hM0.trans_le (by exact_mod_cast (show M0 ≤ M by omega))
  let N : ℕ := 12 * d * M
  have hN12 : 12 ≤ N := by dsimp only [N]; nlinarith
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let Γ := Fin N × Fin N
  have hcardΓ : Fintype.card Γ = N ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  -- Define bad events
  let Hnet : NetIdx N → Finset Γ := fun idx =>
    Finset.univ.filter (fun g => netFn N idx (phi g) ≤ 0)
  let isBal : NetIdx N → Prop := fun idx =>
    3 * N ^ 2 ≤ 10 * (Hnet idx).card ∧ 10 * (Hnet idx).card ≤ 7 * N ^ 2
  let E_bad : (Γ → Fin Q) → Prop := fun ω =>
    ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) ≤ (badCount N d Q ω : ℝ)
  let E_tot : (Γ → Fin Q) → Prop := fun ω =>
    ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) ≤
      |(rawCount (Finset.univ : Finset Γ) ω : ℝ) - ((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)|
  let E_disc : NetIdx N → (Γ → Fin Q) → Prop := fun idx ω =>
    ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) ≤
      |(rawCount (Hnet idx) ω : ℝ) - ((Hnet idx).card : ℝ) / (Q : ℝ)|
  let E_ann : NetIdx N → (Γ → Fin Q) → Prop := fun idx ω =>
    isBal idx ∧
      (Finset.univ.filter (fun g : Γ =>
        isIsolated (d := d) ω g ∧ |netFn N idx (phi g)| ≤ 1 / 4)).card ≤ 1
  -- Exponential decay comparison
  have hMdiv_ge : (M : ℝ) / 8 ≤ ((M / 4 : ℕ) : ℝ) := by
    have h1 : M ≤ 4 * (M / 4) + 3 := by omega
    have h2 : (M : ℝ) ≤ 4 * ((M / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h1
    have hM100 : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 100 ≤ M by omega)
    linarith
  have hexp_main : Real.exp (-(M : ℝ) / (16 * (Q : ℝ))) ≤
      (5040 : ℝ) * (16 * (Q : ℝ)) ^ 7 / (M : ℝ) ^ 7 := by
    have hu : 0 < (M : ℝ) / (16 * (Q : ℝ)) := by positivity
    have h := exp_neg_le_factorial_div hu 7
    rw [show -((M : ℝ) / (16 * (Q : ℝ))) = -(M : ℝ) / (16 * (Q : ℝ)) by ring] at h
    refine h.trans ?_
    rw [div_pow, div_div_eq_mul_div]
    have h7 : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [h7]
  have hexp_chern : Real.exp (-(Fintype.card Γ : ℝ) / (2000 * (Q : ℝ))) ≤
      Real.exp (-(M : ℝ) / (16 * (Q : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [hcardΓ]
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hM_r : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 100 ≤ M by omega)
    have hN_r : (N : ℝ) = 12 * (d : ℝ) * (M : ℝ) := by dsimp only [N]; push_cast; ring
    rw [Nat.cast_pow, hN_r]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h36 : (36 : ℝ) * (M : ℝ) ≤ 12 * (d : ℝ) * (M : ℝ) := by nlinarith only [hd_r, hM_r]
    have hsq : (2000 : ℝ) * (M : ℝ) ≤ (12 * (d : ℝ) * (M : ℝ)) ^ 2 * 16 := by nlinarith only [h36, hM_r]
    nlinarith only [hsq, hQpos]
  -- Individual probability bounds
  have hP_bad : prob Q E_bad ≤ 1 / 5 := prob_badCount_le hN2 rfl
  have hP_tot : prob Q E_tot ≤ 2 * Real.exp (-(M : ℝ) / (16 * (Q : ℝ))) := by
    have h := prob_rawCount_dev (Q := Q) (Finset.univ : Finset Γ)
    simp only [Finset.card_univ, hcardΓ] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by rwa [hcardΓ] at hexp_chern) (by norm_num))
  have hP_disc : ∀ idx : NetIdx N,
      prob Q (E_disc idx) ≤ 2 * Real.exp (-(M : ℝ) / (16 * (Q : ℝ))) := by
    intro idx
    have h := prob_rawCount_dev (Q := Q) (Hnet idx)
    rw [hcardΓ] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by rwa [hcardΓ] at hexp_chern) (by norm_num))
  have hP_ann : ∀ idx : NetIdx N,
      prob Q (E_ann idx) ≤ 4 * Real.exp (-(M : ℝ) / (16 * (Q : ℝ))) := by
    intro idx
    by_cases hbal : isBal idx
    · obtain ⟨u, hu_val, hu_disj⟩ := harvest_separated_points (show 0 < d by omega) hM4
        (netFn N idx) (netFn_lipschitz N idx) hbal.1 hbal.2
      have hBcard : ∀ t : Fin (M / 4), 3 * ((gridBall N d (u t)).card - 1) ≤ Q := by
        intro t
        have hc := card_gridBall_le N d (u t)
        dsimp only [Q]; omega
      have hnice := prob_at_most_one_nice (Q := Q) hQ2 u (fun t => gridBall N d (u t))
        (fun t => mem_gridBall_self (show 0 < d by omega) (u t)) hu_disj hBcard
      have hsub_ev : ∀ ω : Γ → Fin Q, E_ann idx ω →
          (Finset.univ.filter (fun t : Fin (M / 4) =>
            ω (u t) = 0 ∧ ∀ g ∈ (gridBall N d (u t)).erase (u t), ω g ≠ 0)).card ≤ 1 := by
        intro ω hω
        have hinj : Function.Injective u := by
          intro i j hij
          by_contra hne
          have hdis := hu_disj hne
          have hm : u i ∈ gridBall N d (u i) := mem_gridBall_self (show 0 < d by omega) (u i)
          have hm' : u i ∈ gridBall N d (u j) := hij ▸ mem_gridBall_self (show 0 < d by omega) (u j)
          exact Finset.disjoint_left.mp hdis hm hm'
        have hcard_le : (Finset.univ.filter (fun t : Fin (M / 4) =>
            ω (u t) = 0 ∧ ∀ g ∈ (gridBall N d (u t)).erase (u t), ω g ≠ 0)).card ≤
            (Finset.univ.filter (fun g : Γ =>
              isIsolated (d := d) ω g ∧ |netFn N idx (phi g)| ≤ 1 / 4)).card := by
          apply Finset.card_le_card_of_injOn u
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            exact ⟨ht, hu_val t⟩
          · intro i _ j _ h; exact hinj h
        exact hcard_le.trans hω.2
      have hexp_ann : Real.exp (-((M / 4 : ℕ) : ℝ) / (2 * (Q : ℝ))) ≤
          Real.exp (-(M : ℝ) / (16 * (Q : ℝ))) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hMdiv_ge, hQpos]
      exact ((prob_mono Q hsub_ev).trans hnice).trans
        (mul_le_mul_of_nonneg_left hexp_ann (by norm_num))
    · have hzero : prob Q (E_ann idx) = 0 := by
        unfold prob
        rw [div_eq_zero_iff]
        left
        norm_cast
        rw [Finset.card_eq_zero]
        ext ω; simp [E_ann, hbal]
      rw [hzero]; positivity
  -- Combine all bad events via union bound
  let E_all : (Γ → Fin Q) → Prop := fun ω =>
    E_bad ω ∨ E_tot ω ∨ (∃ idx ∈ (Finset.univ : Finset (NetIdx N)), E_disc idx ω) ∨
      (∃ idx ∈ (Finset.univ : Finset (NetIdx N)), E_ann idx ω)
  have hP_all : prob Q E_all < 1 := by
    have h1 : prob Q E_all ≤
        prob Q E_bad + prob Q E_tot +
        (∑ idx : NetIdx N, prob Q (E_disc idx)) +
        (∑ idx : NetIdx N, prob Q (E_ann idx)) := by
      have ha := prob_or_le Q E_bad (fun ω => E_tot ω ∨
        (∃ idx ∈ (Finset.univ : Finset (NetIdx N)), E_disc idx ω) ∨
        (∃ idx ∈ (Finset.univ : Finset (NetIdx N)), E_ann idx ω))
      have hb := prob_or_le Q E_tot (fun ω =>
        (∃ idx ∈ (Finset.univ : Finset (NetIdx N)), E_disc idx ω) ∨
        (∃ idx ∈ (Finset.univ : Finset (NetIdx N)), E_ann idx ω))
      have hc := prob_or_le Q
        (fun ω => ∃ idx ∈ (Finset.univ : Finset (NetIdx N)), E_disc idx ω)
        (fun ω => ∃ idx ∈ (Finset.univ : Finset (NetIdx N)), E_ann idx ω)
      have hd := prob_biUnion_le Q (Finset.univ : Finset (NetIdx N)) E_disc
      have he := prob_biUnion_le Q (Finset.univ : Finset (NetIdx N)) E_ann
      linarith
    have hsum_disc : ∑ idx : NetIdx N, prob Q (E_disc idx) ≤
        (5000 * (N : ℝ) ^ 6) * (2 * Real.exp (-(M : ℝ) / (16 * (Q : ℝ)))) := by
      calc ∑ idx : NetIdx N, prob Q (E_disc idx)
          ≤ ∑ _idx : NetIdx N, (2 * Real.exp (-(M : ℝ) / (16 * (Q : ℝ)))) :=
            Finset.sum_le_sum (fun idx _ => hP_disc idx)
        _ = (Fintype.card (NetIdx N) : ℝ) * (2 * Real.exp (-(M : ℝ) / (16 * (Q : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_netIdx_le hN12) (by positivity)
    have hsum_ann : ∑ idx : NetIdx N, prob Q (E_ann idx) ≤
        (5000 * (N : ℝ) ^ 6) * (4 * Real.exp (-(M : ℝ) / (16 * (Q : ℝ)))) := by
      calc ∑ idx : NetIdx N, prob Q (E_ann idx)
          ≤ ∑ _idx : NetIdx N, (4 * Real.exp (-(M : ℝ) / (16 * (Q : ℝ)))) :=
            Finset.sum_le_sum (fun idx _ => hP_ann idx)
        _ = (Fintype.card (NetIdx N) : ℝ) * (4 * Real.exp (-(M : ℝ) / (16 * (Q : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_netIdx_le hN12) (by positivity)
    have hN6_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ (by linarith [show (12 : ℝ) ≤ N by exact_mod_cast hN12])
    have htail : (2 + 5000 * (N : ℝ) ^ 6 * 2 + 5000 * (N : ℝ) ^ 6 * 4) *
        Real.exp (-(M : ℝ) / (16 * (Q : ℝ))) < 1 / 2 := by
      have hcoef : (2 + 5000 * (N : ℝ) ^ 6 * 2 + 5000 * (N : ℝ) ^ 6 * 4) ≤ 30002 * (N : ℝ) ^ 6 := by
        linarith
      have hN_eq : (N : ℝ) ^ 6 = (12 * (d : ℝ)) ^ 6 * (M : ℝ) ^ 6 := by
        have : (N : ℝ) = 12 * (d : ℝ) * (M : ℝ) := by dsimp only [N]; push_cast; ring
        rw [this]; ring
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      calc (2 + 5000 * (N : ℝ) ^ 6 * 2 + 5000 * (N : ℝ) ^ 6 * 4) *
              Real.exp (-(M : ℝ) / (16 * (Q : ℝ)))
          ≤ (30002 * (N : ℝ) ^ 6) * (5040 * (16 * (Q : ℝ)) ^ 7 / (M : ℝ) ^ 7) :=
            mul_le_mul hcoef hexp_main (Real.exp_pos _).le (by positivity)
        _ = (30002 * 5040 * (12 * (d : ℝ)) ^ 6 * (16 * (Q : ℝ)) ^ 7) / (M : ℝ) := by
            rw [hN_eq]; field_simp [hMpos.ne']
        _ < (C_num / 2) / (M : ℝ) := by
            apply div_lt_div_of_pos_right _ hMpos
            dsimp only [C_num]
            have hpos : 0 < (12 * (d : ℝ)) ^ 6 * (16 * (Q : ℝ)) ^ 7 := by positivity
            nlinarith
        _ < 1 / 2 := by
            rw [div_lt_iff₀ hMpos]
            linarith
    linarith
  -- Extract a good configuration ω
  obtain ⟨ω, hω⟩ := exists_of_prob_lt_one (NeZero.pos Q) hP_all
  refine ⟨M, by omega, ω, fun h => hω (Or.inl h), fun h => hω (Or.inr (Or.inl h)),
    fun idx h => hω (Or.inr (Or.inr (Or.inl ⟨idx, Finset.mem_univ _, h⟩))),
    fun idx h => hω (Or.inr (Or.inr (Or.inr ⟨idx, Finset.mem_univ _, h⟩)))⟩

private lemma disproof_main : ¬ type_of% @OMA.S_mo_155708.main := by
  rintro ⟨D, hD2, hsep⟩
  let d : ℕ := Nat.ceil D
  have hd3 : 3 ≤ d := by
    have : (2 : ℝ) < (d : ℝ) := hD2.trans_le (Nat.le_ceil D)
    have : 2 < d := by exact_mod_cast this
    omega
  have hD_le_d : D ≤ (d : ℝ) := Nat.le_ceil D
  let Q : ℕ := 100 * (8 * d + 1) ^ 2
  have hQ2 : 2 ≤ Q := by dsimp only [Q]; nlinarith
  have : NeZero Q := ⟨by omega⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  obtain ⟨M, hM_ge, ω, hnot_bad, hnot_tot, hnot_disc, hnot_ann⟩ := exists_good_config d hd3
  let N : ℕ := 12 * d * M
  have hN12 : 12 ≤ N := by dsimp only [N]; nlinarith
  have hN2 : 2 ≤ N := by omega
  let Γ := Fin N × Fin N
  let Hnet : NetIdx N → Finset Γ := fun idx =>
    Finset.univ.filter (fun g => netFn N idx (phi g) ≤ 0)
  let isBal : NetIdx N → Prop := fun idx =>
    3 * N ^ 2 ≤ 10 * (Hnet idx).card ∧ 10 * (Hnet idx).card ≤ 7 * N ^ 2
  -- Build the isolated set I₀ and trim by at most 1 element to even size 2 * n
  let I₀ : Finset Γ := Finset.univ.filter (isIsolated (d := d) ω)
  let R₀ : Finset Γ := Finset.univ.filter (fun g => ω g = 0)
  have hI₀_sub_R₀ : I₀ ⊆ R₀ := fun g hg =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.1⟩
  have hR₀_sdiff_I₀ : (R₀ \ I₀).card = badCount N d Q ω := by
    unfold badCount
    congr 1
    ext g
    simp only [R₀, I₀, isIsolated, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hg0, hnot⟩
      refine ⟨hg0, ?_⟩
      by_contra hnone
      exact hnot ⟨hg0, fun g' hg' h0 => hnone ⟨g', hg', h0⟩⟩
    · rintro ⟨hg0, g', hg', hg'0⟩
      exact ⟨hg0, fun h => h.2 g' hg' hg'0⟩
  have hbad_lt : (badCount N d Q ω : ℝ) < ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) :=
    lt_of_not_ge hnot_bad
  have htot_lt : |(R₀.card : ℝ) - ((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)| <
      ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) := lt_of_not_ge hnot_tot
  rw [abs_lt] at htot_lt
  have hI₀_ge : 9 * ((N ^ 2 : ℕ) : ℝ) / (10 * (Q : ℝ)) < (I₀.card : ℝ) := by
    have hcard_eq : (R₀ \ I₀).card + I₀.card = R₀.card :=
      Finset.card_sdiff_add_card_eq_card hI₀_sub_R₀
    have hcard_r : (badCount N d Q ω : ℝ) + (I₀.card : ℝ) = (R₀.card : ℝ) := by
      rw [← hR₀_sdiff_I₀]; exact_mod_cast hcard_eq
    have h1 : 9 * ((N ^ 2 : ℕ) : ℝ) / (10 * (Q : ℝ)) = (9 / 10 : ℝ) * (((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)) := by ring
    have h2 : ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) = (1 / 20 : ℝ) * (((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)) := by ring
    linarith
  have hN2_div_Q_big : (1000 : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQpos]
    have hMQ : (100 * Q : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 100 * Q ≤ M by omega)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hN_r : (N : ℝ) = 12 * (d : ℝ) * (M : ℝ) := by dsimp only [N]; push_cast; ring
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have h36 : (36 : ℝ) * (M : ℝ) ≤ 12 * (d : ℝ) * (M : ℝ) := by nlinarith
    rw [Nat.cast_pow, hN_r]
    nlinarith
  let n : ℕ := I₀.card / 2
  have hI₀_ge' : (9 / 10 : ℝ) * (((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)) < (I₀.card : ℝ) := by
    have hrew : 9 * ((N ^ 2 : ℕ) : ℝ) / (10 * (Q : ℝ)) = (9 / 10 : ℝ) * (((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)) := by ring
    linarith
  have hn2 : 2 ≤ n := by
    have : (4 : ℝ) < (I₀.card : ℝ) := by linarith
    have : 4 < I₀.card := by exact_mod_cast this
    dsimp only [n]; omega
  have h2n_le : 2 * n ≤ I₀.card := Nat.mul_div_le I₀.card 2
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq h2n_le
  have hS_sdiff_le : (I₀ \ S).card ≤ 1 := by
    have h1 : (I₀ \ S).card + S.card = I₀.card := Finset.card_sdiff_add_card_eq_card hS_sub
    dsimp only [n] at hS_card
    omega
  -- Enumerate S as x : Fin (2 * n) → Point and check pairwise distances ≥ D
  let eS : Fin (2 * n) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let x : Fin (2 * n) → Point := fun i => phi (eS i).val
  have hx_dist : ∀ i j : Fin (2 * n), i ≠ j → D ≤ dist (x i) (x j) := by
    intro i j hij
    have hne : (eS i).val ≠ (eS j).val := fun h => hij (eS.injective (Subtype.ext h))
    have hi_iso : isIsolated (d := d) ω (eS i).val :=
      (Finset.mem_filter.mp (hS_sub (eS i).property)).2
    have hj_iso : isIsolated (d := d) ω (eS j).val :=
      (Finset.mem_filter.mp (hS_sub (eS j).property)).2
    have hge_d : (d : ℝ) ≤ dist (x i) (x j) := by
      by_contra hlt
      have hmem : (eS j).val ∈ (gridBall N d (eS i).val).erase (eS i).val := by
        refine Finset.mem_erase.mpr ⟨hne.symm, ?_⟩
        simp only [gridBall, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_not_ge hlt
      exact hi_iso.2 (eS j).val hmem hj_iso.1
    exact hD_le_d.trans hge_d
  -- Apply the assumed CircleSeparates to x
  obtain ⟨o, r, inside, hr_pos, hinside_card, hinside_in, hinside_out⟩ := hsep n hn2 x hx_dist
  -- Get witness points inside and outside the circle
  have hinside_ne : inside.Nonempty := Finset.card_pos.mp (by omega)
  have houtside_ne : (Finset.univ \ inside).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hinside_card]
    omega
  obtain ⟨i₁, hi₁⟩ := hinside_ne
  obtain ⟨i₂, hi₂⟩ := houtside_ne
  have hg₁ : dist (phi (eS i₁).val) o ≤ r := by linarith [hinside_in i₁ hi₁]
  have hg₂ : r ≤ dist (phi (eS i₂).val) o := by
    linarith [hinside_out i₂ (Finset.mem_sdiff.mp hi₂).2]
  obtain ⟨idx, hidx⟩ := exists_net_approx hN12 o r hr_pos (eS i₁).val (eS i₂).val hg₁ hg₂
  -- Show idx is balanced: 3 * N^2 ≤ 10 * (Hnet idx).card ≤ 7 * N^2
  have hn_ge : 44 * ((N ^ 2 : ℕ) : ℝ) / (100 * (Q : ℝ)) ≤ (n : ℝ) := by
    have h1 : (I₀.card : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      have : I₀.card ≤ 2 * n + 1 := by dsimp only [n]; omega
      exact_mod_cast this
    have hrew : 44 * ((N ^ 2 : ℕ) : ℝ) / (100 * (Q : ℝ)) = (44 / 100 : ℝ) * (((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)) := by ring
    linarith
  have hraw_in : (n : ℝ) ≤ (rawCount (Hnet idx) ω : ℝ) := by
    have hcard_le : inside.card ≤ (rawCount (Hnet idx) ω) := by
      unfold rawCount
      apply Finset.card_le_card_of_injOn (fun i => (eS i).val)
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Hnet, Finset.mem_univ, true_and]
        have hd_in := hinside_in i hi
        have happ := hidx (eS i).val
        rw [abs_lt] at happ
        exact ⟨by linarith, (Finset.mem_filter.mp (hS_sub (eS i).property)).2.1⟩
      · intro i _ j _ h; exact eS.injective (Subtype.ext h)
    rw [← hinside_card]
    exact_mod_cast hcard_le
  have hraw_out : (n : ℝ) ≤ ((R₀ \ Hnet idx).card : ℝ) := by
    have hcard_le : (Finset.univ \ inside).card ≤ (R₀ \ Hnet idx).card := by
      apply Finset.card_le_card_of_injOn (fun i => (eS i).val)
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_sdiff, R₀, Hnet, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hd_out := hinside_out i (Finset.mem_sdiff.mp hi).2
        have happ := hidx (eS i).val
        rw [abs_lt] at happ
        exact ⟨(Finset.mem_filter.mp (hS_sub (eS i).property)).2.1, not_le.mpr (by linarith)⟩
      · intro i _ j _ h; exact eS.injective (Subtype.ext h)
    have hsz : (Finset.univ \ inside).card = n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hinside_card]
      omega
    rw [← hsz]
    exact_mod_cast hcard_le
  have hraw_split : rawCount (Hnet idx) ω + (R₀ \ Hnet idx).card = R₀.card := by
    have h1 : (R₀ \ Hnet idx).card + (R₀ ∩ Hnet idx).card = R₀.card :=
      Finset.card_sdiff_add_card_inter R₀ (Hnet idx)
    have h2 : (R₀ ∩ Hnet idx).card = rawCount (Hnet idx) ω := by
      unfold rawCount
      congr 1
      ext g
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, R₀]
      exact and_comm
    rw [h2] at h1
    omega
  have hdisc_lt : |(rawCount (Hnet idx) ω : ℝ) - ((Hnet idx).card : ℝ) / (Q : ℝ)| <
      ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) := lt_of_not_ge (hnot_disc idx)
  rw [abs_lt] at hdisc_lt
  have hbal : isBal idx := by
    have hlo_r : (3 : ℝ) * ((N ^ 2 : ℕ) : ℝ) ≤ 10 * ((Hnet idx).card : ℝ) := by
      have h1 : (44 : ℝ) * ((N ^ 2 : ℕ) : ℝ) / (100 * (Q : ℝ)) = (44 / 100) * (((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)) := by ring
      have h2 : (39 : ℝ) * ((N ^ 2 : ℕ) : ℝ) / (100 * (Q : ℝ)) = (39 / 100) * (((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)) := by ring
      have h3 : ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) = (5 / 100) * (((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)) := by ring
      have : 39 * ((N ^ 2 : ℕ) : ℝ) / (100 * (Q : ℝ)) ≤ ((Hnet idx).card : ℝ) / (Q : ℝ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_right this hQpos.le
      rw [div_mul_cancel₀ _ hQpos.ne'] at hmul
      have hrew : 39 * ((N ^ 2 : ℕ) : ℝ) / (100 * (Q : ℝ)) * (Q : ℝ) =
          39 / 100 * ((N ^ 2 : ℕ) : ℝ) := by field_simp [hQpos.ne']
      linarith
    have hhi_r : 10 * ((Hnet idx).card : ℝ) ≤ (7 : ℝ) * ((N ^ 2 : ℕ) : ℝ) := by
      have hraw_r : (rawCount (Hnet idx) ω : ℝ) + ((R₀ \ Hnet idx).card : ℝ) = (R₀.card : ℝ) := by
        exact_mod_cast hraw_split
      have h1 : (44 : ℝ) * ((N ^ 2 : ℕ) : ℝ) / (100 * (Q : ℝ)) = (44 / 100) * (((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)) := by ring
      have h2 : (66 : ℝ) * ((N ^ 2 : ℕ) : ℝ) / (100 * (Q : ℝ)) = (66 / 100) * (((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)) := by ring
      have h3 : ((N ^ 2 : ℕ) : ℝ) / (20 * (Q : ℝ)) = (5 / 100) * (((N ^ 2 : ℕ) : ℝ) / (Q : ℝ)) := by ring
      have : ((Hnet idx).card : ℝ) / (Q : ℝ) ≤ 66 * ((N ^ 2 : ℕ) : ℝ) / (100 * (Q : ℝ)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_right this hQpos.le
      rw [div_mul_cancel₀ _ hQpos.ne'] at hmul
      have hrew : 66 * ((N ^ 2 : ℕ) : ℝ) / (100 * (Q : ℝ)) * (Q : ℝ) =
          66 / 100 * ((N ^ 2 : ℕ) : ℝ) := by field_simp [hQpos.ne']
      linarith
    exact ⟨by exact_mod_cast hlo_r, by exact_mod_cast hhi_r⟩
  -- Since ¬ E_ann idx ω and isBal idx, at least 2 isolated points satisfy |netFn N idx (phi g)| ≤ 1/4
  let A := Finset.univ.filter (fun g : Γ =>
    isIsolated (d := d) ω g ∧ |netFn N idx (phi g)| ≤ 1 / 4)
  have htwo : 2 ≤ A.card := by
    have hgt : ¬ A.card ≤ 1 := fun h => hnot_ann idx ⟨hbal, h⟩
    omega
  -- Since |I₀ \ S| ≤ 1, at least one of those isolated points lies in S
  have hA_sub_I₀ : A ⊆ I₀ := fun g hg =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.1⟩
  have hAS_ne : (A ∩ S).Nonempty := by
    by_contra hemp
    have hdis : Disjoint A S := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have hsub : A ⊆ I₀ \ S := fun g hg =>
      Finset.mem_sdiff.mpr ⟨hA_sub_I₀ hg, Finset.disjoint_left.mp hdis hg⟩
    have := (Finset.card_le_card hsub).trans hS_sdiff_le
    omega
  obtain ⟨g, hg⟩ := hAS_ne
  have hgA : g ∈ A := (Finset.mem_inter.mp hg).1
  have hgS : g ∈ S := (Finset.mem_inter.mp hg).2
  have hg_val : |netFn N idx (phi g)| ≤ 1 / 4 := (Finset.mem_filter.mp hgA).2.2
  have happ := hidx g
  -- Thus |dist (phi g) o - r| < 3/4 < 1, contradicting CircleSeparates at i = eS⁻¹ ⟨g, hgS⟩
  let i : Fin (2 * n) := eS.symm ⟨g, hgS⟩
  have hxi : x i = phi g := by simp [x, i]
  rw [abs_lt] at happ
  rw [abs_le] at hg_val
  by_cases hi : i ∈ inside
  · have := hinside_in i hi; rw [hxi] at this; linarith
  · have := hinside_out i hi; rw [hxi] at this; linarith

end

end OMA.D_mo_155708

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155708.main) :=
  OMA.D_mo_155708.disproof_main
