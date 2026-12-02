import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R9.H1.R2.H2.R1.H2.R1.H2`

Given `k ≥ 3`, `δ > 0`, and arbitrarily remote `k`-AP-free finite sets with reciprocal sum
exceeding `δ`, we iteratively construct `k`-AP-free finite sets `B` whose reciprocal sum exceeds
any target `M : ℝ`.

At each gluing step, given a `k`-AP-free finset `B` bounded strictly below `U`, we choose a remote
`k`-AP-free finset `A` supported on `[L, ∞)` with `L = max (k * U + 1) (4 * U + 4)` and partition
`A` into four dyadic-half color classes `((Nat.log 2 n) % 2, decide (2 * n < 3 * 2 ^ Nat.log 2 n))`.
By pigeonhole, some color class `A' ⊆ A` has reciprocal sum `> δ / 4`. Within `A'`, any two
elements `x < y ≤ 2 * x` share the same dyadic exponent and half-interval, forcing `2 * x - y > U`;
together with `L > k * U`, this prevents any `k`-term progression (`k ≥ 3`) from bridging `B` and
`A'`. Hence `B ∪ A'` remains `k`-AP-free and gains strictly more than `δ / 4` in reciprocal sum.
-/

open Erdos142 Finset
open scoped BigOperators Classical

private lemma isAPOfLengthFree_iff_no_ap {S : Set ℕ} {k : ℕ} (hk : 2 ≤ k) :
    S.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  constructor
  · rintro hfree ⟨a, d, hd, hmem⟩
    let F : Finset ℕ := (Finset.range k).image (fun i => a + i * d)
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i₁ i₂ heq
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel heq)
    have hcardF : F.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hsub : (F : Set ℕ) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hmem i (Finset.mem_range.mp hi)
    have hap : (F : Set ℕ).IsAPOfLength (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · simp only [ENat.card_eq_coe_fintype_card, Finset.coe_sort_coe, Fintype.card_coe, hcardF]
      · ext x
        simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_ofPred_eq,
          smul_eq_mul, Nat.cast_lt]
        exact ⟨fun ⟨n, hn, h⟩ => ⟨n, hn, h⟩, fun ⟨n, hn, h⟩ => ⟨n, hn, h⟩⟩
    have hle : (k : ℕ∞) ≤ 1 := hfree (F : Set ℕ) hsub hap
    have hle' : k ≤ 1 := by exact_mod_cast hle
    omega
  · intro hno t ht ⟨a, d, hcard, heq⟩
    by_contra hgt
    have hd0 : d ≠ 0 := by
      intro hd
      subst hd
      have hsub1 : t ⊆ {a} := by
        intro x hx
        rw [heq] at hx
        obtain ⟨n, -, rfl⟩ := hx
        simp
      have hle1 : ENat.card t ≤ ENat.card ({a} : Set ℕ) :=
        ENat.card_le_card_of_injective (Set.inclusion_injective hsub1)
      have hone : ENat.card ({a} : Set ℕ) = 1 := by
        rw [ENat.card_eq_coe_fintype_card]
        simp
      rw [hcard, hone] at hle1
      have : k ≤ 1 := by exact_mod_cast hle1
      omega
    apply hno
    refine ⟨a, d, Nat.pos_of_ne_zero hd0, fun i hi => ht ?_⟩
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

private def dyadicColor (n : ℕ) : Fin 2 × Bool :=
  (⟨Nat.log 2 n % 2, Nat.mod_lt _ (by decide)⟩, decide (2 * n < 3 * 2 ^ Nat.log 2 n))

private lemma same_dyadicColor_gap {U x y : ℕ} (hx : 4 * U + 4 ≤ x) (hxy : x < y)
    (hy2x : y ≤ 2 * x) (hcol : dyadicColor x = dyadicColor y) : U < 2 * x - y := by
  set ex := Nat.log 2 x
  set ey := Nat.log 2 y
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hex_le : 2 ^ ex ≤ x := Nat.pow_log_le_self 2 hx0
  have hex_lt : x < 2 ^ (ex + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have hey_le : 2 ^ ey ≤ y := Nat.pow_log_le_self 2 hy0
  have hey_lt : y < 2 ^ (ey + 1) := Nat.lt_pow_succ_log_self (by decide) y
  have hle_e : ex ≤ ey := Nat.log_mono_right hxy.le
  have hlt_e : ey < ex + 2 := by
    apply Nat.log_lt_of_lt_pow hy0
    have hpow : 2 ^ (ex + 2) = 2 * 2 ^ (ex + 1) := by rw [pow_succ, mul_comm]
    omega
  have hmod_eq : ex % 2 = ey % 2 := by
    have h1 := congrArg (fun p : Fin 2 × Bool => p.1.val) hcol
    simpa [dyadicColor, ex, ey] using h1
  have he_eq : ex = ey := by omega
  have hbool_eq : decide (2 * x < 3 * 2 ^ ex) = decide (2 * y < 3 * 2 ^ ex) := by
    have h2 := congrArg Prod.snd hcol
    simpa [dyadicColor, ex, ey, he_eq] using h2
  have hpow_ex : 2 ^ (ex + 1) = 2 * 2 ^ ex := by rw [pow_succ, mul_comm]
  have hpow_big : 2 * U + 2 < 2 ^ ex := by omega
  by_cases hlow : 2 * x < 3 * 2 ^ ex
  · have hy_low : 2 * y < 3 * 2 ^ ex := by
      have : decide (2 * y < 3 * 2 ^ ex) = true := by rw [← hbool_eq]; exact decide_eq_true hlow
      exact of_decide_eq_true this
    omega
  · have hy_lt2 : y < 2 * 2 ^ ex := by rw [← hpow_ex, he_eq]; exact hey_lt
    omega

private lemma glue_step {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hremote : ∀ L : ℕ, ∃ A : Finset ℕ, (∀ n ∈ A, L ≤ n) ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧ δ < ∑ n ∈ A, (n : ℝ)⁻¹)
    (B : Finset ℕ) (hB : (B : Set ℕ).IsAPOfLengthFree k) :
    ∃ B' : Finset ℕ, (B' : Set ℕ).IsAPOfLengthFree k ∧
      (∑ n ∈ B, (n : ℝ)⁻¹) + δ / 4 < ∑ n ∈ B', (n : ℝ)⁻¹ := by
  let U : ℕ := B.sup id + 1
  have hBU : ∀ b ∈ B, b < U := fun b hb =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hb)
  let L : ℕ := max (k * U + 1) (4 * U + 4)
  obtain ⟨A, hAL, hAfree, hAsum⟩ := hremote L
  let bucket : Fin 2 × Bool → Finset ℕ := fun c => A.filter (fun n => dyadicColor n = c)
  have hpart : ∑ c : Fin 2 × Bool, ∑ n ∈ bucket c, (n : ℝ)⁻¹ = ∑ n ∈ A, (n : ℝ)⁻¹ := by
    simpa [bucket] using Finset.sum_fiberwise A dyadicColor (fun n : ℕ => (n : ℝ)⁻¹)
  obtain ⟨c₀, -, hc₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Bool))
    (fun c => ∑ n ∈ bucket c, (n : ℝ)⁻¹) Finset.univ_nonempty
  set A' := bucket c₀
  have hA'sum : δ / 4 < ∑ n ∈ A', (n : ℝ)⁻¹ := by
    have h4 : ∑ c : Fin 2 × Bool, ∑ n ∈ bucket c, (n : ℝ)⁻¹ ≤
        4 * ∑ n ∈ A', (n : ℝ)⁻¹ := by
      calc
        ∑ c : Fin 2 × Bool, ∑ n ∈ bucket c, (n : ℝ)⁻¹
            ≤ ∑ _c : Fin 2 × Bool, ∑ n ∈ A', (n : ℝ)⁻¹ :=
              Finset.sum_le_sum fun c hc => hc₀max c hc
        _ = 4 * ∑ n ∈ A', (n : ℝ)⁻¹ := by
              rw [Finset.sum_const, Finset.card_univ]
              norm_num
    linarith
  have hA'sub : A' ⊆ A := Finset.filter_subset _ _
  have hA'L : ∀ n ∈ A', L ≤ n := fun n hn => hAL n (hA'sub hn)
  have hA'col : ∀ n ∈ A', dyadicColor n = c₀ := fun n hn => (Finset.mem_filter.mp hn).2
  have hA'free : (A' : Set ℕ).IsAPOfLengthFree k := by
    rw [isAPOfLengthFree_iff_no_ap (by omega)] at hAfree ⊢
    rintro ⟨a, d, hd, hmem⟩
    exact hAfree ⟨a, d, hd, fun i hi => hA'sub (hmem i hi)⟩
  have hdisj : Disjoint B A' := by
    rw [Finset.disjoint_left]
    intro x hxB hxA'
    have h1 : x < U := hBU x hxB
    have h2 : L ≤ x := hA'L x hxA'
    have h3 : 4 * U + 4 ≤ L := le_max_right _ _
    omega
  refine ⟨B ∪ A', ?_, ?_⟩
  · rw [isAPOfLengthFree_iff_no_ap (by omega)] at hB hA'free ⊢
    rintro ⟨a, d, hd, hmem⟩
    have ha_mem : a ∈ B ∪ A' := by simpa using hmem 0 (by omega)
    rcases Finset.mem_union.mp ha_mem with haB | haA'
    · have had_mem : a + d ∈ B ∪ A' := by simpa using hmem 1 (by omega)
      rcases Finset.mem_union.mp had_mem with hadB | hadA'
      · apply hB
        refine ⟨a, d, hd, fun i hi => ?_⟩
        rcases Finset.mem_union.mp (hmem i hi) with hiB | hiA'
        · exact hiB
        · exfalso
          have h1 : a < U := hBU a haB
          have h2 : a + d < U := hBU (a + d) hadB
          have h3 : k * U + 1 ≤ L := le_max_left _ _
          have h4 : L ≤ a + i * d := hA'L (a + i * d) hiA'
          have h5 : i * d ≤ (k - 1) * U := Nat.mul_le_mul (by omega) (by omega)
          have h6 : (k - 1) * U + U = k * U := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          omega
      · have ha2d_mem : a + 2 * d ∈ B ∪ A' := hmem 2 (by omega)
        have ha2dA' : a + 2 * d ∈ A' := by
          rcases Finset.mem_union.mp ha2d_mem with hB2 | hA2
          · exfalso
            have h1 : a + 2 * d < U := hBU (a + 2 * d) hB2
            have h2 : L ≤ a + d := hA'L (a + d) hadA'
            have h3 : 4 * U + 4 ≤ L := le_max_right _ _
            omega
          · exact hA2
        have hgap := same_dyadicColor_gap (U := U) (x := a + d) (y := a + 2 * d)
          ((le_max_right _ _).trans (hA'L (a + d) hadA'))
          (by omega) (by omega)
          ((hA'col (a + d) hadA').trans (hA'col (a + 2 * d) ha2dA').symm)
        have haU : a < U := hBU a haB
        omega
    · apply hA'free
      refine ⟨a, d, hd, fun i hi => ?_⟩
      rcases Finset.mem_union.mp (hmem i hi) with hiB | hiA'
      · exfalso
        have h1 : a + i * d < U := hBU (a + i * d) hiB
        have h2 : L ≤ a := hA'L a haA'
        have h3 : 4 * U + 4 ≤ L := le_max_right _ _
        omega
      · exact hiA'
  · rw [Finset.sum_union hdisj]
    linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1_H2_R1.H2 := by
  intro k hk δ hδ hremote M
  have hiter : ∀ m : ℕ, ∃ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k ∧
      (m : ℝ) * (δ / 4) ≤ ∑ n ∈ B, (n : ℝ)⁻¹ := by
    intro m
    induction m with
    | zero =>
      refine ⟨∅, ?_, by simp⟩
      rw [isAPOfLengthFree_iff_no_ap (by omega)]
      rintro ⟨a, d, -, hmem⟩
      simpa using hmem 0 (by omega)
    | succ m ih =>
      obtain ⟨B, hBfree, hBsum⟩ := ih
      obtain ⟨B', hB'free, hB'sum⟩ := glue_step hk hδ hremote B hBfree
      refine ⟨B', hB'free, ?_⟩
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (M / (δ / 4))
  obtain ⟨B, hBfree, hBsum⟩ := hiter m
  refine ⟨B, hBfree, ?_⟩
  have hMlt : M < (m : ℝ) * (δ / 4) := (div_lt_iff₀ (by positivity)).mp hm
  linarith
