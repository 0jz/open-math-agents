import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1
import Mathlib

/-!
# Proof of Unconditional Varnavides Affine Subprogression Supersaturation in `ZMod p`

Proves `H1` of `R1.H2.R3.H1.R1.H1.R4.H2.R1`: for any prime `p`, `2 ≤ k`, `2 ≤ L ≤ p`, if every
`k`-AP-free subset of `Finset.Icc 1 L` has cardinality at most `M`, then every `A ⊆ ZMod p`
satisfies
`(p - 1) * L * A.card ≤ (p - 1) * p * M + L ^ 3 * |AP_k^*(A)|`.

Proof by double counting over affine maps `j ↦ x + j * t` (`x ∈ ZMod p`, `t ≠ 0`):
1. The sum of `|S(x, t)| = #{j ∈ [1, L] | x + j * t ∈ A}` equals `(p - 1) * L * |A|`.
2. Every `(x, t)` with `S(x, t)` free of `k`-APs contributes at most `M`; every `(x, t)` whose
   pullback `S(x, t)` contains a nontrivial `k`-AP contributes at most `L ≤ M + L`.
3. Mapping each bad `(x, t)` to `((x + a * t, d * t), (a, d))` for a chosen `k`-AP `(a, d)` in
   `S(x, t)` is injective into `AP_k^*(A) × [1, L] × [1, L]` since `1 ≤ d < L ≤ p` makes `d`
   invertible in `ZMod p`. Thus `#bad ≤ L ^ 2 * |AP_k^*(A)|`.
-/

open Finset
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1.H1 := by
  intro k p L M hp hk hL2 hLp hM A
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let T : Finset (ZMod p) := Finset.univ.erase (0 : ZMod p)
  have hTcard : T.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
  let P : Finset (ZMod p × ZMod p) := Finset.univ ×ˢ T
  have hPcard : P.card = p * (p - 1) := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card, hTcard]
  let S : ZMod p × ZMod p → Finset ℕ := fun xt =>
    (Finset.Icc 1 L).filter (fun j => xt.1 + (j : ZMod p) * xt.2 ∈ A)
  let AP : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun u : ZMod p × ZMod p =>
      u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  have hsum_S : ∑ xt ∈ P, (S xt).card = (p - 1) * L * A.card := by
    have hcard_eq : ∀ xt : ZMod p × ZMod p,
        (S xt).card = ∑ j ∈ Finset.Icc 1 L, if xt.1 + (j : ZMod p) * xt.2 ∈ A then 1 else 0 := by
      intro xt
      dsimp only [S]
      rw [Finset.card_filter]
    simp_rw [hcard_eq]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.Icc 1 L,
        (∑ xt ∈ P, if xt.1 + (j : ZMod p) * xt.2 ∈ A then 1 else 0) = (p - 1) * A.card := by
      intro j _
      rw [Finset.sum_product, Finset.sum_comm]
      have ht_inner : ∀ t ∈ T,
          (∑ x : ZMod p, if x + (j : ZMod p) * t ∈ A then 1 else 0) = A.card := by
        intro t _
        have hbij : (∑ x : ZMod p, if x + (j : ZMod p) * t ∈ A then 1 else 0) =
            ∑ y : ZMod p, if y ∈ A then 1 else 0 :=
          Fintype.sum_equiv (Equiv.addRight ((j : ZMod p) * t)) _ _ (fun _ => rfl)
        rw [hbij, ← Finset.card_filter]
        congr 1
        ext y
        simp
      rw [Finset.sum_congr rfl ht_inner, Finset.sum_const, hTcard, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have hL1 : L + 1 - 1 = L := by omega
    rw [hL1]
    ring
  let bad : Finset (ZMod p × ZMod p) :=
    P.filter (fun xt => ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ S xt)
  have hpt : ∀ xt ∈ P, (S xt).card ≤ M + if xt ∈ bad then L else 0 := by
    intro xt hxt
    by_cases hbad : xt ∈ bad
    · rw [if_pos hbad]
      have hle : (S xt).card ≤ (Finset.Icc 1 L).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at hle
      omega
    · rw [if_neg hbad, add_zero]
      apply hM (S xt) (Finset.filter_subset _ _)
      intro a d hd
      by_contra hnot
      push Not at hnot
      exact hbad (Finset.mem_filter.mpr ⟨hxt, a, d, hd, hnot⟩)
  have hsum_le : ∑ xt ∈ P, (S xt).card ≤ (p - 1) * p * M + L * bad.card := by
    calc ∑ xt ∈ P, (S xt).card
        ≤ ∑ xt ∈ P, (M + if xt ∈ bad then L else 0) :=
          Finset.sum_le_sum (fun xt hxt => hpt xt hxt)
      _ = (∑ _xt ∈ P, M) + (∑ xt ∈ P, if xt ∈ bad then L else 0) := Finset.sum_add_distrib
      _ = P.card * M + (P.filter (· ∈ bad)).card * L := by
          rw [Finset.sum_const, smul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
      _ = (p - 1) * p * M + L * bad.card := by
          have hpb : P.filter (· ∈ bad) = bad := by
            ext xt
            simp only [Finset.mem_filter, bad]
            tauto
          rw [hPcard, hpb]
          ring
  let φ : ZMod p × ZMod p → (ZMod p × ZMod p) × (ℕ × ℕ) := fun xt =>
    if h : xt ∈ bad then
      let hex := (Finset.mem_filter.mp h).2
      let a := Classical.choose hex
      let d := Classical.choose (Classical.choose_spec hex)
      ((xt.1 + (a : ZMod p) * xt.2, (d : ZMod p) * xt.2), (a, d))
    else
      ((0, 0), (0, 0))
  have hbad_witness : ∀ (xt : ZMod p × ZMod p) (h : xt ∈ bad),
      let hex := (Finset.mem_filter.mp h).2
      let a := Classical.choose hex
      let d := Classical.choose (Classical.choose_spec hex)
      1 ≤ a ∧ a ≤ L ∧ 1 ≤ d ∧ d < L ∧ (d : ZMod p) ≠ 0 ∧ xt.2 ≠ 0 ∧
      ∀ i : Fin k, a + i.val * d ∈ S xt := by
    intro xt h
    dsimp only
    set hex := (Finset.mem_filter.mp h).2
    set a := Classical.choose hex
    set hd_ex := Classical.choose_spec hex
    set d := Classical.choose hd_ex
    obtain ⟨hd_pos, hmem⟩ := Classical.choose_spec hd_ex
    have h0 : a ∈ S xt := by simpa using hmem ⟨0, by omega⟩
    have h1 : a + d ∈ S xt := by simpa using hmem ⟨1, by omega⟩
    have h0I := Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1
    have h1I := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
    have hd_lt_L : d < L := by omega
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro h0z
      have hval := congrArg ZMod.val h0z
      rw [ZMod.val_natCast_of_lt (by omega : d < p), ZMod.val_zero] at hval
      omega
    have hxtP : xt ∈ P := (Finset.mem_filter.mp h).1
    have hxt2_ne : xt.2 ≠ 0 := by
      have hmemT : xt.2 ∈ T := (Finset.mem_product.mp hxtP).2
      exact (Finset.mem_erase.mp hmemT).1
    exact ⟨h0I.1, h0I.2, by omega, hd_lt_L, hd_ne, hxt2_ne, hmem⟩
  have hmaps : Set.MapsTo φ (bad : Set (ZMod p × ZMod p))
      ((AP ×ˢ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L) : Finset _) : Set _) := by
    intro xt hxt
    have hxt' : xt ∈ bad := Finset.mem_coe.mp hxt
    obtain ⟨ha1, haL, hd1, hdL, hd_ne, hxt2_ne, hmem⟩ := hbad_witness xt hxt'
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, φ, dif_pos hxt']
    refine ⟨?_, ⟨⟨ha1, haL⟩, ⟨hd1, hdL.le⟩⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hd_ne hxt2_ne, fun i => ?_⟩
    let hex := (Finset.mem_filter.mp hxt').2
    let a : ℕ := Classical.choose hex
    let d : ℕ := Classical.choose (Classical.choose_spec hex)
    have hiA : xt.1 + ((a + i.val * d : ℕ) : ZMod p) * xt.2 ∈ A :=
      (Finset.mem_filter.mp (hmem i)).2
    have heq : xt.1 + (a : ZMod p) * xt.2 + (i.val : ZMod p) * ((d : ZMod p) * xt.2) =
        xt.1 + ((a + i.val * d : ℕ) : ZMod p) * xt.2 := by
      push_cast
      ring
    rwa [heq]
  have hinj : Set.InjOn φ (bad : Set (ZMod p × ZMod p)) := by
    intro xt₁ h₁ xt₂ h₂ heq
    have h₁' : xt₁ ∈ bad := Finset.mem_coe.mp h₁
    have h₂' : xt₂ ∈ bad := Finset.mem_coe.mp h₂
    obtain ⟨_, _, _, _, hd₁_ne, _, _⟩ := hbad_witness xt₁ h₁'
    simp only [φ, dif_pos h₁', dif_pos h₂'] at heq
    have hpair1 := congrArg Prod.fst heq
    have hpair2 := congrArg Prod.snd heq
    let hex₁ := (Finset.mem_filter.mp h₁').2
    let hex₂ := (Finset.mem_filter.mp h₂').2
    let a₁ : ℕ := Classical.choose hex₁
    let d₁ : ℕ := Classical.choose (Classical.choose_spec hex₁)
    let a₂ : ℕ := Classical.choose hex₂
    let d₂ : ℕ := Classical.choose (Classical.choose_spec hex₂)
    have ha_eq : a₁ = a₂ := congrArg Prod.fst hpair2
    have hd_eq : d₁ = d₂ := congrArg Prod.snd hpair2
    have hu1 : xt₁.1 + (a₁ : ZMod p) * xt₁.2 = xt₂.1 + (a₂ : ZMod p) * xt₂.2 :=
      congrArg Prod.fst hpair1
    have hu2 : (d₁ : ZMod p) * xt₁.2 = (d₂ : ZMod p) * xt₂.2 := congrArg Prod.snd hpair1
    rw [← hd_eq] at hu2
    have hxt2 : xt₁.2 = xt₂.2 := mul_left_cancel₀ hd₁_ne hu2
    rw [← ha_eq, ← hxt2] at hu1
    have hxt1 : xt₁.1 = xt₂.1 := add_right_cancel hu1
    exact Prod.ext hxt1 hxt2
  have hbad_le : bad.card ≤ L ^ 2 * AP.card := by
    have hle : bad.card ≤ (AP ×ˢ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L)).card := by
      refine Finset.card_le_card_of_injOn φ ?_ hinj
      intro xt hxt
      exact hmaps (Finset.mem_coe.mpr hxt)
    rw [Finset.card_product, Finset.card_product, Nat.card_Icc] at hle
    have hL1 : L + 1 - 1 = L := by omega
    rw [hL1] at hle
    calc bad.card ≤ AP.card * (L * L) := hle
      _ = L ^ 2 * AP.card := by ring
  calc (p - 1) * L * A.card
      = ∑ xt ∈ P, (S xt).card := hsum_S.symm
    _ ≤ (p - 1) * p * M + L * bad.card := hsum_le
    _ ≤ (p - 1) * p * M + L * (L ^ 2 * AP.card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left L hbad_le) _
    _ = (p - 1) * p * M + L ^ 3 * AP.card := by ring
