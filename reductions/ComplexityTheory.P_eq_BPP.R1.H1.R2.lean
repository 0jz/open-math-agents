import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1
import Mathlib

/-!
# Polynomial-Range PRG Derandomization from Logarithmic-Seed Boolean PRGs

Reduces `ComplexityTheory.P_eq_BPP.R1.H1` (existence of a polynomial-range `ℕ`-indexed
generator `G(1^|x|, i)` that `1/6`-fools every polynomial-time predicate `R(x, ·)`) to
standard logarithmic-seed Boolean-string pseudorandom generators (Nisan-Wigderson 1994 /
Impagliazzo-Wigderson 1997):

- `H1`: Every polynomial-time predicate `R(x, r)` with randomness length `p(|x|)` admits a
  constant `c` and a polynomial-time Boolean-seed generator `G_seed : List Bool × List Bool → List Bool`
  taking seeds of logarithmic length `s(|x|) = c * (Nat.log 2 (|x| + 2) + 1)` that `1/8`-fools
  `R(x, ·)` over uniform seeds in `{0, 1}^{s(|x|)}`.
- `H2`: Composing `G_seed` with modular binary-seed indexing
  `(u, i) ↦ G_seed (u, natToBits (seedLen c u.length) (i % 2 ^ seedLen c u.length))`
  preserves `ComplexityTheory.IsPolyTime`.

In `main`, we set `q(n) := 24 * (2 * (n + 2))^c`, so `2^{s(n)} ≤ (2 * (n + 2))^c` implies
`2^{s(n)} / q(n) ≤ 1 / 24`. Via the exact binary bijection `Fin (2^s) ≃ (Fin s → Bool)` and
Euclidean division `q(n) = d * 2^{s(n)} + r` (`r < 2^{s(n)}`), the modular wrap-around error
is strictly less than `2^{s(n)} / q(n) ≤ 1 / 24`. Combining with `1 / 8`-fooling from `H1`
yields total distinguishing error `< 1 / 24 + 1 / 8 = 1 / 6`.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R2

open ComplexityTheory

/-- Logarithmic seed length `c * (⌊log₂(n + 2)⌋ + 1)` ensuring `2^{seedLen c n} ≤ (2*(n+2))^c`. -/
def seedLen (c n : ℕ) : ℕ :=
  c * (Nat.log 2 (n + 2) + 1)

/-- Fixed-width `s`-bit little-endian binary expansion of a natural number `m`. -/
def natToBits (s m : ℕ) : List Bool :=
  List.ofFn fun j : Fin s => Nat.testBit m j.1

private def bitsToNat : ∀ s : ℕ, (Fin s → Bool) → ℕ
  | 0, _ => 0
  | s + 1, r => (if r 0 then 1 else 0) + 2 * bitsToNat s (fun j => r j.succ)

private lemma bitsToNat_lt : ∀ (s : ℕ) (r : Fin s → Bool), bitsToNat s r < 2 ^ s
  | 0, _ => by simp [bitsToNat]
  | s + 1, r => by
    have ih := bitsToNat_lt s (fun j => r j.succ)
    simp only [bitsToNat, pow_succ]
    split_ifs <;> omega

private lemma testBit_bitsToNat : ∀ (s : ℕ) (r : Fin s → Bool) (j : Fin s),
    Nat.testBit (bitsToNat s r) j.1 = r j
  | 0, _, j => Fin.elim0 j
  | s + 1, r, j => by
    refine Fin.cases ?_ ?_ j
    · simp only [bitsToNat, Fin.val_zero, Nat.testBit_zero]
      cases h0 : r 0 <;> simp
    · intro i
      simp only [bitsToNat, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if r 0 then 1 else 0) + 2 * bitsToNat s (fun k => r k.succ)) / 2 =
          bitsToNat s (fun k => r k.succ) := by
        cases r 0 <;> (simp; try omega)
      rw [hdiv]
      exact testBit_bitsToNat s (fun k => r k.succ) i

private lemma two_pow_seedLen_le (c n : ℕ) :
    2 ^ seedLen c n ≤ (2 * (n + 2)) ^ c := by
  have hlog : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hstep : 2 ^ (Nat.log 2 (n + 2) + 1) ≤ 2 * (n + 2) := by
    rw [pow_succ']
    omega
  rw [seedLen, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hstep c

private lemma card_filter_natToBits (s : ℕ) (P : List Bool → Bool) :
    ((Finset.range (2 ^ s)).filter fun m => P (natToBits s m) = true).card =
    (Finset.univ.filter fun r : Fin s → Bool => P (List.ofFn r) = true).card := by
  refine Finset.card_bij (fun m _ => fun j : Fin s => Nat.testBit m j.1) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ _, hm.2⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    refine Nat.eq_of_testBit_eq fun k => ?_
    by_cases hk : k < s
    · exact congrFun heq ⟨k, hk⟩
    · have h1 : m₁ < 2 ^ k := lt_of_lt_of_le hm₁.1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : m₂ < 2 ^ k := lt_of_lt_of_le hm₂.1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  · intro r hr
    rw [Finset.mem_filter] at hr
    refine ⟨bitsToNat s r, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨bitsToNat_lt s r, ?_⟩
      have hbits : natToBits s (bitsToNat s r) = List.ofFn r := by
        simp only [natToBits]
        congr 1
        ext j
        exact testBit_bitsToNat s r j
      rw [hbits]
      exact hr.2
    · ext j
      exact testBit_bitsToNat s r j

private lemma card_filter_range_add (a b : ℕ) (f : ℕ → Bool) :
    ((Finset.range (a + b)).filter fun i => f i = true).card =
    ((Finset.range a).filter fun i => f i = true).card +
    ((Finset.range b).filter fun j => f (a + j) = true).card := by
  have hunion : Finset.range (a + b) =
      Finset.range a ∪ (Finset.range b).map (addLeftEmbedding a) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, addLeftEmbedding_apply]
    constructor
    · intro hx
      by_cases hxa : x < a
      · exact Or.inl hxa
      · exact Or.inr ⟨x - a, by omega, by omega⟩
    · rintro (hx | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range a) ((Finset.range b).map (addLeftEmbedding a)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_map] at hx2
    obtain ⟨j, _, rfl⟩ := hx2
    simp only [addLeftEmbedding_apply] at hx1
    omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  refine Finset.card_bij (fun x _ => x - a) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_map] at hx
    obtain ⟨⟨j, hj, rfl⟩, hfx⟩ := hx
    rw [Finset.mem_filter]
    simp only [addLeftEmbedding_apply, add_tsub_cancel_left] at hfx ⊢
    exact ⟨hj, hfx⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_filter, Finset.mem_map] at hx₁ hx₂
    obtain ⟨⟨j₁, _, rfl⟩, _⟩ := hx₁
    obtain ⟨⟨j₂, _, rfl⟩, _⟩ := hx₂
    simp only [addLeftEmbedding_apply] at heq ⊢
    omega
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨a + j, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_map]
    exact ⟨⟨j, hj.1, rfl⟩, hj.2⟩

private lemma card_filter_mul_mod (d M : ℕ) (P : ℕ → Bool) :
    ((Finset.range (d * M)).filter fun i => P (i % M) = true).card =
    d * ((Finset.range M).filter fun j => P j = true).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, card_filter_range_add, ih]
    have hrem : ((Finset.range M).filter fun j => P ((d * M + j) % M) = true).card =
        ((Finset.range M).filter fun j => P j = true).card := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hj, hP⟩ <;> refine ⟨hj, ?_⟩
      · rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj] at hP
      · rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [hrem]
    ring

private lemma card_filter_mod_split (Q M : ℕ) (hM : 0 < M) (P : ℕ → Bool) :
    ((Finset.range Q).filter fun i => P (i % M) = true).card =
    (Q / M) * ((Finset.range M).filter fun j => P j = true).card +
    ((Finset.range (Q % M)).filter fun j => P j = true).card := by
  have hQ : Q = (Q / M) * M + Q % M := by
    rw [mul_comm]
    exact (Nat.div_add_mod Q M).symm
  conv_lhs => rw [hQ]
  rw [card_filter_range_add, card_filter_mul_mod]
  congr 1
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have hlt_of : j < Q % M → j < M := fun hj => lt_trans hj (Nat.mod_lt Q hM)
  constructor <;> rintro ⟨hj, hP⟩ <;> refine ⟨hj, ?_⟩
  · rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hlt_of hj)] at hP
  · rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hlt_of hj)]

private lemma abs_mod_avg_sub_lt (Q M A B : ℕ) (hM : 0 < M) (hQ : 0 < Q)
    (hA : A ≤ M) (hB : B ≤ Q % M) :
    |(((Q / M * A + B : ℕ) : ℚ) / (Q : ℚ)) - ((A : ℚ) / (M : ℚ))| < (M : ℚ) / (Q : ℚ) := by
  set d : ℕ := Q / M
  set r : ℕ := Q % M
  have hr : r < M := Nat.mod_lt Q hM
  have hQeq : (Q : ℚ) = (d : ℚ) * (M : ℚ) + (r : ℚ) := by
    have hnat : Q = d * M + r := by
      dsimp only [d, r]
      rw [mul_comm]
      exact (Nat.div_add_mod Q M).symm
    exact_mod_cast hnat
  have hMpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hQpos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  have hdiff : (((d * A + B : ℕ) : ℚ) / (Q : ℚ)) - ((A : ℚ) / (M : ℚ)) =
      ((B : ℚ) * (M : ℚ) - (A : ℚ) * (r : ℚ)) / ((Q : ℚ) * (M : ℚ)) := by
    push_cast
    field_simp [hQpos.ne', hMpos.ne']
    rw [hQeq]
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hQpos hMpos)]
  have hnum : |(B : ℚ) * (M : ℚ) - (A : ℚ) * (r : ℚ)| < (M : ℚ) * (M : ℚ) := by
    have hA_q : (A : ℚ) ≤ (M : ℚ) := Nat.cast_le.mpr hA
    have hB_q : (B : ℚ) ≤ (r : ℚ) := Nat.cast_le.mpr hB
    have hr_q : (r : ℚ) < (M : ℚ) := Nat.cast_lt.mpr hr
    have hBM : (B : ℚ) * (M : ℚ) < (M : ℚ) * (M : ℚ) := by
      have h1 : (B : ℚ) * (M : ℚ) ≤ (r : ℚ) * (M : ℚ) := mul_le_mul_of_nonneg_right hB_q hMpos.le
      have h2 : (r : ℚ) * (M : ℚ) < (M : ℚ) * (M : ℚ) := mul_lt_mul_of_pos_right hr_q hMpos
      linarith
    have hAr : (A : ℚ) * (r : ℚ) < (M : ℚ) * (M : ℚ) := by
      have h1 : (A : ℚ) * (r : ℚ) ≤ (M : ℚ) * (r : ℚ) := mul_le_mul_of_nonneg_right hA_q (Nat.cast_nonneg r)
      have h2 : (M : ℚ) * (r : ℚ) < (M : ℚ) * (M : ℚ) := mul_lt_mul_of_pos_left hr_q hMpos
      linarith
    rw [abs_lt]
    constructor
    · nlinarith [show (0 : ℚ) ≤ (B : ℚ) from Nat.cast_nonneg B, show (0 : ℚ) ≤ (M : ℚ) from Nat.cast_nonneg M]
    · nlinarith [show (0 : ℚ) ≤ (A : ℚ) from Nat.cast_nonneg A, show (0 : ℚ) ≤ (r : ℚ) from Nat.cast_nonneg r]
  have hquot : ((M : ℚ) * (M : ℚ)) / ((Q : ℚ) * (M : ℚ)) = (M : ℚ) / (Q : ℚ) := by
    field_simp [hQpos.ne', hMpos.ne']
  rw [← hquot]
  exact div_lt_div_of_pos_right hnum (mul_pos hQpos hMpos)

/-- H1: Every polynomial-time predicate `R(x, r)` with randomness length `p(|x|)` admits a
polynomial-time logarithmic-seed Boolean PRG `G_seed` that `1/8`-fools `R(x, ·)`. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime R →
    ∃ (c : ℕ) (G_seed : (List Bool × List Bool) → List Bool),
      ComplexityTheory.IsPolyTime G_seed ∧
      ∀ x : List Bool,
        (∀ r : Fin (seedLen c x.length) → Bool,
          (G_seed (List.replicate x.length false, List.ofFn r)).length = p.eval x.length) ∧
        |(((Finset.univ.filter
            fun r : Fin (seedLen c x.length) → Bool =>
              R (x, G_seed (List.replicate x.length false, List.ofFn r)) = true).card : ℚ) /
            (2 : ℚ) ^ (seedLen c x.length)) -
         (((Finset.univ.filter
            fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ (p.eval x.length))| < (1 : ℚ) / 8

/-- H2: Composing a polynomial-time Boolean-seed generator `G_seed` with modular binary-seed
indexing preserves `ComplexityTheory.IsPolyTime`. -/
def H2 : Prop :=
  ∀ (c : ℕ) (G_seed : (List Bool × List Bool) → List Bool),
    ComplexityTheory.IsPolyTime G_seed →
    ComplexityTheory.IsPolyTime (fun p : List Bool × ℕ =>
      G_seed (p.1, natToBits (seedLen c p.1.length) (p.2 % 2 ^ seedLen c p.1.length)))

theorem main :
    H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1.H1 := by
  intro h1 h2 p R hR
  obtain ⟨c, G_seed, hG_poly, hG_spec⟩ := h1 p R hR
  let q : Polynomial ℕ := Polynomial.C 24 * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 2)) ^ c
  let G : (List Bool × ℕ) → List Bool := fun pr =>
    G_seed (pr.1, natToBits (seedLen c pr.1.length) (pr.2 % 2 ^ seedLen c pr.1.length))
  refine ⟨q, G, h2 c G_seed hG_poly, fun x => ?_⟩
  set n : ℕ := x.length
  set s : ℕ := seedLen c n
  set M : ℕ := 2 ^ s
  set Q : ℕ := q.eval n
  have hQ_eq : Q = 24 * (2 * (n + 2)) ^ c := by
    simp [Q, q]
  have hM_pos : 0 < M := Nat.two_pow_pos s
  have hM_le : M ≤ (2 * (n + 2)) ^ c := two_pow_seedLen_le c n
  have h24M_le : 24 * M ≤ Q := by
    rw [hQ_eq]
    exact Nat.mul_le_mul_left 24 hM_le
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by omega) h24M_le
  obtain ⟨hlen_seed, hfool_seed⟩ := hG_spec x
  refine ⟨hQ_pos, fun i _ => ?_, ?_⟩
  · have hlen_rep : (List.replicate n false).length = n := List.length_replicate
    dsimp only [G]
    rw [hlen_rep]
    exact hlen_seed (fun j : Fin s => Nat.testBit (i % M) j.1)
  · set P : List Bool → Bool := fun b => R (x, G_seed (List.replicate n false, b))
    have hG_card :
        ((Finset.range Q).filter fun i => R (x, G (List.replicate n false, i)) = true).card =
        (Q / M) * ((Finset.range M).filter fun j => P (natToBits s j) = true).card +
        ((Finset.range (Q % M)).filter fun j => P (natToBits s j) = true).card := by
      have hlen_rep : (List.replicate n false).length = n := List.length_replicate
      have heq : ((Finset.range Q).filter fun i => R (x, G (List.replicate n false, i)) = true) =
          ((Finset.range Q).filter fun i => P (natToBits s (i % M)) = true) := by
        ext i
        simp [G, P, hlen_rep, s, M]
      rw [heq]
      exact card_filter_mod_split Q M hM_pos (fun j => P (natToBits s j))
    set A : ℕ := ((Finset.range M).filter fun j => P (natToBits s j) = true).card
    set B : ℕ := ((Finset.range (Q % M)).filter fun j => P (natToBits s j) = true).card
    have hA_eq : A = (Finset.univ.filter fun r : Fin s → Bool =>
        R (x, G_seed (List.replicate n false, List.ofFn r)) = true).card :=
      card_filter_natToBits s P
    have hA_le : A ≤ M := le_trans (Finset.card_filter_le _ _) (by simp)
    have hB_le : B ≤ Q % M := le_trans (Finset.card_filter_le _ _) (by simp)
    have hwrap : |(((Q / M * A + B : ℕ) : ℚ) / (Q : ℚ)) - ((A : ℚ) / (M : ℚ))| < (M : ℚ) / (Q : ℚ) :=
      abs_mod_avg_sub_lt Q M A B hM_pos hQ_pos hA_le hB_le
    have hMQ_le : (M : ℚ) / (Q : ℚ) ≤ (1 : ℚ) / 24 := by
      have hQpos_q : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ_pos
      rw [div_le_div_iff₀ hQpos_q (by norm_num : (0 : ℚ) < 24)]
      have h24_q : (24 : ℚ) * (M : ℚ) ≤ (Q : ℚ) := by exact_mod_cast h24M_le
      linarith
    have hwrap24 : |(((Q / M * A + B : ℕ) : ℚ) / (Q : ℚ)) - ((A : ℚ) / (M : ℚ))| < (1 : ℚ) / 24 :=
      lt_of_lt_of_le hwrap hMQ_le
    set pU : ℚ := ((Finset.univ.filter
        fun r : Fin (p.eval n) → Bool => R (x, List.ofFn r) = true).card : ℚ) /
        (2 : ℚ) ^ (p.eval n)
    have hM_cast : (M : ℚ) = (2 : ℚ) ^ s := by
      simp [M]
    have hfool' : |(A : ℚ) / (M : ℚ) - pU| < (1 : ℚ) / 8 := by
      rw [hA_eq, hM_cast]
      exact hfool_seed
    rw [hG_card]
    have htri : |(((Q / M * A + B : ℕ) : ℚ) / (Q : ℚ)) - pU| ≤
        |(((Q / M * A + B : ℕ) : ℚ) / (Q : ℚ)) - ((A : ℚ) / (M : ℚ))| +
        |((A : ℚ) / (M : ℚ)) - pU| := by
      have hsplit : (((Q / M * A + B : ℕ) : ℚ) / (Q : ℚ)) - pU =
          ((((Q / M * A + B : ℕ) : ℚ) / (Q : ℚ)) - ((A : ℚ) / (M : ℚ))) +
          (((A : ℚ) / (M : ℚ)) - pU) := by ring
      rw [hsplit]
      exact abs_add_le _ _
    linarith

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R2
