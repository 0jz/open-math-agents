import OMAStatements.S_mo_202089
import Mathlib

namespace OMA.S_mo_202089

lemma colcard {m n : ℕ} (E : Finset (Fin m × Fin n)) (c : Fin n) :
    (E.filter (fun p => p.2 = c)).card
      = (Finset.univ.filter (fun a : Fin m => (a, c) ∈ E)).card := by
  classical
  have h : E.filter (fun p => p.2 = c)
      = (Finset.univ.filter (fun a : Fin m => (a, c) ∈ E)).image (fun a => (a, c)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨a, h, rfl, rfl⟩
    · rintro ⟨a', h, rfl, rfl⟩
      exact ⟨h, rfl⟩
  rw [h, Finset.card_image_of_injective]
  intro a a' h
  exact (Prod.mk.inj h).1

lemma fiber_sum {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    E.card = ∑ c : Fin n, (E.filter (fun p => p.2 = c)).card :=
  Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))

/-- Kovari-Sos-Turan double counting. -/
lemma kst_count (m n s t : ℕ) (E : Finset (Fin m × Fin n)) (h : ¬ HasSubboard E s t) :
    ∑ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) s
      ≤ (t - 1) * Nat.choose m s := by
  classical
  have h1 : ∀ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) s
      = ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S => S ⊆ Finset.univ.filter (fun a : Fin m => (a, c) ∈ E))).card := by
    intro c
    rw [colcard, ← Finset.card_powersetCard]
    congr 1
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
    tauto
  rw [Finset.sum_congr rfl (fun c _ => h1 c)]
  have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.powersetCard s (Finset.univ : Finset (Fin m)))
    (r := fun c S => S ⊆ Finset.univ.filter (fun a : Fin m => (a, c) ∈ E))
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h2
  rw [h2]
  have h3 : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
      (Finset.univ.filter (fun c : Fin n =>
        S ⊆ Finset.univ.filter (fun a : Fin m => (a, c) ∈ E))).card ≤ t - 1 := by
    intro S hS
    by_contra hlt
    have hle : t ≤ (Finset.univ.filter (fun c : Fin n =>
        S ⊆ Finset.univ.filter (fun a : Fin m => (a, c) ∈ E))).card := by omega
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq hle
    apply h
    refine ⟨S, B, (Finset.mem_powersetCard.mp hS).2, hBc, ?_⟩
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    have h4 := hB hab.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h4
    have h5 := h4 hab.1
    simpa using h5
  calc _ ≤ ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)), (t - 1) :=
        Finset.sum_le_sum h3
    _ = (t - 1) * Nat.choose m s := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]

/-- From the binomial inequality to the explicit real-power bound. -/
lemma kst_real (m n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (d : Fin n → ℕ)
    (h : ∑ c, Nat.choose (d c) s ≤ (t - 1) * Nat.choose m s) :
    ((∑ c, d c : ℕ) : ℝ) ≤
      ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ))
        + ((s : ℝ) - 1) * (n : ℝ) := by
  have hA : ∑ c, d c ≤ ∑ c, (d c + 1 - s) + (s - 1) * n := by
    calc ∑ c, d c ≤ ∑ c, ((d c + 1 - s) + (s - 1)) :=
          Finset.sum_le_sum (fun c _ => by omega)
      _ = ∑ c, (d c + 1 - s) + (s - 1) * n := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm]
  have hB : ∑ c, (d c + 1 - s) ^ s ≤ (t - 1) * m ^ s := by
    calc ∑ c, (d c + 1 - s) ^ s ≤ ∑ c, s.factorial * Nat.choose (d c) s :=
          Finset.sum_le_sum (fun c _ => by
            rw [← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.pow_sub_le_descFactorial _ _)
      _ = s.factorial * ∑ c, Nat.choose (d c) s := by rw [Finset.mul_sum]
      _ ≤ s.factorial * ((t - 1) * Nat.choose m s) := Nat.mul_le_mul_left _ h
      _ = (t - 1) * m.descFactorial s := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ (t - 1) * m ^ s := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have hC : (∑ c, (d c + 1 - s)) ^ s ≤ n ^ (s - 1) * ∑ c, (d c + 1 - s) ^ s := by
    have h0 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin n)))
      (f := fun c => d c + 1 - s) (fun _ _ => Nat.zero_le _) (s - 1)
    rw [Nat.sub_add_cancel hs] at h0
    simpa using h0
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ∑ c, (d c + 1 - s) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ∑ c, d c := ⟨_, rfl⟩
  rw [← hX] at hA hC
  rw [← hD] at hA ⊢
  have hXs : X ^ s ≤ n ^ (s - 1) * ((t - 1) * m ^ s) :=
    le_trans hC (Nat.mul_le_mul_left _ hB)
  have ht' : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hXR : (X : ℝ) ^ s ≤ (n : ℝ) ^ (s - 1) * (((t : ℝ) - 1) * (m : ℝ) ^ s) := by
    have h0 := (Nat.cast_le (α := ℝ)).mpr hXs
    push_cast [Nat.cast_sub ht] at h0
    exact h0
  have hY0 : 0 ≤ ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ht' _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hYs : (((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ))) ^ s
      = (n : ℝ) ^ (s - 1) * (((t : ℝ) - 1) * (m : ℝ) ^ s) := by
    have e1 : (((t : ℝ) - 1) ^ (1 / (s : ℝ))) ^ s = (t : ℝ) - 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht', one_div, inv_mul_cancel₀ hs0,
        Real.rpow_one]
    have e2 : ((n : ℝ) ^ (1 - 1 / (s : ℝ))) ^ s = (n : ℝ) ^ (s - 1) := by
      have e3 : (1 - 1 / (s : ℝ)) * (s : ℝ) = ((s - 1 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hs]
        field_simp
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - 1 / (s : ℝ))) s,
        ← Real.rpow_mul (Nat.cast_nonneg n), e3, Real.rpow_natCast]
    rw [mul_pow, mul_pow, e1, e2]; ring
  have hXY : (X : ℝ) ≤ ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) :=
    le_of_pow_le_pow_left₀ (Nat.one_le_iff_ne_zero.mp hs) hY0 (by rw [hYs]; exact hXR)
  have hAR : (D : ℝ) ≤ (X : ℝ) + ((s : ℝ) - 1) * (n : ℝ) := by
    have h0 := (Nat.cast_le (α := ℝ)).mpr hA
    push_cast [Nat.cast_sub hs] at h0
    exact h0
  linarith

lemma swap_no {m n s t : ℕ} (E : Finset (Fin m × Fin n)) (h : ¬ HasSubboard E s t) :
    ¬ HasSubboard (E.map (Equiv.prodComm (Fin m) (Fin n)).toEmbedding) t s := by
  rintro ⟨A, B, hA, hB, hsub⟩
  apply h
  refine ⟨B, A, hB, hA, ?_⟩
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_product] at hab
  have h1 := hsub (Finset.mk_mem_product hab.2 hab.1)
  simpa using h1

lemma sq_choose (d : ℕ) : d ^ 2 = 2 * Nat.choose d 2 + d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    have h1 : (k + 1).choose 2 = k + k.choose 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
    rw [h1]
    nlinarith [ih]

lemma quad (m n : ℕ) (E : Finset (Fin m × Fin n)) (h : ¬ HasSubboard E 2 2) :
    E.card ^ 2 ≤ n * (2 * Nat.choose m 2 + E.card) := by
  have h1 := kst_count m n 2 2 E h
  have h2 := fiber_sum E
  have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun c => (E.filter (fun p => p.2 = c)).card)
  simp only [Nat.cast_id, Finset.card_univ, Fintype.card_fin] at h3
  rw [← h2] at h3
  have h4 : ∑ c : Fin n, (E.filter (fun p => p.2 = c)).card ^ 2
      = 2 * ∑ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) 2 + E.card := by
    rw [h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun c _ => sq_choose _)
  rw [h4] at h3
  calc E.card ^ 2
      ≤ n * (2 * ∑ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) 2 + E.card) := h3
    _ ≤ n * (2 * Nat.choose m 2 + E.card) := by
      apply Nat.mul_le_mul_left
      have h5 : (2 - 1) * Nat.choose m 2 = Nat.choose m 2 := by simp
      omega

lemma reiman (m n : ℕ) (hn : 0 < n) (E : Finset (Fin m × Fin n)) (h : ¬ HasSubboard E 2 2) :
    (E.card : ℝ) ≤
      ((n : ℝ) / 2) * (1 + Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ))) := by
  have hq := quad m n E h
  have hm := sq_choose m
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = E.card := ⟨_, rfl⟩
  rw [← he] at hq ⊢
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = Nat.choose m 2 := ⟨_, rfl⟩
  rw [← hC] at hq hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (e : ℝ) ^ 2 ≤ n * (2 * (C : ℝ) + e) := by exact_mod_cast hq
  have hmR : (m : ℝ) ^ 2 = 2 * (C : ℝ) + m := by exact_mod_cast hm
  have hqR' : (e : ℝ) ^ 2 ≤ n * ((m : ℝ) ^ 2 - m + e) := by
    have h0 : (m : ℝ) ^ 2 - m + e = 2 * (C : ℝ) + e := by linarith
    rw [h0]; exact hqR
  have key : (2 * (e : ℝ) / n - 1) ^ 2 ≤ 1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) := by
    have h3 : 1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) - (2 * (e : ℝ) / n - 1) ^ 2
        = 4 * (n * ((m : ℝ) ^ 2 - m + e) - (e : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
      field_simp
      ring
    have h4 : 0 ≤ 4 * (n * ((m : ℝ) ^ 2 - m + e) - (e : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
      apply div_nonneg _ (by positivity)
      linarith
    linarith
  have h5 := Real.abs_le_sqrt key
  have h6 : 2 * (e : ℝ) / n - 1 ≤ Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)) :=
    le_trans (le_abs_self _) h5
  have h7 : 2 * (e : ℝ) / n ≤ 1 + Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)) := by
    linarith
  rw [div_le_iff₀ hnR] at h7
  linarith

def fano (i j : Fin 7) : Bool := decide (j - i = 0 ∨ j - i = 1 ∨ j - i = 3)

lemma fano_no : ∀ a b c d : Fin 7, a ≠ b → c ≠ d →
    ¬ (fano a c = true ∧ fano a d = true ∧ fano b c = true ∧ fano b d = true) := by
  decide

lemma fano_card :
    (Finset.univ.filter (fun p : Fin 7 × Fin 7 => fano p.1 p.2 = true)).card = 21 := by
  decide

end OMA.S_mo_202089

open OMA.S_mo_202089

theorem OMA.solution : type_of% @OMA.S_mo_202089.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n t ht htn
    refine ⟨?_, ?_⟩
    · intro E hE
      by_contra h
      have h1 := kst_count m n 1 t E h
      have h2 := fiber_sum E
      simp only [Nat.choose_one_right] at h1
      rw [← h2] at h1
      nlinarith
    · obtain ⟨B0, -, hB0⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin n))) (n := t - 1)
        (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      refine ⟨Finset.univ ×ˢ B0, ?_, ?_⟩
      · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hB0]
      · rintro ⟨A, B, hA, hB, hsub⟩
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have h1 : B ⊆ B0 := by
          intro b hb
          have h2 := hsub (Finset.mk_mem_product ha hb)
          exact (Finset.mem_product.mp h2).2
        have h3 := Finset.card_le_card h1
        omega
  · intro m n s t hs ht E h
    have h1 := kst_count m n s t E h
    refine ⟨h1, ?_, ?_⟩
    · have h2 := fiber_sum E
      have h3 := kst_real m n s t hs ht _ h1
      rw [← h2] at h3
      exact h3
    · have h' := swap_no E h
      have h1' := kst_count n m t s _ h'
      have h2 := fiber_sum (E.map (Equiv.prodComm (Fin m) (Fin n)).toEmbedding)
      have h3 := kst_real n m t s ht hs _ h1'
      rw [← h2, Finset.card_map] at h3
      exact h3
  · intro m n hn E h
    exact reiman m n hn E h
  · intro E hE
    by_contra h
    have hq := quad 7 7 E h
    have h1 : Nat.choose 7 2 = 21 := by decide
    rw [h1] at hq
    nlinarith
  · refine ⟨Finset.univ.filter (fun p : Fin 7 × Fin 7 => fano p.1 p.2 = true), fano_card, ?_⟩
    rintro ⟨A, B, hA, hB, hsub⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
    obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hB
    have key : ∀ x y, x ∈ ({a, b} : Finset (Fin 7)) → y ∈ ({c, d} : Finset (Fin 7)) →
        fano x y = true := by
      intro x y hx hy
      have h1 := hsub (Finset.mk_mem_product hx hy)
      simpa using h1
    exact fano_no a b c d hab hcd
      ⟨key a c (by simp) (by simp), key a d (by simp) (by simp),
        key b c (by simp) (by simp), key b d (by simp) (by simp)⟩
