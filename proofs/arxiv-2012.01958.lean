import OMAStatements.S_arxiv_2012_01958
import Mathlib

open MvPolynomial OMA.S_arxiv_2012_01958

lemma OMA.egz_fun {n d : ℕ} (α : Fin (n + 1) → ℕ) (s : Fin (n + 1) → ℕ)
    (h : 2 * d - 1 ≤ ∑ i, s i) :
    ∃ s' : Fin (n + 1) → ℕ, (∀ i, s' i ≤ s i) ∧ ∑ i, s' i = d ∧ d ∣ ∑ i, α i * s' i := by
  classical
  obtain ⟨t, htF, htc, htd⟩ := Int.erdos_ginzburg_ziv
    (s := (Finset.univ : Finset (Fin (n + 1))).sigma (fun i => Finset.range (s i)))
    (fun x => (α x.1 : ℤ)) (by simpa using h)
  refine ⟨fun i => (t.filter (fun x => x.1 = i)).card, ?_, ?_, ?_⟩
  · intro i
    calc (t.filter (fun x => x.1 = i)).card ≤ (Finset.range (s i)).card := by
          apply Finset.card_le_card_of_injOn (fun x => x.2)
          · intro x hx
            have hx' := Finset.mem_filter.mp hx
            have := htF hx'.1
            simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range] at this
            simpa [← hx'.2] using this
          · rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy hxy
            have hx' := (Finset.mem_filter.mp hx).2
            have hy' := (Finset.mem_filter.mp hy).2
            simp only at hx' hy' hxy
            subst hx' hy' hxy
            rfl
      _ = s i := Finset.card_range _
  · exact (Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)).symm.trans htc
  · have key : (∑ x ∈ t, (α x.1 : ℤ)) =
        ((∑ i, α i * (t.filter (fun x => x.1 = i)).card : ℕ) : ℤ) := by
      rw [← Finset.sum_fiberwise t Sigma.fst]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [key] at htd
    exact Int.natCast_dvd_natCast.mp htd

lemma OMA.key {k : Type} [Field k] {n d : ℕ} (α : Fin (n + 1) → ℕ)
    (S : Subalgebra k (MvPolynomial (Fin (n + 1)) k))
    (hS : ∀ s : Fin (n + 1) →₀ ℕ, ∑ i, s i = d → d ∣ ∑ i, α i * s i →
      monomial s (1 : k) ∈ S) :
    ∀ (t : ℕ) (s : Fin (n + 1) →₀ ℕ), ∑ i, s i = t * d → d ∣ ∑ i, α i * s i →
      monomial s (1 : k) ∈ S := by
  intro t
  induction t with
  | zero =>
    intro s hs _
    have : s = 0 := by
      ext i
      have h0 : ∀ j, s j = 0 := by simpa using hs
      simpa using h0 i
    subst this
    exact S.one_mem
  | succ t ih =>
    intro s hs hα
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact hS s (by simpa using hs) hα
    · have hbig : 2 * d - 1 ≤ ∑ i, s i := by
        have : 2 * d ≤ (t + 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      obtain ⟨s', hle, hc, hd'⟩ := OMA.egz_fun α (fun i => s i) hbig
      set u : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm s' with hu
      have hu_apply : ∀ i, u i = s' i := fun i => rfl
      have hule : u ≤ s := fun i => hle i
      have hsplit : u + (s - u) = s := add_tsub_cancel_of_le hule
      have h1 : ∑ i, s i = ∑ i, u i + ∑ i, (s - u) i := by
        rw [← Finset.sum_add_distrib]
        conv_lhs => rw [← hsplit]
        simp
      have h2 : ∑ i, α i * s i = ∑ i, α i * u i + ∑ i, α i * (s - u) i := by
        rw [← Finset.sum_add_distrib]
        conv_lhs => rw [← hsplit]
        simp [mul_add]
      have h3 : monomial s (1 : k) = monomial u 1 * monomial (s - u) 1 := by
        rw [monomial_mul, hsplit, one_mul]
      rw [h3]
      apply S.mul_mem
      · exact hS u hc hd'
      · apply ih
        · have hc' : ∑ i, u i = d := hc
          rw [hs, hc', Nat.succ_mul] at h1
          linarith
        · have hd'' : d ∣ ∑ i, α i * u i := hd'
          rw [h2] at hα
          exact (Nat.dvd_add_right hd'').mp hα

lemma OMA.diagAct_monomial {k : Type} [Field k] {n : ℕ} (e : k) (w : Fin (n + 1) → ℕ)
    (s : Fin (n + 1) →₀ ℕ) (c : k) :
    diagAct e w (monomial s c) = monomial s (c * e ^ (∑ i, w i * s i)) := by
  unfold diagAct
  rw [aeval_monomial, monomial_eq (s := s), Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow, Finset.prod_mul_distrib, ← C_pow, ← pow_mul]
  rw [← map_prod C, Finset.prod_pow_eq_pow_sum, C_mul, algebraMap_eq]
  ring

lemma OMA.coeff_diagAct {k : Type} [Field k] {n : ℕ} (e : k) (w : Fin (n + 1) → ℕ)
    (p : MvPolynomial (Fin (n + 1)) k) (s : Fin (n + 1) →₀ ℕ) :
    coeff s (diagAct e w p) = coeff s p * e ^ (∑ i, w i * s i) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [OMA.diagAct_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, add_mul]

lemma OMA.inv_iff {k : Type} [Field k] {n : ℕ} (e : k) (w : Fin (n + 1) → ℕ)
    (p : MvPolynomial (Fin (n + 1)) k) :
    diagAct e w p = p ↔ ∀ s, coeff s p ≠ 0 → e ^ (∑ i, w i * s i) = 1 := by
  rw [MvPolynomial.ext_iff]
  constructor
  · intro h s hs
    have := h s
    rw [OMA.coeff_diagAct] at this
    exact mul_left_cancel₀ hs (by rw [this, mul_one])
  · intro h s
    rw [OMA.coeff_diagAct]
    by_cases hs : coeff s p = 0
    · simp [hs]
    · rw [h s hs, mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01958.main := by
  intro k _ n d e α hn hnd he _ _ _
  apply Set.Subset.antisymm
  · rintro p ⟨h1, h2⟩
    rw [OMA.inv_iff] at h1 h2
    rw [SetLike.mem_coe, ← support_sum_monomial_coeff p]
    apply Subalgebra.sum_mem
    intro s hs
    have hs0 : coeff s p ≠ 0 := by simpa using hs
    have hmon : monomial s (coeff s p) = coeff s p • monomial s (1 : k) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    apply Subalgebra.smul_mem
    have hd1 : d ∣ ∑ i, s i := by
      have := (he.pow_eq_one_iff_dvd _).mp (h2 s hs0)
      simpa using this
    have hd2 : d ∣ ∑ i, α i * s i := (he.pow_eq_one_iff_dvd _).mp (h1 s hs0)
    obtain ⟨t, ht⟩ := hd1
    refine OMA.key α _ ?_ t s (by rw [ht, mul_comm]) hd2
    intro s' hs' hα'
    apply Algebra.subset_adjoin
    refine ⟨s', rfl, hs', ?_⟩
    rw [OMA.diagAct_monomial, (he.pow_eq_one_iff_dvd _).mpr hα', mul_one]
  · have hle : Algebra.adjoin k
        {m : MvPolynomial (Fin (n + 1)) k | ∃ s : Fin (n + 1) →₀ ℕ,
            m = monomial s 1 ∧ ∑ i, s i = d ∧ diagAct e α m = m} ≤
        AlgHom.equalizer (diagAct e α) (AlgHom.id k _) ⊓
          AlgHom.equalizer (diagAct e (fun _ => 1)) (AlgHom.id k _) := by
      apply Algebra.adjoin_le
      rintro m ⟨s, rfl, hs, hm⟩
      refine ⟨hm, ?_⟩
      show diagAct e (fun _ => 1) (monomial s 1) = monomial s 1
      rw [OMA.diagAct_monomial]
      have : ∑ i, 1 * s i = d := by simpa using hs
      rw [this, he.pow_eq_one, mul_one]
    intro p hp
    have := hle hp
    exact ⟨this.1, this.2⟩
