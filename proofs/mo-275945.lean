import OMAStatements.S_mo_275945
import Mathlib

namespace OMA.W258

open OMA.S_mo_275945

theorem red (K : Type) [Field K] (s : Fin 2 → (Fin 1 →₀ ℕ))
    (hs0 : s 0 = Finsupp.single 0 2) (hs1 : s 1 = 0) (d : Fin 2 → K) (τ : K)
    (hd0 : d 0 = 1) (hd1 : d 1 = -τ ^ 2) (hτ : (2 : K) * τ ≠ 0) :
    ¬ IrreducibleSpace (PrimeSpectrum (hypersurfaceRing (equation s d))) := by
  have heq : equation s d = (MvPolynomial.X 0 - MvPolynomial.C τ) *
      (MvPolynomial.X 0 + MvPolynomial.C τ) := by
    unfold equation
    rw [Fin.sum_univ_two, hs0, hs1, hd0, hd1, ← MvPolynomial.X_pow_eq_monomial,
      ← MvPolynomial.C_apply]
    simp only [map_neg, map_pow]
    ring
  have hlift : ∀ σ : K, σ ^ 2 = τ ^ 2 → ∀ a ∈ Ideal.span {equation s d},
      MvPolynomial.eval (fun _ : Fin 1 => σ) a = 0 := by
    intro σ hσ a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [heq]
    simp only [map_mul, map_sub, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have : (σ - τ) * (σ + τ) = 0 := by ring_nf; rw [hσ]; ring
    rw [this, mul_zero]
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  intro hprime
  have hAB : (Ideal.Quotient.mk (Ideal.span {equation s d}) (MvPolynomial.X 0 - MvPolynomial.C τ)) *
      (Ideal.Quotient.mk (Ideal.span {equation s d}) (MvPolynomial.X 0 + MvPolynomial.C τ)) ∈
      nilradical (hypersurfaceRing (equation s d)) := by
    rw [← map_mul, ← heq]
    have : Ideal.Quotient.mk (Ideal.span {equation s d}) (equation s d) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    rw [this]
    exact Ideal.zero_mem _
  have hτ0 : τ ≠ 0 := fun h => hτ (by rw [h, mul_zero])
  rcases hprime.mem_or_mem hAB with h | h
  · obtain ⟨n, hn⟩ := mem_nilradical.1 h
    have := congrArg (Ideal.Quotient.lift (Ideal.span {equation s d})
      (MvPolynomial.eval (fun _ : Fin 1 => -τ)) (hlift (-τ) (by ring))) hn
    simp only [map_pow, Ideal.Quotient.lift_mk, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, map_zero] at this
    have h3 : -τ - τ = 0 := eq_zero_of_pow_eq_zero this
    apply hτ
    linear_combination -h3
  · obtain ⟨n, hn⟩ := mem_nilradical.1 h
    have := congrArg (Ideal.Quotient.lift (Ideal.span {equation s d})
      (MvPolynomial.eval (fun _ : Fin 1 => τ)) (hlift τ rfl)) hn
    simp only [map_pow, Ideal.Quotient.lift_mk, map_add, MvPolynomial.eval_X,
      MvPolynomial.eval_C, map_zero] at this
    have h3 : τ + τ = 0 := eq_zero_of_pow_eq_zero this
    apply hτ
    linear_combination h3


noncomputable def sEmb : Fin 2 ↪ (Fin 1 →₀ ℕ) :=
  ⟨fun i => if i = 0 then Finsupp.single 0 2 else 0, by
    intro i j h
    have hne : (Finsupp.single (0 : Fin 1) 2 : Fin 1 →₀ ℕ) ≠ 0 := by simp
    have hne2 := hne.symm
    fin_cases i <;> fin_cases j <;> simp_all⟩

theorem sEmb0 : sEmb 0 = Finsupp.single 0 2 := by
  show (if (0 : Fin 2) = 0 then Finsupp.single (0 : Fin 1) 2 else 0) = _
  simp
theorem sEmb1 : sEmb 1 = 0 := by
  show (if (1 : Fin 2) = 0 then Finsupp.single (0 : Fin 1) 2 else 0) = _
  simp

theorem dom : IsDomain (hypersurfaceRing (equation (k := ℚ) sEmb (fun _ => 1))) := by
  let e : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)
  have he : e (equation (k := ℚ) sEmb (fun _ => 1)) = Polynomial.X ^ 2 + 1 := by
    unfold equation
    rw [Fin.sum_univ_two, sEmb0, sEmb1, ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.C_apply]
    simp [e]
  have hirr : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
    have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
      rw [show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl]
      exact Polynomial.natDegree_X_pow_add_C
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; decide
    · intro x hx
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] at hx
      nlinarith [sq_nonneg x]
  have hirr2 : Irreducible (equation (k := ℚ) sEmb (fun _ => 1)) := by
    rw [← he] at hirr
    exact (MulEquiv.irreducible_iff e.toMulEquiv).1 hirr
  have hprime : (Ideal.span {equation (k := ℚ) sEmb (fun _ => 1)}).IsPrime :=
    (Ideal.span_singleton_prime hirr2.ne_zero).2 hirr2.prime
  exact Ideal.Quotient.isDomain _

end OMA.W258

open OMA.S_mo_275945 OMA.W258 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275945.main) := by
  intro h
  obtain ⟨U, hU, hmem, hall⟩ := h ℚ 1 2 sEmb (fun _ => 1) (fun _ => one_ne_zero) dom
  obtain ⟨S, hS⟩ := (PrimeSpectrum.isOpen_iff U).1 hU
  have h0 : parameterPoint (fun _ : Fin 2 => (1 : ℚ)) ∉ PrimeSpectrum.zeroLocus S := by
    rw [← hS]; exact fun hc => hc hmem
  rw [PrimeSpectrum.mem_zeroLocus, Set.not_subset] at h0
  obtain ⟨f, hfS, hf⟩ := h0
  have hf' : MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ)) f ≠ 0 :=
    fun hc => hf (RingHom.mem_ker.2 hc)
  let q : Polynomial ℚ := MvPolynomial.aeval
    (fun i : Fin 2 => if i = 0 then (1 : Polynomial ℚ) else Polynomial.X) f
  have hq : ∀ b : ℚ, q.eval b =
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then 1 else b) f := by
    intro b
    have : (Polynomial.evalRingHom b).comp (MvPolynomial.aeval
        (fun i : Fin 2 => if i = 0 then (1 : Polynomial ℚ) else Polynomial.X)).toRingHom =
        MvPolynomial.eval (fun i : Fin 2 => if i = 0 then 1 else b) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp
    exact congrArg (fun g => g f) this
  have hq0 : q ≠ 0 := by
    intro hc
    apply hf'
    have h1 := hq 1
    rw [hc, Polynomial.eval_zero] at h1
    have h6 : (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 1) = fun _ => 1 := by
      funext i; simp
    rw [h6] at h1
    exact h1.symm
  have hinf : (Set.range (fun n : ℕ => -(((n : ℚ) + 1) ^ 2))).Infinite := by
    apply Set.infinite_range_of_injective
    intro a b hab
    have h1 : ((a : ℚ) + 1) ^ 2 = ((b : ℚ) + 1) ^ 2 := neg_injective hab
    have h2 : (a : ℚ) + 1 = (b : ℚ) + 1 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).1 h1
    exact_mod_cast add_right_cancel h2
  obtain ⟨b, ⟨n, rfl⟩, hb⟩ := hinf.exists_notMem_finset q.roots.toFinset
  have ht : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hroot : q.eval (-(((n : ℚ) + 1) ^ 2)) ≠ 0 := by
    intro hc; apply hb; rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]; exact hc
  rw [hq] at hroot
  have hpU : parameterPoint (fun i : Fin 2 => if i = 0 then (1 : ℚ) else -(((n : ℚ) + 1) ^ 2)) ∈ U := by
    by_contra hn
    have h3 : parameterPoint (fun i : Fin 2 => if i = 0 then (1 : ℚ) else -(((n : ℚ) + 1) ^ 2)) ∈
        PrimeSpectrum.zeroLocus S := by rw [← hS]; exact hn
    exact hroot (RingHom.mem_ker.1 (h3 hfS))
  generalize hcdef : (fun i : Fin 2 => if i = 0 then (1 : ℚ) else -(((n : ℚ) + 1) ^ 2)) = c at hpU
  have hc0 : c 0 = 1 := by rw [← hcdef]; simp
  have hc1 : c 1 = -(((n : ℚ) + 1) ^ 2) := by rw [← hcdef]; simp
  let φ : ℚ →+* (parameterPoint c).asIdeal.ResidueField :=
    (algebraMap (MvPolynomial (Fin 2) ℚ) (parameterPoint c).asIdeal.ResidueField).comp
      MvPolynomial.C
  have hfc : ∀ i, fiberCoeff (parameterPoint c) i = φ (c i) := by
    intro i
    have h4 : algebraMap (MvPolynomial (Fin 2) ℚ) (parameterPoint c).asIdeal.ResidueField
        (MvPolynomial.X i - MvPolynomial.C (c i)) = 0 := by
      rw [Ideal.algebraMap_residueField_eq_zero]
      show _ ∈ RingHom.ker _
      rw [RingHom.mem_ker]; simp
    rw [map_sub, sub_eq_zero] at h4
    exact h4
  have hc : ∀ i, c i ≠ 0 := by
    intro i; fin_cases i
    · show c 0 ≠ 0
      rw [hc0]; exact one_ne_zero
    · show c 1 ≠ 0
      rw [hc1]; exact neg_ne_zero.2 (pow_ne_zero 2 ht)
  have hirr := hall _ hpU (fun i => by rw [hfc]; exact (map_ne_zero φ).2 (hc i))
  refine red _ sEmb sEmb0 sEmb1 _ (φ ((n : ℚ) + 1)) ?_ ?_ ?_ hirr
  · rw [hfc, hc0, map_one]
  · rw [hfc, hc1, map_neg, map_pow]
  · have h5 : (2 : (parameterPoint c).asIdeal.ResidueField) * φ ((n : ℚ) + 1) =
        φ (2 * ((n : ℚ) + 1)) := by rw [map_mul, map_ofNat]
    rw [h5]; exact (map_ne_zero φ).2 (by positivity)
