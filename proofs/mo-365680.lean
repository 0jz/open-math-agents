import OMAStatements.S_mo_365680
import Mathlib

namespace OMA.W236

open Polynomial

theorem res_prod {K : Type*} [CommRing K] [Nontrivial K] (n : ℕ) (a b : Fin n → K) :
    Polynomial.resultant (∏ i, (X - C (a i))) (∏ j, (X - C (b j))) n n =
      ∏ i, ∏ j, (a i - b j) := by
  have hdeg : ∀ c : Fin n → K, (∏ i, (X - C (c i))).natDegree = n := by
    intro c
    rw [natDegree_finsetProd_X_sub_C_eq_card]; simp
  have h := resultant_prod_left Finset.univ (fun i => X - C (a i)) (∏ j, (X - C (b j))) n
    (by simp) (by rw [hdeg])
  rw [hdeg] at h
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ (by rw [hdeg])]
  simp [eval_prod]

theorem shifted_prod {R : Type} [CommRing R] [Nontrivial R] (n : ℕ) (x : Fin n → R) :
    OMA.S_mo_365680.shiftedResultant n (∏ i, (X - C (x i))) =
      ∏ i, ∏ j, (C (x i) - (C (x j) - X)) := by
  have h1 : (∏ i, (X - C (x i)) : R[X]).map (C : R →+* R[X]) = ∏ i, (X - C (C (x i))) := by
    simp [Polynomial.map_prod]
  have h2 : (∏ i, (X - C (C (x i))) : R[X][X]).comp (X + C X) =
      ∏ j, (X - C (C (x j) - X)) := by
    rw [Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro j _
    simp
    ring
  show Polynomial.resultant ((∏ i, (X - C (x i)) : R[X]).map (C : R →+* R[X]))
    (((∏ i, (X - C (x i)) : R[X]).map (C : R →+* R[X])).comp (X + C X)) n n = _
  rw [h1, h2, res_prod]

theorem prod_split {ι K : Type*} [Fintype ι] [LinearOrder ι] [CommMonoid K] (F : ι → ι → K) :
    ∏ i, ∏ j, F i j = (∏ i, F i i) *
      ∏ p : {p : ι × ι // p.2 < p.1}, (F p.1.1 p.1.2 * F p.1.2 p.1.1) := by
  rw [← Finset.prod_product' Finset.univ Finset.univ F, Finset.univ_product_univ]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : ι × ι => p.1 = p.2)]
  congr 1
  · refine Finset.prod_nbij' (fun p => p.1) (fun i => (i, i)) ?_ ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro i _; simp
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro i _; rfl
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
  · rw [← Finset.prod_filter_mul_prod_filter_not
      (Finset.univ.filter (fun p : ι × ι => ¬ p.1 = p.2)) (fun p : ι × ι => p.2 < p.1)]
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_subtype (Finset.univ.filter (fun p : ι × ι => p.2 < p.1))
        (by simp) (fun p => F p.1 p.2)]
      apply Finset.prod_congr _ (fun _ _ => rfl)
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨fun e => by simp [e] at h, h⟩
    · rw [← Finset.prod_subtype (Finset.univ.filter (fun p : ι × ι => p.2 < p.1))
        (by simp) (fun p => F p.2 p.1)]
      refine Finset.prod_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap]
        exact lt_of_le_of_ne (not_lt.1 hp.2) hp.1
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap]
        exact ⟨fun e => by simp [e] at hp, not_lt.2 hp.le⟩
      · intro p _; simp
      · intro p _; simp
      · rintro ⟨a, b⟩ _; rfl

theorem sq_prod {R : Type} [CommRing R] {P : Type} [Fintype P] (c : P → R) :
    ∏ p : P, (X ^ 2 - C (c p)) = ∑ j ∈ Finset.range (Fintype.card P + 1),
      (-1) ^ j * (C ((Finset.univ.val.map c).esymm j) * X ^ (2 * (Fintype.card P - j))) := by
  have h := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map c)
  rw [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_univ] at h
  have h' : ∏ p : P, (X - C (c p)) = ∑ j ∈ Finset.range (Fintype.card P + 1),
      (-1) ^ j * (C ((Finset.univ.val.map c).esymm j) * X ^ (Fintype.card P - j)) := h
  have h2 := congrArg (Polynomial.compRingHom (X ^ 2 : R[X])) h'
  simp only [map_prod, map_sum, map_mul, map_pow, map_sub, map_neg, map_one,
    Polynomial.coe_compRingHom_apply, Polynomial.X_comp, Polynomial.C_comp, ← pow_mul] at h2
  exact h2

theorem coeff_extract {R : Type} [CommRing R] (n m k : ℕ) (hk : k ≤ m) (e : ℕ → R) :
    (X ^ n * ∑ j ∈ Finset.range (m + 1), (-1) ^ j * (C (e j) * X ^ (2 * (m - j)))).coeff
      (n + 2 * (m - k)) = (-1) ^ k * e k := by
  have hterm : ∀ j : ℕ, ((-1 : R[X]) ^ j * (C (e j) * X ^ (2 * (m - j)))).coeff (2 * (m - k)) =
      if 2 * (m - k) = 2 * (m - j) then (-1) ^ j * e j else 0 := by
    intro j
    rw [← C_1, ← C_neg, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [show n + 2 * (m - k) = 2 * (m - k) + n from add_comm _ _, coeff_X_pow_mul, finsetSum_coeff, Finset.sum_eq_single k]
  · rw [hterm, if_pos rfl]
  · intro j hj hjk
    rw [Finset.mem_range] at hj
    rw [hterm, if_neg (by omega)]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem shifted_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (n : ℕ) (f : A[X]) :
    (OMA.S_mo_365680.shiftedResultant n f).map ψ =
      OMA.S_mo_365680.shiftedResultant n (f.map ψ) := by
  show (Polynomial.resultant (f.map (C : A →+* A[X]))
      ((f.map (C : A →+* A[X])).comp (X + C X)) n n).map ψ =
    Polynomial.resultant ((f.map ψ).map (C : B →+* B[X]))
      (((f.map ψ).map (C : B →+* B[X])).comp (X + C X)) n n
  have h := resultant_map_map (f.map (C : A →+* A[X]))
    ((f.map (C : A →+* A[X])).comp (X + C X)) n n (Polynomial.mapRingHom ψ)
  have e1 : (f.map (C : A →+* A[X])).map (Polynomial.mapRingHom ψ) =
      (f.map ψ).map (C : B →+* B[X]) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext a
    simp
  have e2 : (X + C X : A[X][X]).map (Polynomial.mapRingHom ψ) = X + C X := by simp
  rw [Polynomial.map_comp, e1, e2] at h
  exact h.symm

theorem from_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (n : ℕ)
    (e : Fin (n + 1) → A) :
    (OMA.S_mo_365680.fromElementary e).map ψ =
      OMA.S_mo_365680.fromElementary (fun j => ψ (e j)) := by
  simp [OMA.S_mo_365680.fromElementary, Polynomial.map_sum]

theorem from_esymm (n : ℕ) :
    OMA.S_mo_365680.fromElementary
      (fun j : Fin (n + 1) => MvPolynomial.esymm (Fin n) ℤ (j : ℕ)) =
      ∏ i : Fin n, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) := by
  have h := Multiset.prod_X_sub_X_eq_sum_esymm
    (Finset.univ.val.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ))
  rw [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
    ← MvPolynomial.esymm_eq_multiset_esymm] at h
  have h' : ∏ i : Fin n, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) = _ := h
  rw [h', ← Fin.sum_univ_eq_sum_range
    (fun j => (-1 : (MvPolynomial (Fin n) ℤ)[X]) ^ j *
      (C (MvPolynomial.esymm (Fin n) ℤ j) * X ^ (n - j))) (n + 1)]
  rfl

theorem aux (n : ℕ) (k : ℕ) (hk : k ≤ Fintype.card (OMA.S_mo_365680.LowerPair n)) :
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1))
      (OMA.S_mo_365680.expression n k) =
    MvPolynomial.aeval
      (fun p : OMA.S_mo_365680.LowerPair n => (MvPolynomial.X p.val.1 - MvPolynomial.X p.val.2) ^ 2)
      (MvPolynomial.esymm (OMA.S_mo_365680.LowerPair n) ℤ k) := by
  set ψ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℤ :=
    (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1)) :
      MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ).toRingHom with hψ
  have hfe : (fun j : Fin (n + 1) => ψ (Fin.cases 1 MvPolynomial.X j)) =
      (fun j : Fin (n + 1) => MvPolynomial.esymm (Fin n) ℤ (j : ℕ)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [hψ]
    · simp [hψ]
  have key : ∀ d, ψ ((OMA.S_mo_365680.shiftedResultant n (OMA.S_mo_365680.fromElementary (n := n)
      (fun j => Fin.cases 1 MvPolynomial.X j))).coeff d) =
      (X ^ n * ∏ p : OMA.S_mo_365680.LowerPair n,
        (X ^ 2 - C ((MvPolynomial.X p.val.1 - MvPolynomial.X p.val.2 : MvPolynomial (Fin n) ℤ) ^ 2))).coeff d := by
    intro d
    rw [← Polynomial.coeff_map, shifted_map, from_map, hfe, from_esymm, shifted_prod, prod_split]
    congr 2
    · simp
    · apply Finset.prod_congr rfl
      intro p _
      simp only [map_sub, map_pow]
      ring
  show ψ ((-1) ^ k * (OMA.S_mo_365680.shiftedResultant n (OMA.S_mo_365680.fromElementary (n := n)
      (fun j => Fin.cases 1 MvPolynomial.X j))).coeff
        (n + 2 * (Fintype.card (OMA.S_mo_365680.LowerPair n) - k))) = _
  rw [map_mul, key, sq_prod, coeff_extract _ _ _ hk, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
  simp

end OMA.W236

theorem OMA.solution : type_of% @OMA.S_mo_365680.main := fun n _ k hk => OMA.W236.aux n k hk
