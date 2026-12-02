import OMAStatements.S_mo_362363
import Mathlib

namespace OMA.P_mo_362363

open OMA.S_mo_362363

private lemma agreements_mul_inv {m : ℕ} (p q : Equiv.Perm (Fin m)) :
    agreements p q = agreements (p * q⁻¹) 1 := by
  unfold agreements
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨i, hi⟩ => ⟨q i, by simp [Equiv.Perm.mul_apply, hi]⟩
      invFun := fun ⟨j, hj⟩ => ⟨q⁻¹ j, by
        have h : p (q⁻¹ j) = j := by simpa [Equiv.Perm.mul_apply] using hj
        simpa using h⟩
      left_inv := fun ⟨i, _⟩ => by ext; simp
      right_inv := fun ⟨j, _⟩ => by ext; simp }

private lemma agreements_conj {m : ℕ} (p q : Equiv.Perm (Fin m)) :
    agreements (p * q * p⁻¹) 1 = agreements q 1 := by
  unfold agreements
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨i, hi⟩ => ⟨p⁻¹ i, by
        have h : p (q (p⁻¹ i)) = i := by simpa [Equiv.Perm.mul_apply] using hi
        calc q (p⁻¹ i) = p⁻¹ (p (q (p⁻¹ i))) := by simp
          _ = p⁻¹ i := by rw [h]⟩
      invFun := fun ⟨j, hj⟩ => ⟨p j, by
        have h : q j = j := by simpa using hj
        simp [Equiv.Perm.mul_apply, h]⟩
      left_inv := fun ⟨i, _⟩ => by ext; simp
      right_inv := fun ⟨j, _⟩ => by ext; simp }

private lemma central_matrix_eq_smul {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : ∀ N, M * N = N * M) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  set i0 : Fin n := ⟨0, hn⟩
  refine ⟨M i0 i0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have h := congrFun (congrFun (hM (Matrix.single i i0 (1 : ℂ))) i) i0
    simp [Matrix.mul_apply, Matrix.single] at h
    simp [Matrix.one_apply, h]
  · have h := congrFun (congrFun (hM (Matrix.single j j (1 : ℂ))) i) j
    simp [Matrix.mul_apply, Matrix.single, Ne.symm hij] at h
    simp [Matrix.one_apply, hij, h]

private lemma weight_conj {G : Type*} [Group G] {m : ℕ}
    (ρ : G →* Equiv.Perm (Fin m)) (x y : G) :
    let w : G → ℂ := fun g =>
      (algebraMap ℚ ℂ) ((agreements (ρ g) 1 : ℚ) / (2 * (m : ℚ) - (agreements (ρ g) 1 : ℚ)))
    w (x * y * x⁻¹) = w y := by
  intro w
  dsimp [w]
  rw [map_mul, map_mul, map_inv, agreements_conj]

end OMA.P_mo_362363

theorem OMA.solution : type_of% @OMA.S_mo_362363.main := by
  intro G _ _ _ m ρ _ _
  set bG : Module.Basis G ℂ (MonoidAlgebra ℂ G) := MonoidAlgebra.basis G ℂ
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ G) := Module.Finite.of_basis bG
  obtain ⟨r, d, hd_nz, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  have hd_pos : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (hd_nz i).out
  refine ⟨r, d, hd_pos, ⟨e⟩, ?_⟩
  set w : G → ℂ := fun g =>
    (algebraMap ℚ ℂ) ((OMA.S_mo_362363.agreements (ρ g) 1 : ℚ) /
      (2 * (m : ℚ) - (OMA.S_mo_362363.agreements (ρ g) 1 : ℚ)))
  have hw_conj : ∀ x y : G, w (x * y * x⁻¹) = w y :=
    OMA.P_mo_362363.weight_conj ρ
  set z : MonoidAlgebra ℂ G := ∑ k : G, MonoidAlgebra.single k (w k)
  have hz_center : ∀ y : MonoidAlgebra ℂ G, z * y = y * z := by
    intro y
    have hsingle : ∀ g : G, z * MonoidAlgebra.single g (1 : ℂ) =
        MonoidAlgebra.single g (1 : ℂ) * z := by
      intro g
      dsimp [z]
      rw [Finset.sum_mul, Finset.mul_sum]
      simp only [MonoidAlgebra.single_mul_single, mul_one, one_mul]
      refine Fintype.sum_equiv (Equiv.mulRight g |>.trans (Equiv.mulLeft g⁻¹)) _ _ fun k => ?_
      have h1 : g * (g⁻¹ * (k * g)) = k * g := by group
      have h2 : w (g⁻¹ * (k * g)) = w k := by
        have h3 := hw_conj g⁻¹ k
        simpa [mul_assoc] using h3
      change MonoidAlgebra.single (k * g) (w k) =
        MonoidAlgebra.single (g * (g⁻¹ * (k * g))) (w (g⁻¹ * (k * g)))
      rw [h1, h2]
    have hy : y = ∑ g : G, bG.repr y g • MonoidAlgebra.single g (1 : ℂ) := by
      simpa [bG] using (bG.sum_repr y).symm
    rw [hy, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hsingle g]
  have hscalar : ∀ i : Fin r, ∃ c : ℂ, (e z) i = c • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    intro i
    refine OMA.P_mo_362363.central_matrix_eq_smul (hd_pos i) ((e z) i) fun N => ?_
    set B : Π j : Fin r, Matrix (Fin (d j)) (Fin (d j)) ℂ :=
      fun j => if h : j = i then h ▸ N else 0
    have hcomm := congrArg e (hz_center (e.symm B))
    simp only [map_mul, AlgEquiv.apply_symm_apply] at hcomm
    have hi := congrFun hcomm i
    simpa [B] using hi
  choose a ha using hscalar
  refine ⟨a, ?_⟩
  set φ : Module.End ℂ (MonoidAlgebra ℂ G) := LinearMap.mulLeft ℂ z
  have hmat : (OMA.S_mo_362363.jaccardMatrix ρ).map (algebraMap ℚ ℂ) =
      LinearMap.toMatrix bG bG φ := by
    ext g h
    simp only [Matrix.map_apply, OMA.S_mo_362363.jaccardMatrix, LinearMap.toMatrix_apply,
      φ, LinearMap.mulLeft_apply, bG, MonoidAlgebra.basis_apply]
    dsimp [z]
    rw [Finset.sum_mul]
    simp only [MonoidAlgebra.single_mul_single, mul_one, map_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply]
    have hcoeff : ∀ k : G, (MonoidAlgebra.basis G ℂ).repr
        (MonoidAlgebra.single (k * h) (w k)) g = if k * h = g then w k else 0 := by
      intro k
      change (Finsupp.single (k * h) (w k)) g = _
      simp [Finsupp.single_apply]
    simp_rw [hcoeff]
    have hsum : ∑ k : G, (if k * h = g then w k else 0) = w (g * h⁻¹) := by
      rw [Finset.sum_eq_single (g * h⁻¹)]
      · simp
      · intro k _ hk
        have hne : k * h ≠ g := fun heq => hk (by rw [← heq, mul_inv_cancel_right])
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    dsimp [w]
    rw [map_mul, map_inv, ← OMA.P_mo_362363.agreements_mul_inv]
  have hchar1 : (OMA.S_mo_362363.jaccardMatrix ρ).charpoly.map (algebraMap ℚ ℂ) = φ.charpoly := by
    rw [← Matrix.charpoly_map, hmat, LinearMap.charpoly_toMatrix]
  set ψ : Module.End ℂ (Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
    e.toLinearEquiv.conj φ
  have hψ_apply : ∀ M : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) ℂ,
      ∀ i : Fin r, (ψ M) i = a i • M i := by
    intro M i
    have h1 : ψ M = e z * M := by
      change e (z * e.symm M) = e z * M
      rw [map_mul, AlgEquiv.apply_symm_apply]
    rw [h1, Pi.mul_apply, ha i, Matrix.smul_mul, Matrix.one_mul]
  set bP : Module.Basis (Σ i : Fin r, Fin (d i) × Fin (d i)) ℂ
      (Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
    Pi.basis fun i => Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i))
  have hmat_ψ : LinearMap.toMatrix bP bP ψ =
      Matrix.diagonal (fun s : Σ i : Fin r, Fin (d i) × Fin (d i) => a s.1) := by
    ext s t
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hψ_bt : ψ (bP t) = a t.1 • bP t := by
      ext i p q
      rw [hψ_apply]
      by_cases hi : i = t.1
      · subst hi
        simp [bP, Pi.basis_apply, Matrix.smul_apply]
      · simp [bP, Pi.basis_apply, hi]
    rw [hψ_bt, map_smul, Finsupp.smul_apply, bP.repr_self, Finsupp.single_apply, smul_eq_mul]
    by_cases hst : s = t
    · subst hst; simp
    · have hts : t ≠ s := Ne.symm hst
      simp [hst, hts]
  rw [hchar1, ← e.toLinearEquiv.charpoly_conj φ, ← LinearMap.charpoly_toMatrix ψ bP,
    hmat_ψ, Matrix.charpoly_diagonal]
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Finset.prod_const, Fintype.card_prod, Fintype.card_fin, sq]
