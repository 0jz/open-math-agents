import OMAStatements.S_mo_486574

open scoped BigOperators Matrix
open MvPolynomial OMA.S_mo_486574

namespace OMA

lemma diag_image {k R ι : Type*} [Field k] [CommRing R] [Algebra k R]
    (f : R →ₐ[k] R) (s : ι → R)
    (h : ∀ i, f (s i) ∈ Algebra.adjoin k (Set.range s)) :
    (Algebra.adjoin k (Set.range s)).map f ≤ Algebra.adjoin k (Set.range s) := by
  rw [Subalgebra.map_le]
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  exact h i

lemma affine_gen {k : Type*} [Field k] {n : ℕ} (i : Fin n) :
    X (Sum.inl i) * X (Sum.inr i) ∈ affineDiagonal k n :=
  Algebra.subset_adjoin ⟨i, rfl⟩

lemma affine_cross {k : Type*} [Field k] {n : ℕ} (u v : Fin n → k)
    (h : (∑ r, C (u r) * X (Sum.inl r)) * (∑ r, C (v r) * X (Sum.inr r)) ∈
      affineDiagonal k n) {j l : Fin n} (hne : j ≠ l) : u j * v l = 0 := by
  let f : AffineCotangent k n →ₐ[k] k :=
    aeval (Sum.elim (fun r => if r = j then 1 else 0) (fun r => if r = l then 1 else 0))
  let z : AffineCotangent k n →ₐ[k] k := aeval (fun _ => 0)
  have he : affineDiagonal k n ≤ f.equalizer z := by
    apply AlgHom.adjoin_le_equalizer
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = j
    · subst i
      simp [f, z, hne]
    · simp [f, z, hi]
  have heq : f _ = z _ := he h
  simpa [f, z, map_sum, mul_ite] using heq

lemma diag_matrix {k : Type*} [Field k] {n : ℕ} (A : (Matrix (Fin n) (Fin n) k)ˣ)
    (i l : Fin n) : ∑ j : Fin n, A.val i j * (A⁻¹).val j l = if i = l then 1 else 0 := by
  have h : A.val * (A⁻¹).val = (1 : Matrix (Fin n) (Fin n) k) := A.val_inv
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) l

lemma diag_single {k : Type*} [Field k] {n : ℕ} (A : (Matrix (Fin n) (Fin n) k)ˣ)
    (p : Fin n → Fin n) (hr : ∀ i j, j ≠ p i → A.val i j = 0) (i l : Fin n) :
    A.val i (p i) * (A⁻¹).val (p i) l = if i = l then 1 else 0 := by
  rw [← diag_matrix A i l]
  symm
  apply Finset.sum_eq_single (p i)
  · intro j _ hj
    simp [hr i j hj]
  · simp

lemma affine_prod_image {k : Type*} [Field k] {n : ℕ}
    (A : (Matrix (Fin n) (Fin n) k)ˣ) (i : Fin n) :
    affineLift A (X (Sum.inl i) * X (Sum.inr i)) =
      (∑ j, C ((A⁻¹).val j i) * X (Sum.inl j)) * (∑ j, C (A.val i j) * X (Sum.inr j)) := by
  simp only [map_mul, affineLift, aeval_X, Sum.elim_inl, Sum.elim_inr]

lemma affine_criterion {k : Type*} [Field k] {n : ℕ} (A : (Matrix (Fin n) (Fin n) k)ˣ) :
    (affineDiagonal k n).map (affineLift A) ≤ affineDiagonal k n ↔ Monomial A := by
  classical
  constructor
  · intro h i
    have hcol : ∃ j, (A⁻¹).val j i ≠ 0 := by
      by_contra! hz
      have hm := diag_matrix A i i
      simp [hz] at hm
    obtain ⟨j, hj⟩ := hcol
    have hv : affineLift A (X (Sum.inl i) * X (Sum.inr i)) ∈ affineDiagonal k n :=
      h (Subalgebra.mem_map.mpr ⟨_, affine_gen i, rfl⟩)
    rw [affine_prod_image] at hv
    have hr (l : Fin n) (hl : l ≠ j) : A.val i l = 0 :=
      (mul_eq_zero.mp (affine_cross _ _ hv (Ne.symm hl))).resolve_left hj
    refine ⟨j, ?_, hr⟩
    intro hz
    have hall (l : Fin n) : A.val i l = 0 := by
      by_cases hl : l = j
      · exact hl.symm ▸ hz
      · exact hr l hl
    have hm := diag_matrix A i i
    simp [hall] at hm
  · intro h
    choose p hp hr using h
    have hd (i : Fin n) : A.val i (p i) * (A⁻¹).val (p i) i = 1 := by
      simpa using diag_single A p hr i i
    have hinv (i : Fin n) : (A⁻¹).val (p i) i ≠ 0 := by
      intro hz
      have hm := hd i
      simp [hz] at hm
    have hinj : Function.Injective p := by
      intro i l hpl
      by_contra hne
      have hm := diag_single A p hr i l
      rw [if_neg hne, hpl] at hm
      exact (mul_ne_zero (hpl ▸ hp i) (hinv l)) hm
    have hb (i j : Fin n) (hne : j ≠ p i) : (A⁻¹).val j i = 0 := by
      obtain ⟨a, rfl⟩ := (Finite.surjective_of_injective hinj) j
      have hai : a ≠ i := fun e => hne (congrArg p e)
      have hm := diag_single A p hr a i
      rw [if_neg hai] at hm
      exact (mul_eq_zero.mp hm).resolve_left (hp a)
    unfold affineDiagonal
    apply diag_image
    intro i
    rw [affine_prod_image]
    have hx : (∑ j, C ((A⁻¹).val j i) * X (Sum.inl j) : AffineCotangent k n) =
        C ((A⁻¹).val (p i) i) * X (Sum.inl (p i)) := by
      apply Finset.sum_eq_single (p i)
      · intro j _ hj
        simp [hb i j hj]
      · simp
    have hy : (∑ j, C (A.val i j) * X (Sum.inr j) : AffineCotangent k n) =
        C (A.val i (p i)) * X (Sum.inr (p i)) := by
      apply Finset.sum_eq_single (p i)
      · intro j _ hj
        simp [hr i j hj]
      · simp
    rw [hx, hy, mul_mul_mul_comm, ← C_mul, mul_comm ((A⁻¹).val (p i) i), hd i, map_one, one_mul]
    exact affine_gen (p i)

lemma torus_preserve {k : Type*} [Field k] {n : ℕ} (E : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (c : Multiplicative (Fin n → ℤ) →* kˣ) :
    (torusDiagonal k n).map (torusLift E c) ≤ torusDiagonal k n := by
  unfold torusDiagonal
  apply diag_image
  intro i
  rw [torusLift, aevalTower_X]
  apply Subalgebra.sum_mem
  intro j _
  rw [← zsmul_eq_mul]
  have hj : (X j : TorusCotangent k n) ∈
      Algebra.adjoin k (Set.range (X : Fin n → TorusCotangent k n)) :=
    Algebra.subset_adjoin (Set.mem_range_self j)
  exact Subalgebra.zsmul_mem _ hj _

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_486574.main := by
  intro k _ _ _ n
  constructor
  · intro G _
    constructor
    · intro h A hA
      exact (OMA.affine_criterion A).mp (h A hA)
    · intro h A hA
      exact (OMA.affine_criterion A).mpr (h A hA)
  · intro G _ h g hg
    obtain ⟨E, c, hc⟩ := h g hg
    rw [hc]
    exact OMA.torus_preserve E c
