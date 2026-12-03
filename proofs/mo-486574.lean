import OMAStatements.S_mo_486574
import Mathlib

namespace OMA.W272

open MvPolynomial OMA.S_mo_486574

universe u

theorem aff_fwd {k : Type u} [Field k] {n : ℕ} (A : (Matrix (Fin n) (Fin n) k)ˣ)
    (h : (affineDiagonal k n).map (affineLift A) ≤ affineDiagonal k n) : Monomial A := by
  classical
  have key : ∀ i j l : Fin n, j ≠ l →
      (↑A⁻¹ : Matrix (Fin n) (Fin n) k) j i * (↑A : Matrix (Fin n) (Fin n) k) i l = 0 := by
    intro i j l hjl
    let p1 : Fin n ⊕ Fin n → k :=
      Sum.elim (fun a => if a = j then 1 else 0) (fun a => if a = l then 1 else 0)
    let p0 : Fin n ⊕ Fin n → k := fun _ => 0
    have hle : affineDiagonal k n ≤
        AlgHom.equalizer (aeval p1 : AffineCotangent k n →ₐ[k] k) (aeval p0) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, rfl⟩
      show aeval p1 _ = aeval p0 _
      simp only [map_mul, aeval_X, p1, p0, Sum.elim_inl, Sum.elim_inr, mul_zero]
      by_cases h1 : a = j
      · have : a ≠ l := fun h2 => hjl (h1.symm.trans h2)
        simp [this]
      · simp [h1]
    have hm : affineLift A (X (Sum.inl i) * X (Sum.inr i)) ∈ affineDiagonal k n :=
      h ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩
    have h2 := hle hm
    change aeval p1 _ = aeval p0 _ at h2
    simpa [affineLift, p1, p0] using h2
  intro i
  have hone : ∑ l, (↑A : Matrix (Fin n) (Fin n) k) i l * (↑A⁻¹ : Matrix (Fin n) (Fin n) k) l i
      = 1 := by
    have hmul : (↑A : Matrix (Fin n) (Fin n) k) * (↑A⁻¹ : Matrix (Fin n) (Fin n) k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have := congrFun (congrFun hmul i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    exact this
  obtain ⟨l0, hl0⟩ : ∃ l0, (↑A : Matrix (Fin n) (Fin n) k) i l0 ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at hone
  have hz : ∀ j, j ≠ l0 → (↑A⁻¹ : Matrix (Fin n) (Fin n) k) j i = 0 := fun j hj => by
    exact (mul_eq_zero.mp (key i j l0 hj)).resolve_right hl0
  have h1 : (↑A : Matrix (Fin n) (Fin n) k) i l0 * (↑A⁻¹ : Matrix (Fin n) (Fin n) k) l0 i = 1 := by
    rw [← hone]; symm
    exact Finset.sum_eq_single l0 (fun j _ hj => by rw [hz j hj, mul_zero]) (by simp)
  have hinv : (↑A⁻¹ : Matrix (Fin n) (Fin n) k) l0 i ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  exact ⟨l0, hl0, fun l hl => (mul_eq_zero.mp (key i l0 l (Ne.symm hl))).resolve_left hinv⟩

theorem aff_bwd {k : Type u} [Field k] {n : ℕ} (A : (Matrix (Fin n) (Fin n) k)ˣ)
    (hA : Monomial A) : (affineDiagonal k n).map (affineLift A) ≤ affineDiagonal k n := by
  classical
  choose σ hσ1 hσ2 using hA
  have hrow : ∀ i i', (↑A : Matrix (Fin n) (Fin n) k) i (σ i) *
      (↑A⁻¹ : Matrix (Fin n) (Fin n) k) (σ i) i' = if i = i' then 1 else 0 := by
    intro i i'
    have hmul : (↑A : Matrix (Fin n) (Fin n) k) * (↑A⁻¹ : Matrix (Fin n) (Fin n) k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have := congrFun (congrFun hmul i) i'
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)
      (fun l _ hl => by rw [hσ2 i l hl, zero_mul]) (by simp), Matrix.one_apply] at this
    exact this
  have hinj : Function.Injective σ := by
    intro i i' he
    by_contra hne
    have h1 := hrow i i'
    rw [if_neg hne] at h1
    have h2 := hrow i' i'
    rw [if_pos rfl, ← he] at h2
    have h3 : (↑A⁻¹ : Matrix (Fin n) (Fin n) k) (σ i) i' = 0 :=
      (mul_eq_zero.mp h1).resolve_left (hσ1 i)
    rw [h3, mul_zero] at h2
    exact zero_ne_one h2
  have hsurj := Finite.surjective_of_injective hinj
  have hcol : ∀ i j, j ≠ σ i → (↑A⁻¹ : Matrix (Fin n) (Fin n) k) j i = 0 := by
    intro i j hj
    obtain ⟨i', rfl⟩ := hsurj j
    have hne : i' ≠ i := fun h => hj (by rw [h])
    have h1 := hrow i' i
    rw [if_neg hne] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hσ1 i')
  rw [Subalgebra.map_le]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  show affineLift A (X (Sum.inl i) * X (Sum.inr i)) ∈ affineDiagonal k n
  have e1 : affineLift A (X (Sum.inl i)) =
      C ((↑A⁻¹ : Matrix (Fin n) (Fin n) k) (σ i) i) * X (Sum.inl (σ i)) := by
    simp only [affineLift, aeval_X, Sum.elim_inl]
    exact Finset.sum_eq_single (σ i)
      (fun j _ hj => by rw [hcol i j hj, map_zero, zero_mul]) (by simp)
  have e2 : affineLift A (X (Sum.inr i)) =
      C ((↑A : Matrix (Fin n) (Fin n) k) i (σ i)) * X (Sum.inr (σ i)) := by
    simp only [affineLift, aeval_X, Sum.elim_inr]
    exact Finset.sum_eq_single (σ i)
      (fun j _ hj => by rw [hσ2 i j hj, map_zero, zero_mul]) (by simp)
  have e3 : affineLift A (X (Sum.inl i) * X (Sum.inr i)) =
      algebraMap k (AffineCotangent k n) ((↑A⁻¹ : Matrix (Fin n) (Fin n) k) (σ i) i *
        (↑A : Matrix (Fin n) (Fin n) k) i (σ i)) *
        (X (Sum.inl (σ i)) * X (Sum.inr (σ i))) := by
    rw [map_mul, e1, e2, MvPolynomial.algebraMap_eq, C_mul]; ring
  rw [e3]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨σ i, rfl⟩)

theorem torus {k : Type u} [Field k] {n : ℕ} (E : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (c : Multiplicative (Fin n → ℤ) →* kˣ) :
    (torusDiagonal k n).map (torusLift E c) ≤ torusDiagonal k n := by
  rw [Subalgebra.map_le]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  show torusLift E c (X i) ∈ torusDiagonal k n
  simp only [torusLift, aevalTower_X]
  refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Algebra.subset_adjoin ⟨j, rfl⟩)
  exact intCast_mem _ _

theorem aux486 : ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (n : ℕ),
    (∀ (G : Subgroup (Matrix (Fin n) (Fin n) k)ˣ), Finite G →
      ((∀ A ∈ G, (affineDiagonal k n).map (affineLift A) ≤ affineDiagonal k n) ↔
        ∀ A ∈ G, Monomial A)) ∧
    (∀ (G : Subgroup (TorusCotangent k n ≃ₐ[k] TorusCotangent k n)), Finite G →
      (∀ g ∈ G, ∃ (E : (Matrix (Fin n) (Fin n) ℤ)ˣ)
        (c : Multiplicative (Fin n → ℤ) →* kˣ), g.toAlgHom = torusLift E c) →
      ∀ g ∈ G, (torusDiagonal k n).map g.toAlgHom ≤ torusDiagonal k n) := by
  intro k _ _ _ n
  refine ⟨fun G _ => ⟨fun h A hA => aff_fwd A (h A hA), fun h A hA => aff_bwd A (h A hA)⟩, ?_⟩
  intro G _ hG g hg
  obtain ⟨E, c, he⟩ := hG g hg
  rw [he]
  exact torus E c

end OMA.W272

theorem OMA.solution : type_of% @OMA.S_mo_486574.main := OMA.W272.aux486
