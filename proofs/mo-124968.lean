import OMAStatements.S_mo_124968

open OMA.S_mo_124968
open scoped BigOperators

namespace OMA.MO124968Proof

abbrev Dual (n d : ℕ) := Poly n d →ₗ[ℚ] ℚ

lemma mem_of_coeff {n d : ℕ} (q : Poly n d) (hq : ∀ i, 0 ≤ q i) :
    q ∈ nonnegative n d := by
  classical
  intro x
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hq i)
    (Finset.prod_nonneg fun j _ => pow_nonneg (Nat.cast_nonneg (x j)) _)

lemma closed_under_combine {n d : ℕ} (p r : Poly n d) (hp : p ∈ nonnegative n d)
    (hr : r ∈ nonnegative n d) (t : ℚ) (ht : 0 ≤ t) :
    t • p + r ∈ nonnegative n d := by
  classical
  intro x
  have hpx := hp x
  have hrx := hr x
  change 0 ≤ ∑ i : Exponent n d, (t * p i + r i) *
    (∏ j : Fin n, (x j : ℚ) ^ (i.val j).val)
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  exact add_nonneg (mul_nonneg ht hpx) hrx

lemma cone {n d : ℕ} (p : Poly n d) (hp : p ∈ nonnegative n d)
    (m : Exponent n d) (hm : p m ≠ 0) :
    ∃ Φ : Set (Dual n d), Φ.Finite ∧ (interior (nef n d Φ)).Nonempty ∧
      p ∈ nef n d Φ ∧ nef n d Φ ⊆ nonnegative n d := by
  classical
  let I := {i : Exponent n d // i ≠ m}
  let t : Dual n d := (p m)⁻¹ • LinearMap.proj m
  let r (i : Exponent n d) : Dual n d := LinearMap.proj i - p i • t
  have ht (q : Poly n d) : t q = (p m)⁻¹ * q m := rfl
  have hr (i : Exponent n d) (q : Poly n d) : r i q = q i - p i * t q := rfl
  have htp : t p = 1 := by rw [ht, inv_mul_cancel₀ hm]
  have hrp (i : Exponent n d) : r i p = 0 := by rw [hr, htp, mul_one, sub_self]
  let Φ : Set (Dual n d) := insert t (Set.range (fun i : I => r i.val))
  have hf : Φ.Finite := (Set.finite_range _).insert _
  have hnef (q : Poly n d) : q ∈ nef n d Φ ↔ 0 ≤ t q ∧ ∀ i : I, 0 ≤ r i.val q := by
    simp [nef, Φ, or_imp, forall_and]
  have hct : Continuous t := by
    change Continuous (fun q => t q)
    simp_rw [ht]
    exact continuous_const.mul (continuous_apply m)
  have hcr (i : Exponent n d) : Continuous (r i) := by
    change Continuous (fun q => r i q)
    simp_rw [hr]
    exact (continuous_apply i).sub (continuous_const.mul hct)
  let U : Set (Poly n d) := {q | 0 < t q} ∩ ⋂ i : I, {q | 0 < r i.val q}
  have ho : IsOpen U := (isOpen_lt continuous_const hct).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hcr i.val))
  have hsub : U ⊆ nef n d Φ := by
    intro q hq
    exact (hnef q).mpr ⟨hq.1.le, fun i => ((Set.mem_iInter.mp hq.2 i) : 0 < r i.val q).le⟩
  let w : Poly n d := fun i => p i + if i = m then 0 else 1
  have hwt : t w = 1 := by rw [ht, show w m = p m by simp [w], inv_mul_cancel₀ hm]
  have hwr (i : I) : r i.val w = 1 := by rw [hr, hwt]; simp [w, i.property]
  have hw : w ∈ U := ⟨by change 0 < t w; rw [hwt]; norm_num,
    Set.mem_iInter.mpr fun i => by change 0 < r i.val w; rw [hwr]; norm_num⟩
  refine ⟨Φ, hf, ⟨w, interior_maximal hsub ho hw⟩,
    (hnef p).mpr ⟨by simp [htp], fun i => by simp [hrp]⟩, ?_⟩
  intro q hq
  obtain ⟨hqt, hqr⟩ := (hnef q).mp hq
  let v : Poly n d := fun i => r i q
  have hv : v ∈ nonnegative n d := by
    apply mem_of_coeff
    intro i
    change 0 ≤ r i q
    by_cases hi : i = m
    · subst i
      rw [hr, ht, ← mul_assoc, mul_inv_cancel₀ hm, one_mul, sub_self]
    · exact hqr ⟨i, hi⟩
  have hqeq : q = t q • p + v := by
    funext i
    change q i = t q * p i + r i q
    rw [hr]
    ring
  rw [hqeq]
  exact closed_under_combine p v hp hv (t q) hqt

end OMA.MO124968Proof

open OMA.MO124968Proof

theorem OMA.solution : type_of% @OMA.S_mo_124968.main := by
  classical
  intro n d p hp
  by_cases h : ∃ i, p i ≠ 0
  · obtain ⟨m, hm⟩ := h
    exact cone p hp m hm
  · have hz : p = 0 := by
      funext i
      by_contra hne
      exact h ⟨i, hne⟩
    let m : Exponent n d := ⟨fun _ => 0, by simp⟩
    let u : Poly n d := fun _ => 1
    have hu : u ∈ nonnegative n d := mem_of_coeff u fun _ => zero_le_one
    have hm : u m ≠ 0 := one_ne_zero
    obtain ⟨Φ, hf, hi, _, hs⟩ := cone u hu m hm
    refine ⟨Φ, hf, hi, ?_, hs⟩
    rw [hz]
    intro f _
    simp
