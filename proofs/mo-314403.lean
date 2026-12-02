import OMAStatements.S_mo_314403
import Mathlib

namespace OMA.S_mo_314403

private lemma cpow_half_sq (r : ℝ) : (((r : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (r : ℂ) := by
  by_cases hr : r = 0
  · subst hr
    simp
  · have hz : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    rw [Complex.cpow_def_of_ne_zero hz, sq, ← Complex.exp_add]
    have hadd : Complex.log (r : ℂ) * (1 / 2 : ℂ) + Complex.log (r : ℂ) * (1 / 2 : ℂ) =
        Complex.log (r : ℂ) := by ring
    rw [hadd, Complex.exp_log hz]

private noncomputable def B (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) - c ^ 2 * u (Fin.last n) * v (Fin.last n)

private lemma Q_sub_eq (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    Q n c (u - v) = Q n c u - 2 * B n c u v + Q n c v := by
  unfold Q B
  simp only [Pi.sub_apply]
  have hsum : ∑ i : Fin n, (u (Fin.castSucc i) - v (Fin.castSucc i)) ^ 2 =
      (∑ i : Fin n, u (Fin.castSucc i) ^ 2) -
      2 * (∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i)) +
      (∑ i : Fin n, v (Fin.castSucc i) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  ring

private lemma B_add_left (n : ℕ) (c : ℝ) (u v w : Fin (n + 1) → ℝ) :
    B n c (u + v) w = B n c u w + B n c v w := by
  unfold B
  simp only [Pi.add_apply]
  have hsum : ∑ i : Fin n, (u (Fin.castSucc i) + v (Fin.castSucc i)) * w (Fin.castSucc i) =
      (∑ i : Fin n, u (Fin.castSucc i) * w (Fin.castSucc i)) +
      (∑ i : Fin n, v (Fin.castSucc i) * w (Fin.castSucc i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  ring

private lemma B_smul_left (n : ℕ) (c : ℝ) (r : ℝ) (u w : Fin (n + 1) → ℝ) :
    B n c (r • u) w = r * B n c u w := by
  unfold B
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, r * u (Fin.castSucc i) * w (Fin.castSucc i) =
      r * ∑ i : Fin n, u (Fin.castSucc i) * w (Fin.castSucc i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  ring

private lemma B_symm (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    B n c u v = B n c v u := by
  unfold B
  have hsum : ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) =
      ∑ i : Fin n, v (Fin.castSucc i) * u (Fin.castSucc i) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum]
  ring

private lemma B_add_right (n : ℕ) (c : ℝ) (u v w : Fin (n + 1) → ℝ) :
    B n c u (v + w) = B n c u v + B n c u w := by
  rw [B_symm, B_add_left, B_symm n c v u, B_symm n c w u]

private lemma B_smul_right (n : ℕ) (c : ℝ) (r : ℝ) (u w : Fin (n + 1) → ℝ) :
    B n c u (r • w) = r * B n c u w := by
  rw [B_symm, B_smul_left, B_symm]

private lemma B_zero_left (n : ℕ) (c : ℝ) (v : Fin (n + 1) → ℝ) : B n c 0 v = 0 := by
  simp [B]

private lemma B_sum_left {ι : Type*} (s : Finset ι) (n : ℕ) (c : ℝ)
    (f : ι → Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℝ) :
    B n c (∑ i ∈ s, f i) w = ∑ i ∈ s, B n c (f i) w := by
  classical
  induction s using Finset.induction with
  | empty => simp [B_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, B_add_left, ih]

private lemma B_sum_right {ι : Type*} (s : Finset ι) (n : ℕ) (c : ℝ)
    (u : Fin (n + 1) → ℝ) (f : ι → Fin (n + 1) → ℝ) :
    B n c u (∑ i ∈ s, f i) = ∑ i ∈ s, B n c u (f i) := by
  rw [B_symm, B_sum_left]
  refine Finset.sum_congr rfl fun i _ => B_symm n c _ u

private def stdBasis (n : ℕ) (k : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  fun j => if j = k then 1 else 0

private lemma B_nondeg {n : ℕ} {c : ℝ} (hc : 0 < c) {u : Fin (n + 1) → ℝ}
    (hu : ∀ w, B n c u w = 0) : u = 0 := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · have h := hu (stdBasis n (Fin.last n))
    unfold B stdBasis at h
    have hsum : ∑ i : Fin n, u (Fin.castSucc i) * (if Fin.castSucc i = Fin.last n then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Fin.castSucc_ne_last]
    rw [hsum] at h
    simp only [↓reduceIte, zero_sub, mul_one] at h
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have : c ^ 2 * u (Fin.last n) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hc2
  · intro i
    have h := hu (stdBasis n (Fin.castSucc i))
    unfold B stdBasis at h
    have hlast : (if Fin.last n = Fin.castSucc i then (1 : ℝ) else 0) = 0 := by
      simp [(Fin.castSucc_ne_last i).symm]
    rw [hlast, mul_zero, sub_zero] at h
    have hsum : ∑ j : Fin n, u (Fin.castSucc j) * (if Fin.castSucc j = Fin.castSucc i then (1 : ℝ) else 0) =
        u (Fin.castSucc i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : Fin.castSucc j ≠ Fin.castSucc i := fun heq => hji (Fin.castSucc_injective n heq)
        simp [hne]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum] at h
    exact h

private lemma B_std_basis (n : ℕ) (c : ℝ) (j k : Fin (n + 1)) :
    B n c (stdBasis n j) (stdBasis n k) =
      if j = k then (if j = Fin.last n then -c ^ 2 else 1) else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    refine Fin.lastCases ?_ ?_ j
    · simp only [↓reduceIte, B, stdBasis]
      have hsum : ∑ i : Fin n, (if Fin.castSucc i = Fin.last n then (1 : ℝ) else 0) *
          (if Fin.castSucc i = Fin.last n then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [Fin.castSucc_ne_last]
      rw [hsum]
      simp
    · intro i
      simp only [Fin.castSucc_ne_last, ↓reduceIte, B, stdBasis]
      have hlast : (if Fin.last n = Fin.castSucc i then (1 : ℝ) else 0) = 0 := by
        simp [(Fin.castSucc_ne_last i).symm]
      rw [hlast, mul_zero, sub_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hmi
        have hne : Fin.castSucc m ≠ Fin.castSucc i := fun heq => hmi (Fin.castSucc_injective n heq)
        simp [hne]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp only [hjk, ↓reduceIte, B, stdBasis]
    have hsum : ∑ i : Fin n, (if Fin.castSucc i = j then (1 : ℝ) else 0) *
        (if Fin.castSucc i = k then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hji : Fin.castSucc i = j
      · have hki : Fin.castSucc i ≠ k := by rwa [hji]
        simp [hki]
      · simp [hji]
    have hlast : (if Fin.last n = j then (1 : ℝ) else 0) * (if Fin.last n = k then (1 : ℝ) else 0) = 0 := by
      by_cases hj : Fin.last n = j
      · have hk : Fin.last n ≠ k := by rwa [hj]
        simp [hk]
      · simp [hj]
    rw [hsum, mul_assoc, hlast, mul_zero, sub_zero]

private theorem main_proof :
    ∀ (n : ℕ) (c : ℝ), 0 < c →
      ∀ φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
        (∀ x y, I n c (φ x) (φ y) = I n c x y) →
        ∃ (a : Fin (n + 1) → ℝ) (ψ : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)),
          (∀ x, φ x = ψ x + a) ∧
          (∀ v, Q n c (ψ v) = Q n c v) ∧
          (∀ (a' : Fin (n + 1) → ℝ) (ψ' : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)),
            (∀ x, φ x = ψ' x + a') → a' = a ∧ ψ' = ψ) := by
  intro n c hc φ hI
  have hQ_diff : ∀ x y, Q n c (φ x - φ y) = Q n c (x - y) := by
    intro x y
    have hsq := congrArg (fun z : ℂ => z ^ 2) (hI x y)
    dsimp only [I] at hsq
    rw [cpow_half_sq, cpow_half_sq] at hsq
    exact Complex.ofReal_inj.1 hsq
  let a : Fin (n + 1) → ℝ := φ 0
  let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => φ x - a
  have hf0 : f 0 = 0 := sub_self (φ 0)
  have hfQ_diff : ∀ x y, Q n c (f x - f y) = Q n c (x - y) := by
    intro x y
    have : f x - f y = φ x - φ y := by dsimp only [f]; abel
    rw [this, hQ_diff]
  have hfQ : ∀ x, Q n c (f x) = Q n c x := by
    intro x
    have := hfQ_diff x 0
    simpa [hf0] using this
  have hfB : ∀ x y, B n c (f x) (f y) = B n c x y := by
    intro x y
    have h1 := hfQ_diff x y
    rw [Q_sub_eq n c (f x) (f y), Q_sub_eq n c x y, hfQ x, hfQ y] at h1
    linarith
  let e : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun k => stdBasis n k
  let v : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun k => f (e k)
  have hv_linind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h0 : B n c (∑ j : Fin (n + 1), g j • v j) (v k) = 0 := by
      rw [hg, B_zero_left]
    rw [B_sum_left] at h0
    have hterm : ∀ j : Fin (n + 1), B n c (g j • v j) (v k) =
        if j = k then g k * (if k = Fin.last n then -c ^ 2 else 1) else 0 := by
      intro j
      rw [B_smul_left, hfB (e j) (e k), B_std_basis]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    simp_rw [hterm] at h0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    split_ifs at h0 with hk
    · have hc2 : -c ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hc.ne')
      exact (mul_eq_zero.1 h0).resolve_right hc2
    · linarith
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv_linind, Fintype.card_fin, Module.finrank_fin_fun]
  have hB_eq_of_basis : ∀ u1 u2 : Fin (n + 1) → ℝ,
      (∀ k : Fin (n + 1), B n c u1 (v k) = B n c u2 (v k)) → u1 = u2 := by
    intro u1 u2 hEq
    have hdiff : ∀ k : Fin (n + 1), B n c (u1 - u2) (v k) = 0 := by
      intro k
      have h1 : u1 = (u1 - u2) + u2 := by abel
      have h2 := hEq k
      nth_rw 1 [h1] at h2
      rw [B_add_left] at h2
      linarith
    have hall : ∀ w : Fin (n + 1) → ℝ, B n c (u1 - u2) w = 0 := by
      intro w
      have hw : w ∈ Submodule.span ℝ (Set.range v) := by rw [hv_span]; trivial
      refine Submodule.span_induction (p := fun w _ => B n c (u1 - u2) w = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, rfl⟩
        exact hdiff k
      · rw [B_symm, B_zero_left]
      · intro x y _ _ hx hy
        rw [B_add_right, hx, hy, add_zero]
      · intro r x _ hx
        rw [B_smul_right, hx, mul_zero]
    exact sub_eq_zero.1 (B_nondeg hc hall)
  have hf_add : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    refine hB_eq_of_basis _ _ fun k => ?_
    rw [B_add_left, hfB, hfB, hfB, B_add_left]
  have hf_smul : ∀ (r : ℝ) x, f (r • x) = r • f x := by
    intro r x
    refine hB_eq_of_basis _ _ fun k => ?_
    rw [B_smul_left, hfB, hfB, B_smul_left]
  let ψ : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul }
  refine ⟨a, ψ, ?_, hfQ, ?_⟩
  · intro x
    change φ x = (φ x - a) + a
    abel
  · intro a' ψ' hEq
    have ha' : a' = a := by
      have h0 := hEq 0
      simp only [map_zero, zero_add] at h0
      exact h0.symm
    refine ⟨ha', LinearMap.ext fun x => ?_⟩
    have hx := hEq x
    rw [ha'] at hx
    change ψ' x = f x
    dsimp only [f]
    rw [hx]
    abel

end OMA.S_mo_314403

theorem OMA.solution : type_of% @OMA.S_mo_314403.main := OMA.S_mo_314403.main_proof
