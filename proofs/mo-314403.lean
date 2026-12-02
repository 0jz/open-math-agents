import OMAStatements.S_mo_314403

open OMA.S_mo_314403

private noncomputable def minkB (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) - c ^ 2 * (u (Fin.last n) * v (Fin.last n))

private lemma cpow_half_sq (r : ℝ) : ((r : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (r : ℂ) := by
  by_cases hr : r = 0
  · simp [hr]
  · have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    rw [sq, ← Complex.cpow_add _ _ hz]
    norm_num

private lemma minkB_Q_sub (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    Q n c (u - v) = Q n c u - 2 * minkB n c u v + Q n c v := by
  unfold Q minkB
  simp only [Pi.sub_apply, sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

private lemma minkB_add_left (n : ℕ) (c : ℝ) (u₁ u₂ v : Fin (n + 1) → ℝ) :
    minkB n c (u₁ + u₂) v = minkB n c u₁ v + minkB n c u₂ v := by
  unfold minkB
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma minkB_smul_left (n : ℕ) (c : ℝ) (r : ℝ) (u v : Fin (n + 1) → ℝ) :
    minkB n c (r • u) v = r * minkB n c u v := by
  unfold minkB
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

private lemma minkB_add_right (n : ℕ) (c : ℝ) (u v₁ v₂ : Fin (n + 1) → ℝ) :
    minkB n c u (v₁ + v₂) = minkB n c u v₁ + minkB n c u v₂ := by
  unfold minkB
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma minkB_smul_right (n : ℕ) (c : ℝ) (r : ℝ) (u v : Fin (n + 1) → ℝ) :
    minkB n c u (r • v) = r * minkB n c u v := by
  unfold minkB
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
  ring

private lemma minkB_sum_left {ι : Type} (s : Finset ι) (n : ℕ) (c : ℝ)
    (u : ι → Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) :
    minkB n c (∑ i ∈ s, u i) v = ∑ i ∈ s, minkB n c (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [minkB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, minkB_add_left, ih]

private lemma minkB_basis (n : ℕ) (c : ℝ) (j k : Fin (n + 1)) :
    minkB n c (Pi.single j 1) (Pi.single k 1) =
      if j = k then (if j = Fin.last n then -c ^ 2 else 1) else 0 := by
  unfold minkB
  by_cases hj : j = Fin.last n <;> by_cases hk : k = Fin.last n
  · subst hj hk
    simp [Pi.single_apply, Fin.castSucc_ne_last]
  · subst hj
    obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
    simp [Pi.single_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last k').symm]
  · subst hk
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    simp [Pi.single_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last j').symm]
  · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
    by_cases hjk : j' = k'
    · subst hjk
      simp [Pi.single_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm,
        Fin.castSucc_inj]
    · simp [Pi.single_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm,
        Fin.castSucc_inj, hjk, Ne.symm hjk]

theorem OMA.solution : type_of% @OMA.S_mo_314403.main := by
  intro n c hc φ hI
  have hQ_diff : ∀ x y, Q n c (φ x - φ y) = Q n c (x - y) := by
    intro x y
    have h1 := congrArg (· ^ 2) (hI x y)
    dsimp [OMA.S_mo_314403.I] at h1
    rw [cpow_half_sq, cpow_half_sq] at h1
    exact Complex.ofReal_injective h1
  let a := φ 0
  let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => φ x - a
  have hf0 : f 0 = 0 := sub_self (φ 0)
  have hQ_f : ∀ x, Q n c (f x) = Q n c x := by
    intro x
    simpa [f, a] using hQ_diff x 0
  have hB_f : ∀ x y, minkB n c (f x) (f y) = minkB n c x y := by
    intro x y
    have hd : Q n c (f x - f y) = Q n c (x - y) := by
      have : f x - f y = φ x - φ y := by simp [f, sub_sub_sub_cancel_right]
      rw [this]
      exact hQ_diff x y
    rw [minkB_Q_sub n c (f x) (f y), minkB_Q_sub n c x y, hQ_f x, hQ_f y] at hd
    linarith
  let e : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun j => Pi.single j 1
  let S : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun u => ∑ j : Fin (n + 1), u j • f (e j)
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have h_orth : ∀ u : Fin (n + 1) → ℝ, (∀ k, minkB n c (S u) (f (e k)) = 0) → u = 0 := by
    intro u hu
    ext k
    have hk := hu k
    change minkB n c (∑ j : Fin (n + 1), u j • f (e j)) (f (e k)) = 0 at hk
    rw [minkB_sum_left] at hk
    have hterm : ∀ j, minkB n c (u j • f (e j)) (f (e k)) =
        u j * (if j = k then (if j = Fin.last n then -c ^ 2 else 1) else 0) := by
      intro j
      rw [minkB_smul_left, hB_f, minkB_basis]
    simp only [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    split_ifs at hk with hkn
    · have hne : -c ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hc.ne')
      exact mul_eq_zero.mp hk |>.resolve_right hne
    · simpa using hk
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    exact h_orth u fun k => by rw [hu]; simp [minkB]
  have hS_surj : Function.Surjective S :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hS_inj
  have h_nondeg : ∀ w, (∀ k, minkB n c w (f (e k)) = 0) → w = 0 := by
    intro w hw
    obtain ⟨u, rfl⟩ := hS_surj w
    rw [h_orth u hw, map_zero]
  have hf_add : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    rw [← sub_eq_zero]
    refine h_nondeg _ fun k => ?_
    have hsub : f (x + y) - (f x + f y) = f (x + y) + (-1 : ℝ) • f x + (-1 : ℝ) • f y := by
      simp only [neg_smul, one_smul]
      abel
    rw [hsub, minkB_add_left, minkB_add_left, minkB_smul_left, minkB_smul_left,
      hB_f, hB_f, hB_f, minkB_add_left]
    ring
  have hf_smul : ∀ (r : ℝ) x, f (r • x) = r • f x := by
    intro r x
    rw [← sub_eq_zero]
    refine h_nondeg _ fun k => ?_
    have hsub : f (r • x) - r • f x = f (r • x) + (-r) • f x := by
      simp [sub_eq_add_neg, neg_smul]
    rw [hsub, minkB_add_left, minkB_smul_left, hB_f, hB_f, minkB_smul_left]
    ring
  let ψ : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul }
  refine ⟨a, ψ, fun x => by simp [ψ, f, a], hQ_f, ?_⟩
  intro a' ψ' hφ'
  have ha' : a' = a := by
    have h0 := hφ' 0
    simp only [map_zero, zero_add] at h0
    exact h0.symm
  refine ⟨ha', LinearMap.ext fun x => ?_⟩
  have hx := hφ' x
  have h1 : ψ x + a = ψ' x + a' := by
    calc ψ x + a = φ x := (by simp [ψ, f, a] : φ x = ψ x + a).symm
      _ = ψ' x + a' := hx
  rw [ha'] at h1
  exact (add_right_cancel h1).symm
