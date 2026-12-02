import OMAStatements.S_mo_403284

theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  have ha : ∃ a : Fin n → K, MvPolynomial.eval a f ≠ MvPolynomial.eval 0 f := by
    by_contra h
    push Not at h
    have hfeq : f = MvPolynomial.C (MvPolynomial.eval 0 f) := by
      apply MvPolynomial.funext
      intro x
      simpa using h x
    exact hf (MvPolynomial.eval 0 f) hfeq
  obtain ⟨a, ha⟩ := ha
  let i0 : Fin n := ⟨0, by omega⟩
  let u : Fin n → MvPolynomial (Fin n) K :=
    fun i => MvPolynomial.C (a i) * (MvPolynomial.X i0) ^ 2
  refine ⟨u, ?_⟩
  dsimp only
  let L := AlgebraicClosure K
  let r : Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) * Polynomial.X) f
  have hr0 : r.eval 0 = MvPolynomial.eval 0 f := by
    change ((Polynomial.evalRingHom 0).comp
      (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) * Polynomial.X))) f =
      (MvPolynomial.eval 0) f
    congr 1
    apply MvPolynomial.ringHom_ext <;> simp
  have hr1 : r.eval 1 = MvPolynomial.eval a f := by
    change ((Polynomial.evalRingHom 1).comp
      (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) * Polynomial.X))) f =
      (MvPolynomial.eval a) f
    congr 1
    apply MvPolynomial.ringHom_ext <;> simp
  have hr_deg : 1 ≤ r.natDegree := by
    by_contra hlt
    have h0 : r.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    have heq : r.eval 1 = r.eval 0 := by
      rw [hC]
      simp
    exact ha (hr1.symm.trans (heq.trans hr0))
  let p : Polynomial K := r.comp (Polynomial.X ^ 2)
  have hp_deg : 2 ≤ p.natDegree := by
    have : p.natDegree = r.natDegree * 2 := by
      simp [p, Polynomial.natDegree_comp]
    omega
  let q : Polynomial L := p.map (algebraMap K L)
  have hq_deg : 2 ≤ q.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    exact hp_deg
  let ι : Polynomial L →ₐ[L] MvPolynomial (Fin n) L :=
    Polynomial.aeval (MvPolynomial.X i0)
  let π : MvPolynomial (Fin n) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval (fun _ => Polynomial.X)
  have hπι : ∀ s : Polynomial L, π (ι s) = s := by
    have hcomp : π.comp ι = AlgHom.id L (Polynomial L) := by
      apply Polynomial.algHom_ext
      simp [π, ι]
    exact fun s => AlgHom.congr_fun hcomp s
  have hv_eq : MvPolynomial.map (algebraMap K L) (MvPolynomial.eval₂Hom MvPolynomial.C u f) =
      ι q := by
    change ((MvPolynomial.map (algebraMap K L)).comp (MvPolynomial.eval₂Hom MvPolynomial.C u)) f =
      ((ι.toRingHom.comp (Polynomial.mapRingHom (algebraMap K L))).comp
        ((Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)).comp
          (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) * Polynomial.X)))) f
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ι]
    · intro i
      simp [ι, u]
  rw [hv_eq]
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hq_deg
    omega
  have hnot_unit_of_deg : ∀ s : Polynomial L, 1 ≤ s.natDegree → ¬ IsUnit s := by
    intro s hs hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hnot_unit_ι : ∀ s : Polynomial L, ¬ IsUnit s → ¬ IsUnit (ι s) := by
    intro s hs hu
    have : IsUnit (π (ι s)) := hu.map π
    rw [hπι] at this
    exact hs this
  have hq_deg_ne : q.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hq_ne]
    intro h0
    have : q.natDegree = 0 := by simpa using h0
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q hq_deg_ne
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hα
  have hlin_ne : Polynomial.X - Polynomial.C α ≠ 0 := Polynomial.X_sub_C_ne_zero α
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hs
    exact hq_ne hs
  have hs_deg : 1 ≤ s.natDegree := by
    have hmul : q.natDegree = (Polynomial.X - Polynomial.C α).natDegree + s.natDegree := by
      rw [hs, Polynomial.natDegree_mul hlin_ne hs_ne]
    rw [Polynomial.natDegree_X_sub_C] at hmul
    omega
  refine ⟨?_, hnot_unit_ι q (hnot_unit_of_deg q (by omega)), ?_⟩
  · intro h0
    have : q = 0 := by
      calc q = π (ι q) := (hπι q).symm
        _ = π 0 := by rw [h0]
        _ = 0 := map_zero π
    exact hq_ne this
  · intro hirr
    have hfac : ι q = ι (Polynomial.X - Polynomial.C α) * ι s := by
      rw [hs, map_mul]
    rcases hirr.isUnit_or_isUnit hfac with h1 | h2
    · exact hnot_unit_ι _ (hnot_unit_of_deg _ (by simp)) h1
    · exact hnot_unit_ι _ (hnot_unit_of_deg _ hs_deg) h2
