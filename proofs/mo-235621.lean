import OMAStatements.S_mo_235621

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_235621.main := by
  refine ⟨?_, ?_⟩
  · let T : Module.End ℚ (ℕ → ℚ) :=
      LinearMap.pi (fun n : ℕ => (n : ℚ) • LinearMap.proj n)
    have hT : ∀ v n, T v n = (n : ℚ) * v n := by intro v n; simp [T]
    have hev : ∀ (p : ℚ[X]) (v : ℕ → ℚ) (n : ℕ),
        aeval T p v n = p.eval (n : ℚ) * v n := by
      intro p
      induction p using Polynomial.induction_on with
      | C a => intro v n; simp [Module.algebraMap_end_apply]
      | add p q hp hq => intro v n; simp [hp, hq, add_mul]
      | monomial k a ih =>
        intro v n
        have h : aeval T (C a * X ^ (k + 1)) = aeval T (C a * X ^ k) * T := by
          rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
        rw [h, Module.End.mul_apply, ih, hT]
        simp [pow_succ]; ring
    have hsymm : ∀ (p : ℚ[X]) (y : Module.AEval' T),
        (Module.AEval'.of T).symm (p • y) = aeval T p ((Module.AEval'.of T).symm y) := by
      intro p y
      obtain ⟨v, rfl⟩ := (Module.AEval'.of T).surjective y
      rw [← Module.AEval.of_aeval_smul]
      simp
    refine ⟨ℚ, ℕ → ℚ, inferInstance, inferInstance, inferInstance, inferInstance, T, ?_⟩
    rintro ⟨C', hC⟩
    have hdecomp : ∀ x : Module.AEval' T, ∃ t ∈ Submodule.torsion ℚ[X] (Module.AEval' T),
        ∃ c ∈ C', t + c = x := fun x => Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top)
    obtain ⟨t, ht, c, hc, htc⟩ := hdecomp (Module.AEval'.of T (fun _ => 1))
    have hc0 : c = 0 := by
      apply (Module.AEval'.of T).symm.injective
      ext m
      simp only [map_zero, Pi.zero_apply]
      let w : ℕ → ℚ := fun n => if n = m then 0 else 1 / ((n : ℚ) - m)
      obtain ⟨wt, hwt, wc, hwc, hw⟩ := hdecomp (Module.AEval'.of T w)
      let e : ℕ → ℚ := (fun _ => 1) - aeval T (X - C (m : ℚ)) w
      have he : Module.AEval'.of T e ∈ Submodule.torsion ℚ[X] (Module.AEval' T) := by
        rw [Submodule.mem_torsion_iff]
        refine ⟨⟨X - C (m : ℚ), mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero _)⟩, ?_⟩
        change (X - C (m : ℚ)) • Module.AEval'.of T e = 0
        apply (Module.AEval'.of T).symm.injective
        rw [hsymm]
        ext n
        simp only [LinearEquiv.symm_apply_apply, map_zero, Pi.zero_apply]
        rw [hev]
        simp only [e, w, Pi.sub_apply, hev, eval_sub, eval_X, eval_C]
        by_cases hnm : n = m
        · subst hnm; simp
        · have : (n : ℚ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hnm)
          simp only [hnm, if_false, mul_one_div_cancel this, sub_self, mul_zero]
      have hdiff : c - (X - C (m : ℚ)) • wc ∈ C' := C'.sub_mem hc (C'.smul_mem _ hwc)
      have hdiff' : c - (X - C (m : ℚ)) • wc ∈ Submodule.torsion ℚ[X] (Module.AEval' T) := by
        have : c - (X - C (m : ℚ)) • wc =
            Module.AEval'.of T e - t + (X - C (m : ℚ)) • wt := by
          have h1 : Module.AEval'.of T e = Module.AEval'.of T (fun _ => 1)
              - (X - C (m : ℚ)) • Module.AEval'.of T w := by
            show Module.AEval'.of T ((fun _ => 1) - aeval T (X - C (m : ℚ)) w) = _
            rw [map_sub, ← Module.AEval.of_aeval_smul]
            rfl
          rw [h1, ← htc, ← hw, smul_add]
          abel
        rw [this]
        exact Submodule.add_mem _ (Submodule.sub_mem _ he ht) (Submodule.smul_mem _ _ hwt)
      have h0 : c - (X - C (m : ℚ)) • wc = 0 :=
        Submodule.disjoint_def.1 hC.disjoint _ hdiff' hdiff
      have hceq : c = (X - C (m : ℚ)) • wc := sub_eq_zero.1 h0
      rw [hceq, hsymm, hev]
      simp
    rw [hc0, add_zero] at htc
    rw [htc, Submodule.mem_torsion_iff] at ht
    obtain ⟨⟨a, ha⟩, hax⟩ := ht
    have hroot : ∀ n : ℕ, a.eval (n : ℚ) = 0 := by
      intro n
      have hax' : a • Module.AEval'.of T (fun _ => (1 : ℚ)) = 0 := hax
      have := congrArg (fun y => (Module.AEval'.of T).symm y n) hax'
      simp only [hsymm, map_zero, Pi.zero_apply, LinearEquiv.symm_apply_apply] at this
      rw [hev] at this
      simpa using this
    have ha0 : a = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℚ))
      · rintro _ ⟨n, rfl⟩; exact hroot n
      · exact Set.infinite_range_of_injective Nat.cast_injective
    exact nonZeroDivisors.coe_ne_zero ⟨a, ha⟩ ha0
  · intro F V _ _ _ T hfree
    let tor := Submodule.torsion F[X] (Module.AEval' T)
    obtain ⟨h, hh⟩ := Module.projective_lifting_property tor.mkQ LinearMap.id
      (Submodule.mkQ_surjective tor)
    refine ⟨LinearMap.range h, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x hx ⟨y, rfl⟩
      have hy : y = 0 := by
        have := congrArg (fun g => g y) hh
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
        rw [← this, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hx
      simp [hy]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨x - h (tor.mkQ x), ?_, h (tor.mkQ x), ⟨_, rfl⟩, by abel⟩
      have := congrArg (fun g => g (tor.mkQ x)) hh
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, this, sub_self]
