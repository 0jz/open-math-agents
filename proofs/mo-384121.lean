import OMAStatements.S_mo_384121
import Mathlib

open OMA.S_mo_384121

noncomputable def OMA.E271 (t : K) : K := t ^ 4 - 4 * t ^ 3 - 6 * t ^ 2 - 4 * t + 1

theorem OMA.quad271 (t : K) (h : ∃ r : K, r ^ 2 = OMA.E271 t) :
    ∃ z : K, quartic 1 t z = 0 := by
  obtain ⟨r, hr⟩ := h
  by_cases hC : (2 : K) * (1 + t + t ^ 2) = 0
  · refine ⟨0, ?_⟩
    unfold quartic
    linear_combination t * hC
  · set a : K := 2 * (1 + t + t ^ 2)
    set b : K := 1 + 5 * t + 5 * t ^ 2 + t ^ 3
    set c : K := 2 * t * (1 + t + t ^ 2)
    set s : K := (t - 1) * r
    have h2a : (2 : K) * a ≠ 0 := mul_ne_zero two_ne_zero hC
    refine ⟨(s - b) / (2 * a), ?_⟩
    have key : a * ((s - b) / (2 * a) * ((s - b) / (2 * a))) + b * ((s - b) / (2 * a)) + c = 0 := by
      rw [quadratic_eq_zero_iff_discrim_eq_sq hC, mul_div_cancel₀ _ h2a, sub_add_cancel]
      unfold discrim
      simp only [s, a, b, c]
      unfold OMA.E271 at hr
      linear_combination (-(t - 1) ^ 2) * hr
    unfold quartic
    linear_combination key

theorem OMA.r271 (x y : K) (hx : x ≠ 2)
    (heq : y ^ 2 + 2 * x * y + 2 * y = x ^ 3 + -1 * x ^ 2 + -2 * x + 0) :
    ∃ r : K, r ^ 2 = OMA.E271 (y / (2 - x)) := by
  have h2x : (2 : K) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  set t := y / (2 - x) with ht
  have hy : y = t * (2 - x) := by rw [ht, div_mul_cancel₀ _ h2x]
  set Q : K := x ^ 2 + x + 2 * t * x + 2 * t - t ^ 2 * x + 2 * t ^ 2
  have hQ0 : (2 - x) * Q = 0 := by
    rw [hy] at heq
    simp only [Q]
    linear_combination heq
  have hQ : Q = 0 := (mul_eq_zero.mp hQ0).resolve_left h2x
  refine ⟨2 * x + 1 - t ^ 2 + 2 * t, ?_⟩
  unfold OMA.E271
  simp only [Q] at hQ
  linear_combination 4 * hQ

noncomputable def OMA.cub271 (t : K) : Cubic K :=
  ⟨1, -1 - t ^ 2 + 2 * t, -2 - 2 * t + 4 * t ^ 2, -(4 * t ^ 2 + 4 * t)⟩

def OMA.opt271 : EC.Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)

theorem OMA.opt271_inj : Function.Injective OMA.opt271 := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [OMA.opt271]

theorem OMA.Rinf271 (hinf : Infinite EC.Point) :
    {t : K | ∃ r : K, r ^ 2 = OMA.E271 t}.Infinite := by
  intro hfin
  set R := {t : K | ∃ r : K, r ^ 2 = OMA.E271 t}
  let F : Set (Option (K × K)) := insert none (Option.some ''
    (({(2, 0), (2, -6)} : Set (K × K)) ∪
      ⋃ t ∈ R, (fun a => (a, t * (2 - a))) '' ↑((OMA.cub271 t).toPoly.roots.toFinset)))
  have hF : F.Finite := by
    refine Set.Finite.insert _ (Set.Finite.image _ (Set.Finite.union (Set.toFinite _) ?_))
    exact Set.Finite.biUnion hfin (fun t _ => Set.Finite.image _ (Finset.finite_toSet _))
  have hmem : ∀ P : EC.Point, OMA.opt271 P ∈ F := by
    intro P
    cases P with
    | zero => exact Set.mem_insert _ _
    | some x y h =>
      have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
      have e1 : EC.a₁ = 2 := rfl
      have e2 : EC.a₂ = -1 := rfl
      have e3 : EC.a₃ = 2 := rfl
      have e4 : EC.a₄ = -2 := rfl
      have e6 : EC.a₆ = 0 := rfl
      rw [e1, e2, e3, e4, e6] at heq
      refine Set.mem_insert_of_mem _ ⟨(x, y), ?_, rfl⟩
      by_cases hx : x = 2
      · left
        subst hx
        have : y * (y + 6) = 0 := by linear_combination heq
        rcases mul_eq_zero.mp this with h0 | h6
        · simp [h0]
        · have : y = -6 := by linear_combination h6
          simp [this]
      · right
        have h2x : (2 : K) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        refine Set.mem_biUnion (x := y / (2 - x)) (OMA.r271 x y hx heq) ?_
        refine ⟨x, ?_, ?_⟩
        · have hy : y = y / (2 - x) * (2 - x) := by rw [div_mul_cancel₀ _ h2x]
          set t := y / (2 - x)
          rw [Finset.mem_coe, Multiset.mem_toFinset,
            Polynomial.mem_roots (Cubic.ne_zero_of_a_ne_zero (by simp [OMA.cub271]))]
          simp only [Polynomial.IsRoot, Cubic.toPoly, OMA.cub271, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          rw [hy] at heq
          linear_combination -heq
        · simp only [Prod.mk.injEq, true_and]
          rw [div_mul_cancel₀ _ h2x]
  have : Finite F := hF.to_subtype
  have : Finite EC.Point :=
    Finite.of_injective (fun P => (⟨OMA.opt271 P, hmem P⟩ : F))
      (fun P Q h => OMA.opt271_inj (congrArg Subtype.val h))
  exact not_finite EC.Point

theorem OMA.solution : type_of% @OMA.S_mo_384121.main := by
  rintro ⟨e⟩
  have : Infinite EC.Point := Infinite.of_injective e.symm e.symm.injective
  have hR := OMA.Rinf271 this
  set R := {t : K | ∃ r : K, r ^ 2 = OMA.E271 t}
  have : Infinite R := hR.to_subtype
  let z : R → K := fun t => Classical.choose (OMA.quad271 t.1 t.2)
  have hz : ∀ t : R, quartic 1 t.1 (z t) = 0 := fun t => Classical.choose_spec (OMA.quad271 t.1 t.2)
  refine Set.infinite_of_injective_forall_mem (f := fun t : R => Submodule.span K {![1, t.1, z t]})
    ?_ ?_
  · intro s t hst
    have hmem : (![1, s.1, z s] : Fin 3 → K) ∈ Submodule.span K {![1, t.1, z t]} := by
      simp only at hst
      rw [← hst]; exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
    subst h0
    apply Subtype.ext
    simpa using h1.symm
  · intro t
    exact ⟨1, t.1, z t, Or.inl one_ne_zero, hz t, rfl⟩
