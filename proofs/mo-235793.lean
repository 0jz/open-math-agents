import OMAStatements.S_mo_235793
import Mathlib

namespace OMA.Cusp

open Polynomial

noncomputable abbrev R : Subalgebra ℚ ℚ[X] := Algebra.adjoin ℚ ({X ^ 2, X ^ 3} : Set ℚ[X])

lemma coeff_one (p : ℚ[X]) (hp : p ∈ R) : p.coeff 1 = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [mul_coeff_one, hx, hy]

lemma noeth : IsNoetherianRing R := by
  have hfg : (R : Subalgebra ℚ ℚ[X]).FG :=
    Subalgebra.fg_def.2 ⟨{X ^ 2, X ^ 3}, Set.toFinite _, rfl⟩
  have hft : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).1 hfg
  exact Algebra.FiniteType.isNoetherianRing ℚ R

end OMA.Cusp

open Polynomial OMA.Cusp in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235793.main) := by
  intro h
  have hN : IsNoetherianRing R := noeth
  let i : R →+* ℚ[X] := R.val.toRingHom
  have hi : Function.Injective i := Subtype.val_injective
  let ev : R →+* ℚ := (Polynomial.evalRingHom 0).comp i
  have hev : Function.Surjective ev := fun q => ⟨algebraMap ℚ R q, by
    show Polynomial.eval 0 (algebraMap ℚ ℚ[X] q) = q
    simp⟩
  let m : Ideal R := RingHom.ker ev
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev hev
  let a : R := ⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩
  let f : R := ⟨X ^ 3, Algebra.subset_adjoin (by simp)⟩
  have ha : a ∈ m := RingHom.mem_ker.2 (by
    show Polynomial.eval 0 ((X : ℚ[X]) ^ 2) = 0
    simp)
  have hf : f ∈ m := RingHom.mem_ker.2 (by
    show Polynomial.eval 0 ((X : ℚ[X]) ^ 3) = 0
    simp)
  have ha0 : a ≠ 0 := fun h0 => by
    have h1 : (X : ℚ[X]) ^ 2 = 0 := congrArg Subtype.val h0
    simp at h1
  have hf0 : f ≠ 0 := fun h0 => by
    have h1 : (X : ℚ[X]) ^ 3 = 0 := congrArg Subtype.val h0
    simp at h1
  have hdiv : ∀ x ∈ m, (X : ℚ[X]) ^ 2 ∣ (x : ℚ[X]) := by
    intro x hx
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · have h0 : Polynomial.eval 0 (x : ℚ[X]) = 0 := RingHom.mem_ker.1 hx
      rw [coeff_zero_eq_eval_zero]
      exact h0
    · exact coeff_one _ x.2
  have hx : ∀ x ∈ m, ∃ b : ℚ[X], i a * b = i x := by
    intro x hx
    obtain ⟨b, hb⟩ := hdiv x hx
    exact ⟨b, hb.symm⟩
  have hm2 : ∀ y ∈ m ^ 2, (X : ℚ[X]) ^ 4 ∣ (y : ℚ[X]) := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro p hp q hq
      obtain ⟨b, hb⟩ := hdiv p hp
      obtain ⟨c, hc⟩ := hdiv q hq
      show (X : ℚ[X]) ^ 4 ∣ (p : ℚ[X]) * (q : ℚ[X])
      rw [hb, hc]
      exact ⟨b * c, by ring⟩
    · intro p q hp hq
      show (X : ℚ[X]) ^ 4 ∣ (p : ℚ[X]) + (q : ℚ[X])
      exact dvd_add hp hq
  have hfd : f ∈ m ^ 1 := by
    rw [pow_one]
    exact hf
  have hfd' : f ∉ m ^ (1 + 1) := by
    intro hc
    have h1 := hm2 f hc
    rw [Polynomial.X_pow_dvd_iff] at h1
    have h3 : ((X : ℚ[X]) ^ 3).coeff 3 = 0 := h1 3 (by norm_num)
    simp [coeff_X_pow] at h3
  let B : Subring ℚ[X] := OMA.S_mo_235793.chart i m a
  let a' : B := ⟨i a, Subring.subset_closure (Or.inl ⟨a, rfl⟩)⟩
  let f' : B := ⟨i f, Subring.subset_closure (Or.inl ⟨f, rfl⟩)⟩
  have key : Ideal.span {f'} =
      OMA.S_mo_235793.saturation (Ideal.span {f'}) a' * (Ideal.span {a'}) ^ 1 :=
    h R ℚ[X] i hi m hm a f ha ha0 hf hf0 hx 1 hfd hfd'
  have hXmem : (X : ℚ[X]) ∈ B := Subring.subset_closure (Or.inr ⟨f, hf, by
    show (X : ℚ[X]) ^ 2 * X = X ^ 3
    ring⟩)
  let xB : B := ⟨X, hXmem⟩
  have h1 : (1 : B) ∈ OMA.S_mo_235793.saturation (Ideal.span {f'}) a' := by
    refine ⟨2, ?_⟩
    rw [Ideal.mem_span_singleton']
    refine ⟨xB, Subtype.ext ?_⟩
    show (X : ℚ[X]) * X ^ 3 = (X ^ 2) ^ 2 * 1
    ring
  have h2 : (1 : B) * a' ∈
      OMA.S_mo_235793.saturation (Ideal.span {f'}) a' * (Ideal.span {a'}) ^ 1 :=
    Ideal.mul_mem_mul h1 (by rw [pow_one]; exact Ideal.mem_span_singleton_self a')
  rw [← key, Ideal.mem_span_singleton'] at h2
  obtain ⟨z, hz⟩ := h2
  have hz' : (z : ℚ[X]) * X ^ 3 = 1 * X ^ 2 := congrArg Subtype.val hz
  have h4 := congrArg (fun p : ℚ[X] => p.coeff 2) hz'
  simp [coeff_mul_X_pow', coeff_X_pow] at h4
