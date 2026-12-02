import OMAStatements.S_mo_127212
import Mathlib

open OMA.S_mo_127212 MvPolynomial

private lemma surj (p : ℕ) : Function.Surjective (toFiber p) :=
  MvPolynomial.map_surjective _ (ZMod.intCast_surjective)

private lemma genLift (P : Ideal ZXY) [P.IsPrime] [CharZero (ZXY ⧸ P)] :
    ∃ J : Ideal (MvPolynomial (Fin 2) ℚ), J.IsPrime ∧ J.comap toGeneric = P := by
  let K := FractionRing (ZXY ⧸ P)
  let g := (algebraMap (ZXY ⧸ P) K).comp (Ideal.Quotient.mk P)
  let f : MvPolynomial (Fin 2) ℚ →+* K := eval₂Hom (Rat.castHom K) (fun i => g (X i))
  have h : f.comp toGeneric = g := by
    apply MvPolynomial.ringHom_ext <;> simp [f, g, toGeneric]
  refine ⟨RingHom.ker f, RingHom.ker_isPrime f, ?_⟩
  ext x
  change f.comp toGeneric x = 0 ↔ x ∈ P
  rw [h]
  simpa [g, IsFractionRing.to_map_eq_zero_iff] using (Ideal.Quotient.eq_zero_iff_mem (I := P) (a := x))

private lemma fiberLift (P : Ideal ZXY) (p : ℕ) [CharP (ZXY ⧸ P) p] :
    (P.map (toFiber p)).comap (toFiber p) = P := by
  let f : MvPolynomial (Fin 2) (ZMod p) →+* ZXY ⧸ P := eval₂Hom (ZMod.castHom (dvd_refl p) _) (fun i => Ideal.Quotient.mk P (X i))
  have h : f.comp (toFiber p) = Ideal.Quotient.mk P := by
    apply MvPolynomial.ringHom_ext <;> simp [f, toFiber]
  rw [Ideal.comap_map_of_surjective _ (surj p), sup_eq_left] 
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← h, RingHom.comp_apply, show toFiber p x = 0 from hx, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  constructor
  · intro P
    constructor
    · intro hp
      obtain ⟨p, h⟩ := CharP.exists (ZXY ⧸ P)
      rcases CharP.char_is_prime_or_zero (ZXY ⧸ P) p with h' | rfl
      · right
        have he := fiberLift P p
        exact ⟨p, h', _, Ideal.map_isPrime_of_surjective (surj p) (by have hh := he; rw [Ideal.comap_map_of_surjective _ (surj p), sup_eq_left] at hh; exact hh), he⟩
      · letI := CharP.charP_to_charZero (ZXY ⧸ P)
        exact Or.inl (genLift P)
    · rintro (⟨J, hj, rfl⟩ | ⟨p, _, J, hj, rfl⟩) <;> apply Ideal.comap_isPrime
  · intro I _ P
    constructor
    · rintro ⟨hle, hm⟩
      obtain ⟨p, hp⟩ := CharP.exists (ZXY ⧸ P)
      have hprime : p.Prime := by
        rcases CharP.char_is_prime_or_zero (ZXY ⧸ P) p with h | rfl
        · exact h
        · letI := Ideal.Quotient.field P
          letI := CharP.charP_to_charZero (ZXY ⧸ P)
          haveI : Module.Finite ℤ (ZXY ⧸ P) := Module.Finite.of_surjective (Ideal.Quotient.factor hle).toIntAlgHom.toLinearMap (Ideal.Quotient.factor_surjective hle)
          have hc := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ) (⊥ : Ideal (ZXY ⧸ P))
          rw [Ideal.comap_bot_of_injective _ (Int.cast_injective (α := ZXY ⧸ P))] at hc
          have hn : Ideal.span {(2 : ℤ)} ≠ ⊤ := by simp [Ideal.span_singleton_eq_top, Int.isUnit_iff]
          have hh := hc.eq_of_le hn bot_le
          have h2 : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span (by simp)
          rw [← hh] at h2
          norm_num at h2
      have he := fiberLift P p
      refine ⟨p, hprime, _, (Ideal.map_eq_top_or_isMaximal_of_surjective _ (surj p) hm).resolve_left ?_, Ideal.map_mono hle, he⟩
      intro ht
      rw [ht, Ideal.comap_top] at he
      exact hm.ne_top he.symm
    · rintro ⟨p, _, J, hj, hle, rfl⟩
      exact ⟨Ideal.map_le_iff_le_comap.mp hle, Ideal.comap_isMaximal_of_surjective _ (surj p)⟩
