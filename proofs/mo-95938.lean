import OMAStatements.S_mo_95938
import Mathlib

namespace OMA.W260

open OMA.S_mo_95938 Polynomial

abbrev Z2 := ℤ_[2]

theorem alg_of_mul {a b c : Z2} (h : a * b = c) (hb : b ≠ 0) (hbA : IsAlgebraic ℤ b)
    (hc : IsAlgebraic ℤ c) : IsAlgebraic ℤ a := by
  have hinj : Function.Injective (algebraMap Z2 ℚ_[2]) := FaithfulSMul.algebraMap_injective _ _
  rw [← isAlgebraic_algebraMap_iff hinj] at hbA hc ⊢
  have hb' : algebraMap Z2 ℚ_[2] b ≠ 0 := by
    intro h0; exact hb (hinj (by rw [h0, map_zero]))
  have : algebraMap Z2 ℚ_[2] a = algebraMap Z2 ℚ_[2] c * (algebraMap Z2 ℚ_[2] b)⁻¹ := by
    rw [← h, map_mul, mul_assoc, mul_inv_cancel₀ hb', mul_one]
  rw [this]
  exact hc.mul hbA.inv

noncomputable abbrev Rg : Subalgebra ℤ Z2 := Subalgebra.algebraicClosure ℤ Z2

theorem unit_lift (x : Rg) (hx : IsUnit (x : Z2)) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  have hx0 : (x : Z2) ≠ 0 := by rw [← hu]; exact u.ne_zero
  have hinv : IsAlgebraic ℤ ((u⁻¹ : Z2ˣ) : Z2) :=
    alg_of_mul (c := 1) (by rw [← hu]; exact u.inv_mul) hx0 x.2 isAlgebraic_one
  refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : Rg) ?_
  apply Subtype.ext
  show (x : Z2) * ((u⁻¹ : Z2ˣ) : Z2) = 1
  rw [← hu]; exact u.mul_inv

theorem unit_iff (x : Rg) : IsUnit x ↔ IsUnit (x : Z2) :=
  ⟨fun h => h.map (Rg.val), unit_lift x⟩

theorem two_irr : Irreducible (2 : Rg) := by
  have h2 : Irreducible (2 : Z2) := by
    have := PadicInt.irreducible_p (p := 2)
    simpa using this
  constructor
  · intro h
    exact h2.not_isUnit ((unit_iff _).mp h)
  · intro a b hab
    have : (2 : Z2) = (a : Z2) * (b : Z2) := congrArg Subtype.val hab
    rcases h2.isUnit_or_isUnit this with h | h
    · exact Or.inl (unit_lift a h)
    · exact Or.inr (unit_lift b h)

theorem fact : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization Rg := by
  refine ⟨2, two_irr, ?_⟩
  intro x hx
  have h2 : Irreducible (2 : Z2) := by
    have := PadicInt.irreducible_p (p := 2)
    simpa using this
  have hx0 : (x : Z2) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx0 h2
  -- hu : x * u = 2 ^ n
  have h2n : IsAlgebraic ℤ ((2 : Z2) ^ n) := (2 : Rg).2.pow n
  have hinvA : IsAlgebraic ℤ ((u⁻¹ : Z2ˣ) : Z2) := by
    refine alg_of_mul (b := (2 : Z2) ^ n) (c := (x : Z2)) ?_ (pow_ne_zero _ two_ne_zero) h2n x.2
    rw [← hu, mul_comm, mul_assoc, Units.mul_inv, mul_one]
  have hU : IsUnit (⟨_, hinvA⟩ : Rg) := unit_lift ⟨_, hinvA⟩ (show IsUnit ((u⁻¹ : Z2ˣ) : Z2) from Units.isUnit _)
  obtain ⟨U, hU'⟩ := hU
  refine ⟨n, U, ?_⟩
  rw [hU']
  apply Subtype.ext
  show ((2 : Z2) ^ n) * ((u⁻¹ : Z2ˣ) : Z2) = x
  rw [← hu, mul_assoc, Units.mul_inv, mul_one]

instance dvr : IsDiscreteValuationRing Rg :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization fact

instance algZ : Algebra.IsAlgebraic ℤ Rg :=
  ⟨fun x => (isAlgebraic_algebraMap_iff (A := Z2) Subtype.val_injective).mp x.2⟩

instance hens : HenselianLocalRing Rg where
  is_henselian f hf a₀ h₁ h₂ := by
    have hev : ∀ (g : Rg[X]) (y : Rg), (g.map (algebraMap Rg Z2)).eval (algebraMap Rg Z2 y) =
        algebraMap Rg Z2 (g.eval y) := by
      intro g y
      rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    have key := HenselianRing.is_henselian (R := Z2) (I := IsLocalRing.maximalIdeal Z2)
      (f.map (algebraMap Rg Z2)) (hf.map _) (algebraMap Rg Z2 a₀) (by
        rw [hev, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h₁
        exact fun h => h₁ (unit_lift _ h)) (by
        rw [Polynomial.derivative_map, hev]
        exact (h₂.map (algebraMap Rg Z2)).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z2)))
    obtain ⟨a, ha, haI⟩ := key
    have hint : IsIntegral Rg a := ⟨f, hf, by
      rw [← Polynomial.eval_map]; exact ha⟩
    have hA : IsAlgebraic ℤ a := IsIntegral.trans_isAlgebraic (R := ℤ) hint
    refine ⟨⟨a, hA⟩, ?_, ?_⟩
    · have := hev f ⟨a, hA⟩
      have h0 : (f.map (algebraMap Rg Z2)).eval a = 0 := ha
      apply Subtype.val_injective
      show algebraMap Rg Z2 (f.eval ⟨a, hA⟩) = 0
      rw [← this]; exact h0
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at haI
      exact fun h => haI ((unit_iff _).mp h)

instance cntR : Countable Rg := (Algebraic.countable (R := ℤ) (A := Z2)).to_subtype

instance cntK : Countable (FractionRing Rg) := by
  have hs : Function.Surjective (fun p : Rg × nonZeroDivisors Rg =>
      IsLocalization.mk' (FractionRing Rg) p.1 p.2) := by
    intro z
    obtain ⟨x, y, h⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors Rg) z
    exact ⟨(x, y), h⟩
  exact hs.countable

theorem unc (S : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [hc : IsAdicComplete (IsLocalRing.maximalIdeal S) S] : ¬ Countable S := by
  classical
  intro hcount
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hI : ∀ (n : ℕ) (x y : S),
      x ≡ y [SMOD ((IsLocalRing.maximalIdeal S) ^ n • ⊤ : Submodule S S)] ↔ π ^ n ∣ x - y := by
    intro n x y
    rw [SModEq.sub_mem, hπ.maximalIdeal_eq, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top,
      Ideal.mem_span_singleton]
  let t : Set ℕ → ℕ → S := fun a i => if i ∈ a then π ^ i else 0
  let s : Set ℕ → ℕ → S := fun a n => ∑ i ∈ Finset.range n, t a i
  have hcau : ∀ (a : Set ℕ) (m n : ℕ), m ≤ n → π ^ m ∣ s a m - s a n := by
    intro a m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : s a (n + 1) = s a n + t a n := Finset.sum_range_succ _ _
      rw [this, ← sub_sub]
      refine dvd_sub ih ?_
      show π ^ m ∣ (if n ∈ a then π ^ n else 0)
      split_ifs
      · exact pow_dvd_pow _ hmn
      · exact dvd_zero _
  have hlim : ∀ a : Set ℕ, ∃ L : S, ∀ n, π ^ n ∣ s a n - L := by
    intro a
    obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec' (s a) (fun {m n} hmn => (hI m _ _).mpr (hcau a m n hmn))
    exact ⟨L, fun n => (hI n _ _).mp (hL n)⟩
  choose L hL using hlim
  have hinj : Function.Injective L := by
    intro a b hab
    by_contra hne
    have hex : ∃ n, ¬ (n ∈ a ↔ n ∈ b) := by
      by_contra h
      exact hne (Set.ext fun n => not_not.mp (fun hn' => h ⟨n, hn'⟩))
    let n := Nat.find hex
    have hn : ¬ (n ∈ a ↔ n ∈ b) := Nat.find_spec hex
    have hlt : ∀ i, i < n → (i ∈ a ↔ i ∈ b) := fun i hi => not_not.mp (Nat.find_min hex hi)
    have hsn : s a n = s b n := by
      refine Finset.sum_congr rfl fun i hi => ?_
      show (if i ∈ a then π ^ i else 0) = (if i ∈ b then π ^ i else 0)
      rw [if_congr (hlt i (Finset.mem_range.mp hi)) rfl rfl]
    have h1 := hL a (n + 1)
    have h2 := hL b (n + 1)
    rw [hab] at h1
    have h3 : π ^ (n + 1) ∣ t a n - t b n := by
      have e : t a n - t b n = (s a (n + 1) - L b) - (s b (n + 1) - L b) := by
        have ea : s a (n + 1) = s a n + t a n := Finset.sum_range_succ _ _
        have eb : s b (n + 1) = s b n + t b n := Finset.sum_range_succ _ _
        rw [ea, eb, hsn]; ring
      rw [e]; exact dvd_sub h1 h2
    have h4 : π ^ (n + 1) ∣ π ^ n := by
      by_cases ha : n ∈ a
      · have hb : n ∉ b := fun hb => hn ⟨fun _ => hb, fun _ => ha⟩
        have : t a n - t b n = π ^ n := by simp [t, ha, hb]
        rwa [this] at h3
      · have hb : n ∈ b := by
          by_contra hb
          exact hn ⟨fun h => absurd h ha, fun h => absurd h hb⟩
        have : t a n - t b n = -π ^ n := by simp [t, ha, hb]
        rw [this] at h3
        exact (dvd_neg).mp h3
    have h5 : π ^ n * π ∣ π ^ n * 1 := by rwa [mul_one, ← pow_succ]
    have h6 : π ∣ 1 := (mul_dvd_mul_iff_left (pow_ne_zero n hπ.ne_zero)).mp h5
    exact hπ.not_isUnit (isUnit_of_dvd_one h6)
  obtain ⟨g, hg⟩ := hcount.exists_injective_nat
  exact Function.cantor_injective (fun a => g (L a)) (hg.comp hinj)

theorem aux : ¬ (∀ (K : Type) [Field K], IsHenselianField K →
    ∃ L : Subfield K, IsCompleteField L ∧ Algebra.IsAlgebraic L K) := by
  intro h
  obtain ⟨L, hL, -⟩ := h (FractionRing Rg)
    ⟨Rg, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨S, i1, i2, i3, i4, i5, hfrac⟩ := hL
  have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have : Countable S := hinj.countable
  exact unc S this

end OMA.W260

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95938.main) := OMA.W260.aux
