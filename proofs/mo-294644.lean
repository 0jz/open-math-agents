import OMAStatements.S_mo_294644

namespace OMA.S_mo_294644

open CategoryTheory CategoryTheory.Limits

lemma os_coeff {n : ℕ} (M : GradedRep n) (S : SymmetricRep n) (c j : ℕ) :
    (shiftedTruncation M S c).coeff j =
      ∑ i ∈ Finset.range c, Module.finrank ℂ (S ⟶ M i) * i.choose j := by
  unfold shiftedTruncation
  simp only [Polynomial.sum_comp, Polynomial.finsetSum_coeff, Polynomial.monomial_comp,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow, Nat.cast_id]

lemma os_dim {n : ℕ} (S : SymmetricRep n) {ι : Type} [Fintype ι]
    (F : ι → SymmetricRep n) :
    Module.finrank ℂ (S ⟶ limit (Discrete.functor F)) =
      ∑ i, Module.finrank ℂ (S ⟶ F i) := by
  let e : (S ⟶ limit (Discrete.functor F)) ≃ₗ[ℂ] ((i : ι) → S ⟶ F i) :=
    { toFun := fun f i => f ≫ limit.π (Discrete.functor F) ⟨i⟩
      invFun := fun g => Pi.lift g
      left_inv := by intro f; apply limit.hom_ext; rintro ⟨i⟩; simp [Pi.lift]
      right_inv := by intro g; funext i; simp [Pi.lift]
      map_add' := by intros; funext i; apply Preadditive.add_comp
      map_smul' := by intros; funext i; apply Linear.smul_comp }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

lemma os_zero {n : ℕ} (S V : SymmetricRep n) (h : Module.finrank ℂ V = 0) :
    Module.finrank ℂ (S ⟶ V) = 0 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp h
  have : Subsingleton (S ⟶ V) := ⟨fun a b => ConcreteCategory.hom_ext _ _ (fun x => Subsingleton.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

lemma os_realize {n : ℕ} (M : GradedRep n) (b : ℕ) (hb : IsSupportBound M b)
    (S : SymmetricRep n) (j : ℕ) :
    HasShiftCoefficient M S j (Module.finrank ℂ (S ⟶ shiftedRep M b j)) := by
  classical
  have hd : Module.finrank ℂ (S ⟶ shiftedRep M b j) = (shiftedTruncation M S b).coeff j := by
    unfold shiftedRep
    rw [os_dim, os_coeff, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    change (∑ _a : {A : Finset (Fin i.val) // A.card = j}, Module.finrank ℂ (S ⟶ M i.val)) = _
    simp [nsmul_eq_mul, mul_comm]
  refine ⟨b, fun c hc => ?_⟩
  rw [hd, os_coeff, os_coeff]
  symm
  apply Finset.sum_subset (Finset.range_mono hc)
  intro i hi hn
  rw [os_zero S (M i) (hb i (by simpa using hn)), zero_mul]

lemma os_art {n : ℕ} (V : SymmetricRep n) : IsArtinianObject V := by
  constructor
  change WellFoundedLT (Subobject V)
  constructor
  apply (measure (fun Y : Subobject V => Module.finrank ℂ (Y : SymmetricRep n))).wf.mono
  intro A B h
  let f := Subobject.ofLE A B h.le
  let F := Action.forget (FGModuleCat ℂ) (Equiv.Perm (Fin n)) ⋙ forget₂ (FGModuleCat ℂ) (ModuleCat ℂ)
  have hf : Mono (F.map f) := by dsimp [F]; infer_instance
  have hi : Function.Injective (F.map f).hom := (ModuleCat.mono_iff_injective _).mp hf
  change Function.Injective f.hom.hom.hom at hi
  have hle := LinearMap.finrank_le_finrank_of_injective (f := f.hom.hom.hom) hi
  refine lt_of_le_of_ne hle ?_
  intro he
  let e := LinearEquiv.ofInjectiveOfFinrankEq f.hom.hom.hom hi he
  have hs : Function.Surjective (F.map f).hom := by
    change Function.Surjective f.hom.hom.hom
    rw [← LinearEquiv.coe_ofInjectiveOfFinrankEq f.hom.hom.hom hi he]
    exact e.surjective
  have hep : Epi (F.map f) := (ModuleCat.epi_iff_surjective _).mpr hs
  have : Epi f := F.epi_of_epi_map hep
  have : IsIso f := isIso_of_mono_of_epi f
  exact h.ne (Subobject.eq_of_comm (asIso f) (Subobject.ofLE_arrow h.le))

lemma os_detect {n : ℕ} (V : SymmetricRep n) (h : Module.finrank ℂ V ≠ 0) :
    ∃ S : SymmetricRep n, Simple S ∧ Module.finrank ℂ (S ⟶ V) ≠ 0 := by
  have := os_art V
  have hn : ¬ IsZero V := by
    intro hz
    apply h
    have hzero := hz.eq_of_src (𝟙 V) 0
    apply finrank_zero_iff_forall_zero.mpr
    intro x
    exact congrArg (fun f : V ⟶ V => ConcreteCategory.hom f x) hzero
  obtain ⟨P, hP⟩ := exists_simple_subobject hn
  refine ⟨P, hP, ?_⟩
  intro hz
  have : Subsingleton ((P : SymmetricRep n) ⟶ V) := Module.finrank_zero_iff.mp hz
  exact id_nonzero (P : SymmetricRep n) (by
    apply (cancel_mono P.arrow).mp
    exact Subsingleton.elim _ _)

abbrev os_sim (n : ℕ) := {S : SymmetricRep n // Simple S}

def os_setoid (n : ℕ) : Setoid (os_sim n) where
  r S T := Nonempty (S.val ≅ T.val)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

noncomputable def os_test {n : ℕ} (s : Quotient (os_setoid n)) : SymmetricRep n := s.out.val

lemma os_quot {n : ℕ} (s t : Quotient (os_setoid n)) :
    Nonempty (os_test s ≅ os_test t) ↔ s = t := by
  change (os_setoid n).r s.out t.out ↔ s = t
  rw [← Quotient.eq, Quotient.out_eq, Quotient.out_eq]

lemma os_finite (n : ℕ) : Finite (Quotient (os_setoid n)) := by
  classical
  let : Invertible (↑(Nat.card (Equiv.Perm (Fin n))) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast (Nat.card_pos (α := Equiv.Perm (Fin n))).ne')
  let v := fun s : Quotient (os_setoid n) => (os_test s).character
  have ho (s t : Quotient (os_setoid n)) :
      (↑(Nat.card (Equiv.Perm (Fin n))) : ℂ)⁻¹ *
        (∑ g : Equiv.Perm (Fin n), v s g * v t g⁻¹) = if s = t then 1 else 0 := by
    have : Simple (os_test s) := s.out.property
    have : Simple (os_test t) := t.out.property
    simpa only [v, os_quot] using FDRep.char_orthonormal (os_test s) (os_test t)
  have hl : LinearIndependent ℂ v := by
    apply linearIndependent_iff'.2
    intro u a h t ht
    let L : (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] ℂ :=
      (↑(Nat.card (Equiv.Perm (Fin n))) : ℂ)⁻¹ •
      ∑ g : Equiv.Perm (Fin n), (v t g⁻¹) • LinearMap.proj (R := ℂ) g
    have hL (s) : L (v s) = if s = t then 1 else 0 := by
      simpa [L, LinearMap.sum_apply, mul_comm] using ho s t
    have hh := congrArg L h
    simpa [map_sum, hL, Finset.sum_ite_eq', ht] using hh
  exact hl.finite

lemma os_forward {n : ℕ} (M : GradedRep n) (H : ShiftDefined M) : ∃ b, IsSupportBound M b := by
  classical
  have hv (S : SymmetricRep n) (hS : Simple S) :
      ∃ b : ℕ, ∀ i : ℕ, b ≤ i → Module.finrank ℂ (S ⟶ M i) = 0 := by
    obtain ⟨a, b, hb⟩ := H S hS 0
    refine ⟨b, fun i hi => ?_⟩
    have he := (hb (i + 1) (by omega)).trans (hb i hi).symm
    simp only [os_coeff, Nat.choose_zero_right, mul_one, Finset.sum_range_succ] at he
    omega
  have hq (q : Quotient (os_setoid n)) := hv (os_test q) q.out.property
  choose b hb using hq
  have := os_finite n
  let := Fintype.ofFinite (Quotient (os_setoid n))
  refine ⟨∑ q, b q, fun i hi => ?_⟩
  by_contra hn
  obtain ⟨S, hS, hne⟩ := os_detect (M i) hn
  let q : Quotient (os_setoid n) := Quotient.mk _ ⟨S, hS⟩
  have ho : Nonempty (os_test q ≅ S) := Quotient.exact (Quotient.out_eq q)
  obtain ⟨e⟩ := ho
  have hz := hb q i ((Finset.single_le_sum (fun x _ => Nat.zero_le (b x)) (Finset.mem_univ q)).trans hi)
  have : Subsingleton (os_test q ⟶ M i) := Module.finrank_zero_iff.mp hz
  apply hne
  have : Subsingleton (S ⟶ M i) := ⟨fun f g => (cancel_epi e.hom).mp (Subsingleton.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

open MvPolynomial

noncomputable def os_p : MvPolynomial (Fin 2) ℂ := X 0 * X 1

lemma os_lift : positionLift {0} os_p = X (Sum.inr 0) * X (Sum.inl 1) := by
  classical
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hp : os_p = monomial e 1 := by
    rw [os_p, X, X, monomial_mul, one_mul]
  rw [hp, positionLift, support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
    coeff_monomial, if_pos rfl, map_one, one_mul]
  have hl : (List.finRange 2).flatMap (fun a : Fin 2 => List.replicate (e a) a) = [0, 1] := by
    simp [e, List.finRange_succ, Finsupp.add_apply, Finsupp.single_apply]
  rw [hl]
  simp

lemma os_rename (σ : Equiv.Perm (Fin 2)) : rename σ os_p = os_p := by
  have h := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  have hzero : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases hzero (σ 0) with h0 | h0 <;> rcases hzero (σ 1) with h1 | h1 <;>
    simp_all [os_p, mul_comm]

lemma os_counter : ¬ MonomialLiftingWorks := by
  intro H
  let m : Fin 1 → MvPolynomial (Fin 2) ℂ := fun _ => os_p
  have hm (a : Fin 1) : (m a).IsHomogeneous 2 := by
    exact (isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ (1 : Fin 2))
  have hinv (σ : Equiv.Perm (Fin 2)) (p : MvPolynomial (Fin 2) ℂ)
      (hp : p ∈ Submodule.span ℂ (Set.range m)) :
      rename σ p ∈ Submodule.span ℂ (Set.range m) := by
    induction hp using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [show m i = os_p by rfl, os_rename]; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x y hx hy hx' hy' => simpa only [map_add] using Submodule.add_mem _ hx' hy'
    | smul a x hx hx' => simpa only [map_smul] using Submodule.smul_mem _ a hx'
  have he := (H 2 2 1 m hm hinv {0} (by decide)).2 os_p
    (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩)
  let σ := Equiv.swap (0 : Fin 2) 1
  have he' := he.2 σ
  rw [os_rename σ, os_lift] at he'
  have hx := congrArg (eval (Sum.elim (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0)
    (fun _ : Fin 2 => 1))) he'
  simp [σ] at hx

end OMA.S_mo_294644

open OMA.S_mo_294644 in
theorem OMA.solution : type_of% @OMA.S_mo_294644.main := by
  refine ⟨fun n M => ⟨os_forward M, ?_⟩, ?_, os_counter⟩
  · rintro ⟨b, hb⟩ S hS j
    exact ⟨_, os_realize M b hb S j⟩
  · intro n M b hb S hS j
    exact os_realize M b hb S j
