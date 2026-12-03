import OMAStatements.S_arxiv_2204_13202

theorem finite_coeff_field (k K A ι : Type*) [Field k] [Field K] [Algebra k K] [Ring A] [Algebra K A] [Fintype ι] (b : Module.Basis ι K A) (S : Finset A) : ∃ F : IntermediateField k K, F.FG ∧ (∀ i, b.repr (1 : A) i ∈ F) ∧ (∀ i j h, b.repr (b i * b j) h ∈ F) ∧ (∀ s ∈ S, ∀ h, b.repr s h ∈ F) := by
  classical
  let T : Finset A := insert 1 (S ∪ Finset.univ.image (fun p : ι × ι => b p.1 * b p.2))
  let C := (T ×ˢ (Finset.univ : Finset ι)).image (fun p => b.repr p.1 p.2)
  refine ⟨IntermediateField.adjoin k (C : Set K), ⟨C, rfl⟩, ?_⟩
  have hc (a : A) (ha : a ∈ T) (i : ι) : b.repr a i ∈ IntermediateField.adjoin k (C : Set K) := by
    apply IntermediateField.subset_adjoin
    exact Finset.mem_image.mpr ⟨(a,i), Finset.mem_product.mpr ⟨ha, Finset.mem_univ i⟩, rfl⟩
  refine ⟨hc 1 (by simp [T]), fun i j => hc _ ?_, fun s hs => hc s (by simp [T,hs])⟩
  apply Finset.mem_insert_of_mem
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩)

theorem fg_adjoin_finset' (k K : Type*) [Field k] [Field K] [Algebra k K]
    (t : Finset K) : (IntermediateField.adjoin k (t : Set K)).FG := by
  exact IntermediateField.fg_adjoin_finset t

open scoped TensorProduct

noncomputable def descentHom {k K A : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra K A]
    (F : IntermediateField k K) (B : Subalgebra F A) : (K ⊗[F] B) →ₐ[K] A :=
  Algebra.TensorProduct.lift (Algebra.ofId K A) B.val (fun r a => Algebra.commutes r (a : A))

theorem mem_coeff_span {k K A ι : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra K A] [Fintype ι] (b : Module.Basis ι K A) (F : IntermediateField k K) (a : A) (ha : ∀ i, b.repr a i ∈ F) : a ∈ Submodule.span F (Set.range b) := by
  classical
  rw [← b.sum_repr a]
  apply Submodule.sum_mem
  intro i _
  exact (Submodule.span F (Set.range b)).smul_mem (⟨_, ha i⟩ : F) (Submodule.subset_span (Set.mem_range_self i))

theorem mul_coeff_span {k K A ι : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra K A] [Fintype ι] (b : Module.Basis ι K A) (F : IntermediateField k K) (hm : ∀ i j h, b.repr (b i * b j) h ∈ F) {x y : A} (hx : x ∈ Submodule.span F (Set.range b)) (hy : y ∈ Submodule.span F (Set.range b)) : x*y ∈ Submodule.span F (Set.range b) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem a c ha hc => obtain ⟨i,rfl⟩ := ha; obtain ⟨j,rfl⟩ := hc; exact mem_coeff_span b F _ (hm i j)
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h1 h2 => simpa [add_mul] using Submodule.add_mem _ h1 h2
  | add_right _ _ _ _ _ _ h1 h2 => simpa [mul_add] using Submodule.add_mem _ h1 h2
  | smul_left r _ _ _ _ h => simpa [smul_mul_assoc] using Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => simpa [mul_smul_comm] using Submodule.smul_mem _ r h

section
open scoped TensorProduct
theorem descentHom_tmul {k K A : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra K A]
    (F : IntermediateField k K) (B : Subalgebra F A) (r : K) (a : B) : descentHom F B (r ⊗ₜ[F] a) = r • (a : A) := by
  simp [descentHom, Algebra.smul_def]
  first | ((try norm_cast) <;> (try push_cast) <;> (first | (assumption; done) | (rfl; done) | (exact le_rfl; done) | (gcongr; done) | (omega; done) | (linarith; done) | (nlinarith; done) | (positivity; done) | (ring; done) | (norm_num; done) | (grind; done)); done) | (gcongr <;> (first | (assumption; done) | (rfl; done) | (exact le_rfl; done) | (gcongr; done) | (omega; done) | (linarith; done) | (nlinarith; done) | (positivity; done) | (ring; done) | (norm_num; done) | (grind; done)); done) | (exact_mod_cast (by first | (assumption; done) | (simp_all; done) | (omega; done) | (linarith; done)); done)
end

theorem span_mul_closed {k K A ι : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra K A] [Fintype ι] (b : Module.Basis ι K A) (F : IntermediateField k K) (hm : ∀ i j h, b.repr (b i * b j) h ∈ F) : ∀ {x y : A}, x ∈ Submodule.span F (Set.range b) → y ∈ Submodule.span F (Set.range b) → x*y ∈ Submodule.span F (Set.range b) := by
  intro x y hx hy
  exact mul_coeff_span b F hm hx hy

noncomputable def algEquiv_of_bijective {k K A B : Type*} [CommSemiring k] [CommSemiring K] [CommSemiring A] [CommSemiring B]
    [Algebra k K] [Algebra K A] [Algebra K B] [Algebra k A] [Algebra k B]
    [IsScalarTower k K A] [IsScalarTower k K B]
    (f : A →ₐ[K] B) (hf : Function.Bijective f) : A ≃ₐ[K] B :=
  AlgEquiv.ofBijective f hf

theorem basis_baseChange_tmul {R S M ι : Type*} [CommSemiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [Algebra R S] [Module S (TensorProduct R S M)]
    (c : Module.Basis ι R M) (i : ι) :
    (Module.Basis.baseChange S c) i = 1 ⊗ₜ[R] c i := by
  exact Module.Basis.baseChange_apply S c i

theorem tensor_pure_smul {k K A : Type*} [Field k] [Field K] [Algebra k K]
    [Ring A] [Algebra K A] (F : IntermediateField k K) (B : Subalgebra F A)
    (x : K) (a : B) : x • (a : A) = (algebraMap K A x) * (a : A) := by
  rw [Algebra.smul_def]

lemma tensor_basis_baseChange_eq {R S M ι : Type*} [CommSemiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [Algebra R S]
    (c : Module.Basis ι R M) (i : ι) :
    (Module.Basis.baseChange S c) i = 1 ⊗ₜ[R] c i := by
  exact basis_baseChange_tmul c i

lemma descent_bij {k K A ι : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra K A] (F : IntermediateField k K) (B : Subalgebra F A) (b : Module.Basis ι K A) (c : Module.Basis ι F B) (hc : ∀ i, (c i : A) = b i) : Function.Bijective (descentHom F B) := by
  let d := c.baseChange K
  let e := d.equiv b (Equiv.refl ι)
  have he : (descentHom F B).toLinearMap = e.toLinearMap := by
    apply d.ext
    intro i
    change descentHom F B (d i) = (d.equiv b (Equiv.refl ι)) (d i)
    rw [Module.Basis.equiv_apply]
    simp [d, Module.Basis.baseChange_apply, descentHom_tmul, hc]
  change Function.Bijective (descentHom F B).toLinearMap
  rw [he]
  exact e.bijective

lemma restrict_coe' {k K A ι : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra K A] (b : Module.Basis ι K A) (F : IntermediateField k K) [Module.IsTorsionFree F K] (i : ι) : ((b.restrictScalars F) i : A) = b i := by
  simp [Module.Basis.restrictScalars, Module.Basis.span, Module.Basis.mk_apply]

def spanAsAlg {F A : Type*} [Field F] [Ring A] [Algebra F A] (P : Submodule F A) (h1 : (1:A) ∈ P) (hm : ∀ {x y : A}, x ∈ P → y ∈ P → x*y ∈ P) : Subalgebra F A where
  carrier := P
  zero_mem' := P.zero_mem
  add_mem' := P.add_mem
  one_mem' := h1
  mul_mem' := hm
  algebraMap_mem' r := by simpa [Algebra.smul_def] using P.smul_mem r h1

theorem intermediate_tf {k K : Type*} [Field k] [Field K] [Algebra k K] (F : IntermediateField k K) : Module.IsTorsionFree F K := by
  constructor
  intro r hr x y h
  change (r : K) * x = r * y at h
  exact mul_left_cancel₀ (by exact_mod_cast hr.ne_zero) h

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13202.main := by
  classical
  intro k K A _ _ _ _ _ _ S
  let b := Module.finBasis K A
  obtain ⟨F, hFG, h1, hmul, hS⟩ := finite_coeff_field k K A _ b S
  letI : Module.IsTorsionFree F K := intermediate_tf F
  let P : Submodule F A := Submodule.span F (Set.range b)
  let B : Subalgebra F A := spanAsAlg P (mem_coeff_span b F (1 : A) h1) (by
    intro x y hx hy
    exact span_mul_closed b F hmul hx hy)
  let c : Module.Basis (Fin (Module.finrank K A)) F B := b.restrictScalars F
  refine ⟨F, hFG, B, ?_, ?_⟩
  · intro s hs
    exact mem_coeff_span b F s (hS s hs)
  · have hc (i) : (c i : A) = b i := restrict_coe' b F i
    refine ⟨AlgEquiv.ofBijective (descentHom F B) (descent_bij F B b c hc), ?_⟩
    intro x a
    exact descentHom_tmul F B x a
