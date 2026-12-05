import OMAStatements.S_mo_282974

namespace OMA.S_mo_282974
open MvPolynomial

-- The coordinate axes have one independent pure power per axis in positive degree.
lemma single_part {N : ℕ} {a b : Fin (N + 1) →₀ ℕ} {i : Fin (N + 1)} {n : ℕ}
    (h : a + b = Finsupp.single i n) : b = Finsupp.single i (b i) := by
  ext j
  by_cases hij : i = j
  · subst j
    simp
  · have hj := DFunLike.congr_fun h j
    simp [Ne.symm hij] at hj ⊢
    omega

def axesIdeal (N : ℕ) : Ideal (MvPolynomial (Fin (N + 1)) ℚ) where
  carrier := {p | ∀ i n, p.coeff (Finsupp.single i n) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i n
    change ∀ i n, a.coeff (Finsupp.single i n) = 0 at ha
    change ∀ i n, b.coeff (Finsupp.single i n) = 0 at hb
    rw [coeff_add, ha, hb, add_zero]
  smul_mem' := by
    classical
    intro a b hb i n
    change (a * b).coeff (Finsupp.single i n) = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro t ht
    have he := single_part (Finset.HasAntidiagonal.mem_antidiagonal.mp ht)
    change ∀ i n, b.coeff (Finsupp.single i n) = 0 at hb
    rw [he, hb, mul_zero]

lemma axes_homogeneous (N : ℕ) :
    letI := (MvPolynomial.gradedAlgebra (σ := Fin (N + 1)) (R := ℚ))
    Ideal.IsHomogeneous (homogeneousSubmodule (Fin (N + 1)) ℚ) (axesIdeal N) := by
  letI := (MvPolynomial.gradedAlgebra (σ := Fin (N + 1)) (R := ℚ))
  intro n p hp
  change ∀ i k, ((GradedAlgebra.proj (homogeneousSubmodule (Fin (N + 1)) ℚ) n) p).coeff (Finsupp.single i k) = 0
  intro i k
  change ∀ i k, p.coeff (Finsupp.single i k) = 0 at hp
  rw [GradedAlgebra.proj_apply]
  have h := congrArg (coeff (Finsupp.single i k)) (MvPolynomial.decomposition.decompose'_apply p n)
  exact h.trans (by simp [coeff_homogeneousComponent, hp])

abbrev axesHom (N n : ℕ) := homogeneousSubmodule (Fin (N + 1)) ℚ n

noncomputable def axesCoeff (N n : ℕ) : ↥(axesHom N n) →ₗ[ℚ] (Fin (N + 1) → ℚ) where
  toFun p i := p.val.coeff (Finsupp.single i n)
  map_add' p q := by ext i; apply coeff_add
  map_smul' r p := by ext i; apply coeff_smul

lemma axes_surj (N n : ℕ) (hn : n ≠ 0) : Function.Surjective (axesCoeff N n) := by
  classical
  intro v
  let f (i : Fin (N + 1)) : ↥(axesHom N n) := ⟨(monomial (Finsupp.single i n)) (v i),
    isHomogeneous_monomial _ (by simp)⟩
  refine ⟨∑ i, f i, ?_⟩
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply]
  have hd : axesCoeff N n (f j) j = v j := by
    change (monomial (Finsupp.single j n) (v j)).coeff (Finsupp.single j n) = _
    simp
  rw [← hd]
  apply Finset.sum_eq_single j
  · intro i hi hij
    change (monomial (Finsupp.single i n) (v i)).coeff (Finsupp.single j n) = 0
    have h : Finsupp.single i n ≠ Finsupp.single j n := by
      intro h
      have hi := DFunLike.congr_fun h i
      simp [hij, hn] at hi
    simp [coeff_monomial, h]
  · simp

lemma axes_finrank (N n : ℕ) (hn : n ≠ 0) : hilbertFunction (axesIdeal N) n = N + 1 := by
  let P := Submodule.restrictScalars ℚ (axesIdeal N)
  let q := P.mkQ.domRestrict (axesHom N n)
  have hk : LinearMap.ker q = LinearMap.ker (axesCoeff N n) := by
    ext x
    simp only [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := P) x.val = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    change (∀ i k, x.val.coeff (Finsupp.single i k) = 0) ↔ axesCoeff N n x = 0
    constructor
    · intro h
      funext i
      exact h i n
    · intro h i k
      by_cases hkn : k = n
      · subst k
        exact congrFun h i
      · have hx : x.val.IsHomogeneous n := x.property
        exact hx.coeff_eq_zero (by simpa)
  have hr : LinearMap.range q = Submodule.map P.mkQ (axesHom N n) := by
    ext x
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  unfold hilbertFunction
  change Module.finrank ℚ ↥(Submodule.map P.mkQ (axesHom N n)) = _
  rw [← hr, ← q.quotKerEquivRange.finrank_eq, hk,
    (LinearMap.quotKerEquivOfSurjective (axesCoeff N n) (axes_surj N n hn)).finrank_eq]
  simp

lemma constant_hp (m : ℕ) (hm : 0 < m) : IsNonzeroHilbertPolynomial (Polynomial.C (m : ℚ)) := by
  cases m with
  | zero => omega
  | succ N =>
    refine ⟨Polynomial.C_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero N), N, axesIdeal N, axes_homogeneous N, 1, ?_⟩
    intro n hn
    rw [Polynomial.eval_C, axes_finrank N n (by omega)]

-- The bar equations are linear relations among finitely supported chains.
abbrev K := ZMod 2
abbrev V := (G × G) →₀ K
abbrev W := G →₀ K
abbrev Trip := {t : G × G × G // t.2.2.val = t.1.val * t.2.1.val}
abbrev T := Trip →₀ K

noncomputable def freeMap {ι M : Type} [AddCommGroup M] [Module K M] (f : ι → M) : (ι →₀ K) →ₗ[K] M :=
  Finsupp.lsum K (fun i => LinearMap.toSpanSingleton K M (f i))

@[simp] lemma freeMap_single {ι M : Type} [AddCommGroup M] [Module K M] (f : ι → M) (i : ι) (r : K) :
    freeMap f (Finsupp.single i r) = r • f i := by simp [freeMap]

lemma free_ext {ι M : Type} [AddCommGroup M] [Module K M]
    {f g : (ι →₀ K) →ₗ[K] M} (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro i r
  rw [← Finsupp.smul_single_one, map_smul, map_smul, h]

noncomputable def e (x y : G) : V := Finsupp.single (x,y) 1

noncomputable def w (x : G) : W := by
  classical
  exact if x.val = 1 then 0 else Finsupp.single x 1

noncomputable def g : T →ₗ[K] V := freeMap fun t => e t.val.1 t.val.2.1
noncomputable def d : T →ₗ[K] W := freeMap fun t => w t.val.1 + w t.val.2.1 - w t.val.2.2

inductive Rel : V → Prop
  | norm (x y : G) (h : x.val = 1 ∨ y.val = 1) : Rel (e x y)
  | assoc (x y z u v : G) (hu : u.val = x.val * y.val) (hv : v.val = y.val * z.val) :
      Rel (e x y + e u z - (e y z + e x v))

noncomputable def pairLift (f : G → G → K) : V →ₗ[K] K := freeMap fun t => f t.1 t.2

@[simp] lemma pairLift_e (f : G → G → K) (x y : G) : pairLift f (e x y) = f x y := by simp [pairLift, e]

noncomputable abbrev R := Submodule.span K {a : V | Rel a}

lemma cocycle_iff (f : G → G → K) : f ∈ cocycles ↔ R ≤ LinearMap.ker (pairLift f) := by
  rw [Submodule.span_le]
  constructor
  · rintro ⟨h1,h2⟩ a ha
    change Rel a at ha
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    cases ha with
    | norm x y h => simpa using h1 x y h
    | assoc x y z u v hu hv => simpa [sub_eq_zero] using h2 x y z u v hu hv
  · intro h
    constructor
    · intro x y hxy
      have h0 := LinearMap.mem_ker.mp (h (Rel.norm x y hxy))
      simpa using h0
    · intro x y z u v hu hv
      have h0 := LinearMap.mem_ker.mp (h (Rel.assoc x y z u v hu hv))
      simpa [sub_eq_zero] using h0

noncomputable def cocycleFun (f : ↥cocycles) : (V ⧸ R) →ₗ[K] K :=
  R.liftQ (pairLift f.val) ((cocycle_iff _).mp f.property)

@[simp] lemma cocycleFun_mk (f : ↥cocycles) (v : V) : cocycleFun f (R.mkQ v) = pairLift f.val v := rfl

noncomputable abbrev D := LinearMap.ker d
noncomputable def hmap : D →ₗ[K] (V ⧸ R) := (R.mkQ.comp g).domRestrict D
noncomputable abbrev H := LinearMap.range hmap

noncomputable def ev : ↥cocycles →+ (H →ₗ[K] K) where
  toFun f := (cocycleFun f).domRestrict H
  map_zero' := by
    ext x
    obtain ⟨v,hv⟩ := R.mkQ_surjective x.val
    change cocycleFun 0 x.val = 0
    rw [← hv, cocycleFun_mk]
    have h : pairLift (0 : ↥cocycles).val = 0 := by
      apply free_ext
      rintro ⟨a,b⟩
      change pairLift (0 : ↥cocycles).val (e a b) = 0
      rw [pairLift_e]
      rfl
    rw [h]; rfl
  map_add' f f' := by
    ext x
    obtain ⟨v,hv⟩ := R.mkQ_surjective x.val
    change cocycleFun (f + f') x.val = cocycleFun f x.val + cocycleFun f' x.val
    rw [← hv, cocycleFun_mk, cocycleFun_mk, cocycleFun_mk]
    have h : pairLift (f + f').val = pairLift f.val + pairLift f'.val := by
      apply free_ext
      rintro ⟨a,b⟩
      change pairLift (f + f').val (e a b) = (pairLift f.val + pairLift f'.val) (e a b)
      simp only [LinearMap.add_apply, pairLift_e]
      rfl
    rw [h]
    rfl

lemma ev_apply (f : ↥cocycles) (t : D) :
    ev f ⟨hmap t, ⟨t, rfl⟩⟩ = pairLift f.val (g t.val) := rfl

lemma extend_lin {M : Type} [AddCommGroup M] [Module K M] (P : Submodule K M) (b : P →ₗ[K] K) :
    ∃ B : M →ₗ[K] K, ∀ x : P, B x.val = b x := by
  obtain ⟨Q,hQ⟩ := P.exists_isCompl
  exact ⟨b.comp (P.projectionOnto Q hQ), fun x => by simp⟩

lemma ev_surj : Function.Surjective ev := by
  intro b
  obtain ⟨B,hB⟩ := extend_lin H b
  let f (x y : G) := B (R.mkQ (e x y))
  have hf : pairLift f = B.comp R.mkQ := by
    apply free_ext
    rintro ⟨x,y⟩
    exact pairLift_e f x y
  have hc : f ∈ cocycles := (cocycle_iff _).mpr (by
    intro a ha
    simp [hf, (Submodule.Quotient.mk_eq_zero R).mpr ha])
  refine ⟨⟨f,hc⟩, ?_⟩
  ext x
  obtain ⟨v,hv⟩ := R.mkQ_surjective x.val
  change cocycleFun ⟨f,hc⟩ x.val = b x
  rw [← hv, cocycleFun_mk]
  change pairLift f v = _
  rw [hf]
  change B (R.mkQ v) = b x
  rw [hv, hB]

lemma factor_lin (a : T →ₗ[K] K) (ha : D ≤ LinearMap.ker a) :
    ∃ b : W →ₗ[K] K, a = b.comp d := by
  let b₀ := (D.liftQ a ha).comp d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨b,hb⟩ := extend_lin (LinearMap.range d) b₀
  refine ⟨b, ?_⟩
  apply LinearMap.ext
  intro t
  change a t = b (d t)
  rw [hb ⟨d t, ⟨t,rfl⟩⟩]
  change a t = (D.liftQ a ha) (d.quotKerEquivRange.symm (d.quotKerEquivRange (D.mkQ t)))
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma ev_ker : AddMonoidHom.ker ev = coboundaries := by
  classical
  ext f
  change ev f = 0 ↔ _
  constructor
  · intro hf
    have hk : D ≤ LinearMap.ker ((pairLift f.val).comp g) := by
      intro t ht
      have hh := DFunLike.congr_fun hf (⟨hmap ⟨t,ht⟩, ⟨⟨t,ht⟩, rfl⟩⟩ : H)
      exact hh
    obtain ⟨b,hb⟩ := factor_lin ((pairLift f.val).comp g) hk
    refine ⟨fun x => b (w x), fun x hx => by simp [w, hx], ?_⟩
    intro x y u hu
    have hh := DFunLike.congr_fun hb (Finsupp.single (⟨(x,y,u), hu⟩ : Trip) 1)
    simpa [g, d] using hh
  · rintro ⟨b,hb₁,hb₂⟩
    let B : W →ₗ[K] K := freeMap b
    have hB (x : G) : B (w x) = b x := by
      by_cases hx : x.val = 1
      · simp [w, hx, hb₁ x hx]
      · simp [w, hx, B]
    have he : (pairLift f.val).comp g = B.comp d := by
      apply free_ext
      rintro ⟨⟨x,y,u⟩,hu⟩
      simpa [g, d, hB] using hb₂ x y u hu
    ext x
    rcases x with ⟨_,⟨t,rfl⟩⟩
    rw [ev_apply]
    change ((pairLift f.val).comp g) t.val = 0
    rw [he]
    change B (d t.val) = 0
    simp [LinearMap.mem_ker.mp t.property]

lemma ev_equiv : Nonempty ((↥cocycles ⧸ coboundaries) ≃+ (H →ₗ[K] K)) := by
  rw [← ev_ker]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective ev ev_surj⟩

-- Cup products of prime valuations separate antisymmetric chains of constants.
abbrev Pr := {p : ℕ // p.Prime}

noncomputable def primes : ℕ ↪ Pr := by
  letI : Infinite Pr := Nat.infinite_setOfPred_prime.to_subtype
  exact Infinite.natEmbedding Pr

noncomputable def ord (p : Pr) (x : G) : K := (padicValRat p.val x.val.leadingCoeff : ℤ)

lemma ord_one (p : Pr) (x : G) (hx : x.val = 1) : ord p x = 0 := by
  simp [ord, hx]

lemma ord_mul (p : Pr) (x y u : G) (hu : u.val = x.val * y.val) :
    ord p u = ord p x + ord p y := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  unfold ord
  rw [hu, Polynomial.leadingCoeff_mul, padicValRat.mul
    (Polynomial.leadingCoeff_ne_zero.mpr x.property.1)
    (Polynomial.leadingCoeff_ne_zero.mpr y.property.1), Int.cast_add]

noncomputable def cup (p q : Pr) : ↥cocycles := by
  refine ⟨fun x y => ord p x * ord q y, ?_, ?_⟩
  · intro x y h
    rcases h with hx | hy
    · simp [ord_one _ _ hx]
    · simp [ord_one _ _ hy]
  · intro x y z u v hu hv
    change ord p x * ord q y + ord p u * ord q z = ord p y * ord q z + ord p x * ord q v
    rw [ord_mul p x y u hu, ord_mul q y z v hv]
    ring

noncomputable def constantG (m : ℕ) (hm : 0 < m) : G := ⟨Polynomial.C (m : ℚ), constant_hp m hm⟩

noncomputable def primeG (p : Pr) : G := constantG p.val p.property.pos

lemma ord_prime (p q : Pr) : ord p (primeG q) = if p = q then 1 else 0 := by
  classical
  unfold ord
  change (padicValRat p.val (Polynomial.C (q.val : ℚ)).leadingCoeff : K) = _
  rw [Polynomial.leadingCoeff_C]
  by_cases h : p = q
  · subst q
    simp [padicValRat.self p.property.one_lt]
  · rw [if_neg h, padicValRat.of_nat]
    have hnd : ¬ p.val ∣ q.val := by
      intro hd
      apply h
      apply Subtype.ext
      exact (q.property.eq_one_or_self_of_dvd _ hd).resolve_left p.property.ne_one
    simp [padicValNat.eq_zero_of_not_dvd hnd]

noncomputable def primeProd (p q : Pr) : G := constantG (p.val * q.val) (Nat.mul_pos p.property.pos q.property.pos)

lemma primeProd_eq (p q : Pr) : (primeProd p q).val = (primeG p).val * (primeG q).val := by
  change Polynomial.C (((p.val * q.val : ℕ)) : ℚ) = Polynomial.C (p.val : ℚ) * Polynomial.C (q.val : ℚ)
  rw [Nat.cast_mul, map_mul]

noncomputable def primeDiff (p q : Pr) : D := by
  let t : Trip := ⟨(primeG p, primeG q, primeProd p q), primeProd_eq p q⟩
  let t' : Trip := ⟨(primeG q, primeG p, primeProd p q), (primeProd_eq p q).trans (mul_comm _ _)⟩
  refine ⟨Finsupp.single t 1 - Finsupp.single t' 1, LinearMap.mem_ker.mpr ?_⟩
  simp [d, t, t', add_comm]

noncomputable def primeCycle (p q : Pr) : H := ⟨hmap (primeDiff p q), ⟨primeDiff p q, rfl⟩⟩

lemma primeCup_eval (p q r s : Pr) : ev (cup p q) (primeCycle r s) =
    ord p (primeG r) * ord q (primeG s) - ord p (primeG s) * ord q (primeG r) := by
  rw [primeCycle, ev_apply]
  simp [primeDiff, g, cup]

lemma infinite_H : Infinite H := by
  classical
  apply Infinite.of_injective (fun n : ℕ => primeCycle (primes 0) (primes (n + 1)))
  intro n m h
  have hn : primes 0 ≠ primes (n + 1) := fun he => by have hh := primes.injective he; omega
  have hm : primes 0 ≠ primes (m + 1) := fun he => by have hh := primes.injective he; omega
  have he := congrArg (fun x : H => ev (cup (primes 0) (primes (n + 1))) x) h
  simp only [primeCup_eval, ord_prime, if_neg hn, if_neg hm, zero_mul, sub_zero] at he
  by_contra hnm
  have hne : primes (n + 1) ≠ primes (m + 1) := fun he => by have hh := primes.injective he; omega
  simp [hne] at he

lemma count_finsupp {ι M : Type} [Zero M] [Countable ι] [Countable M] : Countable (ι →₀ M) :=
  (Finsupp.graph_injective ι M).countable

lemma count_poly : Countable (Polynomial ℚ) := by
  have : Countable (ℕ →₀ ℚ) := count_finsupp
  apply Function.Injective.countable (f := fun p : Polynomial ℚ => p.toFinsupp.coeff)
  intro p q h
  exact Polynomial.toFinsupp_injective (by cases hp : p.toFinsupp; cases hq : q.toFinsupp; congr; simpa [hp, hq] using h)

lemma count_H : Countable H := by
  have : Countable (Polynomial ℚ) := count_poly
  have : Countable G := inferInstance
  have : Countable V := count_finsupp
  have : Countable (V ⧸ R) := R.mkQ_surjective.countable
  infer_instance

lemma dual_nat {A : Type} [AddCommGroup A] [Module K A] [Infinite A] [Countable A] :
    Nonempty ((A →ₗ[K] K) ≃+ (ℕ → K)) := by
  let b := Module.Free.chooseBasis K A
  let I := Module.Free.ChooseBasisIndex K A
  have : Countable I := b.injective.countable
  have : Infinite I := by
    by_contra! h
    have : Finite I := h
    letI := Fintype.ofFinite I
    have : Finite A := Finite.of_injective b.equivFun b.equivFun.injective
    exact not_finite A
  obtain ⟨i⟩ : Nonempty (I ≃ ℕ) := nonempty_equiv_of_countable
  let c : Module.Basis ℕ K A := b.reindex i
  exact ⟨(c.constr K).symm.toAddEquiv⟩

end OMA.S_mo_282974

open OMA.S_mo_282974

theorem OMA.solution : type_of% @OMA.S_mo_282974.main := by
  have : Countable H := count_H
  have : Infinite H := infinite_H
  obtain ⟨a⟩ := ev_equiv
  obtain ⟨b⟩ := dual_nat (A := H)
  exact ⟨a.trans b⟩
