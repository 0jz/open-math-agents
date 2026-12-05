import OMAStatements.S_mo_330438

namespace OMA.S_mo_330438

lemma poisson_iff_identities {k P : Type*} [Field k] [CommRing P] [Algebra k P]
    (b : P →ₗ[k] P →ₗ[k] P) :
    IsPoissonBracket b ↔ (∀ a, b a a = 0) ∧
      (∀ a c d, b a (b c d) = b (b a c) d + b c (b a d)) ∧
      (∀ a c d, b a (c * d) = b a c * d + c * b a d) := by
  constructor
  · rintro ⟨⟨L, hL, hbr⟩, hm⟩
    have h0 : @OfNat.ofNat P 0 (@Zero.toOfNat0 P L.toZero) = (0 : P) :=
      congrArg (fun G : AddCommGroup P => @OfNat.ofNat P 0 (@Zero.toOfNat0 P G.toZero)) hL
    have hadd (p q : P) : @Add.add P L.toAdd p q = p + q :=
      congrArg (fun G : AddCommGroup P => @Add.add P G.toAdd p q) hL
    refine ⟨fun a => ?_, fun a c d => ?_, hm⟩
    · simpa only [hbr, h0] using @LieRing.lie_self P L a
    · have hh := @LieRing.leibniz_lie P L a c d
      simp only [hbr] at hh
      change b a (b c d) = @Add.add P L.toAdd (b (b a c) d) (b c (b a d)) at hh
      rwa [hadd] at hh
  · rintro ⟨hs, hj, hm⟩
    let L : LieRing P :=
      { (inferInstance : AddCommGroup P) with
        bracket := fun a c => b a c
        add_lie := fun a c d => by rw [map_add]; rfl
        lie_add := fun a c d => map_add (b a) c d
        lie_self := hs
        leibniz_lie := hj }
    exact ⟨⟨L, rfl, fun _ _ => rfl⟩, hm⟩

lemma descend_bracket {k P Q : Type*} [Field k] [CommRing P] [Algebra k P]
    [CommRing Q] [Algebra k Q] (b : P →ₗ[k] P →ₗ[k] P) (hb : IsPoissonBracket b)
    (f : P →ₐ[k] Q) (hf : Function.Surjective f)
    (h : ∀ a a' c c', f a = f a' → f c = f c' → f (b a c) = f (b a' c')) :
    ∃ d : Q →ₗ[k] Q →ₗ[k] Q, IsPoissonBracket d ∧ ∀ a c, f (b a c) = d (f a) (f c) := by
  classical
  let s : Q → P := fun q => (hf q).choose
  have hs : ∀ q, f (s q) = q := fun q => (hf q).choose_spec
  let D : Q → Q → Q := fun a c => f (b (s a) (s c))
  have hD (a c : P) : D (f a) (f c) = f (b a c) := h _ _ _ _ (hs _) (hs _)
  let d : Q →ₗ[k] Q →ₗ[k] Q :=
    { toFun := fun a =>
        { toFun := D a
          map_add' := by
            intro x y
            obtain ⟨a, rfl⟩ := hf a
            obtain ⟨x, rfl⟩ := hf x
            obtain ⟨y, rfl⟩ := hf y
            rw [← map_add, hD, hD, hD, map_add, map_add]
          map_smul' := by
            intro t x
            obtain ⟨a, rfl⟩ := hf a
            obtain ⟨x, rfl⟩ := hf x
            change D (f a) (t • f x) = t • D (f a) (f x)
            rw [← map_smul f, hD, hD, map_smul, map_smul f] }
      map_add' := by
        intro x y
        ext z
        obtain ⟨x, rfl⟩ := hf x
        obtain ⟨y, rfl⟩ := hf y
        obtain ⟨z, rfl⟩ := hf z
        change D (f x + f y) (f z) = D (f x) (f z) + D (f y) (f z)
        rw [← map_add, hD, hD, hD, map_add, LinearMap.add_apply, map_add]
      map_smul' := by
        intro t x
        ext z
        obtain ⟨x, rfl⟩ := hf x
        obtain ⟨z, rfl⟩ := hf z
        change D (t • f x) (f z) = t • D (f x) (f z)
        rw [← map_smul f, hD, hD, map_smul, LinearMap.smul_apply, map_smul f] }
  have hd (a c : P) : d (f a) (f c) = f (b a c) := hD a c
  refine ⟨d, (poisson_iff_identities d).2 ?_, fun a c => (hd a c).symm⟩
  obtain ⟨ha, hj, hm⟩ := (poisson_iff_identities b).1 hb
  refine ⟨?_, ?_, ?_⟩
  · intro a
    obtain ⟨a, rfl⟩ := hf a
    rw [hd, ha, map_zero]
  · intro a c e
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨c, rfl⟩ := hf c
    obtain ⟨e, rfl⟩ := hf e
    simp only [hd]
    rw [hj a c e, map_add]
  · intro a c e
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨c, rfl⟩ := hf c
    obtain ⟨e, rfl⟩ := hf e
    rw [← map_mul, hd, hd, hd, hm, map_add, map_mul, map_mul]

lemma bracket_scalar {k Q : Type*} [Field k] [CommRing Q] [Algebra k Q]
    (d : Q →ₗ[k] Q →ₗ[k] Q) (hd : IsPoissonBracket d) (a : Q) (t : k) :
    d a (algebraMap k Q t) = 0 := by
  have h := hd.2 a 1 1
  simp only [mul_one, one_mul] at h
  have hz : d a 1 = 0 := by
    apply add_left_cancel (a := d a 1)
    simpa only [add_zero] using h.symm
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hz, smul_zero]

universe u v

lemma quotient_is_field {k : Type u} {P : Type v} [Field k] [CommRing P] [Algebra k P]
    {n : ℕ} (x : Fin n → P) (b : P →ₗ[k] P →ₗ[k] P)
    (hb : IsPoissonBracket b) (hfree : IsFreePoisson b x) :
    let I := poissonSpan b (Set.range x)
    ∃ e : (P ⧸ I) ≃ₐ[k] k, ∀ a c : P, e (Ideal.Quotient.mk I (b a c)) = 0 := by
  let I := poissonSpan b (Set.range x)
  change ∃ e : (P ⧸ I) ≃ₐ[k] k, ∀ a c : P, e (Ideal.Quotient.mk I (b a c)) = 0
  have hI (a : P) : a ∈ I ↔ ∀ J : Ideal P, Set.range x ⊆ (J : Set P) →
      (∀ a c : P, c ∈ J → b a c ∈ J) → a ∈ J := by
    simp only [I, poissonSpan, Ideal.mem_sInf, Set.mem_ofPred_eq, and_imp]
  have hx (i : Fin n) : x i ∈ I := (hI _).2 fun J hs _ => hs ⟨i, rfl⟩
  have hclosed (a c : P) (hc : c ∈ I) : b a c ∈ I :=
    (hI _).2 fun J hs hJ => hJ a c ((hI _).1 hc J hs hJ)
  have hskew (a c : P) : b a c = -b c a := by
    have ha := ((poisson_iff_identities b).1 hb).1
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_comm]
    simpa only [map_add, LinearMap.add_apply, ha, zero_add, add_zero] using ha (a + c)
  let q := Ideal.Quotient.mkₐ k I
  let U := ULift.{u} (P ⧸ I)
  let up : (P ⧸ I) ≃ₐ[k] U := ULift.algEquiv.symm
  let f : P →ₐ[k] U := up.toAlgHom.comp q
  have hf : Function.Surjective f := up.surjective.comp (Ideal.Quotient.mkₐ_surjective k I)
  have hfzero (a : P) : f a = 0 ↔ a ∈ I := by
    have hup : up 0 = 0 := map_zero up
    change up (q a) = 0 ↔ a ∈ I
    rw [← hup, up.injective.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hcong (a a' c c' : P) (ha : f a = f a') (hc : f c = f c') :
      f (b a c) = f (b a' c') := by
    have ha' : a - a' ∈ I := (hfzero _).1 (by rw [map_sub, ha, sub_self])
    have hc' : c - c' ∈ I := (hfzero _).1 (by rw [map_sub, hc, sub_self])
    have h₁ : b (a - a') c ∈ I := by
      rw [hskew]
      exact I.neg_mem (hclosed _ _ ha')
    have h₂ : b a' (c - c') ∈ I := hclosed _ _ hc'
    have h₃ := I.add_mem h₁ h₂
    rw [map_sub, LinearMap.sub_apply, map_sub, sub_add_sub_cancel] at h₃
    simpa only [map_sub, sub_eq_zero] using (hfzero _).2 h₃
  obtain ⟨d, hd, hfd⟩ := descend_bracket b hb f hf hcong
  let K := ULift.{v} k
  have hzero : IsPoissonBracket (0 : K →ₗ[k] K →ₗ[k] K) :=
    (poisson_iff_identities _).2 (by simp)
  obtain ⟨g, ⟨hgx, hgb⟩, _⟩ := hfree K 0 hzero (fun _ => 0)
  let eps : P →ₐ[k] k := (ULift.algEquiv : K ≃ₐ[k] k).toAlgHom.comp g
  have hepsx (i : Fin n) : eps (x i) = 0 := by simp [eps, hgx]
  have hepsb (a c : P) : eps (b a c) = 0 := by simp [eps, hgb]
  have hker (a : P) (ha : a ∈ I) : eps a = 0 := by
    exact (hI a).1 ha (RingHom.ker eps.toRingHom) (by rintro _ ⟨i, rfl⟩; exact hepsx i)
      (fun a c _ => hepsb a c)
  let j : k →ₐ[k] U := Algebra.ofId k U
  have hjx (i : Fin n) : (j.comp eps) (x i) = 0 := by simp [hepsx]
  have hjb (a c : P) : (j.comp eps) (b a c) = d ((j.comp eps) a) ((j.comp eps) c) := by
    change j (eps (b a c)) = d (j (eps a)) (algebraMap k U (eps c))
    rw [hepsb, map_zero, bracket_scalar d hd]
  obtain ⟨m, _, hm⟩ := hfree U d hd (fun _ => 0)
  have hfm : f = j.comp eps := (hm f ⟨fun i => (hfzero _).2 (hx i), hfd⟩).trans
    (hm (j.comp eps) ⟨hjx, hjb⟩).symm
  let e := Ideal.Quotient.liftₐ I eps hker
  have he (a : P) : e (Ideal.Quotient.mk I a) = eps a := rfl
  have hinj : Function.Injective e := by
    intro a c hac
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    apply up.injective
    change f a = f c
    rw [hfm]
    change j (eps a) = j (eps c)
    exact congrArg (fun t : k => j t) ((he a).symm.trans (hac.trans (he c)))
  have hsurj : Function.Surjective e := fun t => ⟨algebraMap k (P ⧸ I) t, by simp⟩
  exact ⟨AlgEquiv.ofBijective e ⟨hinj, hsurj⟩, hepsb⟩

end OMA.S_mo_330438

theorem OMA.solution : type_of% @OMA.S_mo_330438.main := by
  intro k P _ _ _ n hn x b hb hfree
  exact OMA.S_mo_330438.quotient_is_field x b hb hfree
