import OMAStatements.S_arxiv_2002_04445

open Polynomial NumberField
open scoped BigOperators
namespace OMA
abbrev CL (p : ℕ) := CyclotomicField p ℚ
abbrev CR (p : ℕ) := RingOfIntegers (CL p)
abbrev CU (p : ℕ) := (ZMod p)ˣ
instance {p : ℕ} [NeZero p] : IsCyclotomicExtension {p} ℚ (CL p) := by
  let : NeZero (p : ℚ) := ⟨by exact_mod_cast NeZero.ne p⟩
  exact CyclotomicField.isCyclotomicExtension p ℚ
noncomputable def ca {p : ℕ} [NeZero p] (u : CU p) : CL p ≃ₐ[ℚ] CL p :=
  (IsCyclotomicExtension.Rat.galEquivZMod p (CL p)).symm u
noncomputable def ra {p : ℕ} [NeZero p] (u : CU p) : CR p ≃+* CR p :=
  RingOfIntegers.mapRingEquiv (ca u).toRingEquiv
lemma ca_surj {p : ℕ} [NeZero p] : Function.Surjective (ca (p := p)) := MulEquiv.surjective _
lemma ra_mul {p : ℕ} [NeZero p] (u v : CU p) (x : CR p) : ra (u*v) x = ra u (ra v x) := by
  apply RingOfIntegers.ext
  exact DFunLike.congr_fun ((IsCyclotomicExtension.Rat.galEquivZMod p (CL p)).symm.map_mul u v) (x : CL p)
lemma ra_pow {p : ℕ} [NeZero p] {z : CL p} (hz : IsPrimitiveRoot z p) (u : CU p) :
    ra u hz.toInteger = hz.toInteger ^ (u : ZMod p).val := by
  apply RingOfIntegers.ext
  change ca u z = algebraMap (CR p) (CL p) (hz.toInteger ^ (u : ZMod p).val)
  rw [map_pow]
  have h := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p (CL p) (ca u) hz.pow_eq_one
  rw [show IsCyclotomicExtension.Rat.galEquivZMod p (CL p) (ca u) = u from MulEquiv.apply_symm_apply _ _] at h
  exact h
lemma ra_zpow {p : ℕ} [NeZero p] {z : CL p} (hz : IsPrimitiveRoot z p) (u v : CU p) :
    ra u (hz.toInteger ^ (v : ZMod p).val) = hz.toInteger ^ ((u*v : CU p) : ZMod p).val := by
  rw [← ra_pow hz v, ← ra_mul, ra_pow hz]

section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {z : CL p} (hz : IsPrimitiveRoot z p)
instance cycOne : IsCyclotomicExtension {p ^ 1} ℚ (CL p) := by rw [pow_one]; infer_instance
noncomputable def pb : PowerBasis ℤ (CR p) :=
  (show IsPrimitiveRoot z (p ^ 1) by simpa using hz).integralPowerBasisOfPrimePow
lemma pb_gen : (pb hz).gen = hz.toInteger := by unfold pb; simp
lemma min_z : minpoly ℤ hz.toInteger = cyclotomic p ℤ := by
  rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (CR p) (CL p)) (fun _ _ h => RingOfIntegers.ext h)]
  exact (cyclotomic_eq_minpoly hz (NeZero.pos p)).symm
noncomputable def red : CR p →+* ZMod p := by
  apply AlgHom.toRingHom (PowerBasis.lift (pb hz) (1 : ZMod p) ?_)
  rw [pb_gen, min_z hz, cyclotomic_prime ℤ p]
  simp
lemma red_z : red hz hz.toInteger = 1 := by
  rw [← pb_gen hz]
  exact PowerBasis.lift_gen ..
lemma red_auto (u : CU p) (x : CR p) : red hz (ra u x) = red hz x := by
  have hh : Algebra.adjoin ℤ ({hz.toInteger} : Set (CR p)) = ⊤ := by rw [← pb_gen hz, (pb hz).adjoin_gen_eq_top]
  have hx : x ∈ Algebra.adjoin ℤ ({hz.toInteger} : Set (CR p)) := by rw [hh]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = hz.toInteger := hy
    simp [ra_pow hz, red_z]
  | algebraMap n => simp
  | add a b ha hb ea eb => simp [ea, eb]
  | mul a b ha hb ea eb => simp [ea, eb]
lemma ram (u : CU p) : ∃ b : CR p, ra u (hz.toInteger-1) = (hz.toInteger-1)*b ∧ red hz b = (u : ZMod p) := by
  refine ⟨∑ i ∈ Finset.range (u : ZMod p).val, hz.toInteger^i, ?_, ?_⟩
  · rw [map_sub, map_one, ra_pow hz, mul_comm, geom_sum_mul]
  · simp [red_z]
noncomputable def tas (H : Subgroup (CU p)) : CR p := by
  classical
  letI : Fintype ↥H := Fintype.ofFinite ↥H
  exact ∑ h : H, hz.toInteger ^ ((h : CU p) : ZMod p).val
lemma tas_coe (H : Subgroup (CU p)) :
    (tas hz H : CL p) = S_arxiv_2002_04445.gaussianPeriod (Fact.out : p.Prime) H z := by
  classical
  unfold tas S_arxiv_2002_04445.gaussianPeriod
  change algebraMap (CR p) (CL p) _ = _
  rw [map_sum]
  simp only [map_pow]
  rfl
noncomputable def orb (H : Subgroup (CU p)) : (CR p)[X] := by
  classical
  letI : Fintype ↥H := Fintype.ofFinite ↥H
  exact ∏ h : H, (X - C (hz.toInteger ^ ((h : CU p) : ZMod p).val))
lemma ra_tas (H : Subgroup (CU p)) (v : H) : ra (v : CU p) (tas hz H) = tas hz H := by
  classical
  letI : Fintype ↥H := Fintype.ofFinite ↥H
  unfold tas
  rw [map_sum]
  simp_rw [ra_zpow hz]
  exact Fintype.sum_equiv (Equiv.mulLeft v) _ _ (fun _ => rfl)
lemma ra_orb (H : Subgroup (CU p)) (v : H) : (orb hz H).map (ra (v : CU p)).toRingHom = orb hz H := by
  classical
  letI : Fintype ↥H := Fintype.ofFinite ↥H
  unfold orb
  rw [Polynomial.map_prod]
  simp_rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ra_zpow hz]
  exact Fintype.prod_equiv (Equiv.mulLeft v) _ _ (fun _ => rfl)
lemma exps_inj (u : CU p) : Function.Injective (fun v : CU p => ((u*v : CU p) : ZMod p).val) := by
  intro a b h
  apply (mul_left_cancel (a := u))
  exact Units.ext (ZMod.val_injective p h)
lemma ra_tas_iff (H : Subgroup (CU p)) (u : CU p) : ra u (tas hz H) = tas hz H ↔ u ∈ H := by
  classical
  letI : Fintype ↥H := Fintype.ofFinite ↥H
  refine ⟨?_, fun h => ra_tas hz H ⟨u,h⟩⟩
  intro hu
  let emb (v : CU p) : H ↪ Fin p := ⟨fun w => ⟨((v*(w : CU p) : CU p) : ZMod p).val, ZMod.val_lt _⟩,
    fun x y hh => Subtype.ext (exps_inj v (congrArg Fin.val hh))⟩
  let S (v : CU p) := Finset.univ.map (emb v)
  have hs (v : CU p) : algebraMap (CR p) (CL p) (ra v (tas hz H)) = ∑ i ∈ S v, z ^ i.val := by
    unfold tas S
    rw [map_sum, map_sum, Finset.sum_map]
    simp_rw [ra_zpow hz, map_pow]
    rfl
  have h1 : ra (1 : CU p) (tas hz H) = tas hz H := ra_tas hz H 1
  have hsum := congrArg (algebraMap (CR p) (CL p)) (hu.trans h1.symm)
  rw [hs, hs] at hsum
  let ind (v : CU p) (i : Fin p) : ℚ := if i ∈ S v then 1 else 0
  have hf (v : CU p) : ∑ i : Fin p, (ind v i : CL p) * z ^ i.val = ∑ i ∈ S v, z ^ i.val := by
    have hh (i : Fin p) : (ind v i : CL p) * z ^ i.val = if i ∈ S v then z^i.val else 0 := by
      by_cases hi : i ∈ S v <;> simp [ind, hi]
    simp_rw [hh, ← Finset.sum_filter]
    simp
  have hh : ∑ i : Fin p, ↑(ind u i - ind 1 i) * z ^ i.val = 0 := by
    simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, hf, hsum, sub_self]
  have hconst := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq (Fact.out : p.Prime) hz _).mp hh
  have hzero (v : CU p) : (0 : Fin p) ∉ S v := by
    intro hh
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hh
    have hj' := congrArg Fin.val hj
    change ((v*(j : CU p) : CU p) : ZMod p).val = 0 at hj'
    exact Units.ne_zero _ (ZMod.val_injective p (hj'.trans ZMod.val_zero.symm))
  have hu1 := hconst (emb u 1) 0
  have hmem : emb u 1 ∈ S u := Finset.mem_map.mpr ⟨1, Finset.mem_univ _, rfl⟩
  have hmem1 : emb u 1 ∈ S 1 := by
    by_contra hn
    simp [ind, hmem, hn, hzero] at hu1
  obtain ⟨w, -, hw⟩ := Finset.mem_map.mp hmem1
  have heq : (w : CU p) = u := by
    have hv := congrArg Fin.val hw
    change ((1*(w : CU p) : CU p) : ZMod p).val = ((u*1 : CU p) : ZMod p).val at hv
    simpa using Units.ext (ZMod.val_injective p hv)
  exact heq ▸ w.property
end

lemma mem_adjoin_tas {p : ℕ} [NeZero p] (H : Subgroup (CU p)) (s : CR p)
    (hst : ∀ u, ra u s = s ↔ u ∈ H) (x : CR p) :
    (x : CL p) ∈ IntermediateField.adjoin ℚ ({(s : CL p)} : Set (CL p)) ↔
    ∀ u ∈ H, ra u x = x := by
  let K := IntermediateField.adjoin ℚ ({(s : CL p)} : Set (CL p))
  let B := H.map (IsCyclotomicExtension.Rat.galEquivZMod p (CL p)).symm.toMonoidHom
  let : IsGalois ℚ (CL p) := IsCyclotomicExtension.isGalois {p} ℚ (CL p)
  have leB : K ≤ IntermediateField.fixedField B := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro t ht
    have : t = (s : CL p) := ht
    subst t
    apply (IntermediateField.mem_fixedField_iff _ _).2
    rintro _ ⟨u,hu,rfl⟩
    exact congrArg (algebraMap (CR p) (CL p)) ((hst u).2 hu)
  have eqB : K.fixingSubgroup = B := by
    apply le_antisymm
    · intro v hv
      obtain ⟨u, rfl⟩ := ca_surj v
      have hs : ca u (s : CL p) = (s : CL p) :=
        (IntermediateField.mem_fixingSubgroup_iff K _).1 hv _
          (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
      exact ⟨u, (hst u).1 (RingOfIntegers.ext hs), rfl⟩
    · intro v hv
      exact (IntermediateField.mem_fixingSubgroup_iff K _).2
        (fun y hy => (IntermediateField.mem_fixedField_iff B y).1 (leB hy) v hv)
  change (x : CL p) ∈ K ↔ _
  rw [← IsGalois.fixedField_fixingSubgroup K, eqB, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h u hu
    exact RingOfIntegers.ext (h (ca u) ⟨u,hu,rfl⟩)
  · rintro h _ ⟨u,hu,rfl⟩
    exact congrArg (algebraMap (CR p) (CL p)) (h u hu)
lemma ints_dvd {E : Type*} [Field E] [Algebra ℚ E] (K : IntermediateField ℚ E)
    (a : RingOfIntegers ↥K) (ha : Algebra.adjoin ℤ ({a} : Set (RingOfIntegers ↥K)) = ⊤)
    (σ : RingOfIntegers E ≃+* RingOfIntegers E) (x : RingOfIntegers E) (hx : (x : E) ∈ K) :
    ((algebraMap (RingOfIntegers ↥K) (RingOfIntegers E)) a - σ ((algebraMap (RingOfIntegers ↥K) (RingOfIntegers E)) a)) ∣ x - σ x := by
  let A := algebraMap (RingOfIntegers ↥K) (RingOfIntegers E)
  let d := A a - σ (A a)
  let I := Ideal.span ({d} : Set (RingOfIntegers E))
  let q := Ideal.Quotient.mk I
  have hQ (b : RingOfIntegers ↥K) : q (A b) = q (σ (A b)) := by
    have hb : b ∈ Algebra.adjoin ℤ ({a} : Set (RingOfIntegers ↥K)) := by rw [ha]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      have : y = a := hy
      subst y
      exact (Ideal.Quotient.eq.2 (Ideal.subset_span (Set.mem_singleton d)))
    | algebraMap n => simp [A, q]
    | add u v hu hv eu ev => simp only [map_add, eu, ev]
    | mul u v hu hv eu ev => simp only [map_mul, eu, ev]
  let y : ↥K := ⟨(x : E), hx⟩
  have hy : IsIntegral ℤ y := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ↥K E)
    (fun _ _ h => Subtype.ext h)).1 x.property
  let b : RingOfIntegers ↥K := ⟨y, hy⟩
  have eqx : A b = x := RingOfIntegers.ext rfl
  have h := hQ b
  rw [eqx] at h
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
lemma eval_dvd {R : Type*} [CommRing R] (d : R) (σ : R ≃+* R) (P : R[X]) (z : R)
    (hh : ∀ n, d ∣ P.coeff n - σ (P.coeff n)) : d ∣ P.eval z - (P.map σ.toRingHom).eval z := by
  let I := Ideal.span ({d} : Set R)
  let q := Ideal.Quotient.mk I
  have h : P.map q = (P.map σ.toRingHom).map q := by
    ext n
    simp only [Polynomial.coeff_map, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.mpr (hh n))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  simpa only [Polynomial.eval_map, Polynomial.eval₂_at_apply] using congrArg (Polynomial.eval (q z)) h
lemma root_diff {p : ℕ} [Fact p.Prime] [NeZero p] {z : CR p} (hz : IsPrimitiveRoot z p)
    (u : CU p) (hu : u ≠ 1) : Associated (z - z ^ (u : ZMod p).val) (z-1) := by
  have hval : (u : ZMod p).val ≠ 0 := by
    intro h
    exact Units.ne_zero u (ZMod.val_injective p (h.trans ZMod.val_zero.symm))
  have hval' : (u : ZMod p).val ≠ 1 := by
    intro h
    apply hu
    apply Units.ext
    have hv := ZMod.natCast_zmod_val (u : ZMod p)
    rw [h, Nat.cast_one] at hv
    exact hv.symm
  have hh : (u : ZMod p).val = 1+((u : ZMod p).val-1) := by omega
  have hcp : ((u : ZMod p).val-1).Coprime p := by
    apply ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr ?_).symm
    have := ZMod.val_lt (u : ZMod p)
    exact fun h => not_le_of_gt (show (u : ZMod p).val-1 < p by omega) (Nat.le_of_dvd (by omega) h)
  have q := hz.associated_pow_add_sub_sub_one (Fact.out : p.Prime).two_le (i := 1) hcp
  rw [← hh, pow_one] at q
  simpa only [neg_sub] using q.symm.neg_left
lemma dvd_from_coeff {p f : ℕ} [Fact p.Prime] [NeZero p] {z : CL p} (hz : IsPrimitiveRoot z p)
    (H : Subgroup (CU p)) (hh : Nat.card ↥H = f) (u : CU p) (hu : u ∉ H) (d : CR p)
    (hd : ∀ n, d ∣ (orb hz H).coeff n - ra u ((orb hz H).coeff n)) : d ∣ (hz.toInteger-1)^f := by
  classical
  letI : Fintype ↥H := Fintype.ofFinite ↥H
  let y := hz.toInteger
  have h₁ : (orb hz H).eval y = 0 := by
    unfold orb
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : H)) (by simp [y, ZMod.val_one'' (Fact.out : p.Prime).ne_one])
  have h₂ : ((orb hz H).map (ra u).toRingHom).eval y =
      ∏ h : H, (y-y^((u*(h : CU p) : CU p) : ZMod p).val) := by
    unfold orb
    rw [Polynomial.map_prod, eval_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, eval_sub, eval_X, eval_C, ra_zpow hz, y]
  have h₀ := eval_dvd d (ra u) (orb hz H) y hd
  rw [h₁, h₂, zero_sub] at h₀
  have h₃ : Associated (∏ h : H, (y-y^((u*(h : CU p) : CU p) : ZMod p).val)) ((y-1)^f) := by
    rw [← hh, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const]
    apply Associated.prod
    intro h hmem
    apply root_diff hz.toInteger_isPrimitiveRoot
    intro hEq
    apply hu
    have : u = (h : CU p)⁻¹ := eq_inv_of_mul_eq_one_left hEq
    rw [this]
    exact H.inv_mem h.property
  exact (dvd_neg.mp h₀).trans h₃.dvd

lemma unit_pow_red {p : ℕ} [NeZero p] (H : Subgroup (CU p)) (w : CR p)
    (hw : IsUnit w) (hH : ∀ u ∈ H, ra u w = w)
    (ρ : CR p →+* ZMod p) (hρ : ∀ u x, ρ (ra u x) = ρ x) :
    (ρ w) ^ (2 * H.index) = 1 := by
  classical
  letI : Fintype (CU p ⧸ H) := Fintype.ofFinite _
  let b : CU p ⧸ H → CR p := Quotient.lift (fun u => ra u w) (by
    intro a c hac
    have hh : a⁻¹*c ∈ H := QuotientGroup.leftRel_apply.mp hac
    have hEq := ra_mul a (a⁻¹*c) w
    simpa [hH _ hh] using hEq.symm)
  have hb (u : CU p) : b (QuotientGroup.mk u) = ra u w := rfl
  let D := ∏ t : CU p ⧸ H, b t
  have hD : ∀ u, ra u D = D := by
    intro u
    unfold D
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft (QuotientGroup.mk u)) _ _ ?_
    intro x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hb]
    change ra u (ra v w) = b ((QuotientGroup.mk u : CU p ⧸ H) * QuotientGroup.mk v)
    rw [← QuotientGroup.mk_mul, hb, ra_mul]
  have Du : IsUnit D := by
    apply IsUnit.prod_iff.mpr
    intro t ht
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective t
    rw [hb]
    exact hw.map _
  let : IsGalois ℚ (CL p) := IsCyclotomicExtension.isGalois {p} ℚ (CL p)
  have Dr (x : CR p) (hx : ∀ u, ra u x = x) : ∃ n : ℤ, x = n := by
    have h := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (x : CL p)).2 (by
      intro v
      obtain ⟨u, rfl⟩ := ca_surj v
      exact congrArg (algebraMap (CR p) (CL p)) (hx u))
    obtain ⟨r, hr⟩ := h
    have hri : IsIntegral ℤ r := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ (CL p))
      (algebraMap ℚ (CL p)).injective).1 (hr ▸ x.property)
    let z : RingOfIntegers ℚ := ⟨r, hri⟩
    refine ⟨Rat.ringOfIntegersEquiv z, RingOfIntegers.ext ?_⟩
    have hz : (Rat.ringOfIntegersEquiv z : ℚ) = r := Rat.ringOfIntegersEquiv_apply_coe z
    exact (hr.symm.trans (congrArg (algebraMap ℚ (CL p)) hz.symm)).trans (map_intCast _ _)
  obtain ⟨n, hn⟩ := Dr D hD
  obtain ⟨U, hU⟩ := Du
  have hUi : ∀ u, ra u (↑U⁻¹ : CR p) = (↑U⁻¹ : CR p) := by
    intro u
    have hq := congrArg (ra u) U.mul_inv
    rw [map_mul, hU, hD, map_one] at hq
    apply mul_left_cancel₀ U.ne_zero
    rw [hU, hq, ← hU, U.mul_inv]
  obtain ⟨m, hm⟩ := Dr _ hUi
  have hnm : n * m = 1 := by
    have h := U.mul_inv
    rw [hU, hn, hm, ← Int.cast_mul, ← Int.cast_one] at h
    exact Int.cast_injective h
  have hs : D ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨m, hnm.symm⟩) with h | h <;> simp [hn, h]
  have hp : ρ D = (ρ w)^H.index := by
    unfold D Subgroup.index
    rw [map_prod, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro q hq
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective q
    rw [hb, hρ]
  rw [Nat.mul_comm, pow_mul, ← hp, ← map_pow, hs, map_one]
lemma subgroup_root {p f : ℕ} [Fact p.Prime] [NeZero p] (H : Subgroup (CU p)) (hH : Nat.card ↥H = f) :
    ∃ g : H, IsPrimitiveRoot ((g : CU p) : ZMod p) f := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  refine ⟨g, IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  let φ := (Units.coeHom (ZMod p)).comp H.subtype
  change orderOf (φ g) = f
  rw [orderOf_injective φ (Units.val_injective.comp Subtype.val_injective), hg, hH]
lemma cu_card {p : ℕ} [Fact p.Prime] [NeZero p] : Nat.card (CU p) = p-1 := by
  rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
lemma big_root {p f e : ℕ} [Fact p.Prime] [NeZero p] (hp : p = e*f+1) (hf : 0 < f) :
    ∃ g : CU p, IsPrimitiveRoot ((g : ZMod p)^f) e := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := CU p)
  have hcard : Nat.card (CU p) = e*f := by rw [cu_card]; omega
  have hprim : IsPrimitiveRoot (g : ZMod p) (e*f) := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    change orderOf ((Units.coeHom (ZMod p)) g) = _
    rw [orderOf_injective _ Units.val_injective, hg, hcard]
  exact ⟨g, by simpa [Nat.mul_div_cancel _ hf] using hprim.pow_of_dvd hf.ne' (dvd_mul_left f e)⟩
lemma subgroup_pow {p f : ℕ} [NeZero p] (H : Subgroup (CU p)) (hH : Nat.card ↥H = f)
    (g : CU p) (hg : g ∈ H) : (g : ZMod p)^f = 1 := by
  let G : H := ⟨g,hg⟩
  have h := pow_card_eq_one' (x := G)
  rw [hH] at h
  let φ := (Units.coeHom (ZMod p)).comp H.subtype
  have h' : φ (G^f) = φ 1 := congrArg φ h
  rw [map_pow, map_one] at h'
  exact h'
lemma core {p f : ℕ} [Fact p.Prime] [NeZero p] (H : Subgroup (CU p)) (hH : Nat.card ↥H = f)
    (s π : CR p) (hπ : Prime π) (ρ : CR p →+* ZMod p) (hρ : ∀ u x, ρ (ra u x) = ρ x)
    (hst : ∀ u, ra u s = s ↔ u ∈ H)
    (hc : ∀ u, ∃ b, ra u π = π*b ∧ ρ b = (u : ZMod p))
    (hdvd : ∀ u ∉ H, (s - ra u s) ∣ π^f)
    (g : CU p) (hg : (g : ZMod p)^f ≠ 1) :
    ∃ c : ZMod p, ∀ u ∉ H, (1-(u : ZMod p)^f)^(2*H.index) = c := by
  classical
  let δ := fun u => s - ra u s
  have δfix (u v : CU p) (hv : v ∈ H) : ra v (δ u) = δ u := by
    change ra v (s - ra u s) = s - ra u s
    rw [map_sub, (hst v).2 hv, ← ra_mul, mul_comm v, ra_mul, (hst v).2 hv]
  have exD (u : CU p) : ∃ d : CR p, δ u = π^f*d ∧ (u ∉ H → IsUnit d) := by
    by_cases hu : u ∈ H
    · refine ⟨0, ?_, fun h => (h hu).elim⟩
      simp [δ, (hst u).2 hu]
    obtain ⟨j, hj, hj'⟩ := (dvd_prime_pow hπ f).mp (hdvd u hu)
    obtain ⟨b, hb⟩ := hj'.symm
    have hb' : δ u = π^j*(b : CR p) := hb.symm
    have hjpos : 0 < j := by
      by_contra! h
      have hj0 : j = 0 := by omega
      have ha : ρ (δ u) = 0 := by simp [δ, hρ]
      rw [hb', hj0, pow_zero, one_mul] at ha
      exact (b.isUnit.map ρ).ne_zero ha
    obtain ⟨v, hv⟩ := subgroup_root H hH
    obtain ⟨a, ha, ha'⟩ := hc v
    have hey := δfix u v v.property
    rw [hb', map_mul, map_pow, ha, mul_pow, mul_assoc] at hey
    have heq := mul_left_cancel₀ (pow_ne_zero j hπ.ne_zero) hey
    have heq' := congrArg ρ heq
    rw [map_mul, map_pow, ha', hρ] at heq'
    have hs := mul_right_cancel₀ (b.isUnit.map ρ).ne_zero (heq'.trans (one_mul _).symm)
    have hjf := (hv.pow_eq_one_iff_dvd j).1 hs
    have hjeq := le_antisymm hj (Nat.le_of_dvd hjpos hjf)
    exact ⟨b, by simpa [hjeq] using hb', fun _ => b.isUnit⟩
  choose d hd hdu using exD
  have coc (u v : CU p) : ρ (d (u*v)) = ρ (d u) + (u : ZMod p)^f * ρ (d v) := by
    have h : δ (u*v) = δ u + ra u (δ v) := by
      simp only [δ, ra_mul, map_sub]
      abel
    obtain ⟨a, ha, ha'⟩ := hc u
    rw [hd (u*v), hd u, hd v, map_mul, map_pow, ha, mul_pow, mul_assoc, ← mul_add] at h
    have hh := congrArg ρ (mul_left_cancel₀ (pow_ne_zero f hπ.ne_zero) h)
    simpa only [map_add, map_mul, map_pow, ha', hρ] using hh
  have hgH : g ∉ H := fun hm => hg (subgroup_pow H hH g hm)
  let m := 2*H.index
  refine ⟨(1-(g : ZMod p)^f)^m, ?_⟩
  intro u hu
  have eq := (coc u g).symm.trans (show ρ (d (u*g)) = ρ (d g) + (g : ZMod p)^f * ρ (d u) by rw [mul_comm u, coc])
  have hlin : ρ (d u) * (1-(g : ZMod p)^f) = ρ (d g) * (1-(u : ZMod p)^f) := by
    linear_combination eq
  obtain ⟨U,hU⟩ := hdu u hu
  obtain ⟨V,hV⟩ := hdu g hgH
  let W : CR p := ↑(U * V⁻¹)
  have hW : d g * W = d u := by rw [← hV, ← hU]; simp [W, mul_left_comm]
  have hWδ : δ g * W = δ u := by rw [hd g, hd u, mul_assoc, hW]
  have hWfix : ∀ v ∈ H, ra v W = W := by
    intro v hv
    have q := congrArg (ra v) hWδ
    rw [map_mul, δfix _ _ hv, δfix _ _ hv, ← hWδ] at q
    apply mul_left_cancel₀ _ q
    exact sub_ne_zero.mpr (fun h => hgH ((hst g).mp h.symm))
  have hnorm' : ρ W ^ m = 1 := unit_pow_red H W ⟨_,rfl⟩ hWfix ρ hρ
  have hk := congrArg ρ hW
  rw [map_mul] at hk
  rw [← hk, mul_assoc] at hlin
  have hfld := mul_left_cancel₀ ((hdu g hgH).map ρ).ne_zero hlin
  have hpow := congrArg (fun x : ZMod p => x^m) hfld
  change (ρ W * (1-(g : ZMod p)^f))^m = (1-(u : ZMod p)^f)^m at hpow
  rw [mul_pow, hnorm', one_mul] at hpow
  exact hpow.symm

lemma scast {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
  intro h
  have q := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at q
  omega
lemma roots_sum {R : Type*} [Field R] {r : R} {e : ℕ} (hr : IsPrimitiveRoot r e) (j : ℕ) :
    ∑ i ∈ Finset.range e, r ^ (j*i) = if e ∣ j then (e : R) else 0 := by
  by_cases h : e ∣ j
  · simp [h, pow_mul, (hr.pow_eq_one_iff_dvd j).2 h]
  · rw [if_neg h]
    simp_rw [pow_mul]
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (fun he => h ((hr.pow_eq_one_iff_dvd j).1 he)))
    rw [geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul, hr.pow_eq_one, one_pow, sub_self]
lemma coeff_eq {p e : ℕ} [Fact p.Prime] [NeZero p] {r c : ZMod p}
    (hr : IsPrimitiveRoot r e) (he : 0 < e) (hep : e < p)
    (h : ∀ i, 0 < i → i < e → (1-r^i)^(2*e) = c)
    {k : ℕ} (hk : 0 < k) (hke : k < e) :
    (-1 : ZMod p)^k * ((2*e).choose k : ℕ) + (-1 : ZMod p)^(k+e) * ((2*e).choose (k+e) : ℕ) = -c / e := by
  classical
  let S := ∑ i ∈ Finset.range e, (1 - r^i)^(2*e) * r^((e-k)*i)
  have hS₁ : S = -c := by
    have hzero : ∑ i ∈ Finset.range e, c * r^((e-k)*i) = 0 := by
      rw [← Finset.mul_sum, roots_sum hr, if_neg, mul_zero]
      exact fun hdiv => not_le_of_gt (show e-k < e by omega) (Nat.le_of_dvd (by omega) hdiv)
    have hm : (∑ i ∈ Finset.range e, c * r^((e-k)*i)) = S + c := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr he)]
      conv_rhs => unfold S; rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr he)]
      simp only [Nat.mul_zero, pow_zero, sub_self, zero_pow (show 2*e ≠ 0 by omega), add_zero, mul_one, add_left_inj]
      apply Finset.sum_congr rfl
      intro i hi
      rw [h i (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi)) (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))]
    rw [hzero] at hm
    linear_combination -hm
  let F := fun j : ℕ => ((-1 : ZMod p)^j * ((2*e).choose j : ℕ)) * (if e ∣ j+(e-k) then (e : ZMod p) else 0)
  have hS₂ : S = ∑ j ∈ Finset.range (2*e+1), F j := by
    have hex (x : ZMod p) : (1-x)^(2*e) = ∑ j ∈ Finset.range (2*e+1), (-1 : ZMod p)^j * ((2*e).choose j : ℕ) * x^j := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← neg_one_mul x, mul_pow, one_pow, mul_one]
      ring
    unfold S F
    simp_rw [hex, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← roots_sum hr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← pow_mul, Nat.add_mul, pow_add, pow_mul]
    ring
  have hd (j : ℕ) (hj : j ≤ 2*e) : e ∣ j + (e-k) ↔ j = k ∨ j = k+e := by
    constructor
    · rintro ⟨b, hb⟩
      have hbpos : 0 < b := by
        by_contra! hz
        have : b = 0 := by omega
        simp [this] at hb
        omega
      have hb3 : b < 3 := by
        by_contra! hh
        have hmul := Nat.mul_le_mul_left e hh
        omega
      interval_cases b <;> simp_all <;> omega
    · rintro (rfl | rfl)
      · have : j+(e-j) = e := by omega
        simp [this]
      · exact ⟨2, by omega⟩
  have hka : k ∈ Finset.range (2*e+1) := Finset.mem_range.mpr (by omega)
  have hkb : k+e ∈ (Finset.range (2*e+1)).erase k := by simp; omega
  have hz : ∑ j ∈ ((Finset.range (2*e+1)).erase k).erase (k+e), F j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_range] at hj
    dsimp [F]
    rw [if_neg (fun hh => ((hd j (by omega)).mp hh).elim hj.2.1 hj.1), mul_zero]
  rw [hS₁, ← Finset.sum_erase_add _ _ hka, ← Finset.sum_erase_add _ _ hkb, hz, zero_add] at hS₂
  dsimp [F] at hS₂
  rw [if_pos ((hd _ (by omega)).2 (Or.inl rfl)), if_pos ((hd _ (by omega)).2 (Or.inr rfl)), add_comm, ← add_mul] at hS₂
  exact (eq_div_iff (scast he hep)).2 hS₂.symm
lemma choose_next {p n k : ℕ} [Fact p.Prime] (hk : k ≤ n) :
    (n.choose (k+1) : ZMod p) * ((k : ZMod p)+1) = (n.choose k : ZMod p) * ((n : ZMod p)-k) := by
  simpa [Nat.cast_sub hk] using congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq n k)
lemma choose_nz {p n k : ℕ} [Fact p.Prime] [NeZero p] (hn : n < p) (hk : k ≤ n) : (n.choose k : ZMod p) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    have he := choose_next (p := p) (show k ≤ n by omega)
    rw [h, zero_mul] at he
    have hi := scast (p := p) (n := n-k) (by omega) (by omega)
    rw [Nat.cast_sub (show k ≤ n by omega)] at hi
    exact (mul_ne_zero (ih (by omega)) hi) he.symm
lemma impossible_coeff {p e : ℕ} [Fact p.Prime] [NeZero p] {r c : ZMod p}
    (hr : IsPrimitiveRoot r e) (he : 4 ≤ e) (hep : 2*e+1 < p)
    (h : ∀ i, 0 < i → i < e → (1-r^i)^(2*e) = c) : False := by
  have hc {k : ℕ} (hk : 0 < k) (hk' : k < e) := coeff_eq hr (by omega) (by omega) h hk hk'
  obtain ⟨t, rfl | rfl⟩ : ∃ t, e = 2*t ∨ e = 2*t+1 := ⟨e/2, by omega⟩
  · let n := 4*t
    let T : ZMod p := t
    let A : ZMod p := n.choose t
    let B : ZMod p := n.choose (t+1)
    let D : ZMod p := n.choose (t-1)
    have ht : t-1+1 = t := by omega
    have htp : (-1:ZMod p)^t = (-1)^(t-1)*(-1) := by rw [← pow_succ, ht]
    have h₀ := (hc (k := t) (by omega) (by omega)).trans (hc (k := t-1) (by omega) (by omega)).symm
    rw [show 2*(2*t) = n by dsimp [n]; omega,
      Nat.choose_symm_of_eq_add (n := n) (a := t+2*t) (b := t) (by dsimp [n]; omega),
      Nat.choose_symm_of_eq_add (n := n) (a := t-1+2*t) (b := t+1) (by dsimp [n]; omega)] at h₀
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] at h₀
    rw [htp] at h₀
    have hz : 2*A+B+D = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero (t-1) (neg_ne_zero.mpr one_ne_zero))
      dsimp [A,B,D]
      linear_combination -h₀
    have hb : B*(T+1) = A*(3*T) := by
      have hh := choose_next (p := p) (n := n) (k := t) (by dsimp [n]; omega)
      dsimp [A,B,T,n] at hh ⊢
      push_cast at hh
      linear_combination hh
    have hd : A*T = D*(3*T+1) := by
      have hh := choose_next (p := p) (n := n) (k := t-1) (by dsimp [n]; omega)
      have hcast : ((t-1 : ℕ) : ZMod p) = T-1 := by simp [T, Nat.cast_sub (show 1 ≤ t by omega)]
      rw [ht, hcast] at hh
      dsimp [A,D,T,n] at hh ⊢
      push_cast at hh
      linear_combination hh
    have hk : A * (2 * (2*T+1) * (4*T+1)) = 0 := by
      linear_combination (T+1)*(3*T+1)*hz - (3*T+1)*hb + (T+1)*hd
    exact (mul_ne_zero (choose_nz (n := n) (k := t) (by dsimp [n]; omega) (by dsimp [n]; omega))
      (mul_ne_zero (mul_ne_zero (scast (n := 2) (by omega) (by omega))
        (by simpa [T] using scast (p := p) (n := 2*t+1) (by omega) (by omega)))
        (by simpa [T] using scast (p := p) (n := 4*t+1) (by omega) (by omega)))) hk
  · let n := 4*t+2
    let T : ZMod p := t
    let A : ZMod p := n.choose t
    let B : ZMod p := n.choose (t+1)
    let C' : ZMod p := n.choose (t+2)
    let D : ZMod p := n.choose (t-1)
    have ht : t-1+1 = t := by omega
    have htp : (-1:ZMod p)^t = (-1)^(t-1)*(-1) := by rw [← pow_succ, ht]
    have h₀ := (hc (k := t) (by omega) (by omega)).trans (hc (k := t-1) (by omega) (by omega)).symm
    rw [show 2*(2*t+1) = n by dsimp [n]; omega,
      Nat.choose_symm_of_eq_add (n := n) (a := t+(2*t+1)) (b := t+1) (by dsimp [n]; omega),
      Nat.choose_symm_of_eq_add (n := n) (a := t-1+(2*t+1)) (b := t+2) (by dsimp [n]; omega)] at h₀
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one] at h₀
    rw [htp] at h₀
    have hz : B+C'-A-D = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero (t-1) (neg_ne_zero.mpr one_ne_zero))
      dsimp [A,B,C',D]
      linear_combination h₀
    have hb : B*(T+1) = A*(3*T+2) := by
      have hh := choose_next (p := p) (n := n) (k := t) (by dsimp [n]; omega)
      dsimp [A,B,T,n] at hh ⊢
      push_cast at hh
      linear_combination hh
    have hcc : C'*(T+2) = B*(3*T+1) := by
      have hh := choose_next (p := p) (n := n) (k := t+1) (by dsimp [n]; omega)
      rw [show t+1+1 = t+2 by omega] at hh
      dsimp [B,C',T,n] at hh ⊢
      push_cast at hh
      linear_combination hh
    have hd : A*T = D*(3*T+3) := by
      have hh := choose_next (p := p) (n := n) (k := t-1) (by dsimp [n]; omega)
      have hcast : ((t-1 : ℕ) : ZMod p) = T-1 := by simp [T, Nat.cast_sub (show 1 ≤ t by omega)]
      rw [ht, hcast] at hh
      dsimp [A,D,T,n] at hh ⊢
      push_cast at hh
      linear_combination hh
    have hk : A * (4 * (T+1) * (2*T+1) * (4*T+3)) = 0 := by
      linear_combination (T+1)*(T+2)*(3*T+3)*hz - (3*T+3)*(T+1)*hcc - (3*T+3)*(4*T+3)*hb - (T+1)*(T+2)*hd
    exact (mul_ne_zero (choose_nz (n := n) (k := t) (by dsimp [n]; omega) (by dsimp [n]; omega))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (scast (n := 4) (by omega) (by omega))
        (by simpa [T] using scast (p := p) (n := t+1) (by omega) (by omega)))
        (by simpa [T] using scast (p := p) (n := 2*t+1) (by omega) (by omega)))
        (by simpa [T] using scast (p := p) (n := 4*t+3) (by omega) (by omega)))) hk
end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_04445.main := by
  intro e f p hp he hep H hH ζ hζ
  dsimp only
  rintro ⟨a, ha, hgen⟩
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  by_contra! hsmall
  have hf : 0 < f := by
    by_contra! hh
    have : f = 0 := by omega
    simp [this] at hep
    exact hp.ne_one hep
  have hf3 : 3 ≤ f := by omega
  have hlt : 2*e+1 < p := by
    have := Nat.mul_le_mul_left e hf3
    omega
  have hidx : H.index = e := by
    have h := H.index_mul_card
    have hp' : p-1 = e*f := by omega
    rw [hH, cu_card, hp'] at h
    exact Nat.eq_of_mul_eq_mul_right hf h
  obtain ⟨g,hg⟩ := big_root hep hf
  let s := tas hζ H
  have hs : (s : CL p) = S_arxiv_2002_04445.gaussianPeriod hp H ζ := tas_coe hζ H
  have hs' : (algebraMap _ (CR p)) a = s := RingOfIntegers.ext (ha.trans hs.symm)
  have hdvd (u : CU p) (hu : u ∉ H) : s - ra u s ∣ (hζ.toInteger-1)^f := by
    apply dvd_from_coeff hζ H hH u hu
    intro n
    have hmem := (mem_adjoin_tas H s (ra_tas_iff hζ H) ((orb hζ H).coeff n)).2 (by
      intro v hv
      have h := congrArg (fun P : (CR p)[X] => P.coeff n) (ra_orb hζ H ⟨v,hv⟩)
      simpa only [Polynomial.coeff_map, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h)
    rw [hs] at hmem
    have hh := ints_dvd _ a hgen (ra u) ((orb hζ H).coeff n) hmem
    rwa [hs'] at hh
  have hg1 : (g : ZMod p)^f ≠ 1 := by
    have h := ((IsPrimitiveRoot.iff (show 0 < e by omega)).1 hg).2 1 (by omega) (by omega)
    simpa only [pow_one] using h
  obtain ⟨c,hc⟩ := core H hH s (hζ.toInteger-1) hζ.zeta_sub_one_prime' (red hζ) (red_auto hζ)
    (ra_tas_iff hζ H) (ram hζ) hdvd g hg1
  apply impossible_coeff hg he hlt (c := c)
  intro i hi hie
  have hiH : g^i ∉ H := by
    intro hm
    have h := subgroup_pow H hH (g^i) hm
    have h' : ((g : ZMod p)^f)^i = 1 := by
      simpa only [Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm i f] using h
    exact ((IsPrimitiveRoot.iff (show 0 < e by omega)).1 hg).2 i hi hie h'
  simpa only [hidx, Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm i f] using hc (g^i) hiH
