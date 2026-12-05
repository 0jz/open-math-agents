import OMAStatements.S_mo_116919

open Polynomial IntermediateField
open scoped NNReal nonZeroDivisors WithZeroTopology
namespace OMA.Gauss
instance primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev P := Padic 2
abbrev PP := Polynomial P
abbrev F := FractionRing PP
noncomputable def pa : AbsoluteValue P ℝ := IsAbsoluteValue.toAbsoluteValue fun x : P => ‖x‖
noncomputable def pn : AbsoluteValue PP ℝ := by
  letI := Polynomial.gaussNorm_isAbsoluteValue (v := pa) IsUltrametricDist.isNonarchimedean_norm (c := 1) zero_lt_one
  exact IsAbsoluteValue.toAbsoluteValue (Polynomial.gaussNorm pa 1)

noncomputable def pv : Valuation PP NNReal where
  toFun f := ⟨pn f, pn.nonneg f⟩
  map_zero' := NNReal.eq (map_zero pn)
  map_one' := NNReal.eq (map_one pn)
  map_mul' f g := NNReal.eq (map_mul pn f g)
  map_add_le_max' f g := by
    change pn (f + g) ≤ max (pn f) (pn g)
    exact Polynomial.isNonarchimedean_gaussNorm pa IsUltrametricDist.isNonarchimedean_norm (c := 1) zero_le_one f g

lemma p_le (f : PP) (i : ℕ) : ‖f.coeff i‖₊ ≤ pv f := by
  change ‖f.coeff i‖ ≤ pn f
  simpa [pn, pa] using Polynomial.le_gaussNorm pa f (c := 1) zero_le_one i

lemma p_eq (f : PP) : ∃ i, pv f = ‖f.coeff i‖₊ := by
  obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm pa 1 f
  refine ⟨i, NNReal.eq ?_⟩
  change Polynomial.gaussNorm pa 1 f = _
  simpa [pa] using hi

noncomputable def fv : Valuation F NNReal := pv.extendToLocalization (S := PP⁰) (by
  intro f hf
  change pv f ≠ 0
  exact fun h => (mem_nonZeroDivisors_iff_ne_zero.mp hf) (pn.eq_zero.mp (congrArg NNReal.toReal h))) F

@[simp] lemma fv_a (f : PP) : fv (algebraMap PP F f) = pv f :=
  Valuation.extendToLocalization_apply_map_apply ..

lemma p_expand (f : PP) : pv (Polynomial.expand P 2 f) = pv f := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := p_eq (Polynomial.expand P 2 f)
    rw [hi, Polynomial.coeff_expand (by decide : 0 < 2)]
    split
    · exact p_le f _
    · simp
  · obtain ⟨i, hi⟩ := p_eq f
    rw [hi, ← Polynomial.coeff_expand_mul (by decide : 0 < 2)]
    exact p_le _ _

noncomputable def fs : F →+* F := IsLocalization.map F (Polynomial.expand P 2).toRingHom (T := PP⁰) (by
    intro f hf
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (Polynomial.expand_ne_zero (by decide : 0 < 2)).2 (mem_nonZeroDivisors_iff_ne_zero.mp hf))

lemma fs_val (x : F) : fv (fs x) = fv x := by
  obtain ⟨⟨f, g⟩, rfl⟩ := IsLocalization.mk'_surjective (M := PP⁰) x
  rw [fs, IsLocalization.map_mk']
  simp [fv, p_expand]

abbrev K := fv.Completion
noncomputable def kv : Valuation K NNReal := Valued.v

lemma kc : CompleteSpace (WithVal kv) :=
  (WithVal.uniformEquiv (v := kv) (w := kv) rfl (fun _ _ => Iff.rfl)).completeSpace_iff.mpr inferInstance

noncomputable def fk : F →+* K := UniformSpace.Completion.coeRingHom.comp (WithVal.equiv fv).symm.toRingHom

@[simp] lemma kv_fk (x : F) : kv (fk x) = fv x := Valued.extensionValuation_apply_coe (WithVal.toVal fv x)

noncomputable def pk : PP →+* K := fk.comp (algebraMap PP F)
@[simp] lemma kv_pk (f : PP) : kv (pk f) = pv f := by simp [pk]
@[simp] lemma pv_C (x : P) : pv (C x) = ‖x‖₊ := by
  apply NNReal.eq
  change Polynomial.gaussNorm pa 1 (C x) = ‖x‖
  simp [pa]

noncomputable instance : Algebra P K := (pk.comp Polynomial.C).toAlgebra

lemma kv_P (x : P) : kv (algebraMap P K x) = ‖x‖₊ := by
  change kv (pk (C x)) = _
  simp

lemma restr {D : Type*} [Ring D] (v : Valuation D NNReal) (x : D) :
    MonoidWithZeroHom.ValueGroup₀.embedding (v.restrict x) = v x :=
  MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ x

lemma fs_uc : UniformContinuous (WithVal.map fv fv fs) := by
  unfold UniformContinuous
  rw [(Valued.hasBasis_uniformity (WithVal fv) NNReal).tendsto_iff (Valued.hasBasis_uniformity (WithVal fv) NNReal)]
  intro γ _
  refine ⟨γ, trivial, fun p hp => ?_⟩
  change Valued.v.restrict (WithVal.map fv fv fs p.2 - WithVal.map fv fv fs p.1) < _
  rw [← map_sub]
  have he : Valued.v.restrict (WithVal.map fv fv fs (p.2 - p.1)) = Valued.v.restrict (p.2 - p.1) := by
    apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
    rw [restr, restr]
    exact fs_val (p.2 - p.1).ofVal
  rwa [he]

noncomputable def ks : K →+* K := UniformSpace.Completion.mapRingHom (WithVal.map fv fv fs) fs_uc.continuous

@[simp] lemma ks_fk (x : F) : ks (fk x) = fk (fs x) := by
  change ks ((WithVal.toVal fv x : WithVal fv) : K) = ((WithVal.toVal fv (fs x) : WithVal fv) : K)
  rw [ks, UniformSpace.Completion.coe_mapRingHom, UniformSpace.Completion.map_coe fs_uc]
  rfl

lemma kv_ks (x : K) : kv (ks x) = kv x := by
  have h : Valued.extension (ks x) = Valued.extension x := by
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (Valued.continuous_extension.comp (UniformSpace.Completion.continuous_map)) Valued.continuous_extension
    | ih y =>
      rw [show (y : K) = fk y.ofVal from rfl, ks_fk]
      apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
      exact (kv_fk _).trans ((fs_val _).trans (kv_fk _).symm)
  exact congrArg MonoidWithZeroHom.ValueGroup₀.embedding h

@[simp] lemma ks_pk (f : PP) : ks (pk f) = pk (Polynomial.expand P 2 f) := by
  simp [pk, fs, IsLocalization.map_eq]

lemma approx (x : K) : ∃ y : F, kv (x - fk y) < 1 := by
  have hu : IsOpen {y : K | kv (x - y) < 1} := by
    have he : {y : K | kv (x - y) < 1} = (fun y : K => x - y) ⁻¹' {z : K | kv.restrict z < 1} := by
      ext y
      change kv (x - y) < 1 ↔ kv.restrict (x - y) < 1
      have h := (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (f := MonoidWithZeroHom.ofClass kv)).lt_iff_lt (a := kv.restrict (x - y)) (b := 1)
      simpa only [map_one, restr] using h
    rw [he]
    exact (Valued.isOpen_ball K (Γ₀ := NNReal) 1).preimage (continuous_const.sub continuous_id)
  obtain ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.exists_mem_open hu ⟨x, by simp⟩
  exact ⟨y.ofVal, hy⟩

lemma frac (x : F) : ∃ f g : PP, pv g = 1 ∧ x = algebraMap PP F f / algebraMap PP F g := by
  obtain ⟨⟨f, g⟩, rfl⟩ := IsLocalization.mk'_surjective (M := PP⁰) x
  obtain ⟨i, hi⟩ := p_eq (g : PP)
  have hg : (g : PP) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp g.property
  have hb : g.val.coeff i ≠ 0 := by
    intro h
    rw [h, nnnorm_zero] at hi
    exact hg (pn.eq_zero.mp (congrArg NNReal.toReal hi))
  let c : PP := C ((g : PP).coeff i)⁻¹
  have hc0 : c ≠ 0 := by simp [c, hb]
  have hc : algebraMap PP F c ≠ 0 := by simpa using (IsFractionRing.injective PP F).ne hc0
  refine ⟨c * f, c * (g : PP), ?_, ?_⟩
  · simp [c, hi, nnnorm_ne_zero_iff.mpr hb]
  · change IsLocalization.mk' F f g = _
    rw [IsFractionRing.mk'_eq_div]
    simp [hc, mul_div_mul_left]

abbrev RK := ↥kv.valuationSubring
abbrev k := IsLocalRing.ResidueField RK
noncomputable def rho : RK →+* k := IsLocalRing.residue RK
lemma res_eq (a b : RK) : rho a = rho b ↔ kv ((a : K) - (b : K)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, rho, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  rfl

lemma kv_two : kv (2 : K) = 1 / 2 := by
  rw [← map_ofNat (algebraMap P K) 2, kv_P]
  apply NNReal.eq
  change ‖(2 : P)‖ = _
  simpa using (Padic.norm_p (p := 2))

instance kchar : CharP k 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  change rho (2 : RK) = 0
  rw [← map_zero rho, res_eq]
  change kv ((2 : K) - 0) < 1
  norm_num [kv_two]

noncomputable def rks : RK →+* RK :=
  (ks.comp kv.valuationSubring.toSubring.subtype).codRestrict kv.valuationSubring.toSubring
    (fun a => by change kv (ks a.val) ≤ 1; rw [kv_ks]; exact a.property)

abbrev Z := PadicInt 2
noncomputable def zp : Z →+* P := (PadicInt.subring 2).subtype
noncomputable def gz : Polynomial Z →+* PP := Polynomial.mapRingHom zp

lemma gz_le (f : Polynomial Z) : pv (gz f) ≤ 1 := by
  obtain ⟨i, hi⟩ := p_eq (gz f)
  rw [hi]
  change ‖(Polynomial.map zp f).coeff i‖₊ ≤ 1
  rw [Polynomial.coeff_map]
  exact (f.coeff i).property

noncomputable def gp : Polynomial Z →+* RK :=
  (pk.comp gz).codRestrict kv.valuationSubring.toSubring (fun f => by
    change kv (pk (gz f)) ≤ 1
    simpa only [kv_pk] using gz_le f)

@[simp] lemma gp_coe (f : Polynomial Z) : (gp f : K) = pk (Polynomial.map zp f) := rfl

lemma const_res (a : Z) : ∃ n : ℕ, n < 2 ∧ rho (gp (C a)) = n := by
  refine ⟨a.zmodRepr, PadicInt.zmodRepr_lt_p a, ?_⟩
  rw [← map_natCast rho, res_eq, gp_coe, Polynomial.map_C]
  change kv (pk (C (zp a)) - kv.valuationSubring.toSubring.subtype (a.zmodRepr : RK)) < 1
  rw [map_natCast, ← map_natCast pk, ← map_natCast Polynomial.C, ← map_sub, ← map_sub, kv_pk, pv_C]
  change ‖(a : P) - (a.zmodRepr : P)‖ < (1 : ℝ)
  have h := PadicInt.norm_sub_zmodRepr_lt_one a
  change ‖((a - (a.zmodRepr : Z) : Z) : P)‖ < 1 at h
  simpa only [PadicInt.coe_sub, PadicInt.coe_natCast] using h

lemma gp_frob : rho.comp (rks.comp gp) = (frobenius k 2).comp (rho.comp gp) := by
  apply Polynomial.ringHom_ext
  · intro a
    change rho (rks (gp (C a))) = rho (gp (C a)) ^ 2
    have he : rks (gp (C a)) = gp (C a) := by
      apply Subtype.ext
      change ks (↑(gp (C a)) : K) = _
      simp
    rw [he]
    obtain ⟨n, hn, hr⟩ := const_res a
    interval_cases n <;> simp [hr]
  · change rho (rks (gp X)) = rho (gp X) ^ 2
    rw [← map_pow]
    congr 1
    apply Subtype.ext
    change ks (pk (gz X)) = pk (gz X) ^ 2
    simp [gz]

lemma pk_frob (f : PP) (hf : pv f ≤ 1) (a : RK) (ha : (a : K) = pk f) :
    rho (rks a) = rho a ^ 2 := by
  obtain ⟨g, hg⟩ := (Polynomial.mem_map_range (p := f) zp).2 (fun n =>
    ⟨⟨f.coeff n, (p_le f n).trans hf⟩, rfl⟩)
  have he : a = gp g := Subtype.ext (ha.trans (congrArg pk hg).symm)
  rw [he]
  exact DFunLike.congr_fun gp_frob g

lemma ks_lifts : OMA.S_mo_116919.LiftsResiduePower kv.valuationSubring 2 ks := by
  refine ⟨rks, fun x => ⟨rfl, ?_⟩⟩
  change rho (rks x) = rho x ^ 2
  obtain ⟨y, hy⟩ := approx (x : K)
  obtain ⟨f, g, hg, he⟩ := frac y
  have hfg : fk y = pk f / pk g := by rw [he, map_div₀]; rfl
  have hgk : kv (pk g) = 1 := (kv_pk g).trans hg
  have hg0 : pk g ≠ 0 := by
    intro h
    simp [h] at hgk
  have hclose : kv ((x : K) * pk g - pk f) < 1 := by
    have h : ((x : K) * pk g - pk f) = ((x : K) - fk y) * pk g := by
      rw [hfg, sub_mul, div_mul_cancel₀ _ hg0]
    rwa [h, map_mul, hgk, mul_one]
  have hf : pv f ≤ 1 := by
    have hx : kv ((x : K) * pk g) ≤ 1 := by rw [map_mul, hgk, mul_one]; exact x.property
    have hv := kv.map_sub_le hx hclose.le
    rw [sub_sub_cancel, kv_pk] at hv
    exact hv
  let a : RK := ⟨pk f, (kv_pk f).trans_le hf⟩
  let b : RK := ⟨pk g, hgk.le⟩
  have hr : rho (x * b) = rho a := (res_eq _ _).2 hclose
  have hs : rho (rks (x * b)) = rho (rks a) := (res_eq _ _).2 (by
    change kv (ks ((x : K) * pk g) - ks (pk f)) < 1
    rwa [← map_sub, kv_ks])
  have hb0 : rho b ≠ 0 := by
    intro h
    rw [← map_zero rho, res_eq] at h
    change kv (pk g - 0) < 1 at h
    simp [hgk] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 hb0)
  simp only [map_mul, pk_frob g hg.le b rfl, pk_frob f hf a rfl] at hs
  rw [← hr, map_mul, mul_pow] at hs
  exact hs

lemma gap (x : K) (hx : kv x < 1) : kv x ≤ 1 / 2 := by
  obtain ⟨y, hy⟩ := Valued.exists_coe_eq_v x
  obtain ⟨f, g, hg, he⟩ := frac y.ofVal
  have hv : kv x = pv f := by
    change kv x = fv y.ofVal at hy
    rw [hy, he, map_div₀, fv_a, fv_a, hg, div_one]
  obtain ⟨i, hi⟩ := p_eq f
  rw [hv, hi] at hx ⊢
  change ‖f.coeff i‖ < (1 : ℝ) at hx
  have hh := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (f.coeff i) 0).mp (by simpa using hx)
  change ‖f.coeff i‖ ≤ ((1 / 2 : NNReal) : ℝ)
  norm_num [zpow_neg] at hh ⊢
  exact hh

noncomputable def t : K := pk X
noncomputable def a (n : ℕ) : K := 1 + 2 * t ^ (2 ^ n)

lemma vt : kv t = 1 := by
  rw [t, kv_pk]
  apply NNReal.eq
  change Polynomial.gaussNorm pa 1 X = _
  rw [← Polynomial.monomial_one_one_eq_X]
  simp [pa]

lemma a_dist (n : ℕ) : kv (a n - 1) = 1 / 2 := by
  rw [a, add_sub_cancel_left, map_mul, map_pow, vt, one_pow, mul_one, kv_two]

lemma a_val (n : ℕ) : kv (a n) = 1 := by
  rw [← map_one kv]
  exact kv.map_eq_of_sub_lt (by rw [a_dist, map_one]; norm_num)

lemma a_ratio (i j : ℕ) (hij : i ≠ j) : kv (a i / a j - 1) = 1 / 2 := by
  have hj : a j ≠ 0 := by
    intro h
    have := a_val j
    simp [h] at this
  rw [div_sub_one hj, map_div₀, a_val, div_one]
  rw [show a i - a j = 2 * (t ^ (2 ^ i) - t ^ (2 ^ j)) by unfold a; ring, map_mul, kv_two]
  suffices h : kv (t ^ (2 ^ i) - t ^ (2 ^ j)) = 1 by rw [h, mul_one]
  apply le_antisymm
  · apply kv.map_sub_le <;> simp [vt]
  · rw [t, ← map_pow, ← map_pow, ← map_sub, kv_pk]
    have hne : (2 : ℕ) ^ i ≠ 2 ^ j := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective.ne hij
    have hh := p_le ((X : PP) ^ (2 ^ i) - X ^ (2 ^ j)) (2 ^ i)
    simpa [Polynomial.coeff_X_pow, hne, Ne.symm hne] using hh

lemma ks_a (n : ℕ) : ks (a n) = a (n + 1) := by
  have ht : ks t = t ^ 2 := by simp [t, ← map_pow]
  have hn : ks (2 : K) = 2 := map_ofNat ks 2
  simp [a, ht, hn, pow_mul, Nat.pow_succ, Nat.mul_comm]

universe u v
lemma nonsq {D : Type u} [Field D] (w : Valuation D NNReal) (w2 : w (2 : D) = 1 / 2)
    (gap : ∀ z : D, w z < 1 → w z ≤ 1 / 2) (a : D) (ha : w (a - 1) = 1 / 2) : ¬ IsSquare a := by
  rintro ⟨y, rfl⟩
  have hv : w (y * y) = 1 := by
    rw [← map_one w]
    exact w.map_eq_of_sub_lt (by rw [map_one, ha]; norm_num)
  have hy : w y = 1 := by
    rw [map_mul] at hv
    nlinarith [show (0 : ℝ) ≤ w y from (w y).property, congrArg NNReal.toReal hv]
  have hm : w (y - 1) ≤ 1 := w.map_sub_le hy.le (by simp)
  have he : w (y - 1) * w (y + 1) = 1 / 2 := by
    rw [← map_mul, show (y - 1) * (y + 1) = y * y - 1 by ring, ha]
  have hml : w (y - 1) < 1 := by
    apply lt_of_le_of_ne hm
    intro hc
    have hc' : w (y + 1) = 1 := by
      rw [show y + 1 = (y - 1) + 2 by ring]
      apply (w.map_add_eq_of_lt_left (by rw [w2, hc]; norm_num)).trans hc
    rw [hc, hc'] at he
    norm_num at he
  have hpl : w (y + 1) < 1 := by
    rw [show y + 1 = (y - 1) + 2 by ring]
    exact w.map_add_lt hml (by rw [w2]; norm_num)
  have hh := mul_le_mul' (gap _ hml) (gap _ hpl)
  rw [he] at hh
  have hh' : (1 / 2 : ℝ) ≤ (1 / 2) * (1 / 2) := by exact_mod_cast hh
  norm_num at hh'

lemma powerspan {D : Type u} {E : Type v} [Field D] [Field E] [Algebra D E]
    {x : E} {a : D} (hx : x ^ 2 = algebraMap D E a) {y : E} (hy : y ∈ D⟮x⟯) :
    ∃ b c : D, y = algebraMap D E b + algebraMap D E c * x := by
  have hi : IsIntegral D x := ⟨X ^ 2 - C a, monic_X_pow_sub_C _ (by decide), by simp [hx]⟩
  have hmem : y ∈ Algebra.adjoin D ({x} : Set E) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
    exact hy
  obtain ⟨f, rfl⟩ := Algebra.adjoin_mem_exists_aeval D x hmem
  clear hy hmem
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨b, c, hf⟩ := hf
    obtain ⟨d, e, hg⟩ := hg
    refine ⟨b + d, c + e, ?_⟩
    simp only [map_add, hf, hg]
    ring
  | monomial n b =>
    simp only [aeval_monomial]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨b * a ^ m, 0, ?_⟩
      rw [← two_mul, pow_mul, hx]
      simp
    · refine ⟨0, b * a ^ m, ?_⟩
      rw [pow_succ, pow_mul, hx]
      simp [mul_assoc]

lemma finite_squares {D : Type u} {E : Type v} [Field D] [CharZero D] [Field E] [Algebra D E]
    [Module.Finite D E] (a : ℕ → D) (ha : ∀ n, ¬ IsSquare (a n))
    (hab : ∀ i j : ℕ, i ≠ j → ¬ IsSquare (a i / a j))
    (x : ℕ → E) (hx : ∀ n, x n ^ 2 = algebraMap D E (a n)) : False := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap D E).injective
  let hfin := Field.finite_intermediateField_of_exists_primitive_element D E (Field.exists_primitive_element D E)
  let f : ℕ → IntermediateField D E := fun n => D⟮x n⟯
  refine @_root_.not_finite ℕ inferInstance (Finite.of_injective f ?_)
  intro i j hij
  by_contra hne
  have hm : x i ∈ f j := hij ▸ (IntermediateField.mem_adjoin_simple_self D (x i) : x i ∈ f i)
  obtain ⟨b, c, hc⟩ := powerspan (hx j) hm
  have hcne : c ≠ 0 := by
    intro h
    have heq : b ^ 2 = a i := (algebraMap D E).injective (by simpa [hc, h] using (hx i))
    exact ha i ⟨b, by simpa [pow_two] using heq.symm⟩
  have hsq : algebraMap D E (a i) = algebraMap D E (b ^ 2 + c ^ 2 * a j) +
       algebraMap D E (2 * b * c) * x j := by
    rw [← hx i, hc]
    simp only [map_add, map_mul, map_pow, map_ofNat, ← hx j]
    ring
  have hb : b = 0 := by
    by_contra hb
    have hd : 2 * b * c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hcne
    have hd' : algebraMap D E (2 * b * c) ≠ 0 := by simpa using (algebraMap D E).injective.ne hd
    have he : algebraMap D E ((a i - (b ^ 2 + c ^ 2 * a j)) / (2 * b * c)) = x j := by
      simp only [map_div₀, map_sub]
      apply (div_eq_iff hd').2
      rw [hsq, add_sub_cancel_left, mul_comm]
    have hh : ((a i - (b ^ 2 + c ^ 2 * a j)) / (2 * b * c)) ^ 2 = a j :=
      (algebraMap D E).injective (by rw [map_pow, he, hx j])
    exact ha j ⟨_, by simpa [pow_two] using hh.symm⟩
  have hfinal : a i = c ^ 2 * a j := (algebraMap D E).injective (by simpa [hb] using hsq)
  have hj : a j ≠ 0 := fun h => ha j ⟨0, by simp [h]⟩
  exact hab i j hne ⟨c, by simpa [pow_two] using (div_eq_iff hj).2 hfinal⟩

lemma roots_orbit {D : Type u} {E : Type v} [Field D] [Field E] [Algebra D E]
    (s : D →+* D) (a : ℕ → D) (ha : ∀ n, s (a n) = a (n + 1)) (τ : E →+* E) (r : ℕ)
    (ht : ∀ y : D, τ (algebraMap D E y) = algebraMap D E ((s : D → D)^[r] y))
    (x : E) (hx : x ^ 2 = algebraMap D E (a 0)) :
    ∀ n : ℕ, ((τ : E → E)^[n] x) ^ 2 = algebraMap D E (a (r * n)) := by
  have hs (m n : ℕ) : (s : D → D)^[m] (a n) = a (n + m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, ha, Nat.add_assoc]
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply', ← map_pow, ih, ht, hs, Nat.mul_succ]

lemma square_extension (d : K) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)), Module.Finite K ↥L ∧ ∃ x : L, x ^ 2 = algebraMap K L d := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) d) (by decide : 0 < 2)
  let L := K⟮z⟯
  have hf : Module.Finite K L := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  exact ⟨L, hf, ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩, Subtype.ext hz⟩

lemma liftUC {D : Type u} {E : Type v} [Field D] [Field E] (w : Valuation D NNReal)
    (z : Valuation E NNReal) (e : D ≃+* E) (he : ∀ x, z (e x) = w x) :
    UniformContinuous (WithVal.map w z e.toRingHom) := by
  unfold UniformContinuous
  rw [(Valued.hasBasis_uniformity (WithVal w) NNReal).tendsto_iff (Valued.hasBasis_uniformity (WithVal z) NNReal)]
  intro γ _
  let vz : Valuation (WithVal z) NNReal := Valued.v
  let vw : Valuation (WithVal w) NNReal := Valued.v
  obtain ⟨y, hy⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective (MonoidWithZeroHom.ofClass vz) γ.val
  change vz.restrict y = γ.val at hy
  let x := WithVal.toVal w (e.symm y.ofVal)
  have hx : vw.restrict x ≠ 0 := by
    intro h
    have hx' : vw x = 0 := by rw [← restr, h, map_zero]
    have hy' : vz y = 0 := by
      change z y.ofVal = 0
      rw [← e.apply_symm_apply y.ofVal, he]
      exact hx'
    have hy0 : vz.restrict y = 0 := by
      apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
      rwa [restr, map_zero]
    exact γ.ne_zero (hy.symm.trans hy0)
  refine ⟨Units.mk0 _ hx, trivial, fun p hp => ?_⟩
  change vw.restrict (p.2 - p.1) < vw.restrict x at hp
  change vz.restrict (WithVal.map w z e.toRingHom p.2 - WithVal.map w z e.toRingHom p.1) < γ.val
  rw [← map_sub, ← hy]
  apply (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (f := MonoidWithZeroHom.ofClass vz)).lt_iff_lt.mp
  rw [restr, restr]
  have hh := (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (f := MonoidWithZeroHom.ofClass vw)) hp
  rw [restr, restr] at hh
  change z (e (p.2 - p.1).ofVal) < z y.ofVal
  rw [he, ← e.apply_symm_apply y.ofVal, he]
  exact hh

lemma liftComp {D : Type u} {E : Type v} [Field D] [Field E] (w : Valuation D NNReal)
    (z : Valuation E NNReal) (e : D ≃+* E) (he : ∀ x, z (e x) = w x) [CompleteSpace (WithVal z)] :
    CompleteSpace (WithVal w) := by
  let eu : WithVal w ≃ᵤ WithVal z := ⟨(WithVal.congr w z e).toEquiv, liftUC w z e he,
    liftUC z w e.symm (by intro y; rw [← he, e.apply_symm_apply])⟩
  exact eu.completeSpace_iff.mpr inferInstance

lemma liftFrob {D : Type u} {E : Type v} [Field D] [Field E] (w : Valuation D NNReal)
    (z : Valuation E NNReal) (e : D ≃+* E) (he : ∀ x, z (e x) = w x) (q : ℕ)
    (s : E →+* E) (hs : OMA.S_mo_116919.LiftsResiduePower z.valuationSubring q s) :
    OMA.S_mo_116919.LiftsResiduePower w.valuationSubring q (e.symm.toRingHom.comp (s.comp e.toRingHom)) := by
  obtain ⟨s₀, hs₀⟩ := hs
  let er : ↥w.valuationSubring ≃+* ↥z.valuationSubring := {
    toFun := fun x => ⟨e x.val, (he _).trans_le x.property⟩
    invFun := fun x => ⟨e.symm x.val, by change w (e.symm x.val) ≤ 1; rw [← he, e.apply_symm_apply]; exact x.property⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
    map_mul' := fun x y => Subtype.ext (map_mul e x.val y.val)
    map_add' := fun x y => Subtype.ext (map_add e x.val y.val) }
  refine ⟨er.symm.toRingHom.comp (s₀.comp er.toRingHom), fun x => ⟨?_, ?_⟩⟩
  · exact congrArg e.symm (hs₀ (er x)).1
  · have : IsLocalHom er.toRingHom := ⟨fun a ha => by simpa using ha.map er.symm.toRingHom⟩
    apply (IsLocalRing.ResidueField.map er.toRingHom).injective
    rw [map_pow, IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
    change IsLocalRing.residue _ (er (er.symm (s₀ (er x)))) = _
    rw [er.apply_symm_apply]
    exact (hs₀ (er x)).2

def Raised (D : Type) : Type u := ULift.{u} D
instance {D : Type} [Field D] : Field (Raised.{u} D) := inferInstanceAs (Field (ULift.{u} D))
def eLift {D : Type} [Field D] : Raised.{u} D ≃+* D := ULift.ringEquiv
end OMA.Gauss

open OMA.Gauss in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116919.main) := by
  intro h
  obtain ⟨L, hL, x, hx⟩ := square_extension (a 0)
  let D := Raised.{_} K
  let E := Raised.{_} ↥L
  let e : D ≃+* K := eLift
  let q : ↥L ≃+* E := eLift.symm
  let : Algebra P D := (e.symm.toRingHom.comp (algebraMap P K)).toAlgebra
  let : Algebra D E := (q.toRingHom.comp ((algebraMap K ↥L).comp e.toRingHom)).toAlgebra
  let w : Valuation D NNReal := kv.comap e.toRingHom
  let s : D →+* D := e.symm.toRingHom.comp (ks.comp e.toRingHom)
  have hc : CompleteSpace (WithVal kv) := kc
  have hnorm (y : P) : w (algebraMap P D y) = ‖y‖₊ := by
    change kv (e (e.symm (algebraMap P K y))) = _
    rw [e.apply_symm_apply, kv_P]
  have hfin : Module.Finite D E := Module.Finite.of_equiv_equiv (A₁ := K) (B₁ := ↥L) (A₂ := D) (B₂ := E) e.symm q (by ext y; simp [RingHom.algebraMap_toAlgebra])
  obtain ⟨M, hM, v, r, τ, _, hr, _, hτ⟩ := h 2 D w
    (liftComp w kv e (fun _ => rfl)) hnorm s (liftFrob w kv e (fun _ => rfl) 2 ks ks_lifts) E hfin
  let aDM : Algebra D ↥M := ((algebraMap E ↥M).comp (algebraMap D E)).toAlgebra
  let modDM : Module D ↥M := @Algebra.toModule D ↥M _ _ aDM
  have hTower : @IsScalarTower D E ↥M (Algebra.toSMul) (Algebra.toSMul) modDM.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hfinM : @Module.Finite D ↥M _ _ modDM :=
    @Module.Finite.trans D E ↥M _ _ _ _ modDM _ hTower hfin hM
  have hd : CharZero D := charZero_of_injective_algebraMap (algebraMap P D).injective
  let b : ℕ → D := fun n => e.symm (a n)
  have hb (n : ℕ) : s (b n) = b (n + 1) := by
    change e.symm (ks (e (e.symm (a n)))) = e.symm (a (n + 1))
    rw [e.apply_symm_apply, ks_a]
  let xM : M := algebraMap E ↥M (q x)
  have hxM : xM ^ 2 = algebraMap D ↥M (b 0) := by
    change (algebraMap E ↥M (q x)) ^ 2 = algebraMap E ↥M (q (algebraMap K ↥L (e (e.symm (a 0)))))
    rw [← map_pow, ← map_pow, hx, e.apply_symm_apply]
  refine @finite_squares D ↥M inferInstance hd inferInstance aDM hfinM (fun n => b (r * n))
    ?_ ?_ _ (roots_orbit s b hb τ r hτ xM hxM)
  · intro n hs
    exact nonsq kv kv_two gap _ (a_dist (r * n)) (by simpa [b] using hs.map e)
  · intro i j hij hs
    have hne : r * i ≠ r * j := fun hh => hij (mul_left_cancel₀ hr.ne' hh)
    have hh : IsSquare (a (r * i) / a (r * j)) := by simpa [b] using hs.map e
    exact nonsq kv kv_two gap _ (a_ratio _ _ hne) hh