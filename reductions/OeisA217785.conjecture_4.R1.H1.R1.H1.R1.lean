import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1
import Mathlib

/-!
## Sun's polynomial and short cycles

We treat n+2 prime outright by using the inertia action on the translated
reciprocals. In prime degree a transitive group contains a full cycle.
In the other degrees the two group theoretic inputs are primitivity and
a short prime cycle. We prove the requisite case of Jordan's theorem and
compute the square class of the discriminant directly.
The sign character can only be trivial in even degree at the exceptional
indices. The three remaining hypotheses and the deduction are at the end.
-/

namespace SunTame
open NumberField IsDedekindDomain
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The inertia fixed field has ramification index one at the prime below Q. -/
theorem unramified {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    (p : 𝓞 M) ∉ (Q.under (𝓞 M)) ^ 2 := by
  let P := Ideal.span {(p : ℤ)}
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let q := Q.under (𝓞 M)
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  let : q.LiesOver P := Ideal.LiesOver.tower_bot Q q P
  let : Field (ℤ ⧸ P) := Ideal.Quotient.field _
  let : Field (𝓞 M ⧸ q) := Ideal.Quotient.field _
  have hI : Nat.card I = Q.ramificationIdx ℤ := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(L/ℚ)]
    exact Ideal.card_inertia_eq_ramificationIdxIn P Q
  have htop : Q.inertia Gal(L/M) = ⊤ := by
    let e := IntermediateField.subgroupEquivAlgEquiv I
    apply top_unique
    intro g _
    obtain ⟨σ,rfl⟩ := e.surjective g
    intro x
    exact σ.prop x
  have hM : Nat.card I = Q.ramificationIdx (𝓞 M) := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx q Q Gal(L/M),
      ← Ideal.card_inertia_eq_ramificationIdxIn q Q (G := Gal(L/M)), htop, Subgroup.card_top]
    exact Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv I).toEquiv
  rw [Ideal.ramificationIdx_tower q Q, ← hM] at hI
  have he : q.ramificationIdx ℤ = 1 := (mul_eq_right₀ (Nat.card_pos (α := I)).ne').mp hI.symm
  have hP : P ≠ ⊥ := by simpa [P] using (Fact.out : p.Prime).ne_zero
  have hmap : P.map (algebraMap ℤ (𝓞 M)) ≤ q :=
    Ideal.map_le_iff_le_comap.mpr (le_of_eq (q.over_def P))
  change (p : 𝓞 M) ∉ q ^ 2
  intro hp
  refine (Ideal.ramificationIdx'_ne_one_iff hmap).mpr ?_ ((Ideal.ramificationIdx'_eq_ramificationIdx P q hP).trans he)
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  simpa only [map_natCast, map_intCast, Int.cast_natCast, algebraMap_int_eq, Int.coe_castRingHom] using hp

end SunTame

/- A single inertia orbit obtained by factoring the constant coefficient. -/
namespace SunTame
open NumberField
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

omit [IsGalois ℚ L] [Fintype A] in
private lemma descend (Q : Ideal (𝓞 L)) (x : A → 𝓞 L) (hx : ∀ i, x i ∈ Q)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (s : Finset A) (hs : s.Nonempty)
    (hinv : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s) :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    ∃ y : 𝓞 M, y ∈ Q.under (𝓞 M) ∧ algebraMap (𝓞 M) (𝓞 L) y = ∏ i ∈ s, x i := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let b := ∏ i ∈ s, x i
  have hb : (b : L) ∈ M := by
    apply (IntermediateField.mem_fixedField_iff I _).mpr
    intro σ hσ
    suffices h : σ • b = b from congrArg (fun y : 𝓞 L => (y : L)) h
    unfold b
    rw [Finset.smul_prod']
    apply Finset.prod_bij (fun i _ => σ • i)
    · exact fun i hi => (hinv σ hσ i).mpr hi
    · exact fun _ _ _ _ hij => MulAction.injective σ hij
    · intro j hj
      exact ⟨σ⁻¹ • j, (hinv σ⁻¹ (I.inv_mem hσ) j).mpr hj, smul_inv_smul σ j⟩
    · intro i _
      exact (he σ i).symm
  let m : M := ⟨b,hb⟩
  have hm : IsIntegral ℤ m := by
    exact (isIntegral_algebraMap_iff (algebraMap M L).injective).mp b.prop
  let y : 𝓞 M := ⟨m,hm⟩
  refine ⟨y, (Ideal.mem_under _ _).mpr ?_, rfl⟩
  obtain ⟨i,hi⟩ := hs
  exact Q.mem_of_dvd (Finset.dvd_prod_of_mem x hi) (hx i)

theorem transitive {p : ℕ} [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x : A → 𝓞 L) (hx : ∀ i, x i ∈ Q)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hprod : 2 * (∏ i, x i) = (p : 𝓞 L) * (p - 1)) :
    ∀ i j : A, ∃ σ ∈ Q.inertia Gal(L/ℚ), σ • i = j := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let q := Q.under (𝓞 M)
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  intro i j
  by_contra h
  let s := Finset.univ.filter (fun k : A => ∃ σ ∈ I, σ • i = k)
  have mem (k : A) : k ∈ s ↔ ∃ σ ∈ I, σ • i = k := by simp [s]
  have hi : i ∈ s := (mem i).mpr ⟨1,I.one_mem,one_smul _ _⟩
  have hj : j ∈ sᶜ := Finset.mem_compl.mpr (mt (mem j).mp h)
  have inv (σ : Gal(L/ℚ)) (hσ : σ ∈ I) (k : A) : σ • k ∈ s ↔ k ∈ s := by
    rw [mem, mem]
    constructor
    · rintro ⟨τ,hτ,hk⟩
      exact ⟨σ⁻¹*τ, I.mul_mem (I.inv_mem hσ) hτ, by rw [mul_smul, hk, inv_smul_smul]⟩
    · rintro ⟨τ,hτ,hk⟩
      exact ⟨σ*τ, I.mul_mem hσ hτ, by rw [mul_smul, hk]⟩
  obtain ⟨a,ha,ha'⟩ := descend Q x hx he s ⟨i,hi⟩ inv
  obtain ⟨b,hb,hb'⟩ := descend Q x hx he sᶜ ⟨j,hj⟩ (by
    intro σ hσ k
    rw [Finset.mem_compl, Finset.mem_compl, inv σ hσ])
  have hmul : 2 * (a * b) = (p : 𝓞 M) * (p - 1) := by
    apply (FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 L))
    rw [map_mul, map_mul, ha', hb', Finset.prod_mul_prod_compl]
    simpa only [map_mul, map_sub, map_ofNat, map_one, map_natCast] using hprod
  have hq : (p : 𝓞 M) ∈ q := by
    let P := Ideal.span {(p : ℤ)}
    let : q.LiesOver P := Ideal.LiesOver.tower_bot Q q P
    simpa using (Ideal.mem_of_liesOver q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  apply unramified (p := p) Q
  have hm : 2 * (a*b) ∈ q^2 := by
    rw [sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ha hb)
  have hsq : (p : 𝓞 M) ^ 2 ∈ q^2 := by
    rw [sq,sq]
    exact Ideal.mul_mem_mul hq hq
  rw [show (p : 𝓞 M) = (p : 𝓞 M)^2 - 2*(a*b) by rw [hmul]; ring]
  exact (q^2).sub_mem hsq hm
end SunTame

/- The residual configuration of the roots of a tame Eisenstein polynomial. -/
namespace SunTame
open NumberField Polynomial
variable {L : Type} [Field L] [NumberField L] {A : Type} {n p : ℕ}

/-- Rescale all the roots by a single scalar, chosen using any one root.
This is integral even when the scalar itself is not. -/
theorem normalize [Nonempty A] (hn : 0 < n) (hp : 0 < p)
    (x : A → 𝓞 L) (u : A → 𝓞 L) (he : ∀ i, x i ^ n = p * u i) :
    ∃ (c : L) (z : A → 𝓞 L) (a : A),
      (∀ i, (z i : L) = (x i : L) * c) ∧ ∀ i, z i ^ n = (u a)^(n-1) * u i := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let c := (x a : L)^(n-1) / (p : L)
  have h (i : A) : (x i : L)^n = (p : L) * (u i : L) := by
    simpa using congrArg (fun v : 𝓞 L => (v : L)) (he i)
  have hc : (p : L) * c^n = (u a : L)^(n-1) := by
    unfold c
    rw [div_pow, pow_right_comm, h, mul_pow]
    conv_lhs => rhs; rhs; rw [← Nat.sub_add_cancel hn, pow_succ]
    have hp0 : (p : L) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp [hp0]
  have hz (i : A) : ((x i : L) * c)^n = (((u a)^(n-1) * u i : 𝓞 L) : L) := by
    rw [mul_pow, h, mul_right_comm, hc]
    simp
  let z (i : A) : 𝓞 L := ⟨(x i : L) * c, IsIntegral.of_pow hn
    (by rw [hz]; exact ((u a)^(n-1) * u i : 𝓞 L).prop)⟩
  refine ⟨c,z,a,fun _ => rfl,fun i => ?_⟩
  apply Subtype.ext
  change ((x i : L) * c)^n = _
  exact hz i

omit [NumberField L] in
/-- Distinct roots remain distinct after rescaling. If their images agree,
a divided difference reduces to n times a nonzero n-th power. -/
theorem distinct (Q : Ideal (𝓞 L)) [Q.IsMaximal] (hn : (n : 𝓞 L) ∉ Q)
    (x z u : A → 𝓞 L) (hx : Function.Injective x) (hxQ : ∀ i, x i ∈ Q)
    (hu : ∀ i, u i ∉ Q) (hd : ∀ i j, x i - x j ∣ u i - u j)
    (c : L) (a : A) (hz : ∀ i, (z i : L) = x i * c)
    (he : ∀ i, z i ^ n = (u a)^(n-1) * u i) (hpos : 0 < n) :
    (∀ i, Ideal.Quotient.mk Q (z i) ≠ 0) ∧ Function.Injective (Ideal.Quotient.mk Q ∘ z) := by
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let r := Ideal.Quotient.mk Q
  have hu' (i : A) : r (u i) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp (hu i)
  have hn' : (n : 𝓞 L ⧸ Q) ≠ 0 := by
    simpa [r] using (show r n ≠ 0 from mt Ideal.Quotient.eq_zero_iff_mem.mp hn)
  have hne (i : A) : r (z i) ≠ 0 := by
    have h := congrArg r (he i)
    rw [map_pow, map_mul, map_pow] at h
    intro h0
    rw [h0,zero_pow hpos.ne'] at h
    exact mul_ne_zero (pow_ne_zero _ (hu' a)) (hu' i) h.symm
  refine ⟨hne, ?_⟩
  intro i j hij
  change r (z i) = r (z j) at hij
  by_contra h
  obtain ⟨d,hd'⟩ := hd i j
  let S := ∑ k ∈ Finset.range n, z i ^ k * z j ^ (n-1-k)
  have cross : z i * (x i - x j) = x i * (z i - z j) := by
    apply Subtype.ext
    change (z i : L) * ((x i : L) - x j) = (x i : L) * ((z i : L) - z j)
    rw [hz, hz]
    ring
  have heq : z i * S = x i * ((u a)^(n-1) * d) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hx.ne h))
    rw [mul_right_comm, cross, mul_assoc, mul_comm (z i - z j), show S * (z i - z j) = _ from
      geom_sum₂_mul (z i) (z j) n, he i, he j, ← mul_sub, hd']
    ring
  have hred := congrArg r heq
  have hi : r (x i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hxQ i)
  simp only [S, map_mul, map_sum, map_pow, hij, hi, zero_mul, geom_sum₂_self] at hred
  exact mul_ne_zero (hne j) (mul_ne_zero hn' (pow_ne_zero _ (hne j))) hred
end SunTame

/- Inertia acts by multiplication on the rescaled roots in the residue field. -/
namespace SunTame
open NumberField
open scoped Pointwise

private lemma scalar_cycle {G A F : Type} [Group G] [MulAction G A] [Nonempty A]
    [Field F] [Finite F] (w : A → Fˣ) (hw : Function.Injective w)
    (ht : ∀ i j : A, ∃ σ : G, σ • i = j)
    (h : ∀ (σ : G) (i j : A), w (σ • i) * w j = w (σ • j) * w i) :
    ∃ σ : G, ∀ i j : A, ∃ k : ℕ, (σ ^ k) • i = j := by
  classical
  obtain ⟨a⟩ := ‹Nonempty A›
  let f (σ : G) := w (σ • a) / w a
  have hact (σ : G) (i : A) : w (σ • i) = f σ * w i := by
    unfold f
    rw [div_mul_eq_mul_div, ← h σ i a, mul_div_cancel_right]
  let χ : G →* Fˣ := {
    toFun := f
    map_one' := by simp [f]
    map_mul' := by
      intro σ τ
      change w ((σ*τ) • a) / w a = f σ * (w (τ • a) / w a)
      rw [mul_smul, hact σ, mul_div_assoc] }
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := χ.range)
  obtain ⟨σ, hσ⟩ := g.prop
  refine ⟨σ, fun i j => ?_⟩
  obtain ⟨τ,hτ⟩ := ht i j
  let t : χ.range := ⟨χ τ, τ, rfl⟩
  obtain ⟨k,hk⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg t)
  have he : χ (σ^k) = χ τ := by
    rw [map_pow, hσ]
    exact congrArg Subtype.val hk
  refine ⟨k, hw ?_⟩
  rw [← hτ, hact, hact τ]
  exact congrArg (fun u => u * w i) he

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [Nonempty A] [MulAction Gal(L/ℚ) A]

theorem tame_cycle {p n : ℕ} [hp : Fact p.Prime] (hn : 0 < n) (hlt : n < p)
    (x u : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hprod : 2 * (∏ i, x i) = (p : 𝓞 L) * (p - 1))
    (hpow : ∀ i, x i ^ n = p * u i)
    (hd : ∀ i j, x i - x j ∣ u i - u j)
    (hu : ∀ i, x i ∣ 2 * u i - (p - 1)) :
    ∃ σ : Gal(L/ℚ), ∀ i j : A, ∃ k : ℕ, (σ ^ k) • i = j := by
  classical
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let I := Q.inertia Gal(L/ℚ)
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let r := Ideal.Quotient.mk Q
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  have hnQ : (n : 𝓞 L) ∉ Q := by
    intro h
    have hnP : (n : ℤ) ∈ P := (Ideal.mem_of_liesOver Q P (n : ℤ)).mpr (by simpa using h)
    exact Nat.not_dvd_of_pos_of_lt hn hlt (by exact_mod_cast Ideal.mem_span_singleton.mp hnP)
  have hxQ (i : A) : x i ∈ Q := by
    apply hQ.isPrime.mem_of_pow_mem n
    rw [hpow]
    exact Ideal.mul_mem_right _ _ hpQ
  have huQ (i : A) : u i ∉ Q := by
    intro h
    have hv := Q.mem_of_dvd (hu i) (hxQ i)
    have h1 : (1 : 𝓞 L) ∈ Q := by
      rw [show (1 : 𝓞 L) = 2 * u i - (p - 1) - 2 * u i + p by ring]
      exact Q.add_mem (Q.sub_mem hv (Ideal.mul_mem_left _ _ h)) hpQ
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
  obtain ⟨c,z,a,hz,hzn⟩ := normalize hn hp.out.pos x u hpow
  obtain ⟨hne,hinj⟩ := distinct Q hnQ x z u hx hxQ huQ hd c a hz hzn hn
  let w (i : A) : Fˣ := Units.mk0 (r (z i)) (hne i)
  have hw : Function.Injective w := fun _ _ h => hinj (congrArg Units.val h)
  have ht (i j : A) : ∃ σ : I, σ • i = j := by
    obtain ⟨σ,hσ,hs⟩ := transitive (p := p) Q x hxQ he hprod i j
    exact ⟨⟨σ,hσ⟩,hs⟩
  have h (σ : I) (i j : A) : w (σ • i) * w j = w (σ • j) * w i := by
    have eq : z (σ.val • i) * (σ.val • z j) = z (σ.val • j) * (σ.val • z i) := by
      apply Subtype.ext
      change (z (σ.val • i) : L) * σ.val (z j : L) = (z (σ.val • j) : L) * σ.val (z i : L)
      rw [hz, hz, hz, hz, map_mul, map_mul, he, he]
      change σ.val (x i : L) * c * _ = σ.val (x j : L) * c * _
      ring
    have fixed (v : 𝓞 L) : r (σ.val • v) = r v := Ideal.Quotient.eq.mpr (σ.prop v)
    have heq := congrArg r eq
    rw [map_mul, map_mul, fixed, fixed] at heq
    exact Units.ext heq
  obtain ⟨σ,hσ⟩ := scalar_cycle w hw ht h
  exact ⟨σ.val,hσ⟩
end SunTame

namespace SunTame
open Polynomial Finset

/-- Divide all the interior binomial coefficients by the prime. -/
lemma binomial {n p : ℕ} (hn : 0 < n) (he : p = n+2) (hp : p.Prime) :
    ∃ g : ℤ[X], g.natDegree < n ∧ 2 * g.eval 0 = (p : ℤ) - 1 ∧
      ∀ {K : Type} [Field K] [CharZero K] (x : K), x ≠ 0 →
        (1 - x)^p = 1 - p*x → x^n = p * aeval x g := by
  let b (k : ℕ) := p.choose (k+2) / p
  let g : ℤ[X] := ∑ k ∈ range n, C (b k : ℤ) * (-X)^k
  have hb (k : ℕ) (hk : k < n) : p * b k = p.choose (k+2) :=
    Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
  refine ⟨g, ?_, ?_, ?_⟩
  · apply lt_of_le_of_lt (b := n - 1) _ (by omega)
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    apply (natDegree_C_mul_le _ _).trans
    simp only [natDegree_pow, natDegree_neg, natDegree_X, mul_one]
    exact Nat.le_sub_one_of_lt (mem_range.mp hk)
  · have hc : g.eval 0 = b 0 := by
      unfold g
      rw [eval_finsetSum, sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [zero_pow hk]
      · simp [hn]
    rw [hc]
    have hd : (p : ℚ) * b 0 = (p : ℚ) * (p - 1) / 2 := by
      rw [← Nat.cast_choose_two]
      exact_mod_cast hb 0 hn
    have ht : 2 * (b 0 : ℚ) = (p : ℚ) - 1 := by
      apply mul_left_cancel₀ (show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero)
      linarith
    exact_mod_cast ht
  · intro K _ _ x hx hx'
    have hc : x^2 * (p * aeval x g) =
        ∑ k ∈ range n, (-x)^(k+2) * (p.choose (k+2) : K) := by
      unfold g
      rw [map_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [← hb k (mem_range.mp hk)]
      simp only [map_mul, map_pow, map_neg, aeval_X, map_natCast, Nat.cast_mul, pow_add]
      ring
    have hr := add_pow (-x) 1 p
    simp only [one_pow, mul_one, ← sub_eq_neg_add] at hr
    rw [hx', he, sum_range_succ, sum_range_succ', sum_range_succ'] at hr
    simp only [← he, zero_add, Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right, pow_zero,
      pow_one, Nat.cast_one, mul_one, (hp.odd_of_ne_two (by omega)).neg_pow] at hr
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [hc, ← pow_add, add_comm 2, ← he]
    linear_combination hr
end SunTame

/- Product of the translated reciprocals. -/
namespace SunTame
open Polynomial Finset OeisA217785
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private closed_form rational_form separable exact_degree from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

lemma split_eval {L : Type} [Field L] [Algebra ℚ L] {f : ℚ[X]} (hs : f.Separable)
    (hsp : (f.map (algebraMap ℚ L)).Splits) (a : L) :
    aeval a f = (f.map (algebraMap ℚ L)).leadingCoeff * ∏ i : f.rootSet L, (a - i.val) := by
  classical
  rw [aeval_def, ← eval_map, hsp.eval_eq_prod_roots]
  congr 1
  rw [← Finset.prod_subtype (f.aroots L).toFinset
    (show ∀ i, i ∈ (f.aroots L).toFinset ↔ i ∈ f.rootSet L by simp [rootSet_def]) (fun i => a - i)]
  rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (show (f.aroots L).Nodup from nodup_roots hs.map)]

lemma series_values {L : Type} [Field L] [CharZero L] (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    aeval (0 : L) f = 1 ∧ 2 * aeval (1 : L) f = ((n : L)+1) * (n+2) := by
  dsimp only
  rw [rational_form, map_sum, map_sum]
  constructor
  · rw [sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [zero_pow hb]
    · simp
  · simp only [map_mul, aeval_C, map_pow, aeval_X, one_pow, mul_one,
      Nat.cast_add, Nat.cast_one]
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring

lemma translated_product {L : Type} [Field L] [CharZero L] (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits →
    2 * (∏ i : f.rootSet L, (1 - i.val⁻¹)) = ((n : L)+2) * (n+1) := by
  classical
  intro f hsp
  obtain ⟨hz,ho⟩ := series_values (L := L) n
  change aeval (0 : L) f = 1 at hz
  change 2 * aeval (1 : L) f = _ at ho
  have hs : f.Separable := separable n
  have he (i : f.rootSet L) : (1 - i.val⁻¹) * (0 - i.val) = 1 - i.val := by
    have hi : i.val ≠ 0 := by
      intro hi
      have hv := (mem_rootSet.mp i.prop).2
      rw [hi, hz] at hv
      exact one_ne_zero hv
    field_simp
    ring
  rw [split_eval hs hsp] at hz ho
  have hv := congrArg (fun t => 2 * ((∏ i : f.rootSet L, (1 - i.val⁻¹)) * t)) hz
  rw [mul_one, mul_left_comm (∏ i : f.rootSet L, (1 - i.val⁻¹)), ← prod_mul_distrib] at hv
  rw [← hv]
  simp_rw [he]
  rw [mul_comm ((n : L)+2)]
  exact ho

end SunTame

/- Apply tame inertia at the prime n+2.

For each original root r put x = 1 - 1/r. The sparse equation gives
(1-x)^p = 1-px. Removing the two lowest terms in the binomial expansion
leaves a monic equation x^n = p g(x) with 2g(0) = p-1. Moreover the
product of the x is f(1)/f(0), so its valuation at p is exactly one.
These are precisely the hypotheses used in the orbit and scaling arguments.
-/
namespace SunTame
open Polynomial Finset NumberField OeisA217785
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private closed_form rational_form separable exact_degree from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

lemma translated_equation {L : Type} [Field L] [CharZero L] {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) :
    1 - r⁻¹ ≠ 0 ∧ (1 - (1 - r⁻¹))^(n+2) = 1 - ((n+2 : ℕ) : L)*(1 - r⁻¹) := by
  obtain ⟨hz,ho⟩ := series_values (L := L) n
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact one_ne_zero (hz.symm.trans hr)
  constructor
  · intro h
    have hr1 : r = 1 := inv_eq_one.mp (sub_eq_zero.mp h).symm
    rw [hr1] at hr
    rw [hr, mul_zero] at ho
    have h1 : (n : L) + 1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    have h2 : (n : L) + 2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    exact mul_ne_zero h1 h2 ho.symm
  · have h := closed_form (R := ℚ) n
    rw [← rational_form] at h
    have hv := congrArg (aeval r) h
    simp only [map_mul, hr, mul_zero, map_add, map_sub, map_one, map_pow, aeval_X,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_ofNat, map_natCast] at hv
    rw [sub_sub_cancel, inv_pow]
    apply mul_left_cancel₀ (pow_ne_zero (n+2) hr0)
    rw [mul_inv_cancel₀ (pow_ne_zero _ hr0)]
    push_cast
    simp only [pow_succ] at hv ⊢
    field_simp
    linear_combination -hv

lemma integral_of_equation {L : Type} [Field L] (x : L) {n p : ℕ} (g : ℤ[X])
    (hd : g.natDegree < n) (he : x^n = p * aeval x g) : IsIntegral ℤ x := by
  have hdeg : (C (p : ℤ) * g).degree < n :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (natDegree_C_mul_le (p : ℤ) g).trans_lt hd)
  refine ⟨_, monic_X_pow_sub hdeg, ?_⟩
  simp [he, aeval_def]

set_option maxHeartbeats 800000 in
/-- The prime n+2 gives a transitive cyclic inertia action, in all degrees. -/
lemma prime_shift_cycle {n : ℕ} (hn : 1 ≤ n) (hp : (n+2).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  classical
  intro f
  have hs : f.Separable := separable n
  let L := f.SplittingField
  let A := f.rootSet L
  have hgal : IsGalois ℚ f.SplittingField :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L := hgal
  let : Fact (n+2).Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let : Nonempty A := Fintype.card_pos_iff.mp (hc.symm ▸ hn)
  obtain ⟨g,hg,h0,hb⟩ := binomial hn rfl hp
  let y (i : A) := 1 - i.val⁻¹
  have hy (i : A) : y i ^ n = ((n+2 : ℕ) : L) * aeval (y i) g := by
    have h := translated_equation (n := n) i.val (mem_rootSet.mp i.prop).2
    exact hb _ h.1 h.2
  let x (i : A) : 𝓞 L := ⟨y i, integral_of_equation _ g hg (hy i)⟩
  let G := g.map (algebraMap ℤ (𝓞 L))
  let u (i : A) := G.eval (x i)
  refine tame_cycle (L := L) (p := n+2) hn (by omega) x u ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    have h : 1 - i.val⁻¹ = 1 - j.val⁻¹ := congrArg Subtype.val hij
    exact Subtype.ext (inv_injective (sub_right_inj.mp h))
  · intro σ i
    apply Subtype.ext
    change 1 - (σ i.val)⁻¹ = σ (1 - i.val⁻¹)
    simp
  · apply (FaithfulSMul.algebraMap_injective (𝓞 L) L)
    rw [map_mul, map_ofNat, map_prod, map_mul, map_natCast, map_sub, map_one, map_natCast]
    change 2 * (∏ i : A, (1 - i.val⁻¹)) = _
    rw [translated_product n (SplittingField.splits f)]
    push_cast
    ring
  · intro i
    have hu : u i = aeval (x i) g := eval_map _ _
    apply (FaithfulSMul.algebraMap_injective (𝓞 L) L)
    rw [map_pow, map_mul, map_natCast, hu, ← aeval_algebraMap_apply]
    exact hy i
  · exact fun i j => sub_dvd_eval_sub _ _ _
  · intro i
    have hG : 2 * G.eval 0 = ((n+2 : ℕ) : 𝓞 L) - 1 := by
      have h := congrArg (algebraMap ℤ (𝓞 L)) h0
      rw [map_mul, map_ofNat, map_sub, map_natCast, map_one] at h
      unfold G
      rw [eval_map, ← map_zero (algebraMap ℤ (𝓞 L)), eval₂_at_apply]
      exact h
    have h := sub_dvd_eval_sub (x i) 0 G
    rw [sub_zero] at h
    rw [← hG, ← mul_sub]
    exact dvd_mul_of_dvd_right h _
end SunTame

/- Short prime cycles in a primitive permutation group. -/
namespace SunCycles
open MulAction Equiv Equiv.Perm
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}

/-- A sufficiently transitive group contains the conjugate by any permutation
of any of its elements whose support is small enough. -/
lemma conjugate_mem {g : Perm A} (hg : g ∈ G)
    (hm : IsMultiplyPretransitive G A g.support.card) (s : Perm A) :
    s * g * s⁻¹ ∈ G := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe g.support)).symm
  let x := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ g.support))
  obtain ⟨h,he⟩ := exists_smul_eq G x (s • x)
  have hd : Disjoint (s⁻¹ * h.val) g := by
    intro a
    by_cases ha : g a = a
    · exact Or.inr ha
    left
    obtain ⟨i,hi⟩ := e.surjective ⟨a,mem_support.mpr ha⟩
    have hxi : x i = a := congrArg Subtype.val hi
    have hh : h.val (x i) = s (x i) :=
      congrArg (fun t : Fin g.support.card ↪ A => t i) he
    rw [mul_apply, ← hxi, hh]
    exact s.symm_apply_apply _
  have eq : s * g * s⁻¹ = h.val * g * h.val⁻¹ := by
    have hh := hd.commute.eq
    calc
      _ = s * (g * (s⁻¹ * h.val)) * h.val⁻¹ := by group
      _ = _ := by rw [← hh]; group
  rw [eq]
  exact G.mul_mem (G.mul_mem h.prop hg) (G.inv_mem h.prop)

lemma short_cycle {g : Perm A} (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hp : g.support.card.Prime) (hs : 2 * g.support.card ≤ Nat.card A + 1) :
    alternatingGroup A ≤ G := by
  classical
  have hp2 := hp.two_le
  let k := Nat.card A - g.support.card - 1
  have hk : k + 1 + g.support.card = Nat.card A := by unfold k; omega
  have hm : IsMultiplyPretransitive G A (k+2) := by
    suffices IsMultiplyPreprimitive G A (k+2) from
      IsMultiplyPreprimitive.isMultiplyPretransitive ..
    apply hG.isMultiplyPreprimitive (s := (g.supportᶜ : Set A))
    · apply Nat.add_left_cancel (n := g.support.card)
      rw [← Set.ncard_coe_finset, Set.ncard_add_ncard_compl, Set.ncard_coe_finset]
      omega
    · omega
    have := isPretransitive_of_isCycle_mem hc hg
    apply IsPreprimitive.of_prime_card
    convert! hp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congr_arg
    ext x
    simp [SubMulAction.mem_ofFixingSubgroup_iff]
  have ht : IsMultiplyPretransitive G A g.support.card :=
    isMultiplyPretransitive_of_le (n := k+2) (by omega) (by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hp.pos
  obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show g.support.card < (Finset.univ : Finset A).card by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  have hb' := notMem_support.mp hb.2
  have hcj := G.mul_mem (conjugate_mem hg ht (swap b a)) (G.inv_mem hg)
  rw [swap_inv, mul_assoc _ g (swap b a), mul_swap_eq_swap_mul, hb', ← mul_assoc, mul_inv_cancel_right] at hcj
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG _ hcj
  apply isThreeCycle_swap_mul_swap_same
  · exact fun h => hb.2 (h.symm ▸ ha)
  · exact fun h => hb.2 (h.symm ▸ apply_mem_support.mpr ha)
  · exact (mem_support.mp ha).symm
end SunCycles

/- From a short cycle and the sign character to the required action. -/
namespace SunCycles
open MulAction Equiv Equiv.Perm Polynomial
variable {A : Type} [Fintype A] [DecidableEq A]

lemma full_cycle {G : Subgroup (Perm A)} (ha : alternatingGroup A ≤ G)
    (hn : 2 ≤ Fintype.card A) (hs : Even (Fintype.card A) → ¬ G ≤ alternatingGroup A) :
    ∃ g ∈ G, g.IsCycleOn (Finset.univ : Finset A) := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨g,hg,_⟩ := Finset.exists_cycleOn (Finset.univ : Finset A)
  refine ⟨g, ?_, hg⟩
  by_cases he : Even (Fintype.card A)
  · by_cases h : g ∈ alternatingGroup A
    · exact ha h
    obtain ⟨s,hs',ho⟩ := Set.not_subset.mp (hs he)
    have hm : s⁻¹ * g ∈ alternatingGroup A := by
      rw [Subgroup.mul_mem_iff_of_index_two alternatingGroup.index_eq_two,
        Subgroup.inv_mem_iff]
      exact iff_of_false ho h
    exact (G.mul_mem_cancel_left (G.inv_mem hs')).mp (ha hm)
  · have hnt : (↑(Finset.univ : Finset A) : Set A).Nontrivial := by
      simpa using (Set.nontrivial_univ (α := A))
    have hm (a : A) : g a ≠ a := hg.apply_ne hnt (Finset.mem_univ _)
    have hc : g.IsCycle := by
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨a,hm a,fun b _ => hg.2 (Finset.mem_univ a) (Finset.mem_univ b)⟩
    have hsup : g.support = Finset.univ :=
      Finset.eq_univ_of_forall fun a => mem_support.mpr (hm a)
    apply ha
    rw [mem_alternatingGroup, hc.sign, hsup, Finset.card_univ,
      (Nat.not_even_iff_odd.mp he).neg_one_pow, neg_neg]

omit [DecidableEq A] in
lemma lift_cycle {B : Type} [Group B] [MulAction B A] {g : Perm A}
    (hg : g ∈ (MulAction.toPermHom B A).range) (hc : g.IsCycleOn (Finset.univ : Finset A)) :
    ∃ σ : B, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  obtain ⟨σ,rfl⟩ := hg
  refine ⟨σ, fun x y => ?_⟩
  obtain ⟨j, _, hj⟩ := hc.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
  rw [← map_pow] at hj
  exact ⟨j,hj⟩

lemma prime_cycle (f : ℚ[X]) (hi : Irreducible f) (hp : f.natDegree.Prime) :
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  classical
  let A := f.rootSet f.SplittingField
  let : Fact f.natDegree.Prime := ⟨hp⟩
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' _ (Gal.prime_degree_dvd_card hi hp)
  let rep := MulAction.toPermHom f.Gal A
  have hrep : Function.Injective rep := by
    rw [injective_iff_map_eq_one]
    intro g he
    ext (x hx)
    exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp he ⟨x,hx⟩)
  let π := rep σ
  have hord : orderOf π = f.natDegree := (orderOf_injective rep hrep σ).trans hσ
  have hc : Fintype.card A = f.natDegree :=
    card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)
  have hcy := isCycle_of_prime_order'' (hc ▸ hp) (hord.trans hc.symm)
  have hsupp : π.support = Finset.univ :=
    Finset.eq_univ_of_card _ (hcy.orderOf.symm.trans (hord.trans hc.symm))
  have hset : {x | π x ≠ x} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact mem_support.mp (hsupp ▸ Finset.mem_univ x)
  apply lift_cycle (g := π) ⟨σ,rfl⟩
  simpa [hset] using hcy.isCycleOn
end SunCycles

/- Vandermonde determinants for arbitrary separable polynomials. -/
namespace SunSign
open Polynomial Finset Matrix Equiv.Perm
variable {n : ℕ} {L : Type} [Field L]

lemma vandermonde_square (r : Fin n → L) :
    (vandermonde r).det ^ 2 = (-1 : L)^(n * (n-1) / 2) *
      ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j) := by
  have hsum : ∑ i : Fin n, (Ioi i).card = n * (n-1) / 2 := by
    simp_rw [Fin.card_Ioi]
    rw [← Finset.sum_range (f := fun i => n - 1 - i), ← sum_range_id]
    exact sum_range_reflect (fun i => i) n
  rw [det_vandermonde, ← hsum, ← prod_pow_eq_pow_sum,
    ← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => r j - r i), ← prod_mul_distrib,
    ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  ring

lemma deriv_at_node (r : Fin n → L) (c : L) (i : Fin n) :
    (derivative (C c * ∏ j, (X - C (r j)))).eval (r i) =
      c * ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j) := by
  rw [derivative_C_mul, derivative_prod_finset, eval_mul, eval_C, eval_finsetSum,
    sum_eq_single i]
  · simp only [derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C,
      Finset.compl_singleton]
  · intro j _ hj
    rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ i⟩), zero_mul]
    simp
  · simp

open scoped Classical
lemma determinant_fixed [CharZero L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (f : ℚ[X]) (e : Fin n ≃ f.rootSet L)
    (he : ∀ σ : Gal(L/ℚ), sign (MulAction.toPermHom Gal(L/ℚ) (f.rootSet L) σ) = 1) :
    ∃ d : ℚ, algebraMap ℚ L d = (vandermonde fun i => (e i).val).det := by
  classical
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let π := MulAction.toPermHom Gal(L/ℚ) (f.rootSet L) σ
  let τ := (e.trans π).trans e.symm
  have hτ (i : Fin n) : e (τ i) = π (e i) := e.apply_symm_apply _
  have hsign : sign τ = 1 := (sign_eq_sign_of_equiv τ π e hτ).trans (he σ)
  let M := vandermonde fun i => (e i).val
  have hmat : M.map σ = M.submatrix τ id := by
    ext i j
    simp only [M, Matrix.map_apply, vandermonde_apply, submatrix_apply, id_eq, hτ, map_pow]
    rfl
  change σ.toRingHom M.det = M.det
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  change (M.map σ).det = _
  rw [hmat, det_permute, hsign]
  simp
end SunSign

/- The derivative at each node and the leading coefficient. -/
namespace SunSign
open Polynomial Finset OeisA217785
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private closed_form rational_form separable exact_degree top_coefficient from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1
variable {L : Type} [Field L] [CharZero L]

lemma sparse_derivative {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) (hr1 : r ≠ 1) :
    (r-1) * aeval r (derivative ((polyS n).map (Int.castRingHom ℚ))) =
      ((n : L)+1) * (n+2) * r^n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  have h := closed_form (R := ℚ) n
  rw [← rational_form] at h
  have hd : derivative ((1-X)^2*f) =
      C ((n+1 : ℕ) : ℚ) * C ((n+2 : ℕ) : ℚ) * X^n * (X-1) := by
    unfold f
    rw [h, derivative_add, derivative_sub, derivative_one, derivative_C_mul, derivative_C_mul,
      derivative_X_pow_succ, show n+2 = (n+1)+1 by omega, derivative_X_pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, pow_succ]
    ring
  have he := congrArg (aeval r) hd
  change aeval r f = 0 at hr
  rw [derivative_mul] at he
  simp only [map_add, map_mul, hr, mul_zero, zero_add, map_pow, aeval_X, map_sub, map_one,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_ofNat, map_natCast] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hr1)
  change (r-1) * aeval r (derivative f) * (r-1) = _
  linear_combination he

lemma node_factorization (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits → ∀ e : Fin n ≃ f.rootSet L,
    f.map (algebraMap ℚ L) = C ((n : L)+1) * ∏ j, (X - C (e j).val) := by
  intro f hsp e
  have hc : (f.map (algebraMap ℚ L)).leadingCoeff = (n : L) + 1 := by
    rw [← coeff_natDegree, natDegree_map_eq_of_injective (algebraMap ℚ L).injective]
    unfold f
    rw [natDegree_map_eq_of_injective Int.cast_injective, exact_degree, coeff_map,
      coeff_map, top_coefficient]
    simp
  apply Polynomial.funext
  intro a
  rw [eval_map, ← aeval_def, SunTame.split_eval (separable n) hsp a, hc, eval_mul, eval_C,
    eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  exact congrArg _ (Fintype.prod_equiv e (fun i => a - (e i).val) (fun x => a - x.val)
    (fun _ => rfl)).symm
end SunSign

/- Discriminant identity in even degree.

Let D be the Vandermonde determinant. Multiplying the derivative
identity over the roots gives
  (n+2)/2 * (-1)^(n(n-1)/2) * D^2 = ((n+2)/(n+1))^n.
If all automorphisms are even, D lies in the base field. The sign
must be positive, then (n+2)/2 must be an odd square. This argument
only needs separability, so it also applies to reducible polynomials.
-/
namespace SunSign
open Polynomial Finset Matrix OeisA217785
variable {L : Type} [Field L] [CharZero L]

set_option maxHeartbeats 800000 in
lemma discriminant_identity {n : ℕ} (hn : Even n) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits → ∀ e : Fin n ≃ f.rootSet L,
    ((n : L)+2)/2 * ((-1 : L)^(n * (n-1) / 2) *
      (vandermonde fun i => (e i).val).det^2) = (((n : L)+2)/(n+1))^n := by
  classical
  intro f hsp e
  let r (i : Fin n) := (e i).val
  have hfac : f.map (algebraMap ℚ L) = C ((n : L)+1) * ∏ j, (X - C (r j)) :=
    node_factorization n hsp e
  have hval (a : L) : aeval a f = ((n : L)+1) * ∏ j, (a - r j) := by
    rw [aeval_def, ← eval_map, hfac, eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  have h₁ : (n : L)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h₂ : (n : L)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  obtain ⟨hz,ho⟩ := SunTame.series_values (L := L) n
  change aeval (0 : L) f = 1 at hz
  change 2 * aeval (1 : L) f = _ at ho
  have hr (i : Fin n) : aeval (r i) f = 0 := (mem_rootSet.mp (e i).prop).2
  have hr1 (i : Fin n) : r i ≠ 1 := by
    intro hi
    have ht := hr i
    rw [hi] at ht
    rw [ht, mul_zero] at ho
    exact mul_ne_zero h₁ h₂ ho.symm
  have hv (i : Fin n) : (r i - 1) * (∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j)) =
      ((n : L)+2) * (r i)^n := by
    have hd := sparse_derivative (n := n) (r i) (hr i) (hr1 i)
    change (r i - 1) * aeval (r i) (derivative f) = _ at hd
    rw [aeval_def, ← eval_map, ← derivative_map, hfac, deriv_at_node r] at hd
    apply mul_left_cancel₀ h₁
    linear_combination hd
  rw [hval] at hz ho
  have hneg (w : Fin n → L) : ∏ j, -w j = ∏ j, w j := by
    simp only [fun j => neg_eq_neg_one_mul (w j), prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      hn.neg_one_pow, one_mul]
  simp only [zero_sub, hneg r] at hz
  have hp : ∏ j, r j = ((n : L)+1)⁻¹ := eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hz)
  have hq : ∏ j, (r j - 1) = ((n : L)+2) / 2 := by
    simp_rw [← neg_sub (1 : L) (r _)]
    rw [hneg (fun j => 1 - r j)]
    apply mul_left_cancel₀ h₁
    apply mul_left_cancel₀ (two_ne_zero (α := L))
    rw [ho]
    ring
  have ht := prod_congr (s₁ := univ) rfl fun i _ => hv i
  rw [prod_mul_distrib, prod_mul_distrib, hq, prod_const, card_univ, Fintype.card_fin,
    prod_pow, hp, ← mul_pow, ← div_eq_mul_inv] at ht
  rw [← ht, vandermonde_square, ← mul_assoc ((-1 : L) ^ _), ← pow_two, pow_right_comm,
    neg_one_sq, one_pow, one_mul]
end SunSign

/- Arithmetic of the square class in even degree. -/
namespace SunSign

lemma exceptional {n : ℕ} (hn : 0 < n) (he : Even n) (d : ℚ)
    (h : ((n : ℚ)+2)/2 * ((-1 : ℚ)^(n * (n-1) / 2) * d^2) =
      (((n : ℚ)+2)/(n+1))^n) :
    ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
  obtain ⟨m,hm⟩ := he
  rw [← two_mul] at hm
  have hpos : 0 < (((n : ℚ)+2)/(n+1))^n := by positivity
  have hh : n * (n-1) / 2 = m * (n-1) := by
    conv_lhs => lhs; lhs; rw [hm]
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hodd : Odd (n-1) := ⟨m-1, by omega⟩
  rw [hh, pow_mul, pow_right_comm, hodd.neg_one_pow] at h
  have hem : Even m := by
    by_contra ho
    rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at h
    have hle : ((n : ℚ)+2)/2 * (-1 * d^2) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [sq_nonneg d])
    exact hpos.not_ge (h ▸ hle)
  rw [hem.neg_one_pow, one_mul] at h
  have hd : d ≠ 0 := by
    intro hd
    rw [hd, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact hpos.ne h
  have hhalf : ((n : ℚ)+2)/2 = ↑(m+1 : ℕ) := by rw [hm]; push_cast; ring
  rw [hhalf] at h
  let a := ((n : ℚ)+2)/(n+1)
  have hs : IsSquare ((m+1 : ℕ) : ℚ) := by
    refine ⟨a^m / d, ?_⟩
    rw [← pow_two, div_pow, ← pow_mul, mul_comm m, ← hm]
    exact (eq_div_iff (pow_ne_zero 2 hd)).mpr h
  obtain ⟨k,hk⟩ := Rat.isSquare_natCast_iff.mp hs
  have hkodd : Odd k := by
    by_contra ho
    have hev := (Nat.not_odd_iff_even.mp ho).mul_right k
    rw [← hk] at hev
    exact (Nat.not_even_iff_odd.mpr (hem.add_odd odd_one)) hev
  obtain ⟨j,rfl⟩ := hkodd
  refine ⟨j, ?_, ?_⟩
  · by_contra! hj
    have : j = 0 := by omega
    rw [this] at hk
    omega
  · nlinarith
end SunSign

/- A cyclic automorphism for the nonexceptional indices. -/
namespace OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1

open Polynomial OeisA217785
open scoped Classical

/-- Rational irreducibility outside the exceptional set and the tame Eisenstein family. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) → ¬ (n+2).Prime →
    Irreducible ((polyS n).map (Int.castRingHom ℚ))

/-- In the remaining composite degrees, the transitive action preserves
no nontrivial partition of the roots. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) → ¬ (n+2).Prime → ¬ n.Prime →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → MulAction.IsPreprimitive (MulAction.toPermHom f.Gal A).range A

/-- A short prime cycle in the primitive action. The prime can be two. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) → ¬ (n+2).Prime → ¬ n.Prime →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (MulAction.toPermHom f.Gal A).range
    Irreducible f → MulAction.IsPreprimitive G A →
      ∃ g ∈ G, g.IsCycle ∧ g.support.card.Prime ∧ 2 * g.support.card ≤ n + 1

section
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private separable exact_degree from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

set_option maxHeartbeats 800000 in
lemma sign_obstruction {n : ℕ} (hn : 1 ≤ n) (he : Even n)
    (hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ¬ (MulAction.toPermHom f.Gal A).range ≤ alternatingGroup A := by
  intro f A h
  have hs : f.Separable := separable n
  let L := f.SplittingField
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let e := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨d,hdet⟩ := SunSign.determinant_fixed (L := L) f e
    (fun σ => Equiv.Perm.mem_alternatingGroup.mp (h ⟨σ,rfl⟩))
  have hid := SunSign.discriminant_identity he (SplittingField.splits f) e
  rw [← hdet] at hid
  apply hx
  apply SunSign.exceptional hn he d
  apply (algebraMap ℚ L).injective
  simpa only [map_mul, map_pow, map_neg, map_one, map_div₀, map_add, map_natCast, map_ofNat]
    using hid

theorem main : H1 → H2 → H3 → OMA.R_OeisA217785_conjecture_4_R1_H1_R1.H1 := by
  intro hi hb hc n hn hx
  right
  by_cases h : (n+2).Prime
  · exact SunTame.prime_shift_cycle hn h
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (MulAction.toPermHom f.Gal A).range
  have hirr : Irreducible f := hi n hn hx h
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  by_cases hp : n.Prime
  · exact SunCycles.prime_cycle f hirr (hd.symm ▸ hp)
  have hprim : MulAction.IsPreprimitive G A := hb n hn hx h hp hirr
  obtain ⟨g,hg,hcy,hp',hs⟩ := hc n hn hx h hp hirr hprim
  have hcard : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hirr.separable (SplittingField.splits f)).trans hd
  have ha : alternatingGroup A ≤ G := SunCycles.short_cycle hprim hg hcy hp' (by
    rw [Nat.card_eq_fintype_card, hcard]; exact hs)
  have hn2 : 2 ≤ Fintype.card A := by have := hp'.two_le; omega
  obtain ⟨τ,ht,htc⟩ := SunCycles.full_cycle ha hn2 (fun he =>
    sign_obstruction hn (hcard ▸ he) hx)
  exact SunCycles.lift_cycle ht htc
end
end OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1
