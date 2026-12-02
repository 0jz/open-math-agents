import OMAStatements.S_mo_128388

open Filter MvPolynomial

namespace OMA

def oma128_germMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (l : Filter ℕ) (r : R →+* S) : l.Germ R →+* l.Germ S where
  toFun := Germ.map r
  map_zero' := by
    change Germ.map r (↑(fun _ : ℕ => (0 : R)) : l.Germ R) = (↑(fun _ : ℕ => (0 : S)) : l.Germ S)
    simp [Function.comp_def]
  map_one' := by
    change Germ.map r (↑(fun _ : ℕ => (1 : R)) : l.Germ R) = (↑(fun _ : ℕ => (1 : S)) : l.Germ S)
    simp [Function.comp_def]
  map_add' x y := Germ.inductionOn₂ x y fun f g => by
    change Germ.map r (↑(f + g) : l.Germ R) = ↑(r ∘ f + r ∘ g)
    rw [Germ.map_coe]
    congr 1
    funext i
    exact r.map_add _ _
  map_mul' x y := Germ.inductionOn₂ x y fun f g => by
    change Germ.map r (↑(f * g) : l.Germ R) = ↑(r ∘ f * r ∘ g)
    rw [Germ.map_coe]
    congr 1
    funext i
    exact r.map_mul _ _

lemma oma128_surj {R : Type*} [CommSemiring R] (l : Filter ℕ) :
    Function.Surjective (Germ.coeRingHom (R := R) l) := by
  intro x
  exact Germ.inductionOn x (fun f => ⟨f, rfl⟩)

abbrev oma128_at (R : Type*) [CommSemiring R] (i : ℕ) : (ℕ → R) →+* R :=
  Pi.evalRingHom (fun _ => R) i

abbrev oma128_pi {R S : Type*} [CommSemiring R] [CommSemiring S] (r : R →+* S) :
    (ℕ → R) →+* (ℕ → S) := RingHom.pi (fun i => r.comp (oma128_at R i))

lemma oma128_ueval {R S : Type*} [CommSemiring R] [CommSemiring S] (l : Filter ℕ)
    (r : R →+* S) (q : Polynomial (ℕ → R)) (x : ℕ → S) :
    (Polynomial.map (Germ.coeRingHom l) q).eval₂ (oma128_germMap l r) (Germ.coeRingHom l x) =
      Germ.coeRingHom l (fun i => (q.map (oma128_at R i)).eval₂ r (x i)) := by
  rw [Polynomial.eval₂_map]
  have h : (oma128_germMap l r).comp (Germ.coeRingHom l) = (Germ.coeRingHom l).comp (oma128_pi r) := by
    ext1 f
    exact Germ.map_coe r f
  rw [h, ← Polynomial.hom_eval₂]
  congr 1
  funext i
  change oma128_at S i (q.eval₂ (oma128_pi r) x) = _
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  rfl

lemma oma128_meval {R S σ : Type*} [CommSemiring R] [CommSemiring S] (l : Filter ℕ)
    (r : R →+* S) (q : MvPolynomial σ (ℕ → R)) (x : σ → ℕ → S) :
    eval₂ (oma128_germMap l r) (fun j => Germ.coeRingHom l (x j)) (map (Germ.coeRingHom l) q) =
      Germ.coeRingHom l (fun i => eval₂ r (fun j => x j i) (map (oma128_at R i) q)) := by
  rw [MvPolynomial.eval₂_map]
  have h : (oma128_germMap l r).comp (Germ.coeRingHom l) = (Germ.coeRingHom l).comp (oma128_pi r) := by
    ext1 f
    exact Germ.map_coe r f
  rw [h]
  change eval₂ ((Germ.coeRingHom l).comp (oma128_pi r)) (⇑(Germ.coeRingHom l) ∘ x) q = _
  rw [← MvPolynomial.eval₂_comp_left]
  congr 1
  funext i
  change oma128_at S i (eval₂ (oma128_pi r) x q) = _
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map]
  rfl

lemma oma128_lift {R : Type*} [CommSemiring R] {n : ℕ} (d : ℕ)
    (f : ℕ → MvPolynomial (Fin n) R) (hf : ∀ i, (f i).totalDegree ≤ d) :
    ∃ q : MvPolynomial (Fin n) (ℕ → R), ∀ i, map (oma128_at R i) q = f i := by
  classical
  let T : Finset (Fin n →₀ ℕ) := (Finset.Iic (fun _ : Fin n => d)).image Finsupp.equivFunOnFinite.symm
  have hs (i : ℕ) : (f i).support ⊆ T := by
    intro s hs
    refine Finset.mem_image.mpr ⟨s, Finset.mem_Iic.mpr (fun a => ?_), Finsupp.equivFunOnFinite.symm_apply_apply s⟩
    refine le_trans ?_ ((le_totalDegree hs).trans (hf i))
    change s a ≤ ∑ j ∈ s.support, s j
    by_cases ha : a ∈ s.support
    · exact Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) ha
    · simp [Finsupp.notMem_support_iff.mp ha]
  refine ⟨∑ s ∈ T, monomial s (fun i => coeff s (f i)), fun i => ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  rw [← Finset.sum_subset (hs i)]
  · exact support_sum_monomial_coeff (f i)
  · intro s _ hs
    have hz := notMem_support_iff.mp hs
    change monomial s (coeff s (f i)) = 0
    simp [hz]

lemma oma128_coeff {R : Type*} [Field R] (U : Ultrafilter ℕ) (q : Polynomial (ℕ → R))
    (j : ℕ) (h : (q.map (Germ.coeRingHom (↑U : Filter ℕ))).coeff j ≠ 0) :
    ∀ᶠ i in (↑U : Filter ℕ), (q.map (oma128_at R i)).coeff j ≠ 0 := by
  simp only [Polynomial.coeff_map] at h ⊢
  by_contra hh
  apply h
  change (↑(q.coeff j) : (↑U : Filter ℕ).Germ R) = (↑(0 : ℕ → R) : (↑U : Filter ℕ).Germ R)
  apply Germ.coe_eq.mpr
  exact (U.eventually_not.mpr hh).mono (fun i hi => not_not.mp hi)

lemma oma128_closed {R : Type*} [Field R] [IsAlgClosed R] (U : Ultrafilter ℕ) :
    IsAlgClosed ((↑U : Filter ℕ).Germ R) := by
  classical
  let l : Filter ℕ := ↑U
  apply IsAlgClosed.of_exists_root
  intro p hm hp
  obtain ⟨q, hq⟩ := Polynomial.map_surjective _ (oma128_surj (R := R) l) p
  have hd : 0 < p.natDegree := hm.natDegree_pos.mpr (fun h => hp.not_isUnit (h ▸ isUnit_one))
  have hc := oma128_coeff U q p.natDegree (by rw [hq, hm.coeff_natDegree]; exact one_ne_zero)
  have hr : ∀ᶠ i in l, ∃ y : R, (q.map (oma128_at R i)).eval y = 0 := by
    filter_upwards [hc] with i hi
    apply IsAlgClosed.exists_root
    have hn := hd.trans_le (Polynomial.le_natDegree_of_ne_zero hi)
    exact ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hn)
  let x : ℕ → R := fun i => if hi : ∃ y : R, (q.map (oma128_at R i)).eval y = 0 then hi.choose else 0
  have hx : ∀ᶠ i in l, (q.map (oma128_at R i)).eval (x i) = 0 := by
    filter_upwards [hr] with i hi
    simpa only [x, dif_pos hi] using hi.choose_spec
  refine ⟨Germ.coeRingHom l x, ?_⟩
  have hi : oma128_germMap l (RingHom.id R) = RingHom.id (l.Germ R) := by
    ext1 y
    change Germ.map (@id R) y = y
    simp only [Germ.map_id, id_eq]
  have h := oma128_ueval l (RingHom.id R) q x
  rw [hq, hi, Polynomial.eval₂_id] at h
  simp only [Polynomial.eval₂_id] at h
  rw [h]
  exact Germ.coe_eq.mpr hx

lemma oma128_zero {K E : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed E]
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K) (h : Ideal.span (Set.range f) ≠ ⊤) :
    ∃ x : Fin n → E, ∀ j, eval₂ (algebraMap K E) x (f j) = 0 := by
  let I := Ideal.span (Set.range f)
  have hn : zeroLocus E I ≠ ∅ := by
    intro he
    apply h
    have hh := vanishingIdeal_zeroLocus_eq_radical (K := E) I
    rw [he, vanishingIdeal_empty] at hh
    exact Ideal.radical_eq_top.mp hh.symm
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hn
  exact ⟨x, fun j => hx _ (Ideal.subset_span (Set.mem_range_self j))⟩

lemma oma128_proper {K E : Type*} [Field K] [Field E] (r : K →+* E)
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K) (x : Fin n → E)
    (hx : ∀ j, eval₂ r x (f j) = 0) : Ideal.span (Set.range f) ≠ ⊤ := by
  have h : Ideal.span (Set.range f) ≤ RingHom.ker (eval₂Hom r x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hx j
  intro he
  have h1 := h (show 1 ∈ Ideal.span (Set.range f) by simp [he])
  exact one_ne_zero ((map_one (eval₂Hom r x)).symm.trans h1)

lemma oma128_rank_helper {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (x : Fin n → E) (D : Fin n → ℕ) (hi : ∀ i, IsIntegral K (x i))
    (hd : ∀ i, (minpoly K (x i)).natDegree ≤ D i) :
    ∃ F : IntermediateField K E, FiniteDimensional K F ∧ Module.finrank K F ≤ ∏ i, D i ∧
      ∀ i, x i ∈ F := by
  classical
  suffices h : ∀ t : Finset (Fin n), ∃ F : IntermediateField K E,
      FiniteDimensional K F ∧ Module.finrank K F ≤ ∏ i ∈ t, D i ∧ ∀ i ∈ t, x i ∈ F by
    simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨F, hF, hD, hmem⟩ := ih
    let G := IntermediateField.adjoin K {x i}
    let hG : FiniteDimensional K G := IntermediateField.adjoin.finiteDimensional (hi i)
    refine ⟨G ⊔ F, inferInstance, ?_, ?_⟩
    · rw [Finset.prod_insert hit]
      exact (IntermediateField.finrank_sup_le G F).trans
        (Nat.mul_le_mul ((IntermediateField.adjoin.finrank (hi i)).trans_le (hd i)) hD)
    · intro a ha
      rcases Finset.mem_insert.mp ha with he | he
      · subst a
        exact (le_sup_left : G ≤ G ⊔ F) (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))
      · exact (le_sup_right : F ≤ G ⊔ F) (hmem a he)

end OMA

open OMA in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_128388.main := by
  classical
  intro k hk n m d
  by_contra hh
  push Not at hh
  choose f hf hp hb using hh
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let l : Filter ℕ := ↑U
  let A := AlgebraicClosure k
  let K := l.Germ k
  let E := l.Germ A
  let r : K →+* E := oma128_germMap l (algebraMap k A)
  let alg : Algebra K E := r.toAlgebra
  have hclosed : IsAlgClosed E := oma128_closed U
  have hq (j : Fin m) := oma128_lift (d j) (fun i => f i j) (fun i => hf i j)
  choose q hq using hq
  let g (j : Fin m) : MvPolynomial (Fin n) K := map (Germ.coeRingHom l) (q j)
  have hz (i : ℕ) := oma128_zero (E := A) (f i) (hp i)
  choose z hz using hz
  have hg : Ideal.span (Set.range g) ≠ ⊤ := by
    apply oma128_proper r g (fun a => Germ.coeRingHom l (fun i => z i a))
    intro j
    change eval₂ r _ (map (Germ.coeRingHom l) (q j)) = 0
    rw [oma128_meval]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun i => by simpa only [hq] using hz i j)
  obtain ⟨w, hw⟩ := oma128_zero (E := AlgebraicClosure K) g hg
  let e : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
  have hcomp : e.toRingHom.comp (algebraMap K (AlgebraicClosure K)) = r := by
    ext1 s
    exact e.commutes s
  have hx (a : Fin n) := oma128_surj (R := A) l (e (w a))
  choose x hx using hx
  have hs : ∀ᶠ i in l, ∀ j, eval₂ (algebraMap k A) (fun a => x a i) (f i j) = 0 := by
    rw [eventually_all]
    intro j
    have hh := congrArg e (hw j)
    rw [map_zero] at hh
    change e.toRingHom (eval₂ (algebraMap K (AlgebraicClosure K)) w (g j)) = 0 at hh
    rw [eval₂_comp_left, hcomp] at hh
    change eval₂ r (fun a => e (w a)) (g j) = 0 at hh
    simp only [← hx] at hh
    change eval₂ r _ (map (Germ.coeRingHom l) (q j)) = 0 at hh
    rw [oma128_meval] at hh
    filter_upwards [Germ.coe_eq.mp hh] with i hi
    simpa only [hq] using hi
  have hpq (a : Fin n) := Polynomial.map_surjective _ (oma128_surj (R := k) l) (minpoly K (w a))
  choose P hP using hpq
  have hdeg : ∀ᶠ i in l, ∀ a, (minpoly k (x a i)).natDegree ≤ (P a).natDegree := by
    rw [eventually_all]
    intro a
    have hint : IsIntegral K (w a) := Algebra.IsIntegral.isIntegral _
    have hc := oma128_coeff U (P a) (minpoly K (w a)).natDegree
      (by rw [hP, (minpoly.monic hint).coeff_natDegree]; exact one_ne_zero)
    have hh := congrArg e (minpoly.aeval K (w a))
    rw [map_zero] at hh
    change e.toRingHom ((minpoly K (w a)).eval₂ (algebraMap K (AlgebraicClosure K)) (w a)) = 0 at hh
    rw [Polynomial.hom_eval₂, hcomp] at hh
    change (minpoly K (w a)).eval₂ r (e (w a)) = 0 at hh
    rw [← hx a, ← hP a, oma128_ueval] at hh
    filter_upwards [hc, Germ.coe_eq.mp hh] with i hi hr
    have hn : (P a).map (oma128_at k i) ≠ 0 := by
      intro hz
      rw [hz, Polynomial.coeff_zero] at hi
      exact hi rfl
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd k (x a i) hr) hn).trans Polynomial.natDegree_map_le
  let B : ℕ := ∏ a, (P a).natDegree
  have hB : ∀ᶠ i in l, B ≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop B)
  obtain ⟨i, hsi, hdi, hBi⟩ := (hs.and (hdeg.and hB)).exists
  obtain ⟨F, hF, hdim, hxF⟩ := oma128_rank_helper (fun a => x a i) (fun a => (P a).natDegree)
    (fun _ => Algebra.IsIntegral.isIntegral _) hdi
  let y : Fin n → F := fun a => ⟨x a i, hxF a⟩
  obtain ⟨j, hj⟩ := hb i F inferInstance inferInstance hF (hdim.trans hBi) y
  apply hj
  apply F.val.injective
  rw [map_zero]
  change F.val.toRingHom (eval₂ (algebraMap k F) y (f i j)) = 0
  rw [eval₂_comp_left]
  exact hsi j
