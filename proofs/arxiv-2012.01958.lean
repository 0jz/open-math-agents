import OMAStatements.S_arxiv_2012_01958
import Mathlib
open MvPolynomial OMA.S_arxiv_2012_01958

private lemma blockInd {ι : Type} [DecidableEq ι] {d : ℕ} (w : ι → ZMod d) (P : Finset ι → Prop)
    (empty : P ∅) (base : ∀ s : Finset ι, s.card = d → (∑ j ∈ s, w j) = 0 → P s)
    (join : ∀ s t : Finset ι, Disjoint s t → P s → P t → P (s ∪ t))
    (q : ℕ) (s : Finset ι) (hc : s.card = d*q) (hw : ∑ j ∈ s, w j = 0) : P s := by
  induction q generalizing s with
  | zero => have h : s = ∅ := Finset.card_eq_zero.mp (by simpa using hc); simpa [h] using empty
  | succ q ih =>
    cases q with
    | zero => exact base s (by simpa using hc) hw
    | succ q =>
      obtain ⟨t, ht, hcard, hsum⟩ := ZMod.erdos_ginzburg_ziv w (s := s) (by rw [hc]; simp only [Nat.mul_succ]; omega)
      have hcomp : P (s \ t) := ih _ (by rw [Finset.card_sdiff_of_subset ht, hc, hcard, Nat.mul_succ]; omega) (by have := Finset.sum_sdiff ht (f := w); rw [hsum, hw, add_zero] at this; exact this)
      simpa [Finset.sdiff_union_of_subset ht] using join (s \ t) t Finset.sdiff_disjoint hcomp (base t hcard hsum)

private lemma diagMono {k : Type} [Field k] {n : ℕ} (e : k) (w : Fin (n+1) → ℕ)
    (s : Fin (n+1) →₀ ℕ) (a : k) : diagAct e w (monomial s a) = monomial s (a * e ^ (∑ i, w i * s i)) := by
  classical
  rw [diagAct, aeval_monomial, monomial_eq, Finsupp.prod_fintype, Finsupp.prod_fintype] <;> try simp
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← pow_mul, ← map_prod, ← Finset.prod_pow_eq_pow_sum, mul_assoc]

private lemma rootDvd {k : Type} [Field k] {n d : ℕ} {e : k} (hr : IsPrimitiveRoot e d)
    (w : Fin (n+1) → ℕ) (p : MvPolynomial (Fin (n+1)) k) (h : diagAct e w p = p)
    (s : Fin (n+1) →₀ ℕ) (hs : s ∈ p.support) : d ∣ ∑ i, w i * s i := by
  classical
  have z := congrArg (coeff s) h
  conv at z => lhs; rw [p.as_sum, map_sum]
  simp only [coeff_sum, diagMono, coeff_monomial, Finset.sum_ite_eq', hs, if_true] at z
  exact (hr.pow_eq_one_iff_dvd _).mp ((mul_eq_left₀ (mem_support_iff.mp hs)).mp z)

private lemma prodMon {ι σ k : Type} [Field k] [DecidableEq σ] (t : Finset ι) (v : ι → σ) :
    (∏ j ∈ t, (X (v j) : MvPolynomial σ k)) = monomial (∑ j ∈ t, Finsupp.single (v j) 1) 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, X, monomial_mul]; simp

private lemma weightSum {ι σ : Type} [Fintype σ] [DecidableEq σ] (t : Finset ι) (v : ι → σ) (w : σ → ℕ) :
    (∑ i, w i * (∑ j ∈ t, Finsupp.single (v j) (1 : ℕ)) i) = ∑ j ∈ t, w (v j) := by
  classical
  simp only [Finsupp.finsetSum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply, mul_ite]

private lemma monMem {k : Type} [Field k] {n d : ℕ} {e : k} (hr : IsPrimitiveRoot e d) (w : Fin (n+1) → ℕ)
    (A : Subalgebra k (MvPolynomial (Fin (n+1)) k))
    (hb : ∀ s : Fin (n+1) →₀ ℕ, (∑ i, s i) = d → d ∣ ∑ i, w i * s i → monomial s 1 ∈ A)
    (s : Fin (n+1) →₀ ℕ) (hc : d ∣ ∑ i, s i) (hw : d ∣ ∑ i, w i * s i) : monomial s 1 ∈ A := by
  classical
  let I := (i : Fin (n+1)) × Fin (s i)
  let v : I → Fin (n+1) := Sigma.fst
  have hprod : (∏ j : I, (X (v j) : MvPolynomial (Fin (n+1)) k)) = monomial s 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    simp [I, v, Fintype.prod_sigma]
  rw [← hprod]
  obtain ⟨q, hq⟩ := hc
  refine blockInd (fun j : I => (w (v j) : ZMod d)) (fun t => (∏ j ∈ t, (X (v j) : MvPolynomial (Fin (n+1)) k)) ∈ A) ?_ ?_ ?_ q _ ?_ ?_
  · simp
  · intro t ht hz
    rw [prodMon]
    apply hb
    · simpa [ht] using weightSum t v (fun _ => 1)
    · rw [weightSum, ← ZMod.natCast_eq_zero_iff]; simpa using hz
  · intro u t hd hu ht
    simpa [Finset.prod_union hd] using A.mul_mem hu ht
  · simpa [I, Fintype.card_sigma] using hq
  · have hz := (ZMod.natCast_eq_zero_iff (∑ i, w i * s i) d).mpr hw
    simpa [I, v, Fintype.sum_sigma, mul_comm] using hz

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01958.main := by
  classical
  intro k _ n d e w _ _ hr _ _ _
  let G : Set (MvPolynomial (Fin (n+1)) k) := {m | ∃ s : Fin (n+1) →₀ ℕ, m = monomial s 1 ∧ ∑ i, s i = d ∧ diagAct e w m = m}
  let A := Algebra.adjoin k G
  ext p
  change (diagAct e w p = p ∧ diagAct e (fun _ => 1) p = p) ↔ p ∈ A
  constructor
  · rintro ⟨h1,h2⟩
    rw [p.as_sum]
    apply A.sum_mem
    intro s hs
    have hm : monomial s 1 ∈ A := monMem hr w A (by
      intro v hv hd
      apply Algebra.subset_adjoin
      exact ⟨v,rfl,hv,by rw [diagMono, (hr.pow_eq_one_iff_dvd _).mpr hd, mul_one]⟩) s (by simpa using rootDvd hr _ p h2 s hs) (rootDvd hr w p h1 s hs)
    simpa [C_mul_monomial] using A.mul_mem (A.algebraMap_mem (coeff s p)) hm
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem m hm =>
      obtain ⟨s,rfl,hs,hm⟩ := hm
      exact ⟨hm, by simp [diagMono, hs, hr.pow_eq_one]⟩
    | algebraMap a => simp
    | add x y hx hy h g => simp [h.1,g.1,h.2,g.2]
    | mul x y hx hy h g => simp [h.1,g.1,h.2,g.2]
