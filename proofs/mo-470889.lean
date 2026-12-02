import OMAStatements.S_mo_470889
import Mathlib

namespace OMA.W259

open MvPolynomial

lemma factor_homog {σ : Type} {n : ℕ} {p q r : MvPolynomial σ ℂ} (hp : p.IsHomogeneous n)
    (hpq : p = q * r) (hp0 : p ≠ 0) : q.IsHomogeneous q.totalDegree := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hpq; exact hp0 hpq
  have hr0 : r ≠ 0 := by rintro rfl; simp at hpq; exact hp0 hpq
  set f : MvPowerSeries σ ℂ := (q : MvPowerSeries σ ℂ) with hf
  set g : MvPowerSeries σ ℂ := (r : MvPowerSeries σ ℂ) with hg
  have hf0 : f ≠ 0 := by rw [hf, Ne, MvPolynomial.coe_eq_zero_iff]; exact hq0
  have hg0 : g ≠ 0 := by rw [hg, Ne, MvPolynomial.coe_eq_zero_iff]; exact hr0
  obtain ⟨dq, hdq, hdqo⟩ := MvPowerSeries.exists_coeff_ne_zero_and_order
    (MvPowerSeries.ne_zero_iff_order_finite.mp hf0)
  obtain ⟨dr, hdr, hdro⟩ := MvPowerSeries.exists_coeff_ne_zero_and_order
    (MvPowerSeries.ne_zero_iff_order_finite.mp hg0)
  set a := dq.degree
  set b := dr.degree
  have hmul := MvPowerSeries.homogeneousComponent_mul_of_le_order (f := f) (g := g)
    (p := a) (q := b) hdqo.le hdro.le
  have hca : MvPowerSeries.homogeneousComponent a f ≠ 0 := by
    intro h
    have := congrArg (MvPowerSeries.coeff dq) h
    rw [MvPowerSeries.coeff_homogeneousComponent, if_pos rfl] at this
    exact hdq (by simpa using this)
  have hcb : MvPowerSeries.homogeneousComponent b g ≠ 0 := by
    intro h
    have := congrArg (MvPowerSeries.coeff dr) h
    rw [MvPowerSeries.coeff_homogeneousComponent, if_pos rfl] at this
    exact hdr (by simpa using this)
  have hprod : MvPowerSeries.homogeneousComponent (a + b) (f * g) ≠ 0 := by
    rw [hmul]; exact mul_ne_zero hca hcb
  obtain ⟨d, hd⟩ : ∃ d, MvPowerSeries.coeff d (MvPowerSeries.homogeneousComponent (a + b) (f * g)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hprod (MvPowerSeries.ext h)
  rw [MvPowerSeries.coeff_homogeneousComponent] at hd
  split_ifs at hd with hdeg
  swap
  · exact absurd rfl hd
  have hfg : f * g = ((p : MvPolynomial σ ℂ) : MvPowerSeries σ ℂ) := by
    rw [hf, hg, ← MvPolynomial.coe_mul, hpq]
  rw [hfg, MvPolynomial.coeff_coe] at hd
  have hdn : d.degree = n := by
    have := hp hd
    rw [Finsupp.degree_eq_weight_one]; exact this
  have htd : q.totalDegree + r.totalDegree = n := by
    rw [← totalDegree_mul_of_isDomain hq0 hr0, ← hpq, hp.totalDegree hp0]
  have haq : a ≤ q.totalDegree := by
    apply le_totalDegree
    rw [mem_support_iff]
    rw [hf, MvPolynomial.coeff_coe] at hdq; exact hdq
  have hbr : b ≤ r.totalDegree := by
    apply le_totalDegree
    rw [mem_support_iff]
    rw [hg, MvPolynomial.coeff_coe] at hdr; exact hdr
  have hab : a = q.totalDegree := by omega
  intro e he
  have h1 : e.degree ≤ q.totalDegree := le_totalDegree (mem_support_iff.mpr he)
  have h2 : f.order ≤ e.degree := by
    apply MvPowerSeries.order_le
    rw [hf, MvPolynomial.coeff_coe]; exact he
  rw [← hdqo] at h2
  have h3 : a ≤ e.degree := by exact_mod_cast h2
  have h4 : (Finsupp.weight 1) e = e.degree := by rw [Finsupp.degree_eq_weight_one]; rfl
  rw [h4]
  omega

lemma list_homog {σ : Type} (l : List (MvPolynomial σ ℂ))
    (hl : ∀ q ∈ l, q.IsHomogeneous 1) : l.prod.IsHomogeneous l.length := by
  induction l with
  | nil => simpa using isHomogeneous_one σ ℂ
  | cons x t ih =>
    rw [List.prod_cons, List.length_cons, add_comm]
    exact (hl x (by simp)).mul (ih (fun q hq => hl q (by simp [hq])))

lemma list_forms {σ : Type} (l : List (MvPolynomial σ ℂ)) (c : ℂ) (hc : c ≠ 0)
    (hl : ∀ q ∈ l, q ≠ 0 ∧ q.IsHomogeneous 1) (hne : l ≠ []) :
    ∃ L : Fin l.length → MvPolynomial σ ℂ, (∀ i, L i ≠ 0 ∧ (L i).IsHomogeneous 1) ∧
      C c * l.prod = ∏ i, L i := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x t =>
    have hx := hl x (by simp)
    refine ⟨Fin.cons (C c * x) (fun i => t[i.1]), ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        refine ⟨mul_ne_zero (by simpa using hc) hx.1, ?_⟩
        simpa using hx.2.C_mul c
      · simp only [Fin.cons_succ]
        exact hl _ (by simp)
    · change C c * (x :: t).prod = ∏ i : Fin (t.length + 1),
        (Fin.cons (C c * x) (fun i : Fin t.length => t[i.1]) : Fin (t.length + 1) → _) i
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, List.prod_cons]
      rw [Fin.prod_univ_getElem]
      ring

end OMA.W259

open MvPolynomial OMA.W259 in
theorem OMA.solution : type_of% @OMA.S_mo_470889.main := by
  intro m n p hp0 hp
  constructor
  · rintro ⟨L, hL, rfl⟩
    refine ⟨fun hn => ?_, fun q hq => ?_⟩
    · subst hn; simp
    · have hirr := UniqueFactorizationMonoid.irreducible_of_factor q hq
      have hdvd := UniqueFactorizationMonoid.dvd_of_mem_factors hq
      obtain ⟨i, -, hi⟩ := (hirr.prime).dvd_finsetProd_iff L |>.mp hdvd
      obtain ⟨r, hr⟩ := hi
      have hq0 : q ≠ 0 := hirr.ne_zero
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact (hL i).1 hr
      have h1 : (L i).totalDegree = 1 := (hL i).2.totalDegree (hL i).1
      have h2 : q.totalDegree + r.totalDegree = 1 := by
        rw [← totalDegree_mul_of_isDomain hq0 hr0, ← hr, h1]
      have h3 : q.totalDegree ≠ 0 := by
        intro h0
        rw [totalDegree_eq_zero_iff_eq_C] at h0
        apply hirr.not_isUnit
        have hc : coeff 0 q ≠ 0 := by
          intro hc; apply hq0; rw [h0, hc, C_0]
        exact (isUnit_iff_eq_C_of_isReduced).mpr ⟨coeff 0 q, IsUnit.mk0 _ hc, h0⟩
      omega
  · rintro ⟨hn1, hfac⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
      simpa using hn1 rfl
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hp0
    obtain ⟨c, hcu, hcC⟩ := (isUnit_iff_eq_C_of_isReduced).mp u.isUnit
    set s := UniqueFactorizationMonoid.factors p with hs
    have hhom : ∀ q ∈ s, q ≠ 0 ∧ q.IsHomogeneous 1 := by
      intro q hq
      have hq0 : q ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_factor q hq).ne_zero
      obtain ⟨r, hr⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hq
      have := factor_homog hp hr hp0
      rw [hfac q hq] at this
      exact ⟨hq0, this⟩
    set l := s.toList with hl
    have hlh : ∀ q ∈ l, q ≠ 0 ∧ q.IsHomogeneous 1 := by
      intro q hq; exact hhom q (Multiset.mem_toList.mp hq)
    have hlprod : l.prod = s.prod := by rw [hl, Multiset.prod_toList]
    have hpC : p = C c * l.prod := by
      rw [hlprod, ← hu, hcC, mul_comm]
    have hlen : l.length = n := by
      have h1 := (list_homog l (fun q hq => (hlh q hq).2)).C_mul c
      rw [← hpC] at h1
      exact h1.inj_right hp hp0
    have hne : l ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    subst hlen
    obtain ⟨L, hL, hLp⟩ := list_forms l c hcu.ne_zero hlh hne
    exact ⟨L, hL, hpC.trans hLp⟩
