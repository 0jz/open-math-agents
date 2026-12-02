import OMAStatements.S_mo_195070

namespace OMA.MODisk
open scoped RealInnerProductSpace Topology
open Finset Filter
abbrev E := EuclideanSpace ℝ (Fin 2)

lemma dot_coords (x y : E) : ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

lemma disk_iff (x p q : E) :
    x ∈ Metric.closedBall (midpoint ℝ p q) (dist p q / 2) ↔ ⟪x-p, x-q⟫ ≤ 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm, dist_eq_norm]
  have hm : x - midpoint ℝ p q = (1 / 2 : ℝ) • ((x-p) + (x-q)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, ← one_div]
    module
  rw [hm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hh : p - q = (x-q) - (x-p) := by abel
  rw [hh]
  have h1 := norm_add_sq_real (x-p) (x-q)
  have h2 := norm_sub_sq_real (x-q) (x-p)
  rw [← real_inner_comm (x-q) (x-p)] at h2
  have h3 := norm_nonneg ((x-p)+(x-q))
  have h4 := norm_nonneg ((x-q)-(x-p))
  constructor <;> intro h
  · have hle : ‖x-p+(x-q)‖ ≤ ‖x-q-(x-p)‖ := by linarith
    have := pow_le_pow_left₀ h3 hle 2
    linarith
  · have hle : ‖x-p+(x-q)‖ ^ 2 ≤ ‖x-q-(x-p)‖ ^ 2 := by linarith
    have := (sq_le_sq₀ h3 h4).mp hle
    linarith

noncomputable def memberDots (S : Finset E) (p q : E) : Finset E := by
  classical
  exact S.filter (fun x => ⟪x-p,x-q⟫ ≤ 0)

lemma memDots {S : Finset E} {p q x : E} : x ∈ memberDots S p q ↔ x ∈ S ∧ ⟪x-p,x-q⟫ ≤ 0 := by
  classical
  simp [memberDots]

lemma countDots (S : Finset E) (p q : E) : S_mo_195070.diameterDiskCount S p q = (memberDots S p q).card := by
  classical
  unfold S_mo_195070.diameterDiskCount
  congr 1
  ext x
  simp only [memDots, mem_filter, disk_iff]

lemma dotCountMono {S T : Finset E} (hst : S ⊆ T) (p q : E) :
    (memberDots S p q).card ≤ (memberDots T p q).card := by
  apply card_le_card
  intro x hx
  exact memDots.mpr ⟨hst (memDots.mp hx).1, (memDots.mp hx).2⟩

lemma firstMem {S : Finset E} {p q : E} (hp : p ∈ S) : p ∈ memberDots S p q := by
  simp [memDots, hp]

lemma lastMem {S : Finset E} {p q : E} (hq : q ∈ S) : q ∈ memberDots S p q := by
  simp [memDots, hq]

lemma minBall (S : Finset E) (hS : S.Nonempty) :
    ∃ (c : E) (R : ℝ), (∀ x ∈ S, ‖x-c‖ ^ 2 ≤ R) ∧
      c ∈ convexHull ℝ {x | x ∈ S ∧ ‖x-c‖ ^ 2 = R} := by
  classical
  let f : E → ℝ := fun c => S.sup' hS (fun x => ‖x-c‖ ^ 2)
  have cont : Continuous f := Continuous.finset_sup'_apply hS (fun i _ => by fun_prop)
  obtain ⟨a, ha⟩ := hS.exists_mem
  let K := Metric.closedBall a (Real.sqrt (f a))
  have ak : a ∈ K := by simp [K, Real.sqrt_nonneg]
  obtain ⟨c, ck, hc⟩ := (isCompact_closedBall a (Real.sqrt (f a))).exists_isMinOn ⟨a,ak⟩ cont.continuousOn
  have leF (c x : E) (hx : x ∈ S) : ‖x-c‖ ^ 2 ≤ f c := Finset.le_sup' (fun x => ‖x-c‖ ^ 2) hx
  have minF (y : E) : f c ≤ f y := by
    by_cases hy : y ∈ K
    · exact hc hy
    · have hlt : Real.sqrt (f a) < ‖a-y‖ := by
        simpa [K, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev y a, not_le] using hy
      have h0 : 0 ≤ f a := le_trans (sq_nonneg _) (leF a a ha)
      have h1 := Real.sq_sqrt h0
      have h2 := (sq_lt_sq₀ (Real.sqrt_nonneg (f a)) (norm_nonneg (a-y))).mpr hlt
      exact (hc ak).trans (by linarith [leF y a ha])
  refine ⟨c, f c, fun x hx => leF c x hx, ?_⟩
  let B : Set E := {x | x ∈ S ∧ ‖x-c‖ ^ 2 = f c}
  change c ∈ convexHull ℝ B
  have bn : B.Nonempty := by
    obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' hS (fun x => ‖x-c‖ ^ 2)
    exact ⟨x,hx,he.symm⟩
  have bf : B.Finite := S.finite_toSet.subset (fun _ h => h.1)
  obtain ⟨v,hv,hnear⟩ := exists_norm_eq_iInf_of_complete_convex
    (bn.mono (subset_convexHull ℝ B)) (bf.isCompact_convexHull (𝕜 := ℝ)).isComplete (convex_convexHull ℝ B) c
  by_contra h
  have hv0 : 0 < ‖v-c‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fun he => h (sub_eq_zero.mp he ▸ hv)))
  have proj := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ B) hv).mp hnear
  have act (x : E) (hx : x ∈ B) : ‖v-c‖ ^ 2 ≤ ⟪x-c,v-c⟫ := by
    have hp := proj x (subset_convexHull ℝ B hx)
    have h1 : c-v = -(v-c) := by abel
    have h2 : x-v = (x-c)-(v-c) := by abel
    rw [h1,h2, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, ← real_inner_comm (v-c) (x-c)] at hp
    linarith
  have he : ∀ᶠ t : ℝ in 𝓝 0, t < 1 ∧ ∀ x ∈ S, x ∉ B → ‖x-(c+t • (v-c))‖ ^ 2 < f c := by
    refine (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).and ?_
    refine (S.eventually_all).mpr ?_
    intro x hx
    by_cases hb : x ∈ B
    · simp [hb]
    have hlt : ‖x-c‖ ^ 2 < f c := lt_of_le_of_ne (leF c x hx) (fun he => hb ⟨hx,he⟩)
    have co : Continuous (fun t : ℝ => ‖x-(c+t • (v-c))‖ ^ 2) := by fun_prop
    exact (co.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)).mono (fun _ ht _ => ht)
  obtain ⟨t,ht,ht1,he⟩ := he.exists_gt
  apply (not_lt_of_ge (minF (c+t • (v-c))))
  rw [show f (c+t • (v-c)) = S.sup' hS (fun x => ‖x-(c+t • (v-c))‖ ^ 2) from rfl, Finset.sup'_lt_iff]
  intro x hx
  by_cases hb : x ∈ B
  · have h1 : x-(c+t • (v-c)) = (x-c)-t • (v-c) := by abel
    rw [h1, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht, real_inner_smul_right, hb.2]
    have hh := mul_le_mul_of_nonneg_left (act x hb) ht.le
    have hh2 := mul_pos (mul_pos ht (sub_pos.mpr ht1)) hv0
    nlinarith
  · exact he x hx hb

lemma capForm (x p q c : E) (R : ℝ) (hp : ‖p-c‖^2 = R) :
    ⟪x-p,x-q⟫ = ‖x-c‖^2 - R + ⟪p-x,(p-c)+(q-c)⟫ := by
  rw [← real_inner_self_eq_norm_sq] at hp ⊢
  simp only [dot_coords, PiLp.sub_apply, PiLp.add_apply] at hp ⊢
  linear_combination -hp

lemma capAffine (p q r d c : E) (a b e : ℝ) (hs : a+b+e=1)
    (hd : a • p + b • q + e • r = d) (hr : ‖p-c‖^2 = ‖q-c‖^2) :
    ⟪p-d,(p-c)+(q-c)⟫ = e * ⟪p-r,(p-c)+(q-c)⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hr
  have h0 := congrArg (fun u : E => u 0) hd
  have h1 := congrArg (fun u : E => u 1) hd
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  simp only [dot_coords, PiLp.sub_apply, PiLp.add_apply] at hr ⊢
  linear_combination (p 0 - c 0 + (q 0 - c 0)) * h0 + (p 1 - c 1 + (q 1 - c 1)) * h1 +
    (p 0 * (p 0-c 0+(q 0-c 0)) + p 1 * (p 1-c 1+(q 1-c 1))) * (-hs) + b * hr

lemma capCenter (p q c : E) (hr : ‖p-c‖^2 = ‖q-c‖^2) :
    ⟪p-c,(p-c)+(q-c)⟫ = ‖(p-c)+(q-c)‖^2 / 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hr
  rw [← real_inner_self_eq_norm_sq]
  simp only [dot_coords, PiLp.sub_apply, PiLp.add_apply] at hr ⊢
  linear_combination hr / 2

lemma capTest (p q r c x : E) (R a b e A B F : ℝ)
    (hp : ‖p-c‖^2 = R) (hq : ‖q-c‖^2 = R) (hx : ‖x-c‖^2 ≤ R)
    (hs : a+b+e=1) (hc : a • p + b • q + e • r = c) (he : 0 < e)
    (hS : A+B+F=1) (hX : A • p + B • q + F • r = x) (hF : F ≤ 0) :
    ⟪x-p,x-q⟫ ≤ 0 := by
  have hr := hp.trans hq.symm
  have h1 := capAffine p q r c c a b e hs hc hr
  have h2 := capAffine p q r x c A B F hS hX hr
  rw [capCenter p q c hr] at h1
  have hn : 0 ≤ ⟪p-r,(p-c)+(q-c)⟫ := by
    apply nonneg_of_mul_nonneg_right _ he
    rw [← h1]
    positivity
  rw [capForm x p q c R hp, h2]
  linarith [mul_nonpos_of_nonpos_of_nonneg hF hn]

lemma inTri (p q r x : E) (a b e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hs : a+b+e=1) (hx : a • p + b • q + e • r = x) :
    ⟪x-p,x-q⟫ ≤ 0 ∨ ⟪x-q,x-r⟫ ≤ 0 ∨ ⟪x-r,x-p⟫ ≤ 0 := by
  by_contra! h
  have hv : a • (x-p) + b • (x-q) + e • (x-r) = 0 := by
    calc
      _ = (a+b+e) • x - (a • p + b • q + e • r) := by module
      _ = _ := by rw [hs, hx, one_smul, sub_self]
  have htest (u : E) : a * ⟪u,x-p⟫ + b * ⟪u,x-q⟫ + e * ⟪u,x-r⟫ = 0 := by
    simpa only [inner_add_right, real_inner_smul_right, inner_zero_right] using
      congrArg (fun v : E => ⟪u,v⟫) hv
  rw [← real_inner_comm (x-r) (x-p)] at h
  by_cases ha0 : 0 < a
  · have h0 : x-p ≠ 0 := by rintro h0; rw [h0, inner_zero_left] at h; linarith [h.1]
    have hh := htest (x-p)
    rw [real_inner_self_eq_norm_sq] at hh
    linarith [mul_pos ha0 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0)),
      mul_nonneg hb h.1.le, mul_nonneg he h.2.2.le]
  · have ha' : a = 0 := by linarith
    have hh := htest (x-q)
    rw [ha', zero_mul, zero_add, real_inner_self_eq_norm_sq] at hh
    by_cases he0 : 0 < e
    · linarith [mul_nonneg hb (sq_nonneg ‖x-q‖), mul_pos he0 h.2.1]
    · have hb1 : b = 1 := by linarith
      have he' : e = 0 := by linarith
      subst a; subst b; subst e
      simp at hx
      rw [← hx, sub_self, inner_zero_left] at h
      linarith [h.2.1]

lemma inPair (p q c x : E) (R a b : ℝ) (hpq : p ≠ q)
    (hp : ‖p-c‖^2 = R) (hq : ‖q-c‖^2 = R) (hx : ‖x-c‖^2 ≤ R)
    (hs : a+b=1) (hc : a • p + b • q = c) : ⟪x-p,x-q⟫ ≤ 0 := by
  have hpc : p-c = b • (p-q) := by
    calc
      _ = (a+b) • p - (a • p + b • q) := by rw [hs, hc, one_smul]
      _ = _ := by module
  have hqc : q-c = a • (q-p) := by
    calc
      _ = (a+b) • q - (a • p + b • q) := by rw [hs, hc, one_smul]
      _ = _ := by module
  have hr := hp.trans hq.symm
  rw [hpc,hqc,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_sub_rev q p,
    mul_pow,mul_pow,sq_abs,sq_abs] at hr
  have h0 : ‖p-q‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq))
  have h1 : b^2 = a^2 := mul_right_cancel₀ h0 hr
  have h2 : a=b := by nlinarith [congrArg (fun z : ℝ => (a-b)*z) hs]
  rw [capForm x p q c R hp, hpc, hqc, h2]
  have hz : b • (p-q) + b • (q-p) = 0 := by module
  rw [hz, inner_zero_right]
  linarith

lemma supported (S : Finset E) (hS : 2 ≤ S.card) (c : E) (R : ℝ)
    (hall : ∀ x ∈ S, ‖x-c‖^2 ≤ R)
    (hc : c ∈ convexHull ℝ {x | x ∈ S ∧ ‖x-c‖^2 = R}) :
      (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ x ∈ S, ⟪x-p,x-q⟫ ≤ 0) ∨
      (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ q ≠ r ∧ r ≠ p ∧
        ∀ x ∈ S, ⟪x-p,x-q⟫ ≤ 0 ∨ ⟪x-q,x-r⟫ ≤ 0 ∨ ⟪x-r,x-p⟫ ≤ 0) := by
  classical
  obtain ⟨ι, inst, z, w, hz, hi, hw, hs, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hc
  have zn (i : ι) : z i ∈ S ∧ ‖z i-c‖^2 = R := hz ⟨i,rfl⟩
  have hN : 0 < Fintype.card ι := by
    by_contra! h
    have := Fintype.card_eq_zero_iff.mp (by omega : Fintype.card ι = 0)
    simp at hs
  have : Nonempty ι := Fintype.card_pos_iff.mp hN
  have hb : Fintype.card ι ≤ 3 := by
    have hle := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [finrank_euclideanSpace_fin] at hle
    have hh := hi.finrank_vectorSpan_add_one
    omega
  interval_cases hcard : Fintype.card ι
  · let e := (Fintype.equivFinOfCardEq hcard).symm
    have h1 : w (e 0) = 1 := by simpa [← e.sum_comp] using hs
    have h2 : z (e 0) = c := by simpa [← e.sum_comp, h1] using hsum
    have h0 : R = 0 := by simpa [h2] using (zn (e 0)).2.symm
    obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hzero (x : E) (hx : x ∈ S) : x = c := by
      have hh := hall x hx
      rw [h0] at hh
      by_contra hn
      exact (not_lt_of_ge hh) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))
    exact (hpq ((hzero p hp).trans (hzero q hq).symm)).elim
  · let e := (Fintype.equivFinOfCardEq hcard).symm
    have h1 : w (e 0) + w (e 1) = 1 := by simpa [← e.sum_comp, Fin.sum_univ_two] using hs
    have h2 : w (e 0) • z (e 0) + w (e 1) • z (e 1) = c := by
      simpa [← e.sum_comp, Fin.sum_univ_two] using hsum
    have hn : z (e 0) ≠ z (e 1) := fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective (hi.injective h))
    exact Or.inl ⟨_, (zn _).1, _, (zn _).1, hn, fun x hx =>
      inPair _ _ _ _ _ _ _ hn (zn _).2 (zn _).2 (hall x hx) h1 h2⟩
  · let e := (Fintype.equivFinOfCardEq hcard).symm
    have h1 : w (e 0) + w (e 1) + w (e 2) = 1 := by
      simpa [← e.sum_comp, Fin.sum_univ_three, add_assoc] using hs
    have h2 : w (e 0) • z (e 0) + w (e 1) • z (e 1) + w (e 2) • z (e 2) = c := by
      simpa [← e.sum_comp, Fin.sum_univ_three, add_assoc] using hsum
    have hij : Function.Injective (z ∘ e) := hi.injective.comp e.injective
    have htop : affineSpan ℝ (Set.range z) = ⊤ :=
      hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa using hcard)
    refine Or.inr ⟨z (e 0), (zn _).1, z (e 1), (zn _).1, z (e 2), (zn _).1,
      fun he => (by decide : (0 : Fin 3) ≠ 1) (hij he),
      fun he => (by decide : (1 : Fin 3) ≠ 2) (hij he),
      fun he => (by decide : (2 : Fin 3) ≠ 0) (hij he), ?_⟩
    intro x hx
    have hmem : x ∈ affineSpan ℝ (Set.range z) := by rw [htop]; trivial
    obtain ⟨v, hv, hvs⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hmem
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hv] at hvs
    have h3 : v (e 0) + v (e 1) + v (e 2) = 1 := by
      simpa [← e.sum_comp, Fin.sum_univ_three, add_assoc] using hv
    have h4 : v (e 0) • z (e 0) + v (e 1) • z (e 1) + v (e 2) • z (e 2) = x := by
      simpa [← e.sum_comp, Fin.sum_univ_three, add_assoc] using hvs.symm
    by_cases h0 : v (e 0) < 0
    · exact Or.inr (Or.inl (capTest (z (e 1)) (z (e 2)) (z (e 0)) c x R
        (w (e 1)) (w (e 2)) (w (e 0)) (v (e 1)) (v (e 2)) (v (e 0))
        (zn _).2 (zn _).2 (hall x hx)
        (by linarith) (by rw [← h2]; abel) (hw _) (by linarith) (by rw [← h4]; abel) h0.le))
    by_cases h5 : v (e 1) < 0
    · exact Or.inr (Or.inr (capTest (z (e 2)) (z (e 0)) (z (e 1)) c x R
        (w (e 2)) (w (e 0)) (w (e 1)) (v (e 2)) (v (e 0)) (v (e 1))
        (zn _).2 (zn _).2 (hall x hx)
        (by linarith) (by rw [← h2]; abel) (hw _) (by linarith) (by rw [← h4]; abel) h5.le))
    by_cases h6 : v (e 2) < 0
    · exact Or.inl (capTest _ _ _ _ _ _ _ _ _ _ _ _ (zn _).2 (zn _).2 (hall x hx)
        h1 h2 (hw _) h3 h4 h6.le)
    exact inTri _ _ _ _ _ _ _ (le_of_not_gt h0) (le_of_not_gt h5) (le_of_not_gt h6) h3 h4

lemma lowerCounting (S : Finset E) (hS : 2 ≤ S.card)
    (h : (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ x ∈ S, ⟪x-p,x-q⟫ ≤ 0) ∨
      (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ q ≠ r ∧ r ≠ p ∧
        ∀ x ∈ S, ⟪x-p,x-q⟫ ≤ 0 ∨ ⟪x-q,x-r⟫ ≤ 0 ∨ ⟪x-r,x-p⟫ ≤ 0)) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ (S.card+2)/3+1 ≤ S_mo_195070.diameterDiskCount S p q := by
  classical
  rcases h with ⟨p,hp,q,hq,hn,hall⟩ | ⟨p,hp,q,hq,r,hr,hpq,hqr,hrp,hall⟩
  · refine ⟨p,hp,q,hq,hn,?_⟩
    have he : memberDots S p q = S := by
      ext x
      rw [memDots, and_iff_left_iff_imp]
      exact hall x
    rw [countDots, he]
    omega
  · by_contra! hh
    let A := memberDots S p q
    let B := memberDots S q r
    let C := memberDots S r p
    have hp' : p ∈ A := firstMem hp
    have hq' : q ∈ B := firstMem hq
    have hr' : r ∈ C := firstMem hr
    have cover : S ⊆ (A.erase p ∪ B.erase q) ∪ C.erase r := by
      intro x hx
      by_cases hxp : x = p
      · subst x; exact mem_union_right _ (mem_erase.mpr ⟨hrp.symm, lastMem hp⟩)
      by_cases hxq : x = q
      · subst x; exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hpq.symm, lastMem hq⟩))
      by_cases hxr : x = r
      · subst x; exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hqr.symm, lastMem hr⟩))
      rcases hall x hx with ha | hb | hc
      · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hxp, memDots.mpr ⟨hx,ha⟩⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hxq, memDots.mpr ⟨hx,hb⟩⟩))
      · exact mem_union_right _ (mem_erase.mpr ⟨hxr, memDots.mpr ⟨hx,hc⟩⟩)
    have h1 := card_le_card cover
    have h2 := card_union_le (A.erase p ∪ B.erase q) (C.erase r)
    have h3 := card_union_le (A.erase p) (B.erase q)
    rw [card_erase_of_mem hp', card_erase_of_mem hq'] at h3
    rw [card_erase_of_mem hr'] at h2
    have ha := hh p hp q hq hpq
    have hb := hh q hq r hr hqr
    have hc := hh r hr p hp hrp
    rw [countDots] at ha hb hc
    change A.card < _ at ha
    change B.card < _ at hb
    change C.card < _ at hc
    omega

noncomputable def X (c : Fin 3) (t : ℝ) : ℝ :=
  if c = 0 then 3/4*t^2 else if c = 1 then 2-3/2*t-3/8*t^2 else 1+3/2*t-3/8*t^2
noncomputable def Y (c : Fin 3) (t : ℝ) : ℝ :=
  if c = 0 then t else if c = 1 then -1/2*t+3/8*t^2 else 1-1/2*t-3/8*t^2
noncomputable def Pt (c : Fin 3) (t : ℝ) : E := !₂[X c t, Real.sqrt 3 * Y c t]
noncomputable def D (c d e : Fin 3) (t r s : ℝ) : ℝ :=
  (X c t - X d r)*(X c t - X e s) + 3*(Y c t - Y d r)*(Y c t - Y e s)
def next (c : Fin 3) : Fin 3 := if c = 0 then 1 else if c = 1 then 2 else 0

lemma dotD (c d e : Fin 3) (t r s : ℝ) :
    ⟪Pt c t-Pt d r, Pt c t-Pt e s⟫ = D c d e t r s := by
  simp [D, dot_coords, Pt, PiLp.sub_apply]
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  linear_combination (Y c t - Y d r)*(Y c t-Y e s)*h

noncomputable def H (t r s : ℝ) : ℝ :=
  3/2*(t-r+s) + 9/16*(t+r)*t^2 + 9/8*(t+r)*s + 9/32*(t+r)*s^2 - 9/8*s^2
noncomputable def J (t r s : ℝ) : ℝ :=
  (-3/2-3/8*(t+s))*(2-3/2*t-3/8*t^2-3/4*r^2) +
    3*(-1/2+3/8*(t+s))*(-1/2*t+3/8*t^2-r)

lemma factorA (c : Fin 3) (t r s : ℝ) : D c c (next c) t r s = (t-r)*H t r s := by
  fin_cases c <;> norm_num [D, next, X, Y, H, Fin.ext_iff] <;> ring
lemma factorB (c : Fin 3) (t r s : ℝ) : D (next c) c (next c) t r s = (t-s)*J t r s := by
  fin_cases c <;> norm_num [D, next, X, Y, J, Fin.ext_iff] <;> ring

lemma posH {t r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hs1 : s ≤ 1/10) (h : r < t) :
    0 < H t r s := by
  have hh := mul_pos hs (show 0 < 3/2-9/8*s by linarith)
  have ht : 0 ≤ t := hr.trans h.le
  have htr : 0 ≤ t+r := add_nonneg ht hr
  have h1 := mul_nonneg htr (sq_nonneg t)
  have h2 := mul_nonneg htr hs.le
  have h3 := mul_nonneg htr (sq_nonneg s)
  unfold H
  nlinarith only [h,hh,h1,h2,h3]

lemma negH {t r s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 < r) (hR : r ≤ 1/10)
    (hT : t ≤ r/10) (hS : s ≤ r/10) : H t r s < 0 := by
  have htr : 0 ≤ t+r := by positivity
  have ht' : t ≤ 1/10 := by linarith
  have hs' : s ≤ 1/10 := by linarith
  have ht2 : t^2 ≤ 1/100 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  have hs2 : s^2 ≤ 1/100 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]
  have h1 := mul_le_mul_of_nonneg_left ht2 htr
  have h2 := mul_le_mul_of_nonneg_left hs' htr
  have h3 := mul_le_mul_of_nonneg_left hs2 htr
  unfold H
  nlinarith only [h1,h2,h3,hT,hS,hr,sq_nonneg s]

lemma Dzero (c d e : Fin 3) (hcd : c ≠ d) (hce : c ≠ e) : 0 < D c d e 0 0 0 := by
  fin_cases c <;> fin_cases d <;> fin_cases e <;> norm_num [D, X, Y, Fin.ext_iff] at *

lemma samePoint (c : Fin 3) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (ht' : t ≤ 1/10) (hs' : s ≤ 1/10)
    (h : Pt c t = Pt c s) : t = s := by
  have he := congrArg (fun p : E => p 1) h
  change Real.sqrt 3 * Y c t = Real.sqrt 3 * Y c s at he
  have hy := mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3)) he
  fin_cases c <;> norm_num [Y, Fin.ext_iff] at hy
  · exact hy
  · have fact : (t-s)*(-1/2+3/8*(t+s))=0 := by linear_combination hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (by linarith))
  · have fact : (t-s)*(-1/2-3/8*(t+s))=0 := by linear_combination hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (by linarith))

lemma paramBounds {a : ℝ} (ha : 0 < a) (ha' : a < 1/10) (i : ℕ) :
    0 < a^(i+1) ∧ a^(i+1) ≤ 1/10 := by
  refine ⟨pow_pos ha _, ?_⟩
  rw [pow_succ]
  have hh : a^i ≤ 1 := pow_le_one₀ ha.le (by linarith)
  exact (mul_le_of_le_one_left ha.le hh).trans ha'.le

lemma paramGap {a : ℝ} (ha : 0 < a) (ha' : a < 1/10) {i j : ℕ} (h : i < j) :
    a^(j+1) ≤ a^(i+1)/10 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i+2 ≤ j+1 by omega)
  rw [hd, pow_add, show i+2 = (i+1)+1 by omega, pow_succ, div_eq_mul_inv]
  have hh : a^d ≤ 1 := pow_le_one₀ ha.le (by linarith)
  exact (mul_le_of_le_one_right (by positivity) hh).trans
    (mul_le_mul_of_nonneg_left (by linarith [ha'.le] : a ≤ (10:ℝ)⁻¹) (by positivity))

set_option maxHeartbeats 1000000 in
lemma parameters (m : ℕ) : ∃ a : ℝ, 0 < a ∧ a < 1/10 ∧
    (∀ (c d e : Fin 3) (i j k : Fin m), c ≠ d → c ≠ e →
      0 < D c d e (a^(i.val+1)) (a^(j.val+1)) (a^(k.val+1))) ∧
    (∀ i j k : Fin m, J (a^(i.val+1)) (a^(j.val+1)) (a^(k.val+1)) < 0) := by
  have cx (c : Fin 3) : Continuous (X c) := by
    change Continuous (fun t => X c t)
    fin_cases c <;> norm_num [X, Fin.ext_iff] <;> fun_prop
  have cy (c : Fin 3) : Continuous (Y c) := by
    change Continuous (fun t => Y c t)
    fin_cases c <;> norm_num [Y, Fin.ext_iff] <;> fun_prop
  have hD : ∀ (c d e : Fin 3) (i j k : Fin m), ∀ᶠ a : ℝ in 𝓝 0,
      c ≠ d → c ≠ e → 0 < D c d e (a^(i.val+1)) (a^(j.val+1)) (a^(k.val+1)) := by
    intro c d e i j k
    by_cases hcd : c = d
    · simp [hcd]
    by_cases hce : c = e
    · simp [hce]
    let f : ℝ → ℝ := fun a => D c d e (a^(i.val+1)) (a^(j.val+1)) (a^(k.val+1))
    have hcon : Continuous f := by
      unfold f D
      fun_prop
    have hzero : (fun _ : ℝ => (0:ℝ)) 0 < f 0 := by simpa [f] using Dzero c d e hcd hce
    have hpos := continuousAt_const.eventually_lt hcon.continuousAt hzero
    simpa [hcd, hce, f] using hpos
  have hJ : ∀ i j k : Fin m, ∀ᶠ a : ℝ in 𝓝 0,
      J (a^(i.val+1)) (a^(j.val+1)) (a^(k.val+1)) < 0 := by
    intro i j k
    let f : ℝ → ℝ := fun a => J (a^(i.val+1)) (a^(j.val+1)) (a^(k.val+1))
    have hcon : Continuous f := by unfold f J; fun_prop
    have hzero : f 0 < (fun _ : ℝ => (0:ℝ)) 0 := by norm_num [f,J]
    exact hcon.continuousAt.eventually_lt continuousAt_const hzero
  simp_rw [← Filter.eventually_all] at hD hJ
  exact ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1/10)).and (hD.and hJ)).exists_gt

lemma next_ne (c : Fin 3) : c ≠ next c := by fin_cases c <;> decide
lemma next_cases (c d : Fin 3) : c = d ∨ next c = d ∨ next d = c := by
  fin_cases c <;> fin_cases d <;> decide

lemma crossBound (m : ℕ) (c d : Fin 3) (i j : Fin m)
    (U : Finset (Fin 3 × Fin m))
    (has : ∀ k ∈ U, (k.1 = c ∧ i ≤ k.2 ∧ (i < j → k.2 = i)) ∨ (k.1 = d ∧ k.2 ≤ j)) :
    U.card ≤ m+1 := by
  classical
  let f : Fin 3 × Fin m → Option (Fin m) := fun k => if k = (c,i) then none else some k.2
  have h := Finset.card_le_card_of_injOn (t := (univ : Finset (Option (Fin m)))) f
    (fun _ _ => mem_univ _) (by
      intro x hx y hy hxy
      change x ∈ U at hx
      change y ∈ U at hy
      by_cases h1 : x = (c,i)
      · by_cases h2 : y = (c,i)
        · exact h1.trans h2.symm
        · simp [f,h1,h2] at hxy
      by_cases h2 : y = (c,i)
      · simp [f,h1,h2] at hxy
      have hh : x.2 = y.2 := by simpa [f,h1,h2] using hxy
      obtain ⟨xc, xi, xx⟩ | ⟨xd, xj⟩ := has x hx <;>
        obtain ⟨yc, yi, yy⟩ | ⟨yd, yj⟩ := has y hy
      · exact Prod.ext (xc.trans yc.symm) hh
      · have hlt : i < x.2 := lt_of_le_of_ne xi (fun he => h1 (Prod.ext xc he.symm))
        have hij : i < j := hlt.trans_le (hh ▸ yj)
        exact (hlt.ne (xx hij).symm).elim
      · have hlt : i < y.2 := lt_of_le_of_ne yi (fun he => h2 (Prod.ext yc he.symm))
        have hij : i < j := hlt.trans_le (hh ▸ xj)
        exact (hlt.ne (yy hij).symm).elim
      · exact Prod.ext (xd.trans yd.symm) hh)
  simpa [add_comm] using h

lemma upperDots (m : ℕ) : ∃ S : Finset E, S.card = 3*m ∧
    ∀ p ∈ S, ∀ q ∈ S, (S.filter (fun x => ⟪x-p,x-q⟫ ≤ 0)).card ≤ m+1 := by
  classical
  obtain ⟨a,ha,ha',hD,hJ⟩ := parameters m
  let T (i : Fin m) : ℝ := a^(i.val+1)
  have tb (i : Fin m) : 0 < T i ∧ T i ≤ 1/10 := paramBounds ha ha' _
  have tg (i j : Fin m) (h : i < j) : T j ≤ T i / 10 := paramGap ha ha' h
  have tl (i j : Fin m) (h : i < j) : T j < T i := by linarith [tg i j h, (tb i).1]
  let f : Fin 3 × Fin m → E := fun k => Pt k.1 (T k.2)
  have finj : Function.Injective f := by
    rintro ⟨c,i⟩ ⟨d,j⟩ hh
    change Pt c (T i) = Pt d (T j) at hh
    by_cases hcd : c = d
    · subst d
      have he := samePoint c (tb i).1.le (tb j).1.le (tb i).2 (tb j).2 hh
      have hij : i = j := (lt_trichotomy i j).resolve_left (fun h => (tl i j h).ne he.symm) |>.resolve_right (fun h => (tl j i h).ne he)
      exact Prod.ext rfl hij
    · have pos := hD c d d i j j hcd hcd
      change 0 < D c d d (T i) (T j) (T j) at pos
      rw [← dotD, hh, sub_self, inner_zero_left] at pos
      linarith
  let g : Fin 3 × Fin m ↪ E := ⟨f,finj⟩
  let S : Finset E := univ.map g
  refine ⟨S, by simp [S], ?_⟩
  have count (d e : Fin 3) (i j : Fin m) :
      (S.filter (fun x => ⟪x-Pt d (T i),x-Pt e (T j)⟫ ≤ 0)).card =
        (univ.filter (fun k : Fin 3 × Fin m => D k.1 d e (T k.2) (T i) (T j) ≤ 0)).card := by
    unfold S
    rw [filter_map, card_map]
    congr 1
    ext k
    simp [g, f, dotD]
  have cross (d : Fin 3) (i j : Fin m) :
      (S.filter (fun x => ⟪x-Pt d (T i),x-Pt (next d) (T j)⟫ ≤ 0)).card ≤ m+1 := by
    rw [count]
    refine crossBound m d (next d) i j _ ?_
    rintro ⟨c,k⟩ hk
    have hh := (mem_filter.mp hk).2
    change D c d (next d) (T k) (T i) (T j) ≤ 0 at hh
    by_cases hc : c = d
    · subst c
      rw [factorA] at hh
      have hik : i ≤ k := by
        by_contra! hki
        have h := tl k i hki
        exact (not_lt_of_ge hh) (mul_pos (sub_pos.mpr h) (posH (tb i).1.le (tb j).1 (tb j).2 h))
      refine Or.inl ⟨rfl,hik,fun hij => ?_⟩
      by_contra hne
      have hki : i < k := lt_of_le_of_ne hik (Ne.symm hne)
      exact (not_lt_of_ge hh) (mul_pos_of_neg_of_neg (sub_neg.mpr (tl i k hki))
        (negH (tb k).1.le (tb j).1.le (tb i).1 (tb i).2 (tg i k hki) (tg i j hij)))
    · by_cases hce : c = next d
      · subst c
        rw [factorB] at hh
        refine Or.inr ⟨rfl, ?_⟩
        by_contra! hjk
        exact (not_lt_of_ge hh) (mul_pos_of_neg_of_neg (sub_neg.mpr (tl j k hjk)) (hJ k i j))
      · exact (not_lt_of_ge hh (hD c d (next d) k i j hc hce)).elim
  intro p hp q hq
  obtain ⟨⟨d,i⟩,_,rfl⟩ := mem_map.mp hp
  obtain ⟨⟨e,j⟩,_,rfl⟩ := mem_map.mp hq
  change (S.filter (fun x => ⟪x-Pt d (T i),x-Pt e (T j)⟫ ≤ 0)).card ≤ m+1
  rcases next_cases d e with rfl | hde | hed
  · rw [count]
    have hc := Finset.card_le_card_of_injOn (t := (univ : Finset (Fin m))) Prod.snd
      (fun _ _ => mem_univ _) (by
        intro x hx y hy hh
        have same (z : Fin 3 × Fin m)
            (hz : z ∈ univ.filter (fun k : Fin 3 × Fin m => D k.1 d d (T k.2) (T i) (T j) ≤ 0)) : z.1 = d := by
          by_contra hne
          exact not_lt_of_ge (mem_filter.mp hz).2 (hD z.1 d d z.2 i j hne hne)
        exact Prod.ext ((same x hx).trans (same y hy).symm) hh)
    exact (by simpa using hc : _ ≤ m).trans (by omega)
  · subst e
    exact cross d i j
  · rw [← hed]
    have he : (fun x : E => ⟪x-Pt (next e) (T i),x-Pt e (T j)⟫ ≤ 0) =
        (fun x : E => ⟪x-Pt e (T j),x-Pt (next e) (T i)⟫ ≤ 0) := by
      funext x
      rw [real_inner_comm]
    simp_rw [he]
    exact cross e j i

lemma upperCounting (n m : ℕ) (h : n ≤ 3*m) (S : Finset E) (hS : S.card = 3*m)
    (hs : ∀ p ∈ S, ∀ q ∈ S, (memberDots S p q).card ≤ m+1) :
    ∃ T : Finset E, T.card = n ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → S_mo_195070.diameterDiskCount T p q ≤ m+1 := by
  obtain ⟨T,hT,hn⟩ := Finset.exists_subset_card_eq (s := S) (hS ▸ h)
  refine ⟨T,hn,?_⟩
  intro p hp q hq _
  rw [countDots]
  exact (dotCountMono hT p q).trans (hs p (hT hp) q (hT hq))

end OMA.MODisk

theorem OMA.solution : type_of% @OMA.S_mo_195070.main := by
  intro n hn
  constructor
  · intro S hS
    subst n
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c,R,hall,hc⟩ := MODisk.minBall S hne
    exact MODisk.lowerCounting S hn (MODisk.supported S hn c R hall hc)
  · obtain ⟨S,hS,hu⟩ := MODisk.upperDots ((n+2)/3)
    exact MODisk.upperCounting n ((n+2)/3) (by omega) S hS (by
      intro p hp q hq
      unfold MODisk.memberDots
      exact hu p hp q hq)
