import OMAStatements.S_mo_169315

open OMA.S_mo_169315
open scoped ContDiff

namespace OMA

noncomputable def moRad (p : Plane) : ℝ := p 0 ^ 2 + p 1 ^ 2

noncomputable def moField {K : Type*} [CommRing K] : Fin 2 → MvPolynomial (Fin 2) K :=
  let x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  ![-y + x * (1 - (x ^ 2 + y ^ 2)), x + y * (1 - (x ^ 2 + y ^ 2))]

lemma moEval0 (p : Plane) : polynomialField moField p 0 = -p 1 + p 0 * (1 - moRad p) := by
  simp [moField, polynomialField, moRad]

lemma moEval1 (p : Plane) : polynomialField moField p 1 = p 0 + p 1 * (1 - moRad p) := by
  simp [moField, polynomialField, moRad]

noncomputable def moCircle (t : ℝ) : Plane := ![Real.cos t, Real.sin t]

lemma moCircle_rad (t : ℝ) : moRad (moCircle t) = 1 := by
  simp [moRad, moCircle]

lemma moCircle_surj (p : Plane) (hp : moRad p = 1) : p ∈ Set.range moCircle := by
  let z : ℂ := ⟨p 0, p 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change Real.sqrt (moRad p) = 1
    rw [hp, Real.sqrt_one]
  refine ⟨z.arg, ?_⟩
  funext i
  fin_cases i
  · change Real.cos z.arg = z.re
    simpa only [hz, one_mul] using Complex.norm_mul_cos_arg z
  · change Real.sin z.arg = z.im
    simpa only [hz, one_mul] using Complex.norm_mul_sin_arg z

lemma moCircle_int : IsIntegralCurve moCircle (fun _ => polynomialField moField) := by
  intro t
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt Real.cos (polynomialField moField (moCircle t) 0) t
    rw [moEval0, moCircle_rad, sub_self, mul_zero, add_zero]
    exact Real.hasDerivAt_cos t
  · change HasDerivAt Real.sin (polynomialField moField (moCircle t) 1) t
    rw [moEval1, moCircle_rad, sub_self, mul_zero, add_zero]
    exact Real.hasDerivAt_sin t

lemma moCoord {c : ℝ → Plane} (h : IsIntegralCurve c (fun _ => polynomialField moField))
    (t : ℝ) (i : Fin 2) : HasDerivAt (fun s => c s i) (polynomialField moField (c t) i) t := by
  exact hasDerivAt_pi.mp (h t) i

lemma moRad_deriv {c : ℝ → Plane} (h : IsIntegralCurve c (fun _ => polynomialField moField)) (t : ℝ) :
    HasDerivAt (fun s => moRad (c s)) (2 * moRad (c t) * (1 - moRad (c t))) t := by
  convert ((moCoord h t 0).pow 2).add ((moCoord h t 1).pow 2) using 1 <;> try rfl
  rw [moEval0, moEval1]
  unfold moRad
  ring

lemma moUnit_of_periodic {c : ℝ → Plane} {T : ℝ} (hT : 0 < T) (hp : Function.Periodic c T)
    (hi : IsIntegralCurve c (fun _ => polynomialField moField))
    (hpos : ∀ t, 0 < moRad (c t)) (t : ℝ) : moRad (c t) = 1 := by
  let r : ℝ → ℝ := fun s => moRad (c s)
  have hc : Continuous r := continuous_iff_continuousAt.mpr fun s => (moRad_deriv hi s).continuousAt
  have hper : Function.Periodic r T := fun s => congrArg moRad (hp s)
  have hk := hper.compact_of_continuous hT.ne' hc
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hk.exists_isMinOn (Set.range_nonempty r) continuous_id.continuousOn
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hk.exists_isMaxOn (Set.range_nonempty r) continuous_id.continuousOn
  have hl' : IsLocalMin r l := (show IsMinOn r Set.univ l from fun s _ => hl (Set.mem_range_self s)).isLocalMin (by simp)
  have hu' : IsLocalMax r u := (show IsMaxOn r Set.univ u from fun s _ => hu (Set.mem_range_self s)).isLocalMax (by simp)
  have he (s : ℝ) (hs : 2 * moRad (c s) * (1 - moRad (c s)) = 0) : moRad (c s) = 1 := by
    rcases mul_eq_zero.mp hs with hn | hn
    · exact False.elim ((mul_pos (by norm_num) (hpos s)).ne' hn)
    · linarith
  have h1 := he l (hl'.hasDerivAt_eq_zero (moRad_deriv hi l))
  have h2 := he u (hu'.hasDerivAt_eq_zero (moRad_deriv hi u))
  have h3 : moRad (c l) ≤ moRad (c t) := hl (Set.mem_range_self t)
  have h4 : moRad (c t) ≤ moRad (c u) := hu (Set.mem_range_self t)
  linarith

lemma moRange {c : ℝ → Plane} (hi : IsIntegralCurve c (fun _ => polynomialField moField))
    (hr : ∀ t, moRad (c t) = 1) : Set.range c = Set.range moCircle := by
  obtain ⟨a, ha⟩ := moCircle_surj (c 0) (hr 0)
  let d : ℝ → Plane := fun t => moCircle (t + a)
  have hd : IsIntegralCurve d (fun _ => polynomialField moField) := by
    intro t
    have hda : HasDerivAt (fun s : ℝ => s + a) 1 t := (hasDerivAt_id t).add_const a
    simpa only [Function.comp_def, one_smul] using (moCircle_int (t + a)).scomp t hda
  have hrot (b : ℝ → Plane) (hb : IsIntegralCurve b (fun _ => polynomialField moField))
      (hu : ∀ t, moRad (b t) = 1) (t : ℝ) :
      HasDerivAt (fun s => b s 0) (-b t 1) t ∧ HasDerivAt (fun s => b s 1) (b t 0) t := by
    constructor
    · simpa only [moEval0, hu, sub_self, mul_zero, add_zero] using moCoord hb t 0
    · simpa only [moEval1, hu, sub_self, mul_zero, add_zero] using moCoord hb t 1
  let e : ℝ → ℝ := fun t => moRad (c t - d t)
  have he (t : ℝ) : HasDerivAt e 0 t := by
    obtain ⟨hx, hy⟩ := hrot c hi hr t
    obtain ⟨hx', hy'⟩ := hrot d hd (fun t => moCircle_rad (t + a)) t
    convert (((hx.sub hx').pow 2).add ((hy.sub hy').pow 2)) using 1 <;> try rfl
    simp only [Pi.sub_apply]
    ring
  have hz : e 0 = 0 := by simp [e, d, ha, moRad]
  have hcd (t : ℝ) : c t = d t := by
    have hh := is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt) (fun s => (he s).deriv) t 0
    rw [hz] at hh
    change (c t 0 - d t 0) ^ 2 + (c t 1 - d t 1) ^ 2 = 0 at hh
    have hx : (c t 0 - d t 0) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (c t 1 - d t 1)]) (sq_nonneg _)
    have hy : (c t 1 - d t 1) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (c t 0 - d t 0)]) (sq_nonneg _)
    funext i
    fin_cases i
    · change c t 0 = d t 0
      exact sub_eq_zero.mp (by simpa using hx)
    · change c t 1 = d t 1
      exact sub_eq_zero.mp (by simpa using hy)
  rw [show c = d from funext hcd]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t + a, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t - a, by simp [d]⟩

lemma moLimit : IsLimitCycle (polynomialField moField) (Set.range moCircle) := by
  constructor
  · refine ⟨moCircle, 2 * Real.pi, by positivity, ?_, ?_, moCircle_int, rfl⟩
    · intro t
      funext i
      fin_cases i
      · exact Real.cos_add_two_pi t
      · exact Real.sin_add_two_pi t
    · refine ⟨0, Real.pi, ?_⟩
      intro h
      have hh := congrFun h (0 : Fin 2)
      norm_num [moCircle] at hh
  · refine ⟨{p | 0 < moRad p}, ?_, ?_, ?_⟩
    · exact isOpen_lt continuous_const (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
    · rintro _ ⟨t, rfl⟩
      change 0 < moRad (moCircle t)
      rw [moCircle_rad]
      norm_num
    · rintro _ ⟨c, T, hT, hp, _, hi, rfl⟩ hs
      exact moRange hi (moUnit_of_periodic hT hp hi fun t => hs (Set.mem_range_self t))

lemma moMap (i : Fin 2) :
    MvPolynomial.map (algebraMap ℝ ℂ) (moField i) = moField i := by
  fin_cases i <;> simp [moField]

noncomputable def moF (p : Plane) : ℝ := moRad p * (1 / 2)

noncomputable def moProj (i : Fin 2) : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i

lemma moSmooth : ContDiff ℝ ∞ moF := by
  exact (((moProj 0).contDiff.pow 2).add ((moProj 1).contDiff.pow 2)).mul contDiff_const

lemma moGrad (p : Plane) (i : Fin 2) : fderiv ℝ moF p (Pi.single i 1) = p i := by
  have h := ((((moProj 0).hasFDerivAt (x := p)).pow 2).add
    (((moProj 1).hasFDerivAt (x := p)).pow 2)).mul_const (1 / 2 : ℝ)
  change HasFDerivAt moF _ p at h
  rw [h.fderiv]
  fin_cases i <;> norm_num [moProj, Pi.single_apply] <;> ring

lemma moHigh (i : Fin 2) (p : Plane) (a b : ℕ) (h : 2 ≤ a + b) :
    smoothMixed a b (fun q : Plane => q i) p = 0 := by
  unfold smoothMixed
  have he : ∃ n : ℕ, a + b = n + 1 := ⟨a + b - 1, by omega⟩
  obtain ⟨n, hn⟩ := he
  have hh : n ≠ 0 := by omega
  have hd : (fun q => fderiv ℝ (fun r : Plane => r i) q) = fun _ => moProj i :=
    funext fun q => (moProj i).fderiv
  have hz (m : Fin (n + 1) → Plane) : iteratedFDeriv ℝ (n + 1) (fun q : Plane => q i) p m = 0 := by
    rw [iteratedFDeriv_succ_apply_right, hd, iteratedFDeriv_const_of_ne hh]
    simp
  have hz' (m : Fin (a + b) → Plane) : iteratedFDeriv ℝ (a+b) (fun q : Plane => q i) p m = 0 := by
    revert m
    rw [hn]
    exact hz
  exact hz' _

lemma moLow0 (i : Fin 2) (p : Plane) : smoothMixed 0 0 (fun q : Plane => q i) p = p i := by
  simp [smoothMixed]

lemma moLow10 (i : Fin 2) (p : Plane) : smoothMixed 1 0 (fun q : Plane => q i) p = (Pi.single 0 1 : Plane) i := by
  unfold smoothMixed
  rw [iteratedFDeriv_one_apply, show fderiv ℝ (fun q : Plane => q i) p = moProj i from (moProj i).fderiv]
  rfl

lemma moLow01 (i : Fin 2) (p : Plane) : smoothMixed 0 1 (fun q : Plane => q i) p = (Pi.single 1 1 : Plane) i := by
  unfold smoothMixed
  rw [iteratedFDeriv_one_apply, show fderiv ℝ (fun q : Plane => q i) p = moProj i from (moProj i).fderiv]
  rfl

noncomputable def moCEval (p : Plane) := MvPolynomial.eval (fun j => Complex.ofReal (p j))

lemma moCross0 (p : Plane) : moCEval p (mixedPartial 0 1 (moField 0)) =
    Complex.ofReal (-1 - p 0 * (2 * p 1)) := by
  change moCEval p (MvPolynomial.pderiv 1 (moField 0)) = _
  simp [moField, moCEval]
  ring

lemma moCross1 (p : Plane) : moCEval p (mixedPartial 1 0 (moField 1)) =
    Complex.ofReal (1 - p 1 * (2 * p 0)) := by
  change moCEval p (MvPolynomial.pderiv 0 (moField 1)) = _
  simp [moField, moCEval]
  ring

lemma moDegree (i : Fin 2) : 1 ≤ (moField (K := ℂ) i).totalDegree := by
  by_contra! h
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show (moField (K := ℂ) i).totalDegree = 0 by omega)
  fin_cases i
  · have hz := moCross0 0
    change moField (K := ℂ) 0 = _ at he
    rw [he] at hz
    norm_num [mixedPartial, polyPartial, MvPolynomial.pderiv_C, moCEval] at hz
  · have hz := moCross1 0
    change moField (K := ℂ) 1 = _ at he
    rw [he] at hz
    norm_num [mixedPartial, polyPartial, MvPolynomial.pderiv_C, moCEval] at hz

lemma moFieldReal (p : Plane) (i : Fin 2) :
    moCEval p (moField i) = Complex.ofReal (polynomialField moField p i) := by
  fin_cases i <;> simp [moCEval, moField, polynomialField]

noncomputable def moTerm (p : Plane) (i : Fin 2) (n k : ℕ) : ℂ :=
  moyalWeight (orderedParameter false) n k *
    Complex.ofReal (smoothMixed (n - k) k (fun q : Plane => q i) p) *
    moCEval p (mixedPartial k (n - k) (moField i))

lemma moTruncate (p : Plane) (i : Fin 2) :
    (∑ n ∈ Finset.range ((moField (K := ℂ) i).totalDegree + 1), ∑ k ∈ Finset.range (n + 1), moTerm p i n k) =
    ∑ n ∈ Finset.range 2, ∑ k ∈ Finset.range (n + 1), moTerm p i n k := by
  symm
  apply Finset.sum_subset
  · exact Finset.range_mono (by have := moDegree i; omega)
  · intro n _ hn'
    rw [Finset.mem_range, not_lt] at hn'
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    simp [moTerm, moHigh i p (n-k) k (by omega)]

lemma moImag (p : Plane) : (smoothMoyalAction false moField moF p).im = -1 := by
  unfold smoothMoyalAction
  simp only [moGrad]
  change (∑ i : Fin 2, ∑ n ∈ Finset.range ((moField (K := ℂ) i).totalDegree + 1),
      ∑ k ∈ Finset.range (n + 1), moTerm p i n k).im = -1
  rw [Fin.sum_univ_two, moTruncate p 0, moTruncate p 1]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [moTerm, moLow0, moLow10, moLow01, Pi.single_apply, moyalWeight, orderedParameter,
    moyalParameter, moCross0, moCross1, show ∀ g, mixedPartial 0 0 g = g by simp [mixedPartial],
    moFieldReal, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.div_im, Complex.div_re,
    Complex.normSq_apply]
  ring

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_169315.main) := by
  intro h
  obtain ⟨p, _, hp⟩ := (h OMA.moField false).2.2 _ OMA.moF OMA.moLimit OMA.moSmooth
  simp only [OMA.moMap] at hp
  have hi := OMA.moImag p
  rw [hp, Complex.zero_im] at hi
  norm_num at hi
