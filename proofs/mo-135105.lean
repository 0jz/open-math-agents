import OMAStatements.S_mo_135105

open Polynomial OMA.S_mo_135105 Filter Topology
namespace Case135

noncomputable def U : ℂ[X] := X^3-X
noncomputable def R : ℂ[X] := X^2+1
noncomputable def W : ℂ[X] := X^4+4*X^2-1
noncomputable def H : ℂ[X] := X^7+7*X^3-16*X
noncomputable def Q (t : ℂ) : ℂ[X] := U + C t * R
noncomputable def P (t : ℂ) : ℂ[X] := X^4-X^2+C (2*t)*X
lemma polyP (t : ℂ) : P t = X * Q t - C t * U := by
  unfold P Q U R
  rw [map_mul, map_ofNat]
  ring
lemma derivativeW : derivative U * R - U * derivative R = W := by
  simp [U, R, W, derivative_sub, derivative_add, derivative_pow]
  norm_num [map_ofNat]
  ring
lemma wrP (t : ℂ) : quotientDerivativeNumerator (P t) (Q t) = Q t ^ 2 - C (t ^ 2) * W := by
  rw [polyP, ← derivativeW]
  simp only [quotientDerivativeNumerator, derivative_sub, derivative_mul, derivative_X,
    one_mul, derivative_C, zero_mul, zero_add]
  rw [show Q t = U + C t * R from rfl, map_pow]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
  ring
lemma degQ (t : ℂ) : (Q t).degree = 3 := by unfold Q U R; compute_degree!
lemma degP (t : ℂ) : (P t).degree = 4 := by unfold P; compute_degree!
lemma degA : ((Q 1)^2-W).degree = 6 := by unfold Q U R W; compute_degree!
lemma coeffQ3 (t : ℂ) : (Q t).coeff 3 = 1 := by norm_num [Q,U,R,coeff_X_pow,coeff_C_mul,coeff_X,coeff_one]
lemma coeffQ2 (t : ℂ) : (Q t).coeff 2 = t := by norm_num [Q,U,R,coeff_X_pow,coeff_C_mul,coeff_X,coeff_one]
lemma coeffP3 (t : ℂ) : (P t).coeff 3 = 0 := by norm_num [P,coeff_X_pow,coeff_C_mul]
lemma evQ1 (x : ℂ) : (Q 1).eval x = x^3+x^2-x+1 := by simp [Q,U,R]; ring
lemma evW (x : ℂ) : W.eval x = x^4+4*x^2-1 := by simp [W]
lemma noRootWQ (x : ℂ) (h : (Q 1).eval x = 0) : W.eval x ≠ 0 := by
  rw [evQ1] at h
  rw [evW]
  intro k
  have e : x * (3*x-1) = 0 := by linear_combination (k - (x-1)*h)/2
  rcases mul_eq_zero.mp e with a | b
  · norm_num [a] at h
  · have : x = 1/3 := by linear_combination b / 3
    norm_num [this] at h
lemma copP : IsCoprime (P 1) (Q 1) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2
  intro x
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, eval₂_id]
  by_cases h : (Q 1).eval x = 0
  · left
    intro hP
    have e := congrArg (eval x) (wrP 1)
    simp [quotientDerivativeNumerator, h, hP] at e
    exact noRootWQ x h e
  · exact Or.inr h
lemma copA : IsCoprime ((Q 1)^2-W) ((Q 1)^2) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2
  intro x
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, eval₂_id, eval_sub, eval_pow]
  by_cases h : (Q 1).eval x = 0
  · exact Or.inl (by simpa [h] using noRootWQ x h)
  · exact Or.inr (pow_ne_zero _ h)

lemma decompose (V : ℂ[X]) (hv : V.natDegree ≤ 7) :
    ∃ a b c d f g h j : ℂ, V = C a + C b * X + C c * X^2 + C d * X^3 +
      C f * R^2 + C g * (R*U) + C h * U^2 + C j * H := by
  let f := V.coeff 4 + 2 * V.coeff 6
  let g := V.coeff 5
  let h := V.coeff 6
  let j := V.coeff 7
  refine ⟨V.coeff 0-f, V.coeff 1+g+16*j, V.coeff 2-2*f-h, V.coeff 3-7*j, f,g,h,j,?_⟩
  rw [show R^2 = (X^4 + C 2*X^2+1) by unfold R; rw [map_ofNat]; ring,
      show R*U = X^5-X by unfold R U; ring,
      show U^2 = X^6-C 2*X^4+X^2 by unfold U; rw [map_ofNat]; ring,
      show H = X^7+C 7*X^3-C 16*X by unfold H; rw [map_ofNat,map_ofNat]]
  simp only [mul_add, mul_sub, mul_one]
  ext k
  by_cases hk : k < 8
  · interval_cases k <;> simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X,
      coeff_C] <;> norm_num [f,g,h,j] <;> ring
  · have hV : V.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hV]
    have hk' : ∀ i : ℕ, i ≤ 7 → i ≠ k := by omega
    simp only [coeff_add,coeff_sub,coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    simp [hk' 0 (by decide), hk' 1 (by decide), hk' 2 (by decide), hk' 3 (by decide),
      hk' 4 (by decide), hk' 5 (by decide), hk' 6 (by decide), hk' 7 (by decide), eq_comm (a := k)]
noncomputable def J (S V : ℂ[X]) : ℂ[X] := S * derivative V - 2 * derivative S * V
noncomputable def low (a b c d : ℂ) : ℂ[X] :=
  C (b-d) + C (-4*a+2*c)*X + C (-3*b+7*d)*X^2 - C (2*c)*X^3
lemma Jlow (a b c d f g h j : ℂ) :
    J R (C a + C b * X + C c * X^2 + C d * X^3 +
      C f * R^2 + C g * (R*U) + C h * U^2 + C j * H) =
    low a b c d + (-(C d) + C g * R + 2*C h*U + C j*(3*X^4-5*X^2+16))*W := by
  unfold J low R U H W
  simp only [derivative_mul, derivative_pow, derivative_C,
    derivative_X, derivative_one, zero_mul, add_zero, zero_add, mul_one,
    map_add, map_sub, map_neg, map_mul, map_ofNat]
  norm_num [map_ofNat]
  ring
lemma low_ind (a b c d : ℂ) (hl : low a b c d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) hl
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) hl
  have h2 := congrArg (fun p : ℂ[X] => p.coeff 2) hl
  have h3 := congrArg (fun p : ℂ[X] => p.coeff 3) hl
  simp only [low, coeff_add, coeff_sub, coeff_C_mul,coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have ha0 : a = 0 := by linear_combination -h1/4 + h3/2
  have hb0 : b = 0 := by linear_combination (7*h0+h2)/4
  exact ⟨ha0,hb0,h3,by linear_combination hb0-h0⟩
lemma kernelV (w : Fin 4 → ℂ) (hw : Function.Injective w) (hW : ∀ i, W.eval (w i) = 0)
    (V : ℂ[X]) (hv : V.natDegree ≤ 7)
    (hc : ∀ i, (J (Q 1) V).eval (w i) = 0)
    (hp : (J (Q 1) V).eval 1 = 0) (hm : (J (Q 1) V).eval (-1) = 0) :
    ∃ f l : ℂ, V = C f * (Q 1)^2 + C l * U^2 := by
  obtain ⟨a,b,c,d,f,g,h,j,hV⟩ := decompose V hv
  have hc' (i : Fin 4) : (J R V).eval (w i) = 0 := by
    let x := w i
    have qr : (Q 1).eval x * (derivative R).eval x - R.eval x * (derivative (Q 1)).eval x = 0 := by
      have e := congrArg (eval x) derivativeW
      change eval x _ = eval x W at e
      rw [hW i] at e
      simp [Q, derivative_add] at e ⊢
      linear_combination -e
    have hq : (Q 1).eval x ≠ 0 := fun e => noRootWQ x e (hW i)
    have hprod : (Q 1).eval x * (J R V).eval x = 0 := by
      have e := hc i
      change (J (Q 1) V).eval x = 0 at e
      simp only [J,eval_mul,eval_sub,eval_ofNat] at e ⊢
      linear_combination R.eval x * e - 2 * V.eval x * qr
    exact (mul_eq_zero.mp hprod).resolve_left hq
  have hl : low a b c d = 0 := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hw
    · intro i
      simpa [hV, Jlow, hW i] using hc' i
    · simp only [natDegree_zero, max_zero, Fintype.card_fin]
      unfold low
      compute_degree!
  rcases low_ind a b c d hl with ⟨ha0,hb0,hc0,hd0⟩
  simp [ha0,hb0,hc0,hd0] at hV
  rw [hV] at hp hm
  norm_num [J,Q,R,U,H, derivative_add,derivative_sub,derivative_mul,derivative_pow,map_ofNat] at hp hm
  have hj : j = 0 := by linear_combination (hp-2*hm)/64
  have hg : g = 2*f := by linear_combination hp/8-11*hj
  refine ⟨f,h-f,?_⟩
  rw [hV,hj,hg]
  simp only [Q, map_sub, map_mul, C_1, map_ofNat, one_mul, map_zero, zero_mul, add_zero]
  ring

lemma rootsW : ∃ w : Fin 4 → ℂ, Function.Injective w ∧ ∀ i, W.eval (w i) = 0 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (5 : ℂ) (n := 2) (by decide)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (r-2) (n := 2) (by decide)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (-r-2) (n := 2) (by decide)
  have hwa : W.eval a = 0 := by rw [evW]; linear_combination hr + ha*(a^2+r+2)
  have hwb : W.eval b = 0 := by rw [evW]; linear_combination hr + hb*(b^2-r+2)
  have hr0 : r ≠ 0 := by intro h; norm_num [h] at hr
  have ha0 : a ≠ 0 := by intro h; norm_num [h,evW] at hwa
  have hb0 : b ≠ 0 := by intro h; norm_num [h,evW] at hwb
  have hab : a ≠ b := by intro h; apply hr0; linear_combination (hb-ha)/2 + (a+b)*h/2
  have hab' : a ≠ -b := by intro h; apply hr0; linear_combination (hb-ha)/2 + (a-b)*h/2
  have haa : a ≠ -a := by intro h; apply ha0; linear_combination h/2
  have hbb : b ≠ -b := by intro h; apply hb0; linear_combination h/2
  have hnab : -a ≠ b := by intro h; apply hab'; linear_combination -h
  have hnn : -a ≠ -b := by intro h; apply hab; linear_combination -h
  refine ⟨![a,-a,b,-b], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; solve_by_elim [Ne.symm])
  · intro i
    have hn (x : ℂ) : W.eval (-x) = W.eval x := by simp only [evW]; ring
    fin_cases i <;> simp [hn, hwa, hwb]
noncomputable def z6 (w : Fin 4 → ℂ) : Fin 6 → ℂ := Fin.append ![1,-1] w
noncomputable def z7 (w : Fin 4 → ℂ) : Fin 7 → ℂ := Fin.snoc (z6 w) 0
lemma firstz (w : Fin 4 → ℂ) (i : Fin 2) : z6 w (Fin.castAdd 4 i) = (![1,-1] : Fin 2 → ℂ) i := by simp [z6]
lemma lastz (w : Fin 4 → ℂ) (i : Fin 4) : z6 w (Fin.natAdd 2 i) = w i := by simp [z6]
lemma z6inj (w : Fin 4 → ℂ) (hw : Function.Injective w) (hW : ∀ i, W.eval (w i) = 0) : Function.Injective (z6 w) := by
  intro i j
  refine Fin.addCases (m := 2) (n := 4) (motive := fun i => z6 w i = z6 w j → i = j) (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (m := 2) (n := 4) (fun j => ?_) (fun j => ?_) j
  · simp only [firstz]
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [firstz,lastz]
    intro h
    have h' := hW j
    rw [← h] at h'
    fin_cases i <;> norm_num [evW] at h'
  · rw [lastz,firstz]
    intro h
    have h' := hW i
    rw [h] at h'
    fin_cases j <;> norm_num [evW] at h'
  · simp only [lastz]
    intro h
    exact congrArg (Fin.natAdd 2) (hw h)
lemma z6zero (w : Fin 4 → ℂ) (hW : ∀ i, W.eval (w i) = 0) (i : Fin 6) : z6 w i ≠ 0 := by
  refine Fin.addCases (m := 2) (n := 4) (motive := fun i => z6 w i ≠ 0) (fun i => ?_) (fun i => ?_) i
  · fin_cases i <;> norm_num [firstz]
  · rw [lastz]
    intro h
    have h' := hW i
    norm_num [evW,h] at h'
lemma z7inj (w : Fin 4 → ℂ) (hw : Function.Injective w) (hW : ∀ i, W.eval (w i) = 0) : Function.Injective (z7 w) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · simp only [z7, Fin.snoc_last, Fin.snoc_castSucc]
    exact fun h => (z6zero w hW j h.symm).elim
  · simp only [z7, Fin.snoc_last, Fin.snoc_castSucc]
    exact fun h => (z6zero w hW i h).elim
  · simp [z7, (z6inj w hw hW).eq_iff]
lemma nodeOK (w : Fin 4 → ℂ) (hW : ∀ i, W.eval (w i) = 0) (i : Fin 7) :
    (Q 1).eval (z7 w i) ≠ 0 ∧ (U.eval (z7 w i) = 0 ∨ W.eval (z7 w i) = 0) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [z7,Fin.snoc_last]
    norm_num [evQ1, U]
  · simp only [z7,Fin.snoc_castSucc]
    refine Fin.addCases (m := 2) (n := 4) (fun k => ?_) (fun k => ?_) j
    · rw [firstz]
      fin_cases k <;> norm_num [evQ1, U]
    · rw [lastz]
      exact ⟨fun h => noRootWQ _ h (hW k), Or.inr (hW k)⟩
lemma node6OK (w : Fin 4 → ℂ) (hW : ∀ i, W.eval (w i) = 0) (i : Fin 6) :
    (Q 1).eval (z6 w i) ≠ 0 ∧ (U.eval (z6 w i) = 0 ∨ W.eval (z6 w i) = 0) := by
  simpa only [z7, Fin.snoc_castSucc] using nodeOK w hW i.castSucc

abbrev D := (Fin 5 → ℂ) × (Fin 4 → ℂ)
abbrev O := (Fin 6 → ℂ) × (Fin 3 → ℂ)
noncomputable def pv : D →ₗ[ℂ] ℂ[X] := (degreeLT ℂ 5).subtype.comp
  ((degreeLTEquiv ℂ 5).symm.toLinearMap.comp (LinearMap.fst ℂ _ _))
noncomputable def qv : D →ₗ[ℂ] ℂ[X] := (degreeLT ℂ 4).subtype.comp
  ((degreeLTEquiv ℂ 4).symm.toLinearMap.comp (LinearMap.snd ℂ _ _))
noncomputable def coords (p q : ℂ[X]) : D := (fun i => p.coeff i, fun i => q.coeff i)
lemma degpv (x : D) : (pv x).degree < (5 : WithBot ℕ) :=
  mem_degreeLT.mp ((degreeLTEquiv ℂ 5).symm x.1).property
lemma degqv (x : D) : (qv x).degree < (4 : WithBot ℕ) :=
  mem_degreeLT.mp ((degreeLTEquiv ℂ 4).symm x.2).property
lemma coeffpv (x : D) (i : Fin 5) : (pv x).coeff i = x.1 i :=
  congrFun ((degreeLTEquiv ℂ 5).apply_symm_apply x.1) i
lemma coeffqv (x : D) (i : Fin 4) : (qv x).coeff i = x.2 i :=
  congrFun ((degreeLTEquiv ℂ 4).apply_symm_apply x.2) i
lemma pvcoords (p q : ℂ[X]) (hp : p.degree < (5 : WithBot ℕ)) : pv (coords p q) = p :=
  congrArg Subtype.val ((degreeLTEquiv ℂ 5).symm_apply_apply ⟨p, mem_degreeLT.mpr hp⟩)
lemma qvcoords (p q : ℂ[X]) (hq : q.degree < (4 : WithBot ℕ)) : qv (coords p q) = q :=
  congrArg Subtype.val ((degreeLTEquiv ℂ 4).symm_apply_apply ⟨q, mem_degreeLT.mpr hq⟩)
noncomputable def base : D := coords (P 1) (Q 1)
lemma pvbase : pv base = P 1 := pvcoords _ _ (by rw [degP]; norm_num)
lemma qvbase : qv base = Q 1 := qvcoords _ _ (by rw [degQ]; norm_num)
noncomputable def F (z : Fin 6 → ℂ) (a : Fin 6 → ℂ) (x : D) : O :=
  (fun i => (quotientDerivativeNumerator (pv x) (qv x)).eval (z i) - a i * (qv x).eval (z i)^2,
    ![x.1 3, x.2 2, x.2 3])
noncomputable def fc (i : Fin 3) : D →L[ℂ] ℂ :=
  ![(ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5)).comp (ContinuousLinearMap.fst ℂ _ _),
    (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 4)).comp (ContinuousLinearMap.snd ℂ _ _),
    (ContinuousLinearMap.proj (R := ℂ) (3 : Fin 4)).comp (ContinuousLinearMap.snd ℂ _ _) ] i
lemma fc_apply (x : D) (i : Fin 3) : fc i x = (![x.1 3,x.2 2,x.2 3] : Fin 3 → ℂ) i := by
  fin_cases i <;> rfl
lemma strictF (z a : Fin 6 → ℂ) (b : D) :
    ∃ L : D →L[ℂ] O, HasStrictFDerivAt (F z a) L b ∧
      (∀ x i, (L x).1 i =
        (derivative (pv x)).eval (z i) * (qv b).eval (z i) +
        (derivative (pv b)).eval (z i) * (qv x).eval (z i) -
        (pv x).eval (z i) * (derivative (qv b)).eval (z i) -
        (pv b).eval (z i) * (derivative (qv x)).eval (z i) -
        2 * a i * (qv b).eval (z i) * (qv x).eval (z i)) ∧
      (∀ x i, (L x).2 i = (![x.1 3,x.2 2,x.2 3] : Fin 3 → ℂ) i) := by
  let up (i : Fin 6) := LinearMap.toContinuousLinearMap ((leval (z i)).comp pv)
  let uq (i : Fin 6) := LinearMap.toContinuousLinearMap ((leval (z i)).comp qv)
  let vp (i : Fin 6) := LinearMap.toContinuousLinearMap ((leval (z i)).comp (derivative.comp pv))
  let vq (i : Fin 6) := LinearMap.toContinuousLinearMap ((leval (z i)).comp (derivative.comp qv))
  have h (i : Fin 6) := (((vp i).hasStrictFDerivAt (x := b)).fun_mul ((uq i).hasStrictFDerivAt (x := b))).sub
    (((up i).hasStrictFDerivAt (x := b)).fun_mul ((vq i).hasStrictFDerivAt (x := b))) |>.sub
    ((((uq i).hasStrictFDerivAt (x := b)).fun_mul ((uq i).hasStrictFDerivAt (x := b))).const_smul (a i))
  have hAll := hasStrictFDerivAt_pi.mpr h
  have hc := hasStrictFDerivAt_pi.mpr (fun i : Fin 3 => (fc i).hasStrictFDerivAt (x := b))
  refine ⟨(ContinuousLinearMap.pi (fun i => (vp i) b • uq i + (uq i) b • vp i -
    ((up i) b • vq i + (vq i) b • up i) - a i • ((uq i) b • uq i + (uq i) b • uq i))).prod
    (ContinuousLinearMap.pi fc), ?_, ?_, ?_⟩
  · have he : F z a = fun x => ((fun i => vp i x * uq i x - up i x * vq i x -
        a i * (uq i x * uq i x)), fun i => fc i x) := by
      funext x
      apply Prod.ext
      · funext i
        simp [F,up,uq,vp,vq,quotientDerivativeNumerator,pow_two]
      · exact (funext (fc_apply x)).symm
    rw [he]
    exact hAll.prodMk hc
  · intro x i
    simp [up,uq,vp,vq]
    ring
  · exact fc_apply
lemma localInj (f : D → O) (b : D) (L : D →L[ℂ] O) (hf : HasStrictFDerivAt f L b)
    (hi : ∀ x, L x = 0 → x = 0) : ∃ ε : ℝ, 0 < ε ∧ Set.InjOn f (Metric.ball b ε) := by
  have hinj : Function.Injective L := by
    intro x y h
    apply sub_eq_zero.mp
    apply hi
    rw [map_sub, h, sub_self]
  let e := (L.toLinearMap.linearEquivOfInjective hinj (by simp [Module.finrank_prod])).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f (e : D →L[ℂ] O) b := hf
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hd.eventually_left_inverse
  refine ⟨ε,hε,?_⟩
  intro x hx y hy hxy
  rw [← he hx, ← he hy, hxy]

noncomputable def aval (x : ℂ) : ℂ :=
  (quotientDerivativeNumerator (P 1) (Q 1)).eval x / ((Q 1).eval x)^2
lemma aval_clear (x : ℂ) (h : (Q 1).eval x ≠ 0) :
    aval x * ((Q 1).eval x)^2 = (quotientDerivativeNumerator (P 1) (Q 1)).eval x :=
  div_mul_cancel₀ _ (pow_ne_zero _ h)
lemma natDegOfLt (p : ℂ[X]) (k : ℕ) (h : p.degree < (↑(k+1) : WithBot ℕ)) : p.natDegree ≤ k := by
  by_cases e : p = 0
  · simp [e]
  · rw [degree_eq_natDegree e] at h
    have hl : p.natDegree < k+1 := WithBot.coe_lt_coe.mp h
    omega
lemma allFiber (w : Fin 4 → ℂ) (hw : Function.Injective w) (hW : ∀ i, W.eval (w i) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ Set.InjOn (F (z6 w) (aval ∘ z6 w)) (Metric.ball base ε) := by
  obtain ⟨L,hL,hL1,hL2⟩ := strictF (z6 w) (aval ∘ z6 w) base
  apply localInj _ _ L hL
  intro x hx
  let V := pv x * Q 1 - P 1 * qv x
  have hvp := natDegOfLt _ 4 (degpv x)
  have hvq := natDegOfLt _ 3 (degqv x)
  have hpD : (P 1).natDegree = 4 := natDegree_eq_of_degree_eq_some (degP 1)
  have hqD : (Q 1).natDegree = 3 := natDegree_eq_of_degree_eq_some (degQ 1)
  have hv : V.natDegree ≤ 7 := by
    unfold V
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by rw [hqD]; exact Nat.add_le_add_right hvp 3)
    · exact natDegree_mul_le.trans (by rw [hpD]; exact Nat.add_le_add_left hvq 4)
  have hj (i : Fin 6) : (J (Q 1) V).eval (z6 w i) = 0 := by
    let y := z6 w i
    have e := hL1 x i
    rw [hx,pvbase,qvbase] at e
    simp only [Function.comp_apply] at e
    change 0 = _ at e
    have k := aval_clear y (node6OK w hW i).1
    simp only [quotientDerivativeNumerator, eval_sub, eval_mul] at k
    simp only [J,V,derivative_sub,derivative_mul,eval_sub,eval_mul,eval_add,eval_ofNat]
    linear_combination -(Q 1).eval y * e + 2 * (qv x).eval y * k
  obtain ⟨f,l,hl⟩ := kernelV w hw hW V hv (fun i => by simpa only [lastz] using hj (Fin.natAdd 2 i))
    (by simpa only [firstz, Matrix.cons_val_zero] using hj (Fin.castAdd 4 (0 : Fin 2)))
    (by
      have h := hj (Fin.castAdd 4 (1 : Fin 2))
      rw [firstz] at h
      exact h)
  have ep : x.1 3 = 0 := by simpa [hx] using (hL2 x 0).symm
  have eq2 : x.2 2 = 0 := by simpa [hx] using (hL2 x 1).symm
  have eq3 : x.2 3 = 0 := by simpa [hx] using (hL2 x 2).symm
  have pencil : (2*X : ℂ[X])*Q 1-P 1*R = -U^2 := by unfold P Q U R; norm_num [map_ofNat]; ring
  have hdvd : Q 1 ∣ qv x + C l*R := by
    apply copP.symm.dvd_of_dvd_mul_left (y := P 1)
    refine ⟨pv x + C l*(2*X) - C f*Q 1, ?_⟩
    unfold V at hl
    linear_combination -hl - C l*pencil
  have hqSmall : (qv x + C l*R).natDegree ≤ 2 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j h
      by_cases hj' : j = 3
      · subst j
        exact (coeffqv x 3).trans eq3
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · unfold R
      compute_degree!
  have hq0 := eq_zero_of_dvd_of_natDegree_lt hdvd (show _ < (Q 1).natDegree by
    rw [hqD]
    exact lt_of_le_of_lt hqSmall (by decide : (2 : ℕ) < 3))
  have el : l = 0 := by
    have e := congrArg (fun p : ℂ[X] => p.coeff 2) hq0
    simp only [coeff_add,coeff_C_mul,coeff_zero] at e
    rw [show (qv x).coeff 2 = 0 from (coeffqv x 2).trans eq2] at e
    simpa [R,coeff_X_pow,coeff_one] using e
  have zq : qv x = 0 := by simpa [el] using hq0
  have zp : pv x = C f * Q 1 := by
    apply mul_right_cancel₀ (show Q 1 ≠ 0 from fun e => by simpa [e] using coeffQ3 1)
    simpa [V,zq,el,pow_two,mul_assoc] using hl
  have ef : f = 0 := by
    have e := congrArg (fun p : ℂ[X] => p.coeff 3) zp
    change (pv x).coeff 3 = _ at e
    rw [show (pv x).coeff 3 = 0 from (coeffpv x 3).trans ep, coeff_C_mul, coeffQ3, mul_one] at e
    exact e.symm
  apply Prod.ext
  · funext i
    rw [← coeffpv x i, zp, ef]
    simp
  · funext i
    rw [← coeffqv x i,zq]
    rfl

lemma pencilVals (t y : ℂ) (h : (Q 1).eval y ≠ 0) (hy : U.eval y = 0 ∨ W.eval y = 0) :
    (quotientDerivativeNumerator (P t) (Q t)).eval y = aval y * ((Q t).eval y)^2 := by
  have e := aval_clear y h
  rw [wrP] at e ⊢
  simp only [eval_sub,eval_pow,eval_mul,eval_C,one_pow,one_mul] at e ⊢
  rcases hy with hu | hw
  · simp [Q, hu] at e ⊢
    linear_combination t^2 * e.symm
  · rw [hw] at e ⊢
    have e' : aval y = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 h)
      simpa using e
    simp [e']
lemma scaleWr (p q : ℂ[X]) (α β : ℂ) :
    quotientDerivativeNumerator (C α*p+C β*q) (C α*q) = C α ^ 2 * quotientDerivativeNumerator p q := by
  simp [quotientDerivativeNumerator,derivative_add,derivative_mul]
  ring
noncomputable def cmpP (x : D) : ℂ[X] := C (x.2 3)*P (x.2 2/x.2 3) + C (x.1 3)*Q (x.2 2/x.2 3)
noncomputable def cmpQ (x : D) : ℂ[X] := C (x.2 3)*Q (x.2 2/x.2 3)
noncomputable def cmp (x : D) : D := coords (cmpP x) (cmpQ x)
lemma cmpBase : cmp base = base := by
  simp [cmp,cmpP,cmpQ,base,coords,coeffQ3,coeffQ2,coeffP3]
lemma cmpCont : ContinuousAt cmp base := by
  unfold cmp coords
  apply ContinuousAt.prodMk <;> apply continuousAt_pi.2 <;> intro i
  all_goals simp only [cmpP,cmpQ,P,Q,coeff_add,coeff_sub,coeff_C_mul]
  all_goals fun_prop (disch := simp [base,coords,coeffQ3])
lemma cmpPV (x : D) : pv (cmp x) = cmpP x := by
  apply pvcoords
  unfold cmpP
  apply lt_of_le_of_lt _ (by norm_num : (4 : WithBot ℕ) < 5)
  apply degree_add_le_of_degree_le
  · exact (degree_mul_le _ _).trans (by rw [degP]; exact add_le_of_nonpos_left degree_C_le)
  · exact (degree_mul_le _ _).trans (by rw [degQ]; exact (add_le_of_nonpos_left degree_C_le).trans (by norm_num))
lemma cmpQV (x : D) : qv (cmp x) = cmpQ x := by
  apply qvcoords
  unfold cmpQ
  exact (degree_mul_le _ _).trans_lt (by rw [degQ]; exact (add_le_of_nonpos_left degree_C_le).trans_lt (by norm_num))
lemma cmpVals (x : D) (y : ℂ) (h : (Q 1).eval y ≠ 0) (hy : U.eval y = 0 ∨ W.eval y = 0) :
    (quotientDerivativeNumerator (cmpP x) (cmpQ x)).eval y = aval y * (cmpQ x).eval y ^ 2 := by
  simp only [cmpP,cmpQ,scaleWr,eval_mul,eval_pow,eval_C,pencilVals _ _ h hy]
  ring
lemma cmpCoords (x : D) (h : x.2 3 ≠ 0) :
    (![ (cmp x).1 3,(cmp x).2 2,(cmp x).2 3] : Fin 3 → ℂ) = ![x.1 3,x.2 2,x.2 3] := by
  funext i
  fin_cases i <;> simp [cmp,coords,cmpP,cmpQ,coeff_C_mul,coeffP3,coeffQ2,coeffQ3]
  rw [mul_comm, div_mul_cancel₀ _ h]

end Case135
open Case135

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135105.main) := by
  intro han
  obtain ⟨w,hw,hW⟩ := rootsW
  obtain ⟨r,hr,hinj⟩ := allFiber w hw hW
  have near : {x : D | cmp x ∈ Metric.ball base r ∧ x.2 3 ≠ 0} ∈ 𝓝 base := by
    have hc : ∀ᶠ x in 𝓝 base, cmp x ∈ Metric.ball base r :=
      cmpCont (by rw [cmpBase]; exact Metric.ball_mem_nhds _ hr)
    have he : Continuous (fun x : D => x.2 (3 : Fin 4)) := by fun_prop
    have hh : ∀ᶠ x in 𝓝 base, x.2 3 ≠ 0 := he.continuousAt.eventually_ne (by simp [base,coords,coeffQ3])
    exact hc.and hh
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp near
  let ε := min r s / 2
  have hε : 0 < ε := half_pos (lt_min hr hs)
  have hQ : Q 1 ≠ 0 := by intro h; simpa [h] using coeffQ3 1
  obtain ⟨δ,hδ,hex⟩ := han (P 1) (Q 1) ((Q 1)^2-W) ((Q 1)^2) 6 (z7 w) copP copA hQ
    (pow_ne_zero _ hQ) (by rw [wrP]; simp; ring) degA (z7inj w hw hW) (fun i => (nodeOK w hW i).1) ε hε
  let a₁ : Fin 7 → ℂ := Fin.snoc (fun i => aval (z6 w i)) (aval 0 + ((δ/2 : ℝ) : ℂ))
  have hclose : (∑ i : Fin 7, ‖aval (z7 w i) - a₁ i‖) < δ := by
    rw [Fin.sum_univ_castSucc]
    simp only [z7,a₁,Fin.snoc_last,Fin.snoc_castSucc,sub_self,norm_zero,Finset.sum_const_zero,zero_add]
    rw [show aval 0 - (aval 0 + ((δ/2 : ℝ) : ℂ)) = -((δ/2 : ℝ) : ℂ) by ring,
        norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
    linarith
  obtain ⟨p,q,hp,hq,herr,hinterp⟩ := hex a₁ hclose
  let x := coords p q
  have hpx : pv x = p := pvcoords _ _ (by rw [hp,degP]; norm_num)
  have hqx : qv x = q := qvcoords _ _ (by rw [hq,degQ]; norm_num)
  have hnorm : ‖x-base‖ ≤ ε := by
    rw [Prod.norm_def, max_le_iff]
    have hpN := natDegree_eq_of_degree_eq_some (degP 1)
    have hqN := natDegree_eq_of_degree_eq_some (degQ 1)
    rw [hpN,hqN] at herr
    constructor <;> apply (pi_norm_le_iff_of_nonneg hε.le).2 <;> intro i
    · change ‖p.coeff i - (P 1).coeff i‖ ≤ ε
      have hj := Finset.single_le_sum (f := fun j => ‖p.coeff j - (P 1).coeff j‖)
        (fun j _ => norm_nonneg _) (Finset.mem_range.mpr i.isLt)
      have hn := Finset.sum_nonneg (s := Finset.range 4) (f := fun j => ‖q.coeff j - (Q 1).coeff j‖) (fun j _ => norm_nonneg _)
      linarith
    · change ‖q.coeff i - (Q 1).coeff i‖ ≤ ε
      have hj := Finset.single_le_sum (f := fun j => ‖q.coeff j - (Q 1).coeff j‖)
        (fun j _ => norm_nonneg _) (Finset.mem_range.mpr i.isLt)
      have hn := Finset.sum_nonneg (s := Finset.range 5) (f := fun j => ‖p.coeff j - (P 1).coeff j‖) (fun j _ => norm_nonneg _)
      linarith
  have hxball (u : ℝ) (hu : 0 < u) (he : min r s ≤ u) : x ∈ Metric.ball base u := by
    rw [Metric.mem_ball,dist_eq_norm]
    dsimp [ε] at hnorm
    linarith
  obtain ⟨hcball,hα⟩ := hs' (hxball s hs (min_le_right _ _))
  have hF : F (z6 w) (aval ∘ z6 w) x = F (z6 w) (aval ∘ z6 w) (cmp x) := by
    apply Prod.ext
    · funext i
      have h := (hinterp i.castSucc).2
      simp only [z7,a₁,Fin.snoc_castSucc] at h
      simp only [F,hpx,hqx,cmpPV,cmpQV,Function.comp_apply]
      rw [h, cmpVals x (z6 w i) (node6OK w hW i).1 (node6OK w hW i).2]
      simp
    · exact (cmpCoords x hα).symm
  have heq := hinj (hxball r hr (min_le_left _ _)) hcball hF
  have hlast := (hinterp (Fin.last 6))
  have hfixed : (quotientDerivativeNumerator p q).eval 0 = aval 0 * q.eval 0 ^ 2 := by
    rw [← hpx, ← hqx, heq, cmpPV, cmpQV]
    apply cmpVals
    · norm_num [evQ1]
    · left; simp [U]
  simp only [z7,a₁,Fin.snoc_last] at hlast
  have hd := mul_right_cancel₀ (pow_ne_zero 2 hlast.1) (hfixed.symm.trans hlast.2)
  have hzero : ((δ/2 : ℝ) : ℂ) = 0 := by linear_combination -hd
  exact (half_pos hδ).ne' (Complex.ofReal_eq_zero.mp hzero)
