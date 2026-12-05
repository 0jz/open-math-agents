import OMAStatements.S_mo_227342

open Filter MvPolynomial

namespace OMA.S_mo_227342

lemma specialize_eval {σ R : Type*} [DecidableEq σ] [CommRing R]
    (f : MvPolynomial σ ℤ) (i : σ) (y : σ → R) (a : R) :
    (eval₂ (Int.castRingHom (Polynomial R))
      (fun j => if j = i then Polynomial.X else Polynomial.C (y j)) f).eval a =
    eval₂ (Int.castRingHom R) (Function.update y i a) f := by
  rw [polynomial_eval_eval₂]
  congr 1
  · ext z
    simp
  · funext j
    by_cases h : j = i <;> simp [h, Function.update]

lemma specialize_deriv {σ R : Type*} [DecidableEq σ] [CommRing R]
    (f : MvPolynomial σ ℤ) (i : σ) (y : σ → R) :
    let E := eval₂ (Int.castRingHom (Polynomial R))
      (fun j => if j = i then Polynomial.X else Polynomial.C (y j))
    (E f).derivative = E (pderiv i f) := by
  dsimp only
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.pderiv_C, eval₂_zero, eval₂_C]
    change Polynomial.derivative (a : Polynomial R) = 0
    rw [← Polynomial.C_eq_intCast, Polynomial.derivative_C]
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
    by_cases h : j = i
    · subst j
      simp [Polynomial.derivative_mul, hf, mul_comm]
    · simp [Polynomial.derivative_mul, hf, h, mul_comm]

lemma root_of_ineq {n p : ℕ} [Fact (Nat.Prime p)] (f : MvPolynomial (Fin n) ℤ)
    (y : Fin n → PadicInt p) (i : Fin n) (hu : ∀ j, IsUnit (y j))
    (h : ‖eval₂ (Int.castRingHom (PadicInt p)) y f‖ <
      ‖eval₂ (Int.castRingHom (PadicInt p)) y (pderiv i f)‖ ^ 2) :
    ∃ w : Fin n → (PadicInt p)ˣ,
      eval₂ (Int.castRingHom (PadicInt p)) (fun j => (w j).val) f = 0 ∧
      ∀ j, j ≠ i → (w j).val = y j := by
  let E := eval₂ (Int.castRingHom (Polynomial (PadicInt p)))
      (fun j => if j = i then Polynomial.X else Polynomial.C (y j))
  have hev (g : MvPolynomial (Fin n) ℤ) (a : PadicInt p) :
      (E g).eval a = eval₂ (Int.castRingHom (PadicInt p)) (Function.update y i a) g :=
    specialize_eval g i y a
  have hd : (E f).derivative = E (pderiv i f) := specialize_deriv f i y
  have hb : ‖(E f).eval (y i)‖ < ‖(E f).derivative.eval (y i)‖ ^ 2 := by
    simpa only [hd, hev, Function.update_eq_self] using h
  obtain ⟨z, hz, hclose, _⟩ := hensels_lemma (F := E f) (a := y i) hb
  have hdist : ‖z - y i‖ < 1 := hclose.trans_le (PadicInt.norm_le_one _)
  have hzunit : IsUnit z := by
    rw [PadicInt.isUnit_iff]
    have hn := PadicInt.isUnit_iff.mp (hu i)
    exact (PadicInt.norm_eq_of_norm_add_lt_right (z1 := z) (z2 := -y i)
      (by simpa only [← sub_eq_add_neg, norm_neg, hn] using hdist)).trans (by rwa [norm_neg])
  have hw (j : Fin n) : IsUnit (Function.update y i z j) := by
    by_cases hj : j = i
    · subst j
      simpa using hzunit
    · simpa [Function.update_of_ne hj] using hu j
  choose w hw using hw
  refine ⟨w, ?_, fun j hj => (hw j).trans (Function.update_of_ne hj _ _)⟩
  change (E f).eval z = 0 at hz
  simpa only [hw, ← hev] using hz

lemma continuous_ev {n p : ℕ} [Fact (Nat.Prime p)] (f : MvPolynomial (Fin n) ℤ) :
    Continuous (fun x : Fin n → PadicInt p => eval₂ (Int.castRingHom (PadicInt p)) x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [eval₂_C] using continuous_const
  | add f g hf hg =>
    simp only [eval₂_add]
    fun_prop
  | mul_X f i hf =>
    simp only [eval₂_mul, eval₂_X]
    fun_prop

lemma local_ineq {n p : ℕ} [Fact (Nat.Prime p)] (f : MvPolynomial (Fin n) ℤ)
    (x : Fin n → PadicInt p) (i : Fin n)
    (hx : eval₂ (Int.castRingHom (PadicInt p)) x f = 0)
    (hi : eval₂ (Int.castRingHom (PadicInt p)) x (pderiv i f) ≠ 0) :
    ∃ M : ℕ, (0 < M) ∧ ∀ a : Fin n → PadicInt p,
      let y := fun j => x j + (p : PadicInt p) ^ M * a j
      ‖eval₂ (Int.castRingHom (PadicInt p)) y f‖ <
        ‖eval₂ (Int.castRingHom (PadicInt p)) y (pderiv i f)‖ ^ 2 := by
  let F := fun y : Fin n → PadicInt p => ‖eval₂ (Int.castRingHom (PadicInt p)) y f‖
  let D := fun y : Fin n → PadicInt p => ‖eval₂ (Int.castRingHom (PadicInt p)) y (pderiv i f)‖ ^ 2
  have ho : IsOpen {y | F y < D y} := isOpen_lt (continuous_ev f).norm ((continuous_ev _).norm.pow 2)
  have hm : x ∈ {y | F y < D y} := by
    change F x < D x
    simpa [F, D, hx] using pow_pos (norm_pos_iff.mpr hi) 2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho x hm
  obtain ⟨M, hM⟩ := PadicInt.exists_pow_neg_lt p (lt_min hε zero_lt_one)
  have hm : 0 < M := by
    by_contra! h
    have hz : M = 0 := by omega
    simpa [hz] using (lt_of_lt_of_le hM (min_le_right ε 1))
  refine ⟨M, hm, fun a => hball ?_⟩
  rw [Metric.mem_ball]
  apply lt_of_le_of_lt _ (hM.trans_le (min_le_left ε 1))
  rw [dist_pi_le_iff (by positivity)]
  intro j
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

lemma shifted_unit {p : ℕ} [Fact (Nat.Prime p)] {M : ℕ} (hM : 0 < M)
    (x : (PadicInt p)ˣ) (a : PadicInt p) :
    IsUnit (x.val + (p : PadicInt p)^M * a) := by
  have hlt : ‖(p : PadicInt p)^M * a‖ < 1 := by
    rw [norm_mul, PadicInt.norm_p_pow, zpow_neg, zpow_natCast]
    refine (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one a)).trans_lt ?_
    apply inv_lt_one_of_one_lt₀
    apply one_lt_pow₀ _ hM.ne'
    exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  rw [PadicInt.isUnit_iff, PadicInt.norm_add_eq_max_of_ne]
  · simpa using hlt.le
  · simpa using hlt.ne'

lemma eval_reduce {σ : Type*} {p : ℕ} [Fact (Nat.Prime p)] (t : ℕ)
    (f : MvPolynomial σ ℤ) (x : σ → (PadicInt p)ˣ)
    (hx : eval₂ (Int.castRingHom (PadicInt p)) (fun i => (x i).val) f = 0) :
    eval₂ (Int.castRingHom (ZMod (p ^ t)))
      (fun i => (Units.map (PadicInt.toZModPow t).toMonoidHom (x i)).val) f = 0 := by
  have h := congrArg (PadicInt.toZModPow t) hx
  rw [MvPolynomial.eval₂_comp_left, map_zero] at h
  have he : (PadicInt.toZModPow t).comp (Int.castRingHom (PadicInt p)) =
      Int.castRingHom (ZMod (p ^ t)) := by
    ext z
    change PadicInt.toZModPow t (z : PadicInt p) = (z : ZMod (p ^ t))
    exact map_intCast _ _
  rwa [he] at h

lemma shifted_inj {p : ℕ} [Fact (Nat.Prime p)] (M k : ℕ) (x : PadicInt p) :
    Function.Injective (fun z : ZMod (p ^ k) =>
      PadicInt.toZModPow (M+k) (x + (p : PadicInt p) ^ M * (z.val : PadicInt p))) := by
  have pp := (Fact.out : Nat.Prime p).pos
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ (Nat.ne_of_gt pp)⟩
  intro a b hab
  simp only [map_add, map_mul, map_pow, map_natCast, add_right_inj] at hab
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul] at hab
  have hlt (z : ZMod (p^k)) : p^M * z.val < p^(M+k) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z) (pow_pos pp _)
  have hv := congrArg ZMod.val hab
  rw [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at hv
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos pp _) hv)

lemma count_bound {n p : ℕ} [Fact (Nat.Prime p)] (f : MvPolynomial (Fin n) ℤ)
    (x : Fin n → (PadicInt p)ˣ) (i : Fin n) (M : ℕ) (hM : 0 < M)
    (h : ∀ a : Fin n → PadicInt p,
      let y := fun j => (x j).val + (p : PadicInt p) ^ M * a j
      ‖eval₂ (Int.castRingHom (PadicInt p)) y f‖ <
        ‖eval₂ (Int.castRingHom (PadicInt p)) y (pderiv i f)‖ ^ 2) (k : ℕ) :
    (p^k)^(n-1) ≤ nu p f (M+k) := by
  classical
  have pp := (Fact.out : Nat.Prime p).ne_zero
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ pp⟩
  let _ : NeZero (p ^ (M+k)) := ⟨pow_ne_zero _ pp⟩
  let J := {j : Fin n // j ≠ i}
  let A := J → ZMod (p^k)
  let a (b : A) (j : Fin n) : PadicInt p := if hj : j ≠ i then (b ⟨j, hj⟩).val else 0
  let y (b : A) (j : Fin n) := (x j).val + (p : PadicInt p)^M * a b j
  have hw (b : A) := root_of_ineq f (y b) i (fun j => shifted_unit hM (x j) (a b j)) (h (a b))
  choose w hw hcoord using hw
  let m := PadicInt.toZModPow (p := p) (M+k)
  let B := {v : Fin n → (ZMod (p^(M+k)))ˣ //
    eval₂ (Int.castRingHom (ZMod (p^(M+k)))) (fun j => (v j).val) f = 0}
  let r : A → B := fun b => ⟨fun j => Units.map m.toMonoidHom (w b j),
    eval_reduce (M+k) f (w b) (hw b)⟩
  have hr : Function.Injective r := by
    intro b c hbc
    funext j
    have hval := congrArg (fun z : B => (z.val j.val).val) hbc
    change m (w b j.val).val = m (w c j.val).val at hval
    rw [hcoord b j.val j.property, hcoord c j.val j.property] at hval
    apply shifted_inj M k (x j.val).val
    simpa [y, a, j.property, m] using hval
  have hcardJ : Fintype.card J = n-1 := by
    dsimp only [J]
    rw [Fintype.card_subtype_compl (fun j : Fin n => j = i)]
    simp
  have hcardA : Nat.card A = (p^k)^(n-1) := by
    simp [A, Nat.card_eq_fintype_card, hcardJ, ZMod.card]
  rw [← hcardA]
  exact Nat.card_le_card_of_injective r hr

lemma numeric_bound {n p : ℕ} [Fact (Nat.Prime p)] (f : MvPolynomial (Fin n) ℤ)
    (hn : 0 < n) (M k : ℕ) (hc : (p^k)^(n-1) ≤ nu p f (M+k)) :
    ((p : ℝ)^(M*(n-1)))⁻¹ ≤ normalizedCount p f (M+k) := by
  have pp := (Fact.out : Nat.Prime p).pos
  let q : ℝ := p
  change (q ^ (M*(n-1)))⁻¹ ≤ normalizedCount p f (M+k)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast pp
  have hφ : 0 < (Nat.totient (p^(M+k)) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos pp (M+k))
  have he : (q ^ (M+k)) ^ n = q^(M*(n-1)) * (q^(M+k) * (q^k)^(n-1)) := by
    calc
      _ = (q^(M+k))^(n-1) * q^(M+k) := by rw [← pow_succ, Nat.sub_add_cancel hn]
      _ = _ := by rw [pow_add q M k, mul_pow, ← pow_mul, ← pow_mul]; ring
  calc
    _ = q^(M+k) * (q^k)^(n-1) / (q^(M+k))^n := by rw [he]; field_simp
    _ ≤ _ := by
      unfold normalizedCount
      apply div_le_div₀ (by positivity) _ (by positivity) _
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [q]
        exact_mod_cast hc
      · apply pow_le_pow_left₀ (by positivity)
        dsimp [q]
        exact_mod_cast Nat.totient_le (p^(M+k))

end OMA.S_mo_227342

open OMA.S_mo_227342

theorem OMA.solution : type_of% @OMA.S_mo_227342.main := by
  intro p hp n f μ h hx
  obtain ⟨x, hx, i, hi⟩ := hx
  obtain ⟨M, hm, hM⟩ := local_ineq f (fun j => (x j).val) i hx hi
  have pp := (Fact.out : Nat.Prime p).pos
  have hn := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  refine lt_of_lt_of_le (show 0 < ((p : ℝ)^(M*(n-1)))⁻¹ by positivity) (ge_of_tendsto h ?_)
  filter_upwards [eventually_ge_atTop M] with k hk
  change ((p : ℝ)^(M*(n-1)))⁻¹ ≤ normalizedCount p f (k+1)
  have he : M + (k+1-M) = k+1 := by omega
  rw [← he]
  exact numeric_bound f hn M (k+1-M) (count_bound f x i M hm hM (k+1-M))
