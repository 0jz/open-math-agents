import OMAStatements.S_arxiv_2507_21316
import Mathlib

namespace OMA.S_arxiv_2507_21316

private structure EQuat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

private def EQuat.add (x y : EQuat) : EQuat :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

private def EQuat.neg (x : EQuat) : EQuat :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩

private def EQuat.mul (x y : EQuat) : EQuat :=
  ⟨x.a * y.a - x.b * y.b - (x.c * (y.c - y.d) + x.d * y.d),
   x.a * y.b + x.b * y.a - x.b * y.b - (-x.c * y.d + x.d * (y.c - y.d) + x.d * y.d),
   x.a * y.c - x.b * y.d + (x.c * (y.a - y.b) + x.d * y.b),
   x.a * y.d + x.b * y.c - x.b * y.d + (-x.c * y.b + x.d * (y.a - y.b) + x.d * y.b)⟩

private instance : Zero EQuat := ⟨⟨0, 0, 0, 0⟩⟩
private instance : One EQuat := ⟨⟨1, 0, 0, 0⟩⟩
private instance : Add EQuat := ⟨EQuat.add⟩
private instance : Neg EQuat := ⟨EQuat.neg⟩
private instance : Sub EQuat := ⟨fun x y => EQuat.add x (EQuat.neg y)⟩
private instance : Mul EQuat := ⟨EQuat.mul⟩

private lemma EQuat.eq_iff {x y : EQuat} :
    x = y ↔ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d := by
  cases x; cases y; simp

private lemma EQuat.add_def (x y : EQuat) : x + y = EQuat.add x y := rfl
private lemma EQuat.mul_def (x y : EQuat) : x * y = EQuat.mul x y := rfl
private lemma EQuat.neg_def (x : EQuat) : -x = EQuat.neg x := rfl
private lemma EQuat.zero_def : (0 : EQuat) = ⟨0, 0, 0, 0⟩ := rfl
private lemma EQuat.one_def : (1 : EQuat) = ⟨1, 0, 0, 0⟩ := rfl

private instance : Ring EQuat where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    cases x; cases y; cases z
    rw [EQuat.eq_iff]
    simp only [EQuat.add_def, EQuat.add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  zero_add x := by
    cases x
    rw [EQuat.eq_iff]
    simp only [EQuat.add_def, EQuat.zero_def, EQuat.add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  add_zero x := by
    cases x
    rw [EQuat.eq_iff]
    simp only [EQuat.add_def, EQuat.zero_def, EQuat.add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  add_comm x y := by
    cases x; cases y
    rw [EQuat.eq_iff]
    simp only [EQuat.add_def, EQuat.add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  neg_add_cancel x := by
    cases x
    rw [EQuat.eq_iff]
    simp only [EQuat.add_def, EQuat.neg_def, EQuat.zero_def, EQuat.add, EQuat.neg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  mul_assoc x y z := by
    cases x; cases y; cases z
    rw [EQuat.eq_iff]
    simp only [EQuat.mul_def, EQuat.mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  one_mul x := by
    cases x
    rw [EQuat.eq_iff]
    simp only [EQuat.mul_def, EQuat.one_def, EQuat.mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  mul_one x := by
    cases x
    rw [EQuat.eq_iff]
    simp only [EQuat.mul_def, EQuat.one_def, EQuat.mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  left_distrib x y z := by
    cases x; cases y; cases z
    rw [EQuat.eq_iff]
    simp only [EQuat.add_def, EQuat.mul_def, EQuat.add, EQuat.mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  right_distrib x y z := by
    cases x; cases y; cases z
    rw [EQuat.eq_iff]
    simp only [EQuat.add_def, EQuat.mul_def, EQuat.add, EQuat.mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  zero_mul x := by
    cases x
    rw [EQuat.eq_iff]
    simp only [EQuat.mul_def, EQuat.zero_def, EQuat.mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  mul_zero x := by
    cases x
    rw [EQuat.eq_iff]
    simp only [EQuat.mul_def, EQuat.zero_def, EQuat.mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private def qnorm (x : EQuat) : ℤ :=
  (x.a * x.a - x.a * x.b + x.b * x.b) + (x.c * x.c - x.c * x.d + x.d * x.d)

private lemma qnorm_mul (x y : EQuat) : qnorm (x * y) = qnorm x * qnorm y := by
  cases x; cases y
  change qnorm (EQuat.mul _ _) = _
  simp only [qnorm, EQuat.mul]
  ring

private lemma qnorm_eq_zero {x : EQuat} (h : qnorm x = 0) : x = 0 := by
  cases x with | mk a b c d =>
  simp only [qnorm] at h
  have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 + (2 * c - d) ^ 2 + 3 * d ^ 2 = 0 := by linarith
  have hb : b = 0 := by nlinarith
  have hd : d = 0 := by nlinarith
  have ha : a = 0 := by nlinarith
  have hc : c = 0 := by nlinarith
  subst ha; subst hb; subst hc; subst hd
  rfl

private def eqOmega : EQuat := ⟨0, 1, 0, 0⟩
private def eqJ : EQuat := ⟨0, 0, 1, 0⟩

private def psiFun (g : G) : EQuat := eqOmega ^ g.fst.val * eqJ ^ g.snd.val

private def psiG : G →* EQuat where
  toFun := psiFun
  map_one' := by decide
  map_mul' := by decide

private def red4 (x : EQuat) : F × F × F × F :=
  ((x.a : F), (x.b : F), (x.c : F), (x.d : F))

private lemma red4_zero : red4 0 = (0, 0, 0, 0) := rfl

private lemma red4_add (x y : EQuat) : red4 (x + y) = red4 x + red4 y := by
  cases x; cases y
  change red4 (EQuat.add _ _) = _
  simp [red4, EQuat.add]

private lemma red4_zsmul (k : ℤ) (x : EQuat) :
    red4 (k • x) = ((k : F) * (x.a : F), (k : F) * (x.b : F), (k : F) * (x.c : F), (k : F) * (x.d : F)) := by
  have h1 : ∀ (n : ℕ), red4 (n • x) =
      ((n : F) * (x.a : F), (n : F) * (x.b : F), (n : F) * (x.c : F), (n : F) * (x.d : F)) := by
    intro n
    induction n with
    | zero => simp [red4_zero]
    | succ n ih =>
      rw [succ_nsmul, red4_add, ih]
      simp [red4, add_mul]
  cases k with
  | ofNat n => simpa using h1 n
  | negSucc n =>
    rw [negSucc_zsmul]
    have hneg : ∀ y : EQuat, red4 (-y) = -red4 y := fun y => by
      cases y; change red4 (EQuat.neg _) = _; simp [red4, EQuat.neg]
    rw [hneg, h1 (n + 1)]
    have hcast : (Int.negSucc n : F) = -((n + 1 : ℕ) : F) := by simp
    rw [hcast]
    simp only [Prod.neg_mk, neg_mul]

private noncomputable def evalF (u : A) : F × F × F × F :=
  ∑ g : G, (u.coeff g * (psiG g).a, u.coeff g * (psiG g).b,
    u.coeff g * (psiG g).c, u.coeff g * (psiG g).d)

private lemma evalF_add (u v : A) : evalF (u + v) = evalF u + evalF v := by
  unfold evalF
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, Prod.mk_add_mk]

private lemma evalF_of (g : G) : evalF (MonoidAlgebra.of F G g) = red4 (psiG g) := by
  unfold evalF red4
  rw [Finset.sum_eq_single g]
  · simp [MonoidAlgebra.of_apply]
  · intro h _ hne
    have h0 : (MonoidAlgebra.of F G g).coeff h = 0 := by
      simp [MonoidAlgebra.of_apply, hne.symm]
    rw [h0]
    simp
  · intro h; exact absurd (Finset.mem_univ g) h

private lemma not_allIdempotentsLift : ¬ allIdempotentsLift := by
  intro hlift
  let R : A := MonoidAlgebra.of F G r
  let S : A := MonoidAlgebra.of F G s
  have hof_mul : ∀ g1 g2 : G, MonoidAlgebra.of F G g1 * MonoidAlgebra.of F G g2 =
      MonoidAlgebra.of F G (g1 * g2) := fun g1 g2 => (map_mul (MonoidAlgebra.of F G) g1 g2).symm
  have hR3 : R * R * R = 1 := by
    simp only [R, hof_mul]
    have : r * r * r = 1 := by decide
    rw [this, map_one]
  have hS4 : S * S * (S * S) = 1 := by
    simp only [S, hof_mul]
    have : s * s * (s * s) = 1 := by decide
    rw [this, map_one]
  have hSR : S * R = R * R * S := by
    simp only [R, S, hof_mul]
    have : s * r = r * r * s := by decide
    rw [this]
  have hS2R : (S * S) * R = R * (S * S) := by
    simp only [R, S, hof_mul]
    have : s * s * r = r * (s * s) := by decide
    rw [this]
  have hchar2 : ∀ u : A, u + u = 0 := by
    intro u
    apply MonoidAlgebra.ext
    ext g
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero, Finsupp.add_apply, Finsupp.zero_apply]
    exact CharTwo.add_self_eq_zero (u.coeff g)
  have hsub_eq_add : ∀ u v : A, u - v = u + v := by
    intro u v
    have : u - v + v = u + v + v := by rw [sub_add_cancel, add_assoc, hchar2, add_zero]
    exact add_right_cancel this
  let y0 : A := (1 + R) * (1 + S)
  let y : A := y0 * y0
  have hy_form : y = 1 + R * R + S + R * S + R * (S * S) + R * R * (S * S) := by
    have h1 : (1 + S) * (1 + R) = 1 + R + S + R * R * S := by
      calc (1 + S) * (1 + R) = 1 + R + S + S * R := by noncomm_ring
        _ = 1 + R + S + R * R * S := by rw [hSR]
    have h2 : (1 + R) * ((1 + S) * (1 + R)) = 1 + R * R + R * S + R * R * S := by
      rw [h1]
      have hRR3 : R * (R * R * S) = S := by
        rw [← mul_assoc, ← mul_assoc, hR3, one_mul]
      calc (1 + R) * (1 + R + S + R * R * S)
          = 1 + (R + R) + R * R + (S + R * (R * R * S)) + R * S + R * R * S := by noncomm_ring
        _ = 1 + R * R + R * S + R * R * S := by rw [hRR3, hchar2 R, hchar2 S]; abel
    have h3 : y = (1 + R) * ((1 + S) * (1 + R)) * (1 + S) := by
      dsimp only [y, y0]; noncomm_ring
    rw [h3, h2]
    calc (1 + R * R + R * S + R * R * S) * (1 + S)
        = 1 + R * R + S + R * S + (R * R * S + R * R * S) + R * (S * S) + R * R * (S * S) := by noncomm_ring
      _ = 1 + R * R + S + R * S + R * (S * S) + R * R * (S * S) := by rw [hchar2]; abel
  have hy_idem : y * y = y := by
    have hdiff : y0 * y0 + y0 = (1 + S * S) * (R + R * R) := by
      have hy0_exp : y0 = 1 + R + S + R * S := by dsimp only [y0]; noncomm_ring
      have hR_comm : (1 + S * S) * (R + R * R) = R + R * R + R * (S * S) + R * R * (S * S) := by
        have hS2R2 : (S * S) * (R * R) = R * R * (S * S) := by
          rw [← mul_assoc, hS2R, mul_assoc, hS2R, ← mul_assoc]
        calc (1 + S * S) * (R + R * R)
            = R + R * R + (S * S) * R + (S * S) * (R * R) := by noncomm_ring
          _ = R + R * R + R * (S * S) + R * R * (S * S) := by rw [hS2R, hS2R2]
      rw [hR_comm]
      change y + y0 = _
      rw [hy_form, hy0_exp]
      calc (1 + R * R + S + R * S + R * (S * S) + R * R * (S * S)) + (1 + R + S + R * S)
          = (1 + 1) + (S + S) + (R * S + R * S) + R + R * R + R * (S * S) + R * R * (S * S) := by abel
        _ = R + R * R + R * (S * S) + R * R * (S * S) := by rw [hchar2 1, hchar2 S, hchar2 (R * S)]; abel
    have hsq0 : (1 + S * S) * (1 + S * S) = 0 := by
      calc (1 + S * S) * (1 + S * S) = 1 + (S * S + S * S) + S * S * (S * S) := by noncomm_ring
        _ = 1 + 0 + 1 := by rw [hchar2, hS4]
        _ = 0 := by rw [add_zero, hchar2]
    have hcomm_S2 : (R + R * R) * (1 + S * S) = (1 + S * S) * (R + R * R) := by
      have hS2R2 : (S * S) * (R * R) = R * R * (S * S) := by
        rw [← mul_assoc, hS2R, mul_assoc, hS2R, ← mul_assoc]
      calc (R + R * R) * (1 + S * S)
          = R + R * R + R * (S * S) + R * R * (S * S) := by noncomm_ring
        _ = R + R * R + (S * S) * R + (S * S) * (R * R) := by rw [hS2R, hS2R2]
        _ = (1 + S * S) * (R + R * R) := by noncomm_ring
    have hdelta2 : (y0 * y0 + y0) * (y0 * y0 + y0) = 0 := by
      rw [hdiff]
      calc (1 + S * S) * (R + R * R) * ((1 + S * S) * (R + R * R))
          = (1 + S * S) * ((R + R * R) * (1 + S * S)) * (R + R * R) := by noncomm_ring
        _ = (1 + S * S) * ((1 + S * S) * (R + R * R)) * (R + R * R) := by rw [hcomm_S2]
        _ = ((1 + S * S) * (1 + S * S)) * ((R + R * R) * (R + R * R)) := by noncomm_ring
        _ = 0 := by rw [hsq0, zero_mul]
    have h1 : y * y + y = (y0 * y0 + y0) * (y0 * y0 + y0) - (y0 * y0 * y0 + y0 * y0 * y0) := by
      dsimp only [y]; noncomm_ring
    rw [hdelta2, hchar2, sub_zero] at h1
    rw [← hsub_eq_add] at h1
    exact sub_eq_zero.1 h1
  obtain ⟨a, k, hk1, haa, hreda⟩ := hlift y hy_idem
  let Psi : MonoidAlgebra ℤ G →+* EQuat := MonoidAlgebra.lift ℤ EQuat G psiG
  have hPsi_idem : Psi a * (Psi a - k • (1 : EQuat)) = 0 := by
    have h1 : Psi (a * a) = Psi (k • a) := congrArg Psi haa
    rw [map_mul, map_zsmul] at h1
    have h2 : Psi a * (k • (1 : EQuat)) = k • Psi a := by rw [mul_smul_comm, mul_one]
    rw [mul_sub, h2, h1, sub_self]
  have hPsi_cases : Psi a = 0 ∨ Psi a = k • (1 : EQuat) := by
    have hn := congrArg qnorm hPsi_idem
    rw [qnorm_mul] at hn
    change qnorm (Psi a) * qnorm (Psi a - k • (1 : EQuat)) = 0 at hn
    rcases mul_eq_zero.1 hn with h0 | h1
    · exact Or.inl (qnorm_eq_zero h0)
    · exact Or.inr (sub_eq_zero.1 (qnorm_eq_zero h1))
  have hred4_cases : red4 (Psi a) = (0, 0, 0, 0) ∨ red4 (Psi a) = (1, 0, 0, 0) := by
    rcases hPsi_cases with h0 | h1
    · left; rw [h0, red4_zero]
    · right
      rw [h1, red4_zsmul]
      change ((k : F) * 1, (k : F) * 0, (k : F) * 0, (k : F) * 0) = (1, 0, 0, 0)
      simp [hk1]
  have hred4_eval : red4 (Psi a) = evalF y := by
    have hPsi_eq : Psi a = ∑ g : G, (a.coeff g) • psiG g := by
      change (MonoidAlgebra.lift ℤ EQuat G psiG) a = _
      rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rw [hPsi_eq]
    have hred_sum : ∀ (S : Finset G) (f : G → EQuat), red4 (∑ g ∈ S, f g) = ∑ g ∈ S, red4 (f g) := by
      intro S f
      classical
      induction S using Finset.induction with
      | empty => simp [red4_zero]
      | insert g S hg ih => rw [Finset.sum_insert hg, Finset.sum_insert hg, red4_add, ih]
    rw [hred_sum]
    unfold evalF
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [red4_zsmul]
    have hg : (a.coeff g : F) = y.coeff g := by
      have := congrArg (fun f : A => f.coeff g) hreda
      simpa [red, MonoidAlgebra.coeff_mapRingHom] using this
    rw [hg]
  have hval : evalF y = ((1 : F), (1 : F), (1 : F), (1 : F)) := by
    have hy_of : y = MonoidAlgebra.of F G 1 + MonoidAlgebra.of F G (r * r) +
        MonoidAlgebra.of F G s + MonoidAlgebra.of F G (r * s) +
        MonoidAlgebra.of F G (r * (s * s)) + MonoidAlgebra.of F G (r * r * (s * s)) := by
      rw [hy_form]
      simp only [R, S, hof_mul, map_one]
    rw [hy_of]
    simp only [evalF_add, evalF_of]
    decide
  rw [hred4_eval, hval] at hred4_cases
  rcases hred4_cases with h0 | h1
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)

private def rho0 : G →* Matrix (Fin 1) (Fin 1) ℤ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := by simp

private def matR : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, -1]]
private def matS : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![1, 0]]

private def rho1 : G →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun g := matR ^ g.fst.val * matS ^ (g.snd.val % 2)
  map_one' := by decide
  map_mul' := by decide

private lemma mem_pos_10 : (1, 0) ∈ positiveImage := by
  refine AddSubmonoid.subset_closure ⟨1, rho0, ?_⟩
  unfold integralClass species
  have hT : Matrix.toLin' ((rho0 r).map (Int.castRingHom F)) - 1 = 0 := by
    ext x i; simp [rho0]
  rw [hT, LinearMap.ker_zero, LinearMap.range_zero]
  simp [finrank_top]

private lemma zmod2_cases (x : F) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma mem_pos_02 : (0, 2) ∈ positiveImage := by
  refine AddSubmonoid.subset_closure ⟨2, rho1, ?_⟩
  unfold integralClass species
  have hR : rho1 r = matR := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hR]
  set T := Matrix.toLin' (matR.map (Int.castRingHom F)) - 1
  have hker : T.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp only [T, LinearMap.sub_apply, Module.End.one_apply, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, matR, Pi.sub_apply, Pi.zero_apply] at h0 h1
    rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1
    · ext i; fin_cases i <;> assumption
    · rw [hx0, hx1] at h0; exact absurd h0 (by decide)
    · rw [hx0, hx1] at h0; exact absurd h0 (by decide)
    · rw [hx0, hx1] at h1; exact absurd h1 (by decide)
  have hrank : Module.finrank F ↥T.range + Module.finrank F ↥T.ker = Module.finrank F (Fin 2 → F) :=
    LinearMap.finrank_range_add_finrank_ker T
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrank
  rw [hker, finrank_bot, hrank]

private lemma even_finrank_of_quad {W : Type} [AddCommGroup W] [Module F W] [Module.Finite F W]
    (S : Module.End F W) (hS : S * S + S + 1 = 0) : Even (Module.finrank F W) := by
  classical
  suffices ∀ d : ℕ, ∀ (W : Type) [AddCommGroup W] [Module F W] [Module.Finite F W],
      Module.finrank F W = d → ∀ (S : Module.End F W), S * S + S + 1 = 0 → Even d by
    exact this (Module.finrank F W) W rfl S hS
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W _ _ _ hd S hS
    by_cases h0 : d = 0
    · rw [h0]; exact ⟨0, rfl⟩
    · have hnt : Nontrivial W := by
        by_contra h
        rw [not_nontrivial_iff_subsingleton] at h
        have := Module.finrank_zero_of_subsingleton (R := F) (M := W)
        omega
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      have h2W : ∀ z : W, z + z = 0 := fun z => by
        have := Module.add_smul (1 : F) (1 : F) z
        have h11 : (1 : F) + (1 : F) = 0 := by decide
        rw [h11, zero_smul, one_smul] at this
        exact this.symm
      have hSw_eq : S (S w) + S w + w = 0 := by
        have := congrArg (fun f : Module.End F W => f w) hS
        simpa [Module.End.mul_apply] using this
      have hSw_ne : S w ≠ w := by
        intro heq
        rw [heq, heq] at hSw_eq
        have h3 : w + w + w = w := by rw [h2W w, zero_add]
        rw [h3] at hSw_eq
        exact hw hSw_eq
      have hSw_ne0 : S w ≠ 0 := by
        intro heq
        rw [heq, map_zero, zero_add, zero_add] at hSw_eq
        exact hw hSw_eq
      let U : Submodule F W := Submodule.span F ({w, S w} : Set W)
      have hU_inv : ∀ u ∈ U, S u ∈ U := by
        intro u hu
        rw [Submodule.mem_span_pair] at hu
        rcases hu with ⟨a, b, rfl⟩
        rw [map_add, map_smul, map_smul]
        have hSSw : S (S w) = w + S w := by
          have hadd := congrArg (fun z => z + (w + S w)) hSw_eq
          simp only [zero_add] at hadd
          have h00 : (S w + S w) + (w + w) = 0 := by rw [h2W (S w), h2W w, add_zero]
          calc S (S w) = S (S w) + 0 := (add_zero _).symm
            _ = S (S w) + ((S w + S w) + (w + w)) := by rw [h00]
            _ = (S (S w) + S w + w) + (w + S w) := by abel
            _ = w + S w := hadd
        rw [hSSw]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span (by simp))
            (Submodule.subset_span (by simp))))
      have hU_dim : Module.finrank F U = 2 := by
        have hli : LinearIndependent F ![w, S w] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_two] at hc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
          rcases zmod2_cases (c 0) with h1 | h1 <;> rcases zmod2_cases (c 1) with h2 | h2
          · intro i; fin_cases i <;> assumption
          · simp [h1, h2] at hc; exact absurd hc hSw_ne0
          · simp [h1, h2] at hc; exact absurd hc hw
          · simp [h1, h2] at hc
            have : S w = w := by
              calc S w = (w + S w) + w := by rw [add_comm w (S w), add_assoc, h2W w, add_zero]
                _ = 0 + w := by rw [hc]
                _ = w := zero_add w
            exact absurd this hSw_ne
        have hU_eq : U = Submodule.span F (Set.range ![w, S w]) := by
          dsimp only [U]
          congr 1
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          tauto
        rw [hU_eq, finrank_span_eq_card hli]
        simp
      let S' : Module.End F (W ⧸ U) :=
        Submodule.mapQ U U S (fun u hu => hU_inv u hu)
      have hS' : S' * S' + S' + 1 = 0 := by
        apply LinearMap.ext
        intro q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U q
        have h1 : S' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (S x) := rfl
        have h2 : S' (Submodule.Quotient.mk (S x)) = Submodule.Quotient.mk (S (S x)) := rfl
        simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply,
          LinearMap.zero_apply, h1, h2]
        rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add]
        have hx : S (S x) + S x + x = 0 := by
          have := congrArg (fun f : Module.End F W => f x) hS
          simpa [Module.End.mul_apply] using this
        rw [hx]
        rfl
      have hquot : Module.finrank F (W ⧸ U) + Module.finrank F U = Module.finrank F W :=
        Submodule.finrank_quotient_add_finrank U
      rw [hU_dim, hd] at hquot
      have hlt : Module.finrank F (W ⧸ U) < d := by omega
      have hev := ih (Module.finrank F (W ⧸ U)) hlt (W ⧸ U) rfl S' hS'
      rcases hev with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩

private lemma holds_projectiveClassCondition : projectiveClassCondition := by
  intro n ρ _
  unfold species
  have hr3 : r * r * r = 1 := by decide
  have hT3 : ρ r * ρ r * ρ r = 1 := by
    rw [← map_mul, ← map_mul, hr3, map_one]
  set T : Module.End F (Fin n → F) := ρ r
  let W : Submodule F (Fin n → F) := (T - 1).range
  have hW_inv : ∀ w ∈ W, T w ∈ W := by
    rintro _ ⟨v, rfl⟩
    refine ⟨T v, ?_⟩
    simp
  let S : Module.End F W := LinearMap.restrict T hW_inv
  have hS : S * S + S + 1 = 0 := by
    apply LinearMap.ext
    rintro ⟨w, hw⟩
    apply Subtype.ext
    rcases hw with ⟨v, rfl⟩
    change T (T (T v - v)) + T (T v - v) + (T v - v) = 0
    have hT3v : T (T (T v)) = v := by
      have := congrArg (fun f : Module.End F (Fin n → F) => f v) hT3
      simpa [Module.End.mul_apply] using this
    simp only [map_sub]
    rw [hT3v]
    abel
  have hev : Even (Module.finrank F W) := even_finrank_of_quad S hS
  rcases hev with ⟨k, hk⟩
  have heq : (Module.finrank F ↥(T - 1).ker, Module.finrank F ↥(T - 1).range) =
      (Module.finrank F ↥(T - 1).ker) • (1, 0) + k • (0, 2) := by
    ext
    · simp
    · change Module.finrank F W = _
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
      omega
  rw [heq]
  exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ mem_pos_10 _)
    (AddSubmonoid.nsmul_mem _ mem_pos_02 _)

private theorem main_disproof : ¬ (allIdempotentsLift ↔ projectiveClassCondition) := by
  intro h
  exact not_allIdempotentsLift (h.2 holds_projectiveClassCondition)

end OMA.S_arxiv_2507_21316

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_21316.main) :=
  OMA.S_arxiv_2507_21316.main_disproof
