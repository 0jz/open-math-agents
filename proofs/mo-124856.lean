import OMAStatements.S_mo_124856

namespace OMA.Counter
open Matrix MulOpposite TrivSqZeroExt CategoryTheory
open scoped ModuleCat.Algebra
universe u v

abbrev D := FreeAlgebra ℚ (Fin 4)
noncomputable def ltr (i : Fin 4) : D := FreeAlgebra.ι ℚ i
noncomputable def eval (v : Fin 4 → ℚ) : D →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ v
@[simp] lemma eval_ltr (v : Fin 4 → ℚ) (i : Fin 4) : eval v (ltr i) = v i := by simp [eval, ltr]
noncomputable def aug : D →ₐ[ℚ] ℚ := eval 0
noncomputable def eps : D →ₐ[ℚ] D := (Algebra.ofId ℚ D).comp aug
@[simp] lemma aug_ltr (i : Fin 4) : aug (ltr i) = 0 := eval_ltr 0 i
@[simp] lemma eps_ltr (i : Fin 4) : eps (ltr i) = 0 := by simp [eps]

noncomputable def liftTri (f g : D →ₐ[ℚ] D) (i : Fin 4) : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) D :=
  FreeAlgebra.lift ℚ fun j => !![f (ltr j), if i = j then 1 else 0; 0, g (ltr j)]

lemma tri (f g : D →ₐ[ℚ] D) (i : Fin 4) (x : D) :
    liftTri f g i x 1 0 = 0 ∧ liftTri f g i x 0 0 = f x ∧ liftTri f g i x 1 1 = g x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 j => simp [liftTri, ltr]
  | add x y hx hy => simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  | mul x y hx hy => simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]

noncomputable def deriv (f g : D →ₐ[ℚ] D) (i : Fin 4) : D →+ D where
  toFun x := liftTri f g i x 0 1
  map_zero' := by simp
  map_add' x y := by simp

@[simp] lemma deriv_ltr (f g : D →ₐ[ℚ] D) (i j : Fin 4) :
    deriv f g i (ltr j) = if i = j then 1 else 0 := by simp [deriv, liftTri, ltr]

lemma deriv_mul (f g : D →ₐ[ℚ] D) (i : Fin 4) (x y : D) :
    deriv f g i (x * y) = f x * deriv f g i y + deriv f g i x * g y := by
  change liftTri f g i (x * y) 0 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, (tri f g i x).2.1, (tri f g i y).2.2, deriv]

noncomputable abbrev hd := deriv eps (AlgHom.id ℚ D)
noncomputable abbrev tl := deriv (AlgHom.id ℚ D) eps
@[simp] lemma hd_ltr_mul (i j : Fin 4) (p : D) : hd i (ltr j * p) = if i = j then p else 0 := by
  rw [deriv_mul, deriv_ltr]
  split <;> simp
@[simp] lemma tl_mul_ltr (i j : Fin 4) (p : D) : tl i (p * ltr j) = if i = j then p else 0 := by
  rw [deriv_mul, deriv_ltr]
  split <;> simp

lemma base_left (p q : D) (h : ltr 0 * p + ltr 1 * q = 0) : p = 0 ∧ q = 0 := by
  constructor
  · simpa using congrArg (hd 0) h
  · simpa using congrArg (hd 1) h

lemma base_right (p q : D) (h : p * ltr 0 + q * ltr 2 = 0) : p = 0 ∧ q = 0 := by
  constructor
  · simpa using congrArg (tl 0) h
  · simpa using congrArg (tl 2) h

lemma dom : IsDomain D := by
  exact (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 4)).toRingEquiv.injective.isDomain _

abbrev L (a : D) : Submodule D D := Submodule.span D {a}
lemma mul_in (b a : D) : b * a ∈ L a :=
  (L a).smul_mem b (Submodule.subset_span (Set.mem_singleton a))
lemma smul_in (a : D) (r : ℚ) {x : D} (hx : x ∈ L a) : r • x ∈ L a := by
  rw [Algebra.smul_def]
  exact (L a).smul_mem (algebraMap ℚ D r) hx

lemma hd_sub (a b : D) (i : Fin 4) : hd i (b * a) - aug b • hd i a ∈ L a := by
  rw [deriv_mul]
  change (algebraMap ℚ D (aug b) * hd i a + hd i b * a) - aug b • hd i a ∈ L a
  rw [← Algebra.smul_def, add_sub_cancel_left]
  exact mul_in _ _

lemma left_pair (a p q : D) (h : ltr 0 * p + ltr 1 * q ∈ L a)
    (k : ltr 2 * p + ltr 3 * q ∈ L a) : p ∈ L a ∧ q ∈ L a := by
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp k
  change b * a = _ at hb
  change c * a = _ at hc
  have hh (i : Fin 4) := hd_sub a b i
  have hk (i : Fin 4) := hd_sub a c i
  simp only [hb, map_add, hd_ltr_mul] at hh
  simp only [hc, map_add, hd_ltr_mul] at hk
  by_cases hz : aug c = 0
  · constructor
    · simpa [hz] using hk 2
    · simpa [hz] using hk 3
  · have aux (i : Fin 4) (hi : i ≠ 2) (hj : i ≠ 3) : hd i a ∈ L a := by
      have hs : aug c • hd i a ∈ L a := by
        simpa [hi, hj] using (L a).neg_mem (hk i)
      simpa [smul_smul, hz] using smul_in a (aug c)⁻¹ hs
    constructor
    · have hp : p - aug b • hd 0 a ∈ L a := by simpa using hh 0
      simpa using (L a).add_mem hp (smul_in a (aug b) (aux 0 (by decide) (by decide)))
    · have hq : q - aug b • hd 1 a ∈ L a := by simpa using hh 1
      simpa using (L a).add_mem hq (smul_in a (aug b) (aux 1 (by decide) (by decide)))

abbrev Q (a : D) := D ⧸ L a
abbrev M := (a : D) → Q a

lemma quot_pair (a : D) (p q : Q a) (h : ltr 0 • p + ltr 1 • q = 0)
    (k : ltr 2 • p + ltr 3 • q = 0) : p = 0 ∧ q = 0 := by
  obtain ⟨x, rfl⟩ := (L a).mkQ_surjective p
  obtain ⟨y, rfl⟩ := (L a).mkQ_surjective q
  rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add] at h k
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at h k
  have hp := left_pair a x y h k
  constructor <;> rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  · exact hp.1
  · exact hp.2

noncomputable def chi : Dᵐᵒᵖ →+* ℚ where
  toFun a := eval ![1,0,0,1] a.unop
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp
  map_mul' a b := by simp [mul_comm]

@[simp] lemma chi_ltr (i : Fin 4) : chi (op (ltr i)) = (![1,0,0,1] : Fin 4 → ℚ) i := eval_ltr _ i
noncomputable instance : Module Dᵐᵒᵖ M := Module.compHom M chi
lemma op_smul (a : D) (m : M) : op a • m = chi (op a) • m := rfl
instance : SMulCommClass D Dᵐᵒᵖ M where
  smul_comm a b m := by
    induction b using MulOpposite.rec'
    simp only [op_smul]
    exact smul_comm a _ m

abbrev R := TrivSqZeroExt D M
lemma classicalRing : OMA.S_mo_124856.IsClassicalRing R := by
  classical
  let := dom
  intro x hx
  apply isUnit_iff_isUnit_fst.mpr
  let a := x.fst
  let v : M := Function.update 0 a ((L a).mkQ 1)
  have haz : a • v = 0 := by
    funext b
    by_cases hab : b = a
    · subst b
      change a • v a = 0
      have he : v a = (L a).mkQ 1 := Function.update_self a _ _
      rw [he, ← LinearMap.map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      simpa using (Submodule.subset_span (Set.mem_singleton a) : a ∈ L a)
    · change a • v b = 0
      have he : v b = 0 := Function.update_of_ne hab _ _
      simp [he]
  have hz : x * (inr v : R) = 0 := by
    apply TrivSqZeroExt.ext
    · simp
    · change x.fst • v + (op (0 : D) • x.snd) = 0
      calc
        _ = x.fst • v + 0 := congrArg (fun w : M => x.fst • v + w) (zero_smul Dᵐᵒᵖ x.snd)
        _ = 0 := (add_zero _).trans haz
  have hv := congrArg TrivSqZeroExt.snd (hx.1 (show x * (inr v : R) = x * 0 by simpa using hz))
  have hzero : (L a).mkQ 1 = 0 := by
    have hh : v = 0 := hv
    simpa [v] using congrFun hh a
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hzero
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hzero
  change b * a = 1 at hb
  exact ⟨⟨a, b, mul_eq_one_symm hb, hb⟩, rfl⟩

abbrev Mat (A : Type*) := Matrix (Fin 2) (Fin 2) A
noncomputable def A : Mat R := !![inl (ltr 0), inl (ltr 1); inl (ltr 2), inl (ltr 3)]

noncomputable def residue : R →+* ℚ where
  toFun x := aug x.fst
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by simp

lemma not_unit : ¬IsUnit A := by
  intro h
  have hu := h.map (residue.mapMatrix (m := Fin 2))
  have he : residue.mapMatrix A = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, residue]
  rw [he] at hu
  exact not_isUnit_zero hu

@[simp] lemma left_snd (a : D) (x : R) : ((inl a : R) * x).snd = a • x.snd := by
  rw [snd_mul, fst_inl, snd_inl, smul_zero, add_zero]
@[simp] lemma right_snd (a : D) (x : R) : (x * (inl a : R)).snd = chi (op a) • x.snd := by
  rw [snd_mul, fst_inl, snd_inl, smul_zero, zero_add, op_smul]

lemma kern_left (B : Mat R) (h : A * B = 0) : B = 0 := by
  have hfst (j : Fin 2) : (B 0 j).fst = 0 ∧ (B 1 j).fst = 0 := by
    apply base_left
    simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun C : Mat R => (C 0 j).fst) h
  have hsnd (j : Fin 2) (a : D) : (B 0 j).snd a = 0 ∧ (B 1 j).snd a = 0 := by
    apply quot_pair
    · simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun C : Mat R => (C 0 j).snd a) h
    · simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun C : Mat R => (C 1 j).snd a) h
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · fin_cases i
    · exact (hfst j).1
    · exact (hfst j).2
  · funext a
    fin_cases i
    · exact (hsnd j a).1
    · exact (hsnd j a).2

lemma rat_one (m : M) : (1 : ℚ) • m = m := by
  letI : Module ℚ M := inferInstance
  exact one_smul ℚ m

lemma rat_zero (m : M) : (0 : ℚ) • m = 0 := by
  letI : Module ℚ M := inferInstance
  exact zero_smul ℚ m

lemma kern_right (B : Mat R) (h : B * A = 0) : B = 0 := by
  have hfst (i : Fin 2) : (B i 0).fst = 0 ∧ (B i 1).fst = 0 := by
    apply base_right
    simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun C : Mat R => (C i 0).fst) h
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · fin_cases j
    · exact (hfst i).1
    · exact (hfst i).2
  · fin_cases j
    · simpa [-snd_mul, -one_smul, -zero_smul, A, Matrix.mul_apply, Fin.sum_univ_two, rat_one, rat_zero] using congrArg (fun C : Mat R => (C i 0).snd) h
    · simpa [-snd_mul, -one_smul, -zero_smul, A, Matrix.mul_apply, Fin.sum_univ_two, rat_one, rat_zero] using congrArg (fun C : Mat R => (C i 1).snd) h

lemma mat_regular : IsRegular A := by
  constructor
  · intro B C h
    exact sub_eq_zero.mp (kern_left (B - C) ((Matrix.mul_sub A B C).trans (sub_eq_zero.mpr h)))
  · intro B C h
    exact sub_eq_zero.mp (kern_right (B - C) ((Matrix.sub_mul B C A).trans (sub_eq_zero.mpr h)))

def compose3 (K : Type) [CommRing K] {X : Type u} {Y : Type v} {U V : Type (max u v)}
    [Ring X] [Ring Y] [Ring U] [Ring V] [Algebra K X] [Algebra K Y] [Algebra K U] [Algebra K V]
    (a : MoritaEquivalence K X U) (b : MoritaEquivalence K U V) (c : MoritaEquivalence K V Y) :
    MoritaEquivalence K X Y where
  eqv := (a.eqv.trans b.eqv).trans c.eqv
  linear := by
    change Functor.Linear K ((a.eqv.functor ⋙ b.eqv.functor) ⋙ c.eqv.functor)
    infer_instance

noncomputable def liftMorita (T : Type) [Ring T] :
    MoritaEquivalence ℤ (ULift.{u} T) (ULift.{v} (Mat T)) := by
  let e : ULift.{u} T ≃ₐ[ℤ] ULift.{max u v} T :=
    (ULift.ringEquiv.trans ULift.ringEquiv.symm).toIntAlgEquiv
  let f : Mat (ULift.{max u v} T) ≃ₐ[ℤ] ULift.{v} (Mat T) :=
    (ULift.ringEquiv.mapMatrix.trans ULift.ringEquiv.symm).toIntAlgEquiv
  exact compose3 ℤ (MoritaEquivalence.ofAlgEquiv e)
    (moritaEquivalenceMatrix (ULift.{max u v} T) ℤ (0 : Fin 2)) (MoritaEquivalence.ofAlgEquiv f)

lemma lift_classical (T : Type) [Ring T] (h : OMA.S_mo_124856.IsClassicalRing T) :
    OMA.S_mo_124856.IsClassicalRing (ULift.{u} T) := by
  intro a ha
  exact (h a.down (ULift.isRegular_down.mpr ha)).map (ULift.ringEquiv : ULift.{u} T ≃+* T).symm.toRingHom

lemma falsify (h : ∀ (X : Type u) (Y : Type v) [Ring X] [Ring Y],
      Nonempty (MoritaEquivalence ℤ X Y) →
        (OMA.S_mo_124856.IsClassicalRing X ↔ OMA.S_mo_124856.IsClassicalRing Y)) : False := by
  have hc := (h (ULift.{u} R) (ULift.{v} (Mat R)) ⟨liftMorita R⟩).mp (lift_classical R classicalRing)
  exact not_unit ((hc (ULift.up A) (ULift.isRegular_up.mpr mat_regular)).map
    (ULift.ringEquiv : ULift.{v} (Mat R) ≃+* Mat R).toRingHom)
end OMA.Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124856.main) := by
  exact OMA.Counter.falsify