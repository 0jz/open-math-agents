import OMAStatements.S_mo_324782

namespace OMA.Heis
open S_mo_324782
open scoped BigOperators
universe u v
def K := ULift.{u} ℚ
instance : Field K.{u} := inferInstanceAs (Field (ULift.{u} ℚ))
abbrev L := ULift.{v} ℚ
abbrev H := Fin 3 → L.{v}
instance : CharZero K.{u} where
  cast_injective _ _ h := Nat.cast_injective (R := ℚ) (congrArg ULift.down h)
def lc : L.{v} ≃+* K.{u} := by
  change ULift.{v} ℚ ≃+* ULift.{u} ℚ
  exact ULift.ringEquiv.trans ULift.ringEquiv.symm
instance : Module K.{u} L.{v} := Module.compHom L lc.symm.toRingHom
lemma hsmul (r : K.{u}) (a : H.{v}) (i : Fin 3) : (r • a) i = lc.symm r * a i := rfl

def hb (a b : H) : H := fun i => if i = 2 then 2 * (a 0 * b 1 - b 0 * a 1) else 0
instance : LieRing H.{v} where
  bracket := hb
  add_lie := by
    intro x y z
    funext i
    by_cases h : i = 2 <;> (simp [hb, h] <;> ring)
  lie_add := by
    intro x y z
    funext i
    by_cases h : i = 2 <;> (simp [hb, h] <;> ring)
  lie_self := by
    intro x
    funext i
    by_cases h : i = 2 <;> simp [hb, h]
  leibniz_lie := by
    intro x y z
    funext i
    change hb x (hb y z) i = hb (hb x y) z i + hb y (hb x z) i
    simp [hb]
instance : LieAlgebra K.{u} H.{v} where
  lie_smul := by
    intro t x y
    funext i
    change hb x (t • y) i = (t • hb x y) i
    simp only [hsmul, hb]
    by_cases h : i = 2 <;> (simp [h] <;> ring)

abbrev PP := MvPolynomial (Fin 3) K.{u}
abbrev UU := U K.{u} H.{v}
abbrev SS := S K.{u} H.{v}
noncomputable abbrev I := UniversalEnvelopingAlgebra.ι (L := H.{v}) K.{u}
noncomputable abbrev J := SymmetricAlgebra.ι K.{u} H.{v}
noncomputable abbrev X (i : Fin 3) : PP.{u} := MvPolynomial.X i
noncomputable abbrev pD (i : Fin 3) := MvPolynomial.pderiv (R := K.{u}) i
noncomputable abbrev c (r : K.{u}) : PP.{u} := MvPolynomial.C r

noncomputable def space : H.{v} ≃ₗ[K.{u}] (Fin 3 → K.{u}) where
  toFun a i := lc.{u,v} (a i)
  invFun a i := lc.{u,v}.symm (a i)
  left_inv a := by funext i; exact lc.{u,v}.symm_apply_apply (a i)
  right_inv a := by funext i; exact lc.{u,v}.apply_symm_apply (a i)
  map_add' a b := by funext i; exact map_add lc.{u,v} (a i) (b i)
  map_smul' r a := by
    funext i
    change lc.{u,v} ((r • a) i) = r * lc.{u,v} (a i)
    rw [hsmul r a i, map_mul, RingEquiv.apply_symm_apply]

noncomputable def basis : Module.Basis (Fin 3) K.{u} H.{v} := (Pi.basisFun K (Fin 3)).map space.symm
noncomputable def coord : SS.{u,v} ≃ₐ[K.{u}] PP.{u} := SymmetricAlgebra.equivMvPolynomial basis
noncomputable def ell (a : Fin 3 → K.{u}) : PP.{u} := c (a 0) * X 0 + c (a 1) * X 1 + c (a 2) * X 2
lemma c_smul (r : K.{u}) (p : PP.{u}) : r • p = c r * p := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
lemma coord_gen (a : H.{v}) : coord.{u,v} (J a) = ell (space a) := by
  have h : coord.{u,v} (J a) = ∑ i : Fin 3, space.{u,v} a i • X i := by
    conv_lhs => rw [← basis.{u,v}.sum_repr a]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul]
    change (basis.repr a i) • SymmetricAlgebra.equivMvPolynomial basis (J (basis i)) = _
    rw [SymmetricAlgebra.equivMvPolynomial_ι_apply]
    rfl
  rw [h, Fin.sum_univ_three]
  simp only [c_smul, ell]

lemma uInd {P : UU.{u,v} → Prop} (h₁ : ∀ r : K.{u}, P (algebraMap K UU r)) (hI : ∀ a, P (I a))
    (hm : ∀ a b, P a → P b → P (a * b)) (ha : ∀ a b, P a → P b → P (a + b)) (a : UU.{u,v}) : P a := by
  have hs : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom K.{u} H.{v}) := RingCon.mkₐ_surjective _
  obtain ⟨t, rfl⟩ := hs a
  have hi : ∀ b : H.{v}, P (UniversalEnvelopingAlgebra.mkAlgHom K.{u} H.{v} (TensorAlgebra.ι K b)) := hI
  generalize UniversalEnvelopingAlgebra.mkAlgHom K.{u} H.{v} = f at hi ⊢
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact h₁ r
  | ι b => exact hi b
  | add a b ha₁ hb₁ => rw [map_add]; exact ha _ _ ha₁ hb₁
  | mul a b ha₁ hb₁ => rw [map_mul]; exact hm _ _ ha₁ hb₁

lemma lieI (a b : H.{v}) : I.{u,v} ⁅a, b⁆ = I a * I b - I b * I a := by
  let : LieRing UU.{u,v} := LieRing.ofAssociativeRing
  exact I.map_lie a b

lemma cent (a b : H.{v}) (x : UU.{u,v}) : I ⁅a,b⁆ * x = x * I ⁅a,b⁆ := by
  apply uInd _ _ _ _ x
  · intro r
    exact (Algebra.commutes _ _).symm
  · intro d
    apply sub_eq_zero.mp
    rw [← lieI]
    have hz : ⁅(⁅a,b⁆ : H), d⁆ = 0 := by
      funext i
      change hb (hb a b) d i = 0
      simp [hb]
    rw [hz, map_zero]
  · intro p q hp hq
    calc
      _ = (I ⁅a,b⁆ * p) * q := (mul_assoc ..).symm
      _ = p * (I ⁅a,b⁆ * q) := by rw [hp, mul_assoc]
      _ = _ := by rw [hq, mul_assoc]
  · intro p q hp hq
    simp only [mul_add, add_mul, hp, hq]

noncomputable def jordan : H.{v} →ₗ[K.{u}] Module.End K.{u} UU.{u,v} where
  toFun a := (2⁻¹ : K) • (LinearMap.mulLeft K (I a) + LinearMap.mulRight K (I a))
  map_add' a b := by
    ext w
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, map_add, add_mul, mul_add, smul_add]
    abel
  map_smul' r a := by
    ext w
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add,
      RingHom.id_apply, smul_comm (2⁻¹ : K) r]

lemma jordan_apply (a : H.{v}) (w : UU.{u,v}) : jordan a w = (2⁻¹ : K) • (I a * w + w * I a) := rfl
lemma jordan_comm (a b : H.{v}) : jordan.{u,v} a * jordan b = jordan b * jordan a := by
  apply LinearMap.ext
  intro w
  change jordan a (jordan b w) = jordan b (jordan a w)
  have h := cent a b w
  rw [lieI, sub_mul, mul_sub] at h
  simp only [jordan_apply, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul]
  apply congrArg ((2⁻¹ : K) • ·)
  apply congrArg ((2⁻¹ : K) • ·)
  simp only [mul_assoc] at h ⊢
  rw [← sub_eq_zero] at h ⊢
  abel_nf at h ⊢
  rw [← h]

noncomputable def jAct : SS.{u,v} →ₐ[K.{u}] Module.End K.{u} UU.{u,v} := by
  refine (TensorAlgebra.symRingCon K H).liftₐEquiv ⟨TensorAlgebra.lift K jordan, ?_⟩
  apply RingCon.ringConGen_le.2
  intro a b h
  cases h with
  | mul_comm a b =>
    change (TensorAlgebra.lift K jordan) _ = (TensorAlgebra.lift K jordan) _
    simpa only [map_mul, TensorAlgebra.lift_ι_apply] using jordan_comm a b
lemma jAct_gen (a : H.{v}) : jAct.{u,v} (J a) = jordan a := by
  change (TensorAlgebra.lift K jordan) (TensorAlgebra.ι K a) = _
  simp

noncomputable def jSym : SS.{u,v} →ₗ[K.{u}] UU.{u,v} := (LinearMap.applyₗ (R := K) 1).comp jAct.toLinearMap
lemma jSym_mul (a : H.{v}) (p : SS.{u,v}) : jSym (J a * p) = jordan a (jSym p) := by
  change jAct (J a * p) 1 = _
  rw [map_mul, jAct_gen]
  rfl
lemma jSym_one : jSym.{u,v} 1 = 1 := by change jAct 1 1 = 1; rw [show jAct.{u,v} 1 = 1 from map_one jAct]; rfl

lemma jSym_surj : Function.Surjective jSym.{u,v} := by
  let R := LinearMap.range jSym.{u,v}
  have hR (p : SS.{u,v}) (x : UU.{u,v}) (hx : x ∈ R) : jAct p x ∈ R := by
    obtain ⟨q, rfl⟩ := hx
    exact ⟨p * q, by change jAct (p * q) 1 = _; rw [map_mul]; rfl⟩
  have h1 : (1 : UU.{u,v}) ∈ R := ⟨1, jSym_one⟩
  have hcomm (a : H.{v}) (p : SS.{u,v}) : ∀ x : UU.{u,v}, x ∈ R → I a * x - x * I a ∈ R →
      I a * jAct p x - jAct p x * I a ∈ R := by
    induction p using SymmetricAlgebra.induction K H with
    | algebraMap r =>
      intro x hx hc
      rw [AlgHom.commutes]
      change I a * (r • x) - (r • x) * I a ∈ R
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact R.smul_mem r hc
    | ι b =>
      intro x hx hc
      rw [jAct_gen]
      have he : I a * jordan b x - jordan b x * I a =
          jordan ⁅a,b⁆ x + jordan b (I a * x - x * I a) := by
        simp only [jordan_apply, lieI, smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_sub,
          mul_add, add_mul, sub_mul, mul_sub, mul_assoc]
        congr 1
        abel
      rw [he, ← jAct_gen, ← jAct_gen]
      exact R.add_mem (hR _ _ hx) (hR _ _ hc)
    | mul p q hp hq =>
      intro x hx hc
      rw [map_mul]
      exact hp _ (hR _ _ hx) (hq _ hx hc)
    | add p q hp hq =>
      intro x hx hc
      simp only [map_add, LinearMap.add_apply, mul_add, add_mul]
      convert R.add_mem (hp x hx hc) (hq x hx hc) using 1
      abel
  have hin (a : H.{v}) (x : UU.{u,v}) (hx : x ∈ R) : I a * x ∈ R := by
    obtain ⟨p, rfl⟩ := hx
    have hc := hcomm a p 1 h1 (by simp)
    have hj := hR (J a) (jSym p) (LinearMap.mem_range_self jSym p)
    rw [jAct_gen] at hj
    have hEq : I a * jSym p = jordan a (jSym p) + (2⁻¹ : K) • (I a * jSym p - jSym p * I a) := by
      rw [jordan_apply, ← smul_add]
      module
    rw [hEq]
    exact R.add_mem hj (R.smul_mem _ hc)
  have hAll (a : UU.{u,v}) : ∀ x : UU.{u,v}, x ∈ R → a * x ∈ R := by
    apply uInd _ hin _ _ a
    · intro r x hx
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact R.smul_mem r hx
    · intro a b ha hb x hx
      rw [mul_assoc]
      exact ha _ (hb _ hx)
    · intro a b ha hb x hx
      rw [add_mul]
      exact R.add_mem (ha _ hx) (hb _ hx)
  intro a
  change a ∈ R
  simpa using hAll a 1 h1

lemma dcomm (p : PP.{u}) : pD 0 (pD 1 p) = pD 1 (pD 0 p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial m a =>
    simp only [MvPolynomial.pderiv_monomial, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), tsub_zero, tsub_right_comm]
    congr 1
    ring

noncomputable def w (s : PP.{u}) (a : Fin 3 → K.{u}) (p : PP.{u}) : PP.{u} :=
  ell a * p + s * X 2 * (c (a 0) * pD 1 p - c (a 1) * pD 0 p)
noncomputable def wl (s : PP.{u}) : (Fin 3 → K.{u}) →ₗ[K.{u}] Module.End K.{u} PP.{u} where
  toFun a :=
    { toFun := w s a
      map_add' p q := by simp only [w, map_add]; ring
      map_smul' r p := by
        simp only [RingHom.id_apply, c_smul, w, MvPolynomial.pderiv_C_mul]
        ring }
  map_add' a b := by
    apply LinearMap.ext
    intro p
    change w s (a+b) p = w s a p + w s b p
    simp only [w, ell, Pi.add_apply, map_add]
    ring
  map_smul' r a := by
    apply LinearMap.ext
    intro p
    change w s (r • a) p = r • w s a p
    simp only [w, Pi.smul_apply, ell, smul_eq_mul, map_mul, c_smul]
    ring

lemma w_comm (s t : PP.{u}) (hs : pD 0 s = 0 ∧ pD 1 s = 0) (ht : pD 0 t = 0 ∧ pD 1 t = 0)
    (a b : Fin 3 → K.{u}) (p : PP.{u}) :
    w s a (w t b p) - w t b (w s a p) =
      (s + t) * X 2 * (c (a 0) * c (b 1) - c (b 0) * c (a 1)) * p := by
  simp only [w, ell, map_add, map_sub, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), hs.1, hs.2, ht.1, ht.2, dcomm]
  ring

noncomputable instance : LieRing (Module.End K.{u} PP.{u}) := LieRing.ofAssociativeRing
noncomputable instance : LieAlgebra K.{u} (Module.End K.{u} PP.{u}) := LieAlgebra.ofAssociativeAlgebra

noncomputable def repLie : H.{v} →ₗ⁅K.{u}⁆ Module.End K.{u} PP.{u} where
  toLinearMap := (wl 1).comp space.toLinearMap
  map_lie' {a b} := by
    apply LinearMap.ext
    intro p
    change w 1 (space (hb a b)) p = w 1 (space a) (w 1 (space b) p) - w 1 (space b) (w 1 (space a) p)
    rw [w_comm 1 1 (by simp) (by simp)]
    change w 1 (fun i => lc.{u,v} (hb a b i)) p = _
    have htwo : c (lc.{u,v} (2 : L.{v})) = (2 : PP.{u}) :=
      (congrArg c (map_ofNat lc.{u,v} 2)).trans (map_ofNat (MvPolynomial.C : K.{u} →+* PP.{u}) 2)
    simp [w, ell, hb, space, htwo] <;> ring <;> simp

noncomputable def rep : UU.{u,v} →ₐ[K.{u}] Module.End K.{u} PP.{u} := UniversalEnvelopingAlgebra.lift K repLie
noncomputable def T : UU.{u,v} →ₗ[K.{u}] PP.{u} := (LinearMap.applyₗ (R := K) 1).comp rep.toLinearMap
lemma rep_i (a : H.{v}) (p : PP.{u}) : rep (I a) p = w 1 (space a) p := by
  change (UniversalEnvelopingAlgebra.lift K repLie) (I a) p = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl
lemma T_one : T.{u,v} 1 = 1 := by
  change rep 1 1 = 1
  rw [show rep.{u,v} 1 = 1 from map_one rep]
  rfl
lemma T_left (a : H.{v}) (x : UU.{u,v}) : T (I a * x) = w 1 (space a) (T x) := by
  change rep (I a * x) 1 = _
  rw [map_mul, Module.End.mul_apply, rep_i]
  rfl
lemma T_right (a : H.{v}) (x : UU.{u,v}) : T (x * I a) = w (-1) (space a) (T x) := by
  have h (x : UU.{u,v}) : ∀ p : PP.{u}, rep x (w (-1) (space a) p) = w (-1) (space a) (rep x p) := by
    apply uInd _ _ _ _ x
    · intro r p
      rw [AlgHom.commutes]
      change r • w (-1) (space a) p = w (-1) (space a) (r • p)
      exact (map_smul ((wl (-1)) (space a)) r p).symm
    · intro b p
      simp only [rep_i]
      apply sub_eq_zero.mp
      rw [w_comm 1 (-1) (by simp) (by simp)]
      simp
    · intro x y hx hy p
      simp only [map_mul, Module.End.mul_apply, hy, hx]
    · intro x y hx hy p
      simp only [map_add, LinearMap.add_apply, hx, hy]
      exact (map_add (wl (-1) (space a)) _ _).symm
  change rep (x * I a) 1 = w (-1) (space a) (rep x 1)
  rw [map_mul, Module.End.mul_apply, rep_i, ← h]
  congr 1
  simp [w]

lemma T_jordan (a : H.{v}) (x : UU.{u,v}) : T (jordan a x) = ell (space a) * T x := by
  rw [jordan_apply, map_smul, map_add, T_left, T_right]
  have he : w 1 (space a) (T x) + w (-1) (space a) (T x) = ell (space a) * T x + ell (space a) * T x := by
    unfold w
    ring
  rw [he, ← two_smul K, inv_smul_smul₀ (two_ne_zero : (2 : K.{u}) ≠ 0)]

lemma T_jAct (p : SS.{u,v}) : ∀ x : UU.{u,v}, T (jAct p x) = coord p * T x := by
  induction p using SymmetricAlgebra.induction K H with
  | algebraMap r =>
    intro x
    rw [AlgHom.commutes, AlgEquiv.commutes]
    change T (r • x) = algebraMap K PP r * T x
    rw [map_smul, Algebra.smul_def]
  | ι a => intro x; rw [jAct_gen, T_jordan, coord_gen]
  | mul p q hp hq => intro x; simp only [map_mul, Module.End.mul_apply, hp, hq, mul_assoc]
  | add p q hp hq => intro x; simp only [map_add, LinearMap.add_apply, hp, hq, add_mul]

lemma T_jSym (p : SS.{u,v}) : T (jSym p) = coord p := by
  change T (jAct p 1) = _
  rw [T_jAct, T_one, mul_one]
noncomputable def e : UU.{u,v} ≃ₗ[K.{u}] SS.{u,v} :=
  (LinearEquiv.ofBijective jSym ⟨fun p q h => coord.injective (by rw [← T_jSym p, ← T_jSym q, h]), jSym_surj⟩).symm
lemma coord_e (x : UU.{u,v}) : coord (e x) = T x := by
  rw [← T_jSym]
  congr 1
  exact (LinearEquiv.symm_apply_apply e x)

section
variable {A : Type*} [Ring A]
noncomputable def sw {n : ℕ} (a : Fin n → A) : A := ∑ σ : Equiv.Perm (Fin n), (List.ofFn (fun i => a (σ i))).prod
lemma sw0 (a : Fin 0 → A) : sw a = 1 := by simp [sw, List.ofFn_zero]
def dropJ {n : ℕ} (j : Fin (n+1)) (i : Fin n) : Fin (n+1) := Equiv.swap 0 j i.succ
lemma swL (n : ℕ) (a : Fin (n + 1) → A) :
    sw a = ∑ j : Fin (n + 1), a j * sw (a ∘ dropJ j) := by
  classical
  rw [sw, ← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := n)).symm, Fintype.sum_prod_type]
  simp only [List.ofFn_succ, List.prod_cons, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, ← Finset.mul_sum, sw, Function.comp_apply, dropJ]
lemma swR (n : ℕ) (a : Fin (n + 1) → A) :
    sw a = ∑ j : Fin (n + 1), sw (a ∘ dropJ j) * a j := by
  classical
  have he (σ : Equiv.Perm (Fin (n + 1))) :
       (List.ofFn (fun i => a (σ (finRotate (n + 1) i)))).prod =
       (List.ofFn (fun i : Fin n => a (σ i.succ))).prod * a (σ 0) := by
    rw [List.ofFn_succ', List.prod_concat]
    simp only [show ∀ i : Fin n, finRotate (n + 1) i.castSucc = i.succ from
      fun i => finRotate_of_lt i.isLt, finRotate_last]
  conv_lhs => rw [sw, ← Equiv.sum_comp (Equiv.mulRight (finRotate (n + 1)))]
  change (∑ σ : Equiv.Perm (Fin (n+1)), (List.ofFn (fun i => a (σ (finRotate (n+1) i)))).prod) = _
  simp only [he]
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := n)).symm, Fintype.sum_prod_type]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    ← Finset.sum_mul, sw, Function.comp_apply, dropJ]
end

lemma e_pbw : IsPBW K.{u} H.{v} e := by
  classical
  intro n a
  change jSym (∏ i, J (a i)) = ((n.factorial : K)⁻¹) • sw (I ∘ a)
  induction n with
  | zero => simpa [sw0] using jSym_one
  | succ n ih =>
    have he (j : Fin (n + 1)) : jSym (∏ i, J (a i)) =
        ((2 : K)⁻¹ * (n.factorial : K)⁻¹) •
          ((I ∘ a) j * sw ((I ∘ a) ∘ dropJ j) + sw ((I ∘ a) ∘ dropJ j) * (I ∘ a) j) := by
      have hj : (∏ i, J (a i)) = J (a j) * ∏ i : Fin n, J (a (dropJ j i)) := by
        rw [← Equiv.prod_comp (Equiv.swap 0 j) (fun i => J (a i)), Fin.prod_univ_succ]
        simp only [Equiv.swap_apply_left, dropJ]
      have h := ih (a ∘ dropJ j)
      simp only [Function.comp_apply] at h
      rw [hj, jSym_mul, jordan_apply, h]
      simp only [Function.comp_apply, mul_smul_comm, smul_mul_assoc, ← smul_add, smul_smul]
      rfl
    have key := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n+1)))) rfl (fun j _ => he j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum,
      Finset.sum_add_distrib, ← swL, ← swR] at key
    rw [← two_smul K, smul_smul, ← Nat.cast_smul_eq_nsmul K] at key
    have hn : (↑(n + 1) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hf : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [Nat.factorial_succ, ← inv_smul_smul₀ hn (jSym (∏ i, J (a i))), key, smul_smul]
    push_cast
    congr 1
    have h2 : (2 : K.{u}) ≠ 0 := two_ne_zero
    have hnp : (n : K.{u}) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp

noncomputable def sDeriv : Derivation K.{u} SS.{u,v} SS.{u,v} where
  toLinearMap := coord.symm.toLinearEquiv.toLinearMap.comp ((pD 1).toLinearMap.comp coord.toLinearEquiv.toLinearMap)
  map_one_eq_zero' := by change coord.{u,v}.symm (pD 1 (coord 1)) = 0; simp
  leibniz' a b := by
    change coord.symm (pD 1 (coord (a * b))) = a * coord.symm (pD 1 (coord b)) + b * coord.symm (pD 1 (coord a))
    simp [Derivation.leibniz, smul_eq_mul]

noncomputable def test : Forms K.{u} H.{v} 1 →ₗ[K.{u}] PP.{u} :=
  coord.toLinearEquiv.toLinearMap.comp
    ((sDeriv.liftKaehlerDifferential.comp
      (exteriorPower.oneEquiv SS (KaehlerDifferential K SS)).toLinearMap).restrictScalars K)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
lemma test_apply (a : Fin 2 → UU.{u,v}) :
    test (hkrOnPure K H e (n := 1) a) = T (a 0) * pD 1 (T (a 1)) := by
  change coord (sDeriv.liftKaehlerDifferential
    ((exteriorPower.oneEquiv SS (KaehlerDifferential K SS))
      ((algebraMap K SS (((1 : ℕ).factorial : K.{u})⁻¹) * e (a 0)) •
        exteriorPower.ιMulti SS 1 (fun i : Fin 1 => KaehlerDifferential.D K SS (e (a i.succ)))))) = _
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul, map_smul,
    exteriorPower.oneEquiv_ιMulti, smul_eq_mul, map_mul]
  rw [Derivation.liftKaehlerDifferential_comp_D]
  change coord (e (a 0)) * coord (coord.symm (pD 1 (coord (e (a 1))))) = _
  rw [AlgEquiv.apply_symm_apply, coord_e, coord_e]

lemma repeated_zero (a b : UU.{u,v}) : hkrOnPure K H e (n := 2) ![a,b,b] = 0 := by
  unfold hkrOnPure
  have h := (exteriorPower.ιMulti SS 2).map_eq_zero_of_eq
    (v := fun i : Fin 2 => KaehlerDifferential.D K SS (e (![a,b,b] i.succ)))
    (i := 0) (j := 1) (by rfl) (by decide)
  rw [h, smul_zero]
  rfl

set_option maxHeartbeats 1000000 in
lemma b_eval
    (F : (n : ℕ) → Chains K.{u} H.{v} n →ₗ[K.{u}] Forms K.{u} H.{v} n)
    (hf : ∀ (n : ℕ) (a : Fin (n + 1) → UU.{u,v}), F n (pureChain K H a) = hkrOnPure K H e a)
    (a b : UU.{u,v}) :
    test (F 1 (hochschildBoundaryOnPure K H (n := 1) ![a,b,b])) =
      (T (a*b) + T (b*a)) * pD 1 (T b) - T a * pD 1 (T (b*b)) := by
  unfold hochschildBoundaryOnPure
  rw [Fin.sum_univ_two]
  simp only [map_add, map_smul, hf, test_apply]
  have h00 : ¬(0 : Fin 2) < 0 := by decide
  have h01 : (0 : Fin 2) < 1 := by decide
  have h10 : ¬(1 : Fin 2) < 0 := by decide
  have h11 : ¬(1 : Fin 2) < 1 := by decide
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [h00, h01, h10, h11, hne, if_false, if_true, Fin.cons_zero]
  change (1 : K.{u}) • (T (a*b) * pD 1 (T b)) +
    (-1 : K.{u}) • (T a * pD 1 (T (b*b))) + ((-1 : K.{u}) ^ 2) • (T (b*a) * pD 1 (T b)) = _
  simp only [one_smul, neg_one_smul, neg_sq, one_pow]
  ring

abbrev xg : H.{v} := ![1,0,0]
abbrev yg : H.{v} := ![0,1,0]
lemma wx (p : PP.{u}) : w 1 (space.{u,v} xg) p = X 0 * p + X 2 * pD 1 p := by
  change w 1 (fun i => lc.{u,v} (xg i)) p = _
  simp [w, ell, xg]
lemma wy (p : PP.{u}) : w 1 (space.{u,v} yg) p = X 1 * p - X 2 * pD 0 p := by
  change w 1 (fun i => lc.{u,v} (yg i)) p = _
  simp [w, ell, yg, sub_eq_add_neg, mul_neg]

set_option maxHeartbeats 1000000 in
lemma value :
    let a := I.{u,v} xg * I xg
    let b := I.{u,v} yg * I yg
    (T (a*b) + T (b*a)) * pD 1 (T b) - T a * pD 1 (T (b*b)) = 8 * X 1 * X 2 ^ 2 := by
  dsimp only
  have hx : T (I.{u,v} xg) = X 0 := by
    rw [← mul_one (I xg), T_left, T_one, wx]
    simp
  have hy : T (I.{u,v} yg) = X 1 := by
    rw [← mul_one (I yg), T_left, T_one, wy]
    simp
  simp only [mul_assoc, T_left, wx, wy, hx, hy]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [Derivation.leibniz, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h01,
    MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h20, MvPolynomial.pderiv_X_of_ne h21,
    smul_eq_mul, map_add, map_sub, mul_zero, mul_one, add_zero, sub_zero]
  ring
end OMA.Heis

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324782.main) := by
  intro h
  open OMA.Heis OMA.S_mo_324782 in
  obtain ⟨F, D, hf, _, hd, _⟩ := h K H e e_pbw
  let a := Heis.I Heis.xg * Heis.I Heis.xg
  let b := Heis.I Heis.yg * Heis.I Heis.yg
  have he := hd 1 ![a,b,b]
  rw [hf, Heis.repeated_zero, map_zero] at he
  have hx := congrArg (Heis.test) he.symm
  rw [map_zero, Heis.b_eval _ hf] at hx
  have hz := Heis.value
  dsimp only at hz
  rw [hz] at hx
  have hm := congrArg (MvPolynomial.eval (fun _ : Fin 3 => 1)) hx
  norm_num at hm