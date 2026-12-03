import OMAStatements.S_mo_237252

namespace OMA.Mo237252

open Matrix OMA.S_mo_237252

abbrev Coeff := ℚ × ZMod 2 × ZMod 3

def reflection (i : ZMod 3) : Equiv.Perm (ZMod 3) where
  toFun x := -x - i
  invFun x := -x - i
  left_inv := by intro x; dsimp; abel
  right_inv := by intro x; dsimp; abel

def trianglePerm : DihedralGroup 3 → Equiv.Perm (ZMod 3)
  | .r i => Equiv.addRight i
  | .sr i => reflection i

def triangleAction : DihedralGroup 3 →* Equiv.Perm (ZMod 3) where
  toFun := trianglePerm
  map_one' := by
    ext x
    change x + 0 = x
    simp
  map_mul' := by
    rintro (i | i) (j | j) <;> ext x
    · change x + (i + j) = x + j + i
      abel
    · change -x - (j - i) = -x - j + i
      abel
    · change -x - (i + j) = -(x + j) - i
      abel
    · change x + (j - i) = -(-x - j) - i
      abel

lemma triangleAction_injective : Function.Injective triangleAction := by
  change Function.Injective trianglePerm
  exact fun {a b} => by
    revert a b
    decide +kernel

def fixPoint {α : Type} : Equiv.Perm α →* Equiv.Perm (Option α) where
  toFun := Equiv.optionCongr
  map_one' := by ext (_ | x) <;> rfl
  map_mul' _ _ := by ext (_ | x) <;> rfl

lemma permMatrixHom_injective {α : Type} [Fintype α] [DecidableEq α] :
    Function.Injective (Matrix.permMatrixHom (n := α) (R := Coeff)) := by
  intro a b h
  apply inv_injective
  ext i
  have hi := congrArg (fun M : Matrix α α Coeff => M i (a⁻¹ i)) h
  change (a⁻¹).permMatrix Coeff i (a⁻¹ i) = (b⁻¹).permMatrix Coeff i (a⁻¹ i) at hi
  have hb : b.symm i = a.symm i := by simpa [PEquiv.toMatrix_apply] using hi
  exact hb.symm

lemma exists_ambient : ∃ f : DihedralGroup 3 →* GL (Fin 4) Coeff, Function.Injective f := by
  let e : Option (ZMod 3) ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [ZMod.card])
  let f := (Matrix.permMatrixHom (n := Fin 4) (R := Coeff)).comp
    (e.permCongrHom.toMonoidHom.comp (fixPoint.comp triangleAction))
  have hf : Function.Injective f :=
    permMatrixHom_injective.comp
      (e.permCongrHom.injective.comp (Equiv.optionCongr_injective.comp triangleAction_injective))
  exact ⟨f.toHomUnits, fun _ _ h => hf (congrArg Units.val h)⟩

def parity : DihedralGroup 3 →* Multiplicative (ZMod 2) where
  toFun
    | .r _ => Multiplicative.ofAdd 0
    | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j) <;> try rfl
    change (0 : ZMod 2) = 1 + 1
    decide +kernel

lemma rotation_of_mem_ker {g : DihedralGroup 3} (hg : g ∈ parity.ker) :
    ∃ i, g = DihedralGroup.r i := by
  cases g with
  | r i => exact ⟨i, rfl⟩
  | sr i =>
    change Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 0 at hg
    exact ((by decide +kernel : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd 0) hg).elim

def rotationIndex : DihedralGroup 3 → ZMod 3
  | .r i | .sr i => i

def kerToRotations : parity.ker →* Multiplicative (ZMod 3) where
  toFun g := Multiplicative.ofAdd (rotationIndex g.val)
  map_one' := rfl
  map_mul' := by
    intro a b
    obtain ⟨i, hi⟩ := rotation_of_mem_ker a.property
    obtain ⟨j, hj⟩ := rotation_of_mem_ker b.property
    change Multiplicative.ofAdd (rotationIndex (a.val * b.val)) =
      Multiplicative.ofAdd (rotationIndex a.val + rotationIndex b.val)
    rw [hi, hj]
    rfl

lemma kerToRotations_injective : Function.Injective kerToRotations := by
  intro a b h
  obtain ⟨i, hi⟩ := rotation_of_mem_ker a.property
  obtain ⟨j, hj⟩ := rotation_of_mem_ker b.property
  apply Subtype.ext
  change Multiplicative.ofAdd (rotationIndex a.val) =
    Multiplicative.ofAdd (rotationIndex b.val) at h
  rw [hi, hj] at h ⊢
  exact congrArg DihedralGroup.r (Multiplicative.ofAdd.injective h)

def embedTwo : ZMod 2 →+ Coeff where
  toFun c := (0, c, 0)
  map_zero' := rfl
  map_add' x y := by simp

def embedThree : ZMod 3 →+ Coeff where
  toFun c := (0, 0, c)
  map_zero' := rfl
  map_add' x y := by simp

lemma unip_of_additive_embedding {A : Type} [AddGroup A] (e : A →+ Coeff)
    (he : Function.Injective e) : IsUnip Coeff (Multiplicative A) := by
  let f : Multiplicative A →* Matrix (Fin 4) (Fin 4) Coeff :=
    { toFun := fun a => Matrix.transvection 0 1 (e a.toAdd)
      map_one' := by
        change Matrix.transvection 0 1 (e 0) = 1
        simp
      map_mul' := by
        intro x y
        change Matrix.transvection 0 1 (e (x.toAdd + y.toAdd)) =
          Matrix.transvection 0 1 (e x.toAdd) * Matrix.transvection 0 1 (e y.toAdd)
        rw [map_add]
        exact (Matrix.transvection_mul_transvection_same (i := (0 : Fin 4)) (j := 1)
          (by decide) (e x.toAdd) (e y.toAdd)).symm }
  refine ⟨4, f.toHomUnits, ?_, ?_⟩
  · intro x y hxy
    have hentry := congrArg (fun M : GL (Fin 4) Coeff => (M : Matrix (Fin 4) (Fin 4) Coeff)
      (0 : Fin 4) 1) hxy
    change Matrix.transvection 0 1 (e x.toAdd) (0 : Fin 4) 1 =
      Matrix.transvection 0 1 (e y.toAdd) (0 : Fin 4) 1 at hentry
    apply Multiplicative.toAdd.injective
    apply he
    simpa [Matrix.transvection, Matrix.one_apply] using hentry
  · intro x i j hij
    change Matrix.transvection 0 1 (e x.toAdd) i j = _
    rw [Matrix.transvection, Matrix.add_apply, Matrix.single_apply_of_ne]
    · simp [Matrix.one_apply]
    · rintro ⟨rfl, rfl⟩
      exact (by decide : ¬ ((1 : Fin 4) ≤ 0)) hij

lemma unip_of_injective_hom {R A B : Type} [CommRing R] [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (hB : IsUnip R B) : IsUnip R A := by
  obtain ⟨n, g, hg, hu⟩ := hB
  exact ⟨n, g.comp f, hg.comp hf, fun a => hu (f a)⟩

def StrictUpper {R : Type} [Zero R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ i j, j ≤ i → A i j = 0

lemma StrictUpper.mul {R : Type} [CommRing R] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) R} (hA : StrictUpper A) (hB : StrictUpper B) :
    StrictUpper (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k ≤ i
  · rw [hA i k hk, zero_mul]
  · rw [hB k j (hij.trans (le_of_lt (lt_of_not_ge hk))), mul_zero]

lemma strictUpper_sub_one {R : Type} [CommRing R] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) R} (hA : IsUpperUnitriangular A) :
    StrictUpper (A - 1) := by
  intro i j hij
  simp [Matrix.sub_apply, Matrix.one_apply, hA i j hij]

lemma eq_one_of_unitriangular_relation {R : Type} [CommRing R] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) R}
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B)
    (h : A * B = B ^ 2 * A) : B = 1 := by
  let U := A - 1
  let V := B - 1
  let W := U + U + V + V * U
  have hu : StrictUpper U := strictUpper_sub_one hA
  have hv : StrictUpper V := strictUpper_sub_one hB
  have hw : StrictUpper W := by
    intro i j hij
    simp [W, Matrix.add_apply, hu i j hij, hv i j hij, (hv.mul hu) i j hij]
  have hrel : V = U * V - V * W := by
    calc
      V = U * V - V * W + (B ^ 2 * A - A * B) := by
        dsimp only [U, V, W]
        noncomm_ring
      _ = U * V - V * W := by rw [h, sub_self, add_zero]
  -- Each entry on the right only uses entries of V closer to the diagonal.
  have hz (d : ℕ) : ∀ i j : Fin m, j.val - i.val = d → V i j = 0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j hd
      by_cases hij : j ≤ i
      · exact hv i j hij
      have huv : (U * V) i j = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k ≤ i
        · rw [hu i k hk, zero_mul]
        · rw [ih (j.val - k.val) (by omega) k j rfl, mul_zero]
      have hvw : (V * W) i j = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : j ≤ k
        · rw [hw k j hk, mul_zero]
        · rw [ih (k.val - i.val) (by omega) i k rfl, zero_mul]
      rw [hrel, Matrix.sub_apply, huv, hvw, sub_zero]
  apply sub_eq_zero.mp
  exact Matrix.ext fun i j => hz (j.val - i.val) i j rfl

lemma not_unip_dihedral {R : Type} [CommRing R] : ¬ IsUnip R (DihedralGroup 3) := by
  rintro ⟨m, f, hf, htri⟩
  let s : DihedralGroup 3 := DihedralGroup.sr 0
  let r : DihedralGroup 3 := DihedralGroup.r 1
  have hsr : s * r = r ^ 2 * s := by decide +kernel
  have hmatrix :
      (f s : Matrix (Fin m) (Fin m) R) * (f r : Matrix (Fin m) (Fin m) R) =
        (f r : Matrix (Fin m) (Fin m) R) ^ 2 * (f s : Matrix (Fin m) (Fin m) R) := by
    simpa only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val] using
      congrArg (fun g => (f g : Matrix (Fin m) (Fin m) R)) hsr
  have hr : f r = 1 := Units.ext (eq_one_of_unitriangular_relation (htri s) (htri r) hmatrix)
  have hr' : r = 1 := hf (hr.trans f.map_one.symm)
  exact (by decide +kernel : r ≠ 1) hr'

end OMA.Mo237252

open OMA.Mo237252 OMA.S_mo_237252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237252.main) := by
  intro h
  obtain ⟨f, hf⟩ := exists_ambient
  let G := f.range
  let e : DihedralGroup 3 ≃* G := MonoidHom.ofInjective hf
  let p : G →* Multiplicative (ZMod 2) := parity.comp e.symm.toMonoidHom
  let N := p.ker
  let : N.Normal := inferInstanceAs p.ker.Normal
  have hN : IsUnip Coeff N := by
    let j : N →* parity.ker :=
      (e.symm.toMonoidHom.comp N.subtype).codRestrict parity.ker (fun x => x.property)
    have hj : Function.Injective j := by
      intro x y hxy
      exact Subtype.ext (e.symm.injective (congrArg Subtype.val hxy))
    apply unip_of_injective_hom (kerToRotations.comp j) (kerToRotations_injective.comp hj)
    exact unip_of_additive_embedding embedThree (fun _ _ hxy => congrArg (fun z : Coeff => z.2.2) hxy)
  have hQ : IsUnip Coeff (G ⧸ N) := by
    let q := QuotientGroup.lift N p le_rfl
    have hq : Function.Injective q := (QuotientGroup.injective_lift_iff N p le_rfl).2 rfl
    apply unip_of_injective_hom q hq
    exact unip_of_additive_embedding embedTwo (fun _ _ hxy => congrArg (fun z : Coeff => z.2.1) hxy)
  exact not_unip_dihedral (unip_of_injective_hom e.toMonoidHom e.injective
    (h Coeff 4 le_rfl G N hN hQ))
