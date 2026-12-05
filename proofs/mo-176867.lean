import OMAStatements.S_mo_176867

open scoped TensorProduct
open OMA.S_mo_176867
namespace OMA176867

universe u
variable {R V W : Type u} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

noncomputable def endIso [Module.Free R V] [Module.Finite R V]
    [Module.Free R W] [Module.Finite R W] :
    (Module.End R V ⊗[R] Module.End R W) ≃ₐ[R] Module.End R (V ⊗[R] W) :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (homTensorHomEquiv R V W V W)
    (by
      intro a b c d
      simp only [homTensorHomEquiv_apply]
      exact TensorProduct.map_comp _ _ _ _)
    (by
      rw [homTensorHomEquiv_apply]
      exact TensorProduct.map_id)

@[simp] theorem endIso_tmul [Module.Free R V] [Module.Finite R V]
    [Module.Free R W] [Module.Finite R W] (a : Module.End R V) (b : Module.End R W) :
    endIso (a ⊗ₜ[R] b) = TensorProduct.map a b :=
  homTensorHomEquiv_apply ..

variable {E F : Type*} [Ring E] [Algebra R E] [Ring F] [Algebra R F]

def comm (x : E) : E →ₗ[R] E := (LinearMap.mul R E x) - (LinearMap.mul R E).flip x

@[simp] theorem comm_apply (x z : E) : comm (R := R) x z = x*z - z*x := rfl

lemma mem_cent (S : Set E) (z : E) : z ∈ Subalgebra.centralizer R S ↔ ∀ x ∈ S, comm (R := R) x z = 0 := by
  simp [Subalgebra.mem_centralizer_iff, sub_eq_zero]

lemma comm_left (x : E) : comm (R := R) (x ⊗ₜ[R] (1 : F)) = (comm (R := R) x).rTensor F := by
  apply TensorProduct.ext'
  intro a b
  simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.sub_tmul]

lemma comm_right (y : F) : comm (R := R) ((1 : E) ⊗ₜ[R] y) = (comm (R := R) y).lTensor E := by
  apply TensorProduct.ext'
  intro a b
  simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sub]

lemma comm_box [Module.Free R V] [Module.Finite R V]
    [Module.Free R W] [Module.Finite R W] (X : Set (Module.End R V))
    (Y : Set (Module.End R W)) (z : Module.End R V ⊗[R] Module.End R W) :
    endIso z ∈ Subalgebra.centralizer R (box X Y) ↔
      (∀ x ∈ X, (comm (R := R) x).rTensor (Module.End R W) z = 0) ∧
      (∀ y ∈ Y, (comm (R := R) y).lTensor (Module.End R V) z = 0) := by
  have h (t : Module.End R V ⊗[R] Module.End R W) :
      comm (R := R) (endIso t) (endIso z) = 0 ↔ comm (R := R) t z = 0 := by
    simp only [comm_apply, ← map_mul endIso, ← map_sub endIso, map_eq_zero_iff _ (AlgEquiv.injective endIso)]
  have hr (x : Module.End R V) : Module.End.rTensorAlgHom R V W x = endIso (x ⊗ₜ[R] 1) := by
    rw [endIso_tmul]
    rfl
  have hl (y : Module.End R W) : Module.End.lTensorAlgHom R W V y = endIso (1 ⊗ₜ[R] y) := by
    rw [endIso_tmul]
    rfl
  rw [mem_cent, box]
  constructor
  · intro hh
    exact ⟨fun x hx => by simpa only [hr, h, comm_left] using hh _ (Or.inl ⟨x,hx,rfl⟩),
      fun y hy => by simpa only [hl, h, comm_right] using hh _ (Or.inr ⟨y,hy,rfl⟩)⟩
  · rintro ⟨hx,hy⟩ _ (⟨x,hx',rfl⟩ | ⟨y,hy',rfl⟩)
    · simpa only [hr, h, comm_left] using hx x hx'
    · simpa only [hl, h, comm_right] using hy y hy'

def comms (S : Set E) : E →ₗ[R] (S → E) := LinearMap.pi fun x : S => comm (R := R) x.val

lemma exact_comms (S : Set E) :
    Function.Exact (Subalgebra.centralizer R S).val.toLinearMap (comms (R := R) S) := by
  intro z
  change comms S z = 0 ↔ ∃ a : Subalgebra.centralizer R S, a.val = z
  constructor
  · intro h
    refine ⟨⟨z, (mem_cent S z).2 ?_⟩, rfl⟩
    intro x hx
    exact congrFun h ⟨x,hx⟩
  · rintro ⟨a,rfl⟩
    funext x
    exact (mem_cent S a.val).1 a.property x x.property

lemma flat_ker [Module.Free R E] [Module.Finite R E]
    {G : Type*} [AddCommGroup G] [Module R G] [Module.Free R G] [Module.Finite R G]
    (h : ∀ m n (A : (Fin m → R) →ₗ[R] (Fin n → R)), Module.Flat R ↥(LinearMap.ker A))
    (A : E →ₗ[R] G) : Module.Flat R ↥(LinearMap.ker A) := by
  classical
  let b := Module.Free.chooseBasis R E
  let c := Module.Free.chooseBasis R G
  let e := b.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
  let f := c.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
  let A' := f.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap
  letI := h _ _ A'
  apply Module.Flat.of_linearEquiv (M := ↥(LinearMap.ker A'))
  exact (e.submoduleMap (LinearMap.ker A)).trans (LinearEquiv.ofEq _ _ (by
    ext x
    simp [A', LinearMap.mem_ker]))

lemma flat_cent [Module.Free R E] [Module.Finite R E] (S : Set E) (hS : S.Finite)
    (h : ∀ m n (A : (Fin m → R) →ₗ[R] (Fin n → R)), Module.Flat R ↥(LinearMap.ker A)) :
    Module.Flat R (Subalgebra.centralizer R S) := by
  classical
  letI := hS.fintype
  have he : (Subalgebra.centralizer R S).toSubmodule = LinearMap.ker (comms (R := R) S) := by
    ext z
    change z ∈ Subalgebra.centralizer R S ↔ comms S z = 0
    exact ⟨fun hz => (exact_comms S z).2 ⟨⟨z,hz⟩,rfl⟩,
      fun hz => by obtain ⟨a, ha⟩ := (exact_comms S z).1 hz; exact ha ▸ a.property⟩
  change Module.Flat R ↥(Subalgebra.centralizer R S).toSubmodule
  rw [he]
  exact flat_ker h _

variable {M : Type*} [AddCommGroup M] [Module R M]

lemma lcomp_zero (S : Set E) [Fintype S] (z : M ⊗[R] E)
    (h : ∀ x ∈ S, (comm (R := R) x).lTensor M z = 0) :
    (comms (R := R) S).lTensor M z = 0 := by
  classical
  apply (TensorProduct.piRight R R M (fun _ : S => E)).injective
  rw [map_zero]
  funext x
  have he : (LinearMap.proj x) ∘ₗ (TensorProduct.piRight R R M (fun _ : S => E)).toLinearMap ∘ₗ
      (comms (R := R) S).lTensor M = (comm (R := R) x.val).lTensor M := by
    apply TensorProduct.ext'
    intro a b
    simp [comms]
  exact (LinearMap.congr_fun he z).trans (h x x.property)

lemma rcomp_zero (S : Set E) [Fintype S] (z : E ⊗[R] M)
    (h : ∀ x ∈ S, (comm (R := R) x).rTensor M z = 0) :
    (comms (R := R) S).rTensor M z = 0 := by
  classical
  apply (TensorProduct.piLeft R M (fun _ : S => E)).injective
  rw [map_zero]
  funext x
  have he : (LinearMap.proj x) ∘ₗ (TensorProduct.piLeft R M (fun _ : S => E)).toLinearMap ∘ₗ
      (comms (R := R) S).rTensor M = (comm (R := R) x.val).rTensor M := by
    apply TensorProduct.ext'
    intro a b
    simp [comms, TensorProduct.piLeft]
  exact (LinearMap.congr_fun he z).trans (h x x.property)

lemma image_cent (S : Set E) (T : Set F)
    (q : Subalgebra.centralizer R S ⊗[R] Subalgebra.centralizer R T) :
    let z := TensorProduct.map (Subalgebra.centralizer R S).val.toLinearMap
      (Subalgebra.centralizer R T).val.toLinearMap q
    (∀ x ∈ S, (comm (R := R) x).rTensor F z = 0) ∧
      (∀ y ∈ T, (comm (R := R) y).lTensor E z = 0) := by
  dsimp only
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    constructor
    · intro x hx
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, Subalgebra.val_apply]
      rw [(mem_cent S a.val).1 a.property x hx, TensorProduct.zero_tmul]
    · intro y hy
      simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, Subalgebra.val_apply]
      rw [(mem_cent T b.val).1 b.property y hy, TensorProduct.tmul_zero]
  | add a b ha hb =>
    exact ⟨fun x hx => by simp [ha.1 x hx,hb.1 x hx], fun y hy => by simp [ha.2 y hy,hb.2 y hy]⟩

lemma preimage_cent [Module.Flat R F] (S : Set E) [Fintype S] (T : Set F) [Fintype T]
    [Module.Flat R (Subalgebra.centralizer R S)] (z : E ⊗[R] F)
    (hx : ∀ x ∈ S, (comm (R := R) x).rTensor F z = 0)
    (hy : ∀ y ∈ T, (comm (R := R) y).lTensor E z = 0) :
    ∃ q, TensorProduct.map (Subalgebra.centralizer R S).val.toLinearMap
      (Subalgebra.centralizer R T).val.toLinearMap q = z := by
  let i := (Subalgebra.centralizer R S).val.toLinearMap
  let j := (Subalgebra.centralizer R T).val.toLinearMap
  obtain ⟨w, hw⟩ := (Module.Flat.rTensor_exact F (exact_comms S) z).1 (rcomp_zero S z hx)
  change i.rTensor F w = z at hw
  have hy' (y : F) (hyt : y ∈ T) : (comm (R := R) y).lTensor (Subalgebra.centralizer R S) w = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := F) (f := i) Subtype.val_injective
    rw [map_zero]
    have he : (i.rTensor F) ∘ₗ (comm (R := R) y).lTensor (Subalgebra.centralizer R S) =
        ((comm (R := R) y).lTensor E) ∘ₗ i.rTensor F := by
      apply TensorProduct.ext'
      intro a b
      simp
    rw [← LinearMap.comp_apply, he, LinearMap.comp_apply, hw]
    exact hy y hyt
  obtain ⟨q,hq⟩ := (Module.Flat.lTensor_exact (Subalgebra.centralizer R S) (exact_comms T) w).1 (lcomp_zero T w hy')
  change j.lTensor (Subalgebra.centralizer R S) q = w at hq
  refine ⟨q, ?_⟩
  have he : TensorProduct.map i j = (i.rTensor F) ∘ₗ j.lTensor (Subalgebra.centralizer R S) := by
    apply TensorProduct.ext'
    intro a b
    simp
  rw [he, LinearMap.comp_apply, hq, hw]

lemma sufficient (h : ∀ m n (A : (Fin m → R) →ₗ[R] (Fin n → R)), Module.Flat R ↥(LinearMap.ker A)) :
    hasTensorCentralizerIso R := by
  classical
  intro V W _ _ _ _ _ _ _ _ X Y hX hY
  letI := hX.fintype
  letI := hY.fintype
  letI := flat_cent X hX h
  letI := flat_cent Y hY h
  let f := endIso.toAlgHom.comp (Algebra.TensorProduct.map (Subalgebra.centralizer R X).val (Subalgebra.centralizer R Y).val)
  let g := f.codRestrict (Subalgebra.centralizer R (box X Y)) (fun q => (comm_box X Y _).2 (image_cent X Y q))
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      apply TensorProduct.map_injective_of_flat_flat' (Subalgebra.centralizer R X).val.toLinearMap
        (Subalgebra.centralizer R Y).val.toLinearMap Subtype.val_injective Subtype.val_injective
      exact endIso.injective (congrArg Subtype.val hab)
    · intro a
      let z := endIso.symm a.val
      have hz : endIso z = a.val := endIso.apply_symm_apply _
      have hh := (comm_box X Y z).1 (show endIso z ∈ _ from hz.symm ▸ a.property)
      obtain ⟨q,hq⟩ := preimage_cent X Y z hh.1 hh.2
      exact ⟨q, Subtype.ext (show endIso _ = a.val from (congrArg endIso hq).trans hz)⟩
  refine ⟨AlgEquiv.ofBijective g hg, ?_⟩
  intro a b
  exact endIso_tmul a.val b.val

lemma preimage_of_iso [Module.Free R V] [Module.Finite R V]
    [Module.Free R W] [Module.Finite R W]
    (h : hasTensorCentralizerIso R) (X : Set (Module.End R V))
    (Y : Set (Module.End R W)) (hX : X.Finite) (hY : Y.Finite)
    (z : Module.End R V ⊗[R] Module.End R W)
    (hz : endIso z ∈ Subalgebra.centralizer R (box X Y)) :
    ∃ q, TensorProduct.map (Subalgebra.centralizer R X).val.toLinearMap
      (Subalgebra.centralizer R Y).val.toLinearMap q = z := by
  obtain ⟨e,he⟩ := h V W X Y hX hY
  let c : Subalgebra.centralizer R (box X Y) := ⟨endIso z, hz⟩
  obtain ⟨q,hq⟩ := e.surjective c
  let i := (Subalgebra.centralizer R X).val.toLinearMap
  let j := (Subalgebra.centralizer R Y).val.toLinearMap
  have he' : (Subalgebra.centralizer R (box X Y)).val.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap =
      endIso.toLinearEquiv.toLinearMap ∘ₗ TensorProduct.map i j := by
    apply TensorProduct.ext'
    intro a b
    exact (he a b).trans (endIso_tmul a.val b.val).symm
  refine ⟨q, endIso.injective ?_⟩
  exact (LinearMap.congr_fun he' q).symm.trans (congrArg Subtype.val hq)

variable {P Q P' Q' : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup P'] [Module R P'] [AddCommGroup Q'] [Module R Q']

abbrev Pad (R P Q : Type u) := R × (P × Q)

def step (A : P →ₗ[R] Q) : Module.End R (Pad R P Q) where
  toFun v := (0,0,A v.2.1)
  map_add' a b := by simp
  map_smul' r a := by simp

def entry : P →ₗ[R] Module.End R (Pad R P Q) where
  toFun p :=
    { toFun := fun v => (0, v.1 • p, 0)
      map_add' := by intro a b; simp [add_smul]
      map_smul' := by intro a b; simp [mul_smul] }
  map_add' := by intro a b; apply LinearMap.ext; intro v; simp [smul_add]
  map_smul' := by
    intro r a; apply LinearMap.ext; intro v
    simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_mk, smul_zero]
    rw [smul_comm v.1 r]

def slot : Module.End R (Pad R P Q) →ₗ[R] P where
  toFun f := (f (1,0,0)).2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tail : Q →ₗ[R] Module.End R (Pad R P Q) where
  toFun q :=
    { toFun := fun v => (0, 0, v.1 • q)
      map_add' := by intro a b; simp [add_smul]
      map_smul' := by intro a b; simp [mul_smul] }
  map_add' := by intro a b; apply LinearMap.ext; intro v; simp [smul_add]
  map_smul' := by
    intro r a; apply LinearMap.ext; intro v
    simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_mk, smul_zero]
    rw [smul_comm v.1 r]

lemma step_entry (A : P →ₗ[R] Q) : comm (R := R) (step A) ∘ₗ entry = tail ∘ₗ A := by
  apply LinearMap.ext; intro p
  apply LinearMap.ext; intro v
  simp [step, entry, tail, Module.End.mul_apply]

lemma slot_entry : (slot (R := R) (P := P) (Q := Q)) ∘ₗ entry = LinearMap.id := by
  ext p
  simp [slot, entry]

def cut (A : P →ₗ[R] Q) : Subalgebra.centralizer R {step A} →ₗ[R] ↥(LinearMap.ker A) :=
  (slot ∘ₗ (Subalgebra.centralizer R {step A}).val.toLinearMap).codRestrict _ (by
    intro f
    have h := (Subalgebra.mem_centralizer_iff R).1 f.property (step A) (Set.mem_singleton _)
    have hh := congrArg (fun g : Module.End R (Pad R P Q) => (g (1,0,0)).2.2) h
    change A (f.val (1,0,0)).2.1 = 0
    have hzero : step A (1,0,0) = 0 := by simp [step]
    change (step A (f.val (1,0,0))).2.2 = (f.val (step A (1,0,0))).2.2 at hh
    rw [hzero, map_zero] at hh
    exact hh)

lemma tensor_kers [Module.Free R P] [Module.Finite R P] [Module.Free R Q] [Module.Finite R Q]
    [Module.Free R P'] [Module.Finite R P'] [Module.Free R Q'] [Module.Finite R Q']
    (h : hasTensorCentralizerIso R)
    (A : P →ₗ[R] Q) (B : P' →ₗ[R] Q') (z : P ⊗[R] P')
    (ha : A.rTensor P' z = 0) (hb : B.lTensor P z = 0) :
    ∃ q, TensorProduct.map (LinearMap.ker A).subtype (LinearMap.ker B).subtype q = z := by
  let w := TensorProduct.map (entry (Q := Q)) (entry (Q := Q')) z
  have hleft : (comm (R := R) (step A)).rTensor (Module.End R (Pad R P' Q')) w = 0 := by
    change TensorProduct.map (comm (R := R) (step A)) LinearMap.id (TensorProduct.map entry entry z) = 0
    rw [TensorProduct.map_map, step_entry, LinearMap.id_comp]
    change TensorProduct.map A LinearMap.id z = 0 at ha
    simpa only [TensorProduct.map_map, LinearMap.comp_id, map_zero] using
      congrArg (TensorProduct.map (tail (P := P)) (entry (Q := Q'))) ha
  have hright : (comm (R := R) (step B)).lTensor (Module.End R (Pad R P Q)) w = 0 := by
    change TensorProduct.map LinearMap.id (comm (R := R) (step B)) (TensorProduct.map entry entry z) = 0
    rw [TensorProduct.map_map, step_entry, LinearMap.id_comp]
    change TensorProduct.map LinearMap.id B z = 0 at hb
    simpa only [TensorProduct.map_map, LinearMap.comp_id, map_zero] using
      congrArg (TensorProduct.map (entry (Q := Q)) (tail (P := P'))) hb
  have hc : endIso w ∈ Subalgebra.centralizer R (box {step A} {step B}) := by
    apply (comm_box _ _ w).2
    exact ⟨by simpa only [Set.mem_singleton_iff, forall_eq] using hleft,
      by simpa only [Set.mem_singleton_iff, forall_eq] using hright⟩
  obtain ⟨q,hq⟩ := preimage_of_iso h {step A} {step B} (Set.finite_singleton _) (Set.finite_singleton _) w hc
  refine ⟨TensorProduct.map (cut A) (cut B) q, ?_⟩
  rw [TensorProduct.map_map]
  change TensorProduct.map (slot ∘ₗ (Subalgebra.centralizer R {step A}).val.toLinearMap)
    (slot ∘ₗ (Subalgebra.centralizer R {step B}).val.toLinearMap) q = z
  rw [← TensorProduct.map_map, hq]
  dsimp only [w]
  rw [TensorProduct.map_map, slot_entry, slot_entry, TensorProduct.map_id, LinearMap.id_apply]

lemma necessary (h : hasTensorCentralizerIso R) (m n : ℕ) (B : (Fin m → R) →ₗ[R] (Fin n → R)) :
    Module.Flat R ↥(LinearMap.ker B) := by
  apply Module.Flat.iff_rTensor_injective.2
  intro I hI
  letI : Module.Finite R I := Module.Finite.of_fg hI
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R I
  let A := I.subtype ∘ₗ f
  let K := LinearMap.ker B
  apply LinearMap.ker_eq_bot.1
  apply LinearMap.ker_eq_bot'.2
  intro v hv
  obtain ⟨w, hw⟩ := LinearMap.rTensor_surjective K hf v
  let z := K.subtype.lTensor (Fin k → R) w
  have ha : A.rTensor (Fin m → R) z = 0 := by
    change TensorProduct.map A LinearMap.id (TensorProduct.map LinearMap.id K.subtype w) = 0
    rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
    change TensorProduct.map (I.subtype ∘ₗ f) K.subtype w = 0
    calc
      _ = TensorProduct.map I.subtype K.subtype (f.rTensor K w) := by
        change _ = TensorProduct.map I.subtype K.subtype (TensorProduct.map f LinearMap.id w)
        rw [TensorProduct.map_map, LinearMap.comp_id]
      _ = K.subtype.lTensor R (I.subtype.rTensor K v) := by
        rw [hw]
        change _ = TensorProduct.map LinearMap.id K.subtype (TensorProduct.map I.subtype LinearMap.id v)
        rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
      _ = 0 := by rw [hv, map_zero]
  have hb : B.lTensor (Fin k → R) z = 0 := by
    change TensorProduct.map LinearMap.id B (TensorProduct.map LinearMap.id K.subtype w) = 0
    rw [TensorProduct.map_map, LinearMap.id_comp]
    have he : B ∘ₗ K.subtype = 0 := by
      ext x i
      exact congrFun (LinearMap.mem_ker.1 x.property) i
    rw [he, TensorProduct.map_zero_right, LinearMap.zero_apply]
  obtain ⟨q,hq⟩ := tensor_kers h A B z ha hb
  have hw' : TensorProduct.map (LinearMap.ker A).subtype LinearMap.id q = w := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := Fin k → R) (f := K.subtype) Subtype.val_injective
    change TensorProduct.map LinearMap.id K.subtype (TensorProduct.map (LinearMap.ker A).subtype LinearMap.id q) = z
    rw [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id, hq]
  rw [← hw, ← hw']
  change TensorProduct.map f LinearMap.id (TensorProduct.map (LinearMap.ker A).subtype LinearMap.id q) = 0
  rw [TensorProduct.map_map]
  have he : f ∘ₗ (LinearMap.ker A).subtype = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.val_injective
    exact LinearMap.mem_ker.1 x.property
  rw [he, TensorProduct.map_zero_left, LinearMap.zero_apply]

end OMA176867

theorem OMA.solution : type_of% @OMA.S_mo_176867.main := by
  intro R _
  exact ⟨OMA176867.necessary, OMA176867.sufficient⟩
