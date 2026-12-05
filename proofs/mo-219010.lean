import OMAStatements.S_mo_219010

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise
namespace OMA.Aux219010
open Matrix.SpecialLinearGroup hiding transvection
open OMA.S_mo_219010
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev R := ZMod 3
abbrev S := SpecialLinearGroup (Fin 5) R
abbrev G (C : Type*) := S × C
abbrev M := Matrix (Fin 5) (Fin 5) R
abbrev tv {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (h : i ≠ j) (a : R) := Matrix.SpecialLinearGroup.transvection h a

lemma trans_mul_rel {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (a : R) :
    tv hik a * tv hkj 1 = tv hij a * (tv hkj 1 * tv hik a) := by
  apply Subtype.ext
  simp [coe_mul, transvection_coe, add_mul, mul_add, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, Ne.symm hij, Ne.symm hkj]
  abel

lemma diag_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    (tv hij 1 * tv hij.symm 1) * (tv hij 1 * tv hij.symm 1) = diag2n hij (-1 : R) (by decide) := by
  apply Subtype.ext
  simp [coe_mul, transvection_coe, add_mul, mul_add, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, hij, Ne.symm hij, diag2n_coe]
  ext k l
  by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hli : l = i <;>
    by_cases hlj : l = j <;> by_cases hkl : k = l
  all_goals subst_vars
  all_goals simp_all [eq_comm]
  all_goals decide

lemma gen {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (N : Subgroup (SpecialLinearGroup ι R)) (ht : ∀ (i j : ι) (h : i ≠ j) (a : R), tv h a ∈ N) : N = ⊤ := by
  refine le_antisymm le_top (fun A _ => diagonal_transvection_induction' (· ∈ N) A ?_ ht (fun _ _ => mul_mem))
  intro i j hij c hc
  have hor : ∀ z : R, z = 0 ∨ z = 1 ∨ z = -1 := by decide
  rcases hor c with rfl | rfl | rfl
  · contradiction
  · convert N.one_mem using 1
    apply Subtype.ext
    simp [diag2n_coe, Matrix.diagonal_one]
  · rw [← diag_neg hij]
    exact mul_mem (mul_mem (ht i j hij 1) (ht j i hij.symm 1)) (mul_mem (ht i j hij 1) (ht j i hij.symm 1))

lemma perf {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : 2 < Fintype.card ι) :
    Group.IsPerfect (SpecialLinearGroup ι R) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨gen _ (fun i j hij a => ?_)⟩
  have hk : ∃ k, k ≠ i ∧ k ≠ j := by
    by_contra! h
    have hh : (Finset.univ : Finset ι) ⊆ {i,j} := by
      intro b hb
      simpa using (Classical.em (b = i)).imp id (h b)
    have hc := Finset.card_le_card hh
    simp [hij] at hc
    omega
  obtain ⟨k, hki, hkj⟩ := hk
  have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top (tv hki.symm a)) (Subgroup.mem_top (tv hkj 1))
  rw [commutatorElement_def, trans_mul_rel hij hki.symm hkj] at h
  simpa [commutator, mul_assoc] using h

lemma simple {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : 2 < Fintype.card ι) :
    IsSimpleGroup (ProjectiveSpecialLinearGroup ι R) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have := perf hι
  let f : SpecialLinearGroup ι R →* ProjectiveSpecialLinearGroup ι R := QuotientGroup.mk' _
  have hS : (⨆ p : ℙ R (ι → R), lineStab p.submodule) = ⊤ := by
    apply gen
    intro i j hij a
    let p : ℙ R (ι → R) := Projectivization.mk R (Pi.single i 1) (Pi.single_ne_zero_iff.2 one_ne_zero)
    exact (le_iSup (fun q : ℙ R (ι → R) => lineStab q.submodule) p) (by
      simpa [p] using SL2Gen.transvection_mem_lineStab hij a)
  let hI : MulAction.IwasawaStructure (ProjectiveSpecialLinearGroup ι R) (ℙ R (ι → R)) :=
    { T := PSL.iwasawaT
      is_comm := fun p => by
        have hSL : IsMulCommutative (lineStab (F := R) (ι := ι) p.submodule) := by
          rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
          exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
        exact Subgroup.map_isMulCommutative _ _
      is_conj := fun g p => by
        obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g
        simp only [PSL.iwasawaT, ← PSL.iwasawaT_map_conj, ← lineStab_smul]
        rw [← PSL.smul_submodule]
        rfl
      is_generator := by
        change (⨆ p : ℙ R (ι → R), (lineStab p.submodule).map f) = ⊤
        rw [← Subgroup.map_iSup, hS]
        apply top_unique
        intro q _
        obtain ⟨g,rfl⟩ := (show Function.Surjective f from QuotientGroup.mk'_surjective _) q
        exact ⟨g, Subgroup.mem_top _, rfl⟩ }
  exact hI.isSimpleGroup Group.IsPerfect.commutator_eq_top inferInstance

lemma comp_of {T U : Type*} [Group T] [Group U] [Group.IsPerfect U]
    [IsSimpleGroup (U ⧸ Subgroup.center U)] {B H : Subgroup T}
    (hle : B ≤ H) (hn : (B.subgroupOf H).Normal) (e : B ≃* U) : IsComponent B H := by
  have hmap : (Subgroup.center B).map e.toMonoidHom = Subgroup.center U := by
    ext u
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [Subgroup.mem_center_iff] at hv ⊢
      intro z
      obtain ⟨w,rfl⟩ := e.surjective z
      simpa only [map_mul, MulEquiv.coe_toMonoidHom] using congrArg e (hv w)
    · intro hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      rw [Subgroup.mem_center_iff] at hu ⊢
      intro w
      apply e.injective
      simpa only [map_mul, MulEquiv.apply_symm_apply] using hu (e w)
  refine ⟨hle, hn.isSubnormal, Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective, ?_⟩
  exact (QuotientGroup.congr _ _ e hmap).isSimpleGroup

lemma layer_self {T : Type*} [Group T] {B : Subgroup T} (h : IsComponent B B) : layer B = B := by
  exact le_antisymm (sSup_le fun _ hk => hk.1) (le_sSup (show B ∈ {K : Subgroup T | IsComponent K B} from h))

def slReindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) : SpecialLinearGroup α R ≃* SpecialLinearGroup β R where
  toFun A := ⟨A.val.submatrix e e, (Matrix.det_submatrix_equiv_self e A.val).trans A.property⟩
  invFun A := ⟨A.val.submatrix e.symm e.symm, (Matrix.det_submatrix_equiv_self e.symm A.val).trans A.property⟩
  left_inv A := Matrix.SpecialLinearGroup.ext _ _ fun i j => by simp [Matrix.submatrix_apply]
  right_inv A := Matrix.SpecialLinearGroup.ext _ _ fun i j => by simp [Matrix.submatrix_apply]
  map_mul' A B := Subtype.ext (Matrix.submatrix_mul_equiv A.val B.val e e e).symm

def slField {F : Type*} [CommRing F] (e : R ≃+* F) (n : ℕ) : SL(n,R) ≃* SL(n,F) where
  toFun := Matrix.SpecialLinearGroup.map e.toRingHom
  invFun := Matrix.SpecialLinearGroup.map e.symm.toRingHom
  left_inv A := Matrix.SpecialLinearGroup.ext _ _ fun i j => e.symm_apply_apply (A.val i j)
  right_inv A := Matrix.SpecialLinearGroup.ext _ _ fun i j => e.apply_symm_apply (A.val i j)
  map_mul' := map_mul (Matrix.SpecialLinearGroup.map e.toRingHom)

section
variable {C : Type*} [Group C]
variable (p : Fin 5 → Prop) [DecidablePred p]

def blockSum : SpecialLinearGroup {i // p i} R →* SpecialLinearGroup ({i // p i} ⊕ {i // ¬p i}) R where
  toFun A := ⟨Matrix.fromBlocks A.val 0 0 1, by
    rw [Matrix.det_fromBlocks_zero₂₁, A.property, Matrix.det_one, mul_one]⟩
  map_one' := by apply Subtype.ext; exact Matrix.fromBlocks_one
  map_mul' A B := by
    apply Subtype.ext
    change _ = Matrix.fromBlocks A.val 0 0 1 * Matrix.fromBlocks B.val 0 0 1
    rw [Matrix.fromBlocks_multiply]
    simp

noncomputable def blockMap : SpecialLinearGroup {i // p i} R →* G C :=
  (MonoidHom.inl S C).comp ((slReindex (Equiv.sumCompl p).symm).toMonoidHom.comp (blockSum p))

noncomputable def Bl : Subgroup (G C) := (blockMap p).range

lemma blockMap_entry (A : SpecialLinearGroup {i // p i} R) (i j : Fin 5) :
    (blockMap (C := C) p A).1.val i j =
      if hi : p i then if hj : p j then A.val ⟨i,hi⟩ ⟨j,hj⟩ else 0
      else if p j then 0 else (1 : M) i j := by
  change (Matrix.fromBlocks A.val 0 0 (1 : Matrix {i // ¬p i} {i // ¬p i} R))
    ((Equiv.sumCompl p).symm i) ((Equiv.sumCompl p).symm j) = _
  have hin (k) (hk : p k) : (Equiv.sumCompl p).symm k = Sum.inl ⟨k,hk⟩ :=
    (Equiv.symm_apply_eq _).2 rfl
  have hout (k) (hk : ¬p k) : (Equiv.sumCompl p).symm k = Sum.inr ⟨k,hk⟩ :=
    (Equiv.symm_apply_eq _).2 rfl
  by_cases hi : p i <;> by_cases hj : p j
  all_goals simp [hi, hj, hin, hout, Matrix.one_apply, Subtype.ext_iff]

lemma blockMap_inj : Function.Injective (blockMap (C := C) p) := by
  intro A B h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hh := congrArg (fun g : G C => g.1.val i.val j.val) h
  simpa [blockMap_entry, i.property, j.property] using hh

noncomputable def blEquiv : SpecialLinearGroup {i // p i} R ≃* Bl (C := C) p :=
  MulEquiv.ofBijective (blockMap p).rangeRestrict ⟨fun _ _ h => blockMap_inj p (congrArg Subtype.val h),
    fun ⟨_,a,ha⟩ => ⟨a, Subtype.ext ha⟩⟩

lemma mem_bl (g : G C) : g ∈ Bl p ↔ g.2 = 1 ∧
    ∀ i j, (¬p i ∨ ¬p j) → g.1.val i j = (1 : M) i j := by
  constructor
  · rintro ⟨A,rfl⟩
    refine ⟨rfl, fun i j h => ?_⟩
    rw [blockMap_entry]
    by_cases hi : p i <;> by_cases hj : p j
    · tauto
    · have : i ≠ j := by aesop
      simp [hi,hj,this]
    · have : i ≠ j := by aesop
      simp [hi,hj,this]
    · simp [hi,hj]
  · rintro ⟨hg, hs⟩
    have hz : (g.1.val.toSquareBlockProp (fun i => ¬p i)) = 1 := by
      ext i j
      change g.1.val i.val j.val = _
      simpa [Matrix.one_apply, Subtype.ext_iff] using hs i j (Or.inl i.property)
    have hd := Matrix.twoBlockTriangular_det g.1.val p (fun i hi j hj => by
      rw [hs i j (Or.inl hi), Matrix.one_apply_ne (by aesop)])
    rw [hz, Matrix.det_one, mul_one, g.1.property] at hd
    let A : SpecialLinearGroup {i // p i} R := ⟨g.1.val.toSquareBlockProp p, hd.symm⟩
    refine ⟨A, Prod.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_) hg.symm⟩
    rw [blockMap_entry]
    by_cases hi : p i <;> by_cases hj : p j
    · simp [hi,hj,A]; rfl
    · rw [hs i j (Or.inr hj), Matrix.one_apply_ne (by aesop)]
      simp [hi,hj]
    · rw [hs i j (Or.inl hi), Matrix.one_apply_ne (by aesop)]
      simp [hi,hj]
    · simp [hi,hj,hs i j (Or.inl hi)]

lemma mem_tv {i j : Fin 5} (h : i ≠ j) (hi : p i) (hj : p j) :
    ((tv h 1, 1) : G C) ∈ Bl p := by
  refine (mem_bl p _).2 ⟨rfl, fun k l hkl => ?_⟩
  change (tv h 1).val k l = _
  rw [transvection_coe, Matrix.add_apply]
  have hs : (Matrix.single i j (1 : R)) k l = 0 := by
    rw [Matrix.single_apply]
    split_ifs with he
    · obtain ⟨rfl,rfl⟩ := he
      tauto
    · rfl
  rw [hs, add_zero]

noncomputable def blFin (n : ℕ) (hn : Fintype.card {i // p i} = n) : Bl (C := C) p ≃* SL(n,R) :=
  (blEquiv p).symm.trans (slReindex (Fintype.equivOfCardEq (by simpa using hn.symm)))

lemma bl_comp {H : Subgroup (G C)} (hc : 2 < Fintype.card {i // p i})
    (hle : Bl p ≤ H) (hn : ((Bl p).subgroupOf H).Normal) : IsComponent (Bl p) H := by
  have := perf hc
  have := simple hc
  exact comp_of hle hn (blEquiv p).symm
end

section
variable {C : Type*} [Group C]

def Sep (p : Fin 5 → Prop) (A : M) : Prop :=
  ∀ i j, ((p i ∧ ¬p j) ∨ (¬p i ∧ p j)) → A i j = 0

lemma diagcomm {u g : G C} {d : Fin 5 → R} (hd : u.1.val = Matrix.diagonal d) (hu : u.2 = 1) :
    g ∈ Subgroup.centralizer ({u} : Set (G C)) ↔ ∀ i j, g.1.val i j * d j = d i * g.1.val i j := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h i j
    have he := congrArg (fun a : G C => a.1.val i j) h
    change (g.1.val * u.1.val) i j = (u.1.val * g.1.val) i j at he
    simpa [hd] using he
  · intro h
    refine Prod.ext ?_ (by simp [hu])
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (g.1.val * u.1.val) i j = (u.1.val * g.1.val) i j
    simpa [hd] using h i j

lemma bl_normal (p : Fin 5 → Prop) [DecidablePred p] {u : G C} {d : Fin 5 → R}
    (hd : u.1.val = Matrix.diagonal d) (hu : u.2 = 1)
    (he : ∀ i j, p i → p j → d i = d j) (hn : ∀ i j, p i → ¬p j → d i ≠ d j) :
    Bl p ≤ Subgroup.centralizer ({u} : Set (G C)) ∧
      ((Bl p).subgroupOf (Subgroup.centralizer ({u} : Set (G C)))).Normal := by
  have sep : ∀ g ∈ Subgroup.centralizer ({u} : Set (G C)), Sep p g.1.val := by
    intro g hg i j hij
    have heq := (diagcomm hd hu).mp hg i j
    have hne : d i ≠ d j := hij.elim (fun h => hn i j h.1 h.2) (fun h => (hn j i h.2 h.1).symm)
    by_contra hz
    apply hne
    apply mul_right_cancel₀ hz
    exact heq.symm.trans (mul_comm _ _)
  constructor
  · intro g hg
    apply (diagcomm hd hu).mpr
    intro i j
    by_cases hi : p i <;> by_cases hj : p j
    · rw [he i j hi hj, mul_comm]
    all_goals
      have hw := ((mem_bl p g).mp hg).2 i j (by tauto)
      rw [hw, Matrix.one_apply]
      split_ifs with h
      · subst j; simp
      · simp
  · constructor
    intro b hb a
    change ((a : G C) * (b : G C) * (a : G C)⁻¹) ∈ Bl p
    have hb' := (mem_bl p b.val).mp (show b.val ∈ Bl p from hb)
    refine (mem_bl p _).mpr ⟨by change a.val.2 * b.val.2 * a.val.2⁻¹ = 1; simp [hb'.1], ?_⟩
    let D : M := b.val.1.val - 1
    let A : M := a.val.1.val
    let E : M := (a.val⁻¹).1.val
    have hD : ∀ i j, ¬p i ∨ ¬p j → D i j = 0 := by
      intro i j h
      change b.val.1.val i j - (1 : M) i j = 0
      rw [hb'.2 i j h, sub_self]
    have hA : Sep p A := sep a.val a.property
    have hE : Sep p E := sep (a.val⁻¹) (inv_mem a.property)
    have hae : A * E = 1 := by
      change (a.val.1 * a.val.1⁻¹).val = 1
      rw [mul_inv_cancel]; rfl
    have heq : A * b.val.1.val * E = 1 + (A * D) * E := by
      dsimp [D]
      rw [mul_sub, sub_mul, mul_one, hae]
      abel
    have hAD : ∀ i j, ¬p i ∨ ¬p j → (A * D) i j = 0 := by
      intro i j h
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hp : p k
      · rcases h with hi | hj
        · rw [hA i k (Or.inr ⟨hi,hp⟩), zero_mul]
        · rw [hD k j (Or.inr hj), mul_zero]
      · rw [hD k j (Or.inl hp), mul_zero]
    intro i j hij
    change (A * b.val.1.val * E) i j = (1 : M) i j
    rw [heq, Matrix.add_apply, add_eq_left]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hp : p k
    · rcases hij with hi | hj
      · rw [hAD i k (Or.inl hi), zero_mul]
      · rw [hE k j (Or.inl ⟨hp,hj⟩), mul_zero]
    · rw [hAD i k (Or.inr hp), zero_mul]

lemma sign_comp (p : Fin 5 → Prop) [DecidablePred p] (hc : 2 < Fintype.card {i // p i})
    {u : G C} {s t : R} (hst : s ≠ t)
    (hd : u.1.val = Matrix.diagonal (fun i => if p i then s else t)) (hu : u.2 = 1) :
    IsComponent (Bl p) (Subgroup.centralizer ({u} : Set (G C))) := by
  have hh := bl_normal p hd hu (fun i j hi hj => by simp [hi,hj])
    (fun i j hi hj => by simp [hi,hj,hst])
  exact bl_comp p hc hh.1 hh.2

def dx (a : Fin 5) (i : Fin 5) : R := if i = a then 1 else -1

def x (a : Fin 5) : G C := (⟨diagonal (dx a), by rw [Matrix.det_diagonal]; fin_cases a <;> decide⟩, 1)

lemma x_sq (a : Fin 5) : x (C := C) a * x a = 1 := by
  refine Prod.ext ?_ (by change (1 : C) * 1 = 1; simp)
  apply Subtype.ext
  change diagonal (dx a) * diagonal (dx a) = (1 : M)
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hi : i = a <;> simp [dx,hi]

lemma x_comm (a b : Fin 5) : x (C := C) a * x b = x b * x a := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change diagonal (dx a) * diagonal (dx b) = diagonal (dx b) * diagonal (dx a)
  simp only [Matrix.diagonal_mul_diagonal, mul_comm]
end

lemma closure_aux {T : Type*} [Group T] (X Y : T) (hX : X * X = 1) (hY : Y * Y = 1)
    (hXY : X * Y = Y * X) (u : T) (hu : u ∈ Subgroup.closure ({X,Y} : Set T)) :
    u = 1 ∨ u = X ∨ u = Y ∨ u = X * Y := by
  have h1 : X * (X * Y) = Y := by rw [← mul_assoc, hX, one_mul]
  have h2 : X * Y * Y = X := by rw [mul_assoc, hY, mul_one]
  have h3 : X * Y * X = Y := by rw [mul_assoc, ← hXY, h1]
  have h4 : Y * (X * Y) = X := by rw [← mul_assoc, ← hXY, h2]
  have h5 : (X * Y) * (X * Y) = 1 := by rw [← mul_assoc, h3, hY]
  have hxi : X⁻¹ = X := inv_eq_of_mul_eq_one_left hX
  have hyi : Y⁻¹ = Y := inv_eq_of_mul_eq_one_left hY
  refine Subgroup.closure_induction (p := fun u _ => u = 1 ∨ u = X ∨ u = Y ∨ u = X * Y) ?_ (by simp) ?_ ?_ hu
  · intro v hv
    change v = X ∨ v = Y at hv
    tauto
  · rintro v w _ _ (rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl) <;>
      simp [hX, hY, hXY.symm, h1, h2, h3, h4, h5]
  · rintro v _ (rfl|rfl|rfl|rfl) <;> simp [_root_.mul_inv_rev, hxi, hyi, hXY.symm]

lemma centralizer_shape {C : Type*} [Group C] (a b : Fin 5) (hab : a ≠ b)
    (B : Subgroup (G C))
    (ht : ∀ i j (hij : i ≠ j), i ≠ a → j ≠ a → ((tv hij 1, 1) : G C) ∈ B)
    (g : Subgroup.centralizer (B : Set (G C))) :
    g.val.1.val = diagonal (fun i => if i = a then g.val.1.val a a else g.val.1.val b b) := by
  let A := g.val.1.val
  have hcomm : ∀ i j, i ≠ j → i ≠ a → j ≠ a → (single i j (1 : R) : M) * A = A * single i j 1 := by
    intro i j hij hi hj
    have he := (Subgroup.mem_centralizer_iff.mp g.property) (tv hij 1, 1) (ht i j hij hi hj)
    have he' : ((tv hij 1).val : M) * A = A * (tv hij 1).val := congrArg (fun x : G C => x.1.val) he
    rw [transvection_coe, add_mul, mul_add, one_mul, mul_one, add_right_inj] at he'
    exact he'
  have hcol : ∀ i j k, i ≠ j → i ≠ a → j ≠ a → k ≠ i → A k i = 0 := by
    intro i j k hij hi hj hk
    have h := congrArg (fun T : M => T k j) (hcomm i j hij hi hj)
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk, Matrix.mul_single_apply_same, mul_one] at h
    exact h.symm
  have hrow : ∀ i j k, i ≠ j → i ≠ a → j ≠ a → k ≠ j → A j k = 0 := by
    intro i j k hij hi hj hk
    have h := congrArg (fun T : M => T i k) (hcomm i j hij hi hj)
    rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, one_mul] at h
    exact h
  have hd : ∀ i, i ≠ a → A i i = A b b := by
    intro i hi
    by_cases hib : i = b
    · simp [hib]
    have h := congrArg (fun T : M => T i b) (hcomm i b hib hi hab.symm)
    rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, one_mul, mul_one] at h
    exact h.symm
  have hthird : ∀ i a : Fin 5, ∃ j, i ≠ j ∧ j ≠ a := by decide
  ext i j
  by_cases hij : i = j
  · subst j
    change A i i = _
    by_cases hi : i = a
    · simp [hi,A]
    · simpa [hi,A] using hd i hi
  · rw [Matrix.diagonal_apply_ne _ hij]
    change A i j = 0
    by_cases hj : j = a
    · have hi : i ≠ a := fun h => hij (h.trans hj.symm)
      obtain ⟨k, hik, hka⟩ := hthird i a
      exact hrow k i j hik.symm hka hi (Ne.symm hij)
    · obtain ⟨k, hjk, hka⟩ := hthird j a
      exact hcol j k i hjk hj hka hij

lemma zCentral {C : Type*} [Group C] [Finite C] (hC : Nat.card C = 3) (a b : Fin 5) (hab : a ≠ b)
    (B : Subgroup (G C)) (ht : ∀ i j (hij : i ≠ j), i ≠ a → j ≠ a → ((tv hij 1, 1) : G C) ∈ B) :
    IsZGroup ↥(Subgroup.centralizer (B : Set (G C))) := by
  let D := Subgroup.centralizer (B : Set (G C))
  let d (g : D) (i : Fin 5) := if i = a then g.val.1.val a a else g.val.1.val b b
  have shape (g : D) : g.val.1.val = Matrix.diagonal (d g) := centralizer_shape a b hab B ht g
  have hd (g : D) : (diagonal (d g)).det = 1 := (congrArg Matrix.det (shape g)).symm.trans g.val.1.property
  have db (g : D) : d g b = g.val.1.val b b := by simp [d, hab.symm]
  let f : D →* Rˣ × C := {
    toFun := fun g => (Units.mk0 (g.val.1.val b b) (db g ▸ diagonal_neZero _ (hd g) b), g.val.2)
    map_one' := Prod.ext (Units.ext (Matrix.one_apply_eq b)) rfl
    map_mul' := fun g h => Prod.ext (Units.ext (by
      change (g.val.1.val * h.val.1.val) b b = g.val.1.val b b * h.val.1.val b b
      rw [shape g, shape h, Matrix.diagonal_mul_diagonal]
      simp)) rfl }
  have hf : Function.Injective f := by
    intro g h he
    have hb : g.val.1.val b b = h.val.1.val b b := congrArg (fun u : Rˣ × C => (u.1 : R)) he
    have hda : d g a = d h a := by
      have hprod := (hd g).trans (hd h).symm
      rw [Matrix.det_diagonal, Matrix.det_diagonal,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)] at hprod
      have heq : ∏ i ∈ Finset.univ.erase a, d g i = ∏ i ∈ Finset.univ.erase a, d h i := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [d, (Finset.mem_erase.mp hi).1, hb]
      rw [heq] at hprod
      exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => diagonal_neZero _ (hd h) i) hprod
    have hs : g.val.2 = h.val.2 := congrArg (fun u : Rˣ × C => u.2) he
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) hs
    change g.val.1.val = h.val.1.val
    rw [shape g, shape h]
    congr 1
    funext i
    by_cases hi : i = a
    · simpa [hi] using hda
    · simp [d,hi,hb]
  have : IsZGroup (Rˣ × C) := IsZGroup.of_squarefree (by
    rw [Nat.card_prod, hC]
    have hc : Nat.card Rˣ = 2 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      decide
    rw [hc]
    exact (Nat.squarefree_mul (by decide)).2 ⟨(by decide : Nat.Prime 2).squarefree, (by decide : Nat.Prime 3).squarefree⟩)
  exact IsZGroup.of_injective hf

abbrev p0 (i : Fin 5) : Prop := i ≠ 0
abbrev p1 (i : Fin 5) : Prop := i ≠ 1
abbrev pI (i : Fin 5) : Prop := p0 i ∧ p1 i
abbrev pT (_ : Fin 5) : Prop := True

lemma bl_mono {C : Type*} [Group C] {p q : Fin 5 → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, p i → q i) : (Bl p : Subgroup (G C)) ≤ Bl q := by
  intro g hg
  obtain ⟨hg',he⟩ := (mem_bl p g).mp hg
  exact (mem_bl q g).mpr ⟨hg', fun i j h => he i j (h.imp (fun h hp => h (hpq i hp)) (fun h hp => h (hpq j hp)))⟩

lemma bl_inter {C : Type*} [Group C] : (Bl p0 ⊓ Bl p1 : Subgroup (G C)) = Bl pI := by
  apply le_antisymm
  · intro g hg
    have h0 := (mem_bl p0 g).mp hg.1
    have h1 := (mem_bl p1 g).mp hg.2
    refine (mem_bl pI g).mpr ⟨h0.1, fun i j hij => ?_⟩
    have h : (¬p0 i ∨ ¬p0 j) ∨ (¬p1 i ∨ ¬p1 j) := by
      change ¬(p0 i ∧ p1 i) ∨ ¬(p0 j ∧ p1 j) at hij
      tauto
    exact h.elim (h0.2 i j) (h1.2 i j)
  · exact le_inf (bl_mono fun _ h => h.1) (bl_mono fun _ h => h.2)

lemma comp_x {C : Type*} [Group C] (a : Fin 5) :
    IsComponent (Bl (fun i => i ≠ a)) (Subgroup.centralizer ({x a} : Set (G C))) := by
  have hc : 2 < Fintype.card {i : Fin 5 // i ≠ a} := by fin_cases a <;> decide
  refine sign_comp _ hc (s := -1) (t := 1) (by decide) ?_ rfl
  change diagonal (dx a) = _
  congr 1
  funext i
  by_cases hi : i = a <;> simp [dx,hi]

lemma comp_pair {C : Type*} [Group C] :
    IsComponent (Bl pI) (Subgroup.centralizer ({x 0 * x 1} : Set (G C))) := by
  refine sign_comp _ (by decide) (s := 1) (t := -1) (by decide) ?_ (by change (1 : C) * 1 = 1; simp)
  change diagonal (dx 0) * diagonal (dx 1) = _
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  exact (by decide : ∀ i : Fin 5, dx 0 i * dx 1 i = if pI i then 1 else -1) i

lemma comp_id {C : Type*} [Group C] :
    IsComponent (Bl pT) (Subgroup.centralizer ({1} : Set (G C))) := by
  refine sign_comp _ (by decide) (s := 1) (t := -1) (by decide) ?_ rfl
  change (1 : M) = _
  simp [pT]

lemma layer_inter {C : Type*} [Group C] : layer (Bl p0 ⊓ Bl p1 : Subgroup (G C)) = Bl pI := by
  rw [bl_inter]
  apply layer_self
  apply bl_comp pI (by decide) le_rfl
  rw [Subgroup.subgroupOf_self]
  infer_instance

lemma contains_comp {C : Type*} [Group C] (u : G C)
    (hu : u ∈ Subgroup.closure ({x 0, x 1} : Set (G C))) :
    ∃ L, IsComponent L (Subgroup.centralizer ({u} : Set (G C))) ∧ (Bl pI : Subgroup (G C)) ≤ L := by
  rcases closure_aux (x 0) (x 1) (x_sq 0) (x_sq 1) (x_comm 0 1) u hu with rfl | rfl | rfl | rfl
  · exact ⟨_, comp_id, bl_mono (fun _ _ => trivial)⟩
  · exact ⟨_, comp_x 0, bl_mono (fun _ h => h.1)⟩
  · exact ⟨_, comp_x 1, bl_mono (fun _ h => h.2)⟩
  · exact ⟨_, comp_pair, le_rfl⟩

end OMA.Aux219010

open OMA.Aux219010 OMA.S_mo_219010

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219010.main) := by
  intro h
  have h' := h (G (ULift (Multiplicative R))) (ULift R) 5 (by decide)
  let C := ULift (Multiplicative R)
  have eF (n : ℕ) := slField (ULift.ringEquiv (R := R)).symm n
  have hC : Nat.card C = 3 := by
    rw [Nat.card_ulift]
    change Nat.card (ZMod 3) = 3
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hz0 : IsZGroup ↥(Subgroup.centralizer ((Bl p0 : Subgroup (G C)) : Set (G C))) :=
    zCentral hC 0 1 (by decide) _ (fun _ _ hij hi hj => mem_tv p0 hij hi hj)
  have hz1 : IsZGroup ↥(Subgroup.centralizer ((Bl p1 : Subgroup (G C)) : Set (G C))) :=
    zCentral hC 1 0 (by decide) _ (fun _ _ hij hi hj => mem_tv p1 hij hi hj)
  have hK := h' (x 0) (x 1) (Bl p0) (Bl p1) (comp_x 0) (comp_x 1)
  dsimp only at hK
  rw [layer_inter] at hK
  obtain ⟨e⟩ := hK ⟨(blFin p0 4 (by decide)).trans (eF 4)⟩ ⟨(blFin p1 4 (by decide)).trans (eF 4)⟩
    ⟨(blFin pI 3 (by decide)).trans (eF 3)⟩ hz0 hz1 contains_comp
  have hc := Nat.card_congr (e.trans (eF 5).symm).toEquiv
  change Nat.card (S × C) = Nat.card S at hc
  rw [Nat.card_prod, hC] at hc
  have hs : 0 < Nat.card S := Nat.card_pos
  omega