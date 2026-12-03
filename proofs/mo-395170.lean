import OMAStatements.S_mo_395170
import Mathlib

open OMA.S_mo_395170

private abbrev D := Multiplicative ℤ
private abbrev W (p : ℕ) := RegularWreathProduct D (Cyclic p)
private abbrev q (p : ℕ) := QuotientGroup.mk' (relationSubgroup p)
private abbrev l (p : ℕ) : D →* Complement p := Monoid.Coprod.inl
private abbrev r (p : ℕ) : Cyclic p →* Complement p := Monoid.Coprod.inr
private def wl (p : ℕ) : D →* W p where
  toFun a := ⟨Pi.mulSingle 1 a, 1⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [Pi.mulSingle_mul]
private def fw (p : ℕ) : Complement p →* W p := Monoid.Coprod.lift (wl p) RegularWreathProduct.inl
private lemma proj_eq (p : ℕ) : RegularWreathProduct.rightHom.comp (fw p) = filling p := by
  ext <;> simp [fw, wl]
private lemma mulLeft {p : ℕ} (a b : W p) (x : Cyclic p) : (a*b).left x = a.left x * b.left (a.right⁻¹ * x) := by rfl
private lemma rel_le (p : ℕ) : relationSubgroup p ≤ (fw p).ker := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  change fw p _ = 1
  have A : (fw p a).right = 1 := DFunLike.congr_fun (proj_eq p) a |>.trans ha
  have B : (fw p b).right = 1 := DFunLike.congr_fun (proj_eq p) b |>.trans hb
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  ext x <;> simp [mulLeft,A,B,mul_comm]
private noncomputable def desc (p : ℕ) : LinkGroup p →* W p := QuotientGroup.lift _ _ (rel_le p)
private def coord (p : ℕ) (i : Cyclic p) : D →* LinkGroup p := (q p).comp ((MulAut.conj (r p i)).toMonoidHom.comp (l p))
private lemma coord_comm (p : ℕ) (i j : Cyclic p) (a b : D) : Commute (coord p i a) (coord p j b) := by
  rw [commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm]
  dsimp only [coord, MonoidHom.comp_apply]
  rw [← map_commutatorElement]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.commutator_mem_commutator <;> simp [MonoidHom.mem_ker, MulAut.conj_apply]
private noncomputable def base (p : ℕ) [NeZero p] : (Cyclic p → D) →* LinkGroup p := MonoidHom.noncommPiCoprod (coord p) (fun i j _ => coord_comm p i j)
private lemma bs (p : ℕ) [NeZero p] (i : Cyclic p) (a : D) : base p (Pi.mulSingle i a) = coord p i a := by apply MonoidHom.noncommPiCoprod_mulSingle
private abbrev R (p : ℕ) := (q p).comp (r p)
private lemma ce (p : ℕ) (i : Cyclic p) (a : D) : coord p i a = R p i * q p (l p a) * (R p i)⁻¹ := by simp [coord, MulAut.conj_apply]
private def shift {p : ℕ} (j : Cyclic p) : (Cyclic p → D) →* (Cyclic p → D) where
  toFun f i := f (j⁻¹ * i)
  map_one' := rfl
  map_mul' _ _ := rfl
private lemma shift_single {p : ℕ} (j i : Cyclic p) (a : D) : shift j (Pi.mulSingle i a) = Pi.mulSingle (j*i) a := by
  ext x
  by_cases h : x = j*i
  · subst x; simp [shift]
  · have hn : j⁻¹*x ≠ i := by intro e; apply h; rw [← e]; group
    simp [shift, Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne hn]
private lemma bc (p : ℕ) [NeZero p] (j : Cyclic p) (f : Cyclic p → D) : base p (shift j f) = R p j * base p f * (R p j)⁻¹ := by
  have h : (base p).comp (shift j) = (MulAut.conj (R p j)).toMonoidHom.comp (base p) := by
    apply MonoidHom.pi_ext
    intro i a
    simp only [MonoidHom.comp_apply, shift_single, bs, ce, map_mul, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  exact DFunLike.congr_fun h f
private noncomputable def back (p : ℕ) [NeZero p] : W p →* LinkGroup p where
  toFun z := base p z.left * R p z.right
  map_one' := by change base p 1 * R p 1 = 1; simp
  map_mul' a b := by
    change base p (a.left * shift a.right b.left) * R p (a.right*b.right) = _
    rw [map_mul, bc, map_mul]; group
private lemma leftinv (p : ℕ) [NeZero p] : (back p).comp (fw p) = q p := by
  apply Monoid.Coprod.hom_ext <;> apply MonoidHom.ext <;> intro a
  · change back p (fw p (l p a)) = _
    simp [fw, back, wl, bs, ce]
  · change back p (fw p (r p a)) = _
    simp [fw, back, RegularWreathProduct.inl]
private lemma dc (p : ℕ) (i : Cyclic p) (a : D) : desc p (coord p i a) = (⟨Pi.mulSingle i a, 1⟩ : W p) := by
  change fw p (r p i * l p a * (r p i)⁻¹) = _
  simp only [map_mul, map_inv, fw, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr]
  apply RegularWreathProduct.ext
  · funext x
    by_cases h : x = i <;> simp [mulLeft, wl, RegularWreathProduct.inl, Pi.mulSingle_apply, h, inv_mul_eq_one] <;> tauto
  · simp [wl, RegularWreathProduct.inl]
private def embedB (p : ℕ) : (Cyclic p → D) →* W p where
  toFun f := ⟨f,1⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
private lemma isoW (p : ℕ) [NeZero p] : Nonempty (LinkGroup p ≃* W p) := by
  have h : (desc p).comp (base p) = embedB p := by
    apply MonoidHom.pi_ext
    intro i a
    simp only [MonoidHom.comp_apply, bs, dc]; rfl
  apply Nonempty.intro
  apply MulEquiv.ofBijective (desc p)
  constructor
  · apply Function.LeftInverse.injective (g := back p)
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (relationSubgroup p) x
    exact DFunLike.congr_fun (leftinv p) y
  · intro z
    refine ⟨back p z, ?_⟩
    change desc p (base p z.left * R p z.right) = z
    rw [map_mul, show desc p (base p z.left) = embedB p z.left from DFunLike.congr_fun h _]
    change embedB p z.left * fw p (r p z.right) = z
    ext <;> simp [fw,embedB,RegularWreathProduct.inl]
private abbrev K := Equiv.Perm (Fin 3)
private abbrev T (p : ℕ) := RegularWreathProduct K (Cyclic p)
private def zz {G : Type} [Group G] (g : G) : D →* G where
  toFun x := g ^ x.toAdd
  map_one' := zpow_zero _
  map_mul' x y := zpow_add _ _ _
private abbrev gen : D := Multiplicative.ofAdd 1
private lemma zext {G : Type} [Group G] {f g : D →* G} (h : f gen = g gen) : f = g := by
  apply MonoidHom.ext
  intro x
  have hx : gen ^ x.toAdd = x := by apply Multiplicative.toAdd.injective; simp [gen]
  rw [← hx, map_zpow, map_zpow, h]
private lemma finiteH (p : ℕ) [NeZero p] : Finite (Complement p →* T p) := by
  letI : Finite (T p) := Finite.of_equiv _ (RegularWreathProduct.equivProd K (Cyclic p)).symm
  apply Finite.of_injective (fun f : Complement p →* T p => (f (l p gen), fun i => f (r p i)))
  intro f g h
  apply Monoid.Coprod.hom_ext
  · exact zext (congrArg Prod.fst h)
  · exact MonoidHom.ext (congrFun (congrArg Prod.snd h))
private lemma factor (p : ℕ) [NeZero p] (e : LinkGroup p ≃* Complement p) (f : Complement p →* T p) : ∃ g : LinkGroup p →* T p, g.comp (q p) = f := by
  letI := finiteH p
  let s := e.toMonoidHom.comp (q p)
  have hs : Function.Surjective s := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hi : Function.Injective (fun h : Complement p →* T p => h.comp s) := by
    intro a b h
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := hs x
    exact DFunLike.congr_fun h y
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hi f
  exact ⟨a.comp e.toMonoidHom, ha⟩
private def permA : K := Equiv.swap 0 1
private def permB : K := Equiv.swap 1 2
private def cfg (p : ℕ) : T p := ⟨fun i => if i = 1 then permA else permB, 1⟩
private def test (p : ℕ) : Complement p →* T p := Monoid.Coprod.lift (zz (cfg p)) RegularWreathProduct.inl
private lemma obstruction (p : ℕ) [NeZero p] (j : Cyclic p) (hj : j ≠ 1) (e : LinkGroup p ≃* Complement p) : False := by
  obtain ⟨g,hg⟩ := factor p e (test p)
  let a := l p gen
  let b := r p j * a * (r p j)⁻¹
  have h : Commute (q p a) (q p b) := by
    rw [commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply Subgroup.commutator_mem_commutator <;> simp [a,b,MonoidHom.mem_ker]
  have hh : Commute (test p a) (test p b) := by rw [← hg]; exact h.map g
  have hx := congrArg (fun z : T p => z.left 1) hh.eq
  simp [a,b,test,zz,gen,RegularWreathProduct.inl, cfg, hj] at hx
  exact (by decide : permA * permB ≠ permB * permA) hx
private lemma special : Nonempty (LinkGroup 1 ≃* Complement 1) := by
  have h : (l 1).comp Monoid.Coprod.fst = MonoidHom.id (Complement 1) := by
    apply Monoid.Coprod.hom_ext <;> apply MonoidHom.ext <;> intro x
    · simp
    · rw [Subsingleton.elim x 1]; simp
  have hc : ∀ a b : Complement 1, Commute a b := by
    intro a b
    have ha : l 1 (Monoid.Coprod.fst a) = a := DFunLike.congr_fun h a
    have hb : l 1 (Monoid.Coprod.fst b) = b := DFunLike.congr_fun h b
    simpa only [ha,hb] using (Commute.all (Monoid.Coprod.fst a) (Monoid.Coprod.fst b)).map (l 1)
  have ht : relationSubgroup 1 ≤ ⊥ := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hc a b).eq
  refine ⟨(MulEquiv.ofBijective (q 1) ⟨?_, QuotientGroup.mk'_surjective _⟩).symm⟩
  apply (MonoidHom.ker_eq_bot_iff _).mp
  simpa using le_antisymm ht bot_le

theorem OMA.solution : type_of% @OMA.S_mo_395170.main := by
  intro p hp
  letI : NeZero p := ⟨by omega⟩
  refine ⟨isoW p, ?_, ?_⟩
  · rintro ⟨e⟩
    by_contra hn
    haveI : Fact (1 < p) := ⟨by omega⟩
    exact obstruction p (Multiplicative.ofAdd 1) (by change (1 : ZMod p) ≠ 0; exact one_ne_zero) e
  · rintro rfl
    exact special
