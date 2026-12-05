import OMAStatements.S_mo_260884

open CategoryTheory Opposite SSet Simplicial MonoidalCategory MonoidalClosed OMA.S_mo_260884
namespace Trial

structure Coc (V : Type) where
  val : V → V → V → ℤ
  norm : ∀ a b c, a = b ∨ b = c ∨ a = c → val a b c = 0
  eqn : ∀ a b c d, val b c d - val a c d + val a b d - val a b c = 0

theorem Coc.ext {V : Type} {x y : Coc V} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

def Coc.pull {V W : Type} (f : V → W) (x : Coc W) : Coc V where
  val a b c := x.val (f a) (f b) (f c)
  norm a b c h := x.norm _ _ _ (by rcases h with h | h | h <;> simp [h])
  eqn a b c d := x.eqn _ _ _ _
def Coc.zero (V : Type) : Coc V := ⟨fun _ _ _ => 0, by simp, by simp⟩
def Coc.cob {V : Type} (p : V → V → ℤ) (hs : ∀ a b, p a b = - p b a) : Coc V where
  val a b c := p b c - p a c + p a b
  norm a b c h := by
    have hz (d : V) : p d d = 0 := by have := hs d d; omega
    rcases h with rfl | rfl | rfl
    · simp [hz]
    · simp [hz]
    · rw [hz, hs b a]; omega
  eqn a b c d := by ring

theorem Coc.skew {V : Type} (x : Coc V) (i a b : V) : x.val i a b = - x.val i b a := by
  have h := x.eqn i a b a
  rw [x.norm a b a (Or.inr (Or.inr rfl)), x.norm i a a (Or.inr (Or.inl rfl))] at h
  omega

theorem Coc.base {V : Type} (x : Coc V) (i : V) : Coc.cob (x.val i) (x.skew i) = x := by
  apply Coc.ext
  funext a b c
  have e := x.eqn i a b c
  change x.val i b c - x.val i a c + x.val i a b = x.val a b c
  omega

abbrev R : SSet where
  obj k := Coc (Fin (k.unop.len+1))
  map f := ↾(Coc.pull f.unop.toOrderHom)
  map_id := by intros; rfl
  map_comp := by intros; rfl

abbrev D (k : SimplexCategory) : SSet.{0} := SSet.stdSimplex.obj k
abbrev J (n : ℕ) := SimplexCategory.mk n
abbrev Vert (k : SimplexCategory) := Fin (k.len+1)
abbrev sd {a b : SimplexCategory} (f : a ⟶ b) : D a ⟶ D b := SSet.stdSimplex.map f
abbrev d {n : ℕ} (i : Fin (n+2)) : J n ⟶ J (n+1) := SimplexCategory.δ i
abbrev s {n : ℕ} (i : Fin (n+1)) : J (n+1) ⟶ J n := SimplexCategory.σ i
abbrev e {m n : SimplexCategory} (f : m ⟶ n) : (D n).obj (op m) := SSet.stdSimplex.objEquiv.symm f
abbrev yp {k : SimplexCategory} (x : Coc (Vert k)) : D k ⟶ R := SSet.yonedaEquiv.symm x

def zeroMap (X : SSet.{0}) : X ⟶ R where
  app k := ↾fun _ => Coc.zero _
  naturality := by intros; rfl

theorem low (n : ℕ) (hn : n ≤ 1) : Subsingleton (R.obj (op (J n))) := by
  refine ⟨fun x y => Coc.ext (funext fun a => funext fun b => funext fun c => ?_)⟩
  have hh : a = b ∨ b = c ∨ a = c := by
    by_contra! h
    rcases h with ⟨h₁,h₂,h₃⟩
    have va := a.isLt
    have vb := b.isLt
    have vc := c.isLt
    change a.val < n+1 at va
    change b.val < n+1 at vb
    change c.val < n+1 at vc
    have da : a.val ≠ b.val := fun e => h₁ (Fin.ext e)
    have db : b.val ≠ c.val := fun e => h₂ (Fin.ext e)
    have dc : a.val ≠ c.val := fun e => h₃ (Fin.ext e)
    omega
  rw [x.norm _ _ _ hh, y.norm _ _ _ hh]

abbrev Ord (k : SimplexCategoryᵒᵖ) (V : Type) [Preorder V] := Fin (k.unop.len+1) →o V
abbrev OS (V : Type) [Preorder V] : SSet where
  obj k := Ord k V
  map f := ↾fun x => x.comp f.unop.toOrderHom
  map_id := by intros; rfl
  map_comp := by intros; rfl

def om {V W : Type} [Preorder V] [Preorder W] (f : V →o W) : OS V ⟶ OS W where
  app k := ↾fun (t : Ord k V) => f.comp t
  naturality := by intros; rfl

noncomputable def atOrd {V : Type} [LinearOrder V] [Fintype V] [Nonempty V] :
    Fin ((Fintype.card V - 1)+1) ≃o V :=
  Fintype.orderIsoFinOfCardEq V (by have := Fintype.card_pos (α := V); omega)
noncomputable def atHom {V : Type} [LinearOrder V] [Fintype V] [Nonempty V] :
    Ord (op (J (Fintype.card V - 1))) V := ⟨atOrd, atOrd.monotone⟩
noncomputable def extract {V : Type} [LinearOrder V] [Fintype V] [Nonempty V] (φ : OS V ⟶ R) : Coc V :=
  (φ.app (op (J (Fintype.card V - 1))) atHom).pull atOrd.symm

theorem extract_eval {V : Type} [LinearOrder V] [Fintype V] [Nonempty V] (φ : OS V ⟶ R)
    (k : SimplexCategoryᵒᵖ) (f : Ord k V) : φ.app k f = (extract φ).pull f := by
  let r : V →o Fin ((Fintype.card V - 1)+1) := ⟨atOrd.symm, atOrd.symm.monotone⟩
  let a : k.unop ⟶ J (Fintype.card V - 1) := SimplexCategory.Hom.mk (r.comp f)
  have h := ConcreteCategory.congr_hom (φ.naturality a.op) (atHom (V := V))
  change φ.app k (atHom.comp a.toOrderHom) = (extract φ).pull f at h
  have he : atHom.comp a.toOrderHom = f := by
    ext t
    exact atOrd.apply_symm_apply (f t)
  rwa [he] at h

theorem extract_comp {V W : Type} [LinearOrder V] [Fintype V] [Nonempty V]
    [LinearOrder W] [Fintype W] [Nonempty W] (φ : OS W ⟶ R) (f : V →o W) :
    extract (om f ≫ φ) = (extract φ).pull f := by
  change (φ.app _ (f.comp atHom)).pull atOrd.symm = _
  rw [extract_eval]
  apply Coc.ext
  funext a b c
  change (Trial.extract φ).val (f (atOrd (atOrd.symm a))) (f (atOrd (atOrd.symm b))) (f (atOrd (atOrd.symm c))) = _
  simp [Coc.pull]

def faceOS {n : ℕ} {i : Fin (n+1)} {V : Type} [Preorder V]
    (f : V →o Fin (n+1)) (j : Fin (n+1)) (hji : j ≠ i) (hj : j ∉ Set.range f) :
    OS V ⟶ (horn n i).toSSet where
  app k := ↾fun (t : Ord k V) => ⟨SSet.stdSimplex.objMk (f.comp t), by
    apply (mem_horn_iff_notMem_range _ _).2
    refine ⟨j, hji, ?_⟩
    rintro ⟨a, ha⟩
    exact hj ⟨t a, ha⟩⟩
  naturality := by intros; rfl

section Horn
variable {n : ℕ} {i : Fin (n+1)} (φ : (horn n i).toSSet ⟶ R)
abbrev F {n : ℕ} (j : Fin (n+1)) := {a : Fin (n+1) // a ≠ j}
def inc {n : ℕ} (j : Fin (n+1)) : F j →o Fin (n+1) := ⟨Subtype.val, fun _ _ h => h⟩
theorem notRange {n : ℕ} (j : Fin (n+1)) : j ∉ Set.range (inc j) := by rintro ⟨a,ha⟩; exact a.property ha

noncomputable def faceC (j : Fin (n+1)) (h : j ≠ i) : Coc (F j) := by
  classical
  letI : Nonempty (F j) := ⟨⟨i, Ne.symm h⟩⟩
  exact extract (faceOS (inc j) j h (notRange j) ≫ φ)

theorem faceC_agree (j k : Fin (n+1)) (hj : j ≠ i) (hk : k ≠ i) (a b c : Fin (n+1))
    (aj : a ≠ j) (bj : b ≠ j) (cj : c ≠ j) (ak : a ≠ k) (bk : b ≠ k) (ck : c ≠ k) :
    (faceC φ j hj).val ⟨a,aj⟩ ⟨b,bj⟩ ⟨c,cj⟩ = (faceC φ k hk).val ⟨a,ak⟩ ⟨b,bk⟩ ⟨c,ck⟩ := by
  classical
  let V := {v : Fin (n+1) // v ≠ j ∧ v ≠ k}
  let : Nonempty V := ⟨⟨i, Ne.symm hj, Ne.symm hk⟩⟩
  let : Nonempty (F j) := ⟨⟨i, Ne.symm hj⟩⟩
  let : Nonempty (F k) := ⟨⟨i, Ne.symm hk⟩⟩
  let p : V →o F j := ⟨fun v => ⟨v.val,v.property.1⟩, fun _ _ h => h⟩
  let q : V →o F k := ⟨fun v => ⟨v.val,v.property.2⟩, fun _ _ h => h⟩
  let f := faceOS (inc j) j hj (notRange j) ≫ φ
  let g := faceOS (inc k) k hk (notRange k) ≫ φ
  have e : om p ≫ f = om q ≫ g := by apply SSet.hom_ext; intro l; rfl
  have he := congrArg (fun s : OS V ⟶ R => extract s) e
  rw [extract_comp, extract_comp] at he
  exact congrArg (fun z : Coc V => z.val ⟨a,aj,ak⟩ ⟨b,bj,bk⟩ ⟨c,cj,ck⟩) he

theorem omitted (hn : 3 ≤ n) (a b : Fin (n+1)) : ∃ j : Fin (n+1), j ≠ i ∧ a ≠ j ∧ b ≠ j := by
  classical
  let s : Finset (Fin (n+1)) := {i,a,b}
  have hs : s.card ≤ 3 := by
    calc
      s.card ≤ ({a,b} : Finset (Fin (n+1))).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({b} : Finset (Fin (n+1))).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  by_contra! h
  have eq : s = Finset.univ := by
    ext j
    have hj := h j
    simp only [s, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    tauto
  simp [eq] at hs
  omega

noncomputable def cone (hn : 3 ≤ n) (a b : Fin (n+1)) : ℤ :=
  let j := (omitted (i := i) hn a b).choose
  let h := (omitted (i := i) hn a b).choose_spec
  (faceC φ j h.1).val ⟨i,Ne.symm h.1⟩ ⟨a,h.2.1⟩ ⟨b,h.2.2⟩
theorem cone_eq (hn : 3 ≤ n) (j : Fin (n+1)) (hj : j ≠ i) (a b : Fin (n+1)) (ha : a ≠ j) (hb : b ≠ j) :
    cone φ hn a b = (faceC φ j hj).val ⟨i,Ne.symm hj⟩ ⟨a,ha⟩ ⟨b,hb⟩ := by
  unfold cone
  apply faceC_agree
noncomputable def filler (hn : 3 ≤ n) : Coc (Fin (n+1)) := Coc.cob (cone φ hn) (by
  intro a b
  obtain ⟨j,hj,ha,hb⟩ := omitted (i := i) hn a b
  rw [cone_eq φ hn j hj a b ha hb, cone_eq φ hn j hj b a hb ha]
  exact (faceC φ j hj).skew _ _ _)
theorem filler_pull (hn : 3 ≤ n) (j : Fin (n+1)) (hj : j ≠ i) : (filler φ hn).pull (inc j) = faceC φ j hj := by
  apply Coc.ext
  funext a b c
  change cone φ hn b.val c.val - cone φ hn a.val c.val + cone φ hn a.val b.val = _
  rw [cone_eq φ hn j hj _ _ b.property c.property, cone_eq φ hn j hj _ _ a.property c.property,
    cone_eq φ hn j hj _ _ a.property b.property]
  have h := (faceC φ j hj).eqn ⟨i,Ne.symm hj⟩ a b c
  change (faceC φ j hj).val ⟨i,Ne.symm hj⟩ b c - (faceC φ j hj).val ⟨i,Ne.symm hj⟩ a c + (faceC φ j hj).val ⟨i,Ne.symm hj⟩ a b = _
  omega

theorem filler_eval (hn : 3 ≤ n) (m : ℕ) (z : ((horn n i).toSSet).obj (op (J m))) :
    φ.app (op (J m)) z = (filler φ hn).pull (SSet.stdSimplex.asOrderHom z.val) := by
  classical
  obtain ⟨j,hj,hs⟩ := (mem_horn_iff_notMem_range z.val i).mp z.property
  let : Nonempty (F j) := ⟨⟨i,Ne.symm hj⟩⟩
  let t : Ord (op (J m)) (F j) := ⟨fun v => ⟨SSet.stdSimplex.asOrderHom z.val v,
    fun h => hs ⟨v,h⟩⟩, (SSet.stdSimplex.asOrderHom z.val).monotone⟩
  let f := faceOS (inc j) j hj (notRange j)
  have h := extract_eval (f ≫ φ) _ t
  change φ.app _ (f.app _ t) = (faceC φ j hj).pull t at h
  have hz : f.app (op (J m)) t = z := by
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    ext v
    rfl
  rw [hz, ← filler_pull φ hn j hj] at h
  exact h
end Horn

theorem qua : R.Quasicategory := by
  apply quasicategory_of_filler
  intro n i φ _ _
  cases n with
  | zero =>
    refine ⟨Coc.zero _, fun j hj => ?_⟩
    exact (low 1 (by omega)).allEq _ _
  | succ n =>
    have hh : 3 ≤ n + 1 + 2 := by omega
    refine ⟨filler φ hh, fun j hj => ?_⟩
    exact (filler_eval φ hh _ (horn.face i j hj)).symm

abbrev P (R : SSet.{0}) (k : SimplexCategory) := (ihom (D k)).obj R
noncomputable abbrev u (X : SSet.{0}) := nerveAdjunction.unit.app X
abbrev un {R : SSet.{0}} {k l : SimplexCategory} (s : (P R k).obj (op l)) : D k ⊗ D l ⟶ R := uncurry (SSet.yonedaEquiv.symm s)
noncomputable def pk {R : SSet.{0}} {k l : SimplexCategory} (g : D k ⊗ D l ⟶ R) : (P R k).obj (op l) := SSet.yonedaEquiv (curry g)

@[simp] theorem un_pk {R : SSet.{0}} {k l : SimplexCategory} (g : D k ⊗ D l ⟶ R) : un (pk g) = g := by simp [un, pk]
@[simp] theorem pk_un {R : SSet.{0}} {k l : SimplexCategory} (s : (P R k).obj (op l)) : pk (un s) = s := by simp [un, pk]

theorem yonL {X : SSet.{0}} {l l' : SimplexCategory} (h : D l ⟶ X) (f : l' ⟶ l) :
    X.map f.op (yonedaEquiv h) = yonedaEquiv (sd f ≫ h) := by
  have v := congrArg (fun a : (D l).obj (op l) ⟶ X.obj (op l') => a (e (𝟙 l))) (h.naturality f.op)
  change h.app _ (e (f ≫ 𝟙 l)) = X.map f.op (yonedaEquiv h) at v
  rw [Category.comp_id] at v
  exact v.symm.trans (by change _ = h.app _ (e (𝟙 l' ≫ f)); rw [Category.id_comp])

theorem pk_left {R : SSet.{0}} {k k' l : SimplexCategory} (f : k' ⟶ k) (g : D k ⊗ D l ⟶ R) :
    ((simplexPowers R).map f.op).app (op l) (pk g) = pk ((sd f ▷ D l) ≫ g) :=
  congrArg (fun z => yonedaEquiv z) (curry_pre_app (sd f) g)

theorem pk_right {R : SSet.{0}} {k l l' : SimplexCategory} (f : l' ⟶ l) (g : D k ⊗ D l ⟶ R) :
    (P R k).map f.op (pk g) = pk ((D k ◁ sd f) ≫ g) :=
  (yonL _ _).trans (congrArg (fun z => yonedaEquiv z) (curry_natural_left _ _).symm)

theorem unit_inj (X : SSet.{0}) : Function.Injective (u X |>.app (op (J 0))) := by
  let V := X.obj (op (J 0))
  let g : X ⟶ nerve (Codiscrete V) :=
    { app := fun k => ↾fun x => (Codiscrete.equivFun (n := k.unop.len)).symm (fun i => X.map ((J 0).const k.unop i).op x)
      naturality := by
        intro k l f
        apply ConcreteCategory.hom_ext
        intro x
        apply Codiscrete.equivFun.injective
        funext i
        change X.map ((J 0).const l.unop i).op (X.map f x) = X.map ((J 0).const k.unop (f.unop.toOrderHom i)).op x
        rw [← Functor.map_comp_apply]
        rfl }
  let E : (hoFunctor.obj X ⟶ Cat.of (Codiscrete V)) ≃ (X ⟶ nerve (Codiscrete V)) := nerveAdjunction.homEquiv _ _
  have hf : g = u X ≫ nerveFunctor.map (E.symm g) := (E.apply_symm_apply g).symm.trans (nerveAdjunction.homEquiv_unit (f := E.symm g))
  intro a b hab
  have h'' : g.app (op (J 0)) a = g.app (op (J 0)) b := by
    rw [hf]
    exact congrArg (fun z => (nerveFunctor.map (E.symm g)).app (op (J 0)) z) hab
  have e := congrArg (fun x : ComposableArrows (Codiscrete V) 0 => Codiscrete.equivFun x (0 : Fin 1)) h''
  change X.map ((J 0).const (J 0) (0 : Fin 1)).op a = X.map ((J 0).const (J 0) (0 : Fin 1)).op b at e
  have hi : (J 0).const (J 0) (0 : Fin 1) = 𝟙 _ := by decide
  simpa [hi] using e

theorem replace_edge {X : SSet.{0}} (t : X.obj (op (J 2))) (v : X.obj (op (J 0)))
    (ht : X.map (d (0 : Fin 3)).op t = X.map (s (0 : Fin 1)).op v) :
    (u X).app (op (J 1)) (X.map (d (2 : Fin 3)).op t) = (u X).app (op (J 1)) (X.map (d (1 : Fin 3)).op t) := by
  let C := (hoFunctor.obj X : Type)
  let a₂ : ComposableArrows C 2 := (u X).app _ t
  let w : ComposableArrows C 0 := (u X).app _ v
  have hs : (nerve C).δ (0 : Fin 3) a₂ = (nerve C).σ (0 : Fin 1) w :=
    ((u X).naturality_apply (d (0 : Fin 3)).op t).symm.trans
      ((congrArg (fun x => (u X).app (op (J 1)) x) ht).trans ((u X).naturality_apply (s (0 : Fin 1)).op v))
  refine ((u X).naturality_apply (d (2 : Fin 3)).op t).trans (Eq.trans ?_ ((u X).naturality_apply (d (1 : Fin 3)).op t).symm)
  change (nerve C).δ (2 : Fin 3) a₂ = (nerve C).δ (1 : Fin 3) a₂
  obtain ⟨z, hz⟩ := nerveEquiv.symm.surjective w
  change ComposableArrows.mk₀ z = w at hz
  rw [← hz, nerve.σ₀_mk₀_eq] at hs
  obtain ⟨a,b,c,f,g,he⟩ := ComposableArrows.mk₂_surjective a₂
  have he' : ComposableArrows.mk₂ f g = a₂ := he.symm
  erw [← he', nerve.δ₂_mk₂_eq, nerve.δ₁_mk₂_eq]
  erw [← he', nerve.δ₀_mk₂_eq] at hs
  have hs'' : Arrow.mk g = Arrow.mk (𝟙 z) := congrArg (fun c : ComposableArrows C 1 => ComposableArrows.arrowEquiv c) hs
  have hb : b = z := congrArg Arrow.left hs''
  have hc : c = z := congrArg Arrow.right hs''
  subst b
  subst c
  have hg : g = 𝟙 _ := by cases hs''; rfl
  rw [hg, Category.comp_id]

def prism {k l : SimplexCategory} (z : Coc (Vert k × Vert l)) : D k ⊗ D l ⟶ R where
  app m := ↾fun (s : (D k).obj m × (D l).obj m) => z.pull (fun i => (s.1.down.toOrderHom i, s.2.down.toOrderHom i))
  naturality := by intros; rfl

def side {V : Type} (m : ℕ) (p : V → V → ℤ) (x y : V × Fin (m+1)) : ℤ :=
  if x.2 = 0 ∧ y.2 = 0 then p x.1 y.1 else 0

theorem side_skew {V : Type} (m : ℕ) (p : V → V → ℤ) (hp : ∀ a b, p a b = - p b a) (x y : V × Fin (m+1)) :
    side m p x y = - side m p y x := by
  by_cases h : x.2 = 0 ∧ y.2 = 0
  · simp [side, h, hp x.1 y.1]
  · simp [side, h, show ¬(y.2 = 0 ∧ x.2 = 0) from fun g => h g.symm]

def strip {V : Type} (p : V → V → ℤ) (hp : ∀ a b, p a b = - p b a) : Coc (V × Fin 2) := Coc.cob (side 1 p) (side_skew 1 p hp)
def corr {V : Type} (u : V → ℤ) (a b : V × Fin 3) : ℤ := if a.2 = 0 ∧ b.2 = 2 then - u a.1 else 0
def triP {V : Type} (p : V → V → ℤ) (u : V → ℤ) (a b : V × Fin 3) : ℤ := side 2 p a b + corr u a b - corr u b a
def tri {V : Type} (p : V → V → ℤ) (hp : ∀ a b, p a b = - p b a) (u : V → ℤ) : Coc (V × Fin 3) :=
  Coc.cob (triP p u) (by intro a b; unfold triP; rw [side_skew 2 p hp a b]; ring)

abbrev ed {V : Type} (i : Fin 3) (a : V × Fin 2) : V × Fin 3 := (a.1, (d i).toOrderHom a.2)

theorem tri₂ {V : Type} (p : V → V → ℤ) (hp : ∀ a b, p a b = - p b a) (u : V → ℤ) :
    (tri p hp u).pull (ed 2) = strip p hp := by
  have he : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  have h (a b : V × Fin 2) : triP p u (ed 2 a) (ed 2 b) = side 1 p a b := by
    rcases a with ⟨a,i⟩; rcases b with ⟨b,j⟩
    fin_cases i <;> fin_cases j <;> simp [triP, side, corr, SimplexCategory.δ, he]
  apply Coc.ext
  funext a b c
  simp only [tri, strip, Coc.pull, Coc.cob, h]

theorem tri₀ {V : Type} (p : V → V → ℤ) (hp : ∀ a b, p a b = - p b a) (u : V → ℤ) :
    (tri p hp u).pull (ed 0) = Coc.zero _ := by
  have h (a b : V × Fin 2) : triP p u (ed 0 a) (ed 0 b) = 0 := by
    rcases a with ⟨a,i⟩; rcases b with ⟨b,j⟩
    fin_cases i <;> fin_cases j <;> simp [triP, side, corr, SimplexCategory.δ]
  apply Coc.ext
  funext a b c
  simp only [tri, Coc.pull, Coc.cob, h, sub_self, add_zero, Coc.zero]

theorem tri₁ {V : Type} (p q : V → V → ℤ) (hp : ∀ a b, p a b = - p b a) (hq : ∀ a b, q a b = - q b a)
    (u : V → ℤ) (he : ∀ a b, p a b = q a b + u b - u a) : (tri p hp u).pull (ed 1) = strip q hq := by
  let t (a : V × Fin 2) : ℤ := if a.2 = 0 then u a.1 else 0
  have h (a b : V × Fin 2) : triP p u (ed 1 a) (ed 1 b) = side 1 q a b + t b - t a := by
    rcases a with ⟨a,i⟩; rcases b with ⟨b,j⟩
    fin_cases i <;> fin_cases j <;> simp [triP, side, corr, SimplexCategory.δ, t, he]
  apply Coc.ext
  funext a b c
  simp only [tri, strip, Coc.pull, Coc.cob, h]
  ring

set_option maxHeartbeats 1000000 in
theorem strip_class {k : SimplexCategory} (p q : Vert k → Vert k → ℤ) (hp : ∀ a b, p a b = - p b a) (hq : ∀ a b, q a b = - q b a)
    (v : Vert k → ℤ) (he : ∀ a b, p a b = q a b + v b - v a) :
    (u (P R k)).app (op (J 1)) (pk (prism (strip p hp))) = (u (P R k)).app (op (J 1)) (pk (prism (strip q hq))) := by
  let w : (P R k).obj (op (J 2)) := pk (prism (tri p hp v))
  let z : (P R k).obj (op (J 0)) := pk (zeroMap (D k ⊗ D (J 0)))
  let pack (c : Coc (Vert k × Fin 2)) : (P R k).obj (op (J 1)) := pk (prism c)
  have a (i : Fin 3) : (P R k).map (d i).op w = pack ((tri p hp v).pull (ed i)) := pk_right (d i) _
  have a₂ := (a 2).trans (congrArg pack (tri₂ p hp v))
  have a₁ := (a 1).trans (congrArg pack (tri₁ p q hp hq v he))
  have az : (P R k).map (s (0 : Fin 1)).op z = pack (Coc.zero _) := pk_right (s (0 : Fin 1)) _
  have hz := (a 0).trans ((congrArg pack (tri₀ p hp v)).trans az.symm)
  let cp := (u (P R k)).app (op (J 1))
  exact (congrArg (fun x => cp x) a₂.symm).trans ((replace_edge w z hz).trans (congrArg (fun x => cp x) a₁))

noncomputable def rep {k : SimplexCategory} (x : Coc (Vert k)) : (P R k).obj (op (J 1)) := pk (prism (strip (x.val 0) (x.skew 0)))

theorem stripEnds {k : SimplexCategory} (p : Vert k → Vert k → ℤ) (hp : ∀ a b, p a b = -p b a) (i : Fin 2) :
    (D k ◁ sd (d i)) ≫ prism (strip p hp) = CartesianMonoidalCategory.fst (D k) (D (J 0)) ≫ yp (if i = 1 then Coc.cob p hp else Coc.zero _) := by
  apply SSet.hom_ext
  intro k'
  apply ConcreteCategory.hom_ext
  rintro ⟨a,b⟩
  apply Coc.ext
  funext s t v
  have hb (j : Vert k'.unop) : b.down.toOrderHom j = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  change (strip p hp).val (a.down.toOrderHom s, (d i).toOrderHom (b.down.toOrderHom s))
    (a.down.toOrderHom t, (d i).toOrderHom (b.down.toOrderHom t))
    (a.down.toOrderHom v, (d i).toOrderHom (b.down.toOrderHom v)) =
     (if i = 1 then Coc.cob p hp else Coc.zero _).val (a.down.toOrderHom s) (a.down.toOrderHom t) (a.down.toOrderHom v)
  rw [hb s, hb t, hb v]
  fin_cases i <;> simp [strip, side, Coc.cob, Coc.zero, SimplexCategory.δ]

theorem endpoint {k : SimplexCategory} (x : Coc (Vert k)) (i : Fin 2) :
    (P R k).map (d i).op (rep x) = pk (CartesianMonoidalCategory.fst (D k) (D (J 0)) ≫ yp (if i = 1 then x else Coc.zero _)) := by
  unfold rep
  rw [pk_right, stripEnds, Coc.base]

set_option maxHeartbeats 1000000 in
noncomputable def al : R ⟶ partiallyCoherentArrows R where
  app k := ↾fun (x : Coc (Vert k.unop)) => (u (P R k.unop)).app (op (J 1)) (rep x)
  naturality k l f := by
    apply ConcreteCategory.hom_ext
    intro x
    change Coc (Vert k.unop) at x
    let F := (simplexPowers R).map f
    have h := congrArg (fun a : P R k.unop ⟶ (hoFunctor ⋙ nerveFunctor).obj (P R l.unop) => a.app (op (J 1)) (rep x)) (nerveAdjunction.unit.naturality F)
    change (u (P R l.unop)).app (op (J 1)) (F.app (op (J 1)) (rep x)) =
      ((hoFunctor ⋙ nerveFunctor).map F).app (op (J 1)) ((u (P R k.unop)).app (op (J 1)) (rep x)) at h
    change (u (P R l.unop)).app (op (J 1)) (rep (R.map f x)) = ((hoFunctor ⋙ nerveFunctor).map F).app (op (J 1)) ((u (P R k.unop)).app (op (J 1)) (rep x))
    refine Eq.trans ?_ h
    let g := f.unop.toOrderHom
    let p : Vert l.unop → Vert l.unop → ℤ := fun a b => x.val 0 (g a) (g b)
    let q : Vert l.unop → Vert l.unop → ℤ := fun a b => x.val (g 0) (g a) (g b)
    have hp : ∀ a b, p a b = - p b a := fun a b => x.skew 0 (g a) (g b)
    have hq : ∀ a b, q a b = - q b a := fun a b => x.skew (g 0) (g a) (g b)
    have he : ∀ a b, p a b = q a b + x.val 0 (g 0) (g b) - x.val 0 (g 0) (g a) := by
      intro a b
      have h := x.eqn 0 (g 0) (g a) (g b)
      dsimp [p,q]
      omega
    have step : F.app (op (J 1)) (rep x) = pk (prism (strip p hp)) := pk_left f.unop (prism (strip (x.val 0) (x.skew 0)))
    exact (strip_class p q hp hq _ he).symm.trans (congrArg (fun v : (P R l.unop).obj (op (J 1)) => (u (P R l.unop)).app (op (J 1)) v) step.symm)

theorem alEnds : HasEndpoints (𝟙 R) (zeroMap R) al := by
  intro n x
  constructor
  · exact ((u (P R (J n))).naturality_apply (d (1 : Fin 2)).op (rep x)).symm.trans
      (congrArg (fun v : (P R (J n)).obj (op (J 0)) => (u (P R (J n))).app (op (J 0)) v) (endpoint x 1))
  · exact ((u (P R (J n))).naturality_apply (d (0 : Fin 2)).op (rep x)).symm.trans
      (congrArg (fun v : (P R (J n)).obj (op (J 0)) => (u (P R (J n))).app (op (J 0)) v) (endpoint x 0))

abbrev B := D (J 2) ⊗ D (J 1)
def ev {a b m : SimplexCategory} (φ : D a ⊗ D b ⟶ R) (f : m ⟶ a) (g : m ⟶ b) : Coc (Vert m) := φ.app (op m) (e f, e g)
def num {a b : SimplexCategory} (φ : D a ⊗ D b ⟶ R) (f : J 2 ⟶ a) (g : J 2 ⟶ b) : ℤ := (ev φ f g).val 0 1 2

theorem evδ {a b : SimplexCategory} (φ : D a ⊗ D b ⟶ R) (f : J 3 ⟶ a) (g : J 3 ⟶ b) (i : Fin 4) :
    (ev φ f g).val (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) = num φ (d i ≫ f) (d i ≫ g) := by
  have h := φ.naturality_apply (d i).op ((e f, e g) : (D a ⊗ D b).obj (op (J 3)))
  change ev φ (d i ≫ f) (d i ≫ g) = (ev φ f g).pull (i.succAbove) at h
  exact congrArg (fun z : Coc (Fin 3) => z.val 0 1 2) h.symm

theorem tet {a b : SimplexCategory} (φ : D a ⊗ D b ⟶ R) (f : J 3 ⟶ a) (g : J 3 ⟶ b) :
    num φ (d (0 : Fin 4) ≫ f) (d (0 : Fin 4) ≫ g) - num φ (d (1 : Fin 4) ≫ f) (d (1 : Fin 4) ≫ g) +
    num φ (d (2 : Fin 4) ≫ f) (d (2 : Fin 4) ≫ g) - num φ (d (3 : Fin 4) ≫ f) (d (3 : Fin 4) ≫ g) = 0 := by
  simp only [← evδ]
  exact (ev φ f g).eqn 0 1 2 3

abbrev tt0 : J 3 ⟶ J 1 := SimplexCategory.Hom.mk ⟨![0,1,1,1], by decide⟩
abbrev tt1 : J 3 ⟶ J 1 := SimplexCategory.Hom.mk ⟨![0,0,1,1], by decide⟩
abbrev tt2 : J 3 ⟶ J 1 := SimplexCategory.Hom.mk ⟨![0,0,0,1], by decide⟩

theorem sides_num (φ : B ⟶ R) (i : Fin 3) (h : (sd (d i) ▷ D (J 1)) ≫ φ = zeroMap _)
    (f : J 2 ⟶ J 1) (g : J 2 ⟶ J 1) : num φ (f ≫ d i) g = 0 := congrArg (fun a => num a f g) h

theorem balance (φ : B ⟶ R) (h : ∀ i : Fin 3, (sd (d i) ▷ D (J 1)) ≫ φ = zeroMap _) :
    num φ (𝟙 _) ((J 2).const (J 1) 0) = num φ (𝟙 _) ((J 2).const (J 1) 1) := by
  have h0 := tet φ (s (0 : Fin 3)) tt0
  have h1 := tet φ (s (1 : Fin 3)) tt1
  have h2 := tet φ (s (2 : Fin 3)) tt2
  have f00 : d (0 : Fin 4) ≫ s (0 : Fin 3) = 𝟙 _ := by ext j; fin_cases j <;> rfl
  have f01 : d (1 : Fin 4) ≫ s (0 : Fin 3) = 𝟙 _ := by ext j; fin_cases j <;> rfl
  have f02 : d (2 : Fin 4) ≫ s (0 : Fin 3) = s (0 : Fin 2) ≫ d (1 : Fin 3) := by ext j; fin_cases j <;> rfl
  have f03 : d (3 : Fin 4) ≫ s (0 : Fin 3) = s (0 : Fin 2) ≫ d (2 : Fin 3) := by ext j; fin_cases j <;> rfl
  have f10 : d (0 : Fin 4) ≫ s (1 : Fin 3) = s (0 : Fin 2) ≫ d (0 : Fin 3) := by ext j; fin_cases j <;> rfl
  have f11 : d (1 : Fin 4) ≫ s (1 : Fin 3) = 𝟙 _ := by ext j; fin_cases j <;> rfl
  have f12 : d (2 : Fin 4) ≫ s (1 : Fin 3) = 𝟙 _ := by ext j; fin_cases j <;> rfl
  have f13 : d (3 : Fin 4) ≫ s (1 : Fin 3) = s (1 : Fin 2) ≫ d (2 : Fin 3) := by ext j; fin_cases j <;> rfl
  have f20 : d (0 : Fin 4) ≫ s (2 : Fin 3) = s (1 : Fin 2) ≫ d (0 : Fin 3) := by ext j; fin_cases j <;> rfl
  have f21 : d (1 : Fin 4) ≫ s (2 : Fin 3) = s (1 : Fin 2) ≫ d (1 : Fin 3) := by ext j; fin_cases j <;> rfl
  have f22 : d (2 : Fin 4) ≫ s (2 : Fin 3) = 𝟙 _ := by ext j; fin_cases j <;> rfl
  have f23 : d (3 : Fin 4) ≫ s (2 : Fin 3) = 𝟙 _ := by ext j; fin_cases j <;> rfl
  have t00 : d (0 : Fin 4) ≫ tt0 = (J 2).const (J 1) 1 := by ext j; fin_cases j <;> rfl
  have t11 : d (1 : Fin 4) ≫ tt1 = d (1 : Fin 4) ≫ tt0 := by ext j; fin_cases j <;> rfl
  have t22 : d (2 : Fin 4) ≫ tt2 = d (2 : Fin 4) ≫ tt1 := by ext j; fin_cases j <;> rfl
  have t23 : d (3 : Fin 4) ≫ tt2 = (J 2).const (J 1) 0 := by ext j; fin_cases j <;> rfl
  rw [f00, f01, f02, f03, t00, sides_num φ _ (h _), sides_num φ _ (h _)] at h0
  rw [f10, f11, f12, f13, t11, sides_num φ _ (h _), sides_num φ _ (h _)] at h1
  rw [f20, f21, f22, f23, t22, t23, sides_num φ _ (h _), sides_num φ _ (h _)] at h2
  omega

theorem zero_pow (φ : D (J 0) ⊗ D (J 1) ⟶ R) : φ = zeroMap _ := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  rintro ⟨a,b⟩
  let f : k.unop ⟶ J 1 := SSet.stdSimplex.objEquiv b
  let g : J 1 ⟶ J 0 := (J 1).const (J 0) 0
  have h := φ.naturality_apply f.op ((e g, e (𝟙 (J 1))) : (D (J 0) ⊗ D (J 1)).obj (op (J 1)))
  change φ.app k (e (f ≫ g), e (f ≫ 𝟙 _)) = R.map f.op (φ.app _ (e g, e (𝟙 _))) at h
  have ha : e (f ≫ g) = a := by
    apply SSet.stdSimplex.objEquiv.injective
    ext j
    exact congrArg Fin.val (@Subsingleton.elim (Fin 1) inferInstance _ _)
  have hb : e (f ≫ 𝟙 _) = b := by rw [Category.comp_id]; exact SSet.stdSimplex.objEquiv.symm_apply_apply b
  rw [ha, hb, (low 1 (by omega)).allEq (φ.app _ (e g, e (𝟙 (J 1)))) (Coc.zero _)] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem lift_left (β : R ⟶ coherentArrows R) {k l : SimplexCategory} (f : l ⟶ k) (x : Coc (Vert k)) :
    (sd f ▷ D (J 1)) ≫ un (β.app (op k) x) = un (β.app (op l) (R.map f.op x)) := by
  let t : (P R k).obj (op (J 1)) := β.app (op k) x
  let v : (P R l).obj (op (J 1)) := β.app (op l) (R.map f.op x)
  let vmap : (P R k).obj (op (J 1)) ⟶ (P R l).obj (op (J 1)) := ((simplexPowers R).map f.op).app (op (J 1))
  have hnat : v = vmap t := β.naturality_apply f.op x
  have hp : vmap (pk (un t)) = pk ((sd f ▷ D (J 1)) ≫ un t) := pk_left f (un t)
  have h' := hnat.trans ((congrArg (fun a : (P R k).obj (op (J 1)) => vmap a) (pk_un t).symm).trans hp)
  have hr := congrArg (fun a : (P R l).obj (op (J 1)) => un a) h'.symm
  simpa only [un_pk] using hr

theorem lift_sides (β : R ⟶ coherentArrows R) (x : Coc (Fin 3)) (i : Fin 3) :
    (sd (d i) ▷ D (J 1)) ≫ un (β.app (op (J 2)) x) = zeroMap _ := by
  let f : J 1 ⟶ J 0 := (J 1).const (J 0) 0
  let z : Coc (Fin 1) := Coc.zero _
  rw [lift_left, (low 1 (by omega)).allEq (R.map (d i).op x) (R.map f.op z), ← lift_left]
  rw [zero_pow (un (β.app (op (J 0)) z))]
  rfl

set_option maxHeartbeats 2000000 in
theorem lift_end (β : R ⟶ coherentArrows R) (x : Coc (Fin 3)) (h : β ≫ arrowClassMap R = al) (i : Fin 2) :
    (D (J 2) ◁ sd (d i)) ≫ un (β.app (op (J 2)) x) = CartesianMonoidalCategory.fst (D (J 2)) (D (J 0)) ≫ yp (if i = 1 then x else Coc.zero _) := by
  let t : (P R (J 2)).obj (op (J 1)) := β.app (op (J 2)) x
  have hc := congrArg (fun a : R ⟶ partiallyCoherentArrows R => a.app (op (J 2)) x) h
  change (u (P R (J 2))).app (op (J 1)) t = (u (P R (J 2))).app (op (J 1)) (rep x) at hc
  have hNat (z : (P R (J 2)).obj (op (J 1))) :
      (u (P R (J 2))).app (op (J 0)) ((P R (J 2)).map (d i).op z) =
        ((hoFunctor ⋙ nerveFunctor).obj (P R (J 2))).map (d i).op ((u (P R (J 2))).app (op (J 1)) z) :=
    (u (P R (J 2))).naturality_apply (d i).op z
  have he := (hNat t).trans ((congrArg (fun z => ((hoFunctor ⋙ nerveFunctor).obj (P R (J 2))).map (d i).op z) hc).trans (hNat (rep x)).symm)
  have hh := (unit_inj _ he).trans (endpoint x i)
  have hl : (P R (J 2)).map (d i).op t = pk ((D (J 2) ◁ sd (d i)) ≫ un t) := by
    simpa only [pk_un] using pk_right (d i) (un t)
  have hr := congrArg (fun v : (P R (J 2)).obj (op (J 0)) => un v) (hl.symm.trans hh)
  simpa only [un_pk] using hr

theorem num_end (φ : B ⟶ R) (i : Fin 2) (x : Coc (Fin 3))
    (h : (D (J 2) ◁ sd (d i)) ≫ φ = CartesianMonoidalCategory.fst (D (J 2)) (D (J 0)) ≫ yp x) :
    num φ (𝟙 _) ((J 2).const (J 1) ((d i).toOrderHom 0)) = x.val 0 1 2 :=
  congrArg (fun a => num a (𝟙 _) ((J 2).const (J 0) 0)) h

def genP (a b : Fin 3) : ℤ := (if a = 1 ∧ b = 2 then 1 else 0) - (if b = 1 ∧ a = 2 then 1 else 0)
def gen : Coc (Fin 3) := Coc.cob genP (by intro a b; unfold genP; ring)

end Trial

open Trial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260884.main) := by
  intro h
  obtain ⟨β,hβ⟩ := h R R qua (𝟙 R) (zeroMap R) al alEnds
  let φ := un (β.app (op (J 2)) gen)
  have h₀ := num_end φ 1 gen (lift_end β gen hβ 1)
  have h₁ := num_end φ 0 (Coc.zero _) (lift_end β gen hβ 0)
  change num φ (𝟙 _) ((J 2).const (J 1) 0) = 1 at h₀
  change num φ (𝟙 _) ((J 2).const (J 1) 1) = 0 at h₁
  have hb := balance φ (lift_sides β gen)
  exact (by decide : (1 : ℤ) ≠ 0) (h₀.symm.trans (hb.trans h₁))
