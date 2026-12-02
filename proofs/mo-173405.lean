import OMAStatements.S_mo_173405

open FirstOrder OMA.S_mo_173405
universe u
namespace OMA.Work
variable {M : Type u}

def get {n : ℕ} (v : Fin n → M) (i : ℕ) (h : i < n) : M := v ⟨i,h⟩
@[local simp] theorem gs {n : ℕ} (v : Fin n → M) (x : M) (i : ℕ) (h : i < n) :
    get (Fin.snoc v x) i (by omega) = get v i h :=
  Fin.snoc_castSucc (α := fun _ => M) x v ⟨i,h⟩
@[local simp] theorem gl {n : ℕ} (v : Fin n → M) (x : M) :
    get (Fin.snoc v x) n (Nat.lt_succ_self _) = x := Fin.snoc_last (α := fun _ => M) x v

variable [membershipLanguage.Structure M]

def mem (x y : M) : Prop := Language.Structure.RelMap membershipSymbol (fun i => if i.val = 0 then x else y)
abbrev R {n : ℕ} (p : Form n) (v : Fin n → M) : Prop := p.Realize (default : Empty → M) v

theorem rsat {p : Form 0} : (M ⊨ p) ↔ R p (default : Fin 0 → M) := Iff.rfl

@[local simp] theorem rmem {n : ℕ} (v : Fin n → M) {i j : ℕ} (hi : i < n) (hj : j < n) :
    R (fMem i j n) v ↔ mem (get v i hi) (get v j hj) := by
  simp only [fMem, dif_pos hi, dif_pos hj, mem, get, Language.BoundedFormula.Realize]
  apply Iff.of_eq
  congr 1
  funext k
  split <;> rfl

@[local simp] theorem req {n : ℕ} (v : Fin n → M) {i j : ℕ} (hi : i < n) (hj : j < n) :
    R (fEq i j n) v ↔ get v i hi = get v j hj := by
  simp [fEq, hi, hj, get, Language.BoundedFormula.Realize, Language.Term.realize]

@[local simp] theorem ra {n : ℕ} (p : ℕ → Expr) (v : Fin n → M) :
    R (fAll p n) v ↔ ∀ x, R (p n (n+1)) (Fin.snoc v x) := Iff.rfl
@[local simp] theorem re {n : ℕ} (p : ℕ → Expr) (v : Fin n → M) :
    R (fEx p n) v ↔ ∃ x, R (p n (n+1)) (Fin.snoc v x) := by simp [fEx]
@[local simp] theorem ras {n : ℕ} (p : Expr) (ps : List Expr) (v : Fin n → M) :
    R (fAnds (p :: ps) n) v ↔ R (p n) v ∧ R (fAnds ps n) v := by simp [fAnds]
@[local simp] theorem ros {n : ℕ} (p : Expr) (ps : List Expr) (v : Fin n → M) :
    R (fOrs (p :: ps) n) v ↔ R (p n) v ∨ R (fOrs ps n) v := by simp [fOrs]
@[local simp] theorem ras0 {n : ℕ} (v : Fin n → M) : R (fAnds [] n) v ↔ True := by simp [fAnds]
@[local simp] theorem ros0 {n : ℕ} (v : Fin n → M) : R (fOrs [] n) v ↔ False := by simp [fOrs]
@[local simp] theorem ri {n : ℕ} (p q : Expr) (v : Fin n → M) :
    R (fIff p q n) v ↔ (R (p n) v ↔ R (q n) v) := by simp [fIff, fAnd, fImp, iff_def]

abbrev Emp (x : M) := ∀ y, ¬ mem y x
abbrev Sub (x y : M) := ∀ z, mem z x → mem z y
abbrev Tr (x : M) := ∀ y, mem y x → Sub y x
abbrev UP (x y p : M) := ∀ z, mem z p ↔ z = x ∨ z = y
abbrev OP (x y p : M) := ∃ s t, UP x x s ∧ UP x y t ∧ UP s t p
abbrev Val (g x y : M) := ∃ p, mem p g ∧ OP x y p
abbrev Graph (g d : M) :=
  (∀ p, mem p g → ∃ x, mem x d ∧ ∃ y, OP x y p) ∧
  (∀ x, mem x d → ∃ y, Val g x y ∧ ∀ z, Val g x z → z = y)
abbrev Succ (x y : M) := mem x y ∧ Sub x y ∧ ∀ z, mem z y → mem z x ∨ z = x
abbrev Ord (x : M) := Tr x ∧ (∀ y, mem y x → Tr y) ∧
  ∀ y, mem y x → ∀ z, mem z x → y = z ∨ mem y z ∨ mem z y

@[local simp] theorem remp {n : ℕ} (v : Fin n → M) {i : ℕ} (hi : i < n) :
    R (emptyF i n) v ↔ Emp (get v i hi) := by simp (disch := omega) [emptyF, fNot]
@[local simp] theorem rsub {n : ℕ} (v : Fin n → M) {i j : ℕ} (hi : i < n) (hj : j < n) :
    R (subsetF i j n) v ↔ Sub (get v i hi) (get v j hj) := by
  simp (disch := omega) [subsetF, fAllIn, fImp]
@[local simp] theorem rtr {n : ℕ} (v : Fin n → M) {i : ℕ} (hi : i < n) :
    R (transitiveF i n) v ↔ Tr (get v i hi) := by simp (disch := omega) [transitiveF, fAllIn, fImp]
@[local simp] theorem rup {n : ℕ} (v : Fin n → M) {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    R (unorderedPairF i j k n) v ↔ UP (get v i hi) (get v j hj) (get v k hk) := by
  simp (disch := omega) [unorderedPairF, fOr]
@[local simp] theorem rop {n : ℕ} (v : Fin n → M) {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    R (orderedPairF i j k n) v ↔ OP (get v i hi) (get v j hj) (get v k hk) := by
  simp (disch := omega) [orderedPairF, OP]
@[local simp] theorem rv {n : ℕ} (v : Fin n → M) {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    R (valueF i j k n) v ↔ Val (get v i hi) (get v j hj) (get v k hk) := by
  simp (disch := omega) [valueF, fExIn, fAnd]
@[local simp] theorem rg {n : ℕ} (v : Fin n → M) {i j : ℕ} (hi : i < n) (hj : j < n) :
    R (functionOnF i j n) v ↔ Graph (get v i hi) (get v j hj) := by
  simp (disch := omega) [functionOnF, fAllIn, fExIn, fAnd, fImp]
@[local simp] theorem rs {n : ℕ} (v : Fin n → M) {i j : ℕ} (hi : i < n) (hj : j < n) :
    R (successorF i j n) v ↔ Succ (get v i hi) (get v j hj) := by
  simp (disch := omega) [successorF, fAllIn, fImp, fOr]
@[local simp] theorem rord {n : ℕ} (v : Fin n → M) {i : ℕ} (hi : i < n) :
    R (ordinalF i n) v ↔ Ord (get v i hi) := by simp (disch := omega) [ordinalF, fAllIn, fImp]

def Clause (g i a : M) : Prop :=
  (Emp i → Emp a) ∧
  (∀ j, mem j i → Succ j i → ∀ b, Val g j b → ∀ x, mem x a → Sub x b) ∧
  ((¬ Emp i) ∧ (¬ ∃ j, mem j i ∧ Succ j i) → ∀ x, mem x a →
    ∃ j, mem j i ∧ ∃ b, Val g j b ∧ mem x b)

theorem rds {n : ℕ} (v : Fin n → M) {w i j : ℕ} (hi : i < n) (hj : j < n)
    (h : R (definableSubsetF w i j n) v) : Sub (get v j hj) (get v i hi) := by
  apply (rsub v hj hi).mp
  exact (Language.BoundedFormula.realize_inf.mp h).1

theorem rcl {n : ℕ} (v : Fin n → M) {w g i a : ℕ} (hg : g < n) (hi : i < n) (ha : a < n)
    (h : R (levelClauseF w g i a n) v) : Clause (get v g hg) (get v i hi) (get v a ha) := by
  simp (disch := omega) only [levelClauseF, fAllIn, fExIn, fImp, fAnd, fNot,
    ras, ras0, ra, re, ri, Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_inf,
    Language.BoundedFormula.realize_imp, remp, rs, rmem, rv, gs, gl, and_true] at h
  refine ⟨h.1, ?_, fun hl x hx => (h.2.2 hl x).1 hx⟩
  intro j hj hsucc b hb x hx
  have hh := (h.2.1 j hj hsucc b hb x).1 hx
  simpa (disch := omega) only [gs, gl] using rds _ (by omega) (by omega) hh

def Segments (M : Type u) [membershipLanguage.Structure M] : Prop :=
  ∀ x : M, ∃ a d g b, Ord a ∧ Succ a d ∧ Graph g d ∧
    (∀ i, mem i d → ∀ c, Val g i c → Clause g i c) ∧ Val g a b ∧ mem x b

theorem segments (h : M ⊨ vEqualsL) : Segments M := by
  have h := rsat.mp h
  simp (disch := omega) only [vEqualsL, ra, re, ras, ras0, fAllIn, fImp,
    Language.BoundedFormula.realize_imp, rord, rs, rg, rv, rmem, gs, gl, and_true] at h
  intro x
  obtain ⟨w,a,d,g,b,_,ho,hs,hg,hlev,hval,hx⟩ := h x
  refine ⟨a,d,g,b,ho,hs,hg,?_,hval,hx⟩
  intro i hi c hc
  have hh := hlev i hi c hc
  simpa (disch := omega) only [gs, gl] using rcl _ (by omega) (by omega) (by omega) hh

theorem rprefix {n : ℕ} (p : Form n) (v : Fin n → M)
    (h : M ⊨ closePrefix n p) : R p v := by
  induction n with
  | zero =>
      rw [show v = default from Subsingleton.elim _ _]
      exact rsat.mp h
  | succ n ih =>
      have ha : R p.all (Fin.init v) := ih p.all (Fin.init v) h
      have hv := Language.BoundedFormula.realize_all.mp ha (v (Fin.last n))
      simpa only [Fin.snoc_init_self] using hv

@[local simp] theorem rlift {n : ℕ} (p : Form (n+1)) (v : Fin n → M) (a t x : M) :
    R (p.liftAt 2 n) (Fin.snoc (Fin.snoc (Fin.snoc v a) t) x) ↔ R p (Fin.snoc v x) := by
  refine (Language.BoundedFormula.realize_liftAt (n' := 2) (m := n) (φ := p) (by omega)).trans ?_
  suffices (Fin.snoc (Fin.snoc (Fin.snoc v a) t) x ∘ fun (i : Fin (n+1)) =>
      if i.val < n then i.castAdd 2 else i.addNat 2) = Fin.snoc v x by rw [this]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.val_last, lt_irrefl, if_false]
    rw [show (Fin.last n).addNat 2 = Fin.last (n+2) from rfl, Fin.snoc_last, Fin.snoc_last]
  · simp only [Function.comp_apply, Fin.val_castSucc, j.isLt, if_true]
    change (Fin.snoc (Fin.snoc (Fin.snoc v a) t) x : Fin (n+3) → M) j.castSucc.castSucc.castSucc =
      (Fin.snoc v x : Fin (n+1) → M) j.castSucc
    simp

theorem rsep {n : ℕ} (p : Form (n+1)) (v : Fin n → M) (a : M)
    (h : M ⊨ separationSentence p) :
    ∃ t, ∀ x, mem x t ↔ mem x a ∧ R p (Fin.snoc v x) := by
  unfold separationSentence at h
  have hh := rprefix _ v h
  simp (disch := omega) [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_ex,
    Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_imp] at hh
  obtain ⟨t,ht⟩ := hh a
  exact ⟨t,fun x => ⟨(ht x).1, fun hx => (ht x).2 hx.1 hx.2⟩⟩

theorem dm {n i j : ℕ} (hi : i < n) (hj : j < n) : deltaZero (fMem i j n) := by
  intro C hf he hm hi' hq
  simpa only [fMem, dif_pos hi, dif_pos hj] using hm n (fun k =>
    if k.val = 0 then .var (.inr ⟨i,hi⟩) else .var (.inr ⟨j,hj⟩))
theorem de {n i j : ℕ} (hi : i < n) (hj : j < n) : deltaZero (fEq i j n) := by
  intro C hf he hm hi' hq
  simpa only [fEq, dif_pos hi, dif_pos hj] using he n (.var (.inr ⟨i,hi⟩)) (.var (.inr ⟨j,hj⟩))
theorem da {n : ℕ} {p q : Expr} (hp : deltaZero (p n)) (hq : deltaZero (q n)) : deltaZero (fAnd p q n) := by
  intro C hf he hm hi ha
  exact hi n _ _ (hi n _ _ (hp C hf he hm hi ha) (hi n _ _ (hq C hf he hm hi ha) (hf n))) (hf n)
theorem dor {n : ℕ} {p q : Expr} (hp : deltaZero (p n)) (hq : deltaZero (q n)) : deltaZero (fOr p q n) := by
  intro C hf he hm hi ha
  exact hi n _ _ (hi n _ _ (hp C hf he hm hi ha) (hf n)) (hq C hf he hm hi ha)
theorem dall {n i : ℕ} {p : ℕ → Expr} (h : i < n) (hp : deltaZero (p n (n+1))) : deltaZero (fAllIn i p n) := by
  intro C hf he hm hi ha
  exact ha n ⟨i,h⟩ _ (hp C hf he hm hi ha)

def bx (i : ℕ) (p : ℕ → Expr) : Expr := fNot (fAllIn i fun j => fNot (p j))

theorem dex {n i : ℕ} {p : ℕ → Expr} (h : i < n) (hp : deltaZero (p n (n+1))) : deltaZero (bx i p n) := by
  intro C hf he hm hi ha
  exact hi n _ _ (ha n ⟨i,h⟩ _ (hi (n+1) _ _ (hp C hf he hm hi ha) (hf (n+1)))) (hf n)

@[local simp] theorem rbx {n : ℕ} (i : ℕ) (p : ℕ → Expr) (v : Fin n → M) :
    R (bx i p n) v ↔ ∃ x, R (fMem n i (n+1)) (Fin.snoc v x) ∧ R (p n (n+1)) (Fin.snoc v x) := by
  simp [bx, fNot, fAllIn, fImp, not_forall]

def bUP (i j p : ℕ) : Expr := fAnd (fMem i p) (fAnd (fMem j p) (fAllIn p fun z => fOr (fEq z i) (fEq z j)))
def bOP (i j p : ℕ) : Expr := bx p fun s => bx p fun t => fAnd (bUP i i s) (fAnd (bUP i j t) (bUP s t p))
def occursF : Form 3 := (bx 0 fun p => bx p fun t => bx t fun b => fAnd (bOP 2 b p) (fMem 1 b)) 3

theorem occurs_delta : deltaZero occursF := by
  unfold occursF bOP bUP
  repeat first | apply dex | apply dall | apply da | apply dor | apply dm | apply de | omega

theorem up_iff (i j p : M) : UP i j p ↔ mem i p ∧ mem j p ∧ ∀ z, mem z p → z = i ∨ z = j := by
  constructor
  · intro h
    exact ⟨(h i).2 (Or.inl rfl), (h j).2 (Or.inr rfl), fun z => (h z).1⟩
  · rintro ⟨hi,hj,h⟩ z
    refine ⟨h z, ?_⟩
    rintro (rfl | rfl) <;> assumption

@[local simp] theorem rbup {n : ℕ} (v : Fin n → M) {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    R (bUP i j k n) v ↔ UP (get v i hi) (get v j hj) (get v k hk) := by
  simp (disch := omega) [bUP, fAnd, fAllIn, fImp, fOr, up_iff]

@[local simp] theorem rbop {n : ℕ} (v : Fin n → M) {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    R (bOP i j k n) v ↔ OP (get v i hi) (get v j hj) (get v k hk) := by
  simp (disch := omega) [bOP, fAnd]
  constructor
  · rintro ⟨s,_,t,_,hs,ht,hp⟩
    exact ⟨s,t,hs,ht,hp⟩
  · rintro ⟨s,t,hs,ht,hp⟩
    exact ⟨s,(hp s).2 (Or.inl rfl),t,(hp t).2 (Or.inr rfl),hs,ht,hp⟩

abbrev emptyTuple : Fin 0 → M := default
abbrev params (g x : M) : Fin 2 → M := Fin.snoc (Fin.snoc emptyTuple g) x

theorem roccurs (g x i : M) : R occursF (Fin.snoc (params g x) i) ↔ ∃ b, Val g i b ∧ mem x b := by
  simp (disch := omega) [occursF, params, fAnd]
  constructor
  · rintro ⟨p,hp,t,_,b,_,hop,hx⟩
    exact ⟨b,⟨p,hp,hop⟩,hx⟩
  · rintro ⟨b,⟨p,hp,s,t,hs,ht,hst⟩,hx⟩
    exact ⟨p,hp,t,(hst t).2 (Or.inr rfl),b,(ht b).2 (Or.inr rfl),⟨s,t,hs,ht,hst⟩,hx⟩

def unionAx : Form 0 := (fAll fun a => fEx fun b => fAll fun x =>
  fIff (fMem x b) (fExIn a fun y => fMem x y)) 0
def regularAx : Form 0 := (fAll fun a => fImp (fNot (emptyF a))
  (fExIn a fun x => fAllIn x fun y => fNot (fMem y a))) 0

theorem unions (h : M ⊨ baseTheory) : ∀ a : M, ∃ b, ∀ z, mem z b ↔ ∃ y, mem y a ∧ mem z y := by
  have hh := rsat.mp (h.realize_of_mem unionAx (by simp [baseTheory, unionAx]))
  simpa (disch := omega) [unionAx, fExIn, fAnd] using hh

theorem regular (h : M ⊨ baseTheory) : ∀ a : M, ¬ Emp a → ∃ x, mem x a ∧ ∀ y, mem y x → ¬ mem y a := by
  have hh := rsat.mp (h.realize_of_mem regularAx (by simp [baseTheory, regularAx]))
  simpa (disch := omega) [regularAx, fExIn, fAllIn, fAnd, fNot, fImp] using hh

abbrev Leaf (g b : M) := ∃ p, mem p g ∧ ∃ t, mem t p ∧ mem b t

theorem val_leaf {g i b : M} (h : Val g i b) : Leaf g i ∧ Leaf g b := by
  obtain ⟨p,hp,_,t,_,ht,hst⟩ := h
  have htp := (hst t).2 (Or.inr rfl)
  exact ⟨⟨p,hp,t,htp,(ht i).2 (Or.inl rfl)⟩,⟨p,hp,t,htp,(ht b).2 (Or.inr rfl)⟩⟩

theorem triple_union (h : M ⊨ baseTheory) (g : M) : ∃ T, ∀ x, mem x T ↔ ∃ b, Leaf g b ∧ mem x b := by
  obtain ⟨u,hu⟩ := unions h g
  obtain ⟨v,hv⟩ := unions h u
  obtain ⟨T,hT⟩ := unions h v
  refine ⟨T,fun x => ?_⟩
  simp only [hT,hv,hu,Leaf]
  constructor
  · rintro ⟨b,⟨t,⟨p,hp,ht⟩,hb⟩,hx⟩
    exact ⟨b,⟨p,hp,t,ht,hb⟩,hx⟩
  · rintro ⟨b,⟨p,hp,t,ht,hb⟩,hx⟩
    exact ⟨b,⟨t,⟨p,hp,ht⟩,hb⟩,hx⟩

abbrev Sep (M : Type u) [membershipLanguage.Structure M] :=
  ∀ (n : ℕ) (p : Form (n+1)), deltaZero p → M ⊨ separationSentence p

theorem minimal_index (h : M ⊨ baseTheory) (hs : Sep M) {g d x i b : M}
    (hi : mem i d) (hb : Val g i b) (hx : mem x b) :
    ∃ j, mem j d ∧ (∃ c, Val g j c ∧ mem x c) ∧ ∀ k, mem k j → mem k d → ¬ ∃ c, Val g k c ∧ mem x c := by
  obtain ⟨s,hs'⟩ := rsep occursF (params g x) d (hs 2 occursF occurs_delta)
  simp only [roccurs] at hs'
  obtain ⟨j,hj,hmin⟩ := regular h s (fun he => he i ((hs' i).2 ⟨hi,b,hb,hx⟩))
  exact ⟨j,(hs' j).1 hj |>.1,(hs' j).1 hj |>.2,fun k hk hkd hkc => hmin k hk ((hs' k).2 ⟨hkd,hkc⟩)⟩

theorem containment (h : M ⊨ baseTheory) (hs : Sep M) (hl : M ⊨ vEqualsL) :
    ∀ x : M, ∃ T, Tr T ∧ mem x T := by
  classical
  intro x
  obtain ⟨a,d,g,b,ho,hd,hg,hcl,hb,hxb⟩ := segments hl x
  obtain ⟨T,hT⟩ := triple_union h g
  have indexTr : ∀ i, mem i d → Tr i := by
    intro i hi
    rcases hd.2.2 i hi with hia | rfl
    · exact ho.2.1 i hia
    · exact ho.1
  have dTr : Tr d := by
    intro i hi j hj
    rcases hd.2.2 i hi with hia | rfl
    · exact hd.2.1 j (ho.1 i hia j hj)
    · exact hd.2.1 j hj
  refine ⟨T,?_,(hT x).2 ⟨b,(val_leaf hb).2,hxb⟩⟩
  intro y hy z hz
  obtain ⟨v,⟨p,hp,t,htp,hvt⟩,hyv⟩ := (hT y).1 hy
  obtain ⟨i,hi,c,s,q,hsi,hqi,hsq⟩ := hg.1 p hp
  have hv : Val g i c := ⟨p,hp,s,q,hsi,hqi,hsq⟩
  have index_case (e : v = i) : mem z T := by
    exact (hT z).2 ⟨i,(val_leaf hv).1,indexTr i hi y (e ▸ hyv) z hz⟩
  have level_case : ∀ {j e}, mem j d → Val g j e → mem y e → mem z T := by
    intro j e hj he hye
    obtain ⟨k,hk,⟨f,hf,hyf⟩,hmin⟩ := minimal_index h hs hj he hye
    have hkc := hcl k hk f hf
    have hne : ¬ Emp k := fun hk0 => hkc.1 hk0 y hyf
    by_cases hsucc : ∃ l, mem l k ∧ Succ l k
    · obtain ⟨l,hlk,hlk'⟩ := hsucc
      obtain ⟨b',hb',_⟩ := hg.2 l (dTr k hk l hlk)
      exact (hT z).2 ⟨b',(val_leaf hb').2,hkc.2.1 l hlk hlk' b' hb' y hyf z hz⟩
    · obtain ⟨l,hlk,b',hb',hyb'⟩ := hkc.2.2 ⟨hne,hsucc⟩ y hyf
      exact (hmin l hlk (dTr k hk l hlk) ⟨b',hb',hyb'⟩).elim
  rcases (hsq t).1 htp with hts | htq
  · exact index_case (((hsi v).1 (hts ▸ hvt)).elim id id)
  · rcases (hqi v).1 (htq ▸ hvt) with hvi | hvc
    · exact index_case hvi
    · exact level_case hi hv (hvc ▸ hyv)

def meetF : Form 2 := (fAll fun t => fImp (fAnd (transitiveF t) (subsetF 0 t)) (fMem 1 t)) 2

theorem rmeet (x z : M) : R meetF (Fin.snoc (Fin.snoc emptyTuple x) z) ↔
    ∀ t, Tr t → Sub x t → mem z t := by
  simp (disch := omega) [meetF, fImp, fAnd, and_imp]

theorem closure (hz : M ⊨ zermelo) (hc : ∀ x : M, ∃ t, Tr t ∧ mem x t) : M ⊨ transitiveClosureF 0 := by
  apply rsat.mpr
  simp (disch := omega) [transitiveClosureF, fAnd, fImp, and_imp]
  intro x
  obtain ⟨T,hT,hxT⟩ := hc x
  have hSep : M ⊨ separationSentence meetF := hz.realize_of_mem _ (Or.inr ⟨1,meetF,rfl⟩)
  obtain ⟨r,hr⟩ := rsep meetF (Fin.snoc emptyTuple x) T hSep
  simp only [rmeet] at hr
  refine ⟨r,?_,?_,?_⟩
  · intro y hy z hz
    obtain ⟨hyT,hyall⟩ := (hr y).1 hy
    exact (hr z).2 ⟨hT y hyT z hz,fun u hu hxu => hu y (hyall u hu hxu) z hz⟩
  · intro z hz
    exact (hr z).2 ⟨hT x hxT z hz,fun u _ hxu => hxu z hz⟩
  · intro u hu hxu z hz
    exact (hr z).1 hz |>.2 u hu hxu

theorem rcontainment : (M ⊨ transitiveContainmentF 0) ↔ ∀ x : M, ∃ T, Tr T ∧ mem x T := by
  rw [rsat]
  simp (disch := omega) [transitiveContainmentF, fAnd]

theorem noModel {T : membershipLanguage.Theory} {p : Expr}
    (h : ∀ (M : Type) [membershipLanguage.Structure M], M ⊨ vEqualsL → M ⊨ T → M ⊨ p 0) :
    ¬ (insert (fNot p 0) (insert vEqualsL T)).IsSatisfiable := by
  rintro ⟨N⟩
  have hn : (N : Type) ⊨ insert (fNot p 0) (insert vEqualsL T) := inferInstance
  obtain ⟨hnot,hL,hT⟩ := (Language.Theory.model_insert_iff.mp hn).imp_right Language.Theory.model_insert_iff.mp
  exact (Language.Sentence.realize_not _).mp hnot (h N hL hT)

end OMA.Work

open OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_173405.main := by
  constructor
  · apply noModel
    intro M inst hl hz
    exact closure hz (containment (hz.mono Set.subset_union_left)
      (fun n p _ => hz.realize_of_mem _ (Or.inr ⟨n,p,rfl⟩)) hl)
  · apply noModel
    intro M inst hl hz
    apply rcontainment.mpr
    exact containment (hz.mono (fun _ h => Set.mem_insert_of_mem _ (Or.inl h)))
      (fun n p hd => hz.realize_of_mem _ (Set.mem_insert_of_mem _ (Or.inr ⟨n,p,hd,rfl⟩))) hl