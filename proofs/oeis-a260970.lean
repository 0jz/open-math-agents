import OMAStatements.S_oeis_a260970
import Mathlib.Tactic.Eval

namespace OMA
open S_oeis_a260970

def lo : (n : ℕ) → Form n → Set (Form (n-1))
  | 0, _ => ∅
  | _+1, x => x.1

def ro : (n : ℕ) → Form n → Set (Form (n-1))
  | 0, _ => ∅
  | _+1, x => x.2

lemma fle {m n : ℕ} {x : Form m} {y : Form n} : formLE m n x y ↔
    (∀ a ∈ lo m x, ¬ formLE n (m-1) y a) ∧ (∀ b ∈ ro n y, ¬ formLE (n-1) m b x) := by
  cases m <;> cases n <;> simp [formLE, lo, ro]

lemma poslo {m : ℕ} {x : Form m} {a} (ha : a ∈ lo m x) : 0 < m := by
  cases m <;> simp_all [lo]

lemma posro {m : ℕ} {x : Form m} {a} (ha : a ∈ ro m x) : 0 < m := by
  cases m <;> simp_all [ro]

lemma flrefl (n : ℕ) (x : Form n) : formLE n n x x := by
  induction n with
  | zero => simp [formLE]
  | succ n ih =>
    refine fle.mpr ⟨?_, ?_⟩
    · intro a ha h
      exact (fle.mp h).1 a ha (ih a)
    · intro b hb h
      exact (fle.mp h).2 b hb (ih b)

lemma flmono {n : ℕ} {x y : Form n} (hl : lo n x ⊆ lo n y) (hr : ro n y ⊆ ro n x) : formLE n n x y :=
  fle.mpr ⟨fun a ha h => (fle.mp h).1 a (hl ha) (flrefl _ a), fun b hb h => (fle.mp h).2 b (hr hb) (flrefl _ b)⟩

lemma fltrans {m n k : ℕ} {x : Form m} {y : Form n} {z : Form k}
    (hxy : formLE m n x y) (hyz : formLE n k y z) : formLE m k x z := by
  suffices aux : ∀ s m n k, m+n+k = s → ∀ (x : Form m) (y : Form n) (z : Form k),
      formLE m n x y → formLE n k y z → formLE m k x z by
    exact aux _ _ _ _ rfl x y z hxy hyz
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m n k hs x y z hxy hyz
    refine fle.mpr ⟨?_, ?_⟩
    · intro a ha hza
      have pm := poslo ha
      apply (fle.mp hxy).1 a ha
      refine fle.mpr ⟨?_, ?_⟩
      · intro b hb hab
        have pn := poslo hb
        exact (fle.mp hyz).1 b hb (ih _ (by omega) _ _ _ rfl _ _ _ hza hab)
      · intro b hb hby
        have pa := posro hb
        exact (fle.mp hza).2 b hb (ih _ (by omega) _ _ _ rfl _ _ _ hby hyz)
    · intro a ha hax
      have pk := posro ha
      apply (fle.mp hyz).2 a ha
      refine fle.mpr ⟨?_, ?_⟩
      · intro b hb hyb
        have pa := poslo hb
        exact (fle.mp hax).1 b hb (ih _ (by omega) _ _ _ rfl _ _ _ hxy hyb)
      · intro b hb hba
        have pn := posro hb
        exact (fle.mp hxy).2 b hb (ih _ (by omega) _ _ _ rfl _ _ _ hba hax)

def qset (n : ℕ) : Setoid (HTForm n) where
  r := gameEquiv n
  iseqv := ⟨fun _ => ⟨flrefl _ _, flrefl _ _⟩, fun h => ⟨h.2,h.1⟩,
    fun h k => ⟨fltrans h.1 k.1, fltrans k.2 h.2⟩⟩

lemma qeq {n} {x y : HTForm n} (h : Quot.mk (gameEquiv n) x = Quot.mk (gameEquiv n) y) : gameEquiv n x y :=
  @Quotient.exact _ (qset n) _ _ h

lemma qle {n} {x y : HTForm n} (h : gameLE n (Quot.mk (gameEquiv n) x) (Quot.mk (gameEquiv n) y)) :
    formLE n n x.val y.val := by
  obtain ⟨a,b,ha,hb,hab⟩ := h
  exact fltrans (qeq ha).2 (fltrans hab (qeq hb).1)

structure Layer where
  moves : Array (Nat × Nat)
  left : Array Nat
  right : Array Nat
  up : Array Nat
  dn : Array Nat

def testAgainst (p : Layer) (l r : Nat) : Nat × Nat := Id.run do
  let mut d := 0
  let mut u := 0
  for k in [:p.moves.size] do
    let (ll,rr) := p.moves[k]!
    if (ll &&& u) == 0 && (r &&& p.dn[k]!) == 0 then d := d ||| (1 <<< k)
    if (rr &&& d) == 0 && (l &&& p.up[k]!) == 0 then u := u ||| (1 <<< k)
  return (d,u)

def sat (p : Layer) (l r : Nat) : Nat × Nat :=
  let (d,u) := testAgainst p l r
  ((p.left.findIdx (fun a => (a &&& u) != 0)) - 1,
    (p.right.findIdx (fun a => (a &&& d) != 0)) - 1)

def step (p : Layer) : Layer := Id.run do
  let w := p.left.size
  let mut idx := Array.replicate (w*w) false
  let mut ml := Array.replicate (w*w) w
  let mut mr := Array.replicate (w*w) w
  let mut coords := #[]
  let mut moves := p.moves
  for (l,r) in p.moves do
    let (a,b) := sat p l r
    idx := idx.set! (a*w+b) true
    coords := coords.push (a,b)
  for i in [:w] do
    for j in [:w] do
      let (a,b) := sat p p.left[i]! p.right[j]!
      let key := a*w+b
      if !idx[key]! then
        idx := idx.set! key true
        coords := coords.push (a,b)
        moves := moves.push (p.left[i]!,p.right[j]!)
      ml := ml.set! key (min i ml[key]!)
      mr := mr.set! key (min j mr[key]!)
  let mut up := #[]
  let mut dn := #[]
  for (a,b) in coords do
    let mut u := 0
    let mut d := 0
    for k in [:coords.size] do
      let (x,y) := coords[k]!
      if a ≤ x && y ≤ b then u := u ||| (1 <<< k)
      if x ≤ a && b ≤ y then d := d ||| (1 <<< k)
    up := up.push u
    dn := dn.push d
  let mut ls := #[0]
  let mut rs := #[0]
  for k in [:coords.size] do
    let (a,b) := coords[k]!
    let mut l := dn[k]!
    let mut r := up[k]!
    for j in [:p.moves.size] do
      if p.left[ml[a*w+b]!]!.testBit j then l := l ||| dn[j]!
      if p.right[mr[a*w+b]!]!.testBit j then r := r ||| up[j]!
    ls := ls.push l
    rs := rs.push r
  return ⟨moves, ls.qsort (· ≤ ·), rs.qsort (· ≤ ·), up, dn⟩

def gen : Layer := step (step (step ⟨#[(0,0)], #[0,1], #[0,1], #[1], #[1]⟩))

abbrev Code := Nat × Nat × Nat × Nat × Nat × Nat

def mkbase (p : Layer) : List Code := (List.range p.moves.size).map fun i =>
  ⟨i, if i < 1 then 0 else if i < 4 then 1 else if i < 18 then 2 else 3,
    p.moves[i]!.1, p.moves[i]!.2, p.up[i]!, p.dn[i]!⟩

def bisect (ok : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | f+1, l, r => if r ≤ l then l else
    let m := (l+r)/2
    if ok m then bisect ok f l m else bisect ok f (m+1) r

abbrev Edge := Nat × Code × Code

def mkedges (p : Layer) (left : Bool) : List Edge := (List.range 176).map fun i =>
  let cs := if left then p.left else p.right
  let wit := (cs[i+1]! - cs[i]!).log2
  let pair := fun j => if left then (cs[i]!,p.right[j]!) else (p.left[j]!,cs[i]!)
  let j := bisect (fun j =>
    let (d,u) := testAgainst p (pair j).1 (pair j).2
    (if left then u else d).testBit wit) 9 0 176
  let (l,r) := pair j
  let (d,u) := testAgainst p l r
  ⟨j, (mkbase p)[wit]!, ⟨0,4,l,r,u,d⟩⟩

set_option maxHeartbeats 0 in
def base : List Code := eval% (mkbase gen)
set_option maxHeartbeats 0 in
def leftEdge : List Edge := eval% (mkedges gen true)
set_option maxHeartbeats 0 in
def rightEdge : List Edge := eval% (mkedges gen false)
set_option maxHeartbeats 0 in
def leftMasks : List Nat := eval% gen.left.toList
set_option maxHeartbeats 0 in
def rightMasks : List Nat := eval% gen.right.toList

def cl (x : Code) := x.2.2.1 % 2^176
def cr (x : Code) := x.2.2.2.1 % 2^176
def cu (x : Code) := x.2.2.2.2.1
def cd (x : Code) := x.2.2.2.2.2
def ch (x : Code) := x.2.1

def compatible (x y : Code) : Bool := (cl x &&& cu y == 0) && (cr y &&& cd x == 0)

def checkAgainst (x : Code) : Bool := base.all fun y =>
  ((cu x).testBit y.1 == compatible x y) && ((cd x).testBit y.1 == compatible y x)

def ssub (a b : Nat) : Bool := (a &&& b == a)

def checkMove (x y : Code) : Bool :=
  (if (cl x).testBit y.1 then ch y < ch x && ssub (cl y) (cl x) else true) &&
  (if (cr x).testBit y.1 then ch y < ch x && ssub (cr y) (cr x) else true)

def checkMask (b : Bool) (m : Nat) : Bool := base.all fun y =>
  if m.testBit y.1 then ssub (if b then cl y else cr y) m else true

def lm (i : Nat) := leftMasks[i]!
def rm (j : Nat) := rightMasks[j]!
def ew (b : Bool) (i : Nat) := (if b then leftEdge else rightEdge)[i]!

def testEdge (b : Bool) (i : Nat) : Bool :=
  let e := ew b i
  let m := if b then lm (i+1) else rm (i+1)
  let x := e.2.2
  let y := e.2.1
  base.contains y && m.testBit y.1 && (if b then compatible x y else compatible y x) &&
    ch x == 4 && cl x == lm (if b then i else e.1) && cr x == rm (if b then e.1 else i)

def allowed (i j : Nat) : Bool := (ew true i).1 ≤ j && (ew false j).1 ≤ i

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma checks : base.all (fun x => ch x ≤ 3 && base.all (checkMove x)) = true ∧
  base.all checkAgainst = true ∧ (leftEdge.map (fun e => e.2.2)).all checkAgainst = true ∧
  (rightEdge.map (fun e => e.2.2)).all checkAgainst = true ∧
  leftMasks.all (checkMask true) = true ∧ rightMasks.all (checkMask false) = true ∧
  (List.range 176).all (fun i => ssub (lm i) (lm (i+1)) && ssub (rm i) (rm (i+1))) = true ∧
  (List.range 176).all (fun i => testEdge true i && testEdge false i) = true ∧
  base.map Prod.fst = List.range 176 ∧ leftMasks.length = 177 ∧ rightMasks.length = 177 ∧
  leftEdge.length = 176 ∧ rightEdge.length = 176 ∧
  leftMasks.all (fun m => m < 2^176) = true ∧ rightMasks.all (fun m => m < 2^176) = true := by
  decide +kernel

lemma sub_bit {a b i : Nat} (hs : ssub a b = true) (h : a.testBit i = true) : b.testBit i = true := by
  have he : a &&& b = a := beq_iff_eq.mp hs
  simpa [Nat.testBit_and,h] using congrArg (fun n : Nat => n.testBit i) he

lemma overlap {a b : Nat} (ha : a < 2^176) :
    a &&& b = 0 ↔ ∀ y ∈ base, a.testBit y.1 = true → b.testBit y.1 = false := by
  constructor
  · intro h y hy hbit
    simpa [Nat.testBit_and,hbit] using congrArg (fun n : Nat => n.testBit y.1) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,Nat.zero_testBit]
    by_cases hk : a.testBit k = true
    · have hh := Nat.ge_two_pow_of_testBit hk
      have hbound : k < 176 := by
        by_contra! hn
        exact (not_le_of_gt ha) ((Nat.pow_le_pow_right (by decide) hn).trans hh)
      have hids := checks.2.2.2.2.2.2.2.2.1
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (hids ▸ List.mem_range.mpr hbound)
      simp [hk,h y hy hk]
    · simp [Bool.eq_false_iff.mpr hk]

def BV (a : Nat) (y : Code) : Prop := a.testBit y.1 = true

def bound (x : Code) : Prop := ∀ y ∈ base, (BV (cl x) y ∨ BV (cr x) y) → ch y < ch x

def closedMoves (x : Code) : Prop := ∀ y ∈ base,
    (BV (cl x) y → ssub (cl y) (cl x) = true) ∧ (BV (cr x) y → ssub (cr y) (cr x) = true)

lemma base_ok {x : Code} (hx : x ∈ base) : ch x ≤ 3 ∧ bound x ∧ closedMoves x ∧ checkAgainst x = true := by
  have h := List.all_eq_true.mp checks.1 x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have aux (y : Code) (hy : y ∈ base) :
      (BV (cl x) y → ch y < ch x ∧ ssub (cl y) (cl x) = true) ∧
      (BV (cr x) y → ch y < ch x ∧ ssub (cr y) (cr x) = true) := by
    have hm := List.all_eq_true.mp h.2 y hy
    simp only [checkMove,Bool.and_eq_true] at hm
    constructor
    · intro hb
      have hb' : (cl x).testBit y.1 = true := hb
      simpa only [if_pos hb', Bool.and_eq_true, decide_eq_true_eq] using hm.1
    · intro hb
      have hb' : (cr x).testBit y.1 = true := hb
      simpa only [if_pos hb', Bool.and_eq_true, decide_eq_true_eq] using hm.2
  refine ⟨h.1,?_,?_,List.all_eq_true.mp checks.2.1 x hx⟩
  · intro y hy hh
    exact hh.elim (fun hl => ((aux y hy).1 hl).1) (fun hr => ((aux y hy).2 hr).1)
  · intro y hy
    exact ⟨fun hl => ((aux y hy).1 hl).2, fun hr => ((aux y hy).2 hr).2⟩

def fcode : (n : Nat) → Code → Form n
  | 0, _ => ()
  | n+1, x => ({v | ∃ y ∈ base, BV (cl x) y ∧ fcode n y = v},
                {v | ∃ y ∈ base, BV (cr x) y ∧ fcode n y = v})

lemma fcode_move {x : Code} (h : bound x) {n : Nat} (hn : ch x ≤ n) (k : Bool) {v : Form (n-1)} :
    v ∈ (if k then lo n (fcode n x) else ro n (fcode n x)) ↔
      ∃ y ∈ base, BV (if k then cl x else cr x) y ∧ fcode (n-1) y = v := by
  cases k <;> cases n
  · simp only [Bool.false_eq_true, if_false, ro, Set.mem_empty_iff_false, false_iff]
    rintro ⟨y,hy,hyx,_⟩
    have hh := h y hy (Or.inr hyx)
    omega
  · rfl
  · simp only [if_true, lo, Set.mem_empty_iff_false, false_iff]
    rintro ⟨y,hy,hyx,_⟩
    have hh := h y hy (Or.inl hyx)
    omega
  · rfl

lemma fcode_le {m n} (x y : Code) (bx : bound x) (byy : bound y)
    (cx : checkAgainst x = true) (cy : checkAgainst y = true) (xm : ch x ≤ m) (yn : ch y ≤ n) :
    formLE m n (fcode m x) (fcode n y) ↔ compatible x y = true := by
  suffices hh : ∀ s m n, m+n=s → ∀ x y : Code,
      bound x → bound y → checkAgainst x = true → checkAgainst y = true → ch x ≤ m → ch y ≤ n →
      (formLE m n (fcode m x) (fcode n y) ↔ compatible x y = true) by
    exact hh _ _ _ rfl x y bx byy cx cy xm yn
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m n he x y bx byy cx cy xm yn
    have cv : ∀ z v : Code, checkAgainst z = true → v ∈ base →
        (cu z).testBit v.1 = compatible z v ∧ (cd z).testBit v.1 = compatible v z := by
      intro z v hz hv
      simpa only [Bool.and_eq_true, beq_iff_eq] using List.all_eq_true.mp hz v hv
    have hb (w : Nat) : w % 2^176 < 2^176 := Nat.mod_lt _ (by decide)
    rw [fle, compatible, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
      overlap (show cl x < 2^176 from hb _), overlap (show cr y < 2^176 from hb _)]
    constructor
    · rintro ⟨hl,hr⟩
      constructor
      · intro a ha hax
        by_contra! hd
        have pa := bx a ha (Or.inl hax)
        have hm := (fcode_move bx xm true).mpr ⟨a,ha,hax,rfl⟩
        apply hl _ hm
        apply (ih _ (by omega) _ _ rfl _ _ byy (base_ok ha).2.1 cy (base_ok ha).2.2.2 yn (by omega)).mpr
        rw [← (cv y a cy ha).1]
        exact Bool.eq_true_of_not_eq_false hd
      · intro b hb hby
        by_contra! hd
        have pb := byy b hb (Or.inr hby)
        have hm := (fcode_move byy yn false).mpr ⟨b,hb,hby,rfl⟩
        apply hr _ hm
        apply (ih _ (by omega) _ _ rfl _ _ (base_ok hb).2.1 bx (base_ok hb).2.2.2 cx (by omega) xm).mpr
        rw [← (cv x b cx hb).2]
        exact Bool.eq_true_of_not_eq_false hd
    · rintro ⟨hl,hr⟩
      constructor
      · intro a ha hf
        obtain ⟨b,hb,hbx,rfl⟩ := (fcode_move bx xm true).mp ha
        have pb := bx b hb (Or.inl hbx)
        have e := (ih _ (by omega) _ _ rfl _ _ byy (base_ok hb).2.1 cy (base_ok hb).2.2.2 yn (by omega)).mp hf
        rw [← (cv y b cy hb).1, hl b hb hbx] at e
        contradiction
      · intro a ha hf
        obtain ⟨b,hb,hby,rfl⟩ := (fcode_move byy yn false).mp ha
        have pb := byy b hb (Or.inr hby)
        have e := (ih _ (by omega) _ _ rfl _ _ (base_ok hb).2.1 bx (base_ok hb).2.2.2 cx (by omega) xm).mp hf
        rw [← (cv x b cx hb).2, hr b hb hby] at e
        contradiction

lemma fcode_raise (n : Nat) (x : Code) (hx : bound x) (h : ch x ≤ n) :
    raiseForm n (fcode n x) = fcode (n+1) x := by
  induction n generalizing x with
  | zero =>
    simp only [raiseForm,fcode]
    congr 1 <;> ext v <;> simp only [Set.mem_empty_iff_false,Set.mem_ofPred_eq,false_iff]
    all_goals
      rintro ⟨y,hy,hbit,_⟩
      first | have hh := hx y hy (Or.inl hbit) | have hh := hx y hy (Or.inr hbit)
      omega
  | succ n ih =>
    simp only [raiseForm,fcode]
    congr 1 <;> ext z <;> simp only [Set.mem_image,Set.mem_ofPred_eq] <;> constructor
    all_goals first
      | rintro ⟨v,⟨y,hy,hyx,rfl⟩,rfl⟩
        first | have hh := hx y hy (Or.inl hyx) | have hh := hx y hy (Or.inr hyx)
        exact ⟨y,hy,hyx,(ih y (base_ok hy).2.1 (by omega)).symm⟩
      | rintro ⟨y,hy,hyx,rfl⟩
        first | have hh := hx y hy (Or.inl hyx) | have hh := hx y hy (Or.inr hyx)
        exact ⟨fcode n y,⟨y,hy,hyx,rfl⟩,ih y (base_ok hy).2.1 (by omega)⟩

lemma fcode_ht (n : Nat) (x : Code) (bx : bound x) (cx : closedMoves x) (hh : ch x ≤ n) :
    hereditarilyTransitive n (fcode n x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero => trivial
    | succ n =>
      change (_ ∧ _)
      constructor
      · intro a ha
        obtain ⟨y,hy,hly,rfl⟩ := ha
        have hyh := bx y hy (Or.inl hly)
        refine ⟨ih y (base_ok hy).2.1 (base_ok hy).2.2.1 (by omega),?_⟩
        intro b hb
        obtain ⟨z,hz,hlz,rfl⟩ := hb
        have hzh := (base_ok hy).2.1 z hz (Or.inl hlz)
        exact ⟨z,hz,sub_bit ((cx y hy).1 hly) hlz,(fcode_raise n z (base_ok hz).2.1 (by omega)).symm⟩
      · intro a ha
        obtain ⟨y,hy,hry,rfl⟩ := ha
        have hyh := bx y hy (Or.inr hry)
        refine ⟨ih y (base_ok hy).2.1 (base_ok hy).2.2.1 (by omega),?_⟩
        intro b hb
        obtain ⟨z,hz,hrz,rfl⟩ := hb
        have hzh := (base_ok hy).2.1 z hz (Or.inr hrz)
        exact ⟨z,hz,sub_bit ((cx y hy).2 hry) hrz,(fcode_raise n z (base_ok hz).2.1 (by omega)).symm⟩

def cell (i j : Nat) : Code := ⟨0,4,lm i,rm j,0,0⟩

lemma bound4 {x : Code} (hx : ch x = 4) : bound x := by
  intro y hy _
  have := (base_ok hy).1
  omega

lemma bang_mem {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos]
  exact List.getElem_mem h

lemma masks_ok (b : Bool) (i : Nat) (hi : i ≤ 176) :
    let m := if b then lm i else rm i
    m < 2^176 ∧ checkMask b m = true := by
  rcases checks with ⟨_,_,_,_,hL,hR,_,_,_,hLl,hRl,_,_,hLb,hRb⟩
  cases b
  · have hp : rm i ∈ rightMasks := bang_mem rightMasks i (by omega)
    exact ⟨of_decide_eq_true (List.all_eq_true.mp hRb _ hp),List.all_eq_true.mp hR _ hp⟩
  · have hp : lm i ∈ leftMasks := bang_mem leftMasks i (by omega)
    exact ⟨of_decide_eq_true (List.all_eq_true.mp hLb _ hp),List.all_eq_true.mp hL _ hp⟩

lemma cell_masks {i j : Nat} (hi : i ≤ 176) (hj : j ≤ 176) :
    cl (cell i j) = lm i ∧ cr (cell i j) = rm j :=
  ⟨Nat.mod_eq_of_lt (masks_ok true i hi).1,Nat.mod_eq_of_lt (masks_ok false j hj).1⟩

lemma cell_closed {i j : Nat} (hi : i ≤ 176) (hj : j ≤ 176) : closedMoves (cell i j) := by
  intro y hy
  rw [(cell_masks hi hj).1,(cell_masks hi hj).2]
  have hL := List.all_eq_true.mp (masks_ok true i hi).2 y hy
  have hR := List.all_eq_true.mp (masks_ok false j hj).2 y hy
  exact ⟨fun hl => by simpa [checkMask,BV,show (lm i).testBit y.1 = true from hl] using hL,
    fun hr => by simpa [checkMask,BV,show (rm j).testBit y.1 = true from hr] using hR⟩

lemma prefix_mono (b : Bool) {i j : Nat} (hij : i ≤ j) (hj : j ≤ 176) {y : Code}
    (hy : BV (if b then lm i else rm i) y) : BV (if b then lm j else rm j) y := by
  induction j, hij using Nat.le_induction with
  | base => exact hy
  | succ k hik ih =>
    have hk : k < 176 := by omega
    have h := List.all_eq_true.mp checks.2.2.2.2.2.2.1 _ (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true] at h
    cases b
    · exact sub_bit h.2 (ih (by omega))
    · exact sub_bit h.1 (ih (by omega))

lemma edge_ok (b : Bool) {i : Nat} (hi : i < 176) :
    let e := ew b i
    let x := e.2.2
    let y := e.2.1
    y ∈ base ∧ BV (if b then lm (i+1) else rm (i+1)) y ∧
      (if b then compatible x y else compatible y x) = true ∧
      ch x = 4 ∧ cl x = lm (if b then i else e.1) ∧ cr x = rm (if b then e.1 else i) ∧
      checkAgainst x = true := by
  rcases checks with ⟨_,_,hL,hR,_,_,_,he,_,_,_,lenL,lenR,_,_⟩
  have h := List.all_eq_true.mp he _ (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at h
  cases b
  · have hm : ew false i ∈ rightEdge := bang_mem rightEdge i (by omega)
    have hx := List.all_eq_true.mp hR _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
    simp only [testEdge, Bool.false_eq_true, if_false, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    exact ⟨h.2.1.1.1.1.1,h.2.1.1.1.1.2,h.2.1.1.1.2,h.2.1.1.2,h.2.1.2,h.2.2,hx⟩
  · have hm : ew true i ∈ leftEdge := bang_mem leftEdge i (by omega)
    have hx := List.all_eq_true.mp hL _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
    simp only [testEdge, if_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    exact ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,hx⟩

lemma left_block {i j k l : Nat} (hi : i < k) (hk : k ≤ 176) (hj : j ≤ 176)
    (ha : allowed i j = true) : ¬ formLE 4 4 (fcode 4 (cell k l)) (fcode 4 (cell i j)) := by
  have hj' : (ew true i).1 ≤ j := by simp [allowed] at ha; exact ha.1
  obtain ⟨hy,hmem,hc,hx,hl,hr,hcheck⟩ := edge_ok true (by omega : i < 176)
  have hm := prefix_mono true (show i+1 ≤ k by omega) hk hmem
  have hw : formLE 4 3 (fcode 4 (ew true i).2.2) (fcode 3 (ew true i).2.1) :=
    (fcode_le _ _ (bound4 hx) (base_ok hy).2.1 hcheck (base_ok hy).2.2.2 (le_of_eq hx) (base_ok hy).1).mpr hc
  intro hf
  apply (fle.mp hf).1 (fcode 3 (ew true i).2.1) _
  · apply fltrans _ hw
    apply flmono
    · rintro a ⟨y,hym,hbit,rfl⟩
      exact ⟨y,hym,by simpa [hl,(cell_masks (show i ≤ 176 by omega) hj).1] using hbit,rfl⟩
    · rintro a ⟨y,hym,hbit,rfl⟩
      exact ⟨y,hym,by rw [(cell_masks (show i ≤ 176 by omega) hj).2]; exact prefix_mono false hj' hj (by simpa [hr] using hbit),rfl⟩
  · refine ⟨_,hy,?_,rfl⟩
    change BV (lm k % 2^176) (ew true i).2.1
    have hlt : lm k < 2^176 := (masks_ok true k hk).1
    rw [Nat.mod_eq_of_lt hlt]
    exact hm

lemma right_block {i j k l : Nat} (hj : j < l) (hl : l ≤ 176) (hi : i ≤ 176)
    (ha : allowed i j = true) : ¬ formLE 4 4 (fcode 4 (cell i j)) (fcode 4 (cell k l)) := by
  have hi' : (ew false j).1 ≤ i := by simp [allowed] at ha; exact ha.2
  obtain ⟨hy,hmem,hc,hx,hL,hR,hcheck⟩ := edge_ok false (by omega : j < 176)
  have hm := prefix_mono false (show j+1 ≤ l by omega) hl hmem
  have hw : formLE 3 4 (fcode 3 (ew false j).2.1) (fcode 4 (ew false j).2.2) :=
    (fcode_le _ _ (base_ok hy).2.1 (bound4 hx) (base_ok hy).2.2.2 hcheck (base_ok hy).1 (le_of_eq hx)).mpr hc
  intro hf
  apply (fle.mp hf).2 (fcode 3 (ew false j).2.1) _
  · apply fltrans hw
    apply flmono
    · rintro a ⟨y,hym,hbit,rfl⟩
      exact ⟨y,hym,by rw [(cell_masks hi (show j ≤ 176 by omega)).1]; exact prefix_mono true hi' hi (by simpa [hL] using hbit),rfl⟩
    · rintro a ⟨y,hym,hbit,rfl⟩
      exact ⟨y,hym,by simpa [hR,(cell_masks hi (show j ≤ 176 by omega)).2] using hbit,rfl⟩
  · refine ⟨_,hy,?_,rfl⟩
    change BV (rm l % 2^176) (ew false j).2.1
    have hlt : rm l < 2^176 := (masks_ok false l hl).1
    rw [Nat.mod_eq_of_lt hlt]
    exact hm

def diag (x y : Nat × Nat) : Prop := (x.1 < y.1 ∧ x.2 < y.2) ∨ (y.1 < x.1 ∧ y.2 < x.2)

noncomputable def fam (P : Nat → Nat → Bool) (i j : Nat) : Finset (Finset (Nat × Nat)) := by
  classical
  exact (((Finset.range i) ×ˢ (Finset.range j)).powerset).filter fun s =>
    (∀ x ∈ s, P x.1 x.2 = true) ∧ (↑s : Set (Nat × Nat)).Pairwise diag

lemma mem_fam {P i j s} : s ∈ fam P i j ↔
    (∀ x ∈ s, x.1 < i ∧ x.2 < j ∧ P x.1 x.2 = true) ∧ (↑s : Set (Nat × Nat)).Pairwise diag := by
  classical
  simp only [fam, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨h,h',hd⟩
    exact ⟨fun x hx => ⟨(h hx).1,(h hx).2,h' x hx⟩,hd⟩
  · rintro ⟨h,hd⟩
    exact ⟨fun x hx => ⟨(h x hx).1,(h x hx).2.1⟩,fun x hx => (h x hx).2.2,hd⟩

lemma fam_le (P : Nat → Nat → Bool) {i j k l : Nat} (hi : i ≤ k) (hj : j ≤ l) :
    fam P i j ⊆ fam P k l := by
  intro s hs
  obtain ⟨h,hd⟩ := mem_fam.mp hs
  exact mem_fam.mpr ⟨fun x hx => ⟨lt_of_lt_of_le (h x hx).1 hi,lt_of_lt_of_le (h x hx).2.1 hj,(h x hx).2.2⟩,hd⟩

lemma fam_co (P : Nat → Nat → Bool) (i j : Nat) :
    (fam P (i+1) (j+1)).card + (fam P i j).card =
      (fam P i (j+1)).card + (fam P (i+1) j).card +
      (if P i j then (fam P i j).card else 0) := by
  classical
  let a := fam P i (j+1)
  let b := fam P (i+1) j
  let c := if P i j then (fam P i j).image (insert (i,j)) else ∅
  have eqi : a ∩ b = fam P i j := by
    ext s
    simp only [a,b,Finset.mem_inter,mem_fam]
    constructor
    · rintro ⟨⟨h,_⟩,⟨h',hd⟩⟩
      exact ⟨fun x hx => ⟨(h x hx).1,(h' x hx).2.1,(h x hx).2.2⟩, hd⟩
    · intro h
      exact ⟨mem_fam.mp (fam_le P le_rfl (Nat.le_succ j) (mem_fam.mpr h)),
        mem_fam.mp (fam_le P (Nat.le_succ i) le_rfl (mem_fam.mpr h))⟩
  have cprop : ∀ {s}, s ∈ c ↔ s ∈ fam P (i+1) (j+1) ∧ (i,j) ∈ s := by
    intro s
    by_cases hp : P i j = true
    · simp only [c,hp,if_true,Finset.mem_image]
      constructor
      · rintro ⟨t,ht,rfl⟩
        rw [mem_fam] at ht ⊢
        exact ⟨⟨by intro x hx; rw [Finset.mem_insert] at hx; rcases hx with rfl | hx
                   · exact ⟨by simp,by simp,hp⟩
                   · exact ⟨(ht.1 x hx).1.trans (Nat.lt_succ_self _),(ht.1 x hx).2.1.trans (Nat.lt_succ_self _),(ht.1 x hx).2.2⟩,
                 by intro x hx y hy hne
                    simp only [Finset.mem_coe,Finset.mem_insert] at hx hy
                    rcases hx with rfl | hx <;> rcases hy with rfl | hy
                    · contradiction
                    · exact Or.inr ⟨(ht.1 y hy).1,(ht.1 y hy).2.1⟩
                    · exact Or.inl ⟨(ht.1 x hx).1,(ht.1 x hx).2.1⟩
                    · exact ht.2 hx hy hne⟩, Finset.mem_insert_self _ _⟩
      · rintro ⟨hs,hmem⟩
        refine ⟨s.erase (i,j), mem_fam.mpr ⟨?_, ?_⟩, Finset.insert_erase hmem⟩
        · intro x hx
          obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
          have h := (mem_fam.mp hs).1 x hx
          rcases (mem_fam.mp hs).2 hx hmem hne with hlt | hlt
          · exact ⟨hlt.1,hlt.2,h.2.2⟩
          · exact False.elim (by dsimp at hlt; omega)
        · exact (mem_fam.mp hs).2.mono (Finset.erase_subset (i,j) s)
    · constructor
      · simp [c,hp]
      · rintro ⟨hs,hm⟩
        exact False.elim (hp ((mem_fam.mp hs).1 (i,j) hm).2.2)
  have equ : a ∪ b ∪ c = fam P (i+1) (j+1) := by
    ext s
    simp only [Finset.mem_union,cprop]
    constructor
    · rintro ((ha | hb) | ⟨hc,_⟩)
      · exact fam_le P (Nat.le_succ i) le_rfl ha
      · exact fam_le P le_rfl (Nat.le_succ j) hb
      · exact hc
    · intro hs
      by_cases h : (i,j) ∈ s
      · exact Or.inr ⟨hs,h⟩
      · left
        obtain ⟨hs,hd⟩ := mem_fam.mp hs
        by_cases hi : ∀ x ∈ s, x.1 < i
        · exact Or.inl (mem_fam.mpr ⟨fun x hx => ⟨hi x hx,(hs x hx).2⟩,hd⟩)
        · push Not at hi
          obtain ⟨x,hx,hxi⟩ := hi
          have hx1 : x.1 = i := by have := (hs x hx).1; omega
          have hx2 : x.2 < j := by
            have hh := (hs x hx).2.1
            by_contra! hn
            have he : x = (i,j) := Prod.ext hx1 (by simp; omega)
            exact h (he ▸ hx)
          refine Or.inr (mem_fam.mpr ⟨fun y hy => ⟨(hs y hy).1, ?_, (hs y hy).2.2⟩,hd⟩)
          by_cases he : y = x
          · simpa [he] using hx2
          · rcases hd hy hx he with hh | hh
            · exact hh.2.trans hx2
            · have hy1 := (hs y hy).1
              have hm := hh.1
              omega
  have hd : Disjoint (a ∪ b) c := by
    rw [Finset.disjoint_left]
    intro s hs hcs
    have := (cprop.mp hcs).2
    rcases Finset.mem_union.mp hs with ha | hb
    · have hh := ((mem_fam.mp ha).1 (i,j) this).1; omega
    · have hh := ((mem_fam.mp hb).1 (i,j) this).2.1; omega
  have hcc : c.card = if P i j then (fam P i j).card else 0 := by
    by_cases hp : P i j = true
    · simp only [c,hp,if_true]
      apply Finset.card_image_iff.mpr
      intro s hs t ht hst
      have hs' : (i,j) ∉ s := fun h => Nat.lt_irrefl _ ((mem_fam.mp hs).1 _ h).1
      have ht' : (i,j) ∉ t := fun h => Nat.lt_irrefl _ ((mem_fam.mp ht).1 _ h).1
      simpa [Finset.erase_insert hs',Finset.erase_insert ht'] using congrArg (fun w : Finset (Nat × Nat) => w.erase (i,j)) hst
    · simp [c,hp]
  rw [← equ, Finset.card_union_of_disjoint hd, hcc]
  have hn := Finset.card_union_add_card_inter a b
  rw [eqi] at hn
  change (a ∪ b).card + _ + _ = a.card + b.card + _
  omega

lemma fam_zero_left (P) (j : Nat) : fam P 0 j = {∅} := by simp [fam]
lemma fam_zero_right (P) (i : Nat) : fam P i 0 = {∅} := by simp [fam]

def row (t : Nat → Bool) : List Nat → Nat → Nat → List Nat
  | x::y::ys, j, v =>
    let w := v + (y-x) + (if t j then x else 0)
    w :: row t (y::ys) (j+1) w
  | _, _, _ => []

def num (t : Nat → Nat → Bool) (j : Nat) : Nat → List Nat
  | 0 => List.replicate (j+1) 1
  | i+1 => 1 :: row (t i) (num t j i) 0 1

lemma row_correct (P : Nat → Nat → Bool) (i : Nat) (js : List Nat) (j : Nat)
    (hjs : ∀ k < js.length, js[k]! = j+1+k) :
    row (P i) ((j :: js).map fun l => (fam P i l).card) j (fam P (i+1) j).card =
      js.map fun l => (fam P (i+1) l).card := by
  induction js generalizing j with
  | nil => rfl
  | cons k ks ih =>
    have hk := hjs 0 (by simp)
    simp only [List.getElem!_cons_zero, Nat.add_zero] at hk
    subst k
    simp only [List.map_cons,row]
    have hm := fam_co P i j
    have hl : (fam P i j).card ≤ (fam P i (j+1)).card := Finset.card_le_card (fam_le P le_rfl (Nat.le_succ j))
    have h : (fam P (i + 1) j).card + ((fam P i (j+1)).card - (fam P i j).card) +
      (if P i j then (fam P i j).card else 0) = (fam P (i + 1) (j+1)).card := by omega
    rw [h]
    have hp : ∀ k < ks.length, ks[k]! = j+1+1+k := by
      intro k hk
      have p := hjs (k+1) (by simpa using hk)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using p
    exact congrArg (fun l => (fam P (i+1) (j+1)).card :: l) (ih (j+1) hp)

lemma num_correct (P : Nat → Nat → Bool) (i j : Nat) :
    num P j i = (List.range (j+1)).map fun l => (fam P i l).card := by
  induction i with
  | zero => simp [num,fam_zero_left]
  | succ i hi =>
    rw [num, hi]
    have he : List.range (j+1) = 0 :: (List.range j).map Nat.succ := List.range_succ_eq_map
    rw [he]
    have h0 : (fam P (i+1) 0).card = 1 := by simp [fam_zero_right]
    have hp : ∀ k < ((List.range j).map Nat.succ).length, ((List.range j).map Nat.succ)[k]! = 0+1+k := by
      intro k hk
      have hk' : k < j := by simpa using hk
      simp [getElem!_pos, hk', Nat.succ_eq_add_one,Nat.add_comm]
    simpa only [List.map_cons,h0] using congrArg (fun l => 1 :: l) (row_correct P i ((List.range j).map Nat.succ) 0 hp)

lemma num_last (P : Nat → Nat → Bool) (i j : Nat) : (num P j i).getLast! = (fam P i j).card := by
  rw [num_correct,List.range_succ,List.map_append]
  simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
lemma num_ok : (num allowed 177 177).getLast! > 2^168 := by
  decide +kernel

instance formFinite (n : Nat) : Finite (Form n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ n ih => exact inferInstanceAs (Finite (Set (Form n) × Set (Form n)))

instance htFinite (n : Nat) : Finite (HTGame n) :=
  Finite.of_surjective (Quot.mk (gameEquiv n)) (fun q => Quot.inductionOn q (fun x => ⟨x,rfl⟩))

def cellForm (x : Nat × Nat) (h1 : x.1 ≤ 176) (h2 : x.2 ≤ 176) : HTForm 4 :=
  ⟨fcode 4 (cell x.1 x.2), fcode_ht 4 _ (bound4 rfl) (cell_closed h1 h2) le_rfl⟩

def valCell (x : Nat × Nat) : HTGame 4 :=
  if h : x.1 ≤ 176 ∧ x.2 ≤ 176 then Quot.mk _ (cellForm x h.1 h.2) else Quot.mk _ (cellForm (0,0) (by decide) (by decide))

lemma valCell_eq (x : Nat × Nat) (h1 : x.1 ≤ 176) (h2 : x.2 ≤ 176) : valCell x = Quot.mk _ (cellForm x h1 h2) := by
  have h : x.1 ≤ 176 ∧ x.2 ≤ 176 := ⟨h1,h2⟩
  simp only [valCell,dif_pos h]

lemma cell_inj {x y : Nat × Nat} (hx : x.1 ≤ 176 ∧ x.2 ≤ 176 ∧ allowed x.1 x.2 = true)
    (hy : y.1 ≤ 176 ∧ y.2 ≤ 176 ∧ allowed y.1 y.2 = true) (he : valCell x = valCell y) : x = y := by
  rw [valCell_eq x hx.1 hx.2.1,valCell_eq y hy.1 hy.2.1] at he
  have q := qeq he
  apply Prod.ext
  · rcases lt_trichotomy x.1 y.1 with h | h | h
    · exact False.elim (left_block h hy.1 hx.2.1 hx.2.2 q.2)
    · exact h
    · exact False.elim (left_block h hx.1 hy.2.1 hy.2.2 q.1)
  · rcases lt_trichotomy x.2 y.2 with h | h | h
    · exact False.elim (right_block h hy.2.1 hx.1 hx.2.2 q.1)
    · exact h
    · exact False.elim (right_block h hx.2.1 hy.1 hy.2.2 q.2)

set_option maxRecDepth 10000 in
lemma mem_bound {s : Finset (Nat × Nat)} {x : Nat × Nat} (hs : s ∈ fam allowed 177 177) (hx : x ∈ s) :
    x.1 ≤ 176 ∧ x.2 ≤ 176 ∧ allowed x.1 x.2 = true := by
  have h := (mem_fam.mp hs).1 x hx
  exact ⟨by have := h.1; omega,by have := h.2.1; omega,h.2.2⟩

set_option maxRecDepth 10000 in
noncomputable def antiMap (s : ↥(fam allowed 177 177)) : {s : Set (HTGame 4) // IsAntichain (gameLE 4) s} := by
  refine ⟨valCell '' (s.val : Set (Nat × Nat)),?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn hle
  have XX := mem_bound s.property hx
  have YY := mem_bound s.property hy
  rcases (mem_fam.mp s.property).2 hx hy (fun h => hn (congrArg valCell h)) with hh | hh
  · rw [valCell_eq x XX.1 XX.2.1,valCell_eq y YY.1 YY.2.1] at hle
    exact right_block hh.2 YY.2.1 XX.1 XX.2.2 (qle hle)
  · rw [valCell_eq x XX.1 XX.2.1,valCell_eq y YY.1 YY.2.1] at hle
    exact left_block hh.1 XX.1 YY.2.1 YY.2.2 (qle hle)

set_option maxRecDepth 10000 in
lemma antiMap_inj : Function.Injective antiMap := by
  intro s t h
  apply Subtype.ext
  have he := congrArg Subtype.val h
  change valCell '' (s.val : Set (Nat × Nat)) = valCell '' (t.val : Set (Nat × Nat)) at he
  have sub : ∀ (s t : ↥(fam allowed 177 177)),
      valCell '' (s.val : Set (Nat × Nat)) = valCell '' (t.val : Set (Nat × Nat)) → s.val ⊆ t.val := by
    intro s t e x hx
    have hm : valCell x ∈ valCell '' (s.val : Set (Nat × Nat)) := ⟨x,hx,rfl⟩
    rw [e] at hm
    obtain ⟨y,hy,hyx⟩ := hm
    have h := cell_inj (mem_bound t.property hy) (mem_bound s.property hx) hyx
    exact h ▸ hy
  exact Finset.Subset.antisymm (sub s t he) (sub t s he.symm)

set_option maxRecDepth 10000 in
lemma count_big : 2^168 < antichainCount (gameLE 4) := by
  have hh := Nat.card_le_card_of_injective antiMap antiMap_inj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hh
  have hn := num_ok
  rw [num_last] at hn
  exact hn.trans_le hh

def decFour (x : Fin 16) : Set (Fin 4) := {i | x.val.testBit i.val = true}
def bx (b : Bool) (i : Fin 8) : Fin 16 := ⟨i.val + (if b then 8 else 0), by cases b <;> simp <;> omega⟩

lemma bx_mono : ∀ (b : Bool) (i j : Fin 8), i.val &&& j.val = i.val → ∀ k : Fin 4,
    (bx b i).val.testBit k.val = true → (bx b j).val.testBit k.val = true := by decide +kernel
lemma bx_across : ∀ (i : Fin 8) (k : Fin 4),
    (bx false i).val.testBit k.val = true → (bx true i).val.testBit k.val = true := by decide +kernel
lemma bx_surj (i : Fin 16) : ∃ (b : Bool) (j : Fin 8), bx b j = i := by
  have hb : ∀ i : Fin 16, bx (decide (8 ≤ i.val)) ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩ = i := by decide +kernel
  exact ⟨_,_,hb i⟩

lemma decFour_surj : Function.Surjective decFour := by
  classical
  intro s
  let f : Fin 4 → Bool := fun i => decide (i ∈ s)
  let i : Fin 16 := ⟨Nat.ofBits f, Nat.ofBits_lt_two_pow f⟩
  exact ⟨i, Set.ext (fun k => by simp [decFour,i,f])⟩

def maskOK (m : Nat) : Bool :=
  (List.range 8).all fun i => (List.range 8).all fun j =>
    (i &&& j != i) || !m.testBit j || m.testBit i

def small : List Nat := (List.range 256).filter maskOK

def pairs : List (Nat × Nat) := small.flatMap fun a => (small.filter (fun b => a &&& b == b)).map (a, ·)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma pairs_len : pairs.length = 168 := by decide +kernel

def down (s : Set (Set (Fin 4))) : Set (Set (Fin 4)) := {x | ∃ y ∈ s, x ⊆ y}

lemma down_inj : Function.Injective (fun s : {s : Set (Set (Fin 4)) // IsAntichain (· ⊆ ·) s} => down s.val) := by
  intro s t h
  apply Subtype.ext
  have sub : ∀ (u v : {s : Set (Set (Fin 4)) // IsAntichain (· ⊆ ·) s}), down u.val = down v.val → u.val ⊆ v.val := by
    intro u v huv x hx
    have hxu : x ∈ down u.val := ⟨x,hx,fun _ hh => hh⟩
    rw [huv] at hxu
    obtain ⟨y,hy,hxy⟩ := hxu
    have hyv : y ∈ down v.val := ⟨y,hy,fun _ hh => hh⟩
    rw [← huv] at hyv
    obtain ⟨z,hz,hyz⟩ := hyv
    have he : x = z := by
      by_contra hn
      exact u.property hx hz hn (hxy.trans hyz)
    exact (Set.Subset.antisymm hxy (he ▸ hyz)) ▸ hy
  exact Set.Subset.antisymm (sub s t h) (sub t s h.symm)

noncomputable def emask (s : Set (Set (Fin 4))) (b : Bool) : Nat := by
  classical
  exact Nat.ofBits (fun i : Fin 8 => decide (decFour (bx b i) ∈ s))

lemma emask_prop {s b} (i : Fin 8) : (emask s b).testBit i.val = true ↔ decFour (bx b i) ∈ s := by
  classical
  simp [emask, Nat.testBit_ofBits_lt _ _ i.isLt]

lemma down_lower {s x y} (hxy : x ⊆ y) (hy : y ∈ down s) : x ∈ down s := by
  obtain ⟨z,hz,hyz⟩ := hy
  exact ⟨z,hz,hxy.trans hyz⟩

lemma emask_small (s : Set (Set (Fin 4))) (b : Bool) : emask (down s) b ∈ small := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.ofBits_lt_two_pow _),?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  have hh : i &&& j = i → (emask (down s) b).testBit j = true → (emask (down s) b).testBit i = true := by
    intro hij h
    have p := bx_mono b ⟨i,List.mem_range.mp hi⟩ ⟨j,List.mem_range.mp hj⟩ hij
    exact (emask_prop ⟨i,List.mem_range.mp hi⟩).mpr (down_lower p ((emask_prop ⟨j,List.mem_range.mp hj⟩).mp h))
  simpa [Bool.or_eq_true, or_iff_not_imp_left] using hh

lemma emask_pair (s : Set (Set (Fin 4))) : (emask (down s) false, emask (down s) true) ∈ pairs := by
  apply List.mem_flatMap.mpr
  refine ⟨_,emask_small s false,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨emask_small s true,?_⟩,rfl⟩⟩
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 8
  · have imp : (emask (down s) true).testBit i = true → (emask (down s) false).testBit i = true := by
      intro hx
      exact (emask_prop ⟨i,hi⟩).mpr (down_lower (bx_across ⟨i,hi⟩) ((emask_prop ⟨i,hi⟩).mp hx))
    cases h : (emask (down s) true).testBit i <;> simp [h,imp]
  · have h : (emask (down s) true).testBit i = false := by simp [emask, Nat.testBit_ofBits_ge _ _ (by omega : 8 ≤ i)]
    simp [h]

noncomputable def emap (s : {s : Set (Set (Fin 4)) // IsAntichain (· ⊆ ·) s}) : ↥pairs.toFinset :=
  ⟨(emask (down s.val) false, emask (down s.val) true), List.mem_toFinset.mpr (emask_pair _)⟩

lemma emap_inj : Function.Injective emap := by
  intro s t h
  apply down_inj
  apply Set.ext
  intro x
  obtain ⟨i,rfl⟩ := decFour_surj x
  obtain ⟨b,j,rfl⟩ := bx_surj i
  have eqv := congrArg Subtype.val h
  change (emask (down s.val) false, emask (down s.val) true) = (emask (down t.val) false, emask (down t.val) true) at eqv
  have eqm : emask (down s.val) b = emask (down t.val) b := by
    cases b
    · exact (Prod.mk.inj eqv).1
    · exact (Prod.mk.inj eqv).2
  rw [← emask_prop j, ← emask_prop j, eqm]

lemma ded_le : dedekind 4 ≤ 168 := by
  unfold dedekind antichainCount
  calc
    _ ≤ Nat.card ↥pairs.toFinset := Nat.card_le_card_of_injective emap emap_inj
    _ = pairs.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ pairs.length := List.toFinset_card_le _
    _ = 168 := pairs_len
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a260970.main) := by
  intro h
  have hh := h 4
  have hd := Nat.pow_le_pow_right (by decide : 0 < 2) OMA.ded_le
  have hc := OMA.count_big
  omega
