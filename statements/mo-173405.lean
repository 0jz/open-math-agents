import Mathlib

/-!
# Does V=L imply transitive containment over, say, Z?

Source: https://mathoverflow.net/questions/173405
Credit: @bufoproover

Does V=L imply that every set has a transitive closure over Zermelo set theory,
without assuming transitive containment to formulate constructibility? The source
also asks, as clarified in the comments, whether adding V=L makes transitive
containment redundant in Mathias's MAC. Since MAC already includes transitive
containment, the base for that part of the question is ZBQC.

Here Z has Extensionality, Empty Set, Pairing, Union, Power Set, Infinity,
Foundation, and full Separation with parameters. ZBQC has the same axioms except
that Separation is restricted to bounded formulas and Choice is added. Neither
base includes Replacement or Transitive Containment. A transitive closure of x
is its least transitive superset under inclusion; transitive containment means
that x is a member of some transitive set.

The formulation of V=L used here says that every set belongs to the final level
of some set-coded segment of the Gödel hierarchy. A segment ending at the
ordinal α is a function with domain α + 1: its level at zero is empty, its
successor levels consist of all internally definable subsets of the preceding
level, and its nonzero limit levels are unions of the earlier levels. V=L in
this formulation does not separately assert that a segment exists for every
ordinal, and the recursion clauses do not assume that its levels are transitive.

Functions are coded by graphs of Kuratowski pairs. A formula code is a nonempty
finite list of instructions, with the last instruction as root and references
to subformulas pointing to strictly earlier instructions. The tags 0 through 4
stand for falsity, equality, membership, implication, and universal
quantification. Variables are indexed below a positive finite ordinal; variable
zero is the distinguished input. The other positions are assigned parameters
and may be rebound by quantifiers. Finiteness, assignments into a level, and
the satisfaction table for a code are all internal to the model.

The two conclusions are stated as semantic consequences: in each case there
is no nonempty model of the indicated base, V=L, and the negation of the
conclusion.
-/

namespace OMA.S_mo_173405

open FirstOrder

def membershipLanguage : Language :=
  { Functions := fun _ => Empty
    Relations := fun n => PLift (n = 2) }

def membershipSymbol : membershipLanguage.Relations 2 := ⟨rfl⟩

abbrev Form (n : ℕ) := membershipLanguage.BoundedFormula Empty n

abbrev Expr := (n : ℕ) → Form n

def fMem (x y : ℕ) : Expr := fun n =>
  if hx : x < n then
    if hy : y < n then
      .rel membershipSymbol (fun i =>
        if i.val = 0 then .var (.inr ⟨x, hx⟩) else .var (.inr ⟨y, hy⟩))
    else .falsum
  else .falsum

def fEq (x y : ℕ) : Expr := fun n =>
  if hx : x < n then
    if hy : y < n then
      .equal (.var (.inr ⟨x, hx⟩)) (.var (.inr ⟨y, hy⟩))
    else .falsum
  else .falsum

def fNot (p : Expr) : Expr := fun n => (p n).not
def fImp (p q : Expr) : Expr := fun n => (p n).imp (q n)
def fAnd (p q : Expr) : Expr := fun n => p n ⊓ q n
def fOr (p q : Expr) : Expr := fun n => p n ⊔ q n
def fIff (p q : Expr) : Expr := fAnd (fImp p q) (fImp q p)
def fAnds (ps : List Expr) : Expr := fun n =>
  ps.foldr (fun p q => p n ⊓ q) ⊤
def fOrs (ps : List Expr) : Expr := fun n =>
  ps.foldr (fun p q => p n ⊔ q) ⊥

def fAll (p : ℕ → Expr) : Expr := fun n => (p n (n + 1)).all
def fEx (p : ℕ → Expr) : Expr := fun n => (p n (n + 1)).ex

def fAllIn (a : ℕ) (p : ℕ → Expr) : Expr :=
  fAll fun x => fImp (fMem x a) (p x)

def fExIn (a : ℕ) (p : ℕ → Expr) : Expr :=
  fEx fun x => fAnd (fMem x a) (p x)

def emptyF (a : ℕ) : Expr :=
  fAll fun x => fNot (fMem x a)

def subsetF (a b : ℕ) : Expr :=
  fAllIn a fun x => fMem x b

def transitiveF (a : ℕ) : Expr :=
  fAllIn a fun x => subsetF x a

def unorderedPairF (x y p : ℕ) : Expr :=
  fAll fun z => fIff (fMem z p) (fOr (fEq z x) (fEq z y))

def orderedPairF (x y p : ℕ) : Expr :=
  fEx fun s => fEx fun t =>
    fAnds [unorderedPairF x x s, unorderedPairF x y t, unorderedPairF s t p]

def valueF (g x y : ℕ) : Expr :=
  fExIn g fun p => orderedPairF x y p

def functionOnF (g d : ℕ) : Expr :=
  fAnd
    (fAllIn g fun p => fExIn d fun x => fEx fun y => orderedPairF x y p)
    (fAllIn d fun x => fEx fun y =>
      fAnd (valueF g x y) (fAll fun z => fImp (valueF g x z) (fEq z y)))

def successorF (a b : ℕ) : Expr :=
  fAnds [fMem a b, subsetF a b,
    fAllIn b fun x => fOr (fMem x a) (fEq x a)]

def inductiveF (a : ℕ) : Expr :=
  fAnd (fExIn a emptyF) (fAllIn a fun x => fExIn a (successorF x))

def ordinalF (a : ℕ) : Expr :=
  fAnds [transitiveF a, fAllIn a transitiveF,
    fAllIn a fun x => fAllIn a fun y =>
      fOrs [fEq x y, fMem x y, fMem y x] ]

def omegaF (w : ℕ) : Expr :=
  fAnds [ordinalF w, inductiveF w,
    fAllIn w fun x => fOr (emptyF x) (fExIn x fun y => successorF y x)]

def numeralF : ℕ → ℕ → Expr
  | 0, x => emptyF x
  | k + 1, x => fExIn x fun y => fAnd (numeralF k y) (successorF y x)

def assignmentF (a d s : ℕ) : Expr :=
  fAnd (functionOnF s d) (fAllIn d fun j => fExIn a (valueF s j))

def agreesOffF (d s t i : ℕ) : Expr :=
  fAllIn d fun j => fImp (fNot (fEq j i))
    (fAll fun x => fIff (valueF s j x) (valueF t j x))

def instructionF (g i tag j k : ℕ) : Expr :=
  fEx fun op => fEx fun args =>
    fAnds [valueF g i op, orderedPairF tag args op, orderedPairF j k args]

def validInstructionF (d i tag j k : ℕ) : Expr :=
  fOrs [
    numeralF 0 tag,
    fAnds [fOr (numeralF 1 tag) (numeralF 2 tag), fMem j d, fMem k d],
    fAnds [numeralF 3 tag, fMem j i, fMem k i],
    fAnds [numeralF 4 tag, fMem j d, fMem k i] ]

def instructionTruthF (a d t s tag j k : ℕ) : Expr :=
  fOrs [
    fAnd (numeralF 1 tag)
      (fExIn a fun x => fAnd (valueF s j x) (valueF s k x)),
    fAnd (numeralF 2 tag)
      (fExIn a fun x => fExIn a fun y =>
        fAnds [valueF s j x, valueF s k y, fMem x y]),
    fAnd (numeralF 3 tag) (fImp (valueF t j s) (valueF t k s)),
    fAnd (numeralF 4 tag) (fAll fun q =>
      fImp (fAnd (assignmentF a d q) (agreesOffF d s q j)) (valueF t k q))]

def satisfactionTableF (a d l g t : ℕ) : Expr :=
  fAnd
    (fAllIn t fun p => fExIn l fun i => fEx fun s =>
      fAnd (assignmentF a d s) (orderedPairF i s p))
    (fAllIn l fun i => fEx fun tag => fEx fun j => fEx fun k =>
      fAnds [
        instructionF g i tag j k,
        validInstructionF d i tag j k,
        fAll fun s => fImp (assignmentF a d s)
          (fIff (valueF t i s) (instructionTruthF a d t s tag j k))])

def definableSubsetF (w a b : ℕ) : Expr :=
  fAnd (subsetF b a) (fExIn w fun d => fExIn w fun l =>
    fExIn l fun root => fExIn d fun z =>
      fEx fun g => fEx fun t => fEx fun e => fEx fun p =>
        fAnds [
          emptyF z,
          successorF root l,
          functionOnF g l,
          satisfactionTableF a d l g t,
          fAll fun j => fIff (fMem j e) (fAnd (fMem j d) (fNot (fEq j z))),
          assignmentF a e p,
          fAllIn a fun x => fIff (fMem x b) (fEx fun q =>
            fAnds [assignmentF a d q, agreesOffF d p q z,
              valueF q z x, valueF t root q])])

def levelClauseF (w g i a : ℕ) : Expr :=
  fAnds [
    fImp (emptyF i) (emptyF a),
    fAllIn i fun j => fImp (successorF j i) (fAll fun b =>
      fImp (valueF g j b) (fAll fun x =>
        fIff (fMem x a) (definableSubsetF w b x))),
    fImp (fAnd (fNot (emptyF i)) (fNot (fExIn i fun j => successorF j i)))
      (fAll fun x => fIff (fMem x a) (fExIn i fun j => fEx fun b =>
        fAnd (valueF g j b) (fMem x b)))]

def vEqualsL : membershipLanguage.Sentence :=
  (fAll fun x => fEx fun w => fEx fun α => fEx fun d =>
    fEx fun g => fEx fun a =>
      fAnds [
        omegaF w, ordinalF α, successorF α d, functionOnF g d,
        fAllIn d fun i => fAll fun b => fImp (valueF g i b) (levelClauseF w g i b),
        valueF g α a, fMem x a]) 0

def baseTheory : membershipLanguage.Theory :=
  {σ | σ ∈ ([
    (fAll fun a => fAll fun b =>
      fImp (fAll fun x => fIff (fMem x a) (fMem x b)) (fEq a b)) 0,
    fEx emptyF 0,
    (fAll fun a => fAll fun b => fEx (unorderedPairF a b)) 0,
    (fAll fun a => fEx fun b => fAll fun x =>
      fIff (fMem x b) (fExIn a fun y => fMem x y)) 0,
    (fAll fun a => fEx fun b => fAll fun x =>
      fIff (fMem x b) (subsetF x a)) 0,
    fEx inductiveF 0,
    (fAll fun a => fImp (fNot (emptyF a))
      (fExIn a fun x => fAllIn x fun y => fNot (fMem y a))) 0
  ] : List membershipLanguage.Sentence)}

def choiceSentence : membershipLanguage.Sentence :=
  (fAll fun a => fImp (fAllIn a fun x => fNot (emptyF x))
    (fEx fun g => fAnd (functionOnF g a)
      (fAllIn a fun x => fExIn x (valueF g x)))) 0

def closePrefix : (n : ℕ) → Form n → membershipLanguage.Sentence
  | 0, p => p
  | n + 1, p => closePrefix n p.all

def separationSentence {n : ℕ} (p : Form (n + 1)) : membershipLanguage.Sentence :=
  let left : Form (n + 3) := fMem (n + 2) (n + 1) (n + 3)
  let right : Form (n + 3) := fMem (n + 2) n (n + 3) ⊓ p.liftAt 2 n
  let body : Form (n + 3) := left.imp right ⊓ right.imp left
  closePrefix n body.all.ex.all

def deltaZero {n : ℕ} (p : Form n) : Prop :=
  ∀ C : (k : ℕ) → Form k → Prop,
    (∀ k, C k .falsum) →
    (∀ k s t, C k (.equal s t)) →
    (∀ k ts, C k (.rel membershipSymbol ts)) →
    (∀ k q r, C k q → C k r → C k (.imp q r)) →
    (∀ (k : ℕ) (j : Fin k) (q : Form (k + 1)), C (k + 1) q →
      C k (.all ((fMem k j.val (k + 1)).imp q))) →
    C n p

def zermelo : membershipLanguage.Theory :=
  baseTheory ∪ {σ | ∃ (n : ℕ) (p : Form (n + 1)), σ = separationSentence p}

def zBQC : membershipLanguage.Theory :=
  insert choiceSentence
    (baseTheory ∪ {σ | ∃ (n : ℕ) (p : Form (n + 1)),
      deltaZero p ∧ σ = separationSentence p})

def transitiveContainmentF : Expr :=
  fAll fun x => fEx fun t => fAnd (transitiveF t) (fMem x t)

def transitiveClosureF : Expr :=
  fAll fun x => fEx fun t =>
    fAnds [transitiveF t, subsetF x t,
      fAll fun u => fImp (fAnd (transitiveF u) (subsetF x u)) (subsetF t u)]

theorem main :
    ¬ (insert (fNot transitiveClosureF 0) (insert vEqualsL zermelo)).IsSatisfiable ∧
    ¬ (insert (fNot transitiveContainmentF 0) (insert vEqualsL zBQC)).IsSatisfiable := by
  sorry

end OMA.S_mo_173405
