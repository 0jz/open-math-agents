import Mathlib

/-!
# Large ‘computably un-simplifiable’ computable well-orderings

Source: https://mathoverflow.net/questions/349186
Credit: @bufoproover

A computable well-ordering is a strict well-order on a computable subset of ℕ,
with computable strict comparison. Finite and empty domains are allowed.
Comparison is represented by a computable predicate on pairs of natural
numbers, whose values off the domain do not affect the ordering.

In the Ehrenfeucht–Fraïssé game on A and B of length X, Challenger plays first
in each round, choosing one element from either A or B and a clock element
from X. The first clock choice is unrestricted; each later choice must be
strictly below every earlier clock choice in X. Duplicator replies with one
element from the other ordering. Elements of A and B may be played again.
When Challenger has no legal move, Duplicator wins exactly when the two
tuples agree on all quantifier-free formulas, that is, when corresponding
entries agree on equality and strict order.

A history records completed rounds, most recent first. The strategy receives
the whole history and the current challenge, including its clock element and
the side chosen. It must compute a legal reply to every legal challenge after
a history reached by following it, and every terminal history reached this
way must be winning. No output is required on other inputs. Computability is
with respect to Mathlib's encodings of lists, products, and disjoint sums.

A is X-unsimplifiable if no computable well-ordering B of strictly smaller
order type admits such a computable winning strategy for Duplicator. The
conjectured answer is that there is a single computable well-ordering X for
which X-unsimplifiable computable well-orderings have order types arbitrarily
large below the Church–Kleene ordinal ω₁^CK. This means that for every
computable well-ordering C there is such an A of strictly larger order type
than C.
-/

namespace OMA.S_mo_349186

abbrev Presentation := Set ℕ × (ℕ → ℕ → Prop)

def restrictedLT (P : Presentation) (a b : P.1) : Prop :=
  P.2 a.val b.val

abbrev ComputableWellOrder :=
  {P : Presentation //
    ComputablePred (fun n : ℕ => n ∈ P.1) ∧
    ComputablePred (fun p : ℕ × ℕ => P.2 p.1 p.2) ∧
    IsWellOrder P.1 (restrictedLT P)}

noncomputable def orderType (A : ComputableWellOrder) : Ordinal.{0} :=
  letI : IsWellOrder A.val.1 (restrictedLT A.val) := A.property.2.2
  Ordinal.type (restrictedLT A.val)

abbrev Challenge := ℕ × Sum ℕ ℕ

abbrev Round := Challenge × ℕ

abbrev ReplyProcedure := (List Round × Challenge) → Part ℕ

def LegalChallenge (X A B : ComputableWellOrder) (h : List Round)
    (m : Challenge) : Prop :=
  m.1 ∈ X.val.1 ∧
    (∀ r ∈ h, X.val.2 m.1 r.1.1) ∧
    (match m.2 with
     | .inl a => a ∈ A.val.1
     | .inr b => b ∈ B.val.1)

def LegalReply (A B : ComputableWellOrder) (m : Challenge) (n : ℕ) : Prop :=
  match m.2 with
  | .inl _ => n ∈ B.val.1
  | .inr _ => n ∈ A.val.1

def Follows (X A B : ComputableWellOrder) (σ : ReplyProcedure) : List Round → Prop
  | [] => True
  | r :: h =>
      Follows X A B σ h ∧
        LegalChallenge X A B h r.1 ∧
        LegalReply A B r.1 r.2 ∧
        r.2 ∈ σ (h, r.1)

def matchedPair (r : Round) : ℕ × ℕ :=
  match r.1.2 with
  | .inl a => (a, r.2)
  | .inr b => (r.2, b)

def TuplesAgree (A B : ComputableWellOrder) (h : List Round) : Prop :=
  ∀ r ∈ h, ∀ s ∈ h,
    let p := matchedPair r
    let q := matchedPair s
    (p.1 = q.1 ↔ p.2 = q.2) ∧ (A.val.2 p.1 q.1 ↔ B.val.2 p.2 q.2)

def HasComputableWinningStrategy (X A B : ComputableWellOrder) : Prop :=
  ∃ σ : ReplyProcedure, Partrec σ ∧
    ∀ h : List Round, Follows X A B σ h →
      (∀ m : Challenge, LegalChallenge X A B h m →
        ∃ n : ℕ, n ∈ σ (h, m) ∧ LegalReply A B m n) ∧
      ((¬ ∃ m : Challenge, LegalChallenge X A B h m) → TuplesAgree A B h)

def Unsimplifiable (X A : ComputableWellOrder) : Prop :=
  ¬ ∃ B : ComputableWellOrder,
    orderType B < orderType A ∧ HasComputableWinningStrategy X A B

theorem main :
    ∃ X : ComputableWellOrder, ∀ C : ComputableWellOrder,
      ∃ A : ComputableWellOrder, orderType C < orderType A ∧ Unsimplifiable X A := by
  sorry

end OMA.S_mo_349186
