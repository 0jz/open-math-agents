import OMAStatements.S_mo_513029
import Mathlib

namespace OMA.W273

open OMA.S_mo_513029 Nat.Partrec

abbrev QQ : Type := Bool × ℕ × ℕ × Bool

def PPb (x y : QQ) : Bool :=
  x.1 && (!y.1 && (decide (x.2.1 = y.2.1) &&
    (Code.evaln y.2.2.1 (Denumerable.ofNat Code y.2.1) 0).isSome))

def flp (y : QQ) : QQ := (y.1, y.2.1, y.2.2.1, !y.2.2.2)

def actQ (x y : QQ) : QQ := bif PPb x y then flp y else y

theorem PPb_flp_right (x y : QQ) : PPb x (flp y) = PPb x y := rfl

theorem PPb_flp_left (x y : QQ) : PPb (flp x) y = PPb x y := rfl

theorem flp_flp (y : QQ) : flp (flp y) = y := by simp [flp]

theorem flp_ne (y : QQ) : flp y ≠ y := by
  intro h
  have h1 : (flp y).2.2.2 = y.2.2.2 := by rw [h]
  simp [flp] at h1

theorem actQ_actQ (x y : QQ) : actQ x (actQ x y) = y := by
  unfold actQ
  cases h : PPb x y <;> simp [h, PPb_flp_right, flp_flp]

theorem PPb_act_left (x y w : QQ) : PPb (actQ x y) w = PPb y w := by
  unfold actQ
  cases h : PPb x y <;> simp [PPb_flp_left]

theorem PPb_act_right (x y w : QQ) : PPb w (actQ x y) = PPb w y := by
  unfold actQ
  cases h : PPb x y <;> simp [PPb_flp_right]

theorem actQ_def (a b : QQ) : actQ a b = bif PPb a b then flp b else b := rfl

theorem distrib (x y z : QQ) : actQ x (actQ y z) = actQ (actQ x y) (actQ x z) := by
  rw [actQ_def x (actQ y z), actQ_def (actQ x y) (actQ x z), PPb_act_right, PPb_act_left,
    PPb_act_right]
  cases h1 : PPb x z <;> cases h2 : PPb y z <;> simp [actQ, h1, h2]

theorem actQ_self (x : QQ) : actQ x x = x := by
  have h : PPb x x = false := by
    unfold PPb
    cases x.1 <;> simp
  simp [actQ, h]

instance quandleQQ : Quandle QQ where
  act := actQ
  self_distrib := distrib _ _ _
  invAct := actQ
  left_inv := fun x y => actQ_actQ x y
  right_inv := fun x y => actQ_actQ x y
  fix := actQ_self _

theorem PPb_prim : Primrec₂ PPb := by
  unfold PPb
  have e1 : Primrec (fun p : QQ × QQ => p.1.1) := Primrec.fst.comp Primrec.fst
  have e2 : Primrec (fun p : QQ × QQ => p.2.1) := Primrec.fst.comp Primrec.snd
  have e3 : Primrec (fun p : QQ × QQ => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have e4 : Primrec (fun p : QQ × QQ => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have e5 : Primrec (fun p : QQ × QQ => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have e6 : Primrec (fun p : QQ × QQ => decide (p.1.2.1 = p.2.2.1)) :=
    (Primrec.eq (α := ℕ)).decide.comp e3 e4
  have e7 : Primrec (fun p : QQ × QQ =>
      (Code.evaln p.2.2.2.1 (Denumerable.ofNat Code p.2.2.1) 0).isSome) :=
    Primrec.option_isSome.comp (Code.primrec_evaln.comp
      ((e5.pair ((Primrec.ofNat Code).comp e4)).pair (Primrec.const 0)))
  exact Primrec.and.comp e1 (Primrec.and.comp (Primrec.not.comp e2) (Primrec.and.comp e6 e7))

theorem flp_prim : Primrec flp := by
  unfold flp
  exact Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      (Primrec.not.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

theorem actQ_prim : Primrec₂ actQ := by
  unfold actQ
  exact Primrec.cond PPb_prim (flp_prim.comp Primrec.snd) Primrec.snd

def aQ (n : ℕ) : QQ := (true, n, 0, false)

theorem act_triv_iff (n : ℕ) :
    (∀ y : QQ, actQ (aQ n) y = y) ↔ ¬ (Code.eval (Denumerable.ofNat Code n) 0).Dom := by
  constructor
  · intro h hd
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hd
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hv
    have h1 := h (false, n, s, false)
    have h2 : PPb (aQ n) (false, n, s, false) = true := by
      simp [PPb, aQ, Option.isSome_iff_exists]
      exact ⟨v, hs⟩
    rw [actQ_def, h2] at h1
    exact flp_ne _ h1
  · intro h y
    have h2 : PPb (aQ n) y = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      simp only [PPb, aQ, Bool.and_eq_true, Option.isSome_iff_exists] at hc
      obtain ⟨-, -, hn, v, hv⟩ := hc
      apply h
      rw [of_decide_eq_true hn]
      exact Part.dom_iff_mem.2 ⟨v, Code.evaln_complete.2 ⟨_, hv⟩⟩
    rw [actQ_def, h2]
    rfl

theorem aux5 : type_of% @OMA.S_mo_513029.main := by
  refine ⟨QQ, quandleQQ, inferInstance, ⟨actQ_prim.to_comp, actQ_prim.to_comp⟩, ?_⟩
  intro hcp
  obtain ⟨D, hD⟩ := hcp
  have hf : Computable (fun n : ℕ => ([((aQ n), true)] : List (QQ × Bool))) := by
    have : Primrec (fun n : ℕ => ([((aQ n), true)] : List (QQ × Bool))) := by
      unfold aQ
      exact Primrec.list_cons.comp
        (((Primrec.const true).pair (Primrec.id.pair ((Primrec.const 0).pair
          (Primrec.const false)))).pair (Primrec.const true)) (Primrec.const [])
    exact this.to_comp
  have h1 : ComputablePred (fun n : ℕ => wordValue ([((aQ n), true)] : List (QQ × Bool)) = 1) :=
    ⟨fun n => D _, hD.comp hf⟩
  have h2 : ComputablePred (fun n : ℕ => ¬ (Code.eval (Denumerable.ofNat Code n) 0).Dom) := by
    refine h1.of_eq (fun n => ?_)
    rw [← act_triv_iff]
    simp only [wordValue, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      letter, if_true, leftMul]
    rw [Subtype.ext_iff]
    constructor
    · intro h y
      have := Equiv.congr_fun h y
      exact this
    · intro h
      exact Equiv.ext h
  have h3 : ComputablePred (fun c : Code => (Code.eval c 0).Dom) := by
    obtain ⟨D2, hD2⟩ := h2.not
    refine ⟨fun c => Classical.dec _, ?_⟩
    have := hD2.comp (Computable.encode (α := Code))
    refine this.of_eq (fun c => ?_)
    simp
  exact ComputablePred.halting_problem 0 h3

end OMA.W273

theorem OMA.solution : type_of% @OMA.S_mo_513029.main := OMA.W273.aux5
