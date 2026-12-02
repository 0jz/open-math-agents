import OMAStatements.S_mo_514521
import Mathlib

namespace OMA.W228

open OMA.S_mo_514521

def enc (m o : Hands) (ms os : Bool) : ℕ :=
  ((((m.1.val * 5 + m.2.val) * 5 + o.1.val) * 5 + o.2.val) * 2 + (if ms then 1 else 0)) * 2
    + (if os then 1 else 0)

def tT : ℕ := 3584230023724346459655695491878265813936666110703501098940112242917116415316435562306681559264549747441273193123208638962486439523335331090566769139030172955742607390349598597155415369972981350062459535799443660852521372841909624431382317961518153536145226554463122566219847652801586666091101131228225920429737126319239080637225341817568350103447329165344029170447421337257863034306019891936742107344385820265410829340372703068917334228615831033554563506479938569828157461971887353055910641884695183997875940154684905649807662250827268540066043313315361982783519129443119095755042029162543486038089382590547594567597410825292225251275518035625464109051753533535441992367316270808636882073129823827493430635658553979790256050694313252397214339170304

def tF : ℕ := 389318955630601501841004651536437443638186863555887867976480546129856251593243917970193780988019952384355521842884336495915939603202728564273519264515960931609931487936977473247746970943204837615711732989378083393826159660793478186680951569167770367476851951420376207975261518685962117219486674606585269170447038202989513009103954648618430418909260410572495065319850721731674628344904587269298693538479279398659878613077857610312332856546213948913159557249458595338612716995881236735113010441197702726304768990601713249355152549671695604514377875892531758200445272731362476069677240543142853435995727971747690509762559

def isT (m o : Hands) (ms os : Bool) : Bool := tT.testBit (enc m o ms os)

def isF (m o : Hands) (ms os : Bool) : Bool := tF.testBit (enc m o ms os)

theorem L1 : ∀ (a b : ZMod 5) (ms os : Bool), (a, b) ≠ ((0, 0) : Hands) →
    isT (a, b) (0, 0) ms os = true := by decide +kernel

theorem L2 : ∀ (c d : ZMod 5) (ms os : Bool), isF (0, 0) (c, d) ms os = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem L3a : ∀ (a b c d : ZMod 5) (ms os : Bool) (i j : Fin 2),
    ¬ ((a, b) = ((0, 0) : Hands) ∨ (c, d) = ((0, 0) : Hands)) →
    hand (a, b) i ≠ 0 → hand (c, d) j ≠ 0 →
    isF (hit (c, d) j (hand (a, b) i)) (a, b) os false = true → isT (a, b) (c, d) ms os = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem L3s : ∀ (a b c d : ZMod 5) (ms os : Bool) (e f : ZMod 5),
    ¬ ((a, b) = ((0, 0) : Hands) ∨ (c, d) = ((0, 0) : Hands)) →
    ms = false → e + f = a + b → ¬ ((e = a ∧ f = b) ∨ (e = b ∧ f = a)) →
    isF (c, d) (e, f) os true = true → isT (a, b) (c, d) ms os = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L4 : ∀ (a b c d : ZMod 5) (ms os : Bool),
    ¬ ((a, b) = ((0, 0) : Hands) ∨ (c, d) = ((0, 0) : Hands)) →
    isF (a, b) (c, d) ms os = false →
    (∃ i j : Fin 2, hand (a, b) i ≠ 0 ∧ hand (c, d) j ≠ 0 ∧
      isT (hit (c, d) j (hand (a, b) i)) (a, b) os false = false) ∨
    (∃ e f : ZMod 5, ms = false ∧ e + f = a + b ∧ ¬ ((e = a ∧ f = b) ∨ (e = b ∧ f = a)) ∧
      isT (c, d) (e, f) os true = false) := by
  decide +kernel

theorem key : ∀ (b : Bool) (p : Pos), Forced b p →
    (b = true → isT p.mover p.other p.moverUsedSpecial p.otherUsedSpecial = true) ∧
    (b = false → isF p.mover p.other p.moverUsedSpecial p.otherUsedSpecial = true) := by
  intro b p h
  induction h with
  | otherLost p h1 h2 =>
    obtain ⟨⟨a, b⟩, ⟨c, d⟩, ms, os⟩ := p
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    simp only at h1 h2 ⊢
    rw [h1]
    exact L1 a b ms os h2
  | moverLost p h1 =>
    obtain ⟨⟨a, b⟩, ⟨c, d⟩, ms, os⟩ := p
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    simp only at h1 ⊢
    rw [h1]
    exact L2 c d ms os
  | move p q hm hq ih =>
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have ihF := ih.2 rfl
    cases hm with
    | attack i j ho h1 h2 =>
      obtain ⟨⟨a, b⟩, ⟨c, d⟩, ms, os⟩ := p
      exact L3a a b c d ms os i j ho h1 h2 ihF
    | special e f ho h1 h2 h3 =>
      obtain ⟨⟨a, b⟩, ⟨c, d⟩, ms, os⟩ := p
      refine L3s a b c d ms os e f ho h1 h2 ?_ ihF
      intro hh
      apply h3
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Set.pair_comm _ _
  | allMoves p ho hall ih =>
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    obtain ⟨⟨a, b⟩, ⟨c, d⟩, ms, os⟩ := p
    by_contra hF
    simp only [Bool.not_eq_true] at hF
    rcases L4 a b c d ms os ho hF with ⟨i, j, h1, h2, h3⟩ | ⟨e, f, h1, h2, h3, h4⟩
    · have := (ih _ (Move.attack ⟨(a, b), (c, d), ms, os⟩ i j ho h1 h2)).1 rfl
      simp only at this
      rw [h3] at this
      exact Bool.false_ne_true this
    · have hne : ({e, f} : Set (ZMod 5)) ≠ {a, b} := by
        intro hs
        apply h3
        rcases Set.pair_eq_pair_iff.mp hs with h | h
        · exact Or.inl h
        · exact Or.inr h
      have := (ih _ (Move.special ⟨(a, b), (c, d), ms, os⟩ e f ho h1 h2 hne)).1 rfl
      simp only at this
      rw [h4] at this
      exact Bool.false_ne_true this

theorem startT : isT (1, 1) (1, 1) false false = false := by decide +kernel

theorem startF : isF (1, 1) (1, 1) false false = false := by decide +kernel

end OMA.W228

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514521.main) := by
  intro h
  rcases h with h | h
  · have := (OMA.W228.key true _ h).1 rfl
    have h2 := OMA.W228.startT
    simp only [OMA.S_mo_514521.start] at this
    rw [h2] at this
    exact Bool.false_ne_true this
  · have := (OMA.W228.key false _ h).2 rfl
    have h2 := OMA.W228.startF
    simp only [OMA.S_mo_514521.start] at this
    rw [h2] at this
    exact Bool.false_ne_true this
