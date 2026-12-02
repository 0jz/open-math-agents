import OMAStatements.S_mo_466115
import Mathlib

namespace OMA.W251
open OMA.S_mo_466115

def sg : Face → Face
  | (b, none) => (b, none)
  | (b, some i) => (!b, some (3 * i))

def sgi : Face → Face
  | (b, none) => (b, none)
  | (b, some i) => (!b, some (2 * i))

def sigma : Position where
  toFun := sg
  invFun := sgi
  left_inv := by decide
  right_inv := by decide

def gg : Face → Face
  | (b, none) => (!b, none)
  | (b, some i) => (b, some (3 * i))

theorem gg_surj : Function.Surjective gg := by decide

theorem key : ∀ c : Face, sigma * turn c * sigma⁻¹ = (turn (gg c)) ^ 2 := by
  decide

theorem key_move (cw : Bool) (c : Face) :
    sigma * move 1 cw c * sigma⁻¹ = move 2 cw (gg c) := by
  unfold move
  cases cw
  · simp only [Bool.false_eq_true, if_false, pow_one]
    rw [← key c]
    group
  · simp only [if_true, pow_one]
    exact key c

def phi : Position → Position := fun p => sigma * p * sigma⁻¹
def psi : Position → Position := fun p => sigma⁻¹ * p * sigma

theorem phi_psi (p : Position) : phi (psi p) = p := by
  unfold phi psi; group

theorem psi_phi (p : Position) : psi (phi p) = p := by
  unfold phi psi; group

theorem phi_inj {p q : Position} (h : phi p = phi q) : p = q := by
  rw [← psi_phi p, ← psi_phi q, h]

theorem phi_mul (p q : Position) : phi (p * q) = phi p * phi q := by
  unfold phi; group

theorem step (cw : Bool) (p q : Position) :
    (∃ c : Face, q = move 1 cw c * p) ↔ (∃ c : Face, phi q = move 2 cw c * phi p) := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨gg c, ?_⟩
    rw [phi_mul, ← key_move]
    rfl
  · rintro ⟨c, h⟩
    obtain ⟨d, rfl⟩ := gg_surj c
    refine ⟨d, phi_inj ?_⟩
    rw [h, phi_mul, ← key_move]
    rfl

theorem follows_iff (xs : List Position) : ∀ (p : Position) (cw : Bool),
    follows 1 p cw xs ↔ follows 2 (phi p) cw (xs.map phi) := by
  induction xs with
  | nil => intro p cw; simp [follows]
  | cons q qs ih =>
    intro p cw
    simp only [follows, List.map_cons]
    rw [step cw p q, ih q]

theorem phi_one : phi 1 = 1 := by unfold phi; group

theorem history_iff (xs : List Position) : history 1 xs ↔ history 2 (xs.map phi) := by
  unfold history
  constructor
  · rintro ⟨cw, h⟩
    refine ⟨cw, ?_⟩
    have := (follows_iff xs 1 cw).mp h
    rwa [phi_one] at this
  · rintro ⟨cw, h⟩
    refine ⟨cw, (follows_iff xs 1 cw).mpr ?_⟩
    rwa [phi_one]

theorem map_phi_psi (ys : List Position) : (ys.map psi).map phi = ys := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ys]
  apply List.map_congr_left
  intro a _
  exact phi_psi a

theorem reach_iff (p : Position) : reachable 1 p ↔ reachable 2 (phi p) := by
  unfold reachable
  constructor
  · rintro (rfl | ⟨xs, h⟩)
    · left; exact phi_one
    · right
      refine ⟨xs.map phi, ?_⟩
      have := (history_iff _).mp h
      simpa using this
  · rintro (h | ⟨ys, h⟩)
    · left
      apply phi_inj
      rw [h, phi_one]
    · right
      refine ⟨ys.map psi, (history_iff _).mpr ?_⟩
      rw [List.map_append, map_phi_psi]
      simpa using h

def phiEquiv : Position ≃ Position where
  toFun := phi
  invFun := psi
  left_inv := psi_phi
  right_inv := phi_psi

def ee : States 1 ≃ States 2 := Equiv.subtypeEquiv phiEquiv reach_iff

theorem main_aux : ∃ e : States 1 ≃ States 2,
    e (solved 1) = solved 2 ∧
    ∀ xs : List (States 1),
      history 1 (xs.map (fun p => p.val)) ↔
      history 2 (xs.map (fun p => (e p).val)) := by
  refine ⟨ee, ?_, ?_⟩
  · apply Subtype.ext
    exact phi_one
  · intro xs
    rw [history_iff]
    rw [List.map_map]
    rfl

end OMA.W251

theorem OMA.solution : type_of% @OMA.S_mo_466115.main := OMA.W251.main_aux
