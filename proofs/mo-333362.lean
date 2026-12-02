import OMAStatements.S_mo_333362
import Mathlib

namespace W200f
open OMA.S_mo_333362

inductive Hb | h1 | h2 | y | z0 | z1 | z2
  deriving DecidableEq

instance : Fintype Hb :=
  ⟨{.h1, .h2, .y, .z0, .z1, .z2}, by intro x; cases x <;> simp⟩

/-- directed generating relation on the six special vertices -/
def hubR : Hb → Hb → Bool
  | .h1, .h2 => true
  | .h1, .z0 => true
  | .h1, .z1 => true
  | .h1, .z2 => true
  | .y, .z0 => true
  | .y, .z1 => true
  | .y, .z2 => true
  | .z0, .z1 => true
  | .z0, .z2 => true
  | .z1, .z2 => true
  | _, _ => false

abbrev Vx (m : ℕ) := ZMod (2 * m + 1) ⊕ Hb

def R (m : ℕ) : Vx m → Vx m → Prop
  | .inl x, .inl x' => x' = x + 1
  | .inr .h1, .inl x => x ≠ 0
  | .inr .h2, .inl _ => True
  | .inr .y, .inl x => x = 0
  | .inr p, .inr p' => hubR p p' = true
  | _, _ => False

def G (m : ℕ) : SimpleGraph (Vx m) := SimpleGraph.fromRel (R m)

theorem R_hub (m : ℕ) (p p' : Hb) : R m (.inr p) (.inr p') ↔ hubR p p' = true := by
  cases p <;> simp [R]

theorem adj_iff (m : ℕ) (a b : Vx m) : (G m).Adj a b ↔ a ≠ b ∧ (R m a b ∨ R m b a) :=
  SimpleGraph.fromRel_adj _ _ _

section par
variable {m : ℕ}

theorem v1 (hm : 1 ≤ m) : (1 : ZMod (2 * m + 1)).val = 1 := by
  rw [ZMod.val_one_eq_one_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem va1 (hm : 1 ≤ m) (a : ZMod (2 * m + 1)) (h : a.val < 2 * m) :
    (a + 1).val = a.val + 1 := by
  rw [ZMod.val_add, v1 hm, Nat.mod_eq_of_lt (by omega)]

theorem P1 (hm : 1 ≤ m) (a : ZMod (2 * m + 1)) (_h0 : a ≠ 0) (h1 : a + 1 ≠ 0) :
    (a + 1).val % 2 ≠ a.val % 2 := by
  have hlt : a.val < 2 * m + 1 := ZMod.val_lt a
  have hne : a.val ≠ 2 * m := by
    intro h
    apply h1
    have : ((a.val + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := by
      rw [h]; exact ZMod.natCast_self _
    rw [← this]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [va1 hm a (by omega)]
  omega

theorem P2 (hm : 1 ≤ m) : (1 : ZMod (2 * m + 1)).val % 2 = 1 := by
  rw [v1 hm]

theorem P3 (hm : 1 ≤ m) (a : ZMod (2 * m + 1)) (h1 : a + 1 = 0) : a.val % 2 = 0 := by
  have hlt : a.val < 2 * m + 1 := ZMod.val_lt a
  by_cases h : a.val < 2 * m
  · have := va1 hm a h
    rw [h1] at this
    simp at this
  · have : a.val = 2 * m := by omega
    rw [this]
    simp

/-- rim colouring: special colour `s` at `j`, alternating 2, 3 elsewhere -/
def rc (j : ZMod (2 * m + 1)) (s : Fin 4) (x : ZMod (2 * m + 1)) : Fin 4 :=
  if x = j then s else if (x - j).val % 2 = 1 then 3 else 2

theorem rc_self (j : ZMod (2 * m + 1)) (s : Fin 4) : rc j s j = s := by simp [rc]

theorem rc_ne (j : ZMod (2 * m + 1)) (s : Fin 4) (x : ZMod (2 * m + 1)) (hx : x ≠ j) :
    rc j s x = 2 ∨ rc j s x = 3 := by
  unfold rc
  rw [if_neg hx]
  split_ifs <;> simp

theorem rc_step (hm : 1 ≤ m) (j : ZMod (2 * m + 1)) (s : Fin 4) (hs : s ≠ 3)
    (x : ZMod (2 * m + 1)) (h : rc j s x = rc j s (x + 1)) : s = 2 ∧ x + 1 = j := by
  by_cases hx : x = j
  · subst hx
    have h1 : x + 1 ≠ x := by
      intro h'
      have h2 : (1 : ZMod (2 * m + 1)) = 0 := by simpa using h'
      have := P2 hm
      rw [h2] at this
      simp at this
    unfold rc at h
    rw [if_pos rfl, if_neg h1] at h
    have h3 : (x + 1 - x).val % 2 = 1 := by
      rw [add_sub_cancel_left]; exact P2 hm
    rw [if_pos h3] at h
    exact absurd h hs
  · by_cases hx1 : x + 1 = j
    · refine ⟨?_, hx1⟩
      unfold rc at h
      rw [if_neg hx, if_pos hx1] at h
      have h3 : (x - j).val % 2 = 0 := by
        apply P3 hm
        rw [← hx1]; ring
      rw [if_neg (by omega)] at h
      exact h.symm
    · exfalso
      unfold rc at h
      rw [if_neg hx, if_neg hx1] at h
      have h4 := P1 hm (x - j) (sub_ne_zero.2 hx) (by
        intro h'
        apply hx1
        have : x + 1 - j = 0 := by rw [← h']; ring
        exact sub_eq_zero.1 this)
      have h5 : x + 1 - j = x - j + 1 := by ring
      rw [h5] at h
      split_ifs at h with p q q <;> omega

def mk6 (a b c d e f : Fin 4) : Hb → Fin 4
  | .h1 => a | .h2 => b | .y => c | .z0 => d | .z1 => e | .z2 => f

def gstd : Hb → Fin 4 := mk6 0 1 0 1 2 3

def G6 : Hb → Hb → Hb → Fin 4
  | .h1, .h2 => mk6 0 0 0 1 2 3
  | .h1, .z0 => mk6 0 1 1 0 2 3
  | .h1, .z1 => mk6 0 1 1 2 0 3
  | .h1, .z2 => mk6 0 1 1 2 3 0
  | .y, .z0 => mk6 0 1 1 1 2 3
  | .y, .z1 => mk6 0 1 1 2 1 3
  | .y, .z2 => mk6 0 1 1 2 3 1
  | .z0, .z1 => mk6 0 1 3 1 1 2
  | .z0, .z2 => mk6 0 1 3 1 2 1
  | .z1, .z2 => mk6 0 1 3 2 1 1
  | _, _ => gstd

def S0 : Hb → Hb → Fin 4
  | .h1, .h2 => 1
  | _, _ => 0

theorem G6_prop : ∀ p p' : Hb, hubR p p' = true →
    G6 p p' .h1 = 0 ∧ (G6 p p' .h2 = 0 ∨ G6 p p' .h2 = 1) ∧ G6 p p' .h2 ≠ S0 p p' ∧
    G6 p p' .y ≠ S0 p p' ∧ (S0 p p' = 0 ∨ S0 p p' = 1) ∧
    ∀ a b, hubR a b = true → G6 p p' a = G6 p p' b → a = p ∧ b = p' := by
  decide

theorem gstd_prop : ∀ a b : Hb, hubR a b = true → gstd a ≠ gstd b := by decide

def col (j : ZMod (2 * m + 1)) (s : Fin 4) (g : Hb → Fin 4) : Vx m → Fin 4 :=
  Sum.elim (rc j s) g

theorem dconf (hm : 1 ≤ m) (j : ZMod (2 * m + 1)) (s : Fin 4) (hs : s ≠ 3) (a b : Vx m)
    (hR : R m a b) (hc : col j s gstd a = col j s gstd b) :
    (s = 2 ∧ ∃ x, a = .inl x ∧ b = .inl j ∧ x + 1 = j) ∨
    (s = 0 ∧ j ≠ 0 ∧ a = .inr .h1 ∧ b = .inl j) ∨
    (s = 1 ∧ a = .inr .h2 ∧ b = .inl j) ∨
    (s = 0 ∧ j = 0 ∧ a = .inr .y ∧ b = .inl 0) := by
  rcases a with x | p <;> rcases b with x' | p'
  · have hx' : x' = x + 1 := hR
    subst hx'
    obtain ⟨h1, h2⟩ := rc_step hm j s hs x hc
    exact Or.inl ⟨h1, x, rfl, by rw [h2], h2⟩
  · exact absurd hR (by simp [R])
  · have hc' : gstd p = rc j s x' := hc
    by_cases hx : x' = j
    · subst hx
      rw [rc_self] at hc'
      cases p
      · have h0 : x' ≠ 0 := hR
        exact Or.inr (Or.inl ⟨hc'.symm, h0, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hc'.symm, rfl, rfl⟩))
      · have h0 : x' = 0 := hR
        subst h0
        exact Or.inr (Or.inr (Or.inr ⟨hc'.symm, rfl, rfl, rfl⟩))
      all_goals exact absurd hR (by simp [R])
    · exfalso
      rcases rc_ne j s x' hx with h | h <;> rw [h] at hc' <;> cases p <;>
        first
        | exact absurd hc' (by decide)
        | exact absurd hR (by simp [R])
  · exact absurd hc (gstd_prop p p' ((R_hub m p p').1 hR))

theorem crit (hm : 1 ≤ m) (u v : Vx m) (huv : R m u v) :
    ∃ c : Vx m → Fin 4, ∀ a b, R m a b → c a = c b → a = u ∧ b = v := by
  rcases u with x | p <;> rcases v with x' | p'
  · have hx' : x' = x + 1 := huv
    subst hx'
    refine ⟨col (x + 1) 2 gstd, fun a b hR hc => ?_⟩
    rcases dconf hm (x + 1) 2 (by decide) a b hR hc with h | h | h | h
    · obtain ⟨_, x0, ha, hb, hx0⟩ := h
      have : x0 = x := add_right_cancel hx0
      rw [ha, hb, this]
      exact ⟨rfl, rfl⟩
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · exact absurd huv (by simp [R])
  · cases p
    · have h0 : x' ≠ 0 := huv
      refine ⟨col x' 0 gstd, fun a b hR hc => ?_⟩
      rcases dconf hm x' 0 (by decide) a b hR hc with h | h | h | h
      · exact absurd h.1 (by decide)
      · exact ⟨h.2.2.1, h.2.2.2⟩
      · exact absurd h.1 (by decide)
      · exact absurd h.2.1 h0
    · refine ⟨col x' 1 gstd, fun a b hR hc => ?_⟩
      rcases dconf hm x' 1 (by decide) a b hR hc with h | h | h | h
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact ⟨h.2.1, h.2.2⟩
      · exact absurd h.1 (by decide)
    · have h0 : x' = 0 := huv
      subst h0
      refine ⟨col 0 0 gstd, fun a b hR hc => ?_⟩
      rcases dconf hm 0 0 (by decide) a b hR hc with h | h | h | h
      · exact absurd h.1 (by decide)
      · exact absurd rfl h.2.1
      · exact absurd h.1 (by decide)
      · exact ⟨h.2.2.1, h.2.2.2⟩
    all_goals exact absurd huv (by simp [R])
  · have hp : hubR p p' = true := (R_hub m p p').1 huv
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := G6_prop p p' hp
    refine ⟨Sum.elim (rc 0 (S0 p p')) (G6 p p'), fun a b hR hc => ?_⟩
    have hs3 : S0 p p' ≠ 3 := by rcases g5 with h | h <;> rw [h] <;> decide
    rcases a with y | q <;> rcases b with y' | q'
    · exfalso
      have hy' : y' = y + 1 := hR
      subst hy'
      have := (rc_step hm 0 (S0 p p') hs3 y hc).1
      rcases g5 with h | h <;> rw [h] at this <;> exact absurd this (by decide)
    · exact absurd hR (by simp [R])
    · exfalso
      have hc' : G6 p p' q = rc 0 (S0 p p') y' := hc
      by_cases hy : y' = 0
      · subst hy
        rw [rc_self] at hc'
        cases q
        · exact (hR : (0 : ZMod (2 * m + 1)) ≠ 0) rfl
        · exact g3 hc'
        · exact g4 hc'
        all_goals exact absurd hR (by simp [R])
      · cases q
        · rw [g1] at hc'
          rcases rc_ne 0 (S0 p p') y' hy with h | h <;> rw [h] at hc' <;>
            exact absurd hc' (by decide)
        · rcases rc_ne 0 (S0 p p') y' hy with h | h <;> rw [h] at hc' <;>
            rcases g2 with h2 | h2 <;> rw [h2] at hc' <;> exact absurd hc' (by decide)
        · exact hy hR
        all_goals exact absurd hR (by simp [R])
    · obtain ⟨e1, e2⟩ := g6 q q' ((R_hub m q q').1 hR) hc
      rw [e1, e2]
      exact ⟨rfl, rfl⟩

theorem adjR (a b : Vx m) (h : R m a b) (hne : a ≠ b) : (G m).Adj a b :=
  (adj_iff m a b).2 ⟨hne, Or.inl h⟩

theorem one_ne (hm : 1 ≤ m) : (1 : ZMod (2 * m + 1)) ≠ 0 := by
  intro h
  have := v1 hm
  rw [h] at this
  simp at this

theorem rim_adj (hm : 1 ≤ m) (x : ZMod (2 * m + 1)) : (G m).Adj (.inl x) (.inl (x + 1)) := by
  refine adjR _ _ rfl ?_
  intro h
  have h1 : x = x + 1 := Sum.inl.inj h
  exact one_ne hm (by simpa using h1.symm)

theorem hub_adj (p p' : Hb) (h : hubR p p' = true) : (G m).Adj (.inr p) (.inr p') := by
  refine adjR _ _ ((R_hub m p p').2 h) ?_
  intro h'
  have : p = p' := Sum.inr.inj h'
  subst this
  revert h
  cases p <;> decide

theorem h1_adj (x : ZMod (2 * m + 1)) (hx : x ≠ 0) : (G m).Adj (.inr .h1) (.inl x) :=
  adjR _ _ hx (by simp)

theorem h2_adj (x : ZMod (2 * m + 1)) : (G m).Adj (.inr .h2) (.inl x) :=
  adjR _ _ trivial (by simp)

theorem y_adj : (G m).Adj (.inr .y) (.inl (0 : ZMod (2 * m + 1))) :=
  adjR _ _ rfl (by simp)

theorem crit_adj (hm : 1 ≤ m) (u v : Vx m) (huv : (G m).Adj u v) :
    ∃ c : Vx m → Fin 4, ∀ a b, (G m).Adj a b → c a = c b →
      (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  rcases ((adj_iff m u v).1 huv).2 with h | h
  · obtain ⟨c, hc⟩ := crit hm u v h
    refine ⟨c, fun a b hab hcab => ?_⟩
    rcases ((adj_iff m a b).1 hab).2 with h' | h'
    · exact Or.inl (hc a b h' hcab)
    · obtain ⟨e1, e2⟩ := hc b a h' hcab.symm
      exact Or.inr ⟨e2, e1⟩
  · obtain ⟨c, hc⟩ := crit hm v u h
    refine ⟨c, fun a b hab hcab => ?_⟩
    rcases ((adj_iff m a b).1 hab).2 with h' | h'
    · obtain ⟨e1, e2⟩ := hc a b h' hcab
      exact Or.inr ⟨e1, e2⟩
    · obtain ⟨e1, e2⟩ := hc b a h' hcab.symm
      exact Or.inl ⟨e2, e1⟩

theorem K5lem : ∀ a b c d e : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    e ≠ b → e ≠ c → e ≠ d → e = a := by
  intro a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [Fin.ext_iff]
  rw [ne_eq, Fin.ext_iff] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  have := e.isLt
  omega

theorem T2 : ∀ u v a b d : Fin 4, u ≠ v → a ≠ u → a ≠ v → b ≠ u → b ≠ v → d ≠ u → d ≠ v →
    a ≠ b → b ≠ d → a = d := by decide

theorem nc4 (hm : 1 ≤ m) : ¬ (G m).Colorable 4 := by
  rintro ⟨c⟩
  have hv : ∀ a b, (G m).Adj a b → c a ≠ c b := fun a b h => c.valid h
  have hy : c (.inr .y) = c (.inr .h1) :=
    K5lem _ _ _ _ _ (hv _ _ (hub_adj .h1 .z0 rfl)) (hv _ _ (hub_adj .h1 .z1 rfl))
      (hv _ _ (hub_adj .h1 .z2 rfl)) (hv _ _ (hub_adj .z0 .z1 rfl))
      (hv _ _ (hub_adj .z0 .z2 rfl)) (hv _ _ (hub_adj .z1 .z2 rfl))
      (hv _ _ (hub_adj .y .z0 rfl)) (hv _ _ (hub_adj .y .z1 rfl)) (hv _ _ (hub_adj .y .z2 rfl))
  have h0 : c (.inl 0) ≠ c (.inr .h1) := by
    rw [← hy]
    exact (hv _ _ y_adj).symm
  have hrim1 : ∀ x : ZMod (2 * m + 1), c (.inl x) ≠ c (.inr .h1) := by
    intro x
    by_cases hx : x = 0
    · rw [hx]; exact h0
    · exact (hv _ _ (h1_adj x hx)).symm
  have hrim2 : ∀ x : ZMod (2 * m + 1), c (.inl x) ≠ c (.inr .h2) :=
    fun x => (hv _ _ (h2_adj x)).symm
  have h12 : c (.inr .h1) ≠ c (.inr .h2) := hv _ _ (hub_adj .h1 .h2 rfl)
  have step : ∀ x : ZMod (2 * m + 1), c (.inl x) = c (.inl (x + 1 + 1)) := fun x =>
    T2 _ _ _ _ _ h12 (hrim1 x) (hrim2 x) (hrim1 (x + 1)) (hrim2 (x + 1)) (hrim1 (x + 1 + 1))
      (hrim2 (x + 1 + 1)) (hv _ _ (rim_adj hm x)) (hv _ _ (rim_adj hm (x + 1)))
  have hind : ∀ t : ℕ, c (.inl ((2 * t : ℕ) : ZMod (2 * m + 1))) = c (.inl 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← ih, step ((2 * t : ℕ) : ZMod (2 * m + 1))]
      congr 2
      push_cast
      ring
  have hfin := hv _ _ (rim_adj hm ((2 * m : ℕ) : ZMod (2 * m + 1)))
  have hz : ((2 * m : ℕ) : ZMod (2 * m + 1)) + 1 = 0 := by
    have := ZMod.natCast_self (2 * m + 1)
    push_cast at this ⊢
    exact this
  rw [hz, hind m] at hfin
  exact hfin rfl

theorem col5 (hm : 1 ≤ m) : (G m).Colorable 5 := by
  obtain ⟨c, hc⟩ := crit_adj hm (.inr .h1) (.inr .h2) (hub_adj .h1 .h2 rfl)
  refine ⟨SimpleGraph.Coloring.mk
    (fun a => if a = .inr .h1 then (4 : Fin 5) else (c a).castSucc) ?_⟩
  intro a b hab
  have hne : a ≠ b := hab.ne
  by_cases ha : a = .inr .h1
  · have hb : b ≠ .inr .h1 := fun h => hne (ha.trans h.symm)
    simp only [ha, if_true, if_neg hb]
    exact (Fin.castSucc_lt_last _).ne'
  · by_cases hb : b = .inr .h1
    · simp only [hb, if_true, if_neg ha]
      exact (Fin.castSucc_lt_last _).ne
    · simp only [if_neg ha, if_neg hb]
      intro h
      have h' : c a = c b := Fin.castSucc_injective _ h
      rcases hc a b hab h' with h | h
      · exact ha h.1
      · exact hb h.2

theorem has_nb (hm : 1 ≤ m) (v : Vx m) : ∃ u, (G m).Adj v u := by
  rcases v with x | p
  · exact ⟨_, rim_adj hm x⟩
  · cases p
    · exact ⟨_, hub_adj .h1 .h2 rfl⟩
    · exact ⟨_, (hub_adj .h1 .h2 rfl).symm⟩
    · exact ⟨_, hub_adj .y .z0 rfl⟩
    · exact ⟨_, (hub_adj .y .z0 rfl).symm⟩
    · exact ⟨_, (hub_adj .y .z1 rfl).symm⟩
    · exact ⟨_, (hub_adj .y .z2 rfl).symm⟩

theorem critical (hm : 1 ≤ m) : Critical (G m) 5 := by
  refine ⟨col5 hm, nc4 hm, ?_, ?_⟩
  · intro v
    obtain ⟨u, hu⟩ := has_nb hm v
    obtain ⟨c, hc⟩ := crit_adj hm v u hu
    refine ⟨SimpleGraph.Coloring.mk (fun w => c w.1) ?_⟩
    intro a b hab hcab
    have hab' : (G m).Adj a.1 b.1 := hab
    rcases hc a.1 b.1 hab' hcab with h | h
    · exact a.2 h.1
    · exact b.2 h.2
  · intro H hlt
    have hle : H ≤ G m := hlt.le
    have hnot : ¬ (G m ≤ H) := not_le_of_gt hlt
    obtain ⟨u, v, huv, hH⟩ : ∃ u v, (G m).Adj u v ∧ ¬ H.Adj u v := by
      by_contra hcon
      exact hnot (fun a b hab => by
        by_contra hH
        exact hcon ⟨a, b, hab, hH⟩)
    obtain ⟨c, hc⟩ := crit_adj hm u v huv
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro a b hab hcab
    rcases hc a b (hle hab) hcab with h | h
    · rw [h.1, h.2] at hab
      exact hH hab
    · rw [h.1, h.2] at hab
      exact hH hab.symm

theorem conn (_hm : 1 ≤ m) : ((G m)ᶜ).Connected := by
  have cadj : ∀ a b : Vx m, a ≠ b → ¬ R m a b → ¬ R m b a → ((G m)ᶜ).Adj a b := by
    intro a b hne h1 h2
    rw [SimpleGraph.compl_adj]
    refine ⟨hne, fun h => ?_⟩
    rcases ((adj_iff m a b).1 h).2 with h | h
    · exact h1 h
    · exact h2 h
  have reach : ∀ v : Vx m, ((G m)ᶜ).Reachable (.inr .y) v := by
    intro v
    rcases v with x | p
    · by_cases hx : x = 0
      · subst hx
        have e1 : ((G m)ᶜ).Adj (.inr .y) (.inr .h1) :=
          cadj _ _ (by simp) (by simp [R, hubR]) (by simp [R, hubR])
        have e2 : ((G m)ᶜ).Adj (.inr .h1) (.inl (0 : ZMod (2 * m + 1))) :=
          cadj _ _ (by simp) (by simp [R]) (by simp [R])
        exact e1.reachable.trans e2.reachable
      · exact (cadj _ _ (by simp) (by simp [R, hx]) (by simp [R])).reachable
    · have e2 : ((G m)ᶜ).Adj (.inr .y) (.inr .h2) :=
        cadj _ _ (by simp) (by simp [R, hubR]) (by simp [R, hubR])
      cases p
      · exact (cadj _ _ (by simp) (by simp [R, hubR]) (by simp [R, hubR])).reachable
      · exact e2.reachable
      · exact SimpleGraph.Reachable.refl _
      all_goals
        exact e2.reachable.trans
          (cadj _ _ (by simp) (by simp [R, hubR]) (by simp [R, hubR])).reachable
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem nb1 (v : Vx m) (h1 : v ≠ .inr .h1) (h2 : v ≠ .inl 0) (h3 : v ≠ .inr .y) :
    (G m).Adj (.inr .h1) v := by
  rcases v with x | p
  · exact h1_adj x (fun h => h2 (by rw [h]))
  · cases p
    · exact absurd rfl h1
    · exact hub_adj .h1 .h2 rfl
    · exact absurd rfl h3
    · exact hub_adj .h1 .z0 rfl
    · exact hub_adj .h1 .z1 rfl
    · exact hub_adj .h1 .z2 rfl

theorem nb2 (v : Vx m) (h1 : v ≠ .inr .h2) (h3 : v ≠ .inr .y) (h4 : v ≠ .inr .z0)
    (h5 : v ≠ .inr .z1) (h6 : v ≠ .inr .z2) : (G m).Adj (.inr .h2) v := by
  rcases v with x | p
  · exact h2_adj x
  · cases p
    · exact (hub_adj .h1 .h2 rfl).symm
    · exact absurd rfl h1
    · exact absurd rfl h3
    · exact absurd rfl h4
    · exact absurd rfl h5
    · exact absurd rfl h6

theorem defic (c : (G m).Coloring (Fin 5)) :
    between (G m) c (c (.inr .h1)) (c (.inr .h2)) ≤ 15 := by
  classical
  unfold between
  have hsub : (Finset.univ : Finset (Vx m × Vx m)).filter
      (fun p => c p.1 = c (.inr .h1) ∧ c p.2 = c (.inr .h2) ∧ (G m).Adj p.1 p.2) ⊆
      ({.inr .h1, .inl 0, .inr .y} : Finset (Vx m)) ×ˢ
      ({.inr .h2, .inr .y, .inr .z0, .inr .z1, .inr .z2} : Finset (Vx m)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨_, hp1, hp2, _⟩ := hp
    rw [Finset.mem_product]
    constructor
    · by_contra hcon
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
      exact c.valid (nb1 p.1 hcon.1 hcon.2.1 hcon.2.2) hp1.symm
    · by_contra hcon
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
      exact c.valid (nb2 p.2 hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2.1 hcon.2.2.2.2) hp2.symm
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_product] at h1
  have h2 : ({.inr .h1, .inl 0, .inr .y} : Finset (Vx m)).card ≤ 3 := Finset.card_le_three
  have h3 : ({.inr .h2, .inr .y, .inr .z0, .inr .z1, .inr .z2} : Finset (Vx m)).card ≤ 5 :=
    Finset.card_le_five
  calc _ ≤ _ := by convert h1
    _ ≤ 3 * 5 := Nat.mul_le_mul h2 h3

end par

end W200f

open OMA.S_mo_333362 in
theorem OMA.solution : type_of% @OMA.S_mo_333362.main := by
  intro hall
  obtain ⟨n₀, h⟩ := hall 5 (by norm_num) (1 / 2) (by norm_num)
  have hm : 1 ≤ n₀ + 100 := by omega
  have hcard : Fintype.card (W200f.Vx (n₀ + 100)) = 2 * (n₀ + 100) + 7 := by
    have h6 : Fintype.card W200f.Hb = 6 := rfl
    simp [W200f.Vx, ZMod.card, h6]
  obtain ⟨c, hc⟩ := h (W200f.Vx (n₀ + 100)) (W200f.G (n₀ + 100)) (by rw [hcard]; omega)
    (W200f.critical hm) (W200f.conn hm)
  have h1 := hc (c (.inr .h1)) (c (.inr .h2)) (c.valid (W200f.hub_adj .h1 .h2 rfl))
  have h2 := W200f.defic c
  have h3 : (between (W200f.G (n₀ + 100)) c (c (.inr .h1)) (c (.inr .h2)) : ℝ) ≤ 15 := by
    exact_mod_cast h2
  rw [hcard] at h1
  push_cast at h1
  have h4 : (0 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_nonneg _
  linarith
