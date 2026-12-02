import OMAStatements.S_mo_143389
import Mathlib

namespace OMA.W263

open Finset

theorem card_step (p : ℕ → Prop) [DecidablePred p] (t : ℕ) :
    ((range (t + 1)).filter p).card = ((range t).filter p).card + if p t then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

def vis {V : Type} [DecidableEq V] (w : ℕ → V) (T : ℕ) (u : V) : ℕ :=
  ((range (T + 1)).filter (fun s => w s = u)).card

def dep {V : Type} [DecidableEq V] (w : ℕ → V) (t : ℕ) (u y : V) : ℕ :=
  ((range t).filter (fun s => w s = u ∧ w (s + 1) = y)).card

theorem uses_mono {V : Type} [DecidableEq V] (w : ℕ → V) {t T : ℕ} (h : t ≤ T) (a b : V) :
    OMA.S_mo_143389.uses w t a b ≤ OMA.S_mo_143389.uses w T a b := by
  unfold OMA.S_mo_143389.uses
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem dep_le_uses {V : Type} [DecidableEq V] (w : ℕ → V) (t : ℕ) (u y : V) :
    dep w t u y ≤ OMA.S_mo_143389.uses w t u y := by
  unfold dep OMA.S_mo_143389.uses
  apply Finset.card_le_card
  intro s hs
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, by rw [hs.2.1, hs.2.2]⟩

theorem dep_le_uses' {V : Type} [DecidableEq V] (w : ℕ → V) (t : ℕ) (u z : V) :
    dep w t z u ≤ OMA.S_mo_143389.uses w t u z := by
  unfold dep OMA.S_mo_143389.uses
  apply Finset.card_le_card
  intro s hs
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, by rw [hs.2.1, hs.2.2]; exact Sym2.eq_swap⟩

theorem uses_le_vis {V : Type} [DecidableEq V] (w : ℕ → V) (T : ℕ) (u z : V) :
    OMA.S_mo_143389.uses w T u z ≤ 2 * vis w T z := by
  unfold OMA.S_mo_143389.uses vis
  have hsub : (range T).filter (fun s => s(w s, w (s + 1)) = s(u, z)) ⊆
      (range T).filter (fun s => w s = z) ∪ (range T).filter (fun s => w (s + 1) = z) := by
    intro s hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases Sym2.eq_iff.mp hs.2 with h | h
    · exact Or.inr ⟨hs.1, h.2⟩
    · exact Or.inl ⟨hs.1, h.1⟩
  have h1 : ((range T).filter (fun s => w s = z)).card ≤
      ((range (T + 1)).filter (fun s => w s = z)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ T)))
  have h2 : ((range T).filter (fun s => w (s + 1) = z)).card ≤
      ((range (T + 1)).filter (fun s => w s = z)).card := by
    apply Finset.card_le_card_of_injOn (fun s => s + 1)
    · intro s hs
      have hs' := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
      apply Finset.mem_coe.mpr
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (show s + 1 < T + 1 by have := Finset.mem_range.mp hs'.1; omega), hs'.2⟩
    · intro a _ b _ hab
      exact Nat.succ_injective hab
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le ((range T).filter (fun s => w s = z))
    ((range T).filter (fun s => w (s + 1) = z))
  omega

theorem key {V : Type} [DecidableEq V] (G : SimpleGraph V) (w : ℕ → V)
    (hw : OMA.S_mo_143389.IsGreedyWalk G w) (T m : ℕ) (u z y : V) (huz : G.Adj u z)
    (hm : OMA.S_mo_143389.uses w T u z ≤ m) :
    ∀ t, t ≤ T → dep w t u y ≤ m + 1 + dep w t z u ∧
      (∀ t', t = t' + 1 → w t' = z → w t = u → dep w t u y + 1 ≤ m + 1 + dep w t z u) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨by simp [dep], ?_⟩
    intro t' h
    omega
  | succ t ih =>
    intro htT
    have IH := ih (by omega)
    have e1 : dep w (t + 1) u y = dep w t u y + if (w t = u ∧ w (t + 1) = y) then 1 else 0 :=
      card_step (fun s => w s = u ∧ w (s + 1) = y) t
    have e2 : dep w (t + 1) z u = dep w t z u + if (w t = z ∧ w (t + 1) = u) then 1 else 0 :=
      card_step (fun s => w s = z ∧ w (s + 1) = u) t
    by_cases h1 : w t = u ∧ w (t + 1) = y
    · rw [if_pos h1] at e1
      have hnz : ¬ (w t = z ∧ w (t + 1) = u) := by
        rintro ⟨h, _⟩
        exact huz.ne (h1.1.symm.trans h)
      rw [if_neg hnz] at e2
      constructor
      · rcases Nat.eq_zero_or_pos t with h0 | hpos
        · subst h0
          have : dep w 0 u y = 0 := by simp [dep]
          omega
        · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          by_cases hz : w t' = z
          · have := IH.2 t' rfl hz h1.1
            omega
          · have hadj : G.Adj (w (t' + 1)) z := by rw [h1.1]; exact huz
            have hr := (hw.2.2 t' z hadj (fun h => hz h.symm)).2
            rw [h1.1] at hr
            have h1' : w (t' + 2) = y := h1.2
            rw [h1'] at hr
            have a1 := dep_le_uses w (t' + 1) u y
            have a2 := uses_mono w (show t' + 1 ≤ T by omega) u z
            omega
      · intro t'' ht'' hz hu
        have : t'' = t := by omega
        subst this
        exact absurd (h1.1.symm.trans hz) huz.ne
    · rw [if_neg h1] at e1
      constructor
      · have := IH.1
        split_ifs at e2 <;> omega
      · intro t'' ht'' hz hu
        have : t'' = t := by omega
        subst this
        rw [if_pos ⟨hz, hu⟩] at e2
        have := IH.1
        omega

theorem vis_step {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : ℕ → V)
    (hw : OMA.S_mo_143389.IsGreedyWalk G w) (T c : ℕ) (u z : V) (huz : G.Adj u z)
    (hz : vis w T z ≤ c) :
    vis w T u ≤ Fintype.card V * (2 * (2 * c) + 1) + 1 := by
  have hm : OMA.S_mo_143389.uses w T u z ≤ 2 * c := by
    have := uses_le_vis w T u z
    omega
  have hdep : ∀ y, dep w T u y ≤ 2 * (2 * c) + 1 := by
    intro y
    have h1 := (key G w hw T (2 * c) u z y huz hm T le_rfl).1
    have h2 := dep_le_uses' w T u z
    omega
  have e : vis w T u = ((range T).filter (fun s => w s = u)).card + if w T = u then 1 else 0 :=
    card_step (fun s => w s = u) T
  have hD : ((range T).filter (fun s => w s = u)).card = ∑ y : V, dep w T u y := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun s => w (s + 1)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro y _
    unfold dep
    rw [Finset.filter_filter]
  have hS : ∑ y : V, dep w T u y ≤ Fintype.card V * (2 * (2 * c) + 1) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset V) (fun y => dep w T u y)
      (2 * (2 * c) + 1) (fun y _ => hdep y)
    simpa using this
  split_ifs at e <;> omega

def cc (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => N * (2 * (2 * cc N r) + 1) + 1 + cc N r

theorem cc_mono (N : ℕ) : Monotone (cc N) :=
  monotone_nat_of_le_succ (fun r => by simp [cc])

theorem walk_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : ℕ → V)
    (hw : OMA.S_mo_143389.IsGreedyWalk G w) (T : ℕ) :
    ∀ (a b : V) (p : G.Walk a b) (k : ℕ), vis w T a ≤ cc (Fintype.card V) k →
      vis w T b ≤ cc (Fintype.card V) (k + p.length) := by
  intro a b p
  induction p with
  | nil => intro k hk; simpa using hk
  | cons h p ih =>
    intro k hk
    have h1 := vis_step G w hw T _ _ _ h.symm hk
    have h3 := ih (k + 1) (by simp only [cc]; omega)
    have e : k + (p.length + 1) = k + 1 + p.length := by omega
    rw [SimpleGraph.Walk.length_cons, e]
    exact h3

theorem aux : ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → ∀ w : ℕ → V, OMA.S_mo_143389.IsGreedyWalk G w →
      ∀ v : V, ∃ t ≤ f (Fintype.card V), w t = v := by
  refine ⟨fun N => N * cc N N, ?_⟩
  intro V _ _ G hG w hw v
  by_contra hne
  have hv : vis w (Fintype.card V * cc (Fintype.card V) (Fintype.card V)) v = 0 := by
    unfold vis
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs hws
    exact hne ⟨s, show s ≤ Fintype.card V * cc (Fintype.card V) (Fintype.card V) by
      have := Finset.mem_range.mp hs; omega, hws⟩
  have hall : ∀ u, vis w (Fintype.card V * cc (Fintype.card V) (Fintype.card V)) u ≤
      cc (Fintype.card V) (Fintype.card V) := by
    intro u
    obtain ⟨p⟩ := hG.preconnected v u
    have hlen := p.toPath.2.length_lt
    have h1 := walk_bound G w hw _ v u p.toPath.1 0 (by rw [hv]; exact Nat.zero_le _)
    exact h1.trans (cc_mono _ (by omega))
  have hsum : (range (Fintype.card V * cc (Fintype.card V) (Fintype.card V) + 1)).card =
      ∑ u : V, vis w (Fintype.card V * cc (Fintype.card V) (Fintype.card V)) u :=
    Finset.card_eq_sum_card_fiberwise (f := w) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hS := Finset.sum_le_card_nsmul (Finset.univ : Finset V)
    (fun u => vis w (Fintype.card V * cc (Fintype.card V) (Fintype.card V)) u)
    (cc (Fintype.card V) (Fintype.card V)) (fun u _ => hall u)
  rw [Finset.card_range] at hsum
  simp only [Finset.card_univ, smul_eq_mul] at hS
  omega

end OMA.W263

theorem OMA.solution : type_of% @OMA.S_mo_143389.main := OMA.W263.aux
