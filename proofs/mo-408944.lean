import OMAStatements.S_mo_408944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408944.main := by
  intro V E _ _ _ G _ src dst hG hadj _ hbal H N
  have hcard : ∀ v : V, Nat.card {e : E // src e ∈ ({v} : Set V) ∧ dst e ∉ ({v} : Set V)} =
      (Finset.univ.filter (fun e : E => src e = v)).card := by
    intro v
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun h2 => ?_⟩
      have h3 := hadj e
      rw [h, h2] at h3
      exact G.irrefl h3
  have hconn : ∀ v : V, (G.induce ({v} : Set V)).Connected := by
    intro v
    haveI : Unique (({v} : Set V) : Type) := Set.uniqueSingleton v
    exact SimpleGraph.Connected.of_subsingleton
  by_cases hH : H.Nonempty
  · obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image H
      (fun v => (Finset.univ.filter (fun e : E => src e = v)).card) hH
    refine ⟨{v}, hconn v, ?_⟩
    rw [hcard v]
    have hle : ∀ w ∈ H, (Finset.univ.filter (fun e : E => src e = w)).card +
        (Finset.univ.filter (fun e : E => dst e = w)).card ≤
        2 * (Finset.univ.filter (fun e : E => src e = v)).card := by
      intro w hw
      have h1 : (Finset.univ.filter (fun e : E => src e = w)).card ≤
          (Finset.univ.filter (fun e : E => src e = v)).card := hmax w hw
      have h2 := hbal w
      omega
    calc N ≤ ∑ w ∈ H, 2 * (Finset.univ.filter (fun e : E => src e = v)).card :=
          Finset.sum_le_sum hle
      _ = 2 * H.card * (Finset.univ.filter (fun e : E => src e = v)).card := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  · obtain ⟨v⟩ := hG.nonempty
    refine ⟨{v}, hconn v, ?_⟩
    have hN : N = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty] at hH
      show ∑ w ∈ H, _ = 0
      rw [hH]
      simp
    omega
