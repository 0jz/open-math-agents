import OMAStatements.S_mo_495264
import Mathlib

open OMA.S_mo_495264

private lemma repeatCycle {A : Type} {r : A → A → Prop} {a : A} {p : ℕ}
    (hp : 0 < p) (h : Cyc r a p) (q : ℕ) : Cyc r a (q * p) := by
  obtain ⟨x, hx, he, hs⟩ := h
  refine ⟨fun i => x (i % p), by simpa using hx, by simpa using hx, ?_⟩
  intro i _
  have hl := Nat.mod_lt i hp
  have hh := hs (i % p) hl
  change r (x (i % p)) (x ((i + 1) % p))
  rw [← Nat.mod_add_mod] 
  by_cases ht : i % p + 1 < p
  · simpa [Nat.mod_eq_of_lt ht] using hh
  · have ht' : i % p + 1 = p := by omega
    simpa [ht', he, hx] using hh

 theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by
  classical
  intro A mem
  constructor
  · intro h a b
    apply h mem _ a b <;> try simp
    intro c
    exact ⟨fun _ => c, rfl, rfl, by simp⟩
  · intro nu h a b ha hb
    obtain ⟨p, hp, ha⟩ := ha
    obtain ⟨q, hq, hb⟩ := hb
    let n := q * p
    have ca : Cyc mem a n := repeatCycle hp ha q
    have cb : Cyc mem b n := by simpa [n, Nat.mul_comm] using repeatCycle hq hb p
    apply h n (Nat.mul_pos hq hp) (fun y c => mem y c ∨ ¬ Cyc mem c n) _ a b
    · intro y
      simp [ca]
    · intro y
      simp [cb]
    · intro c hc
      by_contra hn
      obtain ⟨y, hy⟩ := nu c
      exact hy ((hc y).mpr (Or.inr hn))
