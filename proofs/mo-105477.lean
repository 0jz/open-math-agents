import OMAStatements.S_mo_105477
import Mathlib

private lemma crtAux (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (b : ℕ → ℕ) : ∃ x, ∀ p ∈ s, Nat.ModEq p x (b p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨x,hx⟩ := ih (fun q h => hs q (Finset.mem_insert_of_mem h))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes (hs p (Finset.mem_insert_self ..)) (hs q (Finset.mem_insert_of_mem hq))).2 (fun e => hp (e ▸ hq)) 
    obtain ⟨v,hv,hw⟩ := Nat.chineseRemainder hcop (b p) x
    refine ⟨v, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact hv
    · exact (hw.of_dvd (Finset.dvd_prod_of_mem _ h)).trans (hx q h)

theorem OMA.solution : type_of% @OMA.S_mo_105477.main := by
  intro z y a hz hc
  let s := (Finset.range z).filter Nat.Prime
  let M := ∏ q ∈ s, q
  have hs : ∀ p ∈ s, Nat.Prime p := fun p h => (Finset.mem_filter.mp h).2
  have hm : 0 < M := Finset.prod_pos (fun p h => (hs p h).pos)
  let b := fun p => p - ((z+1+a p) % p)
  obtain ⟨x,hx⟩ := crtAux s hs b
  let n := z+1+x%M
  have hn : z < n := by dsimp [n]; omega
  have hd : ∀ p, Nat.Prime p → p < z → p ∣ n+a p := by
    intro p hp hlt
    have h : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hp⟩
    have he : Nat.ModEq p (x%M) (b p) := ((Nat.mod_modEq x M).of_dvd (Finset.dvd_prod_of_mem _ h)).trans (hx p h)
    have he' := he.add (Nat.ModEq.refl (z+1+a p))
    have hh := Nat.mod_lt (z+1+a p) hp.pos
    change (x%M+(z+1+a p))%p = (p-(z+1+a p)%p+(z+1+a p))%p at he'
    apply Nat.dvd_of_mod_eq_zero
    change (z+1+x%M+a p)%p = 0
    rw [show z+1+x%M+a p = x%M+(z+1+a p) by omega, he', ← Nat.add_mod_mod, Nat.sub_add_cancel hh.le, Nat.mod_self]
  refine ⟨n,hn,?_,hd,?_⟩
  · change z+1+x%M ≤ z+M
    have := Nat.mod_lt x hm; omega
  · intro k hk hky hprime
    obtain ⟨p,hp,hlt,he⟩ := hc k hk hky
    have hdiv : p ∣ n+k := Nat.dvd_of_mod_eq_zero ((he.add_left n).trans (Nat.modEq_zero_iff_dvd.mpr (hd p hp hlt)))
    rcases (Nat.dvd_prime hprime).mp hdiv with h|h <;> have := hp.two_le <;> omega
