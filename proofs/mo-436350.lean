import OMAStatements.S_mo_436350

open OMA.S_mo_436350

private lemma combine_eq_sum_mod (N : ℕ) (hN : 0 < N) :
    ∀ L : List ℕ, (∀ a ∈ L, a < N) → combine N L = L.sum % N ∧ combine N L < N
  | [], _ => ⟨by simp [combine], hN⟩
  | a :: tail, hL => by
    have ha : a < N := hL a (by simp)
    have htail := combine_eq_sum_mod N hN tail fun x hx => hL x (by simp [hx])
    dsimp [combine]
    have hs_eq : (a + combine N tail) % N = (a + tail.sum) % N := by
      rw [htail.1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    split_ifs with hNs
    · refine ⟨?_, by omega⟩
      have h_sub : (a + combine N tail - N) % N = (a + combine N tail) % N := by
        rw [← Nat.mod_add_mod]
        have := Nat.add_mod_right (a + combine N tail - N) N
        rw [Nat.sub_add_cancel hNs] at this
        simpa using this.symm
      rw [← hs_eq, ← h_sub, Nat.mod_eq_of_lt (by omega)]
    · refine ⟨?_, by omega⟩
      rw [← hs_eq, Nat.mod_eq_of_lt (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc _ N z _ hz_lt
  have hN_eq : N = ((List.finRange k).map p).prod := by
    dsimp [N]
    congr 1
    exact List.ofFn_eq_map
  have hN_pos : 0 < N := by
    rw [hN_eq]
    exact List.prod_pos fun x hx => by
      rw [List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact Nat.pos_of_ne_zero (hp i)
  let L : List ℕ := List.ofFn fun i => lookup p hp hc i (z % p i)
  have hL_lt : ∀ a ∈ L, a < N := by
    intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    dsimp [lookup]
    rw [hN_eq]
    exact Nat.chineseRemainderOfList_lt_prod _ p (List.finRange k) hc
      fun j _ => hp j
  have hcomb : combine N L = L.sum % N := (combine_eq_sum_mod N hN_pos L hL_lt).1
  have h_sum_modEq : ∀ j : Fin k, Nat.ModEq (p j) L.sum z := by
    intro j
    have hL_sum : L.sum = ∑ i : Fin k, lookup p hp hc i (z % p i) := by
      dsimp [L]
      rw [List.sum_ofFn]
    rw [hL_sum]
    have h_term : ∀ i : Fin k,
        Nat.ModEq (p j) (lookup p hp hc i (z % p i)) (if j = i then z % p i else 0) := by
      intro i
      exact (Nat.chineseRemainderOfList (fun m => if m = i then z % p i else 0)
        p (List.finRange k) hc).property j (List.mem_finRange j)
    have h_sum := Nat.ModEq.sum (s := (Finset.univ : Finset (Fin k))) fun i _ => h_term i
    have h_rhs : ∑ i : Fin k, (if j = i then z % p i else 0) = z % p j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [h_rhs] at h_sum
    exact h_sum.trans (Nat.mod_modEq z (p j))
  have h_modEq_N : Nat.ModEq N L.sum z := by
    rw [hN_eq, Nat.modEq_list_map_prod_iff hc]
    intro j _
    exact h_sum_modEq j
  have h_eq_z : combine N L = z := by
    rw [hcomb]
    change L.sum % N = z
    rw [h_modEq_N, Nat.mod_eq_of_lt hz_lt]
  change combine N L < (N + 1) / 2 ↔ 2 * z < N
  rw [h_eq_z]
  omega
