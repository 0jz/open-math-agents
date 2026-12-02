import OMAStatements.S_mo_446259
import Mathlib

namespace OMA.P446259

open OMA.S_mo_446259

def len {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) : ℕ :=
  1 + (Finset.univ.filter (fun u => before p u v)).attach.sup
    (fun u => len p u.1)
termination_by v.val
decreasing_by
  have := (Finset.mem_filter.1 u.2).2.1
  exact this

theorem len_eq {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    len p v = 1 + (Finset.univ.filter (fun u => before p u v)).sup (len p) := by
  rw [len, Finset.sup_attach (s := Finset.univ.filter (fun u => before p u v)) (f := len p)]

theorem before_trans {n : ℕ} {p : Finset (Equiv.Perm (Fin n))} {a b c : Fin n}
    (h1 : before p a b) (h2 : before p b c) : before p a c :=
  ⟨h1.1.trans h2.1, fun q hq => (h1.2 q hq).trans (h2.2 q hq)⟩

theorem le_len_of_before {n : ℕ} {p : Finset (Equiv.Perm (Fin n))} {u v : Fin n}
    (h : before p u v) : len p u + 1 ≤ len p v := by
  rw [len_eq p v]
  have : len p u ≤ (Finset.univ.filter (fun u => before p u v)).sup (len p) :=
    Finset.le_sup (f := len p) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  omega

theorem chain_le {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) :
    ∀ (rest : List (Fin n)) (v : Fin n), (v :: rest).Pairwise (fun v u => before p u v) →
      rest.length + 1 ≤ len p v := by
  intro rest
  induction rest with
  | nil =>
    intro v _
    rw [len_eq]; simp
  | cons u rest ih =>
    intro v hv
    rw [List.pairwise_cons] at hv
    have h1 := ih u hv.2
    have h2 := le_len_of_before (hv.1 u (List.mem_cons_self))
    simp only [List.length_cons]
    omega

theorem chain_exists {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    ∃ rest : List (Fin n), (v :: rest).Pairwise (fun v u => before p u v) ∧
      rest.length + 1 = len p v := by
  induction v using WellFoundedLT.induction with
  | _ v ih =>
    by_cases hne : (Finset.univ.filter (fun u => before p u v)).Nonempty
    · obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup _ hne (len p)
      have hb : before p u v := (Finset.mem_filter.1 hu).2
      obtain ⟨rest, hr1, hr2⟩ := ih u hb.1
      refine ⟨u :: rest, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, hr1⟩
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hb
        · exact before_trans ((List.pairwise_cons.1 hr1).1 w hw) hb
      · rw [len_eq p v, hsup]
        simp only [List.length_cons]
        omega
    · refine ⟨[], by simp, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [len_eq p v, hne]
      simp

end OMA.P446259

theorem OMA.solution : type_of% @OMA.S_mo_446259.main := by
  intro n p
  refine ⟨OMA.P446259.len p, fun v => OMA.P446259.len_eq p v, ?_⟩
  have key : ∀ t : List (Fin n), t.Pairwise (fun v u => OMA.S_mo_446259.before p u v) →
      t.length ≤ Finset.univ.sup (OMA.P446259.len p) := by
    intro t ht
    cases t with
    | nil => simp
    | cons v rest =>
      have h1 := OMA.P446259.chain_le p rest v ht
      have h2 : OMA.P446259.len p v ≤ Finset.univ.sup (OMA.P446259.len p) :=
        Finset.le_sup (Finset.mem_univ v)
      simp only [List.length_cons]
      omega
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨[], by simp, ?_, fun t ht => ?_⟩
    · simp
    · simpa using key t ht
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup _ hne (OMA.P446259.len p)
    obtain ⟨rest, hr1, hr2⟩ := OMA.P446259.chain_exists p v
    refine ⟨v :: rest, hr1, ?_, fun t ht => ?_⟩
    · rw [hv]; simpa using hr2
    · have := key t ht
      rw [hv] at this
      simp only [List.length_cons]
      omega
