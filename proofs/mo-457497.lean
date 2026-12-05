import OMAStatements.S_mo_457497

open OMA.S_mo_457497

lemma omaDistanceTwo (u v : Fin 2 → Bool) : distance u v =
    (if u 0 ≠ v 0 then 1 else 0) + (if u 1 ≠ v 1 then 1 else 0) := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [distance, hu]
  by_cases h₀ : u 0 = v 0 <;> by_cases h₁ : u 1 = v 1 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h₀, h₁]

lemma omaSameParity : ∀ a b c d : Bool, (a == b) = (c == d) →
    (if a ≠ c then 1 else 0) + (if b ≠ d then 1 else 0) ≤ (1 : ℕ) →
    a = c ∧ b = d := by decide

lemma omaTwoUpper (s : Finset (Fin 2 → Bool)) (hs : valid s) : s.card ≤ 2 := by
  let p (u : Fin 2 → Bool) : Bool := u 0 == u 1
  have h : Set.InjOn p ↑s := by
    intro u hu v hv hp
    by_contra hne
    have hd := (hs u hu v hv hne).2
    rw [omaDistanceTwo] at hd
    have hbits := omaSameParity (u 0) (u 1) (v 0) (v 1) hp (by omega)
    apply hne
    funext i
    fin_cases i
    · exact hbits.1
    · exact hbits.2
  calc
    s.card = (s.image p).card := (Finset.card_image_of_injOn h).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := by simp

lemma omaTwoLower : ∃ s : Finset (Fin 2 → Bool), valid s ∧ s.card = 2 := by
  let u : Fin 2 → Bool := fun _ => false
  let v : Fin 2 → Bool := fun i => i == 1
  have huv : u ≠ v := by
    intro h
    have hh := congrFun h (1 : Fin 2)
    change false = true at hh
    contradiction
  have hd₁ : distance u v = 1 := by rw [omaDistanceTwo]; decide
  have hd₂ : distance v u = 1 := by rw [omaDistanceTwo]; decide
  refine ⟨{u, v}, ?_, Finset.card_pair huv⟩
  intro x hx y hy hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact (hne rfl).elim | norm_num [hd₁, hd₂]

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  exact ⟨omaTwoUpper, omaTwoLower⟩