import OMAReductions.R_oeis_a292569_R1

-- Credit: @CheeseKirby
namespace OMA.DecimalPair

private abbrev D (p : ℕ) := Nat.digits 10 p
private abbrev Same (a b : ℕ) := ∀ x, x ∈ D a ↔ x ∈ D b

private theorem consD {a b : ℕ} (ha : a < 10) (h : a ≠ 0 ∨ b ≠ 0) :
    D (a + 10*b) = a :: D b := Nat.digits_add 10 (by decide) a b ha h

-- Erase a low digit when it already occurs higher up. The highest digit survives.
private theorem compress (p : ℕ) : ∃ q, (q = 0 ↔ p = 0) ∧ Same q p ∧ (D q).Nodup := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp : p = 0
    · subst p
      exact ⟨0, Iff.rfl, fun _ => Iff.rfl, by simp [D]⟩
    let a := p % 10
    let b := p / 10
    have ha : a < 10 := Nat.mod_lt _ (by decide)
    have eqp : a + 10*b = p := by dsimp [a,b]; omega
    have hab : a ≠ 0 ∨ b ≠ 0 := by omega
    obtain ⟨q, hz, hs, hn⟩ := ih b (by dsimp [b]; omega)
    have dp : D p = a :: D b := eqp ▸ consD ha hab
    by_cases hm : a ∈ D q
    · have hq : q ≠ 0 := by intro e; simp [e,D] at hm
      refine ⟨q, by simp [hp,hq], ?_, hn⟩
      intro x
      rw [dp, List.mem_cons]
      exact ⟨fun hx => Or.inr ((hs x).mp hx), fun h => h.elim (fun e => e ▸ hm) (hs x).mpr⟩
    · have hab' : a ≠ 0 ∨ q ≠ 0 := by tauto
      have hq : a + 10*q ≠ 0 := by omega
      refine ⟨a+10*q, ⟨fun h => (hq h).elim,fun h => (hp h).elim⟩, ?_, ?_⟩
      · intro x
        simp only [consD ha hab',dp,List.mem_cons,hs x]
      · simpa only [consD ha hab',List.nodup_cons] using And.intro hm hn

private theorem small (p : ℕ) : ∃ q < 10^10, (q = 0 ↔ p = 0) ∧ Same q p := by
  obtain ⟨q,hz,hs,hn⟩ := compress p
  have sub : (D q).toFinset ⊆ Finset.range 10 := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.digits_lt_base (by decide : 1 < 10) (List.mem_toFinset.mp hx))
  have len := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn, Finset.card_range] at len
  exact ⟨q, (Nat.lt_base_pow_length_digits (m := q) (by decide : 1 < 10)).trans_le
    (Nat.pow_le_pow_right (by decide) len),hz,hs⟩

private theorem last_mem (v : ℕ) (h : v ≠ 0) : v % 10 ∈ D v := by
  change _ ∈ Nat.digits 10 v
  rw [Nat.digits_eq_cons_digits_div (by decide) h]
  simp

private theorem joint (p : ℕ) : ∃ q < 10^12, (q = 0 ↔ p = 0) ∧ Same q p ∧ Same (q+1) (p+1) ∧
    (p % 10 ≠ 9 → q < 10^11) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp : p = 0
    · subst p
      exact ⟨0,by decide,Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => by decide⟩
    let a := p % 10
    let b := p / 10
    have ha : a < 10 := Nat.mod_lt _ (by decide)
    have eqp : a+10*b = p := by dsimp [a,b]; omega
    have hab : a ≠ 0 ∨ b ≠ 0 := by omega
    have dp : D p = a :: D b := eqp ▸ consD ha hab
    by_cases h9 : a = 9
    · have d9 : D p = 9 :: D b := h9 ▸ dp
      have ds : D (p+1) = 0 :: D (b+1) := by
        rw [show p+1 = 0+10*(b+1) by omega]
        exact consD (by decide) (Or.inr (by omega))
      obtain ⟨q,hq,hz,hs,ht,hshort⟩ := ih b (by dsimp [b]; omega)
      by_cases hb : b % 10 = 9
      · have b9 : 9 ∈ D b := hb ▸ last_mem b (by omega)
        have b0 : 0 ∈ D (b+1) := (show (b+1)%10 = 0 by omega) ▸ last_mem (b+1) (by omega)
        refine ⟨q,hq,⟨fun h => by have hh := hz.mp h; omega, fun h => (hp h).elim⟩,?_,?_,fun hn => (hn h9).elim⟩
        · intro x
          rw [d9,List.mem_cons,hs]
          exact ⟨Or.inr,fun h => h.elim (fun e => e ▸ b9) id⟩
        · intro x
          rw [ds,List.mem_cons,ht]
          exact ⟨Or.inr,fun h => h.elim (fun e => e ▸ b0) id⟩
      · have hq' := hshort hb
        refine ⟨9+10*q,by omega,by simp [hp],?_,?_,fun hn => (hn h9).elim⟩
        · intro x
          simp only [consD (a:=9) (b:=q) (by decide) (Or.inl (by decide)),d9,List.mem_cons,hs x]
        · intro x
          rw [show 9+10*q+1 = 0+10*(q+1) by omega,consD (by decide) (Or.inr (by omega)),ds]
          simp only [List.mem_cons,ht x]
    · obtain ⟨q,hq,hz,hs⟩ := small b
      have hab' : a ≠ 0 ∨ q ≠ 0 := by tauto
      have eqs : p+1 = (a+1)+10*b := by omega
      have a1 : a+1 < 10 := by omega
      have s1 : a+1 ≠ 0 := by omega
      have nonzero : a+10*q ≠ 0 := by omega
      refine ⟨a+10*q,by omega,⟨fun h => (nonzero h).elim,fun h => (hp h).elim⟩,?_,?_,fun _ => by omega⟩
      · intro x
        simp only [consD ha hab',dp,List.mem_cons,hs x]
      · intro x
        rw [eqs,show a+10*q+1 = (a+1)+10*q by omega]
        simp only [consD a1 (Or.inl s1),List.mem_cons,hs x]

end OMA.DecimalPair

theorem OMA.solution : OMA.R_oeis_a292569_R1.H1 := by
  intro p
  obtain ⟨q,hq,hz,hs,ht,_⟩ := OMA.DecimalPair.joint p
  exact ⟨q,hq,hz,hs,ht⟩
