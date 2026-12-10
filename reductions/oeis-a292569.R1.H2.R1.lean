import OMAReductions.R_oeis_a292569_R1

/-! A finite tail test for OEIS A292569.
Instead of enumerating up to 10^12 possible high prefixes, keep only a pivot
in {0,...,8} and a Boolean recording a terminal run of nines. The pivot is the
digit raised by one when the high prefix is incremented (a leading implicit
zero is allowed). The two conditions below are sufficient; neither the large
finite computation nor the original conjecture is asserted here.
Credit: @CheeseKirby. -/
namespace OMA.R_oeis_a292569_R1_H2_R1
open OMA.S_oeis_a292569

abbrev B : ℕ := 10^10

/-- Membership among exactly k low decimal positions, with leading zeroes. -/
def seen : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => False
  | k+1,r,x => x = r % 10 ∨ seen k (r/10) x

/-- The case with no high prefix: at most 9·9! pandigital ten-digit inputs. -/
def H1 : Prop := ∀ r < B, Pandigital r → ∃ M < B, Pandigital M ∧ Pandigital (r+M)

/-- For every low word there are nine pivot values and two carry-pattern classes.
If the low word contains nine, use one common test per pivot, regardless of tail.
Each test asks for just one ten-digit permutation M. -/
def H2 : Prop := ∀ r < B, ∀ d < 9, ∀ tail : Bool, (tail=false ∨ ¬ seen 10 r 9) →
  ∃ M < B, Pandigital M ∧
  ∀ x < 10, if r+M < B then
    seen 10 r x → (seen 10 r 9 ∨ x ≠ (if tail then 9 else d)) → seen 10 (r+M) x
  else
    (seen 10 r x ∨ x=d ∨ (tail=true ∧ x=9)) →
    x ≠ d+1 → (tail=true → x ≠ 0) → seen 10 (r+M-B) x

private abbrev D (n : ℕ) := Nat.digits 10 n

private theorem padding (k r : ℕ) (hr : r < 10^k) {p : ℕ} (hp : p ≠ 0) (x : ℕ) :
    x ∈ D (r+10^k*p) ↔ seen k r x ∨ x ∈ D p := by
  induction k generalizing r with
  | zero =>
    have e : r = 0 := by simpa using hr
    simp [e,seen]
  | succ k ih =>
    have hc : r % 10 < 10 := Nat.mod_lt _ (by decide)
    have hdiv : r/10 < 10^k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      simpa [pow_succ] using hr
    have ht : r/10 + 10^k*p ≠ 0 := by positivity
    have er : r = r%10+10*(r/10) := by omega
    have e : r+10^(k+1)*p = r%10+10*(r/10+10^k*p) := by
      rw [pow_succ]
      calc
        r+10^k*10*p = (r%10+10*(r/10))+10^k*10*p := congrArg (· + 10^k*10*p) er
        _ = _ := by ring
    rw [e]
    change x ∈ Nat.digits 10 _ ↔ _
    rw [Nat.digits_add 10 (by decide) _ _ hc (Or.inr ht),List.mem_cons]
    change x = r%10 ∨ x ∈ D (r/10 + 10^k*p) ↔ _
    rw [ih _ hdiv]
    simp only [seen]
    tauto

/-- A high prefix and its successor can lose only the pivot or a carried nine. -/
private theorem pivot (p : ℕ) : ∃ d < 9, ∃ tail : Bool,
    (p ≠ 0 → (if tail then 9 else d) ∈ D p) ∧ d+1 ∈ D (p+1) ∧
    (tail=true → 0 ∈ D (p+1)) ∧
    ∀ x ∈ D p, x ≠ d → (tail=true → x ≠ 9) → x ∈ D (p+1) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h0 : p = 0
    · subst p
      exact ⟨0,by decide,false,by simp,by decide,by simp,by simp [D]⟩
    let a := p%10
    let b := p/10
    have ha : a<10 := Nat.mod_lt _ (by decide)
    have e : a+10*b=p := by dsimp [a,b]; omega
    have dp : D p = a :: D b :=
      e ▸ Nat.digits_add 10 (by decide) a b ha (by omega)
    by_cases h9 : a=9
    · have ds : D (p+1) = 0 :: D (b+1) := by
        rw [show p+1=0+10*(b+1) by omega]
        exact Nat.digits_add 10 (by decide) _ _ (by decide) (Or.inr (by omega))
      obtain ⟨d,hd,t,_,hnew,_,hkeep⟩ := ih b (by dsimp [b]; omega)
      refine ⟨d,hd,true,?_,?_,?_,?_⟩
      · intro _; simp [dp,h9]
      · rw [ds]; exact List.mem_cons_of_mem _ hnew
      · intro _; rw [ds]; exact List.mem_cons_self
      · intro x hx xd x9
        have xb : x ∈ D b := by
          rcases dp ▸ hx with h
          exact (List.mem_cons.mp h).resolve_left (by simpa [h9] using x9 rfl)
        rw [ds]
        exact List.mem_cons_of_mem _ (hkeep x xb xd (fun _ => x9 rfl))
    · have hu : a+1<10 := by omega
      have ds : D (p+1) = (a+1) :: D b := by
        rw [show p+1=(a+1)+10*b by omega]
        exact Nat.digits_add 10 (by decide) _ _ hu (Or.inl (by omega))
      refine ⟨a,by omega,false,?_,?_,by simp,?_⟩
      · intro _; simp [dp]
      · rw [ds]; exact List.mem_cons_self
      · intro x hx xd _
        rw [ds]; exact List.mem_cons_of_mem _ ((List.mem_cons.mp (dp ▸ hx)).resolve_left xd)

/-- The same finite tests suffice even without an a priori bound on N. -/
theorem all_inputs (short : H1) (test : H2) (N : ℕ) (hN : Pandigital N) :
    ∃ M < B, Pandigital M ∧ Pandigital (N+M) := by
  classical
  let p := N/B
  let r := N%B
  have hr : r < B := Nat.mod_lt _ (by decide)
  have e : N = r+B*p := by dsimp [r,p,B]; omega
  by_cases h0 : p=0
  · have en : N = r := by simpa [h0] using e
    exact short N (en ▸ hr) hN
  obtain ⟨d,hd,t,known,gain,zero,keep⟩ := pivot p
  let u : Bool := if seen 10 r 9 then false else t
  have cls : u=false ∨ ¬ seen 10 r 9 := by by_cases h : seen 10 r 9 <;> simp [u,h]
  have sub : u=true → t=true := by by_cases h : seen 10 r 9 <;> simp [u,h]
  obtain ⟨M,hM,hPM,w⟩ := test r hr d hd u cls
  refine ⟨M,hM,hPM,?_⟩
  intro x hx
  have orig := (padding 10 r hr h0 x).mp (e ▸ hN x hx)
  have wit := w x hx
  by_cases c : r+M < B
  · rw [if_pos c] at wit
    rw [show N+M = (r+M)+10^10*p by dsimp [B] at e; omega]
    apply (padding 10 (r+M) c h0 x).mpr
    by_cases mem : x ∈ D p
    · exact Or.inr mem
    · left
      apply wit (orig.resolve_right mem)
      by_cases nine : seen 10 r 9
      · exact Or.inl nine
      · right; simp only [u,if_neg nine]; exact fun h => mem (h ▸ known h0)
  · rw [if_neg c] at wit
    have hr' : r+M-B < B := by dsimp [B] at *; omega
    have e' : N+M = (r+M-B)+10^10*(p+1) := by
      rw [Nat.mul_succ]; dsimp [B] at *; omega
    rw [e']
    apply (padding 10 (r+M-B) hr' (by omega : p+1 ≠ 0) x).mpr
    by_cases mem : x ∈ D (p+1)
    · exact Or.inr mem
    · left
      apply wit
      · rcases orig with low | high
        · exact Or.inl low
        · by_cases xd : x=d
          · exact Or.inr (Or.inl xd)
          · by_cases rest : t=true ∧ x=9
            · by_cases nine : seen 10 r 9
              · exact Or.inl (by simpa [rest.2] using nine)
              · exact Or.inr (Or.inr ⟨by simpa [u,nine] using rest.1,rest.2⟩)
            · exact False.elim (mem (keep x high xd (fun tt xx => rest ⟨tt,xx⟩)))
      · intro xx; apply mem; simpa [xx] using gain
      · intro tt xx; apply mem; simpa [xx] using zero (sub tt)

theorem main : H1 → H2 → OMA.R_oeis_a292569_R1.H2 := by
  intro short test N _ hN
  exact all_inputs short test N hN

end OMA.R_oeis_a292569_R1_H2_R1
