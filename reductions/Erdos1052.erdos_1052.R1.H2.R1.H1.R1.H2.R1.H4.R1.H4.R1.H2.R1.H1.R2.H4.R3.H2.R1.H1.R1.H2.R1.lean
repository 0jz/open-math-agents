import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H2.R1.H1.R1.H2.R1
-- Credit: @AmfixXx (Iloczyn).
-- Terminal transport adapted from @Pixelstorm44, PR77718.
-- H1 consists of 104 concrete composite-index obstructions with certified prime paths.
-- H2 and H3 isolate prime and composite odd parts of a respectively.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1_H1_R1_H2_R1

/-- The finite composite-index sieve. The predicate is abstract so the
arithmetic certificates do not have to unfold the recursive terminal tree. -/
def H1 : Prop :=
  ∀ (a : ℕ) (Bad : ℕ → Prop), a % 8 = 4 →
    (∀ d ∈ ({3,5,7,271} : Finset ℕ), Bad d) →
    (∀ {q r : ℕ}, q.Prime → q ∉ ({2,3,5,7,11,13,17,271,541} : Finset ℕ) → r ∣ q+1 → Bad r → Bad q) →
    (∀ {q : ℕ}, Bad q → q ∣ 2^a+1 → False) →
    ∀ d ∈ ({63001, 64507, 66049, 71033, 77057, 80741, 81469, 86881, 88603, 94249, 94417, 95129, 97319, 97639, 98431, 99647, 99677, 99973, 100489, 101597, 102029, 108371, 108683, 110087, 110197, 110213, 110767, 111281, 112351, 113353, 113803, 113879, 116353, 117449, 118991, 119423, 120191, 121411, 121769, 121879, 123241, 123313, 124609, 125369, 125849, 126187, 126727, 128081, 128633, 129133, 132317, 132823, 132931, 135199, 137261, 137821, 140141, 142141, 143641, 146771, 147907, 149509, 150421, 150463, 150737, 151321, 152849, 154433, 155447, 155647, 161321, 163349, 163439, 164107, 165073, 165839, 166343, 167659, 167897, 171107, 171901, 172327, 173323, 174833, 175031, 175561, 177773, 181427, 181429, 186089, 186623, 187489, 188053, 200479, 205109, 208849, 209897, 211591, 211621, 212603, 214369, 222559, 239117, 241081} : Finset ℕ), ¬ d ∣ a

/-- The binary exponent has prime odd part. -/
def H2 : Prop :=
  let stops : Finset ℕ := {2,3,5,7,11,13,17,271,541}
  let nodes (p : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) p fun z rec =>
    if z ∈ stops then z else
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 1).prod
  let terminal (x : ℕ) := (x.primeFactorsList.map nodes).prod
  ∃ A : ℕ, ∀ a e : ℕ, a % 8 = 4 → 0 < e → (32768 ∣ e ∧ e % 131072 ≠ 65536 ∧ e % 262144 ≠ 131072 ∧ e % 33554432 ≠ 16777216) →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 89 ≤ p) →
    Nat.Prime (a/4) →
    (let X := terminal (2^a+1)
    let Y := terminal (1+17^e)
    69632*X < 77363*2^a ∧ 69632*Y < 77363*17^e ∧ 69632*X*Y = 77363*2^a*17^e) → a ≤ A

/-- Composite odd part after the finite certificate sieve. -/
def H3 : Prop :=
  let stops : Finset ℕ := {2,3,5,7,11,13,17,271,541}
  let nodes (p : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) p fun z rec =>
    if z ∈ stops then z else
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 1).prod
  let terminal (x : ℕ) := (x.primeFactorsList.map nodes).prod
  ∃ A : ℕ, ∀ a e : ℕ, a % 8 = 4 → 0 < e → (32768 ∣ e ∧ e % 131072 ≠ 65536 ∧ e % 262144 ≠ 131072 ∧ e % 33554432 ≠ 16777216) →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 89 ≤ p) →
    1 < a/4 → ¬ Nat.Prime (a/4) →
    (∀ d ∈ ({63001, 64507, 66049, 71033, 77057, 80741, 81469, 86881, 88603, 94249, 94417, 95129, 97319, 97639, 98431, 99647, 99677, 99973, 100489, 101597, 102029, 108371, 108683, 110087, 110197, 110213, 110767, 111281, 112351, 113353, 113803, 113879, 116353, 117449, 118991, 119423, 120191, 121411, 121769, 121879, 123241, 123313, 124609, 125369, 125849, 126187, 126727, 128081, 128633, 129133, 132317, 132823, 132931, 135199, 137261, 137821, 140141, 142141, 143641, 146771, 147907, 149509, 150421, 150463, 150737, 151321, 152849, 154433, 155447, 155647, 161321, 163349, 163439, 164107, 165073, 165839, 166343, 167659, 167897, 171107, 171901, 172327, 173323, 174833, 175031, 175561, 177773, 181427, 181429, 186089, 186623, 187489, 188053, 200479, 205109, 208849, 209897, 211591, 211621, 212603, 214369, 222559, 239117, 241081} : Finset ℕ), ¬ d ∣ a) →
    (let X := terminal (2^a+1)
    let Y := terminal (1+17^e)
    69632*X < 77363*2^a ∧ 69632*Y < 77363*17^e ∧ 69632*X*Y = 77363*2^a*17^e) → a ≤ A

private theorem smaller {p q : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hq : q ∈ (p+1).primeFactorsList) : q < p := by
  obtain ⟨prime, dv, _⟩ := Nat.mem_primeFactorsList'.mp hq
  have le := Nat.le_of_dvd (by omega : 0 < p+1) dv
  have neq : q ≠ p := by
    intro eq
    subst q
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp dv)
  rcases prime.eq_two_or_odd with two | odd
  · have := hp.two_le; omega
  · have := hp.eq_two_or_odd.resolve_left h2
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1_H1_R1.H2 := by
  intro hsieve hprime hcomp
  obtain ⟨A, hA⟩ := hprime
  obtain ⟨B, hB⟩ := hcomp
  refine ⟨max 4 (max A B), ?_⟩
  intro a e period ep levels rough balance
  by_cases hsmall : a ≤ 4
  · exact hsmall.trans (le_max_left _ _)
  by_cases hp : Nat.Prime (a/4)
  · exact (hA a e period ep levels rough hp balance).trans ((le_max_left A B).trans (le_max_right 4 _))
  have hlarge : 1 < a/4 := by omega
  let stops : Finset ℕ := {2,3,5,7,11,13,17,271,541}
  let nodes (p : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) p fun z rec =>
    if z ∈ stops then z else
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 1).prod
  let terminal (x : ℕ) := (x.primeFactorsList.map nodes).prod
  change 69632 * terminal (2^a+1) < 77363*2^a ∧
    69632 * terminal (1+17^e) < 77363*17^e ∧
    69632 * terminal (2^a+1) * terminal (1+17^e) = 77363 * 2^a * 17^e at balance
  have atPrime {p : ℕ} (hpr : p.Prime) : terminal p = nodes p := by
    simp [terminal,Nat.primeFactorsList_prime hpr]
  have fixed {p : ℕ} (hpr : p.Prime) (hs : p ∈ stops) : terminal p = p := by
    rw [atPrime hpr]
    unfold nodes
    rw [Nat.strongRecOn_eq]
    simp [hs]
  have unfoldPrime {p : ℕ} (hpr : p.Prime) (hs : p ∉ stops) :
      terminal p = terminal (p+1) := by
    rw [atPrime hpr]
    unfold nodes
    rw [Nat.strongRecOn_eq]
    simp only [hs,if_false]
    unfold terminal
    congr 1
    apply List.map_congr_left
    intro q hq
    have h2 : p ≠ 2 := fun eq => hs (eq ▸ (by decide : 2 ∈ stops))
    simp [smaller hpr h2 hq,nodes]
  have times {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      terminal (x*y) = terminal x * terminal y := by
    simpa [terminal] using ((Nat.perm_primeFactorsList_mul hx hy).map nodes).prod_eq
  have divides {d x : ℕ} (hd : d ∣ x) (hx : x ≠ 0) : terminal d ∣ terminal x := by
    obtain ⟨k,rfl⟩ := hd
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hx
    rw [times h1 h2]
    exact dvd_mul_right _ _
  let Bad (x : ℕ) := ∃ d ∈ ({3,5,7,271} : Finset ℕ), d ∣ terminal x
  have base : ∀ d ∈ ({3,5,7,271} : Finset ℕ), Bad d := by
    intro d hd
    have tab : ∀ j ∈ ({3,5,7,271} : Finset ℕ), j.Prime ∧ j ∈ stops := by decide
    obtain ⟨pr,hs⟩ := tab d hd
    exact ⟨d,hd,(fixed pr hs).symm ▸ dvd_refl d⟩
  have step : ∀ {q r : ℕ}, q.Prime → q ∉ ({2,3,5,7,11,13,17,271,541} : Finset ℕ) → r ∣ q+1 → Bad r → Bad q := by
    rintro q r hpr hs hr ⟨d,hd,bad⟩
    exact ⟨d,hd,unfoldPrime hpr hs ▸ bad.trans (divides hr (by omega))⟩
  have reject : ∀ {q : ℕ}, Bad q → q ∣ 2^a+1 → False := by
    rintro q ⟨d,hd,bad⟩ source
    have div : d ∣ 69632 * terminal (2^a+1) * terminal (1+17^e) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (bad.trans (divides source (by positivity))) _) _
    rw [balance.2.2,mul_assoc] at div
    have tab : ∀ j ∈ ({3,5,7,271} : Finset ℕ), j.Prime ∧ j.Coprime 77363 ∧ j.Coprime 2 ∧ j.Coprime 17 := by decide
    obtain ⟨pp,c1,c2,c3⟩ := tab d hd
    have c := c1.mul_right ((c2.pow_right a).mul_right (c3.pow_right e))
    exact pp.not_dvd_one (c.dvd_of_dvd_mul_left (by simpa using div : d ∣ 77363 * (2^a * 17^e) * 1))
  have excluded := hsieve a Bad period base (fun hpr hs hr hb => step hpr hs hr hb) (fun hb hd => reject hb hd)
  exact (hB a e period ep levels rough hlarge hp excluded balance).trans ((le_max_right A B).trans (le_max_right 4 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1_H1_R1_H2_R1
