import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1

/-!
# Twelve local prime-counting intervals for indices 201001 through 400000

For every input the search found a partner satisfying p_m+p_n=q*(m+n).
The 199000 recovered partners lie in the twelve specified intervals.
Their lengths are at most 36891073, even though the largest partner prime
is 554908861103. Absolute counts are needed only at the interval endpoints
specified in H1. All partner and input checks in H2 are differences of local
ranks. H3 proves the bounded primorial predicate computes the right counts.

The search matched p_m-q*m to q*n-p_n, using segmented sieves around
x-q*pi(x)=q*n-p_n for remote partners. Independent Lehmer counts confirmed
all 790 partners beyond the first 50000000 prime indices.
Source: https://oeis.org/A247824
-/
namespace OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1_H2_R1

/-- Absolute ranks at the input endpoints and just below each partner interval. -/
def H1 : Prop := Nat.count Nat.Prime 2764891=201000 ∧ Nat.count Nat.Prime (5800079+1)=400000 ∧
    ∀ w ∈ ([(14,3,4169953,1),(15,12251549,12920507,803442),(16,32431181,34346903,1998754),(17,80488327,85624939,4696248),(18,204663737,213685123,11322799),(19,533974901,547484549,28048456),(20,1418926807,1437285061,70883560),(21,3810541417,3833883007,181384317),(22,10286205949,10312678847,467473575),(23,27839672321,27864080249,1210322439),(24,75423821659,75460712731,3142565941),(26,554879887637,554908861103,21341424845)] : List (ℕ × ℕ × ℕ × ℕ)), Nat.count Nat.Prime w.2.1=w.2.2.2

/-- Check the quotient using only local counts inside the twelve intervals.
The fields of a partner interval are its quotient, first and last prime
values, and the number of primes strictly below its first value. -/
def H2 : Prop :=
  let good := fun (c y : ℕ) => if y ≤ c.sqrt then y.Prime else 1 < y ∧ y.Coprime (((Finset.Icc 2 c.sqrt).filter Nat.Prime).prod id)
  let rank := fun c b a x : ℕ => a + Nat.count (fun k => good c (b+k)) (x-b) + 1
  ∀ s ∈ Finset.Icc 2764891 5800079, good 5800079 s →
    ∃ w ∈ ([(14,3,4169953,1),(15,12251549,12920507,803442),(16,32431181,34346903,1998754),(17,80488327,85624939,4696248),(18,204663737,213685123,11322799),(19,533974901,547484549,28048456),(20,1418926807,1437285061,70883560),(21,3810541417,3833883007,181384317),(22,10286205949,10312678847,467473575),(23,27839672321,27864080249,1210322439),(24,75423821659,75460712731,3142565941),(26,554879887637,554908861103,21341424845)] : List (ℕ × ℕ × ℕ × ℕ)),
    ∃ x ∈ Finset.Icc w.2.1 w.2.2.1, good w.2.2.1 x ∧
      x+s = w.1*(rank w.2.2.1 w.2.1 w.2.2.2 x + rank 5800079 2764891 201000 s)

/-- On a bounded interval the primorial test is exactly primality. -/
def H3 : Prop := ∀ c y : ℕ, y ≤ c → ((if y ≤ c.sqrt then y.Prime else 1 < y ∧ y.Coprime (((Finset.Icc 2 c.sqrt).filter Nat.Prime).prod id)) ↔ y.Prime)

theorem checked_primorial : H3 := by
  intro c y within
  by_cases low : y ≤ c.sqrt
  · simp [low]
  · simp only [if_neg low]
    constructor
    · rintro ⟨above,ok⟩
      by_contra composite
      let p := y.minFac
      have pp : p.Prime := Nat.minFac_prime (by omega)
      have bound : p ≤ c.sqrt := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) composite).trans within)
      have mem : p∈(Finset.Icc 2 c.sqrt).filter Nat.Prime := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨pp.two_le,bound⟩,pp⟩
      have cp := Nat.coprime_prod_right_iff.mp ok p mem
      have eq : y.gcd p=p := Nat.gcd_eq_right (Nat.minFac_dvd y)
      have one : y.gcd p=1 := cp
      have gt := pp.one_lt
      omega
    · intro prime
      refine ⟨prime.one_lt,Nat.coprime_prod_right_iff.mpr ?_⟩
      intro p hp
      have range := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      apply prime.coprime_iff_not_dvd.mpr
      intro dvd
      have le := Nat.le_of_dvd (by omega : 0 < p) dvd
      omega

private theorem local_count (good : ℕ → Prop) [DecidablePred good] {c b x a : ℕ}
    (sound : ∀ y ≤ c, good y ↔ y.Prime) (lo : b ≤ x) (hi : x ≤ c)
    (anchor : Nat.count Nat.Prime b=a) :
    a+Nat.count (fun k => good (b+k)) (x-b)=Nat.count Nat.Prime x := by
  have eq : Nat.count (fun k => good (b+k)) (x-b)=Nat.count (fun k => (b+k).Prime) (x-b) := by
    rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨inside,ok⟩; exact ⟨inside,(sound _ (by omega)).mp ok⟩
    · rintro ⟨inside,pr⟩; exact ⟨inside,(sound _ (by omega)).mpr pr⟩
  rw [eq,←anchor,←Nat.count_add,show b+(x-b)=x by omega]

theorem main : H1 → H2 → H3 → OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1.H2 := by
  intro anchors checks sieve n lower upper
  let s := Nat.nth Nat.Prime (n-1)
  have prime : s.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have count : Nat.count Nat.Prime s=n-1 := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  obtain ⟨bottom,top,partners⟩ := anchors
  have lo : 2764891 ≤ s := by
    by_contra bad
    have mono := (Nat.count_monotone (p:=Nat.Prime)) (show s+1 ≤ 2764891 by omega)
    rw [Nat.count_succ,if_pos prime] at mono
    omega
  have hi : s ≤ 5800079 := by
    by_contra bad
    have mono := (Nat.count_monotone (p:=Nat.Prime)) (show 5800079+1 ≤ s by omega)
    omega
  let good := fun (c y : ℕ) => if y ≤ c.sqrt then y.Prime else 1 < y ∧ y.Coprime (((Finset.Icc 2 c.sqrt).filter Nat.Prime).prod id)
  have sound (c y : ℕ) (bound : y ≤ c) : good c y ↔ y.Prime := sieve c y bound
  obtain ⟨w,win,x,range,px,equation⟩ := checks s (Finset.mem_Icc.mpr ⟨lo,hi⟩) ((sound _ _ hi).mpr prime)
  obtain ⟨xl,xh⟩ := Finset.mem_Icc.mp range
  have xp := (sound _ _ xh).mp px
  let m := w.2.2.2 + Nat.count (fun k => good w.2.2.1 (w.2.1+k)) (x-w.2.1) + 1
  have xm := local_count (good w.2.2.1) (sound _) xl xh (partners w win)
  have sm := local_count (good 5800079) (sound _) lo hi bottom
  have input : 201000+Nat.count (fun k => good 5800079 (2764891+k)) (s-2764891)+1=n := by omega
  have output : Nat.count Nat.Prime x=m-1 := by dsimp [m]; omega
  have nth : Nat.nth Nat.Prime (m-1)=x := by rw [←output]; exact Nat.nth_count xp
  change x+s=w.1*(m+(201000+Nat.count (fun k => good 5800079 (2764891+k)) (s-2764891)+1)) at equation
  rw [input] at equation
  refine ⟨m,by dsimp [m]; omega,?_⟩
  change (m+n) ∣ (Nat.nth Nat.Prime (m-1)+s)
  rw [nth,equation]
  exact dvd_mul_left _ _

end OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1_H2_R1
