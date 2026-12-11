import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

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
The endpoint certificate below counts rough numbers at cube-root cutoffs and subtracts semiprimes. Every prime-count lookup is at most 67520065.
The first nontrivial partner anchor is proved unconditionally: there are 803442 primes below 12251549.
The next partner anchor is certified as well: exactly 1998754 primes lie below 32431181.
Both input rank anchors are proved. The endpoint inputs 201001 and 400000 have certified partners 294281 and 803476, respectively.
Seventy-one distinct input indices between 201001 and 201128 have verified partners in the short interval from 4168831 through 4169953.
The quotient-16 and quotient-17 windows give 21 further cases. The combined theorem certifies 93 distinct inputs.
A second short quotient-15 interval certifies 30 additional inputs. Every input from 201001 through 201128 except six listed indices now has a proved partner.
Four more inputs have proved quotient-18 partners. There are 126 proved inputs in the first 128, and the upper endpoint is also proved.
Source: https://oeis.org/A247824
-/
namespace A247824EndpointCounts

private theorem least_product {p q : ℕ} (left : p.Prime) (right : q.Prime) (ord : p ≤ q) :
    (p*q).minFac=p := by
  apply le_antisymm (Nat.minFac_le_of_dvd left.two_le (dvd_mul_right p q))
  have hp := left.two_le
  have hq := right.two_le
  have fac := Nat.minFac_prime (by nlinarith : p*q ≠ 1)
  rcases fac.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h|h
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq fac left).mp h).symm
  · exact ord.trans_eq ((Nat.prime_dvd_prime_iff_eq fac right).mp h).symm

private theorem rough_composite {c x n : ℕ} (room : x < (c+1)^3) (lo : 2 ≤ n) (hi : n ≤ x)
    (rough : c < n.minFac) (composite : ¬n.Prime) :
    ∃ p q : ℕ, c < p ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧ p ≤ x.sqrt ∧ n=p*q := by
  let p := n.minFac
  let q := n/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have ord : p ≤ q := Nat.minFac_le_div (by omega) composite
  have prod : p*q=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have pq : q.Prime := by
    by_contra bad
    have q2 := hp.two_le.trans ord
    have fac := Nat.minFac_prime (by omega : q ≠ 1)
    have dvd : q.minFac∣n := prod ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
    have lb : p ≤ q.minFac := Nat.minFac_le_of_dvd fac.two_le dvd
    have sq := (Nat.pow_le_pow_left lb 2).trans (Nat.minFac_sq_le_self (by omega : 0 < q) bad)
    have cube : (c+1)^3 ≤ p^3 := Nat.pow_le_pow_left rough 3
    have pp : p^3 ≤ p*q := by simpa only [pow_succ, pow_one, Nat.mul_comm p q] using Nat.mul_le_mul_right p sq
    omega
  have sqrt : p ≤ x.sqrt := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) composite).trans hi)
  exact ⟨p,q,rough,hp,pq,ord,sqrt,prod.symm⟩

private theorem product_composite {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : ¬(p*q).Prime := by
  intro prime
  have two := hp.two_le
  have other := hq.two_le
  rcases (Nat.dvd_prime prime).mp (dvd_mul_right p q) with h|h <;> nlinarith

private def primeInterval (a b : ℕ) : Finset ℕ := (Finset.Icc a b).filter Nat.Prime

private theorem primeInterval_size {a b : ℕ} (within : a ≤ b+1) :
    (primeInterval a b).card+Nat.count Nat.Prime a=Nat.count Nat.Prime (b+1) := by
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  let A := (Finset.range a).filter Nat.Prime
  let B := (Finset.range (b+1)).filter Nat.Prime
  have sub : A ⊆ B := by
    intro t ht
    obtain ⟨bound,pr⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp bound).trans_le within),pr⟩
  have diff : B\A=primeInterval a b := by
    ext t
    simp only [A,B,primeInterval,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi,pr⟩,abs⟩
      exact ⟨⟨by by_contra h; exact abs ⟨by omega,pr⟩,by omega⟩,pr⟩
    · rintro ⟨⟨lo,hi⟩,pr⟩
      exact ⟨⟨by omega,pr⟩,fun h => by omega⟩
  simpa only [diff] using Finset.card_sdiff_add_card_eq_card sub

private theorem semiprime_count (c x : ℕ) (room : x < (c+1)^3) :
    ((Finset.Icc 2 x).filter (fun n => c < n.minFac ∧ ¬n.Prime)).card =
      ∑ p ∈ primeInterval (c+1) x.sqrt, (primeInterval p (x/p)).card := by
  let P := primeInterval (c+1) x.sqrt
  let Q := fun p : ℕ => primeInterval p (x/p)
  change _ = ∑ p ∈ P, (Q p).card
  rw [← Finset.card_sigma P Q]
  symm
  apply Finset.card_bij (fun z _ => z.1*z.2)
  · intro z hz
    obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp hz
    obtain ⟨ip,pp⟩ := Finset.mem_filter.mp hp
    obtain ⟨iq,qp⟩ := Finset.mem_filter.mp hq
    obtain ⟨rough,small⟩ := Finset.mem_Icc.mp ip
    obtain ⟨ord,upper⟩ := Finset.mem_Icc.mp iq
    have lo := pp.two_le
    have qlo := qp.two_le
    have lim : z.1*z.2 ≤ x := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le pp.pos).mp upper
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,lim⟩,
      by rw [least_product pp qp ord]; omega,product_composite pp qp⟩
  · rintro ⟨p,q⟩ h ⟨p',q'⟩ h' eq
    obtain ⟨a,b⟩ := Finset.mem_sigma.mp h
    obtain ⟨a',b'⟩ := Finset.mem_sigma.mp h'
    obtain ⟨_,pp⟩ := Finset.mem_filter.mp a
    obtain ⟨ord,qp⟩ := Finset.mem_filter.mp b
    obtain ⟨_,pp'⟩ := Finset.mem_filter.mp a'
    obtain ⟨ord',qp'⟩ := Finset.mem_filter.mp b'
    change p*q=p'*q' at eq
    have same := congrArg Nat.minFac eq
    rw [least_product pp qp (Finset.mem_Icc.mp ord).1,least_product pp' qp' (Finset.mem_Icc.mp ord').1] at same
    change p=p' at same
    subst p'
    have sameq := Nat.eq_of_mul_eq_mul_left pp.pos eq
    subst q'
    rfl
  · intro n hn
    obtain ⟨interval,rough,comp⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp interval
    obtain ⟨p,q,cp,pp,qp,ord,small,prod⟩ := rough_composite room lo hi rough comp
    refine ⟨⟨p,q⟩,Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨cp,small⟩,pp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ord,?_⟩,qp⟩⟩,prod.symm⟩
    exact (Nat.le_div_iff_mul_le pp.pos).mpr (by simpa only [Nat.mul_comm q p,←prod] using hi)

private def roughCount (c x : ℕ) : ℕ :=
  1+((Finset.Icc 2 x).filter (fun n => c < n.minFac)).card

private theorem meissel_rank {c x : ℕ} (positive : 0 < c) (within : c ≤ x) (room : x < (c+1)^3) :
    Nat.count Nat.Prime (x+1)+1+
      ∑ p ∈ primeInterval (c+1) x.sqrt,
        (Nat.count Nat.Prime (x/p+1)-Nat.count Nat.Prime p)
      = roughCount c x+Nat.count Nat.Prime (c+1) := by
  let R := (Finset.Icc 2 x).filter (fun n => c < n.minFac)
  let P := primeInterval (c+1) x
  let S := (Finset.Icc 2 x).filter (fun n => c < n.minFac ∧ ¬n.Prime)
  have primes : R.filter Nat.Prime=P := by
    ext n
    simp only [R,P,primeInterval,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_,hi⟩,above⟩,pr⟩
      rw [pr.minFac_eq] at above
      exact ⟨⟨above,hi⟩,pr⟩
    · rintro ⟨⟨above,hi⟩,pr⟩
      exact ⟨⟨⟨pr.two_le,hi⟩,pr.minFac_eq.symm ▸ above⟩,pr⟩
  have composites : R.filter (fun n => ¬n.Prime)=S := by
    ext n
    simp only [R,S,Finset.mem_filter,and_assoc]
  have part := Finset.card_filter_add_card_filter_not (s:=R) Nat.Prime
  rw [primes,composites] at part
  have absolute := primeInterval_size (a:=c+1) (b:=x) (by omega)
  have pair : S.card = ∑ p ∈ primeInterval (c+1) x.sqrt,
      (Nat.count Nat.Prime (x/p+1)-Nat.count Nat.Prime p) := by
    rw [semiprime_count c x room]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have bounds := Finset.mem_Icc.mp hp'.1
    have sq := Nat.le_sqrt'.mp bounds.2
    have low : p ≤ x/p := (Nat.le_div_iff_mul_le hp'.2.pos).mpr (by simpa [pow_two] using sq)
    have counts := primeInterval_size (a:=p) (b:=x/p) (by omega)
    omega
  change Nat.count Nat.Prime (x+1)+1+_ = (1+R.card)+Nat.count Nat.Prime (c+1)
  change P.card+Nat.count Nat.Prime (c+1)=Nat.count Nat.Prime (x+1) at absolute
  omega

private def survivors (primes : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (fun n => ∀ p∈primes, ¬ p∣n)

private theorem sieve_step {p x : ℕ} (P : Finset ℕ) (newPrime : p.Prime) (fresh : p∉P)
    (valid : ∀ q∈P, q.Prime) :
    (survivors P x).card=(survivors (insert p P) x).card+(survivors P (x/p)).card := by
  let A := survivors P x
  let B := survivors (insert p P) x
  let C := survivors P (x/p)
  have sub : B⊆A := by
    intro n hn
    obtain ⟨bounds,ok⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨bounds,fun q hq => ok q (Finset.mem_insert_of_mem hq)⟩
  have card : C.card=(A\B).card := by
    apply Finset.card_bij (fun k _ => p*k)
    · intro k hk
      obtain ⟨bounds,avoid⟩ := Finset.mem_filter.mp hk
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp bounds
      have endp : p*k ≤ x := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le newPrime.pos).mp hi
      have start : 1 ≤ p*k := Nat.mul_pos newPrime.pos lo
      have safe : p*k∈A := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨start,endp⟩,by
        intro q hq h
        rcases (valid q hq).dvd_mul.mp h with h|h
        · have eq := (Nat.prime_dvd_prime_iff_eq (valid q hq) newPrime).mp h
          exact fresh (eq ▸ hq)
        · exact avoid q hq h⟩
      exact Finset.mem_sdiff.mpr ⟨safe,fun hb =>
        (Finset.mem_filter.mp hb).2 p (Finset.mem_insert_self _ _) (dvd_mul_right p k)⟩
    · intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left newPrime.pos eq
    · intro n hn
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨interval,clear⟩ := Finset.mem_filter.mp ha
      have dvd : p∣n := by
        by_contra none
        apply hb
        refine Finset.mem_filter.mpr ⟨interval,?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl|h
        · exact none
        · exact clear _ h
      obtain ⟨k,rfl⟩ := dvd
      have bounds := Finset.mem_Icc.mp interval
      have hi : k ≤ x/p := (Nat.le_div_iff_mul_le newPrime.pos).mpr (by simpa [Nat.mul_comm] using bounds.2)
      have lo : 1 ≤ k := by
        cases k with
        | zero => simpa using bounds.1
        | succ k => omega
      refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩,?_⟩,rfl⟩
      intro q hq h
      exact clear q hq (dvd_mul_of_dvd_right h p)
  have sum := Finset.card_sdiff_add_card_eq_card sub
  rw [←card] at sum
  change A.card=B.card+C.card
  omega

private theorem survivors_at_cutoff {c x : ℕ} (positive : 0 < x) :
    (survivors (primeInterval 2 c) x).card=roughCount c x := by
  let R := (Finset.Icc 2 x).filter (fun n => c < n.minFac)
  have one : 1∉R := by simp [R]
  have eq : survivors (primeInterval 2 c) x=insert 1 R := by
    apply Finset.ext
    intro n
    constructor
    · intro hn
      obtain ⟨range,ok⟩ := Finset.mem_filter.mp hn
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
      apply Finset.mem_insert.mpr
      by_cases eq : n=1
      · exact Or.inl eq
      · right
        have prime := Nat.minFac_prime eq
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hi⟩,?_⟩
        by_contra small
        exact ok n.minFac (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨prime.two_le,by omega⟩,prime⟩) (Nat.minFac_dvd n)
    · intro hn
      apply Finset.mem_filter.mpr
      rcases Finset.mem_insert.mp hn with rfl|hn
      · refine ⟨Finset.mem_Icc.mpr ⟨by decide,positive⟩,?_⟩
        intro q h dvd
        exact (Finset.mem_filter.mp h).2.ne_one (Nat.dvd_one.mp dvd)
      · obtain ⟨range,big⟩ := Finset.mem_filter.mp hn
        obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
        refine ⟨Finset.mem_Icc.mpr ⟨by omega,hi⟩,?_⟩
        intro p hp dvd
        obtain ⟨prange,prime⟩ := Finset.mem_filter.mp hp
        have lim := (Finset.mem_Icc.mp prange).2
        have mine := Nat.minFac_le_of_dvd prime.two_le dvd
        omega
  change _=1+R.card
  rw [eq,Finset.card_insert_of_notMem one,Nat.add_comm]

private def phiEval : List ℕ → ℕ → ℕ
  | [], x => x
  | p::ps, x => phiEval ps x - phiEval ps (x/p)

private theorem phiEval_sound (ps : List ℕ) (distinct : ps.Nodup)
    (prime : ∀ p∈ps, Nat.Prime p) (x : ℕ) :
    phiEval ps x=(survivors ps.toFinset x).card := by
  induction ps generalizing x with
  | nil =>
    simp [phiEval,survivors,Nat.card_Icc]
  | cons p ps ih =>
    have clean := List.nodup_cons.mp distinct
    have pr := prime p (by simp)
    have rest : ∀ q∈ps, q.Prime := fun q h => prime q (by simp [h])
    have law := sieve_step (x:=x) ps.toFinset pr (by simpa using clean.1)
      (fun q h => rest q (by simpa using h))
    rw [phiEval,ih clean.2 rest x,ih clean.2 rest (x/p)]
    simp only [List.toFinset_cons]
    omega

private structure AnchorRow where
  upper : ℕ
  cutoff : ℕ
  cutoffCount : ℕ
  survivorsCount : ℕ
  pairCount : ℕ
  finalCount : ℕ
deriving DecidableEq

/-- The inclusive endpoint, cube-root cutoff, small prime count, sieve survivors,
semiprime correction, and final prime count. -/
private def anchorRows : List AnchorRow := [
  ⟨2764890,140,34,309310,108343,201000⟩,
  ⟨5800079,179,41,621575,221615,400000⟩,
  ⟨2,1,0,2,0,1⟩,
  ⟨12251548,230,50,1256748,453355,803442⟩,
  ⟨32431180,318,66,3138697,1140008,1998754⟩,
  ⟨80488326,431,83,7447070,2750904,4696248⟩,
  ⟨204663736,589,107,18054791,6732098,11322799⟩,
  ⟨533974900,811,141,44845648,16797332,28048456⟩,
  ⟨1418926806,1123,188,113524909,42641536,70883560⟩,
  ⟨3810541416,1561,246,291981601,110597529,181384317⟩,
  ⟨10286205948,2174,326,754858963,287385713,467473575⟩,
  ⟨27839672320,3030,434,1959387832,749065826,1210322439⟩,
  ⟨75423821658,4225,578,5100345157,1957779793,3142565941⟩,
  ⟨554879887636,8217,1029,34792013649,13450589832,21341424845⟩]

private def cutoffPrimes (c : ℕ) := (List.range (c+1)).filter (fun p => decide p.Prime)

private theorem in_cutoff {c p : ℕ} : p ∈ cutoffPrimes c ↔ p.Prime ∧ p ≤ c := by
  simp [cutoffPrimes, and_comm]

private theorem cutoffSet (c : ℕ) : (cutoffPrimes c).toFinset = primeInterval 2 c := by
  ext p
  simp only [List.mem_toFinset, in_cutoff, primeInterval, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hp,le⟩ => ⟨⟨hp.two_le,le⟩,hp⟩, fun ⟨⟨_,le⟩,hp⟩ => ⟨hp,le⟩⟩

private theorem row_bounds (r : AnchorRow) (hr : r ∈ anchorRows) :
    0 < r.cutoff ∧ r.cutoff ≤ r.upper ∧ r.upper < (r.cutoff+1)^3 ∧
    r.upper.sqrt ≤ 67520065 ∧ r.upper/(r.cutoff+1)+1 ≤ 67520065 ∧ r.cutoff+1 ≤ 67520065 ∧
    r.finalCount+1+r.pairCount = r.survivorsCount+r.cutoffCount := by
  simp only [anchorRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- These are precisely the arguments at which a supplied prime-count function is read. -/
private def AnchorRow.queries (r : AnchorRow) (z : ℕ) : Prop := z = r.cutoff+1 ∨
    ∃ p ∈ primeInterval (r.cutoff+1) r.upper.sqrt, z = p ∨ z = r.upper/p+1

private theorem anchor_query_bound (r : AnchorRow) (hr : r ∈ anchorRows) {z : ℕ} (used : r.queries z) :
    z ≤ 67520065 := by
  obtain ⟨_,_,_,sqrtBound,quotientBound,smallBound,_⟩ := row_bounds r hr
  rcases used with rfl | ⟨p,member,rfl|rfl⟩
  · exact smallBound
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).2.trans sqrtBound
  · have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).1
    have hd : r.upper/p ≤ r.upper/(r.cutoff+1) := Nat.div_le_div_left lo (by omega)
    omega

private def AnchorRow.evidence (r : AnchorRow) (rank : ℕ → ℕ) : Prop :=
  rank (r.cutoff+1) = r.cutoffCount ∧ phiEval (cutoffPrimes r.cutoff) r.upper = r.survivorsCount ∧
  (∑ p ∈ primeInterval (r.cutoff+1) r.upper.sqrt, (rank (r.upper/p+1)-rank p)) = r.pairCount

private theorem anchor_count (r : AnchorRow) (hr : r ∈ anchorRows) (rank : ℕ → ℕ)
    (reads : ∀ z, r.queries z → rank z = Nat.count Nat.Prime z) (evidence : r.evidence rank) :
    Nat.count Nat.Prime (r.upper+1) = r.finalCount := by
  obtain ⟨pos,within,room,_,_,_,budget⟩ := row_bounds r hr
  obtain ⟨cut,phi,pairs⟩ := evidence
  rw [reads _ (Or.inl rfl)] at cut
  have clean : (cutoffPrimes r.cutoff).Nodup := List.Nodup.filter _ List.nodup_range
  have counted := phiEval_sound _ clean (fun _ h => (in_cutoff.mp h).1) r.upper
  rw [cutoffSet, survivors_at_cutoff (by omega)] at counted
  have sumEq : (∑ p ∈ primeInterval (r.cutoff+1) r.upper.sqrt,
      (rank (r.upper/p+1)-rank p)) = ∑ p ∈ primeInterval (r.cutoff+1) r.upper.sqrt,
      (Nat.count Nat.Prime (r.upper/p+1)-Nat.count Nat.Prime p) := by
    apply Finset.sum_congr rfl
    intro p member
    rw [reads _ (Or.inr ⟨p,member,Or.inr rfl⟩), reads _ (Or.inr ⟨p,member,Or.inl rfl⟩)]
  rw [sumEq] at pairs
  have identity := meissel_rank pos within room
  omega

private theorem fold_survivors (ps : List ℕ) (x : ℕ) :
    (ps.foldr (fun p (rest : ℕ → ℕ) t => rest t - rest (t/p)) (fun t => t)) x = phiEval ps x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => simp only [List.foldr_cons, phiEval, ih]


set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem phiEval_mono (ps : List ℕ) (distinct : ps.Nodup)
    (prime : ∀ p∈ps, Nat.Prime p) : Monotone (phiEval ps) := by
  intro x y xy
  rw [phiEval_sound ps distinct prime x,phiEval_sound ps distinct prime y]
  apply Finset.card_le_card
  intro n mem
  obtain ⟨interval,avoid⟩ := Finset.mem_filter.mp mem
  obtain ⟨start,stop⟩ := Finset.mem_Icc.mp interval
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨start,stop.trans xy⟩,avoid⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem phiEval_period (ps : List ℕ) (distinct : ps.Nodup)
    (prime : ∀ p∈ps, Nat.Prime p) (k x : ℕ) :
    phiEval ps (ps.prod*k+x)=(ps.map (fun p => p-1)).prod*k+phiEval ps x := by
  induction ps generalizing k x with
  | nil => simp [phiEval]
  | cons p ps ih =>
    have hp := prime p (by simp)
    have clean := (List.nodup_cons.mp distinct).2
    have rest : ∀ n∈ps, Nat.Prime n := fun n hn => prime n (by simp [hn])
    let m := ps.prod
    let a := (ps.map (fun n => n-1)).prod
    have index : p*m*k+x=m*(p*k)+x := by ring
    have divided : (p*m*k+x)/p=m*k+x/p := by
      rw [show p*m*k+x=x+(m*k)*p by ring, Nat.add_mul_div_right _ _ hp.pos, Nat.add_comm]
    have large : phiEval ps (m*(p*k)+x)=a*(p*k)+phiEval ps x := ih clean rest _ _
    have small : phiEval ps (m*k+x/p)=a*k+phiEval ps (x/p) := ih clean rest _ _
    have mono := phiEval_mono ps clean rest (Nat.div_le_self x p)
    have scale : a*(p*k)=(p-1)*a*k+a*k := by
      cases p with
      | zero => exact (Nat.not_prime_zero hp).elim
      | succ t => simp only [Nat.succ_sub_one]; ring
    change phiEval ps (p*m*k+x)-phiEval ps ((p*m*k+x)/p) =
      (p-1)*a*k+(phiEval ps x-phiEval ps (x/p))
    rw [divided,index,large,small,scale]
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem phiEval_wheel (ps : List ℕ) (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p) (x : ℕ) :
    phiEval ps x=(ps.map (fun p => p-1)).prod*(x/ps.prod)+phiEval ps (x%ps.prod) := by
  have result := phiEval_period ps distinct prime (x/ps.prod) (x%ps.prod)
  rwa [Nat.add_comm (ps.prod*(x/ps.prod)),Nat.mod_add_div] at result

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem phiEval_below_cutoff {ps : List ℕ} {c x : ℕ} (distinct : ps.Nodup)
    (prime : ∀ p∈ps, Nat.Prime p) (listed : ps.toFinset = primeInterval 2 c)
    (positive : 0 < x) (within : x ≤ c) : phiEval ps x = 1 := by
  rw [phiEval_sound ps distinct prime, listed, survivors_at_cutoff positive, roughCount]
  have empty : ((Finset.Icc 2 x).filter (fun n => c < n.minFac))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨h, large⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp h
    have le := Nat.le_of_dvd (by omega : 0 < n) (Nat.minFac_dvd n)
    omega
  simp [empty]


private def completePrimePrefix : List ℕ → Prop
  | [] => True
  | p :: ps => (p :: ps).toFinset = primeInterval 2 p ∧ completePrimePrefix ps

private def orderedPrimes : ℕ → List ℕ
  | 0 => []
  | c+1 => if (c+1).Prime then (c+1) :: orderedPrimes c else orderedPrimes c

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem in_ordered (c p : ℕ) : p ∈ orderedPrimes c ↔ p.Prime ∧ p ≤ c := by
  induction c with
  | zero => simp [orderedPrimes]; exact fun hp => hp.ne_zero
  | succ c ih =>
    by_cases hp : (c+1).Prime
    · simp only [orderedPrimes, if_pos hp, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hq, h⟩)
        · exact ⟨hp, le_rfl⟩
        · exact ⟨hq, by omega⟩
      · rintro ⟨hq, h⟩
        by_cases e : p = c+1
        · exact Or.inl e
        · exact Or.inr ⟨hq, by omega⟩
    · simp only [orderedPrimes, if_neg hp, ih]
      constructor
      · rintro ⟨hq,h⟩; exact ⟨hq,by omega⟩
      · rintro ⟨hq,h⟩
        have e : p ≠ c+1 := fun e => hp (e ▸ hq)
        exact ⟨hq,by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem ordered_set (c : ℕ) : (orderedPrimes c).toFinset = primeInterval 2 c := by
  ext p
  simp only [List.mem_toFinset, in_ordered, primeInterval, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hp,h⟩ => ⟨⟨hp.two_le,h⟩,hp⟩, fun ⟨⟨_,h⟩,hp⟩ => ⟨hp,h⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem ordered_valid (c : ℕ) : completePrimePrefix (orderedPrimes c) ∧ (orderedPrimes c).Nodup := by
  induction c with
  | zero => exact ⟨True.intro,List.nodup_nil⟩
  | succ c ih =>
    by_cases hp : (c+1).Prime
    · have listed := ordered_set (c+1)
      simp only [orderedPrimes, if_pos hp] at listed ⊢
      exact ⟨⟨listed,ih.1⟩,List.nodup_cons.mpr ⟨fun h => by have := (in_ordered c _).mp h; omega,ih.2⟩⟩
    · simpa only [orderedPrimes, if_neg hp] using ih

private def shortPhi : List ℕ → ℕ → ℕ
  | [], x => x
  | p :: ps, x => if x = 0 then 0 else if x ≤ p then 1 else shortPhi ps x - shortPhi ps (x / p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem phiEval_zero_at (ps : List ℕ) : phiEval ps 0 = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [phiEval, ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem shortPhi_correct (ps : List ℕ) (complete : completePrimePrefix ps)
    (distinct : ps.Nodup) (primes : ∀ p ∈ ps, p.Prime) (x : ℕ) : shortPhi ps x = phiEval ps x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨members, rest⟩ := complete
    have recursive := ih rest (List.nodup_cons.mp distinct).2 (fun q h => primes q (List.mem_cons_of_mem _ h))
    by_cases hz : x = 0
    · subst x
      simpa [shortPhi] using (phiEval_zero_at (p :: ps)).symm
    by_cases small : x ≤ p
    · simpa [shortPhi, hz, small] using (phiEval_below_cutoff distinct primes members (by omega) small).symm
    · simp only [shortPhi, if_neg hz, if_neg small, phiEval, recursive]

private def firstCut : List ℕ := [229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstCut_exact : orderedPrimes 230 = firstCut := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstCut_value (calculated : shortPhi firstCut 12251548 = 1256748) :
    roughCount 230 12251548 = 1256748 := by
  have valid := ordered_valid 230
  have pr := fun p h => ((in_ordered 230 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 12251548
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 12251548)] at count
  rw [← count, ← shortPhi_correct _ valid.1 valid.2 pr, firstCut_exact]
  exact calculated

private def wheelBasis : List ℕ := [7,5,3,2]
private def wheelRem (x : ℕ) := (0xc2fbefbefbefbefbeebadb6db6cb2baebaeaaaaaaaaa9a68a28a28a279e79e69a59659649249249238e38e38e28a186186186082081f7de79e79e79d75d75c71c71c71b6db6db6db6da69a6996586186175d65965955555555555545145145134d34d249249249145041040f3cf3cf3ce38d34d34d34c30c30c30b2cb2ca2892492482082082071c61861861851451441030c30c2081041041041041040 >>> (6*x)) % 64
private def wheel210 (x : ℕ) := 48*(x/210) + wheelRem (x%210)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem wheelRes : (List.range 210).all
    (fun n => decide (wheelRem n = phiEval wheelBasis n)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem wheel_agrees (x : ℕ) : wheel210 x = shortPhi wheelBasis x := by
  have specific : orderedPrimes 7 = wheelBasis := by decide +kernel
  have valid := ordered_valid 7
  rw [specific] at valid
  have primes (p : ℕ) (h : p ∈ wheelBasis) := ((in_ordered 7 p).mp (specific ▸ h)).1
  have period : phiEval wheelBasis x = 48*(x/210)+phiEval wheelBasis (x%210) :=
    phiEval_wheel wheelBasis valid.2 primes x
  have checked := List.all_eq_true.mp wheelRes (x%210) (List.mem_range.mpr (by omega))
  rw [shortPhi_correct _ valid.1 valid.2 primes, period]
  exact congrArg (48*(x/210)+·) (of_decide_eq_true checked)

private def aboveWheel : List ℕ → ℕ → ℕ
  | [], x => wheel210 x
  | p :: ps, x => if x = 0 then 0 else if x ≤ p then 1 else aboveWheel ps x - aboveWheel ps (x/p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem aboveWheel_eq (ps : List ℕ) (x : ℕ) : aboveWheel ps x = shortPhi (ps++wheelBasis) x := by
  induction ps generalizing x with
  | nil => exact wheel_agrees x
  | cons p ps ih => simp only [List.cons_append,aboveWheel,shortPhi,ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem addPrime {p x q prior below result : ℕ} (ps : List ℕ)
    (pos : p < x) (divided : x/p = q) (left : aboveWheel ps x = prior)
    (right : aboveWheel ps q = below) (sum : prior-below = result) :
    aboveWheel (p :: ps) x = result := by
  have nonzero : x ≠ 0 := by omega
  simp only [aboveWheel, if_neg nonzero, if_neg (Nat.not_le_of_gt pos), divided,left,right,sum]

private def cut4 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed4 : aboveWheel cut4 12251548 = 2800353 := by decide +kernel
private def cut5 := 11 :: cut4
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed5 : aboveWheel cut5 12251548 = 2545776 :=
  addPrime (p:=11) (q:=1113777) (prior:=2800353) (below:=254577) cut4 (by decide) (by decide) fixed4 (by decide +kernel) (by decide)
private def cut6 := 13 :: cut5
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed6 : aboveWheel cut6 12251548 = 2349948 :=
  addPrime (p:=13) (q:=942426) (prior:=2545776) (below:=195828) cut5 (by decide) (by decide) fixed5 (by decide +kernel) (by decide)
private def cut7 := 17 :: cut6
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed7 : aboveWheel cut7 12251548 = 2211715 :=
  addPrime (p:=17) (q:=720679) (prior:=2349948) (below:=138233) cut6 (by decide) (by decide) fixed6 (by decide +kernel) (by decide)
private def cut8 := 19 :: cut7
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed8 : aboveWheel cut8 12251548 = 2095310 :=
  addPrime (p:=19) (q:=644818) (prior:=2211715) (below:=116405) cut7 (by decide) (by decide) fixed7 (by decide +kernel) (by decide)
private def cut9 := 23 :: cut8
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed9 : aboveWheel cut9 12251548 = 2004210 :=
  addPrime (p:=23) (q:=532676) (prior:=2095310) (below:=91100) cut8 (by decide) (by decide) fixed8 (by decide +kernel) (by decide)
private def cut10 := 29 :: cut9
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed10 : aboveWheel cut10 12251548 = 1935100 :=
  addPrime (p:=29) (q:=422467) (prior:=2004210) (below:=69110) cut9 (by decide) (by decide) fixed9 (by decide +kernel) (by decide)
private def cut11 := 31 :: cut10
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed11 : aboveWheel cut11 12251548 = 1872677 :=
  addPrime (p:=31) (q:=395211) (prior:=1935100) (below:=62423) cut10 (by decide) (by decide) fixed10 (by decide +kernel) (by decide)
private def cut12 := 37 :: cut11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed12 : aboveWheel cut12 12251548 = 1822060 :=
  addPrime (p:=37) (q:=331122) (prior:=1872677) (below:=50617) cut11 (by decide) (by decide) fixed11 (by decide +kernel) (by decide)
private def cut13 := 41 :: cut12
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed13 : aboveWheel cut13 12251548 = 1777602 :=
  addPrime (p:=41) (q:=298818) (prior:=1822060) (below:=44458) cut12 (by decide) (by decide) fixed12 (by decide +kernel) (by decide)
private def cut14 := 43 :: cut13
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed14 : aboveWheel cut14 12251548 = 1736228 :=
  addPrime (p:=43) (q:=284919) (prior:=1777602) (below:=41374) cut13 (by decide) (by decide) fixed13 (by decide +kernel) (by decide)
private def cut15 := 47 :: cut14
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed15 : aboveWheel cut15 12251548 = 1699234 :=
  addPrime (p:=47) (q:=260671) (prior:=1736228) (below:=36994) cut14 (by decide) (by decide) fixed14 (by decide +kernel) (by decide)
private def cut16 := 53 :: cut15
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed16 : aboveWheel cut16 12251548 = 1667093 :=
  addPrime (p:=53) (q:=231161) (prior:=1699234) (below:=32141) cut15 (by decide) (by decide) fixed15 (by decide +kernel) (by decide)
private def cut17 := 59 :: cut16
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed17 : aboveWheel cut17 12251548 = 1638763 :=
  addPrime (p:=59) (q:=207653) (prior:=1667093) (below:=28330) cut16 (by decide) (by decide) fixed16 (by decide +kernel) (by decide)
private def cut18 := 61 :: cut17
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed18 : aboveWheel cut18 12251548 = 1611826 :=
  addPrime (p:=61) (q:=200845) (prior:=1638763) (below:=26937) cut17 (by decide) (by decide) fixed17 (by decide +kernel) (by decide)
private def cut19 := 67 :: cut18
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed19 : aboveWheel cut19 12251548 = 1587720 :=
  addPrime (p:=67) (q:=182858) (prior:=1611826) (below:=24106) cut18 (by decide) (by decide) fixed18 (by decide +kernel) (by decide)
private def cut20 := 71 :: cut19
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed20 : aboveWheel cut20 12251548 = 1565336 :=
  addPrime (p:=71) (q:=172557) (prior:=1587720) (below:=22384) cut19 (by decide) (by decide) fixed19 (by decide +kernel) (by decide)
private def cut21 := 73 :: cut20
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed21 : aboveWheel cut21 12251548 = 1543902 :=
  addPrime (p:=73) (q:=167829) (prior:=1565336) (below:=21434) cut20 (by decide) (by decide) fixed20 (by decide +kernel) (by decide)
private def cut22 := 79 :: cut21
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed22 : aboveWheel cut22 12251548 = 1524402 :=
  addPrime (p:=79) (q:=155082) (prior:=1543902) (below:=19500) cut21 (by decide) (by decide) fixed21 (by decide +kernel) (by decide)
private def cut23 := 83 :: cut22
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed23 : aboveWheel cut23 12251548 = 1506122 :=
  addPrime (p:=83) (q:=147609) (prior:=1524402) (below:=18280) cut22 (by decide) (by decide) fixed22 (by decide +kernel) (by decide)
private def cut24 := 89 :: cut23
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed24 : aboveWheel cut24 12251548 = 1489327 :=
  addPrime (p:=89) (q:=137657) (prior:=1506122) (below:=16795) cut23 (by decide) (by decide) fixed23 (by decide +kernel) (by decide)
private def cut25 := 97 :: cut24
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed25 : aboveWheel cut25 12251548 = 1474138 :=
  addPrime (p:=97) (q:=126304) (prior:=1489327) (below:=15189) cut24 (by decide) (by decide) fixed24 (by decide +kernel) (by decide)
private def cut26 := 101 :: cut25
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed26 : aboveWheel cut26 12251548 = 1459745 :=
  addPrime (p:=101) (q:=121302) (prior:=1474138) (below:=14393) cut25 (by decide) (by decide) fixed25 (by decide +kernel) (by decide)
private def cut27 := 103 :: cut26
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed27 : aboveWheel cut27 12251548 = 1445805 :=
  addPrime (p:=103) (q:=118947) (prior:=1459745) (below:=13940) cut26 (by decide) (by decide) fixed26 (by decide +kernel) (by decide)
private def cut28 := 107 :: cut27
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed28 : aboveWheel cut28 12251548 = 1432556 :=
  addPrime (p:=107) (q:=114500) (prior:=1445805) (below:=13249) cut27 (by decide) (by decide) fixed27 (by decide +kernel) (by decide)
private def cut29 := 109 :: cut28
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed29 : aboveWheel cut29 12251548 = 1419700 :=
  addPrime (p:=109) (q:=112399) (prior:=1432556) (below:=12856) cut28 (by decide) (by decide) fixed28 (by decide +kernel) (by decide)
private def cut30 := 113 :: cut29
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed30 : aboveWheel cut30 12251548 = 1407454 :=
  addPrime (p:=113) (q:=108420) (prior:=1419700) (below:=12246) cut29 (by decide) (by decide) fixed29 (by decide +kernel) (by decide)
private def cut31 := 127 :: cut30
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed31 : aboveWheel cut31 12251548 = 1396690 :=
  addPrime (p:=127) (q:=96468) (prior:=1407454) (below:=10764) cut30 (by decide) (by decide) fixed30 (by decide +kernel) (by decide)
private def cut32 := 131 :: cut31
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed32 : aboveWheel cut32 12251548 = 1386361 :=
  addPrime (p:=131) (q:=93523) (prior:=1396690) (below:=10329) cut31 (by decide) (by decide) fixed31 (by decide +kernel) (by decide)
private def cut33 := 137 :: cut32
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed33 : aboveWheel cut33 12251548 = 1376594 :=
  addPrime (p:=137) (q:=89427) (prior:=1386361) (below:=9767) cut32 (by decide) (by decide) fixed32 (by decide +kernel) (by decide)
private def cut34 := 139 :: cut33
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed34 : aboveWheel cut34 12251548 = 1367056 :=
  addPrime (p:=139) (q:=88140) (prior:=1376594) (below:=9538) cut33 (by decide) (by decide) fixed33 (by decide +kernel) (by decide)
private def cut35 := 149 :: cut34
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed35 : aboveWheel cut35 12251548 = 1358233 :=
  addPrime (p:=149) (q:=82225) (prior:=1367056) (below:=8823) cut34 (by decide) (by decide) fixed34 (by decide +kernel) (by decide)
private def cut36 := 151 :: cut35
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed36 : aboveWheel cut36 12251548 = 1349597 :=
  addPrime (p:=151) (q:=81136) (prior:=1358233) (below:=8636) cut35 (by decide) (by decide) fixed35 (by decide +kernel) (by decide)
private def cut37 := 157 :: cut36
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed37 : aboveWheel cut37 12251548 = 1341359 :=
  addPrime (p:=157) (q:=78035) (prior:=1349597) (below:=8238) cut36 (by decide) (by decide) fixed36 (by decide +kernel) (by decide)
private def cut38 := 163 :: cut37
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed38 : aboveWheel cut38 12251548 = 1333484 :=
  addPrime (p:=163) (q:=75162) (prior:=1341359) (below:=7875) cut37 (by decide) (by decide) fixed37 (by decide +kernel) (by decide)
private def cut39 := 167 :: cut38
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed39 : aboveWheel cut39 12251548 = 1325851 :=
  addPrime (p:=167) (q:=73362) (prior:=1333484) (below:=7633) cut38 (by decide) (by decide) fixed38 (by decide +kernel) (by decide)
private def cut40 := 173 :: cut39
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed40 : aboveWheel cut40 12251548 = 1318535 :=
  addPrime (p:=173) (q:=70818) (prior:=1325851) (below:=7316) cut39 (by decide) (by decide) fixed39 (by decide +kernel) (by decide)
private def cut41 := 179 :: cut40
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed41 : aboveWheel cut41 12251548 = 1311497 :=
  addPrime (p:=179) (q:=68444) (prior:=1318535) (below:=7038) cut40 (by decide) (by decide) fixed40 (by decide +kernel) (by decide)
private def cut42 := 181 :: cut41
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed42 : aboveWheel cut42 12251548 = 1304564 :=
  addPrime (p:=181) (q:=67688) (prior:=1311497) (below:=6933) cut41 (by decide) (by decide) fixed41 (by decide +kernel) (by decide)
private def cut43 := 191 :: cut42
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed43 : aboveWheel cut43 12251548 = 1298019 :=
  addPrime (p:=191) (q:=64144) (prior:=1304564) (below:=6545) cut42 (by decide) (by decide) fixed42 (by decide +kernel) (by decide)
private def cut44 := 193 :: cut43
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed44 : aboveWheel cut44 12251548 = 1291564 :=
  addPrime (p:=193) (q:=63479) (prior:=1298019) (below:=6455) cut43 (by decide) (by decide) fixed43 (by decide +kernel) (by decide)
private def cut45 := 197 :: cut44
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed45 : aboveWheel cut45 12251548 = 1285257 :=
  addPrime (p:=197) (q:=62190) (prior:=1291564) (below:=6307) cut44 (by decide) (by decide) fixed44 (by decide +kernel) (by decide)
private def cut46 := 199 :: cut45
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed46 : aboveWheel cut46 12251548 = 1279034 :=
  addPrime (p:=199) (q:=61565) (prior:=1285257) (below:=6223) cut45 (by decide) (by decide) fixed45 (by decide +kernel) (by decide)
private def cut47 := 211 :: cut46
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed47 : aboveWheel cut47 12251548 = 1273163 :=
  addPrime (p:=211) (q:=58064) (prior:=1279034) (below:=5871) cut46 (by decide) (by decide) fixed46 (by decide +kernel) (by decide)
private def cut48 := 223 :: cut47
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed48 : aboveWheel cut48 12251548 = 1267610 :=
  addPrime (p:=223) (q:=54939) (prior:=1273163) (below:=5553) cut47 (by decide) (by decide) fixed47 (by decide +kernel) (by decide)
private def cut49 := 227 :: cut48
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed49 : aboveWheel cut49 12251548 = 1262154 :=
  addPrime (p:=227) (q:=53971) (prior:=1267610) (below:=5456) cut48 (by decide) (by decide) fixed48 (by decide +kernel) (by decide)
private def cut50 := 229 :: cut49
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fixed50 : aboveWheel cut50 12251548 = 1256748 :=
  addPrime (p:=229) (q:=53500) (prior:=1262154) (below:=5406) cut49 (by decide) (by decide) fixed49 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem first_survivor_certificate : roughCount 230 12251548 = 1256748 :=
  firstCut_value ((aboveWheel_eq cut50 12251548).symm.trans fixed50)


private def rankFactor : ℕ := 0x30fe96c5130d96281e30d034086d886a581c48f25c801401c65a7f276a61a378100b4d8b1606d2d04c2a652e28c4ce6652283afaddf53787cb701688f4ab70daf4cab53f93d7e71cf2e84d9725d6bffbe8bd4b8e93435ca19c8fffd60142abdd0b8ed5e9265087bebfb8be0623f7b35913e6b1d015766096ac55400a784f7801d406b01ca459b4bef2b3b5cd97e2442b63d69aee6e4a37532ec9a0737f3dd08790e5a5d4a537735f67bf86ff8c8000117d8c015db5a450fbb49778dc5ed9d9de8540065d3ae9e2226aff448176cfec2ce07de76b15ae8fc66881734dc65164a19f95ad25ba4b613ca891be9497c1dae216d7b16a21a11318db6b03246fc8874707556d87b1499de3e3ce7d80686b98de481b73c1081b9b23956965164461fc3e1910c698c34720308c4e66deb1fd9272cfc1c2c79b27da491937d00e063db8ec7b8b4d5c3bb68f6cac31352ff7ce78bbdd55a38e23c16ecc1faa7fc7b7f31e0d0c83bfe2e4202124d74892a07f4fa7c7422c9911c184e39e6128f69d7dc9aec52cabc36a9a5c8a58f90eb39c89481658f12e9678e8b4d81acc1fcb30ece429377b3fc31370003651c33a7b1b8b77a289c230bac4db3a78d4878a063f5d3cdd9c40c7d441fe27fca109b07daa2bd1fa4fba2db928b9c55efb921e4b92a6230a979024b639a36260cd4122fdf06ecfc8e3321bf63ff01098f55af625ab7d34300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem rankFactor_ok : rankFactor = Nat.factorial 600 := by decide +kernel

private def smallPrimeFlag (n : ℕ) : Bool :=
  if n ≤ 230 then decide n.Prime else if n ≤ 53360 then n.gcd (Nat.factorial 230) == 1 else if n ≤ 360448 then n.gcd rankFactor == 1 else decide n.Prime

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem smallFlag_iff (n : ℕ) : smallPrimeFlag n = true ↔ n.Prime := by
  by_cases little : n ≤ 230
  · simp [smallPrimeFlag, little]
  by_cases range : n ≤ 53360
  · simp only [smallPrimeFlag, if_neg little, if_pos range, beq_iff_eq]
    constructor
    · intro cop
      by_contra composite
      have hp := Nat.minFac_prime (by omega : n ≠ 1)
      have square := Nat.minFac_sq_le_self (by omega : 0 < n) composite
      have lim : n.minFac ≤ 230 := (Nat.le_sqrt'.mpr (square.trans range)).trans (by decide +kernel : Nat.sqrt 53360 ≤ 230)
      have one := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos lim)
      rw [cop] at one
      have h := Nat.le_of_dvd (by decide : 0 < 1) one
      exact (not_lt_of_ge h) hp.one_lt
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun dvd => little (hp.dvd_factorial.mp dvd))
  · by_cases upper : n ≤ 360448
    · simp only [smallPrimeFlag, if_neg little, if_neg range, if_pos upper, rankFactor_ok, beq_iff_eq]
      constructor
      · intro cop
        by_contra composite
        have hp := Nat.minFac_prime (by omega : n ≠ 1)
        have square := Nat.minFac_sq_le_self (by omega : 0 < n) composite
        have lim : n.minFac ≤ 600 := (Nat.le_sqrt'.mpr (square.trans upper)).trans (by decide +kernel : Nat.sqrt 360448 ≤ 600)
        have one := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos lim)
        rw [cop] at one
        exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 1) one)) hp.one_lt
      · intro hp
        exact hp.coprime_iff_not_dvd.mpr (fun dvd => (by omega : ¬ n ≤ 600) (hp.dvd_factorial.mp dvd))
    · simp [smallPrimeFlag, little, range, upper]

private def localRank (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => localRank start j + if smallPrimeFlag (start+j) then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem localRank_sound (start j : ℕ) :
    Nat.count Nat.Prime (start+j) = Nat.count Nat.Prime start + localRank start j := by
  induction j with
  | zero => simp [localRank]
  | succ j ih =>
    rw [show start+(j+1) = (start+j)+1 by omega, Nat.count_succ, ih]
    simp only [localRank, smallFlag_iff, Nat.add_assoc]


private def packedCell (code index : ℕ) : ℕ := (code >>> (20 * index)) % 1048576

private def rankRowsOK (code start : ℕ) : ℕ → Bool
  | 0 => true
  | w+1 => (packedCell code start + localRank (64*start) 64 == packedCell code (start+1))
      && rankRowsOK code (start+1) w

private theorem rankRows_at (code start width off : ℕ) (lt : off < width)
    (ok : rankRowsOK code start width = true) :
    packedCell code (start+off) + localRank (64*(start+off)) 64 = packedCell code (start+off+1) := by
  induction width generalizing start off with
  | zero => omega
  | succ width ih =>
    simp only [rankRowsOK, Bool.and_eq_true, beq_iff_eq] at ok
    cases off with
    | zero => simpa using ok.1
    | succ off =>
      simpa only [Nat.add_assoc, Nat.add_comm 1 off, Nat.succ_eq_add_one] using
        ih (start+1) off (by omega) ok.2

private theorem rankRows_join (code start left right : ℕ)
    (a : rankRowsOK code start left = true) (b : rankRowsOK code (start+left) right = true) :
    rankRowsOK code start (left+right) = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    simp only [rankRowsOK, Bool.and_eq_true] at a
    rw [show left+1+right = (left+right)+1 by omega]
    simp only [rankRowsOK, Bool.and_eq_true]
    exact ⟨a.1, ih (start+1) a.2 (by simpa only [Nat.add_assoc, Nat.add_comm 1 left] using b)⟩

private theorem packed_base (code width : ℕ) (init : packedCell code 0 = 0)
    (ok : rankRowsOK code 0 width = true) (i : ℕ) (bound : i ≤ width) :
    Nat.count Nat.Prime (64*i) = packedCell code i := by
  induction i with
  | zero => simpa using init.symm
  | succ i ih =>
    have advance := rankRows_at code 0 width i (by omega) ok
    simp only [Nat.zero_add] at advance
    rw [show 64*(i+1) = 64*i+64 by omega, localRank_sound, ih (by omega), advance]

private def packedRank (code x : ℕ) := packedCell code (x/64) + localRank (64*(x/64)) (x%64)

private theorem packed_correct (code width : ℕ) (init : packedCell code 0 = 0)
    (ok : rankRowsOK code 0 width = true) (x : ℕ) (bound : x/64 ≤ width) :
    packedRank code x = Nat.count Nat.Prime x := by
  unfold packedRank
  rw [← packed_base code width init ok (x/64) bound, ← localRank_sound, Nat.div_add_mod]

private theorem rankBlockStep (code start limit : ℕ) (room : start+16 ≤ limit)
    (first : rankRowsOK code start 16 = true)
    (rest : rankRowsOK code (start+16) (limit-(start+16)) = true) :
    rankRowsOK code start (limit-start) = true := by
  rw [show limit-start = 16+(limit-(start+16)) by omega]
  exact rankRows_join _ _ _ _ first rest

private def rankData : ℕ := 0x7845078410783f07837078320782d0782a0782507823078200781d07818078140780f0780a0780607801077fc077f5077f0077ec077e5077e1077da077d7077ce077ca077c3077bc077b7077b2077ae077a8077a60779c0779707792077900778b07786077850778107779077740776b077630775e0775c07757077520774d07747077430773d0773a077320772e0772a0772707724077210771b0771807712077100770b0770707703076fc076f9076f7076f0076eb076e6076e1076dd076d9076d3076ca076c7076c1076be076bc076b9076b2076aa076a20769f07699076950768e0768907686076820767b076740766d07666076640765e0765b076520764e07647076420763d07638076300762e0762907623076200761a07618076130760d0760807604075fe075f9075f4075ef075ed075e6075e3075dc075d5075cd075c8075c2075c0075b9075b4075b1075ac075a60759f0759a07596075930758e07589075830757d07577075730756f07567075600755c07556075520754a07544075400753c0753a075310752d0752b07526075230751d0751a075160750d0750707502074fc074f9074f6074f1074ec074e3074dc074da074d5074d0074cb074c7074c3074bd074b8074b3074b1074ab074a4074a20749807493074910748a07484074820747e074740746f0746a074660745f0745c07457074520744e0744a07447074430743c07434074310742907426074210741c0741a074150740e0740a07404073fe073f5073ef073eb073e6073e0073db073d7073d3073ce073c9073c1073bb073b5073af073a9073a4073a3073a00739a07398073930739007389073830737d07377073730736e0736807366073620735f07359073530734a07343073400733c07337073320732d07328073250731f0731807312073100730907302072fc072f7072f3072ee072eb072e8072e3072dc072d9072d4072cf072cc072c6072c2072b9072b5072b0072ab072a70729f0729a07296072910728c07288072830727c0727807271072700726a072630725e0725a07255072510724b072430723e07239072350722f0722807225072200721a07216072120720e0720807201071fd071fa071f7071f1071ec071e5071df071db071d8071d6071d2071cf071c9071c3071be071ba071b7071b4071b0071aa071a6071a20719c07199071950718d071870717f0717807170071700716c071680715e0715a07156071510714a07146071410713d07138071310712b07127071240711f0711807114071100710807104070fc070f6070ef070eb070e7070e4070e1070d8070d3070cd070c9070c5070c1070bb070b8070b2070ad070a8070a40709e0709a07096070920708d07086070800707907076070710706e07066070600705b07057070520704c07047070420703f07039070350702f0702b07027070250701e07018070130700f0700b0700306ffd06ff706ff106fec06fe906fe406fdd06fd806fd306fd006fcb06fc706fc306fbf06fbc06fb406fb106fae06faa06fa106f9c06f9806f9306f8c06f8606f8206f7f06f7906f7506f6d06f6906f6506f5e06f5906f5206f4c06f4906f4406f4206f3d06f3606f3206f2b06f2506f1f06f1d06f1a06f1406f0e06f0906f0306efe06ef906ef206eec06ee706ee506ee006ed906ed206ecd06ec806ec506ec106eb906eb406eae06ea906ea406ea106e9c06e9706e9106e8e06e8b06e8306e8006e7e06e7906e7106e6c06e6906e6606e6006e5a06e5506e5106e4806e4406e3f06e3906e3206e2c06e2606e2106e1906e1406e0f06e0c06e0906e0106dfc06df606df506df106de906de306ddc06dd806dd506dd206dd006dcd06dc606dbe06dbb06db706db006dac06da606d9f06d9906d9406d8f06d8906d8506d8106d7c06d7506d7106d6d06d6506d5d06d5806d5406d4d06d4806d4206d3e06d3806d2f06d2b06d2506d2306d1c06d1506d1106d0e06d0906d0606d0006cfd06cf906cf306cee06ce906ce506cdc06cdb06cd506cd306ccc06cc906cc306cbe06cba06cb406cb106cac06ca506c9e06c9b06c9606c9106c8c06c8806c8506c7c06c7606c7206c6f06c6706c6206c5e06c5806c5206c5106c4b06c4506c3c06c3806c3206c2f06c2906c2706c2006c1a06c1806c1406c0d06c0906c0306bff06bfa06bf706bf006beb06be606be006bd806bd306bcd06bc706bc406bbd06bba06bb406bae06ba606ba206b9b06b9706b9206b8c06b8606b8106b7e06b7806b7106b6c06b6506b6106b5c06b5806b5206b4e06b4606b3f06b3906b3506b3306b2a06b2706b2206b1c06b1506b1106b0a06b0706b0106afc06af406aef06aeb06ae706ae206add06ad806ad306acc06ac606ac006aba06ab606ab106aab06aa706aa106a9d06a9606a9106a8b06a8806a8306a7d06a7906a7606a7006a6906a6206a5d06a5706a5206a4f06a4b06a4706a4206a3c06a3806a3406a3106a2b06a2506a2206a1b06a1606a1206a0e06a0906a03069fd069f6069f2069ec069e4069df069dc069d7069d0069ca069c1069be069bc069b7069af069aa069a6069a00699c06996069900698b06988069830697d06976069710696e06969069630695d06952069510694a06944069400693e0693a069350692e0692b06925069210691e0691a069130690f069090690506903068fd068f9068f4068ee068e6068e2068e0068d9068d4068ce068c9068c4068bf068bc068b5068b0068ae068aa068a6068a00689c06898068920688d06886068820687d06875068720686c068660685f0685a068560684f0684d0684906845068400683706833068300682706825068230681b0681706813068110680b068080680606800067fa067f4067f1067ec067e7067e1067dc067d6067d0067cb067c7067c1067b9067b6067af067ac067a8067a20679c06796067900678b06787067800677d06778067740676f0676b06764067620675c067570675006749067420673e0673906738067300672c067260671e06719067130670c0670806705066fe066f7066f0066eb066e7066e2066de066d8066d1066cd066c9066c4066c0066b9066b3066ad066a6066a20669a066940668f0668d066880668206679066730666d06667066620665f0665a06653066500664b0664a066430663f0663a0663706636066300662806623066200661a066140660d0660c06604065ff065f9065f7065f1065e9065e6065e1065da065d6065d1065c9065c3065bd065b7065b1065ad065aa065a20659d06598065930659006589065850657f0657d06578065710656e06569065630655e0655706553065500654a065460653f0653d0653a065340652f0652a065240651e0651c06519065130650e0650a06504064ff064fa064f4064f0064eb064e4064e2064dd064d5064d3064cd064c8064c2064c0064bb064b8064b4064af064a8064a3064a10649a064920648c06487064820647b06479064740646f0646806464064600645b064540644e06446064410643d0643c06437064340642f0642b06427064200641c06418064140640c0640706402063fb063f5063f2063ee063eb063e6063e2063db063d4063cd063c6063c3063bd063b7063b4063b0063ac063a7063a10639d0639b06395063920638e06389063850637e0637806376063720636e06368063640635c06358063530634d06347063430633e0633906336063320632b06325063240631d06318063140630e0630c0630606301062fd062f5062f1062ed062e7062e1062dd062d6062d4062cd062c9062c5062be062b8062b1062ab062a5062a00629e06298062930629006286062810627d06278062720626e0626906264062610625b06256062500624b062450623c062360622e0622906224062200621c06214062120620c0620706202061fe061f8061f2061ee061eb061e6061e4061e0061d9061d5061d1061ce061ca061c5061c3061c0061ba061b1061ad061a6061a00619c0619a06198061940618d06188061830617d061750616f0616a061670616506162061600615a06153061510614d06148061410613c061360612f0612906126061240611e0611a061150610f0610b0610806103060fb060f3060ec060e7060e1060da060d5060cf060cc060c4060c0060b9060b3060b0060ab060a8060a10609c06099060930608d0608706083060820607e0607c060760606e0606b060650605f0605a06055060500604b06045060440603f06037060330602e0602b060270601f0601a060130600f060080600105ffd05ff405fed05fea05fe605fe205fdc05fd505fcf05fcd05fc805fc305fba05fb405fb005fab05fa605f9d05f9705f9205f9005f8a05f8705f7f05f7b05f7605f7005f6b05f6805f6305f5f05f5b05f5505f4d05f4905f4405f4005f3b05f3a05f3405f2d05f2b05f2605f2405f1c05f1505f1105f0c05f0505efe05ef805ef505ef005eed05ee605ee105edc05ed605ed305ece05eca05ec605ec105eba05eb505eb005ead05ea905ea605e9f05e9a05e9505e9005e8c05e8705e8105e7a05e7505e7205e6e05e6705e6205e5d05e5805e5205e4c05e4705e4405e3c05e3505e2d05e2b05e2705e2205e1c05e1705e1005e0b05e0405e0005dfb05df605df005dec05de705de105ddd05dd305dcf05dc805dc405dc005dbe05db805db605db205dac05da505d9e05d9905d9505d8f05d8905d8505d8205d7e05d7705d7505d7005d6e05d6b05d6505d6105d5d05d5805d5005d4a05d4405d4105d3c05d3705d3305d3005d2a05d2605d2105d1705d1005d0b05d0405d0305cfc05cf805cf305cec05ce705ce305cde05cd905cd405ccf05ccb05cc805cc105cbb05cb705cb205cae05ca605ca405c9e05c9a05c9305c8e05c8605c8305c7c05c7805c7205c6a05c6605c6105c5b05c5705c5205c4f05c4b05c4505c4105c3c05c3605c3305c2a05c2505c2205c1b05c1505c1005c0905c0505bff05bf705bef05beb05be705be405bdb05bd905bd805bd505bd005bcb05bc805bc305bc105bbb05bb405bad05ba505b9f05b9605b8f05b8805b8005b7b05b7505b6f05b6905b6605b6305b5b05b5405b4f05b4b05b4705b3e05b3b05b3905b3305b2e05b2a05b2405b2005b1b05b1205b0b05b0805b0305afd05af705af305aef05ae805ae405ade05adb05ad705acf05aca05ac305ac105aba05ab505ab005aa805aa205a9f05a9805a9405a9205a8e05a8705a8205a8005a7a05a7405a6e05a6905a6305a5b05a5805a5505a5005a4905a4105a3e05a3705a3505a2e05a2705a2305a1c05a1905a1605a1005a0e05a0705a02059fc059f7059f1059ee059e7059e3059dd059d8059d1059cc059c6059c5059c2059bc059b6059b2059ab059a6059a30599c0599705993059900598d05987059810597b05977059710596c05968059630595d05958059520594d0594a059470593f0593d0593a059330592d0592b059240591f0591a059130590e0590a0590405900058fc058f7058f0058ed058ea058e2058df058dc058d7058cf058ca058c2058bd058b7058b1058ab058a6058a30589b05896058900588c05884058820587f0587805874058710586b058670586005859058530584f0584a05847058430583e0583b05836058330582e05828058240581e0581a05816058120580f0580705803057fd057f7057f1057eb057e7057e3057db057d7057d1057cb057c6057c3057be057b6057b0057a9057a30579d05796057910578905785057810577f0577c05777057730576e0576a05765057620575b057560574f0574b057420573d05736057310572b057260571f057190571705714057100570c0570905704056fb056f7056f3056ee056ea056e6056e2056dc056d7056d1056cd056c6056c1056bf056b8056b4056ac056a7056a5056a00569b056950568d05687056830567f056760566e0566a056640565c0565a056540564d05645056410563f0563c0563805635056320562d0562c05628056220561b056150560f0560a0560605601055fe055f8055f2055ea055e6055e1055dc055d8055d0055cd055c9055c7055be055b7055b1055ad055a5055a10559c05596055920558b05587055800557a055740556d05568055630555e05557055540554c05547055430553c05537055330552e0552d05528055240551b05518055100550b05505054fe054fa054f3054f1054ec054e7054e0054da054d5054d2054cc054c7054c3054bf054b8054b3054ad054a6054a20549b0549805491054900548905485054800547d05478054720546d054670546105459054550544f054470543f0543b05437054300542c05427054230541e0541805417054110540a05403053fd053f7053f4053f2053eb053e5053de053dc053d9053d5053d1053cb053c6053bf053bb053b6053ae053a8053a5053a00539d05397053910538f053870537f05379053750536f05369053620535e05358053540534c05346053420533e05336053330532e05327053230531c05318053120530f0530a0530705301052fa052f7052f2052ed052e5052e0052db052d6052d1052cb052c7052c1052ba052b6052b1052ac052a5052a10529d05299052950528f05289052840527e0527805275052700526b05266052600525b052540524c05246052410523905236052310522c05227052230521e0521b0521905216052100520a05207051ff051fa051f5051f2051e9051e7051e1051da051d5051d2051ce051c8051c3051bd051ba051b6051b1051ac051a8051a40519e0519805195051900518c05186051810517d0517a05176051720516d05169051630515a05156051510514a051440513f0513a051330512e0512c051250512005117051110510d0510905103050fe050fc050f8050f2050ed050e8050e5050e1050dc050d6050d0050cb050c7050c4050c0050bc050b6050b1050ac050a7050a20509d05098050920508d0508a05088050830507c05077050730506e0506605064050610505d050550504f05048050440503d0503705034050310502d05027050210501c05018050110500d050090500404fff04ffc04ff304fec04fe604fe304fdb04fd604fd104fcc04fc804fc004fb704fb304fac04fa504fa104f9b04f9704f9104f8a04f8204f8004f7d04f7704f6f04f6a04f6304f5e04f5904f5304f4d04f4404f4004f3904f3504f2f04f2904f2604f2104f1f04f1b04f1804f1504f0e04f0704f0004ef804ef204eee04eea04ee404edd04ed704ed404ed304ecd04ec804ec104ebe04eb704eb304eae04ea804ea304e9e04e9b04e9504e9004e8c04e8704e8004e7c04e7804e7104e6c04e6604e6304e5b04e5704e5104e4b04e4404e4004e3a04e3504e3104e2a04e2604e2204e1c04e1804e1104e0d04e0704e0304dff04df804df104deb04de704de104ddd04dda04dd304dce04dcb04dc604dc404dbe04db804db304dad04da404d9f04d9c04d9504d8e04d8704d8304d7c04d7904d7504d7004d6c04d6804d6404d5d04d5704d5504d4e04d4904d4204d3b04d3704d3304d2f04d2704d2204d1d04d1804d1104d0c04d0a04d0504cfd04cfa04cf204cf004cec04ce304cde04cd804cd204ccf04cca04cc504cc104cb904cb304cb104cac04ca804ca604c9e04c9604c9104c8a04c8204c7c04c7504c7004c6b04c6604c6104c5b04c5804c5504c4f04c4804c4004c3d04c3604c3204c2c04c2504c2004c1904c1304c0c04c0a04c0704c0304bfd04bf604bf304bee04bea04be604be104bda04bd704bd204bce04bc704bc004bb904bb304bad04baa04ba504ba004b9a04b9604b9004b8a04b8304b8004b7b04b7704b7304b6e04b6904b6604b6104b5a04b5704b5204b4d04b4704b4204b3c04b3904b3604b3104b2b04b2604b1f04b1a04b1604b1104b0d04b0b04b0704b0204afc04af404aef04aea04ae504ade04ad904ad304ad004aca04ac604ac104aba04ab304aad04aa704aa404a9f04a9b04a9604a9104a8c04a8804a8204a7c04a7504a6f04a6a04a6504a6204a5904a5404a5204a4f04a4a04a4404a4204a3a04a3604a3404a3004a2a04a2504a2204a1e04a1904a1204a0c04a0804a01049fd049f8049f2049ee049e9049e3049dc049d6049d2049cc049c9049c2049bc049b7049b2049ae049ab049a6049a00499b049950498e04988049800497b049760496e0496a049630495f04959049540494c04948049430493b049360492e0492704924049200491a04916049110490e0490a04904048fe048fa048f1048eb048e7048e0048da048d5048d0048ca048c3048c0048bb048b7048b3048ab048a70489d04896048910488b048850487f0487b04877048720486c04867048610485e0485d04855048530484c04846048400483a048330482c04829048210481a04816048120480e0480b0480604801047fa047f3047eb047e7047e3047dd047d7047d1047cd047c8047c3047bf047b9047b5047b1047ab047a50479f0479804792047900478d04787047840477b04776047710476d04768047630475f0475a04758047520474a047430473c0473904738047320472c04727047210471d04717047110470c047090470504700046fa046f6046f1046ee046e7046e3046dc046d6046ce046c6046c1046bc046b6046af046ab046a7046a20469f04699046930468f04689046840467e0467904676046720466c0466904666046620465904655046510464a04648046400463d04636046310462b046250461f0461a04616046100460a0460504601045fd045fa045f7045f1045e9045e5045dd045da045d5045ce045c9045c5045be045b8045b3045ad045a9045a30459e04598045910458e04589045830457d04577045720456f0456a045640455b04556045510454a04545045430453c04538045330452d04528045230451d0451804516045110450d0450604502044fb044f5044ef044ea044e5044de044d9044d7044d3044cd044c8044c2044bd044b8044b2044ac044a5044a10449c04495044910448b04484044800447c0447804474044710446e0446a044650445e0445a044540444d04447044410443d04437044310442e04427044200441c04419044130440f0440a04402043fe043f6043f1043ec043e9043df043d9043d5043d2043cb043c5043c0043ba043b5043ae043aa043a6043a10439a043950438f0438b043820437a0437904374043700436c04366043610435b04359043540434c04347043400433b04333043300432e04328043220431e0431a04316043120430c0430704301042fc042f6042f1042eb042e5042df042d6042d1042cb042c6042c1042bf042b9042b3042af042a7042a30429a04296042930428e04288042830427b04277042730426e0426e04268042610425b04258042550424f0424a04246042400423a042320422f0422a042220421a04214042110420e0420904203041fc041f6041f0041ef041ea041e5041e2041db041d5041cf041ca041c2041bc041b6041af041a9041a10419e041960418f0418c04187041810417d04177041710416a041640415f0415b04157041520414c04146041400413b04137041320412c04128041220411d04116041100410b0410704104040fe040fc040f5040ee040e7040e1040d9040d4040d2040cf040c9040c5040be040b8040b3040b0040a9040a10409c04095040900408b04087040820407d040740406e04068040600405d04058040500404c04048040430403f0403904038040310402a04026040220401d0401b04018040160400f0400c040070400403ffd03ff903ff403fed03fe503fe003fde03fd903fd203fca03fc603fbe03fb903fb203fad03fa603fa003f9903f9403f8e03f8803f8403f7e03f7803f7503f6c03f6503f5e03f5b03f5703f4e03f4903f4203f3e03f3803f3203f2d03f2803f2303f1f03f1903f1203f0d03f0703f0403f0103efe03ef803ef203eef03eea03ee503ee103edb03eda03ed303ecc03ec903ec103ebc03eb803eb203eab03ea303e9d03e9403e9003e8903e8303e7f03e7703e6f03e6a03e6403e5f03e5903e5303e5103e4c03e4703e4203e3d03e3903e3703e3503e2f03e2a03e2503e1f03e1c03e1503e1103e0a03e0603e0003dfb03df703df103dec03de803de303dda03dd503dcf03dca03dc403dbe03db703db303dae03da903da703da403d9c03d9703d9203d8e03d8803d8303d7f03d7903d7503d6f03d6903d6103d5c03d5603d5203d4b03d4703d3f03d3a03d3603d3103d2c03d2603d2003d1a03d1303d0f03d0803d0203cfd03cfa03cf603cf103cec03ce703ce103cdd03cd803cd203cca03cc403cbf03cbc03cb503cb103cab03ca503c9e03c9603c9303c8d03c8703c8203c7c03c7703c7003c6b03c6403c6003c5a03c5603c5203c4a03c4403c4003c3b03c3603c3003c2b03c2603c2303c1d03c1903c1403c0f03c0803c0503c0103bfc03bf603bf403bee03be903be603bdf03bdc03bd603bd303bcc03bc903bc503bbe03bb903bb303baf03ba903ba303b9c03b9403b8f03b8903b8303b7e03b7803b6f03b6b03b6903b6403b5e03b5803b5403b4d03b4b03b4603b4303b3f03b3903b3503b2d03b2a03b2403b1c03b1603b1103b0b03b0803b0303aff03afa03af403af103aee03ae903ae503ae003ada03ad603ad303acb03ac503ac003ab903ab403ab003aaa03aa103a9f03a9703a9303a8e03a8a03a8303a7f03a7903a7303a6f03a6b03a6603a5f03a5b03a5603a5003a4a03a4303a4003a3703a3103a2b03a2403a1f03a1b03a1903a1103a0e03a0c03a0703a03039fb039f6039f3039e9039e7039e2039db039d6039d1039cd039c6039c1039be039b9039b2039ac039a9039a40399e03997039900398703985039800397a03976039730396d03968039610395b03958039550394e039460393f03938039330392d03927039220391d0391a039120390d039090390403900038fb038f8038f1038ee038e8038e1038dd038d8038d1038ce038c7038c4038c0038bb038b7038b0038ab038a5038a10389b03898038920388e03889038840387b038720386c03867038610385c03858038540385003847038410383d0383703833038300382c03825038240381d0381803815038140380d03806037ff037f7037f2037eb037e7037e2037dc037d6037d0037ca037c6037c1037be037b8037b2037ac037a6037a20379a03797037930378d03788037810377c037780376f0376a037650375f0375d03757037540374f0374c037440373c03737037310372c0372b03725037200371c037140370d0370703702036fe036f8036f2036ef036e6036e3036de036d7036d4036ce036c7036c3036be036b8036b3036ac036a60369e03697036910368c036870367f0367a03675036710366a036650365e0365903654036510364d03646036410363b03636036310362a036250361f0361a036140360e0360803604035fd035fc035f7035ef035e9035e1035dc035d5035d2035cc035c2035bc035b6035b0035ab035a6035a00359903596035900358b03584035800357c03577035710356c0356803565035610355b035550354f0354a035440353f03539035330352d03526035200351b03517035120350c0350603502034fe034f8034f3034ed034ea034e3034de034d9034d3034cf034c8034c1034bb034b7034b2034ad034a6034a00349b034940348c03487034830347f0347b03476034710346a03466034610345c03455034510344b03447034410343c03437034310342c03426034230341f0341903415034100340c0340603400033fb033f2033ed033e9033e6033dd033db033d5033d2033cf033ca033c4033be033ba033b5033b1033a7033a5033a00339c03399033930338c03388033810337c03377033710336a033650335d03357033520334d03349033450333d03337033310332b03329033240331e03318033120330b03304032fe032fb032f3032ee032e8032e2032db032d7032d3032cd032c8032c3032be032b8032b2032ac032a9032a20329c032950328d0328b03287032810327e0327b032740326f0326b032680326103259032540324e03247032420323d03237032320322b03227032210321c03218032130320f0320a03204031ff031fa031f2031ee031e9031e2031dc031d9031d2031ce031c7031c3031bc031b7031b3031ab031a40319c031940318e03188031830317e0317903176031700316c03168031610315a031510314e03145031400313a031340312d0312a031240311e03119031130310f0310b0310503101030fe030f9030f5030ed030e8030e1030db030d6030d0030ca030c8030c3030be030b8030b2030ae030aa030a50309f03099030920308e03089030820307e03076030730306d030670306003058030550304d03049030430303e03036030330302d03029030260301f0301a030140300e03009030030300002ff902ff302fef02fe802fe202fdf02fdb02fd402fcf02fce02fc802fc302fc002fb702fb302fad02fa602fa002f9a02f9302f8e02f8a02f8302f7f02f7a02f7502f7102f6b02f6802f6302f5d02f5502f4e02f4902f4302f3e02f3902f3302f2f02f2602f2002f1a02f1702f1202f0b02f0602f0102ef902ef202eeb02ee602ee002edb02ed702ed302ecf02eca02ec302ebf02eb602eaf02ea802ea302e9f02e9a02e9502e8d02e8902e8402e8002e7c02e7602e7302e7002e6902e6402e5e02e5a02e5302e4e02e4902e4502e3d02e3a02e3502e2d02e2802e2102e1f02e1902e1202e0a02e0502e0002dfc02df602df202dec02de502de102dda02dd602dd102dcd02dc902dbf02db802db502db102dab02da402da202d9802d9402d8e02d8702d8502d7e02d7902d7602d6f02d6902d6302d5e02d5802d5102d4902d4502d4002d3a02d3702d3102d2d02d2702d2202d1a02d1602d1102d0e02d0802d0102cfb02cf602cf102ceb02ce502cdf02cda02cd102cca02cc602cc402cc102cbc02cb502cae02ca802ca202c9b02c9302c8f02c8a02c8702c8202c7b02c7202c6b02c6602c5e02c5702c5202c4d02c4a02c4402c4002c3b02c3502c3102c2a02c2502c1f02c1a02c1202c0c02c0602bfe02bf902bf302bf102bed02be802be202bdd02bd902bd102bce02bc902bc202bbc02bb802bb002bac02ba602ba402b9d02b9702b9402b8d02b8802b8502b7f02b7902b7402b6d02b6602b5e02b5902b5502b4f02b4b02b4602b3f02b3a02b3302b2f02b2b02b2402b1d02b1702b1202b0d02b0702b0402b0102afa02af402aef02aeb02ae502ae002ad902ad602ad102ace02ac302aba02ab202aae02aa702aa202a9d02a9a02a9502a8e02a8802a8402a7e02a7802a7402a6f02a6b02a6302a5e02a5702a5002a4e02a4802a4402a4002a3b02a3402a2f02a2a02a2402a1d02a1902a1402a0d02a0902a0502a00029fc029f8029f2029ee029eb029e1029d8029d1029ca029c2029bf029ba029b7029b2029ac029a8029a4029a10299a029940298b029860297f0297c02976029730296a029630295f02959029540294d02947029450293f0293b029350292f0292a029260291d02917029130290d0290b02903028fa028f4028ef028ed028e7028e1028df028dc028d5028d3028cc028c3028bf028bb028b7028b0028a9028a30289d02897028920288e02886028810287d028740286b02867028600285c02858028540284d02848028430283e02839028300282b028260281f0281b028140280f0280802804027fe027fc027f8027f5027f0027eb027e6027e2027dc027d6027d0027cc027c5027bf027b7027af027ac027a7027a20279c027940278c02785027810277e02779027720276c0276a027650275f02759027560274e0274b027420273d02735027310272d0272a027250271f0271a027130270b02704026ff026f8026f3026f0026ea026e5026e0026da026d4026cd026c4026c0026ba026b7026b2026ad026a5026a20269e02697026920268f0268a026880267f0267c02677026720266d0266a026650265f02658026530264d02649026440263d026360263102628026210261c02615026110260a02605025ff025f9025f2025ec025e6025e0025db025d5025cd025c8025c2025bf025b9025b4025af025aa025a60259e0259a025920258d02589025830257e0257a02575025710256c025640255e02558025540254b02548025430253d0253a025340252e02526025210251b025120250d0250802501024fc024f7024f3024ec024e4024df024da024d5024d2024cf024c9024c3024bd024b7024b2024af024aa024a20249e02498024910248d0248a024830247f0247c024740246f0246b024630245d02457024530244f02447024430243d02437024320242c0242a024240241e02417024130240c0240502400023fb023f6023ee023e8023e4023dc023d5023d0023c9023c3023bf023ba023b2023ac023a9023a30239a02397023900238a023830237f0237a023750237002369023600235c0235702353023510234d023470233f0233a023350232d02328023220231b02317023120230d02305022fe022f7022ef022e9022e6022e0022d5022d0022ca022c3022be022b9022b5022ad022aa022a30229f0229b02297022910228b022850227f0227a022750226c02265022620225d02257022510224e02249022430223f02238022330222c02229022240221c02217022100220802202021fc021f5021f0021ec021e5021df021d7021d1021cb021c7021c1021bc021b6021af021a8021a30219d021930218f0218802184021810217c02178021730216f0216b02168021640215f02159021530214f0214a021420213a021330212b02126021220211c02116021100210a0210502100020f9020f5020f2020ec020e7020e4020dd020d8020d3020ca020c4020bd020b7020b0020ab020a8020a30209d02099020940208e02086020810207c02077020710206e02065020610205a020550204f0204b02046020410203a02035020320202b020230201e02017020130200b020060200001ffb01ff701ff101fed01fe801fe401fdd01fd801fd401fcb01fc601fc101fb801fb601fb101fab01fa701fa101f9f01f9601f9101f8e01f8601f8001f7901f7501f7001f6b01f6201f5c01f5901f5101f4901f4401f3f01f3a01f3201f2c01f2601f2201f1d01f1701f1001f0d01f0601f0201efa01ef301eeb01ee801ee001edb01ed201ecc01ec701ec201ebe01eb901eb301eac01ea401ea001e9d01e9501e9001e8601e8201e7d01e7701e7001e6c01e6801e6101e5a01e5501e4f01e4801e4401e3f01e3c01e3501e2e01e2a01e2601e2001e1901e1201e0e01e0b01e0501e0101df901df501def01dea01de501de101ddb01dd301dcd01dc601dbd01db701db201dab01da401d9e01d9901d9501d8f01d8a01d8401d7e01d7901d7401d7001d6b01d6201d5d01d5801d5401d4d01d4a01d4301d3f01d3701d3201d2f01d2901d2401d1c01d1701d0d01d0a01d0501cfd01cf801cf101ceb01ce701ce101ce001cd801cd001ccb01cc301cc101cb901cb301cae01ca801ca201c9d01c9501c8f01c8901c8401c7f01c7901c7501c7101c6901c6301c5c01c5701c5101c4b01c4601c4201c4001c3b01c3501c2f01c2601c2001c1d01c1601c0d01c0901c0501bfe01bfc01bf601bf001be901be401bdd01bd801bd001bc901bc201bbe01bb701bb301baf01baa01ba201b9b01b9201b8a01b8701b8001b7c01b7401b6c01b6501b6101b5d01b5701b5201b4b01b4601b4001b3b01b3501b2f01b2701b2001b1a01b1401b0f01b0801b0201afe01afa01af801af601aed01ae501ae001add01ad501ad001acb01ac501ac301aba01ab601aaf01aa901aa401aa101a9801a9201a8f01a8c01a8701a8101a7c01a7701a7301a6b01a6501a5e01a5701a5301a4e01a4601a4001a3701a3201a2e01a2701a1f01a1a01a1401a0e01a0801a02019fe019f6019f2019ec019e5019e0019da019d5019d2019ce019ca019c3019be019b6019b3019ac019a70199f019980198e0198a019840197e01979019750196e019650195f0195b019550194f0194a01946019410193801935019300192c01928019220191e01918019130190d0190a01906018ff018f9018f0018e9018e1018db018d5018cc018c4018c0018bc018b8018b2018ac018a6018a00189c01896018920188b018850187e0187a01877018700186d01868018600185a018520184e01849018460184001838018320182a018230181e0181801813018100180a0180701801017fd017f4017f1017ea017e4017db017d8017d2017ce017c9017c3017bf017b9017b2017ac017a6017a20179f0179a017940178c01787017820177c017730176b01769017610175b017540174b017460173d0173c01737017310172c01726017220171c017140170e0170c01703016fd016f5016f0016eb016e6016df016d8016d0016cb016c6016c1016bd016b6016b1016aa016a40169c016960169101688016830167b016750166f01669016630165a016540164f0164a016440163f01638016330162f016270161e0161901612016090160501600015fb015f7015f0015ec015e5015e0015d9015d4015ce015c9015c5015bf015ba015b4015ac015a50159c01597015900158d01588015820157f01579015710156b01565015600155a015510154d01549015420153e01538015320152c015240151f01518015120150c0150801500014fb014f5014ee014eb014e5014e0014db014d4014cf014ca014c3014be014b8014b1014ab014a60149f014990149101488014810147e01477014700146d01467014600145b014540144f0144c01447014420143a01437014310142a014250142001419014110140a0140401400013f9013f2013ec013e6013e1013db013d3013ce013c9013c4013bb013b5013ae013a8013a50139e01396013900138a013850137e01376013710136c01366013610135c01356013520134b01346013400133b013320132c013260131d0131a013130130c0130601303012fa012f4012f1012ee012e8012e2012db012d5012cf012c9012c2012bc012b7012b1012ac012a50129f0129901294012910128a012840127f01279012730126e0126a012630125c01256012520124a01246012430123c012350123001229012230121b012170120d0120a0120501203011fb011f4011ed011e7011de011d8011d4011cd011c9011c3011bc011b7011b2011ab011a9011a30119e0119a011960118f01189011830117c011770116d01167011620115e011530114c011460114101137011330112d011270111e01117011110110b01107010fd010f7010f1010ec010e6010e2010da010d2010cc010c6010c0010ba010b3010ac010a7010a40109c01097010900108b01087010840107e01077010710106b010650106001057010510104c01045010410103a010360102f01028010230101c010140100d010090100200ffc00ff700ff000fe800fe000fdb00fda00fd400fd000fc600fc100fb900fb600fb200faa00fa600fa000f9b00f9800f9100f8a00f8100f7a00f7600f6e00f6900f6300f5e00f5900f5200f4c00f4400f3f00f3600f2f00f2a00f2200f1c00f1500f1100f0a00f0400eff00ef900ef400eeb00ee600ee000ed900ed300ed100ecc00ec400ec000eb800eb400eac00ea700ea200e9a00e9400e9000e8b00e8400e7f00e7900e7200e6c00e6400e5e00e5900e5200e4900e4400e3c00e3a00e3500e2f00e2900e2300e1b00e1700e0e00e0600dff00df900df200dea00de800de100ddb00dd400dcc00dc500dc000db800db300daf00da800da100d9b00d9400d8900d8300d7e00d7700d7000d6800d6300d5f00d5b00d5600d4f00d4900d4400d3c00d3900d3400d2d00d2500d1d00d1600d1000d0a00d0500cfd00cf700cf200cea00ce500cdf00cd800cd400ccf00cca00cc300cbd00cb300caf00caa00ca600c9e00c9a00c9500c8f00c8800c8400c7f00c7600c7100c6b00c6400c5b00c5700c5100c4d00c4600c4000c3a00c3400c2a00c2000c1a00c1400c0f00c0800c0400bfe00bf800bf300bed00be500be000bd700bce00bc800bc400bbd00bb800bb100bad00ba800ba300b9f00b9800b9100b8a00b8400b7d00b7800b6e00b6600b6200b5d00b5800b5000b4a00b4300b3c00b3600b3100b2a00b2300b1d00b1600b1000b0a00b0200afb00afa00af000aeb00ae400add00ad700ad100acb00ac500abf00ab900ab400aaf00aa900aa500a9f00a9a00a9300a8d00a8b00a8400a7e00a7400a6c00a6700a5e00a5700a5000a4b00a4300a3a00a3400a3000a2c00a2500a2000a1900a1400a0b00a03009fd009f6009f2009ea009e3009dc009d5009d0009cb009c4009bd009b9009b2009ab009a20099c009970099000989009820097d009740096d009660095d00957009540094d009450093f00938009310092a009260091e00918009130090e0090800903008fa008f4008ee008e8008df008da008d1008ca008c3008be008b7008b1008ae008a60089d008940088e00888008800087a008750086f0086a00865008620085c00855008510084d008460083e00838008310082a008220081a008140080e00805007ff007fa007f2007ed007e8007e0007d9007d2007ca007c2007bf007b7007b1007aa007a30079c00797007920078d007840077f00778007720076c00765007610075a007550074c007460074100738007340072c007260071c00716007100070900702006fa006f1006eb006e4006dd006d9006d2006cb006c5006ba006b4006ad006a4006a000696006910068b00687006800067b006760067000669006610065c006530064b006450064000638006320062c006260062100618006130060b00604005fc005f6005ef005ea005e1005da005d1005ca005c3005bd005b4005af005a6005a00059a005920058d005810057d00577005710056d005650055e00559005520054c005450053e00538005310052a005230051e005170050f0050900503004fc004f7004f0004e6004e1004da004d1004cd004c6004bf004b8004af004a9004a00049c004950048b004850047c004760046e004670046100459004540044c004450043c004330042c004240042100419004140040b00404003fe003f5003ef003ea003e1003db003d6003cd003c7003be003b4003ad003a9003a10039c003940038e00389003800037900371003690036300359003540034b00346003420033800330003270032100319003110030c00307002fc002f5002ee002e3002de002d7002ce002c4002c0002b9002b2002ad002a40029b002910028b002860027f002770026f002670025f00258002520024c002420023d002340022d002250021b002140020d00206001fe001f6001eb001e2001de001d4001cd001c4001bd001b7001af001a8001a10019900191001860017d001770016f001680015e001560014d001460013e001350012b001250011b001160010d00105000fb000f2000e9000de000d9000cf000c6000be000b5000ac000a20009a00091000870007e000730006900061000560004c00042000360002b0001f0001200000

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile0 : rankRowsOK rankData 0 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 256 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile1 : rankRowsOK rankData 256 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 512 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile2 : rankRowsOK rankData 512 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 768 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile3 : rankRowsOK rankData 768 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 1024 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile4 : rankRowsOK rankData 1024 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 1280 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile5 : rankRowsOK rankData 1280 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 1536 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile6 : rankRowsOK rankData 1536 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 1792 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile7 : rankRowsOK rankData 1792 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 2048 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile8 : rankRowsOK rankData 2048 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 2304 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile9 : rankRowsOK rankData 2304 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 2560 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile10 : rankRowsOK rankData 2560 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 2816 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile11 : rankRowsOK rankData 2816 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 3072 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile12 : rankRowsOK rankData 3072 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 3328 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile13 : rankRowsOK rankData 3328 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 3584 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile14 : rankRowsOK rankData 3584 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 3840 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile15 : rankRowsOK rankData 3840 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 4096 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile16 : rankRowsOK rankData 4096 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 4352 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile17 : rankRowsOK rankData 4352 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 4608 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile18 : rankRowsOK rankData 4608 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 4864 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile19 : rankRowsOK rankData 4864 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 5120 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile20 : rankRowsOK rankData 5120 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 5376 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile21 : rankRowsOK rankData 5376 256 = true := by
  iterate 16 (apply rankBlockStep rankData _ 5632 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
private theorem rankData_ok : rankRowsOK rankData 0 5632 = true :=
  (rankRows_join rankData 0 256 5376 tile0 (rankRows_join rankData 256 256 5120 tile1 (rankRows_join rankData 512 256 4864 tile2 (rankRows_join rankData 768 256 4608 tile3 (rankRows_join rankData 1024 256 4352 tile4 (rankRows_join rankData 1280 256 4096 tile5 (rankRows_join rankData 1536 256 3840 tile6 (rankRows_join rankData 1792 256 3584 tile7 (rankRows_join rankData 2048 256 3328 tile8 (rankRows_join rankData 2304 256 3072 tile9 (rankRows_join rankData 2560 256 2816 tile10 (rankRows_join rankData 2816 256 2560 tile11 (rankRows_join rankData 3072 256 2304 tile12 (rankRows_join rankData 3328 256 2048 tile13 (rankRows_join rankData 3584 256 1792 tile14 (rankRows_join rankData 3840 256 1536 tile15 (rankRows_join rankData 4096 256 1280 tile16 (rankRows_join rankData 4352 256 1024 tile17 (rankRows_join rankData 4608 256 768 tile18 (rankRows_join rankData 4864 256 512 tile19 (rankRows_join rankData 5120 256 256 tile20 (rankRows_join rankData 5376 256 0 tile21 (by rfl)))))))))))))))))))))))

private theorem unifiedRank_sound (x : ℕ) (h : x ≤ 360448) : packedRank rankData x = Nat.count Nat.Prime x :=
  packed_correct _ _ (by decide +kernel) rankData_ok x (by omega)

private def tabRank (z : ℕ) := packedRank rankData z
private theorem tabRank_sound {z : ℕ} (hz : z < 53248) : tabRank z = Nat.count Nat.Prime z :=
  unifiedRank_sound z (by omega)

private def pairedTerms (rank : ℕ → ℕ) (x start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pairedTerms rank x start k +
    if smallPrimeFlag (start+k) then rank (x/(start+k)+1) - rank (start+k) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem pairedTerms_sum (rank : ℕ → ℕ) (x start k : ℕ) :
    pairedTerms rank x start k = ∑ p ∈ Finset.Ico start (start+k),
      if p.Prime then rank (x/p+1)-rank p else 0 := by
  induction k with
  | zero => simp [pairedTerms]
  | succ k ih =>
    rw [show start+(k+1) = (start+k)+1 by omega, Finset.sum_Ico_succ_top (by omega : start ≤ start+k)]
    simp only [pairedTerms, ih, smallFlag_iff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem pairedTerms_add (rank : ℕ → ℕ) (x start a b : ℕ) :
    pairedTerms rank x start (a+b) = pairedTerms rank x start a + pairedTerms rank x (start+a) b := by
  induction b with
  | zero => simp [pairedTerms]
  | succ b ih =>
    change pairedTerms rank x start (a+b) + _ = pairedTerms rank x start a + (pairedTerms rank x (start+a) b + _)
    rw [ih, Nat.add_assoc, Nat.add_assoc start a b]
    rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem pairedTerms_join {rank : ℕ → ℕ} {x start a b left right result : ℕ}
    (f : pairedTerms rank x start a = left) (g : pairedTerms rank x (start+a) b = right)
    (total : left+right = result) : pairedTerms rank x start (a+b) = result := by
  rw [pairedTerms_add,f,g,total]

private def pairChunksOK (rank : ℕ → ℕ) (x : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | start, (width,delta)::rest => (pairedTerms rank x start width == delta) &&
      pairChunksOK rank x (start+width) rest

private theorem pairChunks_cons {rank : ℕ → ℕ} {x start width delta : ℕ} {rest : List (ℕ × ℕ)}
    (term : pairedTerms rank x start width = delta) (tail : pairChunksOK rank x (start+width) rest = true) :
    pairChunksOK rank x start ((width,delta)::rest) = true := by simp [pairChunksOK,term,tail]

private theorem pairChunks_sound (rank : ℕ → ℕ) (x start : ℕ) (rows : List (ℕ × ℕ))
    (ok : pairChunksOK rank x start rows = true) :
    pairedTerms rank x start (rows.map Prod.fst).sum = (rows.map Prod.snd).sum := by
  induction rows generalizing start with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨width,delta⟩ := row
    simp only [pairChunksOK, Bool.and_eq_true, beq_iff_eq] at ok
    simp only [List.map_cons, List.sum_cons, pairedTerms_add, ok.1, ih (start+width) ok.2]

private theorem pairChunks_value {rank : ℕ → ℕ} {x start width delta : ℕ} (rows : List (ℕ × ℕ))
    (ok : pairChunksOK rank x start rows = true) (size : (rows.map Prod.fst).sum = width)
    (total : (rows.map Prod.snd).sum = delta) : pairedTerms rank x start width = delta := by
  have h := pairChunks_sound rank x start rows ok
  rwa [size,total] at h

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem pairTransfer (rank : ℕ → ℕ)
    (reads : ∀ z < 53248, rank z = Nat.count Nat.Prime z)
    (computed : (∑ p ∈ Finset.Ico 231 (231+3270), if p.Prime then rank (12251548/p+1)-rank p else 0) = 453355) :
    (∑ p ∈ primeInterval 231 (Nat.sqrt 12251548),
      (Nat.count Nat.Prime (12251548/p+1)-Nat.count Nat.Prime p)) = 453355 := by
  have sqrtEq : Nat.sqrt 12251548 = 3500 := by decide +kernel
  rw [sqrtEq]
  have transferred : (∑ p ∈ primeInterval 231 3500, (rank (12251548/p+1)-rank p)) =
      ∑ p ∈ primeInterval 231 3500, (Nat.count Nat.Prime (12251548/p+1)-Nat.count Nat.Prime p) := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have ub : 12251548/p ≤ 12251548/231 := Nat.div_le_div_left lo (by decide : 0 < 231)
    rw [reads p (by omega),reads _ (by omega)]
  rw [← transferred, primeInterval, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_filter]
  rw [show 231+3270 = 3500+1 by decide] at computed
  exact computed

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem count_from_meissel_values {c x sv small correction answer : ℕ}
    (pos : 0 < c) (within : c ≤ x) (room : x < (c+1)^3)
    (rough : roughCount c x = sv) (cut : Nat.count Nat.Prime (c+1) = small)
    (pairs : (∑ p ∈ primeInterval (c+1) x.sqrt,
      (Nat.count Nat.Prime (x/p+1)-Nat.count Nat.Prime p)) = correction)
    (total : answer+1+correction = sv+small) : Nat.count Nat.Prime (x+1) = answer := by
  have law := meissel_rank pos within room
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem first_count_transfer
    (rough : roughCount 230 12251548 = 1256748)
    (pairs : (∑ p ∈ primeInterval (230+1) (Nat.sqrt 12251548),
      (Nat.count Nat.Prime (12251548/p+1)-Nat.count Nat.Prime p)) = 453355) :
    Nat.count Nat.Prime (12251548+1) = 803442 := by
  have cut : Nat.count Nat.Prime (230+1) = 50 := by decide +kernel
  exact @count_from_meissel_values 230 12251548 1256748 50 453355 803442
    (by decide) (by decide) (by decide) rough cut pairs (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_0 : pairedTerms tabRank 12251548 231 128 = 92281 := by
  let rows : List (ℕ × ℕ) := [(8,5320),(8,10348),(8,4966),(8,4860),(8,9423),(8,9180),(8,8941),(8,4311),(8,0),(8,4134),(8,12146),(8,0),(8,3859),(8,3791),(8,7365),(8,3637)]
  have ok : pairChunksOK tabRank 12251548 (231+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 12251548 (231+0) 128 = 92281 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=128) (left:=0) (right:=92281) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_1 : pairedTerms tabRank 12251548 231 256 = 157501 := by
  let rows : List (ℕ × ℕ) := [(8,3574),(8,6953),(8,3393),(8,6669),(8,3251),(8,3219),(8,3163),(8,6180),(8,0),(8,6008),(8,5893),(8,2902),(8,5681),(8,5610),(8,0),(8,2724)]
  have ok : pairChunksOK tabRank 12251548 (231+128) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 12251548 (231+128) 128 = 65220 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=128) (b:=128) (left:=92281) (right:=65220) check12251548_0 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_2 : pairedTerms tabRank 12251548 231 552 = 253033 := by
  let rows : List (ℕ × ℕ) := [(64,23030),(64,24776),(64,22430),(8,1933),(8,1911),(8,1885),(8,1860),(8,0),(8,1838),(8,3620),(8,1789),(8,1780),(8,3507),(8,1740),(8,3433),(8,0)]
  have ok : pairChunksOK tabRank 12251548 (231+256) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 12251548 (231+256) 296 = 95532 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=256) (b:=296) (left:=157501) (right:=95532) check12251548_1 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_3 : pairedTerms tabRank 12251548 231 680 = 281090 := by
  let rows : List (ℕ × ℕ) := [(8,1678),(8,1657),(8,0),(8,3254),(8,1605),(8,4780),(8,0),(8,1565),(8,1537),(8,3057),(8,1520),(8,1500),(8,2978),(8,1480),(8,0),(8,1446)]
  have ok : pairChunksOK tabRank 12251548 (231+552) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 12251548 (231+552) 128 = 28057 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=552) (b:=128) (left:=253033) (right:=28057) check12251548_2 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_4 : pairedTerms tabRank 12251548 231 808 = 306467 := by
  let rows : List (ℕ × ℕ) := [(8,1438),(8,1427),(8,1413),(8,2790),(8,1380),(8,1371),(8,0),(8,2695),(8,1333),(8,1322),(8,2611),(8,0),(8,2561),(8,2537),(8,0),(8,2499)]
  have ok : pairChunksOK tabRank 12251548 (231+680) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 12251548 (231+680) 128 = 25377 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=680) (b:=128) (left:=281090) (right:=25377) check12251548_3 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_5 : pairedTerms tabRank 12251548 231 1664 = 404649 := by
  let rows : List (ℕ × ℕ) := [(8,1239),(8,2450),(8,1213),(64,11713),(64,7680),(64,9311),(64,9670),(64,6368),(64,5943),(64,8892),(64,6816),(64,7845),(64,4681),(64,5087),(64,4207),(64,5067)]
  have ok : pairChunksOK tabRank 12251548 (231+808) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 12251548 (231+808) 856 = 98182 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=808) (b:=856) (left:=306467) (right:=98182) check12251548_4 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_6 : pairedTerms tabRank 12251548 231 2688 = 448352 := by
  let rows : List (ℕ × ℕ) := [(64,3739),(64,4488),(64,3770),(64,4418),(64,2472),(64,3078),(64,3245),(64,3360),(64,2493),(64,1442),(64,2161),(64,1731),(64,2710),(64,1630),(64,1659),(64,1307)]
  have ok : pairChunksOK tabRank 12251548 (231+1664) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 12251548 (231+1664) 1024 = 43703 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1664) (b:=1024) (left:=404649) (right:=43703) check12251548_5 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch51 : pairedTerms tabRank 12251548 231 3270 = 453355 := by
  let rows : List (ℕ × ℕ) := [(64,1013),(64,893),(64,774),(64,562),(64,623),(64,430),(64,447),(64,171),(64,89),(6,1)]
  have ok : pairChunksOK tabRank 12251548 (231+2688) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 12251548 (231+2688) 582 = 5003 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=2688) (b:=582) (left:=448352) (right:=5003) check12251548_6 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partner_sum_witness : ∃ rank : ℕ → ℕ,
    (∀ z < 53248, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 231 (231+3270), if p.Prime then rank (12251548/p+1)-rank p else 0) = 453355 := by
  refine ⟨tabRank, fun _ h => tabRank_sound h, ?_⟩
  exact (pairedTerms_sum tabRank 12251548 231 3270).symm.trans batch51

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem first_partner_rank (rough : roughCount 230 12251548 = 1256748) :
    Nat.count Nat.Prime 12251549 = 803442 := by
  obtain ⟨rank,reads,sum⟩ := partner_sum_witness
  exact first_count_transfer rough (pairTransfer rank reads sum)


set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem first_partner_endpoint : Nat.count Nat.Prime 12251549 = 803442 := first_partner_rank first_survivor_certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed4 : aboveWheel cut4 32431180 = 7412841 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed5 : aboveWheel cut5 32431180 = 6738947 :=
  addPrime (p:=11) (q:=2948289) (prior:=7412841) (below:=673894) cut4 (by decide) (by decide) secondFixed4 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed6 : aboveWheel cut6 32431180 = 6220567 :=
  addPrime (p:=13) (q:=2494706) (prior:=6738947) (below:=518380) cut5 (by decide) (by decide) secondFixed5 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed7 : aboveWheel cut7 32431180 = 5854649 :=
  addPrime (p:=17) (q:=1907716) (prior:=6220567) (below:=365918) cut6 (by decide) (by decide) secondFixed6 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed8 : aboveWheel cut8 32431180 = 5546512 :=
  addPrime (p:=19) (q:=1706904) (prior:=5854649) (below:=308137) cut7 (by decide) (by decide) secondFixed7 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed9 : aboveWheel cut9 32431180 = 5305357 :=
  addPrime (p:=23) (q:=1410051) (prior:=5546512) (below:=241155) cut8 (by decide) (by decide) secondFixed8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed10 : aboveWheel cut10 32431180 = 5122417 :=
  addPrime (p:=29) (q:=1118316) (prior:=5305357) (below:=182940) cut9 (by decide) (by decide) secondFixed9 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed11 : aboveWheel cut11 32431180 = 4957186 :=
  addPrime (p:=31) (q:=1046167) (prior:=5122417) (below:=165231) cut10 (by decide) (by decide) secondFixed10 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed12 : aboveWheel cut12 32431180 = 4823216 :=
  addPrime (p:=37) (q:=876518) (prior:=4957186) (below:=133970) cut11 (by decide) (by decide) secondFixed11 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed13 : aboveWheel cut13 32431180 = 4705585 :=
  addPrime (p:=41) (q:=791004) (prior:=4823216) (below:=117631) cut12 (by decide) (by decide) secondFixed12 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed14 : aboveWheel cut14 32431180 = 4596139 :=
  addPrime (p:=43) (q:=754213) (prior:=4705585) (below:=109446) cut13 (by decide) (by decide) secondFixed13 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed15 : aboveWheel cut15 32431180 = 4498315 :=
  addPrime (p:=47) (q:=690025) (prior:=4596139) (below:=97824) cut14 (by decide) (by decide) secondFixed14 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed16 : aboveWheel cut16 32431180 = 4413367 :=
  addPrime (p:=53) (q:=611909) (prior:=4498315) (below:=84948) cut15 (by decide) (by decide) secondFixed15 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed17 : aboveWheel cut17 32431180 = 4338459 :=
  addPrime (p:=59) (q:=549681) (prior:=4413367) (below:=74908) cut16 (by decide) (by decide) secondFixed16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed18 : aboveWheel cut18 32431180 = 4267197 :=
  addPrime (p:=61) (q:=531658) (prior:=4338459) (below:=71262) cut17 (by decide) (by decide) secondFixed17 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed19 : aboveWheel cut19 32431180 = 4203345 :=
  addPrime (p:=67) (q:=484047) (prior:=4267197) (below:=63852) cut18 (by decide) (by decide) secondFixed18 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed20 : aboveWheel cut20 32431180 = 4143959 :=
  addPrime (p:=71) (q:=456777) (prior:=4203345) (below:=59386) cut19 (by decide) (by decide) secondFixed19 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed21 : aboveWheel cut21 32431180 = 4087008 :=
  addPrime (p:=73) (q:=444262) (prior:=4143959) (below:=56951) cut20 (by decide) (by decide) secondFixed20 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed22 : aboveWheel cut22 32431180 = 4035112 :=
  addPrime (p:=79) (q:=410521) (prior:=4087008) (below:=51896) cut21 (by decide) (by decide) secondFixed21 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed23 : aboveWheel cut23 32431180 = 3986363 :=
  addPrime (p:=83) (q:=390737) (prior:=4035112) (below:=48749) cut22 (by decide) (by decide) secondFixed22 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed24 : aboveWheel cut24 32431180 = 3941484 :=
  addPrime (p:=89) (q:=364395) (prior:=3986363) (below:=44879) cut23 (by decide) (by decide) secondFixed23 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed25 : aboveWheel cut25 32431180 = 3900829 :=
  addPrime (p:=97) (q:=334342) (prior:=3941484) (below:=40655) cut24 (by decide) (by decide) secondFixed24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed26 : aboveWheel cut26 32431180 = 3862241 :=
  addPrime (p:=101) (q:=321100) (prior:=3900829) (below:=38588) cut25 (by decide) (by decide) secondFixed25 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed27 : aboveWheel cut27 32431180 = 3824826 :=
  addPrime (p:=103) (q:=314865) (prior:=3862241) (below:=37415) cut26 (by decide) (by decide) secondFixed26 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed28 : aboveWheel cut28 32431180 = 3789236 :=
  addPrime (p:=107) (q:=303095) (prior:=3824826) (below:=35590) cut27 (by decide) (by decide) secondFixed27 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed29 : aboveWheel cut29 32431180 = 3754684 :=
  addPrime (p:=109) (q:=297533) (prior:=3789236) (below:=34552) cut28 (by decide) (by decide) secondFixed28 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed30 : aboveWheel cut30 32431180 = 3721716 :=
  addPrime (p:=113) (q:=287001) (prior:=3754684) (below:=32968) cut29 (by decide) (by decide) secondFixed29 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed31 : aboveWheel cut31 32431180 = 3692743 :=
  addPrime (p:=127) (q:=255363) (prior:=3721716) (below:=28973) cut30 (by decide) (by decide) secondFixed30 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed32 : aboveWheel cut32 32431180 = 3664935 :=
  addPrime (p:=131) (q:=247566) (prior:=3692743) (below:=27808) cut31 (by decide) (by decide) secondFixed31 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed33 : aboveWheel cut33 32431180 = 3638613 :=
  addPrime (p:=137) (q:=236723) (prior:=3664935) (below:=26322) cut32 (by decide) (by decide) secondFixed32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed34 : aboveWheel cut34 32431180 = 3612906 :=
  addPrime (p:=139) (q:=233317) (prior:=3638613) (below:=25707) cut33 (by decide) (by decide) secondFixed33 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed35 : aboveWheel cut35 32431180 = 3589176 :=
  addPrime (p:=149) (q:=217658) (prior:=3612906) (below:=23730) cut34 (by decide) (by decide) secondFixed34 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed36 : aboveWheel cut36 32431180 = 3565955 :=
  addPrime (p:=151) (q:=214776) (prior:=3589176) (below:=23221) cut35 (by decide) (by decide) secondFixed35 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed37 : aboveWheel cut37 32431180 = 3543830 :=
  addPrime (p:=157) (q:=206568) (prior:=3565955) (below:=22125) cut36 (by decide) (by decide) secondFixed36 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed38 : aboveWheel cut38 32431180 = 3522697 :=
  addPrime (p:=163) (q:=198964) (prior:=3543830) (below:=21133) cut37 (by decide) (by decide) secondFixed37 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed39 : aboveWheel cut39 32431180 = 3502238 :=
  addPrime (p:=167) (q:=194198) (prior:=3522697) (below:=20459) cut38 (by decide) (by decide) secondFixed38 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed40 : aboveWheel cut40 32431180 = 3482652 :=
  addPrime (p:=173) (q:=187463) (prior:=3502238) (below:=19586) cut39 (by decide) (by decide) secondFixed39 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed41 : aboveWheel cut41 32431180 = 3463889 :=
  addPrime (p:=179) (q:=181179) (prior:=3482652) (below:=18763) cut40 (by decide) (by decide) secondFixed40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed42 : aboveWheel cut42 32431180 = 3445461 :=
  addPrime (p:=181) (q:=179177) (prior:=3463889) (below:=18428) cut41 (by decide) (by decide) secondFixed41 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed43 : aboveWheel cut43 32431180 = 3428141 :=
  addPrime (p:=191) (q:=169796) (prior:=3445461) (below:=17320) cut42 (by decide) (by decide) secondFixed42 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed44 : aboveWheel cut44 32431180 = 3411107 :=
  addPrime (p:=193) (q:=168037) (prior:=3428141) (below:=17034) cut43 (by decide) (by decide) secondFixed43 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed45 : aboveWheel cut45 32431180 = 3394519 :=
  addPrime (p:=197) (q:=164625) (prior:=3411107) (below:=16588) cut44 (by decide) (by decide) secondFixed44 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed46 : aboveWheel cut46 32431180 = 3378201 :=
  addPrime (p:=199) (q:=162970) (prior:=3394519) (below:=16318) cut45 (by decide) (by decide) secondFixed45 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed47 : aboveWheel cut47 32431180 = 3362906 :=
  addPrime (p:=211) (q:=153702) (prior:=3378201) (below:=15295) cut46 (by decide) (by decide) secondFixed46 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed48 : aboveWheel cut48 32431180 = 3348536 :=
  addPrime (p:=223) (q:=145431) (prior:=3362906) (below:=14370) cut47 (by decide) (by decide) secondFixed47 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed49 : aboveWheel cut49 32431180 = 3334476 :=
  addPrime (p:=227) (q:=142868) (prior:=3348536) (below:=14060) cut48 (by decide) (by decide) secondFixed48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed50 : aboveWheel cut50 32431180 = 3320607 :=
  addPrime (p:=229) (q:=141620) (prior:=3334476) (below:=13869) cut49 (by decide) (by decide) secondFixed49 (by decide +kernel) (by decide)
private def cut51 := 233 :: cut50
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed51 : aboveWheel cut51 32431180 = 3307042 :=
  addPrime (p:=233) (q:=139189) (prior:=3320607) (below:=13565) cut50 (by decide) (by decide) secondFixed50 (by decide +kernel) (by decide)
private def cut52 := 239 :: cut51
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed52 : aboveWheel cut52 32431180 = 3293875 :=
  addPrime (p:=239) (q:=135695) (prior:=3307042) (below:=13167) cut51 (by decide) (by decide) secondFixed51 (by decide +kernel) (by decide)
private def cut53 := 241 :: cut52
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed53 : aboveWheel cut53 32431180 = 3280877 :=
  addPrime (p:=241) (q:=134569) (prior:=3293875) (below:=12998) cut52 (by decide) (by decide) secondFixed52 (by decide +kernel) (by decide)
private def cut54 := 251 :: cut53
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed54 : aboveWheel cut54 32431180 = 3268432 :=
  addPrime (p:=251) (q:=129207) (prior:=3280877) (below:=12445) cut53 (by decide) (by decide) secondFixed53 (by decide +kernel) (by decide)
private def cut55 := 257 :: cut54
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed55 : aboveWheel cut55 32431180 = 3256314 :=
  addPrime (p:=257) (q:=126191) (prior:=3268432) (below:=12118) cut54 (by decide) (by decide) secondFixed54 (by decide +kernel) (by decide)
private def cut56 := 263 :: cut55
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed56 : aboveWheel cut56 32431180 = 3244513 :=
  addPrime (p:=263) (q:=123312) (prior:=3256314) (below:=11801) cut55 (by decide) (by decide) secondFixed55 (by decide +kernel) (by decide)
private def cut57 := 269 :: cut56
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed57 : aboveWheel cut57 32431180 = 3233014 :=
  addPrime (p:=269) (q:=120562) (prior:=3244513) (below:=11499) cut56 (by decide) (by decide) secondFixed56 (by decide +kernel) (by decide)
private def cut58 := 271 :: cut57
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed58 : aboveWheel cut58 32431180 = 3221627 :=
  addPrime (p:=271) (q:=119672) (prior:=3233014) (below:=11387) cut57 (by decide) (by decide) secondFixed57 (by decide +kernel) (by decide)
private def cut59 := 277 :: cut58
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed59 : aboveWheel cut59 32431180 = 3210501 :=
  addPrime (p:=277) (q:=117080) (prior:=3221627) (below:=11126) cut58 (by decide) (by decide) secondFixed58 (by decide +kernel) (by decide)
private def cut60 := 281 :: cut59
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed60 : aboveWheel cut60 32431180 = 3199554 :=
  addPrime (p:=281) (q:=115413) (prior:=3210501) (below:=10947) cut59 (by decide) (by decide) secondFixed59 (by decide +kernel) (by decide)
private def cut61 := 283 :: cut60
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed61 : aboveWheel cut61 32431180 = 3188703 :=
  addPrime (p:=283) (q:=114597) (prior:=3199554) (below:=10851) cut60 (by decide) (by decide) secondFixed60 (by decide +kernel) (by decide)
private def cut62 := 293 :: cut61
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed62 : aboveWheel cut62 32431180 = 3178211 :=
  addPrime (p:=293) (q:=110686) (prior:=3188703) (below:=10492) cut61 (by decide) (by decide) secondFixed61 (by decide +kernel) (by decide)
private def cut63 := 307 :: cut62
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed63 : aboveWheel cut63 32431180 = 3168178 :=
  addPrime (p:=307) (q:=105639) (prior:=3178211) (below:=10033) cut62 (by decide) (by decide) secondFixed62 (by decide +kernel) (by decide)
private def cut64 := 311 :: cut63
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed64 : aboveWheel cut64 32431180 = 3158275 :=
  addPrime (p:=311) (q:=104280) (prior:=3168178) (below:=9903) cut63 (by decide) (by decide) secondFixed63 (by decide +kernel) (by decide)
private def cut65 := 313 :: cut64
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed65 : aboveWheel cut65 32431180 = 3148433 :=
  addPrime (p:=313) (q:=103613) (prior:=3158275) (below:=9842) cut64 (by decide) (by decide) secondFixed64 (by decide +kernel) (by decide)
private def cut66 := 317 :: cut65
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondFixed66 : aboveWheel cut66 32431180 = 3138697 :=
  addPrime (p:=317) (q:=102306) (prior:=3148433) (below:=9736) cut65 (by decide) (by decide) secondFixed65 (by decide +kernel) (by decide)
private def advanceCut (start : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => if (start+j+1).Prime then (start+j+1) :: advanceCut start j else advanceCut start j

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem ordered_extend (start j : ℕ) :
    orderedPrimes (start+j) = advanceCut start j ++ orderedPrimes start := by
  induction j with
  | zero => simp [advanceCut]
  | succ j ih =>
    rw [show start+(j+1) = (start+j)+1 by omega, orderedPrimes, advanceCut]
    split <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondCut_exact : orderedPrimes 318 = cut66++wheelBasis := by
  have e := ordered_extend 230 88
  have small : advanceCut 230 88 = [317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233] := by decide +kernel
  rw [small, firstCut_exact] at e
  exact e
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem second_survivor_certificate : roughCount 318 32431180 = 3138697 := by
  have valid := ordered_valid 318
  have pr := fun p h => ((in_ordered 318 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 32431180
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 32431180)] at count
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, secondCut_exact, ←aboveWheel_eq]
  exact secondFixed66
private def wideRank (z : ℕ) := packedRank rankData z
private theorem wideRank_sound {z : ℕ} (hz : z < 102400) : wideRank z = Nat.count Nat.Prime z :=
  unifiedRank_sound z (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_0 : pairedTerms wideRank 32431180 319 128 = 162704 := by
  let rows : List (ℕ × ℕ) := [(8,0),(8,9351),(8,9204),(8,17863),(8,8807),(8,8675),(8,16867),(8,8252),(8,16237),(8,7913),(8,7837),(8,7691),(8,15014),(8,0),(8,14637),(8,14356)]
  have ok : pairChunksOK wideRank 32431180 (319+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 32431180 (319+0) 128 = 162704 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=128) (left:=0) (right:=162704) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_1 : pairedTerms wideRank 32431180 319 256 = 282996 := by
  let rows : List (ℕ × ℕ) := [(8,7064),(8,13823),(8,13654),(8,0),(8,6651),(8,13050),(8,6398),(8,12648),(8,0),(8,12294),(8,0),(8,5953),(8,5895),(8,5796),(8,5734),(8,11332)]
  have ok : pairChunksOK wideRank 32431180 (319+128) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 32431180 (319+128) 128 = 120292 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=128) (b:=128) (left:=162704) (right:=120292) check32431180_0 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_2 : pairedTerms wideRank 32431180 319 384 = 390433 := by
  let rows : List (ℕ × ℕ) := [(8,5596),(8,5508),(8,5458),(8,10793),(8,10626),(8,10497),(8,0),(8,5142),(8,10134),(8,10012),(8,9864),(8,0),(8,9654),(8,4770),(8,4724),(8,4659)]
  have ok : pairChunksOK wideRank 32431180 (319+256) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 32431180 (319+256) 128 = 107437 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=256) (b:=128) (left:=282996) (right:=107437) check32431180_1 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_3 : pairedTerms wideRank 32431180 319 512 = 471411 := by
  let rows : List (ℕ × ℕ) := [(8,4612),(8,0),(8,4554),(8,8981),(8,4436),(8,4416),(8,8724),(8,4321),(8,8522),(8,0),(8,4176),(8,4122),(8,0),(8,8134),(8,4014),(8,11966)]
  have ok : pairChunksOK wideRank 32431180 (319+384) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 32431180 (319+384) 128 = 80978 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=384) (b:=128) (left:=390433) (right:=80978) check32431180_2 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_4 : pairedTerms wideRank 32431180 319 1024 = 694523 := by
  let rows : List (ℕ × ℕ) := [(32,15500),(32,18822),(32,10884),(32,17603),(32,13605),(32,19706),(32,15921),(32,9339),(32,21133),(32,5899),(32,14249),(32,11080),(32,13507),(32,7880),(32,20468),(32,7516)]
  have ok : pairChunksOK wideRank 32431180 (319+512) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 32431180 (319+512) 512 = 223112 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=512) (b:=512) (left:=471411) (right:=223112) check32431180_3 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_5 : pairedTerms wideRank 32431180 319 1664 = 857495 := by
  let rows : List (ℕ × ℕ) := [(32,7261),(32,4757),(32,11594),(32,11372),(32,15488),(32,6458),(32,8434),(32,10340),(32,14127),(32,3944),(32,7746),(32,9458),(64,16492),(64,8807),(64,16939),(64,9755)]
  have ok : pairChunksOK wideRank 32431180 (319+1024) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 32431180 (319+1024) 640 = 162972 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1024) (b:=640) (left:=694523) (right:=162972) check32431180_4 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_6 : pairedTerms wideRank 32431180 319 2688 = 1016742 := by
  let rows : List (ℕ × ℕ) := [(64,15725),(64,12063),(64,13073),(64,8337),(64,13412),(64,10355),(64,12480),(64,8438),(64,9232),(64,6661),(64,8581),(64,12446),(64,7957),(64,6753),(64,7446),(64,6288)]
  have ok : pairChunksOK wideRank 32431180 (319+1664) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 32431180 (319+1664) 1024 = 159247 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1664) (b:=1024) (left:=857495) (right:=159247) check32431180_5 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_7 : pairedTerms wideRank 32431180 319 3712 = 1098929 := by
  let rows : List (ℕ × ℕ) := [(64,6933),(64,5030),(64,5647),(64,6995),(64,5221),(64,6486),(64,3476),(64,6001),(64,6376),(64,5486),(64,4665),(64,3900),(64,3743),(64,3601),(64,4437),(64,4190)]
  have ok : pairChunksOK wideRank 32431180 (319+2688) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 32431180 (319+2688) 1024 = 82187 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=2688) (b:=1024) (left:=1016742) (right:=82187) check32431180_6 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_8 : pairedTerms wideRank 32431180 319 4736 = 1134454 := by
  let rows : List (ℕ × ℕ) := [(64,3112),(64,3395),(64,2430),(64,3848),(64,2158),(64,2058),(64,2292),(64,2472),(64,2327),(64,2163),(64,2009),(64,1389),(64,1314),(64,1206),(64,1842),(64,1510)]
  have ok : pairChunksOK wideRank 32431180 (319+3712) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 32431180 (319+3712) 1024 = 35525 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=3712) (b:=1024) (left:=1098929) (right:=35525) check32431180_7 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair5376 : pairedTerms wideRank 32431180 319 5376 = 1140008 := by
  let rows : List (ℕ × ℕ) := [(64,1199),(64,787),(64,804),(64,696),(64,346),(64,705),(64,455),(64,333),(64,126),(64,103)]
  have ok : pairChunksOK wideRank 32431180 (319+4736) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 32431180 (319+4736) 640 = 5554 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=4736) (b:=640) (left:=1134454) (right:=5554) check32431180_8 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem second_witness_sum : ∃ rank : ℕ → ℕ, (∀ z < 102400, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 319 (319+5376), if p.Prime then rank (32431180/p+1)-rank p else 0) = 1140008 := by
  exact ⟨wideRank, fun _ h => wideRank_sound h, (pairedTerms_sum wideRank 32431180 319 5376).symm.trans secondPair5376⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rank_interval_transfer {x lo length cap correction : ℕ} (rank : ℕ → ℕ)
    (hl : 0 < lo) (hroot : x.sqrt+1 = lo+length) (hi : x.sqrt < cap)
    (hdiv : x/lo+1 < cap) (reads : ∀ z < cap, rank z = Nat.count Nat.Prime z)
    (total : (∑ p ∈ Finset.Ico lo (lo+length), if p.Prime then rank (x/p+1)-rank p else 0) = correction) :
    (∑ p ∈ primeInterval lo x.sqrt, (Nat.count Nat.Prime (x/p+1)-Nat.count Nat.Prime p)) = correction := by
  have eqs : (∑ p ∈ primeInterval lo x.sqrt, (rank (x/p+1)-rank p)) =
      ∑ p ∈ primeInterval lo x.sqrt, (Nat.count Nat.Prime (x/p+1)-Nat.count Nat.Prime p) := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨left,right⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have ub : x/p ≤ x/lo := Nat.div_le_div_left left hl
    rw [reads p (by omega), reads _ (by omega)]
  rw [←eqs, primeInterval, ←Finset.Ico_add_one_right_eq_Icc, Finset.sum_filter, hroot]
  exact total

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem second_partner_endpoint : Nat.count Nat.Prime 32431181 = 1998754 := by
  obtain ⟨rank,reads,total⟩ := second_witness_sum
  have p := @rank_interval_transfer 32431180 319 5376 102400 1140008 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  have h0 : Nat.count Nat.Prime 231 = 50 := by decide +kernel
  have h1 : Nat.count (fun k => (231+k).Prime) 44 = 8 := by decide +kernel
  have h2 : Nat.count (fun k => (275+k).Prime) 44 = 8 := by decide +kernel
  have cut : Nat.count Nat.Prime 319 = 66 := by
    rw [show (319:ℕ) = 275+44 by decide, Nat.count_add, h2,
      show (275:ℕ) = 231+44 by decide, Nat.count_add, h1, h0]
  exact @count_from_meissel_values 318 32431180 3138697 66 1140008 1998754
    (by decide) (by decide) (by decide) second_survivor_certificate cut p (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed4 : aboveWheel cut4 2764890 = 631975 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed5 : aboveWheel cut5 2764890 = 574522 :=
  addPrime (p:=11) (q:=251353) (prior:=631975) (below:=57453) cut4 (by decide) (by decide) lowerInputFixed4 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed6 : aboveWheel cut6 2764890 = 530328 :=
  addPrime (p:=13) (q:=212683) (prior:=574522) (below:=44194) cut5 (by decide) (by decide) lowerInputFixed5 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed7 : aboveWheel cut7 2764890 = 499133 :=
  addPrime (p:=17) (q:=162640) (prior:=530328) (below:=31195) cut6 (by decide) (by decide) lowerInputFixed6 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed8 : aboveWheel cut8 2764890 = 472864 :=
  addPrime (p:=19) (q:=145520) (prior:=499133) (below:=26269) cut7 (by decide) (by decide) lowerInputFixed7 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed9 : aboveWheel cut9 2764890 = 452307 :=
  addPrime (p:=23) (q:=120212) (prior:=472864) (below:=20557) cut8 (by decide) (by decide) lowerInputFixed8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed10 : aboveWheel cut10 2764890 = 436706 :=
  addPrime (p:=29) (q:=95341) (prior:=452307) (below:=15601) cut9 (by decide) (by decide) lowerInputFixed9 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed11 : aboveWheel cut11 2764890 = 422609 :=
  addPrime (p:=31) (q:=89190) (prior:=436706) (below:=14097) cut10 (by decide) (by decide) lowerInputFixed10 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed12 : aboveWheel cut12 2764890 = 411171 :=
  addPrime (p:=37) (q:=74726) (prior:=422609) (below:=11438) cut11 (by decide) (by decide) lowerInputFixed11 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed13 : aboveWheel cut13 2764890 = 401123 :=
  addPrime (p:=41) (q:=67436) (prior:=411171) (below:=10048) cut12 (by decide) (by decide) lowerInputFixed12 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed14 : aboveWheel cut14 2764890 = 391778 :=
  addPrime (p:=43) (q:=64299) (prior:=401123) (below:=9345) cut13 (by decide) (by decide) lowerInputFixed13 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed15 : aboveWheel cut15 2764890 = 383436 :=
  addPrime (p:=47) (q:=58827) (prior:=391778) (below:=8342) cut14 (by decide) (by decide) lowerInputFixed14 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed16 : aboveWheel cut16 2764890 = 376217 :=
  addPrime (p:=53) (q:=52167) (prior:=383436) (below:=7219) cut15 (by decide) (by decide) lowerInputFixed15 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed17 : aboveWheel cut17 2764890 = 369880 :=
  addPrime (p:=59) (q:=46862) (prior:=376217) (below:=6337) cut16 (by decide) (by decide) lowerInputFixed16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed18 : aboveWheel cut18 2764890 = 363868 :=
  addPrime (p:=61) (q:=45326) (prior:=369880) (below:=6012) cut17 (by decide) (by decide) lowerInputFixed17 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed19 : aboveWheel cut19 2764890 = 358513 :=
  addPrime (p:=67) (q:=41267) (prior:=363868) (below:=5355) cut18 (by decide) (by decide) lowerInputFixed18 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed20 : aboveWheel cut20 2764890 = 353551 :=
  addPrime (p:=71) (q:=38942) (prior:=358513) (below:=4962) cut19 (by decide) (by decide) lowerInputFixed19 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed21 : aboveWheel cut21 2764890 = 348806 :=
  addPrime (p:=73) (q:=37875) (prior:=353551) (below:=4745) cut20 (by decide) (by decide) lowerInputFixed20 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed22 : aboveWheel cut22 2764890 = 344500 :=
  addPrime (p:=79) (q:=34998) (prior:=348806) (below:=4306) cut21 (by decide) (by decide) lowerInputFixed21 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed23 : aboveWheel cut23 2764890 = 340469 :=
  addPrime (p:=83) (q:=33311) (prior:=344500) (below:=4031) cut22 (by decide) (by decide) lowerInputFixed22 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed24 : aboveWheel cut24 2764890 = 336769 :=
  addPrime (p:=89) (q:=31066) (prior:=340469) (below:=3700) cut23 (by decide) (by decide) lowerInputFixed23 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed25 : aboveWheel cut25 2764890 = 333419 :=
  addPrime (p:=97) (q:=28504) (prior:=336769) (below:=3350) cut24 (by decide) (by decide) lowerInputFixed24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed26 : aboveWheel cut26 2764890 = 330232 :=
  addPrime (p:=101) (q:=27375) (prior:=333419) (below:=3187) cut25 (by decide) (by decide) lowerInputFixed25 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed27 : aboveWheel cut27 2764890 = 327140 :=
  addPrime (p:=103) (q:=26843) (prior:=330232) (below:=3092) cut26 (by decide) (by decide) lowerInputFixed26 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed28 : aboveWheel cut28 2764890 = 324194 :=
  addPrime (p:=107) (q:=25840) (prior:=327140) (below:=2946) cut27 (by decide) (by decide) lowerInputFixed27 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed29 : aboveWheel cut29 2764890 = 321325 :=
  addPrime (p:=109) (q:=25365) (prior:=324194) (below:=2869) cut28 (by decide) (by decide) lowerInputFixed28 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed30 : aboveWheel cut30 2764890 = 318576 :=
  addPrime (p:=113) (q:=24468) (prior:=321325) (below:=2749) cut29 (by decide) (by decide) lowerInputFixed29 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed31 : aboveWheel cut31 2764890 = 316139 :=
  addPrime (p:=127) (q:=21770) (prior:=318576) (below:=2437) cut30 (by decide) (by decide) lowerInputFixed30 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed32 : aboveWheel cut32 2764890 = 313784 :=
  addPrime (p:=131) (q:=21106) (prior:=316139) (below:=2355) cut31 (by decide) (by decide) lowerInputFixed31 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed33 : aboveWheel cut33 2764890 = 311529 :=
  addPrime (p:=137) (q:=20181) (prior:=313784) (below:=2255) cut32 (by decide) (by decide) lowerInputFixed32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputFixed34 : aboveWheel cut34 2764890 = 309310 :=
  addPrime (p:=139) (q:=19891) (prior:=311529) (below:=2219) cut33 (by decide) (by decide) lowerInputFixed33 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputSurvivors : roughCount 140 2764890 = 309310 := by
  have valid := ordered_valid 140
  have pr := fun p h => ((in_ordered 140 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 2764890
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 2764890)] at count
  have cut : orderedPrimes 140 = cut34++wheelBasis := by decide +kernel
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, cut, ←aboveWheel_eq]
  exact lowerInputFixed34

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed4 : aboveWheel cut4 5800079 = 1325733 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed5 : aboveWheel cut5 5800079 = 1205212 :=
  addPrime (p:=11) (q:=527279) (prior:=1325733) (below:=120521) cut4 (by decide) (by decide) upperInputFixed4 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed6 : aboveWheel cut6 5800079 = 1112504 :=
  addPrime (p:=13) (q:=446159) (prior:=1205212) (below:=92708) cut5 (by decide) (by decide) upperInputFixed5 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed7 : aboveWheel cut7 5800079 = 1047062 :=
  addPrime (p:=17) (q:=341181) (prior:=1112504) (below:=65442) cut6 (by decide) (by decide) upperInputFixed6 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed8 : aboveWheel cut8 5800079 = 991954 :=
  addPrime (p:=19) (q:=305267) (prior:=1047062) (below:=55108) cut7 (by decide) (by decide) upperInputFixed7 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed9 : aboveWheel cut9 5800079 = 948827 :=
  addPrime (p:=23) (q:=252177) (prior:=991954) (below:=43127) cut8 (by decide) (by decide) upperInputFixed8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed10 : aboveWheel cut10 5800079 = 916110 :=
  addPrime (p:=29) (q:=200002) (prior:=948827) (below:=32717) cut9 (by decide) (by decide) upperInputFixed9 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed11 : aboveWheel cut11 5800079 = 886556 :=
  addPrime (p:=31) (q:=187099) (prior:=916110) (below:=29554) cut10 (by decide) (by decide) upperInputFixed10 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed12 : aboveWheel cut12 5800079 = 862577 :=
  addPrime (p:=37) (q:=156758) (prior:=886556) (below:=23979) cut11 (by decide) (by decide) upperInputFixed11 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed13 : aboveWheel cut13 5800079 = 841515 :=
  addPrime (p:=41) (q:=141465) (prior:=862577) (below:=21062) cut12 (by decide) (by decide) upperInputFixed12 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed14 : aboveWheel cut14 5800079 = 821913 :=
  addPrime (p:=43) (q:=134885) (prior:=841515) (below:=19602) cut13 (by decide) (by decide) upperInputFixed13 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed15 : aboveWheel cut15 5800079 = 804390 :=
  addPrime (p:=47) (q:=123405) (prior:=821913) (below:=17523) cut14 (by decide) (by decide) upperInputFixed14 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed16 : aboveWheel cut16 5800079 = 789179 :=
  addPrime (p:=53) (q:=109435) (prior:=804390) (below:=15211) cut15 (by decide) (by decide) upperInputFixed15 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed17 : aboveWheel cut17 5800079 = 775789 :=
  addPrime (p:=59) (q:=98306) (prior:=789179) (below:=13390) cut16 (by decide) (by decide) upperInputFixed16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed18 : aboveWheel cut18 5800079 = 763081 :=
  addPrime (p:=61) (q:=95083) (prior:=775789) (below:=12708) cut17 (by decide) (by decide) upperInputFixed17 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed19 : aboveWheel cut19 5800079 = 751727 :=
  addPrime (p:=67) (q:=86568) (prior:=763081) (below:=11354) cut18 (by decide) (by decide) upperInputFixed18 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed20 : aboveWheel cut20 5800079 = 741203 :=
  addPrime (p:=71) (q:=81691) (prior:=751727) (below:=10524) cut19 (by decide) (by decide) upperInputFixed19 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed21 : aboveWheel cut21 5800079 = 731143 :=
  addPrime (p:=73) (q:=79453) (prior:=741203) (below:=10060) cut20 (by decide) (by decide) upperInputFixed20 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed22 : aboveWheel cut22 5800079 = 722004 :=
  addPrime (p:=79) (q:=73418) (prior:=731143) (below:=9139) cut21 (by decide) (by decide) upperInputFixed21 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed23 : aboveWheel cut23 5800079 = 713449 :=
  addPrime (p:=83) (q:=69880) (prior:=722004) (below:=8555) cut22 (by decide) (by decide) upperInputFixed22 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed24 : aboveWheel cut24 5800079 = 705596 :=
  addPrime (p:=89) (q:=65169) (prior:=713449) (below:=7853) cut23 (by decide) (by decide) upperInputFixed23 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed25 : aboveWheel cut25 5800079 = 698491 :=
  addPrime (p:=97) (q:=59794) (prior:=705596) (below:=7105) cut24 (by decide) (by decide) upperInputFixed24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed26 : aboveWheel cut26 5800079 = 691757 :=
  addPrime (p:=101) (q:=57426) (prior:=698491) (below:=6734) cut25 (by decide) (by decide) upperInputFixed25 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed27 : aboveWheel cut27 5800079 = 685242 :=
  addPrime (p:=103) (q:=56311) (prior:=691757) (below:=6515) cut26 (by decide) (by decide) upperInputFixed26 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed28 : aboveWheel cut28 5800079 = 679049 :=
  addPrime (p:=107) (q:=54206) (prior:=685242) (below:=6193) cut27 (by decide) (by decide) upperInputFixed27 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed29 : aboveWheel cut29 5800079 = 673036 :=
  addPrime (p:=109) (q:=53211) (prior:=679049) (below:=6013) cut28 (by decide) (by decide) upperInputFixed28 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed30 : aboveWheel cut30 5800079 = 667308 :=
  addPrime (p:=113) (q:=51328) (prior:=673036) (below:=5728) cut29 (by decide) (by decide) upperInputFixed29 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed31 : aboveWheel cut31 5800079 = 662261 :=
  addPrime (p:=127) (q:=45669) (prior:=667308) (below:=5047) cut30 (by decide) (by decide) upperInputFixed30 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed32 : aboveWheel cut32 5800079 = 657399 :=
  addPrime (p:=131) (q:=44275) (prior:=662261) (below:=4862) cut31 (by decide) (by decide) upperInputFixed31 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed33 : aboveWheel cut33 5800079 = 652790 :=
  addPrime (p:=137) (q:=42336) (prior:=657399) (below:=4609) cut32 (by decide) (by decide) upperInputFixed32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed34 : aboveWheel cut34 5800079 = 648283 :=
  addPrime (p:=139) (q:=41727) (prior:=652790) (below:=4507) cut33 (by decide) (by decide) upperInputFixed33 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed35 : aboveWheel cut35 5800079 = 644100 :=
  addPrime (p:=149) (q:=38926) (prior:=648283) (below:=4183) cut34 (by decide) (by decide) upperInputFixed34 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed36 : aboveWheel cut36 5800079 = 639992 :=
  addPrime (p:=151) (q:=38411) (prior:=644100) (below:=4108) cut35 (by decide) (by decide) upperInputFixed35 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed37 : aboveWheel cut37 5800079 = 636052 :=
  addPrime (p:=157) (q:=36943) (prior:=639992) (below:=3940) cut36 (by decide) (by decide) upperInputFixed36 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed38 : aboveWheel cut38 5800079 = 632266 :=
  addPrime (p:=163) (q:=35583) (prior:=636052) (below:=3786) cut37 (by decide) (by decide) upperInputFixed37 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed39 : aboveWheel cut39 5800079 = 628573 :=
  addPrime (p:=167) (q:=34731) (prior:=632266) (below:=3693) cut38 (by decide) (by decide) upperInputFixed38 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed40 : aboveWheel cut40 5800079 = 625015 :=
  addPrime (p:=173) (q:=33526) (prior:=628573) (below:=3558) cut39 (by decide) (by decide) upperInputFixed39 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputFixed41 : aboveWheel cut41 5800079 = 621575 :=
  addPrime (p:=179) (q:=32402) (prior:=625015) (below:=3440) cut40 (by decide) (by decide) upperInputFixed40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputSurvivors : roughCount 179 5800079 = 621575 := by
  have valid := ordered_valid 179
  have pr := fun p h => ((in_ordered 179 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 5800079
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 5800079)] at count
  have cut : orderedPrimes 179 = cut41++wheelBasis := by decide +kernel
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, cut, ←aboveWheel_eq]
  exact upperInputFixed41

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed4 : aboveWheel cut4 4169056 = 952926 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed5 : aboveWheel cut5 4169056 = 866297 :=
  addPrime (p:=11) (q:=379005) (prior:=952926) (below:=86629) cut4 (by decide) (by decide) firstInputWitnessFixed4 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed6 : aboveWheel cut6 4169056 = 799659 :=
  addPrime (p:=13) (q:=320696) (prior:=866297) (below:=66638) cut5 (by decide) (by decide) firstInputWitnessFixed5 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed7 : aboveWheel cut7 4169056 = 752621 :=
  addPrime (p:=17) (q:=245238) (prior:=799659) (below:=47038) cut6 (by decide) (by decide) firstInputWitnessFixed6 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed8 : aboveWheel cut8 4169056 = 713009 :=
  addPrime (p:=19) (q:=219424) (prior:=752621) (below:=39612) cut7 (by decide) (by decide) firstInputWitnessFixed7 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed9 : aboveWheel cut9 4169056 = 682012 :=
  addPrime (p:=23) (q:=181263) (prior:=713009) (below:=30997) cut8 (by decide) (by decide) firstInputWitnessFixed8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed10 : aboveWheel cut10 4169056 = 658497 :=
  addPrime (p:=29) (q:=143760) (prior:=682012) (below:=23515) cut9 (by decide) (by decide) firstInputWitnessFixed9 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed11 : aboveWheel cut11 4169056 = 637248 :=
  addPrime (p:=31) (q:=134485) (prior:=658497) (below:=21249) cut10 (by decide) (by decide) firstInputWitnessFixed10 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed12 : aboveWheel cut12 4169056 = 620011 :=
  addPrime (p:=37) (q:=112677) (prior:=637248) (below:=17237) cut11 (by decide) (by decide) firstInputWitnessFixed11 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed13 : aboveWheel cut13 4169056 = 604861 :=
  addPrime (p:=41) (q:=101684) (prior:=620011) (below:=15150) cut12 (by decide) (by decide) firstInputWitnessFixed12 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed14 : aboveWheel cut14 4169056 = 590761 :=
  addPrime (p:=43) (q:=96954) (prior:=604861) (below:=14100) cut13 (by decide) (by decide) firstInputWitnessFixed13 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed15 : aboveWheel cut15 4169056 = 578168 :=
  addPrime (p:=47) (q:=88703) (prior:=590761) (below:=12593) cut14 (by decide) (by decide) firstInputWitnessFixed14 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed16 : aboveWheel cut16 4169056 = 567249 :=
  addPrime (p:=53) (q:=78661) (prior:=578168) (below:=10919) cut15 (by decide) (by decide) firstInputWitnessFixed15 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed17 : aboveWheel cut17 4169056 = 557655 :=
  addPrime (p:=59) (q:=70661) (prior:=567249) (below:=9594) cut16 (by decide) (by decide) firstInputWitnessFixed16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed18 : aboveWheel cut18 4169056 = 548549 :=
  addPrime (p:=61) (q:=68345) (prior:=557655) (below:=9106) cut17 (by decide) (by decide) firstInputWitnessFixed17 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed19 : aboveWheel cut19 4169056 = 540424 :=
  addPrime (p:=67) (q:=62224) (prior:=548549) (below:=8125) cut18 (by decide) (by decide) firstInputWitnessFixed18 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed20 : aboveWheel cut20 4169056 = 532890 :=
  addPrime (p:=71) (q:=58719) (prior:=540424) (below:=7534) cut19 (by decide) (by decide) firstInputWitnessFixed19 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed21 : aboveWheel cut21 4169056 = 525688 :=
  addPrime (p:=73) (q:=57110) (prior:=532890) (below:=7202) cut20 (by decide) (by decide) firstInputWitnessFixed20 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed22 : aboveWheel cut22 4169056 = 519155 :=
  addPrime (p:=79) (q:=52772) (prior:=525688) (below:=6533) cut21 (by decide) (by decide) firstInputWitnessFixed21 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed23 : aboveWheel cut23 4169056 = 513036 :=
  addPrime (p:=83) (q:=50229) (prior:=519155) (below:=6119) cut22 (by decide) (by decide) firstInputWitnessFixed22 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed24 : aboveWheel cut24 4169056 = 507420 :=
  addPrime (p:=89) (q:=46843) (prior:=513036) (below:=5616) cut23 (by decide) (by decide) firstInputWitnessFixed23 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed25 : aboveWheel cut25 4169056 = 502332 :=
  addPrime (p:=97) (q:=42979) (prior:=507420) (below:=5088) cut24 (by decide) (by decide) firstInputWitnessFixed24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed26 : aboveWheel cut26 4169056 = 497520 :=
  addPrime (p:=101) (q:=41277) (prior:=502332) (below:=4812) cut25 (by decide) (by decide) firstInputWitnessFixed25 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed27 : aboveWheel cut27 4169056 = 492859 :=
  addPrime (p:=103) (q:=40476) (prior:=497520) (below:=4661) cut26 (by decide) (by decide) firstInputWitnessFixed26 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed28 : aboveWheel cut28 4169056 = 488420 :=
  addPrime (p:=107) (q:=38963) (prior:=492859) (below:=4439) cut27 (by decide) (by decide) firstInputWitnessFixed27 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed29 : aboveWheel cut29 4169056 = 484106 :=
  addPrime (p:=109) (q:=38248) (prior:=488420) (below:=4314) cut28 (by decide) (by decide) firstInputWitnessFixed28 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed30 : aboveWheel cut30 4169056 = 479985 :=
  addPrime (p:=113) (q:=36894) (prior:=484106) (below:=4121) cut29 (by decide) (by decide) firstInputWitnessFixed29 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed31 : aboveWheel cut31 4169056 = 476354 :=
  addPrime (p:=127) (q:=32827) (prior:=479985) (below:=3631) cut30 (by decide) (by decide) firstInputWitnessFixed30 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed32 : aboveWheel cut32 4169056 = 472860 :=
  addPrime (p:=131) (q:=31824) (prior:=476354) (below:=3494) cut31 (by decide) (by decide) firstInputWitnessFixed31 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed33 : aboveWheel cut33 4169056 = 469534 :=
  addPrime (p:=137) (q:=30431) (prior:=472860) (below:=3326) cut32 (by decide) (by decide) firstInputWitnessFixed32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed34 : aboveWheel cut34 4169056 = 466269 :=
  addPrime (p:=139) (q:=29993) (prior:=469534) (below:=3265) cut33 (by decide) (by decide) firstInputWitnessFixed33 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed35 : aboveWheel cut35 4169056 = 463227 :=
  addPrime (p:=149) (q:=27980) (prior:=466269) (below:=3042) cut34 (by decide) (by decide) firstInputWitnessFixed34 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed36 : aboveWheel cut36 4169056 = 460236 :=
  addPrime (p:=151) (q:=27609) (prior:=463227) (below:=2991) cut35 (by decide) (by decide) firstInputWitnessFixed35 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessFixed37 : aboveWheel cut37 4169056 = 457355 :=
  addPrime (p:=157) (q:=26554) (prior:=460236) (below:=2881) cut36 (by decide) (by decide) firstInputWitnessFixed36 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessSurvivors : roughCount 160 4169056 = 457355 := by
  have valid := ordered_valid 160
  have pr := fun p h => ((in_ordered 160 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 4169056
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 4169056)] at count
  have cut : orderedPrimes 160 = cut37++wheelBasis := by decide +kernel
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, cut, ←aboveWheel_eq]
  exact firstInputWitnessFixed37
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check2764890_0 : pairedTerms tabRank 2764890 141 240 = 54707 := by
  let rows : List (ℕ × ℕ) := [(16,4154),(16,5785),(16,5328),(16,6499),(16,1513),(8,2841),(8,2769),(16,3955),(16,2487),(16,5871),(16,1107),(16,3136),(16,2002),(16,1899),(16,2757),(16,2604)]
  have ok : pairChunksOK tabRank 2764890 (141+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 2764890 (141+0) 240 = 54707 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=240) (left:=0) (right:=54707) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check2764890_1 : pairedTerms tabRank 2764890 141 1216 = 106441 := by
  let rows : List (ℕ × ℕ) := [(16,1682),(64,8333),(64,7139),(64,4437),(64,5450),(64,3951),(64,3847),(64,3017),(64,2687),(64,2379),(64,2304),(64,1974),(64,1393),(64,1173),(64,1235),(64,733)]
  have ok : pairChunksOK tabRank 2764890 (141+240) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 2764890 (141+240) 976 = 51734 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=240) (b:=976) (left:=54707) (right:=51734) check2764890_0 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair1522 : pairedTerms tabRank 2764890 141 1522 = 108343 := by
  let rows : List (ℕ × ℕ) := [(64,500),(64,750),(64,341),(64,260),(50,51)]
  have ok : pairChunksOK tabRank 2764890 (141+1216) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 2764890 (141+1216) 306 = 1902 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1216) (b:=306) (left:=106441) (right:=1902) check2764890_1 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPairs : ∃ rank : ℕ → ℕ, (∀ z < 53248, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 141 (141+1522), if p.Prime then rank (2764890/p+1)-rank p else 0) = 108343 := by
  exact ⟨tabRank, fun _ h => tabRank_sound h, (pairedTerms_sum tabRank 2764890 141 1522).symm.trans lowerInputPair1522⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check5800079_0 : pairedTerms tabRank 5800079 180 240 = 90941 := by
  let rows : List (ℕ × ℕ) := [(16,9840),(16,9235),(16,5579),(8,5445),(8,5272),(16,4995),(16,7125),(16,6816),(16,4266),(16,6156),(16,3866),(16,5552),(16,3580),(16,5147),(16,4921),(16,3146)]
  have ok : pairChunksOK tabRank 5800079 (180+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 5800079 (180+0) 240 = 90941 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=240) (left:=0) (right:=90941) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check5800079_1 : pairedTerms tabRank 5800079 180 1216 = 200047 := by
  let rows : List (ℕ × ℕ) := [(16,4565),(64,15369),(64,9806),(64,12027),(64,10732),(64,7013),(64,6450),(64,8781),(64,5291),(64,4884),(64,6166),(64,4612),(64,3747),(64,3470),(64,4749),(64,1444)]
  have ok : pairChunksOK tabRank 5800079 (180+240) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 5800079 (180+240) 976 = 109106 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=240) (b:=976) (left:=90941) (right:=109106) check5800079_0 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair2229 : pairedTerms tabRank 5800079 180 2229 = 221615 := by
  let rows : List (ℕ × ℕ) := [(64,3647),(64,2717),(64,2461),(64,2234),(64,1768),(64,1580),(64,1231),(64,1545),(64,683),(64,1289),(64,850),(64,669),(64,266),(64,353),(64,209),(53,66)]
  have ok : pairChunksOK tabRank 5800079 (180+1216) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 5800079 (180+1216) 1013 = 21568 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1216) (b:=1013) (left:=200047) (right:=21568) check5800079_1 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPairs : ∃ rank : ℕ → ℕ, (∀ z < 53248, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 180 (180+2229), if p.Prime then rank (5800079/p+1)-rank p else 0) = 221615 := by
  exact ⟨tabRank, fun _ h => tabRank_sound h, (pairedTerms_sum tabRank 5800079 180 2229).symm.trans upperInputPair2229⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_0 : pairedTerms tabRank 4169056 161 128 = 50943 := by
  let rows : List (ℕ × ℕ) := [(8,5497),(8,2642),(8,5084),(8,2406),(8,7028),(8,0),(8,2190),(8,2087),(8,4091),(8,3955),(8,1936),(8,1868),(8,3622),(8,3495),(8,1699),(8,3343)]
  have ok : pairChunksOK tabRank 4169056 (161+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 4169056 (161+0) 128 = 50943 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=128) (left:=0) (right:=50943) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_1 : pairedTerms tabRank 4169056 161 256 = 76788 := by
  let rows : List (ℕ × ℕ) := [(8,1611),(8,0),(8,3070),(8,3016),(8,0),(8,1438),(8,1408),(8,2735),(8,2670),(8,1300),(8,1282),(8,2509),(8,1230),(8,1208),(8,1195),(8,1173)]
  have ok : pairChunksOK tabRank 4169056 (161+128) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 4169056 (161+128) 128 = 25845 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=128) (b:=128) (left:=50943) (right:=25845) check4169056_0 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_2 : pairedTerms tabRank 4169056 161 384 = 97109 := by
  let rows : List (ℕ × ℕ) := [(8,2287),(8,1111),(8,2197),(8,1078),(8,1064),(8,3108),(8,1019),(8,993),(8,974),(8,966),(8,1896),(8,931),(8,0),(8,1818),(8,0),(8,879)]
  have ok : pairChunksOK tabRank 4169056 (161+256) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 4169056 (161+256) 128 = 20321 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=256) (b:=128) (left:=76788) (right:=20321) check4169056_1 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_3 : pairedTerms tabRank 4169056 161 512 = 113378 := by
  let rows : List (ℕ × ℕ) := [(8,868),(8,846),(8,837),(8,1656),(8,818),(8,803),(8,1582),(8,1554),(8,764),(8,1512),(8,740),(8,0),(8,2171),(8,714),(8,1404),(8,0)]
  have ok : pairChunksOK tabRank 4169056 (161+384) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 4169056 (161+384) 128 = 16269 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=384) (b:=128) (left:=97109) (right:=16269) check4169056_2 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_4 : pairedTerms tabRank 4169056 161 1024 = 147532 := by
  let rows : List (ℕ × ℕ) := [(32,3353),(32,2525),(32,3002),(32,2277),(32,3227),(32,2533),(32,1942),(32,1390),(32,2216),(32,2100),(32,1988),(32,1894),(32,1445),(32,2054),(32,975),(32,1233)]
  have ok : pairChunksOK tabRank 4169056 (161+512) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 4169056 (161+512) 512 = 34154 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=512) (b:=512) (left:=113378) (right:=34154) check4169056_3 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_5 : pairedTerms tabRank 4169056 161 1664 = 162332 := by
  let rows : List (ℕ × ℕ) := [(32,1164),(32,1387),(32,1039),(32,1711),(32,693),(32,655),(32,420),(32,1186),(32,925),(32,1031),(32,478),(32,725),(64,1388),(64,643),(64,889),(64,466)]
  have ok : pairChunksOK tabRank 4169056 (161+1024) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 4169056 (161+1024) 640 = 14800 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1024) (b:=640) (left:=147532) (right:=14800) check4169056_4 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1881 : pairedTerms tabRank 4169056 161 1881 = 163111 := by
  let rows : List (ℕ × ℕ) := [(64,384),(64,263),(64,118),(25,14)]
  have ok : pairChunksOK tabRank 4169056 (161+1664) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 4169056 (161+1664) 217 = 779 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1664) (b:=217) (left:=162332) (right:=779) check4169056_5 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPairs : ∃ rank : ℕ → ℕ, (∀ z < 53248, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 161 (161+1881), if p.Prime then rank (4169056/p+1)-rank p else 0) = 163111 := by
  exact ⟨tabRank, fun _ h => tabRank_sound h, (pairedTerms_sum tabRank 4169056 161 1881).symm.trans firstInputWitnessPair1881⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputEndpoint : Nat.count Nat.Prime 2764891 = 201000 := by
  obtain ⟨rank,reads,total⟩ := lowerInputPairs
  have p := @rank_interval_transfer 2764890 141 1522 53248 108343 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  exact @count_from_meissel_values 140 2764890 309310 34 108343 201000
    (by decide) (by decide) (by decide) lowerInputSurvivors (by decide +kernel) p (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputEndpoint : Nat.count Nat.Prime 5800080 = 400000 := by
  obtain ⟨rank,reads,total⟩ := upperInputPairs
  have p := @rank_interval_transfer 5800079 180 2229 53248 221615 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  exact @count_from_meissel_values 179 5800079 621575 41 221615 400000
    (by decide) (by decide) (by decide) upperInputSurvivors (by decide +kernel) p (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessEndpoint : Nat.count Nat.Prime 4169057 = 294280 := by
  obtain ⟨rank,reads,total⟩ := firstInputWitnessPairs
  have p := @rank_interval_transfer 4169056 161 1881 53248 163111 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  exact @count_from_meissel_values 160 4169056 457355 37 163111 294280
    (by decide) (by decide) (by decide) firstInputWitnessSurvivors (by decide +kernel) p (by decide)

namespace PartnerGap

private def covered (m low : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => covered m low k && (m % (low+k) == 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem covered_at {m low k : ℕ} (ok : covered m low k = true) {i : ℕ} (hi : i < k) :
    low+i ∣ m := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [covered, Bool.and_eq_true, beq_iff_eq] at ok
    by_cases eq : i=k
    · subst i; exact Nat.dvd_of_mod_eq_zero ok.2
    · exact ih ok.1 (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem covered_add (m low a b : ℕ) :
    covered m low (a+b) = (covered m low a && covered m (low+a) b) := by
  induction b with
  | zero => simp [covered]
  | succ b ih =>
    rw [show a+(b+1) = (a+b)+1 by omega, covered, ih, covered, Nat.add_assoc low a b, Bool.and_assoc]


private theorem coverTake (m low limit : ℕ) (room : low+100 ≤ limit)
    (first : covered m low 100 = true) (rest : covered m (low+100) (limit-(low+100)) = true) :
    covered m low (limit-low) = true := by
  rw [show limit-low = 100+(limit-(low+100)) by omega, covered_add, first, rest]
  rfl

private theorem cover_join (m low a b : ℕ) (first : covered m low a = true)
    (rest : covered m (low+a) b = true) : covered m low (a+b) = true := by
  rw [covered_add,first,rest]
  rfl

private def divisorModulus : ℕ := 0x4cc894d069e7ff05556e4a17d1501fefcd432c1bdd3555c020296b1e9e416319282597b16a9eb4b0ed048d9cb120b7f259caf909e97affa2a6e8a2aa1f32a8cf763b2322bac4922f3c2b26c14d214b75922739329c4e81baf9aae50396a1840363614619d353f8a0f8768d480f459ec2303aaf8754b813971720cf95ab2f2ae957b2e6ff65f5f29d8f78aee58cd262808a61f10fd5e489114731eda62b2539ca20673f69fed7270f515e5f357eb8d08fd088b7a91b2c091b5c4d12d655538c8434212a1c647a971808accf971cbc203eaeac7fc748f8dedb74b710596db4692e3b3cb78d10da3832e584480576ca41e1d34aea5f81f144fef5e335dbd26d38cc3002d678d2f4b310a4733a0d3d0f762f9da20e4f15626533a8b11dbe304fe826959f206c114f3dc9f4dabe38c2a2b6b0572699967e0275245c90e7d074df5f2e5e1cca27865353a61e5290e1971f46a4908232bfe20a6c5cbbb84382bd8603baed721dd3371f3cc4cf3095ac608f699367e4934c4cf30c9383d9eced57ca4360b9588f0304495692eb3b1ed0659ae74a987f816f04605ae0e890eb56d5b2fef5e0f7a5da853d9095567b4eebf709a118e76cef19b20e4179211b03555f557fcc76fe1491b6630ffd1e6f9f73aa6974075584ca42dddf5999457871a75057f572cc94ec883115ce4bb2fd6cc99a7be3c16ec8b87bf01b656a7e2ec654147760895f3ad7ef64fb715cf1321c5f153b81959ed56cf706a6775d8014f1b045f244795fa5473903aad7dd94f2d3af964a4c4cd58ead948620933b74a3574217812cd060e8e7e14b9549058f8dc42e4b9eb81308daad4a8f0c9325066909e96de52860cf14a7f80f9e5cd437d9a3b1419e6998a821dd84998cca8e2c1a0586b42ea6012b543f732868b50336b7a975431d756bd79845fbcf57554eb3b4b5a78220aa7df660b76f1f216b30a08377961b214794f082c47abd8e9561b442cb128c34fba896755a9989eb51208fcbe993b1385081f2f237002be69ad5620246f70419df49147e39add9e987af1a95447bdfc516997f57942d5c7f8c44c37250e58f494c622f9d1aa9117f756b427ec289e360e558829a73cddd72802af370eb0ee84213ed17f2cbca64877b1126c64ee236e3c3ae5d23d33d1fd9af9901d83ba67a6e3a6d5131c59f5e60bedaf4e1c890e978ec6b9c7e8c73913b884da0b24db29cad215a84a21e7afca66c9a374dddaf0d66f6fceb24c8551068717a9e105b8bff04bf4d30fb4558ce6a0be975a3f345b21a7e80c992100f95af21b09e49bce72bf6f265f8f8066ad0744637993370200e7669b4483182df0575895de0ba3ef373e65c003bc6cb0de9a81575d1043277a245b2723b7f83aec900ce187a7dbcc17a4d6cbd744655c8cf7e3b82597670d93439181894c2649219af0104d852de23d178feddeb73011d0ce417a90e51889a4bb0d90b250fcba2fdab2099da557d6892e8ec9bd7452647cdc1d8873c4a40fbafd2af6e973959bfd21fe69ffa5263a1a90559e4920363f09c6f5f51ce99967cbb9d54a618d0eeeac9d2e243b66ebf1db9df6b1f1c5c4786abf46df9882db0d6199d8312d0a83ea0acef73aba59e97ec2ec156a3f680f7d314a2d2f6519dd456bb56ac0607c6fc6ad39491b643b15a33497979a59d8978e5613143ffa653bd4e225c4eda76758f6547493b21ccd822f5de8fc5596e7d96e50956013ed3fc439774ef02f4f862500478ea18c519fd35f4410a9fca19e150bd7e85dc61decf137131b29fa7d88b7a1ce0d02cc624a00582450ff4aec6d42ce10b41f12e79ea81628ffde2512e20c27893dbd57e42c243610074eaf66c3ec67404196cec4c59bdc064486e9e3cd1a81d030c2438afa7924d56d72aa739ab2e2adafbdcd724abc971fb2d29999669b83455cd0ff41e383661ca04b124ad0ed52820d2cd4f44d1533e89ff275ae0bdee9894ab86b8d48c9b3c0a38593b5d233e948aee82d78efb865cd69610d86a4c2670bd3c2e919b391dfe6b8c37ae2ab90f31eecfe82604753a31ac688dbe42d15d08db5126f265dc78fb9f161c264be7e2bfc8eaf0d181fdd3a7d711bd476bd873be1366464371fc94b79b980d928319d156863cb9ab708e1e54571e6411cdb2fae144d2c887325a32fc9b9bfc1b5fa56fc83754352588e092e0f187420d1f38b15270df7bde84e033933c0d45870c19104ff0a6d1e727afdd457d247408fd1f7e51ee46ea3bb2ec1faa1f08ecceb86a09a593af7e3850c66664f219d93c224d7aa3c6378b626d48d376cb4df7120b7b668e650d05bbe69035b074e7c68d3a27a82b619ac42332a9f4812cd2ee6b2dc3d85be3f79f5fc51961f670844278753c3b4a3840de16e4e76088360c76267ebe22d76cb69d2caf0c6e5f4ff161c9245c2714f352926bc9b718fe896293a520617654ac05eb026ba2b89196434eeffaf5888cab8911cb6e1193ae5e67b02ab3940f431d0119081c18e2e606d019718e64c3a38d8a9a2bc93722b7d656bd227b1000592640bb46e7696360a830afa6ac402fd6e0ae0441d7d5f0f756aaf145500ea55d113d4ba3ddca7012de252f53a8afcd72e23d739bed6c417e1413082f5da4a9c2f4fc65eace2c25f23ffeee8e75b1823637ea8cb23dd481f113640390d2e52ac1516d74b65589c7533dec4d9a05e9b9d4bab6bcca0972523869b19d079f32b563d34c7262b8b46896a4289962594407aec120d9c7b3a542b8903ec39a3a2c9d2e32a55b3f666cefa5f29db7fc35a7c72d4f710206643e4f4654c79ab8b0d585e0b14cd038a03f4b39ec203e02e1faeb0936ac0323aa11458e7e48d8790ab71d74353139559db2dbaf68f026d614ae1a04ac8d3580121e5c2b18be85e77fc1ac2776d7933f255fb1c4a475680b6272134f1bc539d8b387cefce5457e59f9484a61ad1793ee7088b012c3d0260fa66b5b41637e0d745399bdfcef0ab291119dd4ffaf9c6cf73cab47ba68ecb381f06dfcb71a6198863960c7634dcea6b0d22c6d66db8b106cbc66b37dfd7b427de02f7c2de05f836d885ba6ad04a7e0f3fd7e5c62c83ab177554aaa0a9575cbab8633cfc854cc4f8e61ccec0ac312d9a44fe3667be078011464fe5870e99b74cd491bac9f85b35486c2a6b3555c24eff2efe35b7a120c200255620380c254c2a45cfcbcb1dd200c13060c09d3d0353e079cc353ce0d3199cf83218a807ce869ab19413c73b092276f3423afc22f71838cb534422571d622d34cb3826e51218a1c4430de755962318f2a6ec16f88426d1facfe313bec58ff5aaf53590d6e437d6aa8f38c60352eb2af5e2b582307f60000bf9c2e115a0e686933e77a509141d63e2eb10790bb55a2a6d8fa038f89644f36ebeb1976959baa30dca84b64df1303e28e356e3bc07103feda82676b0569e43200ba75868d1459f706a32565b51cfe64445bfbfd46a5a840696e137eb18f899a80a40fbd554e2ed74620b7af9d0e1018f9c8373974b8cbf94127ebbe08095688417cdfe82daf08dcb96afde7f8962300d0c5ecaee8154bc8bc7f96c38c4c342b77a0b9e4a7bc80aea5ca4fbb59dd42c48e3f04376f2d00a780bef4d6dd375791e04cc913f4f4d96debc956b8f92b42c0d57ab00dc3e0ac54719730a864da53dc906afd229cbf34cbc7dad674d5093a6bb2f497916084ed16b09f3d216374da9c5ef1bac14fb85771cf465eb2d8592bf307ffdf6a5d3fc9af07023898410a4ebbf6bbdf94e4ee5c3dd65f65da75e6f79013536378004ab5d5aa8550cdfd5592067e1355092d78517ea78ee7c3316b7b9144de45a21805e44d144e1c6ed52ee4657d86b9ede29f039b2d737b01b15c291b5004620c7c18f044c4ad3c2d1b825c8d4f6cc4890149362f4e2f04ab7e7197dd56fde524963335c45bf180310510721896ae914ece51d481b832d9cd22cb2fcbbfc00b967e14e35630478c28cacf31e38ce42dc036300cec43e414178f5ee9bf766a9610d22af7b403ed883d043356b83e27e7d53a1ca4db4d8e32f3355695ea3d54161ee69f6bf015a545bf7b5e6eed3765f3ca45575974558e2063f9ff27f8aac569cb0941039884d1909296ba38673a2386d5bc77fc4b18198843150643fc9f9333da6346d8b0239655dd93bc4cd3b8d37e90a0ecd7a06cd51281121176d35270efa2e8594dbb8854ab7a74076668463738a1af56d4911181219e067ea656b96ddd28d8e0d3d82d00f4b506a62aa8b05633105236bb72c91de56172d22badfce23476f0b0018fa1c79f681592306f932900a3b808253c73ad2c8ef462a01288fd8ea40f4e4c2afd211adca4f4572071be420e1ee64162669a5ec105948ae1055899134e44ed4575a17d75307993387677674149460075200049b0650ef7914cc90e3e76e6940fb3783b6bd60d700bfb6e1488b1356f214e18453cdc55de33c65322e50bea733b86aa1e50ff736ce104f4fb144f212db2e7e2635800461bd9038683dcbb9842e8d595cb3009098a1a0b0a9cd5ac13bd5d9dba0d011c528bba37624a82f35209e120474c375e5b1b320c89a2206b5e425ccbc91c78a5474fffad848a426647805c9fb3b8b0376a67c9831c700d143bd9952308a51223fe81b446773f74b439e5f06084e2e6da441426726448e42386bfb9a9f5312249a944dd93a7c84b35668001a7678c03da9c9665d1d799313f6dd4222103db67f9980a857e8183ecb9d0b8a3bac3ce2de33aa0d14607e632d69c90594fe3ad353ad41a2be55367badb94af2dfca14285a8f2f111a25822ec47b9715cb874a9578f89a8bbb7b1264ac12e7f345022a355f1fac87f6eff542080bc97597a7ac60db7ad41c11ad107d2450b75802e85e6b1677e7cf885c5f7ecbc4ec1f8003282c77d4e1d873bc4c9186990bc7e2dd3ce6bc709ec5ed90e97561c93ec55646bf081df487f7fe4cf9b4f5a08bacd13c2f156c3c8b5a2c42a9ff5856c9fbb75dcbb68fa450ec5edf153e4d85a2cecfa31070c514236b898f38a597fc49114fd914df14cec10e4592d6ff003b8dbf30d9e7feb57da42d5ff861b34ddf43950f25e76b1f20986184f6163dd27d2195ec2deef88bac93fedd487e6efab0c4460f90372cfc50b4382c8eebe1d21f5c5c4d3a83befe9087de546868a9e64994984da2bf5b91af4e38228fde89fd41977e067dbd171948a7d0b4d0d726688521992884745e225e45bf14e995e3eb3d60d2f60a5f6a063c4149e9cdb35d8c86d7901799d79d1cca2ef8a1edcf6ac662a252761ab1ca7cbcfc58e28d2ec3c33107413f35dfb04a11218b6985fc2459e6f68ec848eaeec1720c7fc20fe272c1b0c1dded9f4cfde38f5c64086a7805625d13e8de4561f2aec80cf74172ef2e7620b88ca7d0c7ad977b4a2ad1e1ff9667f9e40335c7b60c74576e12097955ed4ff18bf48023ebb3c281a87e6588793f5d76600cc40cfaa8df002ace5affc32a8cb19ba200ab8dc12728b7190a435ce714c681fabf9a2a77a2c19a433a508d82ed17dd88e475b229c855e09811d450c2a5794c978eb2abda1a04c777b867faa1ea5ded06f5529fe97c729e2260560de7b1ab67f5985af6b09dc6718bd7b0876fe4e92d886b75191d238e71503c656800ec4db85c9ce29db34939429d689bc7067b3d4268e963cb963138d2fa99e7f2e70572e4e150bf0b4a4c7bd8b677be00510080ec9d2702e60b11c19e20654894cfa6c2ee74ef9682dd2c4f4a90c1ab2a65d49f614e6f65b75646d5633f580419da92a371dce8cbb9466585eee8f1690c00314c8b5cb4a2c1ec4a0992af1e1652b7887b80fc19f65f06df4db3185877e2ccdd8a0d691ed78342b4e78da1ca46296a3ef23ccb5a2bbf4a6f724894013fb1fa9908db50eba48c5d33cc98566c1e9bebef84653c03a058afe4ead75e49cc4816183b6d9441a0e5e2c6d6b63061111f05bcef424006108265e4f796f64b6af75a8d54b970b7f259b077a312c50ae0314b32d2c6461db1b97a34e90ff803eaff066f396ad77cfe8f9309310de34020950f64109b199b950e3be14d82c82dba2b70eef54c0eb36a6acd958b2cda179f6a4b9761bfcd0d95ab4e037f30378b0bd01a06ded8c006f69d337566da2f90288fb2e7550ddaf7dde0ee3a2572dc2f47e7ab667c0d77bcbd58e6284fced2e38999677ccc7696817693fd14198978ae367fa5de4d8d2bb61733c8e53c79924565b1b10baa5c21580d848748819bffa65e02883ea72040e35bb3802aff29f37e6781db80589b5281bd2812d0dd65c6eafd78fd4557649335f3bc10669c7e34ec95dc1c7d82084f6d38d7e659e289d3e524cad1da024528e33ff35b42c525966c6a1e31f1c16de2c4aed01927bd4191f1f69c23bd0f8013add966de4163b664133330f71e68f040d09d9a82d07da37606111b0e3facdead021e56c5a508f6f60791edd0dbfecf8d28cacad8d517ad24976130d0633c6fdf928a5a50f54c25950205a0b4000958d46d8aa3646785ea779d894747706d30be15ccbd47d8b377176281fec8e82f3f9d0d95be0830fea1ffe4f0d1c850ae62d3443c65ad3fef7c179fb4729cdb10295ef9e6f246f8c1b2a056b70aa51d51294601179418ad35c2e668e6688365d02c3b0cece328fa704c3e4e671d9a20c9e6edb135e694366c4344a761f1f5d42de3d65b8c21596c9a309d3edf284f7292ecda6e0b404a9de8e623927ef6460915236fe4bfea544a0791578f963881ca32d8c37b8f3d5f201db8b077dc8c58eeef4d4ab5359f284e7856ffac973655d9ffca35299adf2acd5a9c8cbdef4c96716a8762e1538441176f4f2bbb830168b41783b950a895d89566f4d79d525e78cf501d5d0caeb054ded75d1b2edb6903d3c707ddd597b425ae18434638aa920efc702450bd8c3b76040f0661f6d806c2927ac97898d44ecaa71807052bced79cd057b0d648c1ff9d1bb24bb42f69d5e5fcb699fcae571fe0843b72564ecdb9d0b4aaa1822d279800acacf2492da95809398391d74be608390d75b9d74750ad6a360f705999507b2fc3f60ffd3b36f4deca4e583074e3da036e43b06dd295177ca711101cbf1851ce6fc2973d1e8ca75c10429cf87333bc9a4178971dfe0c8d6cda4b267194a530090e6650e36b927adf5aa5d7f74957c1f5b5dcfd210478a011c0a268ebf789026f0968b6d5fed004786be1b033cfe624555e08d58ac745abd5953eb33c249b77494d57820c74109c183ee882ad42d1043c402e0be7289df7670c86ffd13c01185e7ace06ea0a69effc8826958e714a4f4b8398fa98b1306ffe36bffdca64f71cf785dca60915068c3ba79f9816c21b9dc6ddb10a58691ff22a46a3a7cf9deb01ce2962422135eb9e727a8b122400b1ee30c2b63328daf19331b240c066f0091c98081fa96e7d801dd94c8e2c06edb29b9e0d1b9b0c342a2e61d1c07b0125414332c609b8c2e9d188a1966a59c762b094e331739194e30faf88c42ba3bddb481d753cab5cb95a8842be48d15debfa2cf52d7432c270171aea83081e66e87996d4487599cb3dd0d79254d936eed0ed56895bb8fc4f2cee6920b853704f4862889cf8a74cc2dee7daff419ff39f67b051aa1a24c79c40fc4d6a8c04946dd492ad1b9a21b5e97d68e974935dc0b47e96a70399a61aa1afd1c9662c24be614d58768c7e70a52a9b4f9527ab7c66ed4602faee2f85a553b4a3cd4619351882c788c805a82433541659dd1c305e2335bdafe1a8365780fb14531706c5c3165bc6f6f371bda1015be6ac6ac58d4d526f049efc5e914bfcd2c79887b6cde23d8e25b231c58ee59f26dbfa43fdbb0fc683da062b1f61bd423036dd4cbf3345be8600b1997a6c8d07b5f48173178a4581ad3286eb0c03223eb2e03832c1b8b80e967e9065753f96d14df0bb8af94d75f4af4f45bb31c685ee4e00b4f802f180ee616dbaa4dc931cf6959653b70daccbd55205bb6514d5fc3766b32740322e820654e9a56a80b93fa86dcb6a76b3b97053851b45e63c1c7e2d3dc4ff49231a118f309012cd34d5caae553e6dcb0b06909558c92d2eef35e202884ad51f272d7db0a78f21ab5795da49318ee86c5494efb8c735b322cc8ca76c6ab1e6b817eb8f035f0d6647d843ba158a249bcc1d62b2a558048c76c0d960b0601436d5b25634820feb7b2bb252e861daf9e1dfda3a040c238bd2f70457a6c6b402b1ad7c2b53ccad206c0ab4fbc181c8c1d05cab82c30c3f37db18273c2de76ef4e46dec380aff307b852bce4cf0358986ee45dc82fcbd4f8b623040147f02bf3099c0c831ba10cf0224fa6ffada09bd9192a4805ea27db94cbc046fad17837b769221f7c9d4d967ca8bb0152e6199444cdf88b5114b0947f6875d22fba84fa645c9d820ddf982726d00a6754617e51599136a2a3e4cd39e3fd9a07342fbb34d563ffbc72d2a6d8372455a9759c1d6f1e760908172234573852e04467bb2eb592cc5b06ce4b9e20f7a8c4c9e9263fc458d18303fce8df5d4297af44e57a11d1e3091990fa1077c1ee615b4cf077d46cd7a60604149d233b56e37506754d3ce3816de3eca2d1cfaf0d5a9cdb0ca58d97e56e470a8dd32cc8436cff78643aba4b0b5d8dc09aa607df40d1af17b5b8e5333dc3fb5c8e3b4a67c5364ff75717cdb4aea93c970a4be13b5b7758e74e75362075b1b8720f3b9bba17e347d9bcf1792f3f2f10b1ff9b66ffcc3079ed1e8a9135c01f2986533882bb000098ec7395f3af8bd0da4c41b7d738a6d7e7c6e6bcc21150c3c59b98dea6a5c1977d39d73966a78e6c5c6be330b81158f988c0f9e4db2de72fb0fbb1a80dc6780553816331eff3029da4253f9944a2c357d374a7edde8d6050f174599cb6c99b445fe64ed2dabe5c827b4c1341e7fff3927e911f309de2f2133a2b2d82cd45d3b0ce1e22d979b26b9925e41293e200ccbaf7c0c4d037f3f5832e8705cbefc14b6f0ce3ac1ef0013eb67d4ed18632d69324c9b0be226b4649b7afd554efaefe20de3a4c5686c64529e35aa435568dd989991f2aa375634847ffb2c605c73a7197f0bddffd1ac0ef22286d542d386ee8b0b375d16eb7ded7c715c48c540295f5f62f26d773aba61b3d40d0e8aee4788e15285f34e56bf22b54616c5b9627bf4ae0512d7eaf83244abdbfaf9c07a0273e25bffaf9c545a42b75a4e0154bc2245d4bbdac7b421437685ae0a4f0abac5741ccf557bb5f17be8ab7713082ab25fc0af6e45bfe0319d1aaf841d5f3b2d4d0ff16ce6050afa01373725ed634957bf024197a18a565b99e828700d8a293dc4e749623120b0fe045bb658eff1bdc05b30af03fb06cee0246ce4eacebbf31c023bfab3eb4a7906cf1bcfe7604dc7e71bb560fa70e5a3206bd6d4ccd14e19a65c3062da159fc77f018e3cbe9656cbb69a85898f84514ad73661643f13c4b3b32984c188ad39ec939077381ca62b51662cd172135af938a76ad824bb28803a91b45579e020edb9de0a86c5fc8cbccb76145c10deab286b77ff18171f105c091571cbe9ba6477dedbb8339f60f73f473262dc67573e7b388958bc865bfa1a226d9dfa2c7a6853056b0d02bf36385ead34373bb530f6d8fdf287bf6a25213ee5cc15f9ef81843284844c048b5ff637bff8855967bd5ac0ebe2c9742f4bc141594e9cf868ca9b517257b0e046821ad140f1b6bb9b2d008f8000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile0 : covered divisorModulus 2 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 1002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile1 : covered divisorModulus 1002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 2002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile2 : covered divisorModulus 2002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 3002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile3 : covered divisorModulus 3002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 4002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile4 : covered divisorModulus 4002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 5002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile5 : covered divisorModulus 5002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 6002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile6 : covered divisorModulus 6002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 7002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile7 : covered divisorModulus 7002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 8002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile8 : covered divisorModulus 8002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 9002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile9 : covered divisorModulus 9002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 10002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile10 : covered divisorModulus 10002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 11002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile11 : covered divisorModulus 11002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 12002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile12 : covered divisorModulus 12002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 13002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile13 : covered divisorModulus 13002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 14002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile14 : covered divisorModulus 14002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 15002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile15 : covered divisorModulus 15002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 16002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile16 : covered divisorModulus 16002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 17002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile17 : covered divisorModulus 17002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 18002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile18 : covered divisorModulus 18002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 19002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile19 : covered divisorModulus 19002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 20002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile20 : covered divisorModulus 20002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 21002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile21 : covered divisorModulus 21002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 22002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile22 : covered divisorModulus 22002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 23002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile23 : covered divisorModulus 23002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 24002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile24 : covered divisorModulus 24002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 25002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile25 : covered divisorModulus 25002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 26002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile26 : covered divisorModulus 26002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 27002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile27 : covered divisorModulus 27002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 28002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile28 : covered divisorModulus 28002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 29002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile29 : covered divisorModulus 29002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 30002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile30 : covered divisorModulus 30002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 31002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile31 : covered divisorModulus 31002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 32002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile32 : covered divisorModulus 32002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 33002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile33 : covered divisorModulus 33002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 34002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile34 : covered divisorModulus 34002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 35002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile35 : covered divisorModulus 35002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 36002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile36 : covered divisorModulus 36002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 37002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile37 : covered divisorModulus 37002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 38002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
private theorem coverAll : covered divisorModulus 2 38000 = true :=
  (cover_join divisorModulus 2 1000 37000 modTile0 (cover_join divisorModulus 1002 1000 36000 modTile1 (cover_join divisorModulus 2002 1000 35000 modTile2 (cover_join divisorModulus 3002 1000 34000 modTile3 (cover_join divisorModulus 4002 1000 33000 modTile4 (cover_join divisorModulus 5002 1000 32000 modTile5 (cover_join divisorModulus 6002 1000 31000 modTile6 (cover_join divisorModulus 7002 1000 30000 modTile7 (cover_join divisorModulus 8002 1000 29000 modTile8 (cover_join divisorModulus 9002 1000 28000 modTile9 (cover_join divisorModulus 10002 1000 27000 modTile10 (cover_join divisorModulus 11002 1000 26000 modTile11 (cover_join divisorModulus 12002 1000 25000 modTile12 (cover_join divisorModulus 13002 1000 24000 modTile13 (cover_join divisorModulus 14002 1000 23000 modTile14 (cover_join divisorModulus 15002 1000 22000 modTile15 (cover_join divisorModulus 16002 1000 21000 modTile16 (cover_join divisorModulus 17002 1000 20000 modTile17 (cover_join divisorModulus 18002 1000 19000 modTile18 (cover_join divisorModulus 19002 1000 18000 modTile19 (cover_join divisorModulus 20002 1000 17000 modTile20 (cover_join divisorModulus 21002 1000 16000 modTile21 (cover_join divisorModulus 22002 1000 15000 modTile22 (cover_join divisorModulus 23002 1000 14000 modTile23 (cover_join divisorModulus 24002 1000 13000 modTile24 (cover_join divisorModulus 25002 1000 12000 modTile25 (cover_join divisorModulus 26002 1000 11000 modTile26 (cover_join divisorModulus 27002 1000 10000 modTile27 (cover_join divisorModulus 28002 1000 9000 modTile28 (cover_join divisorModulus 29002 1000 8000 modTile29 (cover_join divisorModulus 30002 1000 7000 modTile30 (cover_join divisorModulus 31002 1000 6000 modTile31 (cover_join divisorModulus 32002 1000 5000 modTile32 (cover_join divisorModulus 33002 1000 4000 modTile33 (cover_join divisorModulus 34002 1000 3000 modTile34 (cover_join divisorModulus 35002 1000 2000 modTile35 (cover_join divisorModulus 36002 1000 1000 modTile36 (cover_join divisorModulus 37002 1000 0 modTile37 (by rfl)))))))))))))))))))))))))))))))))))))))

private theorem prime_from_modulus {n : ℕ} (positive : 1 < n) (lim : n.sqrt ≤ 38000)
    (cop : n.gcd divisorModulus = 1) : Nat.Prime n := by
  by_contra composite
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) composite
  have ub := (Nat.le_sqrt'.mpr sq).trans lim
  have two := hp.two_le
  have dp := covered_at coverAll (i:=n.minFac-2) (by omega)
  rw [show 2+(n.minFac-2) = n.minFac by omega] at dp
  have bad := Nat.dvd_gcd (Nat.minFac_dvd n) dp
  rw [cop] at bad
  exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 1) bad)) hp.one_lt


private def primeChecks (xs : List ℕ) : Bool := xs.all fun p => decide (1 < p ∧ p ≤ 1444000000 ∧ p.gcd divisorModulus = 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem primes_of_checks {xs : List ℕ} (h : primeChecks xs = true) : ∀ p ∈ xs, Nat.Prime p := by
  intro p hp
  have hit := List.all_eq_true.mp h p hp
  obtain ⟨pos,upper,cop⟩ := of_decide_eq_true hit
  exact prime_from_modulus pos ((Nat.sqrt_le_sqrt upper).trans (by decide +kernel)) cop

private theorem primeChecks_cons {p : ℕ} {ps : List ℕ}
    (valid : 1 < p ∧ p ≤ 1444000000 ∧ p.gcd divisorModulus = 1) (tail : primeChecks ps = true) :
    primeChecks (p::ps) = true := by
  change (decide (1 < p ∧ p ≤ 1444000000 ∧ p.gcd divisorModulus = 1) && primeChecks ps) = true
  rw [decide_eq_true valid,tail]
  rfl

private def good (hits : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d::ds => (if d=0 then hits.contains b else decide (1 < d ∧ d < b ∧ b%d=0)) && good hits (b+1) ds

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem certify (hits ds : List ℕ) (b : ℕ) (pr : ∀ p ∈ hits, Nat.Prime p)
    (ok : good hits b ds = true) :
    Nat.count Nat.Prime (b+ds.length) = Nat.count Nat.Prime b + ds.count 0 := by
  induction ds generalizing b with
  | nil => simp
  | cons d ds ih =>
    simp only [good, Bool.and_eq_true] at ok
    have h := ih (b+1) ok.2
    have eq : b+(d::ds).length = (b+1)+ds.length := by simp; omega
    rw [eq, h, Nat.count_succ]
    by_cases hd : d=0
    · subst d
      have prime : Nat.Prime b := pr b (by simpa using ok.1)
      simp [prime, Nat.add_left_comm, Nat.add_comm]
    · have facts : 1 < d ∧ d < b ∧ b%d=0 := by simpa [hd] using ok.1
      have comp : ¬ b.Prime := fun hp => (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero facts.2.2)).elim (by omega) (by omega)
      simp [comp, hd]

private def marked : List ℕ := [12251549,12251567,12251581,12251587,12251597,12251609,12251623,12251633,12251641,12251647,12251653,12251671,12251677,12251719,12251731,12251737,12251741,12251761,12251797,12251803,12251807,12251887,12251909,12251929,12251963,12251969,12251971,12251977,12251983,12252029,12252041,12252043,12252059]
private def divisors : List ℕ := [0,2,13,2,3,2,5,2,79,2,3,2,7,2,127,2,3,2,0,2,11,2,3,2,113,2,5,2,3,2,41,2,0,2,3,2,5,2,0,2,3,2,11,2,359,2,3,2,0,2,19,2,3,2,7,2,5,2,3,2,0,2,17,2,3,2,5,2,7,2,3,2,167,2,0,2,3,2,197,2,13,2,3,2,0,2,5,2,3,2,53,2,0,2,3,2,5,2,0,2,3,2,89,2,0,2,3,2,11,2,7,2,3,2,23,2,5,2,3,2,677,2,0,2,3,2,5,2,0,2,3,2,13,2,3391,2,3,2,7,2,43,2,3,2,2399,2,5,2,3,2,37,2,7,2,3,2,5,2,13,2,3,2,1747,2,17,2,3,2,29,2,0,2,3,2,11,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,17,2,1447,2,3,2,401,2,5,2,3,2,13,2,0,2,3,2,5,2,11,2,3,2,7,2,37,2,3,2,811,2,97,2,3,2,821,2,5,2,3,2,11,2,829,2,3,2,5,2,0,2,3,2,23,2,0,2,3,2,0,2,73,2,3,2,7,2,5,2,3,2,47,2,67,2,3,2,5,2,7,2,3,2,71,2,11,2,3,2,13,2,233,2,3,2,223,2,5,2,3,2,17,2,31,2,3,2,5,2,239,2,3,2,43,2,13,2,3,2,619,2,7,2,3,2,79,2,5,2,3,2,83,2,59,2,3,2,5,2,0,2,3,2,29,2,23,2,3,2,7,2,11,2,3,2,19,2,5,2,3,2,0,2,7,2,3,2,5,2,17,2,3,2,11,2,491,2,3,2,109,2,0,2,3,2,379,2,5,2,3,2,7,2,13,2,3,2,5,2,43,2,3,2,17,2,7,2,3,2,53,2,1471,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,11,2,41,2,3,2,13,2,5,2,3,2,59,2,823,2,3,2,5,2,29,2,3,2,863,2,179,2,3,2,19,2,13,2,3,2,7,2,5,2,3,2,0,2,11,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,137,2,2237,2,3,2,11,2,5,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem marked_primes : ∀ p ∈ marked, Nat.Prime p := by
  apply primes_of_checks
  unfold marked
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partner_gap : Nat.count Nat.Prime 12252061 = Nat.count Nat.Prime 12251549 + 33 := by
  have h := certify marked divisors 12251549 marked_primes (by decide +kernel)
  have length : divisors.length = 512 := by decide +kernel
  have total : divisors.count 0 = 33 := by decide +kernel
  rw [length,total] at h
  exact h
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem boundary_partners
    (low : Nat.count Nat.Prime 2764891 = 201000)
    (high : Nat.count Nat.Prime 5800080 = 400000)
    (partner : Nat.count Nat.Prime 4169057 = 294280)
    (first : Nat.count Nat.Prime 12251549 = 803442)
    (gap : Nat.count Nat.Prime 12252061 = Nat.count Nat.Prime 12251549 + 33) :
    (294281 ∈ { m : ℕ | 0 < m ∧ (m+201001) ∣
      (Nat.nth Nat.Prime (m-1) + Nat.nth Nat.Prime (201001-1)) }) ∧
    (803476 ∈ { m : ℕ | 0 < m ∧ (m+400000) ∣
      (Nat.nth Nat.Prime (m-1) + Nat.nth Nat.Prime (400000-1)) }) := by
  have pv (n k : ℕ) (rank : Nat.count Nat.Prime n = k) (prime : n.Prime) :
      Nat.nth Nat.Prime k = n := rank ▸ Nat.nth_count prime
  have highPrime : Nat.Prime 5800079 := by norm_num
  have high' : Nat.count Nat.Prime 5800079 = 399999 := by
    change Nat.count Nat.Prime (5800079+1) = 400000 at high
    rw [Nat.count_succ, if_pos highPrime] at high
    omega
  rw [first] at gap
  change (0 < (294281:ℕ) ∧ (294281+201001) ∣
      (Nat.nth Nat.Prime 294280 + Nat.nth Nat.Prime 201000)) ∧
    (0 < (803476:ℕ) ∧ (803476+400000) ∣
      (Nat.nth Nat.Prime 803475 + Nat.nth Nat.Prime 399999))
  rw [pv 4169057 294280 partner (by norm_num), pv 2764891 201000 low (by norm_num),
    pv 12252061 803475 gap (by norm_num), pv 5800079 399999 high' highPrime]
  decide

end PartnerGap

namespace PartnerGap

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem good_take (hits ds : List ℕ) (b k : ℕ) (ok : good hits b ds = true) :
    good hits b (ds.take k) = true := by
  induction ds generalizing b k with
  | nil => simp [good]
  | cons d ds ih =>
    cases k with
    | zero => simp [good]
    | succ k =>
      simp only [good, Bool.and_eq_true] at ok
      simp only [List.take_succ_cons, good, Bool.and_eq_true]
      exact ⟨ok.1, ih (b+1) k ok.2⟩

private def rankAt (ds : List ℕ) (b a z : ℕ) : ℕ := a+(ds.take (z-b)).count 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rankAt_sound (hits ds : List ℕ) (b a z : ℕ)
    (hp : ∀ p ∈ hits, Nat.Prime p) (ok : good hits b ds = true)
    (low : b ≤ z) (high : z ≤ b+ds.length) (anchor : Nat.count Nat.Prime b = a) :
    rankAt ds b a z = Nat.count Nat.Prime z := by
  have h := certify hits (ds.take (z-b)) b hp (good_take hits ds b (z-b) ok)
  have len : (ds.take (z-b)).length = z-b := by rw [List.length_take, min_eq_left (by omega)]
  rw [len, show b+(z-b) = z by omega, anchor] at h
  exact h.symm

private def rowOK (nPr mPr nDs mDs : List ℕ) (nb na mb ma : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n,s,m,x) := r
  decide (0 < m ∧ nb ≤ s ∧ s ≤ nb+nDs.length ∧ mb ≤ x ∧ x ≤ mb+mDs.length ∧
    s ∈ nPr ∧ x ∈ mPr ∧ rankAt nDs nb na s = n-1 ∧ rankAt mDs mb ma x = m-1 ∧ (x+s)%(m+n)=0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rowOK_sound (nPr mPr nDs mDs : List ℕ) (nb na mb ma : ℕ)
    (pn : ∀ p ∈ nPr, Nat.Prime p) (pm : ∀ p ∈ mPr, Nat.Prime p)
    (gn : good nPr nb nDs = true) (gm : good mPr mb mDs = true)
    (an : Nat.count Nat.Prime nb = na) (am : Nat.count Nat.Prime mb = ma)
    (n s m x : ℕ) (checked : rowOK nPr mPr nDs mDs nb na mb ma (n,s,m,x) = true) :
    0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) := by
  obtain ⟨mp,slo,shi,xlo,xhi,sp,xp,nr,mr,div⟩ := of_decide_eq_true checked
  have ca := rankAt_sound nPr nDs nb na s pn gn slo shi an
  have cb := rankAt_sound mPr mDs mb ma x pm gm xlo xhi am
  have a : Nat.nth Nat.Prime (n-1) = s := (ca.symm.trans nr) ▸ Nat.nth_count (pn s sp)
  have b : Nat.nth Nat.Prime (m-1) = x := (cb.symm.trans mr) ▸ Nat.nth_count (pm x xp)
  rw [a,b]
  exact ⟨mp,Nat.dvd_of_mod_eq_zero div⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem good_append (hits xs ys : List ℕ) (b : ℕ)
    (left : good hits b xs = true) (right : good hits (b+xs.length) ys = true) :
    good hits b (xs++ys) = true := by
  induction xs generalizing b with
  | nil => simpa using right
  | cons d xs ih =>
    simp only [good, Bool.and_eq_true] at left
    simp only [List.cons_append, good, Bool.and_eq_true]
    refine ⟨left.1, ih (b+1) left.2 ?_⟩
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using right

private def inputPr : List ℕ := [2764891,2764901,2764903,2764907,2764913,2764933,2764939,2764967,2765039,2765053,2765093,2765099,2765117,2765123,2765131,2765143,2765173,2765177,2765183,2765197,2765207,2765209,2765219,2765227,2765233,2765239,2765251,2765281,2765297,2765299,2765303,2765309,2765333,2765351,2765363,2765369,2765383,2765387,2765419,2765429,2765437,2765453,2765461,2765471,2765473,2765513,2765519,2765531,2765551,2765579,2765591,2765597,2765617,2765641,2765671,2765677,2765689,2765731,2765753,2765767,2765771,2765779,2765783,2765797,2765813,2765821,2765831,2765837,2765839,2765857,2765863,2765879,2765891,2765921,2765927,2765929,2765941,2765953,2765969,2765977,2766007,2766013,2766059,2766109,2766119,2766131,2766151,2766163,2766193,2766199,2766217,2766227,2766251,2766259,2766263,2766277,2766287,2766293,2766301,2766317,2766329,2766331,2766341,2766349,2766367,2766389,2766431,2766487,2766493,2766521,2766539,2766551,2766581,2766583,2766593,2766611,2766623,2766637,2766649,2766661,2766667,2766671,2766677,2766679,2766691,2766713,2766727,2766737]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPr_sound : ∀ p ∈ inputPr, Nat.Prime p := by
  apply primes_of_checks
  unfold inputPr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl
private def inputSegment0 : List ℕ := [0,2,3,2,5,2,17,2,3,2,0,2,0,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,263,2,31,2,3,2,5,2,11,2,3,2,13,2,0,2,3,2,7,2,0,2,3,2,43,2,5,2,3,2,11,2,7,2,3,2,5,2,13,2,3,2,151,2,47,2,3,2,0,2,163,2,3,2,37,2,5,2,3,2,7,2,419,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified0 : good inputPr 2764891 inputSegment0 = true := by decide +kernel
private def inputSegment1 : List ℕ := [107,2,3,2,23,2,7,2,3,2,113,2,17,2,3,2,109,2,5,2,3,2,13,2,233,2,3,2,5,2,131,2,3,2,7,2,67,2,3,2,1481,2,43,2,3,2,17,2,5,2,3,2,0,2,293,2,3,2,5,2,37,2,3,2,19,2,0,2,3,2,47,2,11,2,3,2,7,2,5,2,3,2,61,2,137,2,3,2,5,2,7,2,3,2,11,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified1 : good inputPr 2764987 inputSegment1 = true := by decide +kernel
private def inputSegment2 : List ℕ := [23,2,3,2,13,2,19,2,3,2,0,2,5,2,3,2,0,2,17,2,3,2,5,2,31,2,3,2,193,2,13,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,23,2,0,2,3,2,5,2,181,2,3,2,89,2,0,2,3,2,7,2,307,2,3,2,59,2,5,2,3,2,593,2,7,2,3,2,5,2,73,2,3,2,127,2,0,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified2 : good inputPr 2765083 inputSegment2 = true := by decide +kernel
private def inputSegment3 : List ℕ := [29,2,3,2,0,2,5,2,3,2,7,2,11,2,3,2,5,2,0,2,3,2,43,2,7,2,3,2,0,2,0,2,3,2,11,2,5,2,3,2,0,2,23,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,17,2,0,2,3,2,13,2,5,2,3,2,409,2,0,2,3,2,5,2,11,2,3,2,439,2,151,2,3,2,23,2,13,2,3,2,7,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified3 : good inputPr 2765179 inputSegment3 = true := by decide +kernel
private def inputSegment4 : List ℕ := [5,2,3,2,11,2,0,2,3,2,5,2,7,2,3,2,67,2,31,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,0,2,83,2,3,2,5,2,19,2,3,2,13,2,11,2,3,2,41,2,7,2,3,2,0,2,5,2,3,2,17,2,1033,2,3,2,5,2,13,2,3,2,0,2,29,2,3,2,7,2,23,2,3,2,0,2,5,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified4 : good inputPr 2765275 inputSegment4 = true := by decide +kernel
private def inputSegment5 : List ℕ := [7,2,3,2,5,2,359,2,3,2,53,2,0,2,3,2,0,2,11,2,3,2,19,2,5,2,3,2,7,2,389,2,3,2,5,2,17,2,3,2,11,2,7,2,3,2,31,2,0,2,3,2,223,2,5,2,3,2,0,2,19,2,3,2,5,2,0,2,3,2,7,2,907,2,3,2,103,2,113,2,3,2,0,2,5,2,3,2,43,2,0,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified5 : good inputPr 2765371 inputSegment5 = true := by decide +kernel
private def inputSegment6 : List ℕ := [683,2,3,2,0,2,0,2,3,2,11,2,31,2,3,2,7,2,5,2,3,2,191,2,37,2,3,2,5,2,7,2,3,2,1583,2,13,2,3,2,19,2,17,2,3,2,0,2,5,2,3,2,0,2,11,2,3,2,5,2,29,2,3,2,0,2,1657,2,3,2,1097,2,7,2,3,2,11,2,5,2,3,2,421,2,0,2,3,2,5,2,61,2,3,2,577,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified6 : good inputPr 2765467 inputSegment6 = true := by decide +kernel
private def inputSegment7 : List ℕ := [379,2,3,2,7,2,1663,2,3,2,41,2,5,2,3,2,0,2,7,2,3,2,5,2,11,2,3,2,0,2,53,2,3,2,0,2,941,2,3,2,31,2,5,2,3,2,7,2,17,2,3,2,5,2,0,2,3,2,19,2,7,2,3,2,293,2,107,2,3,2,13,2,5,2,3,2,37,2,0,2,3,2,5,2,1607,2,3,2,7,2,11,2,3,2,109,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified7 : good inputPr 2765563 inputSegment7 = true := by decide +kernel
private def inputSegment8 : List ℕ := [13,2,3,2,71,2,5,2,3,2,1009,2,0,2,3,2,5,2,0,2,3,2,23,2,101,2,3,2,167,2,0,2,3,2,7,2,5,2,3,2,53,2,29,2,3,2,5,2,7,2,3,2,13,2,17,2,3,2,43,2,11,2,3,2,311,2,5,2,3,2,179,2,0,2,3,2,5,2,13,2,3,2,11,2,59,2,3,2,17,2,7,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified8 : good inputPr 2765659 inputSegment8 = true := by decide +kernel
private def inputSegment9 : List ℕ := [5,2,3,2,29,2,97,2,3,2,5,2,0,2,3,2,0,2,19,2,3,2,7,2,0,2,3,2,0,2,5,2,3,2,13,2,7,2,3,2,5,2,0,2,3,2,61,2,43,2,3,2,11,2,47,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,67,2,3,2,0,2,7,2,3,2,0,2,0,2,3,2,107,2,5,2,3,2,17,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified9 : good inputPr 2765755 inputSegment9 = true := by decide +kernel
private def inputSegment10 : List ℕ := [11,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,13,2,79,2,3,2,11,2,5,2,3,2,0,2,991,2,3,2,5,2,19,2,3,2,0,2,13,2,3,2,73,2,397,2,3,2,7,2,5,2,3,2,569,2,23,2,3,2,5,2,7,2,3,2,0,2,61,2,3,2,0,2,0,2,3,2,29,2,5,2,3,2,11,2,0,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified10 : good inputPr 2765851 inputSegment10 = true := by decide +kernel
private def inputSegment11 : List ℕ := [71,2,3,2,17,2,0,2,3,2,23,2,7,2,3,2,19,2,5,2,3,2,0,2,13,2,3,2,5,2,0,2,3,2,313,2,11,2,3,2,7,2,521,2,3,2,719,2,5,2,3,2,211,2,7,2,3,2,5,2,0,2,3,2,617,2,0,2,3,2,53,2,17,2,3,2,13,2,5,2,3,2,7,2,89,2,3,2,5,2,31,2,3,2,467,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified11 : good inputPr 2765947 inputSegment11 = true := by decide +kernel
private def inputSegment12 : List ℕ := [7,2,3,2,1153,2,11,2,3,2,17,2,5,2,3,2,0,2,43,2,3,2,5,2,409,2,3,2,7,2,691,2,3,2,19,2,367,2,3,2,37,2,5,2,3,2,71,2,47,2,3,2,5,2,59,2,3,2,13,2,823,2,3,2,29,2,0,2,3,2,7,2,5,2,3,2,0,2,17,2,3,2,5,2,7,2,3,2,0,2,541,2,3,2,11,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified12 : good inputPr 2766043 inputSegment12 = true := by decide +kernel
private def inputSegment13 : List ℕ := [439,2,3,2,1381,2,5,2,3,2,97,2,0,2,3,2,5,2,37,2,3,2,31,2,0,2,3,2,61,2,7,2,3,2,1031,2,5,2,3,2,13,2,11,2,3,2,5,2,23,2,3,2,19,2,0,2,3,2,7,2,0,2,3,2,11,2,5,2,3,2,89,2,7,2,3,2,5,2,0,2,3,2,457,2,17,2,3,2,0,2,19,2,3,2,23,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified13 : good inputPr 2766139 inputSegment13 = true := by decide +kernel
private def inputSegment14 : List ℕ := [5,2,3,2,7,2,1217,2,3,2,5,2,11,2,3,2,0,2,7,2,3,2,13,2,0,2,3,2,0,2,5,2,3,2,11,2,103,2,3,2,5,2,0,2,3,2,7,2,13,2,3,2,0,2,61,2,3,2,0,2,5,2,3,2,199,2,0,2,3,2,5,2,83,2,3,2,41,2,11,2,3,2,0,2,43,2,3,2,7,2,5,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified14 : good inputPr 2766235 inputSegment14 = true := by decide +kernel
private def inputSegment15 : List ℕ := [0,2,3,2,5,2,7,2,3,2,0,2,19,2,3,2,31,2,0,2,3,2,113,2,5,2,3,2,17,2,13,2,3,2,5,2,0,2,3,2,23,2,47,2,3,2,307,2,7,2,3,2,1093,2,5,2,3,2,0,2,421,2,3,2,5,2,29,2,3,2,11,2,601,2,3,2,7,2,31,2,3,2,13,2,5,2,3,2,19,2,7,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified15 : good inputPr 2766331 inputSegment15 = true := by decide +kernel
private def inputSegment16 : List ℕ := [17,2,3,2,0,2,337,2,3,2,433,2,13,2,3,2,173,2,5,2,3,2,7,2,59,2,3,2,5,2,19,2,3,2,17,2,7,2,3,2,11,2,613,2,3,2,83,2,5,2,3,2,1229,2,73,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,67,2,401,2,3,2,1013,2,5,2,3,2,23,2,11,2,3,2,5,2,13,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified16 : good inputPr 2766427 inputSegment16 = true := by decide +kernel
private def inputSegment17 : List ℕ := [349,2,3,2,37,2,17,2,3,2,7,2,5,2,3,2,0,2,373,2,3,2,5,2,7,2,3,2,0,2,887,2,3,2,41,2,953,2,3,2,17,2,5,2,3,2,13,2,19,2,3,2,5,2,11,2,3,2,0,2,0,2,3,2,967,2,7,2,3,2,0,2,5,2,3,2,11,2,23,2,3,2,5,2,313,2,3,2,0,2,1291,2,3,2,7,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified17 : good inputPr 2766523 inputSegment17 = true := by decide +kernel
private def inputSegment18 : List ℕ := [557,2,3,2,0,2,5,2,3,2,29,2,7,2,3,2,5,2,0,2,3,2,1511,2,11,2,3,2,13,2,0,2,3,2,53,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,0,2,0,2,3,2,103,2,5,2,3,2,167,2,0,2,3,2,5,2,199,2,3,2,7,2,673,2,3,2,911,2,11,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified18 : good inputPr 2766619 inputSegment18 = true := by decide +kernel
private def inputSegment19 : List ℕ := [5,2,3,2,31,2,41,2,3,2,5,2,0,2,3,2,11,2,17,2,3,2,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified19 : good inputPr 2766715 inputSegment19 = true := by decide +kernel
private def inputSuffix19 := inputSegment19
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood19 : good inputPr 2766715 inputSuffix19 = true :=
  inputVerified19
private def inputSuffix18 := inputSegment18 ++ inputSuffix19
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood18 : good inputPr 2766619 inputSuffix18 = true :=
  good_append inputPr inputSegment18 inputSuffix19 2766619 inputVerified18 inputGood19
private def inputSuffix17 := inputSegment17 ++ inputSuffix18
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood17 : good inputPr 2766523 inputSuffix17 = true :=
  good_append inputPr inputSegment17 inputSuffix18 2766523 inputVerified17 inputGood18
private def inputSuffix16 := inputSegment16 ++ inputSuffix17
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood16 : good inputPr 2766427 inputSuffix16 = true :=
  good_append inputPr inputSegment16 inputSuffix17 2766427 inputVerified16 inputGood17
private def inputSuffix15 := inputSegment15 ++ inputSuffix16
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood15 : good inputPr 2766331 inputSuffix15 = true :=
  good_append inputPr inputSegment15 inputSuffix16 2766331 inputVerified15 inputGood16
private def inputSuffix14 := inputSegment14 ++ inputSuffix15
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood14 : good inputPr 2766235 inputSuffix14 = true :=
  good_append inputPr inputSegment14 inputSuffix15 2766235 inputVerified14 inputGood15
private def inputSuffix13 := inputSegment13 ++ inputSuffix14
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood13 : good inputPr 2766139 inputSuffix13 = true :=
  good_append inputPr inputSegment13 inputSuffix14 2766139 inputVerified13 inputGood14
private def inputSuffix12 := inputSegment12 ++ inputSuffix13
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood12 : good inputPr 2766043 inputSuffix12 = true :=
  good_append inputPr inputSegment12 inputSuffix13 2766043 inputVerified12 inputGood13
private def inputSuffix11 := inputSegment11 ++ inputSuffix12
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood11 : good inputPr 2765947 inputSuffix11 = true :=
  good_append inputPr inputSegment11 inputSuffix12 2765947 inputVerified11 inputGood12
private def inputSuffix10 := inputSegment10 ++ inputSuffix11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood10 : good inputPr 2765851 inputSuffix10 = true :=
  good_append inputPr inputSegment10 inputSuffix11 2765851 inputVerified10 inputGood11
private def inputSuffix9 := inputSegment9 ++ inputSuffix10
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood9 : good inputPr 2765755 inputSuffix9 = true :=
  good_append inputPr inputSegment9 inputSuffix10 2765755 inputVerified9 inputGood10
private def inputSuffix8 := inputSegment8 ++ inputSuffix9
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood8 : good inputPr 2765659 inputSuffix8 = true :=
  good_append inputPr inputSegment8 inputSuffix9 2765659 inputVerified8 inputGood9
private def inputSuffix7 := inputSegment7 ++ inputSuffix8
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood7 : good inputPr 2765563 inputSuffix7 = true :=
  good_append inputPr inputSegment7 inputSuffix8 2765563 inputVerified7 inputGood8
private def inputSuffix6 := inputSegment6 ++ inputSuffix7
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood6 : good inputPr 2765467 inputSuffix6 = true :=
  good_append inputPr inputSegment6 inputSuffix7 2765467 inputVerified6 inputGood7
private def inputSuffix5 := inputSegment5 ++ inputSuffix6
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood5 : good inputPr 2765371 inputSuffix5 = true :=
  good_append inputPr inputSegment5 inputSuffix6 2765371 inputVerified5 inputGood6
private def inputSuffix4 := inputSegment4 ++ inputSuffix5
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood4 : good inputPr 2765275 inputSuffix4 = true :=
  good_append inputPr inputSegment4 inputSuffix5 2765275 inputVerified4 inputGood5
private def inputSuffix3 := inputSegment3 ++ inputSuffix4
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood3 : good inputPr 2765179 inputSuffix3 = true :=
  good_append inputPr inputSegment3 inputSuffix4 2765179 inputVerified3 inputGood4
private def inputSuffix2 := inputSegment2 ++ inputSuffix3
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood2 : good inputPr 2765083 inputSuffix2 = true :=
  good_append inputPr inputSegment2 inputSuffix3 2765083 inputVerified2 inputGood3
private def inputSuffix1 := inputSegment1 ++ inputSuffix2
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood1 : good inputPr 2764987 inputSuffix1 = true :=
  good_append inputPr inputSegment1 inputSuffix2 2764987 inputVerified1 inputGood2
private def inputSuffix0 := inputSegment0 ++ inputSuffix1
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood0 : good inputPr 2764891 inputSuffix0 = true :=
  good_append inputPr inputSegment0 inputSuffix1 2764891 inputVerified0 inputGood1
private def partnerPr : List ℕ := [4168831,4168861,4168883,4168889,4168891,4168933,4168939,4168943,4168951,4168981,4168987,4169057,4169083,4169093,4169101,4169119,4169129,4169147,4169161,4169171,4169177,4169203,4169213,4169251,4169257,4169273,4169281,4169293,4169299,4169327,4169329,4169387,4169393,4169401,4169423,4169441,4169443,4169453,4169491,4169497,4169513,4169521,4169527,4169549,4169551,4169579,4169597,4169603,4169609,4169621,4169623,4169651,4169653,4169657,4169663,4169677,4169689,4169713,4169719,4169723,4169729,4169731,4169747,4169771,4169783,4169807,4169821,4169827,4169849,4169909,4169929,4169941,4169951,4169953]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPr_sound : ∀ p ∈ partnerPr, Nat.Prime p := by
  apply primes_of_checks
  unfold partnerPr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl
private def partnerSegment0 : List ℕ := [0,2,3,2,5,2,29,2,3,2,83,2,7,2,3,2,19,2,31,2,3,2,13,2,5,2,3,2,17,2,0,2,3,2,5,2,317,2,3,2,7,2,283,2,3,2,239,2,11,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,397,2,3,2,11,2,983,2,3,2,71,2,79,2,3,2,7,2,5,2,3,2,1609,2,41,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified0 : good partnerPr 4168831 partnerSegment0 = true := by decide +kernel
private def partnerSegment1 : List ℕ := [7,2,3,2,13,2,0,2,3,2,409,2,0,2,3,2,0,2,5,2,3,2,1973,2,0,2,3,2,5,2,13,2,3,2,17,2,97,2,3,2,11,2,7,2,3,2,31,2,5,2,3,2,43,2,0,2,3,2,5,2,0,2,3,2,839,2,193,2,3,2,7,2,19,2,3,2,23,2,5,2,3,2,13,2,7,2,3,2,5,2,631,2,3,2,373,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified1 : good partnerPr 4168927 partnerSegment1 = true := by decide +kernel
private def partnerSegment2 : List ℕ := [1889,2,3,2,89,2,17,2,3,2,11,2,5,2,3,2,7,2,47,2,3,2,5,2,137,2,3,2,163,2,7,2,3,2,0,2,241,2,3,2,17,2,5,2,3,2,29,2,1787,2,3,2,5,2,11,2,3,2,7,2,0,2,3,2,13,2,179,2,3,2,0,2,5,2,3,2,11,2,0,2,3,2,5,2,797,2,3,2,197,2,13,2,3,2,59,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified2 : good partnerPr 4169023 partnerSegment2 = true := by decide +kernel
private def partnerSegment3 : List ℕ := [0,2,3,2,7,2,5,2,3,2,0,2,17,2,3,2,5,2,7,2,3,2,23,2,11,2,3,2,0,2,211,2,3,2,863,2,5,2,3,2,31,2,0,2,3,2,5,2,41,2,3,2,0,2,83,2,3,2,0,2,7,2,3,2,439,2,5,2,3,2,19,2,13,2,3,2,5,2,37,2,3,2,1823,2,0,2,3,2,7,2,11,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified3 : good partnerPr 4169119 partnerSegment3 = true := by decide +kernel
private def partnerSegment4 : List ℕ := [5,2,3,2,509,2,7,2,3,2,5,2,19,2,3,2,11,2,17,2,3,2,43,2,1381,2,3,2,13,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,151,2,7,2,3,2,17,2,13,2,3,2,0,2,5,2,3,2,23,2,0,2,3,2,5,2,1951,2,3,2,7,2,0,2,3,2,11,2,0,2,3,2,19,2,5,2,3,2,227,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified4 : good partnerPr 4169215 partnerSegment4 = true := by decide +kernel
private def partnerSegment5 : List ℕ := [257,2,3,2,5,2,1051,2,3,2,13,2,43,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,83,2,11,2,3,2,5,2,7,2,3,2,53,2,59,2,3,2,433,2,29,2,3,2,11,2,5,2,3,2,17,2,23,2,3,2,5,2,163,2,3,2,101,2,79,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,13,2,0,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified5 : good partnerPr 4169311 partnerSegment5 = true := by decide +kernel
private def partnerSegment6 : List ℕ := [11,2,3,2,61,2,41,2,3,2,7,2,37,2,3,2,0,2,5,2,3,2,11,2,7,2,3,2,5,2,17,2,3,2,0,2,0,2,3,2,179,2,157,2,3,2,0,2,5,2,3,2,7,2,587,2,3,2,5,2,149,2,3,2,17,2,7,2,3,2,13,2,907,2,3,2,607,2,5,2,3,2,167,2,0,2,3,2,5,2,0,2,3,2,7,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified6 : good partnerPr 4169407 partnerSegment6 = true := by decide +kernel
private def partnerSegment7 : List ℕ := [13,2,3,2,1039,2,23,2,3,2,0,2,5,2,3,2,761,2,0,2,3,2,5,2,0,2,3,2,19,2,29,2,3,2,127,2,11,2,3,2,7,2,5,2,3,2,0,2,0,2,3,2,5,2,7,2,3,2,11,2,53,2,3,2,37,2,19,2,3,2,17,2,5,2,3,2,0,2,13,2,3,2,5,2,113,2,3,2,29,2,31,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified7 : good partnerPr 4169503 partnerSegment7 = true := by decide +kernel
private def partnerSegment8 : List ℕ := [7,2,3,2,0,2,5,2,3,2,0,2,67,2,3,2,5,2,71,2,3,2,0,2,0,2,3,2,7,2,709,2,3,2,13,2,5,2,3,2,599,2,7,2,3,2,5,2,23,2,3,2,0,2,0,2,3,2,0,2,13,2,3,2,0,2,5,2,3,2,7,2,11,2,3,2,5,2,0,2,3,2,277,2,7,2,3,2,73,2,0,2,3,2,11,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified8 : good partnerPr 4169599 partnerSegment8 = true := by decide +kernel
private def partnerSegment9 : List ℕ := [5,2,3,2,47,2,337,2,3,2,5,2,29,2,3,2,7,2,0,2,3,2,31,2,0,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,11,2,3,2,41,2,17,2,3,2,0,2,103,2,3,2,7,2,5,2,3,2,11,2,1117,2,3,2,5,2,7,2,3,2,0,2,881,2,3,2,17,2,31,2,3,2,0,2,5,2,3,2,13,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified9 : good partnerPr 4169695 partnerSegment9 = true := by decide +kernel
private def partnerSegment10 : List ℕ := [127,2,3,2,5,2,19,2,3,2,1373,2,11,2,3,2,0,2,7,2,3,2,113,2,5,2,3,2,173,2,0,2,3,2,5,2,0,2,3,2,23,2,73,2,3,2,7,2,43,2,3,2,467,2,5,2,3,2,0,2,7,2,3,2,5,2,79,2,3,2,131,2,37,2,3,2,13,2,11,2,3,2,19,2,5,2,3,2,7,2,29,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified10 : good partnerPr 4169791 partnerSegment10 = true := by decide +kernel
private def partnerSegment11 : List ℕ := [47,2,3,2,11,2,7,2,3,2,107,2,61,2,3,2,31,2,5,2,3,2,0,2,19,2,3,2,5,2,89,2,3,2,7,2,23,2,3,2,1237,2,0,2,3,2,97,2,5,2,3,2,29,2,0,2,3,2,5,2,17,2,3,2,0,2,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified11 : good partnerPr 4169887 partnerSegment11 = true := by decide +kernel
private def partnerSuffix11 := partnerSegment11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood11 : good partnerPr 4169887 partnerSuffix11 = true :=
  partnerVerified11
private def partnerSuffix10 := partnerSegment10 ++ partnerSuffix11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood10 : good partnerPr 4169791 partnerSuffix10 = true :=
  good_append partnerPr partnerSegment10 partnerSuffix11 4169791 partnerVerified10 partnerGood11
private def partnerSuffix9 := partnerSegment9 ++ partnerSuffix10
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood9 : good partnerPr 4169695 partnerSuffix9 = true :=
  good_append partnerPr partnerSegment9 partnerSuffix10 4169695 partnerVerified9 partnerGood10
private def partnerSuffix8 := partnerSegment8 ++ partnerSuffix9
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood8 : good partnerPr 4169599 partnerSuffix8 = true :=
  good_append partnerPr partnerSegment8 partnerSuffix9 4169599 partnerVerified8 partnerGood9
private def partnerSuffix7 := partnerSegment7 ++ partnerSuffix8
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood7 : good partnerPr 4169503 partnerSuffix7 = true :=
  good_append partnerPr partnerSegment7 partnerSuffix8 4169503 partnerVerified7 partnerGood8
private def partnerSuffix6 := partnerSegment6 ++ partnerSuffix7
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood6 : good partnerPr 4169407 partnerSuffix6 = true :=
  good_append partnerPr partnerSegment6 partnerSuffix7 4169407 partnerVerified6 partnerGood7
private def partnerSuffix5 := partnerSegment5 ++ partnerSuffix6
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood5 : good partnerPr 4169311 partnerSuffix5 = true :=
  good_append partnerPr partnerSegment5 partnerSuffix6 4169311 partnerVerified5 partnerGood6
private def partnerSuffix4 := partnerSegment4 ++ partnerSuffix5
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood4 : good partnerPr 4169215 partnerSuffix4 = true :=
  good_append partnerPr partnerSegment4 partnerSuffix5 4169215 partnerVerified4 partnerGood5
private def partnerSuffix3 := partnerSegment3 ++ partnerSuffix4
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood3 : good partnerPr 4169119 partnerSuffix3 = true :=
  good_append partnerPr partnerSegment3 partnerSuffix4 4169119 partnerVerified3 partnerGood4
private def partnerSuffix2 := partnerSegment2 ++ partnerSuffix3
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood2 : good partnerPr 4169023 partnerSuffix2 = true :=
  good_append partnerPr partnerSegment2 partnerSuffix3 4169023 partnerVerified2 partnerGood3
private def partnerSuffix1 := partnerSegment1 ++ partnerSuffix2
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood1 : good partnerPr 4168927 partnerSuffix1 = true :=
  good_append partnerPr partnerSegment1 partnerSuffix2 4168927 partnerVerified1 partnerGood2
private def partnerSuffix0 := partnerSegment0 ++ partnerSuffix1
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood0 : good partnerPr 4168831 partnerSuffix0 = true :=
  good_append partnerPr partnerSegment0 partnerSuffix1 4168831 partnerVerified0 partnerGood1
private def portion0 : List (ℕ × ℕ × ℕ × ℕ) := [(201001,2764891,294281,4169057),(201002,2764901,294298,4169299),(201004,2764907,294293,4169251),(201005,2764913,294318,4169609)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK0 : portion0.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion1 : List (ℕ × ℕ × ℕ × ℕ) := [(201006,2764933,294343,4169953),(201007,2764939,294303,4169401),(201008,2764967,294322,4169653),(201013,2765117,294277,4168943)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK1 : portion1.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion2 : List (ℕ × ℕ × ℕ × ℕ) := [(201017,2765173,294277,4168943),(201018,2765177,294272,4168883),(201019,2765183,294275,4168933),(201020,2765197,294275,4168933)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK2 : portion2.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion3 : List (ℕ × ℕ × ℕ × ℕ) := [(201022,2765209,294332,4169747),(201024,2765227,294330,4169729),(201025,2765233,294290,4169177),(201026,2765239,294284,4169101)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK3 : portion3.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion4 : List (ℕ × ℕ × ℕ × ℕ) := [(201027,2765251,294298,4169299),(201029,2765297,294330,4169729),(201031,2765303,294283,4169093),(201033,2765333,294285,4169119)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK4 : portion4.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion5 : List (ℕ × ℕ × ℕ × ℕ) := [(201034,2765351,294284,4169101),(201035,2765363,294298,4169299),(201036,2765369,294282,4169083),(201037,2765383,294282,4169083)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK5 : portion5.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion6 : List (ℕ × ℕ × ℕ × ℕ) := [(201038,2765387,294322,4169653),(201039,2765419,294298,4169299),(201040,2765429,294283,4169093),(201041,2765437,294296,4169281)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK6 : portion6.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion7 : List (ℕ × ℕ × ℕ × ℕ) := [(201042,2765453,294282,4169083),(201043,2765461,294294,4169257),(201044,2765471,294322,4169653),(201045,2765473,294318,4169609)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK7 : portion7.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion8 : List (ℕ × ℕ × ℕ × ℕ) := [(201046,2765513,294283,4169093),(201048,2765531,294294,4169257),(201049,2765551,294282,4169083),(201051,2765591,294281,4169057)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK8 : portion8.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion9 : List (ℕ × ℕ × ℕ × ℕ) := [(201052,2765597,294283,4169093),(201053,2765617,294284,4169101),(201055,2765671,294332,4169747),(201056,2765677,294334,4169783)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK9 : portion9.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion10 : List (ℕ × ℕ × ℕ × ℕ) := [(201057,2765689,294330,4169729),(201061,2765771,294275,4168933),(201063,2765783,294332,4169747),(201064,2765797,294332,4169747)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK10 : portion10.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion11 : List (ℕ × ℕ × ℕ × ℕ) := [(201065,2765813,294331,4169731),(201067,2765831,294334,4169783),(201069,2765839,294298,4169299),(201070,2765857,294281,4169057)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK11 : portion11.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion12 : List (ℕ × ℕ × ℕ × ℕ) := [(201071,2765863,294283,4169093),(201072,2765879,294285,4169119),(201073,2765891,294283,4169093),(201075,2765927,294281,4169057)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK12 : portion12.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion13 : List (ℕ × ℕ × ℕ × ℕ) := [(201076,2765929,294282,4169083),(201077,2765941,294296,4169281),(201079,2765969,294296,4169281),(201080,2765977,294295,4169273)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK13 : portion13.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion14 : List (ℕ × ℕ × ℕ × ℕ) := [(201081,2766007,294298,4169299),(201082,2766013,294282,4169083),(201084,2766109,294271,4168861),(201087,2766151,294271,4168861)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK14 : portion14.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion15 : List (ℕ × ℕ × ℕ × ℕ) := [(201093,2766251,294270,4168831),(201095,2766263,294271,4168861),(201096,2766277,294271,4168861),(201100,2766317,294275,4168933)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK15 : portion15.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion16 : List (ℕ × ℕ × ℕ × ℕ) := [(201102,2766331,294331,4169731),(201104,2766349,294334,4169783),(201107,2766431,294271,4168861),(201125,2766691,294278,4168951)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK16 : portion16.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion17 : List (ℕ × ℕ × ℕ × ℕ) := [(201126,2766713,294270,4168831),(201127,2766727,294270,4168831),(201128,2766737,294274,4168891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK17 : portion17.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def verifiedRows : List (ℕ × ℕ × ℕ × ℕ) := portion0 ++ portion1 ++ portion2 ++ portion3 ++ portion4 ++ portion5 ++ portion6 ++ portion7 ++ portion8 ++ portion9 ++ portion10 ++ portion11 ++ portion12 ++ portion13 ++ portion14 ++ portion15 ++ portion16 ++ portion17
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rows_checked : verifiedRows.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by
  simp only [verifiedRows, List.all_append, portionOK0, portionOK1, portionOK2, portionOK3, portionOK4, portionOK5, portionOK6, portionOK7, portionOK8, portionOK9, portionOK10, portionOK11, portionOK12, portionOK13, portionOK14, portionOK15, portionOK16, portionOK17, Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem near_interval_witnesses (start : Nat.count Nat.Prime 2764891 = 201000)
    (pivot : Nat.count Nat.Prime 4169057 = 294280) :
    ∀ r ∈ verifiedRows, 0 < r.2.2.1 ∧ (r.2.2.1+r.1) ∣
      (Nat.nth Nat.Prime (r.2.2.1-1)+Nat.nth Nat.Prime (r.1-1)) := by
  have extra := certify partnerPr (partnerSuffix0.take 226) 4168831 partnerPr_sound
    (good_take partnerPr partnerSuffix0 4168831 226 partnerGood0)
  have len : (partnerSuffix0.take 226).length = 226 := by decide +kernel
  have num : (partnerSuffix0.take 226).count 0 = 11 := by decide +kernel
  rw [len,num] at extra
  change Nat.count Nat.Prime 4169057 = Nat.count Nat.Prime 4168831 + 11 at extra
  rw [pivot] at extra
  have anchor : Nat.count Nat.Prime 4168831 = 294269 := by omega
  rintro ⟨n,s,m,x⟩ mem
  exact rowOK_sound inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269
    inputPr_sound partnerPr_sound inputGood0 partnerGood0 start anchor n s m x
    (List.all_eq_true.mp rows_checked (n,s,m,x) mem)

end PartnerGap

private def extendAt (base : List ℕ) (x measured : ℕ) : List ℕ → ℕ
  | [] => measured
  | p :: ps => if x = 0 then 0 else if x ≤ p then 1 else
      extendAt base x measured ps - aboveWheel (ps++base) (x/p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem extendAt_sound (base ps : List ℕ) (x measured : ℕ) (checked : aboveWheel base x = measured) :
    extendAt base x measured ps = aboveWheel (ps++base) x := by
  induction ps with
  | nil => simpa [extendAt] using checked.symm
  | cons p ps ih => simp only [List.cons_append, extendAt, aboveWheel, ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed4 : aboveWheel cut4 80488326 = 18397331 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed5 : aboveWheel cut5 80488326 = 16724846 :=
  addPrime (p:=11) (q:=7317120) (prior:=18397331) (below:=1672485) cut4 (by decide) (by decide) thirdFixed4 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed6 : aboveWheel cut6 80488326 = 15438320 :=
  addPrime (p:=13) (q:=6191409) (prior:=16724846) (below:=1286526) cut5 (by decide) (by decide) thirdFixed5 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed7 : aboveWheel cut7 80488326 = 14530183 :=
  addPrime (p:=17) (q:=4734607) (prior:=15438320) (below:=908137) cut6 (by decide) (by decide) thirdFixed6 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed8 : aboveWheel cut8 80488326 = 13765437 :=
  addPrime (p:=19) (q:=4236227) (prior:=14530183) (below:=764746) cut7 (by decide) (by decide) thirdFixed7 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed9 : aboveWheel cut9 80488326 = 13166939 :=
  addPrime (p:=23) (q:=3499492) (prior:=13765437) (below:=598498) cut8 (by decide) (by decide) thirdFixed8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed10 : aboveWheel cut10 80488326 = 12712904 :=
  addPrime (p:=29) (q:=2775459) (prior:=13166939) (below:=454035) cut9 (by decide) (by decide) thirdFixed9 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed11 : aboveWheel cut11 80488326 = 12302814 :=
  addPrime (p:=31) (q:=2596397) (prior:=12712904) (below:=410090) cut10 (by decide) (by decide) thirdFixed10 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed12 : aboveWheel cut12 80488326 = 11970320 :=
  addPrime (p:=37) (q:=2175360) (prior:=12302814) (below:=332494) cut11 (by decide) (by decide) thirdFixed11 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed13 : aboveWheel cut13 80488326 = 11678379 :=
  addPrime (p:=41) (q:=1963129) (prior:=11970320) (below:=291941) cut12 (by decide) (by decide) thirdFixed12 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed14 : aboveWheel cut14 80488326 = 11406832 :=
  addPrime (p:=43) (q:=1871821) (prior:=11678379) (below:=271547) cut13 (by decide) (by decide) thirdFixed13 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed15 : aboveWheel cut15 80488326 = 11164164 :=
  addPrime (p:=47) (q:=1712517) (prior:=11406832) (below:=242668) cut14 (by decide) (by decide) thirdFixed14 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed16 : aboveWheel cut16 80488326 = 10953516 :=
  addPrime (p:=53) (q:=1518647) (prior:=11164164) (below:=210648) cut15 (by decide) (by decide) thirdFixed15 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed17 : aboveWheel cut17 80488326 = 10767805 :=
  addPrime (p:=59) (q:=1364208) (prior:=10953516) (below:=185711) cut16 (by decide) (by decide) thirdFixed16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed18 : aboveWheel cut18 80488326 = 10591171 :=
  addPrime (p:=61) (q:=1319480) (prior:=10767805) (below:=176634) cut17 (by decide) (by decide) thirdFixed17 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed19 : aboveWheel cut19 80488326 = 10432915 :=
  addPrime (p:=67) (q:=1201318) (prior:=10591171) (below:=158256) cut18 (by decide) (by decide) thirdFixed18 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed20 : aboveWheel cut20 80488326 = 10285739 :=
  addPrime (p:=71) (q:=1133638) (prior:=10432915) (below:=147176) cut19 (by decide) (by decide) thirdFixed19 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed21 : aboveWheel cut21 80488326 = 10144549 :=
  addPrime (p:=73) (q:=1102579) (prior:=10285739) (below:=141190) cut20 (by decide) (by decide) thirdFixed20 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed22 : aboveWheel cut22 80488326 = 10015790 :=
  addPrime (p:=79) (q:=1018839) (prior:=10144549) (below:=128759) cut21 (by decide) (by decide) thirdFixed21 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed23 : aboveWheel cut23 80488326 = 9894736 :=
  addPrime (p:=83) (q:=969738) (prior:=10015790) (below:=121054) cut22 (by decide) (by decide) thirdFixed22 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed24 : aboveWheel cut24 80488326 = 9783164 :=
  addPrime (p:=89) (q:=904363) (prior:=9894736) (below:=111572) cut23 (by decide) (by decide) thirdFixed23 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed25 : aboveWheel cut25 80488326 = 9681927 :=
  addPrime (p:=97) (q:=829776) (prior:=9783164) (below:=101237) cut24 (by decide) (by decide) thirdFixed24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed26 : aboveWheel cut26 80488326 = 9585705 :=
  addPrime (p:=101) (q:=796914) (prior:=9681927) (below:=96222) cut25 (by decide) (by decide) thirdFixed25 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed27 : aboveWheel cut27 80488326 = 9492310 :=
  addPrime (p:=103) (q:=781440) (prior:=9585705) (below:=93395) cut26 (by decide) (by decide) thirdFixed26 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow28 : aboveWheel cut27 752227 = 88984 := by
  have lo : aboveWheel cut20 752227 = 96387 := by decide +kernel
  have hi : extendAt cut20 752227 96387 [103,101,97,89,83,79,73] = 88984 := by decide +kernel
  exact (extendAt_sound cut20 [103,101,97,89,83,79,73] 752227 96387 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed28 : aboveWheel cut28 80488326 = 9403326 :=
  addPrime (p:=107) (q:=752227) (prior:=9492310) (below:=88984) cut27 (by decide) (by decide) thirdFixed27 thirdBelow28 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow29 : aboveWheel cut28 738425 = 86482 := by
  have lo : aboveWheel cut21 738425 = 93358 := by decide +kernel
  have hi : extendAt cut21 738425 93358 [107,103,101,97,89,83,79] = 86482 := by decide +kernel
  exact (extendAt_sound cut21 [107,103,101,97,89,83,79] 738425 93358 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed29 : aboveWheel cut29 80488326 = 9316844 :=
  addPrime (p:=109) (q:=738425) (prior:=9403326) (below:=86482) cut28 (by decide) (by decide) thirdFixed28 thirdBelow29 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow30 : aboveWheel cut29 712286 = 82598 := by
  have lo : aboveWheel cut22 712286 = 88944 := by decide +kernel
  have hi : extendAt cut22 712286 88944 [109,107,103,101,97,89,83] = 82598 := by decide +kernel
  exact (extendAt_sound cut22 [109,107,103,101,97,89,83] 712286 88944 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed30 : aboveWheel cut30 80488326 = 9234246 :=
  addPrime (p:=113) (q:=712286) (prior:=9316844) (below:=82598) cut29 (by decide) (by decide) thirdFixed29 thirdBelow30 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow31 : aboveWheel cut30 633766 = 72708 := by
  have lo : aboveWheel cut22 633766 = 79134 := by decide +kernel
  have hi : extendAt cut22 633766 79134 [113,109,107,103,101,97,89,83] = 72708 := by decide +kernel
  exact (extendAt_sound cut22 [113,109,107,103,101,97,89,83] 633766 79134 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed31 : aboveWheel cut31 80488326 = 9161538 :=
  addPrime (p:=127) (q:=633766) (prior:=9234246) (below:=72708) cut30 (by decide) (by decide) thirdFixed30 thirdBelow31 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow32 : aboveWheel cut31 614414 = 69866 := by
  have lo : aboveWheel cut22 614414 = 76729 := by decide +kernel
  have hi : extendAt cut22 614414 76729 [127,113,109,107,103,101,97,89,83] = 69866 := by decide +kernel
  exact (extendAt_sound cut22 [127,113,109,107,103,101,97,89,83] 614414 76729 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed32 : aboveWheel cut32 80488326 = 9091672 :=
  addPrime (p:=131) (q:=614414) (prior:=9161538) (below:=69866) cut31 (by decide) (by decide) thirdFixed31 thirdBelow32 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow33 : aboveWheel cut32 587506 = 66193 := by
  have lo : aboveWheel cut22 587506 = 73364 := by decide +kernel
  have hi : extendAt cut22 587506 73364 [131,127,113,109,107,103,101,97,89,83] = 66193 := by decide +kernel
  exact (extendAt_sound cut22 [131,127,113,109,107,103,101,97,89,83] 587506 73364 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed33 : aboveWheel cut33 80488326 = 9025479 :=
  addPrime (p:=137) (q:=587506) (prior:=9091672) (below:=66193) cut32 (by decide) (by decide) thirdFixed32 thirdBelow33 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow34 : aboveWheel cut33 579052 = 64679 := by
  have lo : aboveWheel cut23 579052 = 71425 := by decide +kernel
  have hi : extendAt cut23 579052 71425 [137,131,127,113,109,107,103,101,97,89] = 64679 := by decide +kernel
  exact (extendAt_sound cut23 [137,131,127,113,109,107,103,101,97,89] 579052 71425 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed34 : aboveWheel cut34 80488326 = 8960800 :=
  addPrime (p:=139) (q:=579052) (prior:=9025479) (below:=64679) cut33 (by decide) (by decide) thirdFixed33 thirdBelow34 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow35 : aboveWheel cut34 540190 = 59789 := by
  have lo : aboveWheel cut23 540190 = 66632 := by decide +kernel
  have hi : extendAt cut23 540190 66632 [139,137,131,127,113,109,107,103,101,97,89] = 59789 := by decide +kernel
  exact (extendAt_sound cut23 [139,137,131,127,113,109,107,103,101,97,89] 540190 66632 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed35 : aboveWheel cut35 80488326 = 8901011 :=
  addPrime (p:=149) (q:=540190) (prior:=8960800) (below:=59789) cut34 (by decide) (by decide) thirdFixed34 thirdBelow35 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow36 : aboveWheel cut35 533035 = 58522 := by
  have lo : aboveWheel cut23 533035 = 65748 := by decide +kernel
  have hi : extendAt cut23 533035 65748 [149,139,137,131,127,113,109,107,103,101,97,89] = 58522 := by decide +kernel
  exact (extendAt_sound cut23 [149,139,137,131,127,113,109,107,103,101,97,89] 533035 65748 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed36 : aboveWheel cut36 80488326 = 8842489 :=
  addPrime (p:=151) (q:=533035) (prior:=8901011) (below:=58522) cut35 (by decide) (by decide) thirdFixed35 thirdBelow36 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow37 : aboveWheel cut36 512664 = 55797 := by
  have lo : aboveWheel cut23 512664 = 63221 := by decide +kernel
  have hi : extendAt cut23 512664 63221 [151,149,139,137,131,127,113,109,107,103,101,97,89] = 55797 := by decide +kernel
  exact (extendAt_sound cut23 [151,149,139,137,131,127,113,109,107,103,101,97,89] 512664 63221 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed37 : aboveWheel cut37 80488326 = 8786692 :=
  addPrime (p:=157) (q:=512664) (prior:=8842489) (below:=55797) cut36 (by decide) (by decide) thirdFixed36 thirdBelow37 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow38 : aboveWheel cut37 493793 = 53305 := by
  have lo : aboveWheel cut24 493793 = 60177 := by decide +kernel
  have hi : extendAt cut24 493793 60177 [157,151,149,139,137,131,127,113,109,107,103,101,97] = 53305 := by decide +kernel
  exact (extendAt_sound cut24 [157,151,149,139,137,131,127,113,109,107,103,101,97] 493793 60177 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed38 : aboveWheel cut38 80488326 = 8733387 :=
  addPrime (p:=163) (q:=493793) (prior:=8786692) (below:=53305) cut37 (by decide) (by decide) thirdFixed37 thirdBelow38 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow39 : aboveWheel cut38 481966 = 51624 := by
  have lo : aboveWheel cut24 481966 = 58736 := by decide +kernel
  have hi : extendAt cut24 481966 58736 [163,157,151,149,139,137,131,127,113,109,107,103,101,97] = 51624 := by decide +kernel
  exact (extendAt_sound cut24 [163,157,151,149,139,137,131,127,113,109,107,103,101,97] 481966 58736 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed39 : aboveWheel cut39 80488326 = 8681763 :=
  addPrime (p:=167) (q:=481966) (prior:=8733387) (below:=51624) cut38 (by decide) (by decide) thirdFixed38 thirdBelow39 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow40 : aboveWheel cut39 465250 = 49418 := by
  have lo : aboveWheel cut24 465250 = 56680 := by decide +kernel
  have hi : extendAt cut24 465250 56680 [167,163,157,151,149,139,137,131,127,113,109,107,103,101,97] = 49418 := by decide +kernel
  exact (extendAt_sound cut24 [167,163,157,151,149,139,137,131,127,113,109,107,103,101,97] 465250 56680 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed40 : aboveWheel cut40 80488326 = 8632345 :=
  addPrime (p:=173) (q:=465250) (prior:=8681763) (below:=49418) cut39 (by decide) (by decide) thirdFixed39 thirdBelow40 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow41 : aboveWheel cut40 449655 = 47404 := by
  have lo : aboveWheel cut25 449655 = 54172 := by decide +kernel
  have hi : extendAt cut25 449655 54172 [173,167,163,157,151,149,139,137,131,127,113,109,107,103,101] = 47404 := by decide +kernel
  exact (extendAt_sound cut25 [173,167,163,157,151,149,139,137,131,127,113,109,107,103,101] 449655 54172 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed41 : aboveWheel cut41 80488326 = 8584941 :=
  addPrime (p:=179) (q:=449655) (prior:=8632345) (below:=47404) cut40 (by decide) (by decide) thirdFixed40 thirdBelow41 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow42 : aboveWheel cut41 444686 = 46552 := by
  have lo : aboveWheel cut25 444686 = 53579 := by decide +kernel
  have hi : extendAt cut25 444686 53579 [179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101] = 46552 := by decide +kernel
  exact (extendAt_sound cut25 [179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101] 444686 53579 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed42 : aboveWheel cut42 80488326 = 8538389 :=
  addPrime (p:=181) (q:=444686) (prior:=8584941) (below:=46552) cut41 (by decide) (by decide) thirdFixed41 thirdBelow42 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow43 : aboveWheel cut42 421404 = 43752 := by
  have lo : aboveWheel cut25 421404 = 50741 := by decide +kernel
  have hi : extendAt cut25 421404 50741 [181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101] = 43752 := by decide +kernel
  exact (extendAt_sound cut25 [181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101] 421404 50741 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed43 : aboveWheel cut43 80488326 = 8494637 :=
  addPrime (p:=191) (q:=421404) (prior:=8538389) (below:=43752) cut42 (by decide) (by decide) thirdFixed42 thirdBelow43 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow44 : aboveWheel cut43 417037 = 43005 := by
  have lo : aboveWheel cut26 417037 = 49667 := by decide +kernel
  have hi : extendAt cut26 417037 49667 [191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103] = 43005 := by decide +kernel
  exact (extendAt_sound cut26 [191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103] 417037 49667 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed44 : aboveWheel cut44 80488326 = 8451632 :=
  addPrime (p:=193) (q:=417037) (prior:=8494637) (below:=43005) cut43 (by decide) (by decide) thirdFixed43 thirdBelow44 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow45 : aboveWheel cut44 408570 = 41837 := by
  have lo : aboveWheel cut26 408570 = 48655 := by decide +kernel
  have hi : extendAt cut26 408570 48655 [193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103] = 41837 := by decide +kernel
  exact (extendAt_sound cut26 [193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103] 408570 48655 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed45 : aboveWheel cut45 80488326 = 8409795 :=
  addPrime (p:=197) (q:=408570) (prior:=8451632) (below:=41837) cut44 (by decide) (by decide) thirdFixed44 thirdBelow45 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow46 : aboveWheel cut45 404463 = 41145 := by
  have lo : aboveWheel cut26 404463 = 48164 := by decide +kernel
  have hi : extendAt cut26 404463 48164 [197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103] = 41145 := by decide +kernel
  exact (extendAt_sound cut26 [197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103] 404463 48164 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed46 : aboveWheel cut46 80488326 = 8368650 :=
  addPrime (p:=199) (q:=404463) (prior:=8409795) (below:=41145) cut45 (by decide) (by decide) thirdFixed45 thirdBelow46 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow47 : aboveWheel cut46 381461 = 38514 := by
  have lo : aboveWheel cut27 381461 = 44912 := by decide +kernel
  have hi : extendAt cut27 381461 44912 [199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107] = 38514 := by decide +kernel
  exact (extendAt_sound cut27 [199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107] 381461 44912 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed47 : aboveWheel cut47 80488326 = 8330136 :=
  addPrime (p:=211) (q:=381461) (prior:=8368650) (below:=38514) cut46 (by decide) (by decide) thirdFixed46 thirdBelow47 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow48 : aboveWheel cut47 360934 = 36186 := by
  have lo : aboveWheel cut27 360934 = 42479 := by decide +kernel
  have hi : extendAt cut27 360934 42479 [211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107] = 36186 := by decide +kernel
  exact (extendAt_sound cut27 [211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107] 360934 42479 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed48 : aboveWheel cut48 80488326 = 8293950 :=
  addPrime (p:=223) (q:=360934) (prior:=8330136) (below:=36186) cut47 (by decide) (by decide) thirdFixed47 thirdBelow48 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow49 : aboveWheel cut48 354574 = 35352 := by
  have lo : aboveWheel cut27 354574 = 41730 := by decide +kernel
  have hi : extendAt cut27 354574 41730 [223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107] = 35352 := by decide +kernel
  exact (extendAt_sound cut27 [223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107] 354574 41730 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed49 : aboveWheel cut49 80488326 = 8258598 :=
  addPrime (p:=227) (q:=354574) (prior:=8293950) (below:=35352) cut48 (by decide) (by decide) thirdFixed48 thirdBelow49 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow50 : aboveWheel cut49 351477 = 34830 := by
  have lo : aboveWheel cut28 351477 = 40920 := by decide +kernel
  have hi : extendAt cut28 351477 40920 [227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109] = 34830 := by decide +kernel
  exact (extendAt_sound cut28 [227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109] 351477 40920 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed50 : aboveWheel cut50 80488326 = 8223768 :=
  addPrime (p:=229) (q:=351477) (prior:=8258598) (below:=34830) cut49 (by decide) (by decide) thirdFixed49 thirdBelow50 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow51 : aboveWheel cut50 345443 = 34019 := by
  have lo : aboveWheel cut28 345443 = 40204 := by decide +kernel
  have hi : extendAt cut28 345443 40204 [229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109] = 34019 := by decide +kernel
  exact (extendAt_sound cut28 [229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109] 345443 40204 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed51 : aboveWheel cut51 80488326 = 8189749 :=
  addPrime (p:=233) (q:=345443) (prior:=8223768) (below:=34019) cut50 (by decide) (by decide) thirdFixed50 thirdBelow51 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow52 : aboveWheel cut51 336771 = 32975 := by
  have lo : aboveWheel cut28 336771 = 39184 := by decide +kernel
  have hi : extendAt cut28 336771 39184 [233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109] = 32975 := by decide +kernel
  exact (extendAt_sound cut28 [233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109] 336771 39184 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed52 : aboveWheel cut52 80488326 = 8156774 :=
  addPrime (p:=239) (q:=336771) (prior:=8189749) (below:=32975) cut51 (by decide) (by decide) thirdFixed51 thirdBelow52 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow53 : aboveWheel cut52 333976 = 32529 := by
  have lo : aboveWheel cut29 333976 = 38448 := by decide +kernel
  have hi : extendAt cut29 333976 38448 [239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113] = 32529 := by decide +kernel
  exact (extendAt_sound cut29 [239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113] 333976 38448 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed53 : aboveWheel cut53 80488326 = 8124245 :=
  addPrime (p:=241) (q:=333976) (prior:=8156774) (below:=32529) cut52 (by decide) (by decide) thirdFixed52 thirdBelow53 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow54 : aboveWheel cut53 320670 = 31037 := by
  have lo : aboveWheel cut29 320670 = 36899 := by decide +kernel
  have hi : extendAt cut29 320670 36899 [241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113] = 31037 := by decide +kernel
  exact (extendAt_sound cut29 [241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113] 320670 36899 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed54 : aboveWheel cut54 80488326 = 8093208 :=
  addPrime (p:=251) (q:=320670) (prior:=8124245) (below:=31037) cut53 (by decide) (by decide) thirdFixed53 thirdBelow54 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow55 : aboveWheel cut54 313184 = 30130 := by
  have lo : aboveWheel cut30 313184 = 35636 := by decide +kernel
  have hi : extendAt cut30 313184 35636 [251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127] = 30130 := by decide +kernel
  exact (extendAt_sound cut30 [251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127] 313184 35636 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed55 : aboveWheel cut55 80488326 = 8063078 :=
  addPrime (p:=257) (q:=313184) (prior:=8093208) (below:=30130) cut54 (by decide) (by decide) thirdFixed54 thirdBelow55 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow56 : aboveWheel cut55 306039 = 29295 := by
  have lo : aboveWheel cut30 306039 = 34807 := by decide +kernel
  have hi : extendAt cut30 306039 34807 [257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127] = 29295 := by decide +kernel
  exact (extendAt_sound cut30 [257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127] 306039 34807 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed56 : aboveWheel cut56 80488326 = 8033783 :=
  addPrime (p:=263) (q:=306039) (prior:=8063078) (below:=29295) cut55 (by decide) (by decide) thirdFixed55 thirdBelow56 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow57 : aboveWheel cut56 299213 = 28492 := by
  have lo : aboveWheel cut31 299213 = 33704 := by decide +kernel
  have hi : extendAt cut31 299213 33704 [263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131] = 28492 := by decide +kernel
  exact (extendAt_sound cut31 [263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131] 299213 33704 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed57 : aboveWheel cut57 80488326 = 8005291 :=
  addPrime (p:=269) (q:=299213) (prior:=8033783) (below:=28492) cut56 (by decide) (by decide) thirdFixed56 thirdBelow57 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow58 : aboveWheel cut57 297004 = 28154 := by
  have lo : aboveWheel cut31 297004 = 33456 := by decide +kernel
  have hi : extendAt cut31 297004 33456 [269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131] = 28154 := by decide +kernel
  exact (extendAt_sound cut31 [269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131] 297004 33456 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed58 : aboveWheel cut58 80488326 = 7977137 :=
  addPrime (p:=271) (q:=297004) (prior:=8005291) (below:=28154) cut57 (by decide) (by decide) thirdFixed57 thirdBelow58 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow59 : aboveWheel cut58 290571 = 27420 := by
  have lo : aboveWheel cut32 290571 = 32425 := by decide +kernel
  have hi : extendAt cut32 290571 32425 [271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137] = 27420 := by decide +kernel
  exact (extendAt_sound cut32 [271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137] 290571 32425 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed59 : aboveWheel cut59 80488326 = 7949717 :=
  addPrime (p:=277) (q:=290571) (prior:=7977137) (below:=27420) cut58 (by decide) (by decide) thirdFixed58 thirdBelow59 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow60 : aboveWheel cut59 286435 = 26911 := by
  have lo : aboveWheel cut32 286435 = 31957 := by decide +kernel
  have hi : extendAt cut32 286435 31957 [277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137] = 26911 := by decide +kernel
  exact (extendAt_sound cut32 [277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137] 286435 31957 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed60 : aboveWheel cut60 80488326 = 7922806 :=
  addPrime (p:=281) (q:=286435) (prior:=7949717) (below:=26911) cut59 (by decide) (by decide) thirdFixed59 thirdBelow60 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow61 : aboveWheel cut60 284411 = 26609 := by
  have lo : aboveWheel cut32 284411 = 31727 := by decide +kernel
  have hi : extendAt cut32 284411 31727 [281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137] = 26609 := by decide +kernel
  exact (extendAt_sound cut32 [281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137] 284411 31727 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed61 : aboveWheel cut61 80488326 = 7896197 :=
  addPrime (p:=283) (q:=284411) (prior:=7922806) (below:=26609) cut60 (by decide) (by decide) thirdFixed60 thirdBelow61 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow62 : aboveWheel cut61 274704 = 25590 := by
  have lo : aboveWheel cut33 274704 = 30346 := by decide +kernel
  have hi : extendAt cut33 274704 30346 [283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139] = 25590 := by decide +kernel
  exact (extendAt_sound cut33 [283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139] 274704 30346 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed62 : aboveWheel cut62 80488326 = 7870607 :=
  addPrime (p:=293) (q:=274704) (prior:=7896197) (below:=25590) cut61 (by decide) (by decide) thirdFixed61 thirdBelow62 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow63 : aboveWheel cut62 262176 = 24315 := by
  have lo : aboveWheel cut34 262176 = 28685 := by decide +kernel
  have hi : extendAt cut34 262176 28685 [293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149] = 24315 := by decide +kernel
  exact (extendAt_sound cut34 [293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149] 262176 28685 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed63 : aboveWheel cut63 80488326 = 7846292 :=
  addPrime (p:=307) (q:=262176) (prior:=7870607) (below:=24315) cut62 (by decide) (by decide) thirdFixed62 thirdBelow63 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow64 : aboveWheel cut63 258804 = 23926 := by
  have lo : aboveWheel cut34 258804 = 28320 := by decide +kernel
  have hi : extendAt cut34 258804 28320 [307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149] = 23926 := by decide +kernel
  exact (extendAt_sound cut34 [307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149] 258804 28320 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed64 : aboveWheel cut64 80488326 = 7822366 :=
  addPrime (p:=311) (q:=258804) (prior:=7846292) (below:=23926) cut63 (by decide) (by decide) thirdFixed63 thirdBelow64 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow65 : aboveWheel cut64 257151 = 23687 := by
  have lo : aboveWheel cut35 257151 = 27897 := by decide +kernel
  have hi : extendAt cut35 257151 27897 [311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151] = 23687 := by decide +kernel
  exact (extendAt_sound cut35 [311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151] 257151 27897 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed65 : aboveWheel cut65 80488326 = 7798679 :=
  addPrime (p:=313) (q:=257151) (prior:=7822366) (below:=23687) cut64 (by decide) (by decide) thirdFixed64 thirdBelow65 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow66 : aboveWheel cut65 253906 = 23315 := by
  have lo : aboveWheel cut35 253906 = 27533 := by decide +kernel
  have hi : extendAt cut35 253906 27533 [313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151] = 23315 := by decide +kernel
  exact (extendAt_sound cut35 [313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151] 253906 27533 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed66 : aboveWheel cut66 80488326 = 7775364 :=
  addPrime (p:=317) (q:=253906) (prior:=7798679) (below:=23315) cut65 (by decide) (by decide) thirdFixed65 thirdBelow66 (by decide)
private def cut67 := 331 :: cut66
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow67 : aboveWheel cut66 243167 = 22257 := by
  have lo : aboveWheel cut36 243167 = 26122 := by decide +kernel
  have hi : extendAt cut36 243167 26122 [317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157] = 22257 := by decide +kernel
  exact (extendAt_sound cut36 [317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157] 243167 26122 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed67 : aboveWheel cut67 80488326 = 7753107 :=
  addPrime (p:=331) (q:=243167) (prior:=7775364) (below:=22257) cut66 (by decide) (by decide) thirdFixed66 thirdBelow67 (by decide)
private def cut68 := 337 :: cut67
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow68 : aboveWheel cut67 238837 = 21792 := by
  have lo : aboveWheel cut37 238837 = 25445 := by decide +kernel
  have hi : extendAt cut37 238837 25445 [331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163] = 21792 := by decide +kernel
  exact (extendAt_sound cut37 [331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163] 238837 25445 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed68 : aboveWheel cut68 80488326 = 7731315 :=
  addPrime (p:=337) (q:=238837) (prior:=7753107) (below:=21792) cut67 (by decide) (by decide) thirdFixed67 thirdBelow68 (by decide)
private def cut69 := 347 :: cut68
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow69 : aboveWheel cut68 231954 = 21141 := by
  have lo : aboveWheel cut38 231954 = 24523 := by decide +kernel
  have hi : extendAt cut38 231954 24523 [337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167] = 21141 := by decide +kernel
  exact (extendAt_sound cut38 [337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167] 231954 24523 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed69 : aboveWheel cut69 80488326 = 7710174 :=
  addPrime (p:=347) (q:=231954) (prior:=7731315) (below:=21141) cut68 (by decide) (by decide) thirdFixed68 thirdBelow69 (by decide)
private def cut70 := 349 :: cut69
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow70 : aboveWheel cut69 230625 = 20971 := by
  have lo : aboveWheel cut38 230625 = 24382 := by decide +kernel
  have hi : extendAt cut38 230625 24382 [347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167] = 20971 := by decide +kernel
  exact (extendAt_sound cut38 [347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167] 230625 24382 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed70 : aboveWheel cut70 80488326 = 7689203 :=
  addPrime (p:=349) (q:=230625) (prior:=7710174) (below:=20971) cut69 (by decide) (by decide) thirdFixed69 thirdBelow70 (by decide)
private def cut71 := 353 :: cut70
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow71 : aboveWheel cut70 228012 = 20665 := by
  have lo : aboveWheel cut39 228012 = 23903 := by decide +kernel
  have hi : extendAt cut39 228012 23903 [349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173] = 20665 := by decide +kernel
  exact (extendAt_sound cut39 [349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173] 228012 23903 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed71 : aboveWheel cut71 80488326 = 7668538 :=
  addPrime (p:=353) (q:=228012) (prior:=7689203) (below:=20665) cut70 (by decide) (by decide) thirdFixed70 thirdBelow71 (by decide)
private def cut72 := 359 :: cut71
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow72 : aboveWheel cut71 224201 = 20283 := by
  have lo : aboveWheel cut40 224201 = 23326 := by decide +kernel
  have hi : extendAt cut40 224201 23326 [353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179] = 20283 := by decide +kernel
  exact (extendAt_sound cut40 [353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179] 224201 23326 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed72 : aboveWheel cut72 80488326 = 7648255 :=
  addPrime (p:=359) (q:=224201) (prior:=7668538) (below:=20283) cut71 (by decide) (by decide) thirdFixed71 thirdBelow72 (by decide)
private def cut73 := 367 :: cut72
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow73 : aboveWheel cut72 219314 = 19807 := by
  have lo : aboveWheel cut40 219314 = 22807 := by decide +kernel
  have hi : extendAt cut40 219314 22807 [359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179] = 19807 := by decide +kernel
  exact (extendAt_sound cut40 [359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179] 219314 22807 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed73 : aboveWheel cut73 80488326 = 7628448 :=
  addPrime (p:=367) (q:=219314) (prior:=7648255) (below:=19807) cut72 (by decide) (by decide) thirdFixed72 thirdBelow73 (by decide)
private def cut74 := 373 :: cut73
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow74 : aboveWheel cut73 215786 = 19466 := by
  have lo : aboveWheel cut41 215786 = 22281 := by decide +kernel
  have hi : extendAt cut41 215786 22281 [367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181] = 19466 := by decide +kernel
  exact (extendAt_sound cut41 [367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181] 215786 22281 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed74 : aboveWheel cut74 80488326 = 7608982 :=
  addPrime (p:=373) (q:=215786) (prior:=7628448) (below:=19466) cut73 (by decide) (by decide) thirdFixed73 thirdBelow74 (by decide)
private def cut75 := 379 :: cut74
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow75 : aboveWheel cut74 212370 = 19142 := by
  have lo : aboveWheel cut42 212370 = 21771 := by decide +kernel
  have hi : extendAt cut42 212370 21771 [373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191] = 19142 := by decide +kernel
  exact (extendAt_sound cut42 [373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191] 212370 21771 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed75 : aboveWheel cut75 80488326 = 7589840 :=
  addPrime (p:=379) (q:=212370) (prior:=7608982) (below:=19142) cut74 (by decide) (by decide) thirdFixed74 thirdBelow75 (by decide)
private def cut76 := 383 :: cut75
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow76 : aboveWheel cut75 210152 = 18925 := by
  have lo : aboveWheel cut42 210152 = 21543 := by decide +kernel
  have hi : extendAt cut42 210152 21543 [379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191] = 18925 := by decide +kernel
  exact (extendAt_sound cut42 [379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191] 210152 21543 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed76 : aboveWheel cut76 80488326 = 7570915 :=
  addPrime (p:=383) (q:=210152) (prior:=7589840) (below:=18925) cut75 (by decide) (by decide) thirdFixed75 thirdBelow76 (by decide)
private def cut77 := 389 :: cut76
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow77 : aboveWheel cut76 206910 = 18604 := by
  have lo : aboveWheel cut43 206910 = 21049 := by decide +kernel
  have hi : extendAt cut43 206910 21049 [383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193] = 18604 := by decide +kernel
  exact (extendAt_sound cut43 [383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193] 206910 21049 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed77 : aboveWheel cut77 80488326 = 7552311 :=
  addPrime (p:=389) (q:=206910) (prior:=7570915) (below:=18604) cut76 (by decide) (by decide) thirdFixed76 thirdBelow77 (by decide)
private def cut78 := 397 :: cut77
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow78 : aboveWheel cut77 202741 = 18229 := by
  have lo : aboveWheel cut44 202741 = 20486 := by decide +kernel
  have hi : extendAt cut44 202741 20486 [389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197] = 18229 := by decide +kernel
  exact (extendAt_sound cut44 [389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197] 202741 20486 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed78 : aboveWheel cut78 80488326 = 7534082 :=
  addPrime (p:=397) (q:=202741) (prior:=7552311) (below:=18229) cut77 (by decide) (by decide) thirdFixed77 thirdBelow78 (by decide)
private def cut79 := 401 :: cut78
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow79 : aboveWheel cut78 200719 = 18036 := by
  have lo : aboveWheel cut45 200719 = 20153 := by decide +kernel
  have hi : extendAt cut45 200719 20153 [397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199] = 18036 := by decide +kernel
  exact (extendAt_sound cut45 [397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199] 200719 20153 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed79 : aboveWheel cut79 80488326 = 7516046 :=
  addPrime (p:=401) (q:=200719) (prior:=7534082) (below:=18036) cut78 (by decide) (by decide) thirdFixed78 thirdBelow79 (by decide)
private def cut80 := 409 :: cut79
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow80 : aboveWheel cut79 196792 = 17687 := by
  have lo : aboveWheel cut46 196792 = 19629 := by decide +kernel
  have hi : extendAt cut46 196792 19629 [401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211] = 17687 := by decide +kernel
  exact (extendAt_sound cut46 [401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211] 196792 19629 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed80 : aboveWheel cut80 80488326 = 7498359 :=
  addPrime (p:=409) (q:=196792) (prior:=7516046) (below:=17687) cut79 (by decide) (by decide) thirdFixed79 thirdBelow80 (by decide)
private def cut81 := 419 :: cut80
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow81 : aboveWheel cut80 192096 = 17276 := by
  have lo : aboveWheel cut47 192096 = 19047 := by decide +kernel
  have hi : extendAt cut47 192096 19047 [409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223] = 17276 := by decide +kernel
  exact (extendAt_sound cut47 [409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223] 192096 19047 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed81 : aboveWheel cut81 80488326 = 7481083 :=
  addPrime (p:=419) (q:=192096) (prior:=7498359) (below:=17276) cut80 (by decide) (by decide) thirdFixed80 thirdBelow81 (by decide)
private def cut82 := 421 :: cut81
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow82 : aboveWheel cut81 191183 = 17193 := by
  have lo : aboveWheel cut47 191183 = 18957 := by decide +kernel
  have hi : extendAt cut47 191183 18957 [419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223] = 17193 := by decide +kernel
  exact (extendAt_sound cut47 [419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223] 191183 18957 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed82 : aboveWheel cut82 80488326 = 7463890 :=
  addPrime (p:=421) (q:=191183) (prior:=7481083) (below:=17193) cut81 (by decide) (by decide) thirdFixed81 thirdBelow82 (by decide)
private def cut83 := 431 :: cut82
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdBelow83 : aboveWheel cut82 186747 = 16820 := by
  have lo : aboveWheel cut48 186747 = 18414 := by decide +kernel
  have hi : extendAt cut48 186747 18414 [421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227] = 16820 := by decide +kernel
  exact (extendAt_sound cut48 [421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227] 186747 18414 lo).symm.trans hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdFixed83 : aboveWheel cut83 80488326 = 7447070 :=
  addPrime (p:=431) (q:=186747) (prior:=7463890) (below:=16820) cut82 (by decide) (by decide) thirdFixed82 thirdBelow83 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCut_exact : orderedPrimes 431 = cut83++wheelBasis := by
  have s1 := ordered_extend 318 28
  have v1 : advanceCut 318 28 = [337,331] := by decide +kernel
  rw [v1, secondCut_exact] at s1
  have s2 := ordered_extend 346 28
  have v2 : advanceCut 346 28 = [373,367,359,353,349,347] := by decide +kernel
  rw [v2, s1] at s2
  have s3 := ordered_extend 374 28
  have v3 : advanceCut 374 28 = [401,397,389,383,379] := by decide +kernel
  rw [v3, s2] at s3
  have s4 := ordered_extend 402 29
  have v4 : advanceCut 402 29 = [431,421,419,409] := by decide +kernel
  rw [v4, s3] at s4
  exact s4
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem third_survivor_certificate : roughCount 431 80488326 = 7447070 := by
  have valid := ordered_valid 431
  have pr := fun p h => ((in_ordered 431 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 80488326
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 80488326)] at count
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, thirdCut_exact, ←aboveWheel_eq]
  exact thirdFixed83

private def thirdRank (z : ℕ) := packedRank rankData z
private theorem thirdRank_sound {z : ℕ} (hz : z < 187392) : thirdRank z = Nat.count Nat.Prime z :=
  unifiedRank_sound z (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_0 : pairedTerms thirdRank 80488326 432 128 = 286416 := by
  let rows : List (ℕ × ℕ) := [(8,33265),(8,16378),(8,16184),(8,47441),(8,15608),(8,15249),(8,15020),(8,14916),(8,29287),(8,14434),(8,0),(8,28214),(8,0),(8,13637),(8,13502),(8,13281)]
  have ok : pairChunksOK thirdRank 80488326 (432+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+0) 128 = 286416 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=128) (left:=0) (right:=286416) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_1 : pairedTerms thirdRank 80488326 432 256 = 551107 := by
  let rows : List (ℕ × ℕ) := [(8,13159),(8,26021),(8,12862),(8,12660),(8,24963),(8,24645),(8,12156),(8,24137),(8,11830),(8,0),(8,34865),(8,11466),(8,22708),(8,0),(8,22222),(8,10997)]
  have ok : pairChunksOK thirdRank 80488326 (432+128) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+128) 128 = 264691 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=128) (b:=128) (left:=286416) (right:=264691) check80488326_0 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_2 : pairedTerms thirdRank 80488326 432 384 = 722603 := by
  let rows : List (ℕ × ℕ) := [(8,10878),(8,10734),(8,10626),(8,10487),(8,10381),(8,10304),(8,20398),(8,10080),(8,10002),(8,9954),(8,19665),(8,0),(8,9659),(8,9534),(8,0),(8,18794)]
  have ok : pairChunksOK thirdRank 80488326 (432+256) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+256) 128 = 171496 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=256) (b:=128) (left:=551107) (right:=171496) check80488326_1 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_3 : pairedTerms thirdRank 80488326 432 512 = 888799 := by
  let rows : List (ℕ × ℕ) := [(8,18537),(8,18416),(8,9101),(8,0),(8,8955),(8,26669),(8,0),(8,8717),(8,25973),(8,0),(8,0),(8,16852),(8,8346),(8,0),(8,8266),(8,16364)]
  have ok : pairChunksOK thirdRank 80488326 (432+384) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+384) 128 = 166196 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=384) (b:=128) (left:=722603) (right:=166196) check80488326_2 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_4 : pairedTerms thirdRank 80488326 432 640 = 1041489 := by
  let rows : List (ℕ × ℕ) := [(8,8117),(8,8072),(8,7965),(8,7937),(8,15730),(8,7783),(8,7733),(8,0),(8,15262),(8,15136),(8,7496),(8,14916),(8,0),(8,14726),(8,14577),(8,7240)]
  have ok : pairChunksOK thirdRank 80488326 (432+512) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+512) 128 = 152690 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=512) (b:=128) (left:=888799) (right:=152690) check80488326_3 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_5 : pairedTerms thirdRank 80488326 432 768 = 1151085 := by
  let rows : List (ℕ × ℕ) := [(8,0),(8,7124),(8,14192),(8,14095),(8,6993),(8,6947),(8,6908),(8,6869),(8,0),(8,6741),(8,6728),(8,6682),(8,6639),(8,6592),(8,6561),(8,6525)]
  have ok : pairChunksOK thirdRank 80488326 (432+640) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+640) 128 = 109596 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=640) (b:=128) (left:=1041489) (right:=109596) check80488326_4 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_6 : pairedTerms thirdRank 80488326 432 1280 = 1537195 := by
  let rows : List (ℕ × ℕ) := [(32,38345),(32,18749),(32,30427),(32,41778),(32,0),(32,22888),(32,16692),(32,38116),(32,26565),(32,20952),(32,20443),(32,30030),(32,24471),(32,19313),(32,18866),(32,18475)]
  have ok : pairChunksOK thirdRank 80488326 (432+768) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+768) 512 = 386110 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=768) (b:=512) (left:=1151085) (right:=386110) check80488326_5 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_7 : pairedTerms thirdRank 80488326 432 1792 = 1793805 := by
  let rows : List (ℕ × ℕ) := [(32,18166),(32,13444),(32,22003),(32,12946),(32,16919),(32,20893),(32,16358),(32,8051),(32,23674),(32,19440),(32,11461),(32,18798),(32,11145),(32,21972),(32,7212),(32,14128)]
  have ok : pairChunksOK thirdRank 80488326 (432+1280) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+1280) 512 = 256610 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1280) (b:=512) (left:=1537195) (right:=256610) check80488326_6 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_8 : pairedTerms thirdRank 80488326 432 2304 = 2006293 := by
  let rows : List (ℕ × ℕ) := [(32,13919),(32,17151),(32,13548),(32,16626),(32,16393),(32,12956),(32,15923),(32,12533),(32,3082),(32,12181),(32,9062),(32,8924),(32,11735),(32,14440),(32,17109),(32,16906)]
  have ok : pairChunksOK thirdRank 80488326 (432+1792) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+1792) 512 = 212488 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1792) (b:=512) (left:=1793805) (right:=212488) check80488326_7 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_9 : pairedTerms thirdRank 80488326 432 2816 = 2153371 := by
  let rows : List (ℕ × ℕ) := [(32,11109),(32,10951),(32,8140),(32,16004),(32,5260),(32,12987),(32,7684),(32,7640),(32,12504),(32,7412),(32,9760),(32,7228),(32,4775),(32,9405),(32,9305),(32,6914)]
  have ok : pairChunksOK thirdRank 80488326 (432+2304) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+2304) 512 = 147078 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=2304) (b:=512) (left:=2006293) (right:=147078) check80488326_8 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_10 : pairedTerms thirdRank 80488326 432 3648 = 2359902 := by
  let rows : List (ℕ × ℕ) := [(32,11377),(32,6729),(32,13343),(32,10944),(32,6476),(32,4273),(64,16824),(64,20489),(64,17984),(64,13660),(64,13377),(64,16737),(64,12692),(64,17732),(64,10358),(64,13536)]
  have ok : pairChunksOK thirdRank 80488326 (432+2816) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+2816) 832 = 206531 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=2816) (b:=832) (left:=2153371) (right:=206531) check80488326_9 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_11 : pairedTerms thirdRank 80488326 432 4672 = 2527633 := by
  let rows : List (ℕ × ℕ) := [(64,13212),(64,8073),(64,17358),(64,7756),(64,12147),(64,11797),(64,11504),(64,8446),(64,10992),(64,8093),(64,9233),(64,10323),(64,7535),(64,12282),(64,10795),(64,8185)]
  have ok : pairChunksOK thirdRank 80488326 (432+3648) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+3648) 1024 = 167731 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=3648) (b:=1024) (left:=2359902) (right:=167731) check80488326_10 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_12 : pairedTerms thirdRank 80488326 432 5696 = 2637640 := by
  let rows : List (ℕ × ℕ) := [(64,6856),(64,7812),(64,6533),(64,7430),(64,8267),(64,9062),(64,6866),(64,5750),(64,8384),(64,8182),(64,5308),(64,9472),(64,5017),(64,3270),(64,5582),(64,6216)]
  have ok : pairChunksOK thirdRank 80488326 (432+4672) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+4672) 1024 = 110007 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=4672) (b:=1024) (left:=2527633) (right:=110007) check80488326_11 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_13 : pairedTerms thirdRank 80488326 432 6720 = 2707834 := by
  let rows : List (ℕ × ℕ) := [(64,4542),(64,5873),(64,7099),(64,6865),(64,2663),(64,3876),(64,4982),(64,3629),(64,5246),(64,3385),(64,4349),(64,3675),(64,3552),(64,4905),(64,2827),(64,2726)]
  have ok : pairChunksOK thirdRank 80488326 (432+5696) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+5696) 1024 = 70194 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=5696) (b:=1024) (left:=2637640) (right:=70194) check80488326_12 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_14 : pairedTerms thirdRank 80488326 432 7744 = 2742751 := by
  let rows : List (ℕ × ℕ) := [(64,3054),(64,2535),(64,2830),(64,1564),(64,2247),(64,3227),(64,3724),(64,1925),(64,3034),(64,1442),(64,1633),(64,2051),(64,1445),(64,1126),(64,1907),(64,1173)]
  have ok : pairChunksOK thirdRank 80488326 (432+6720) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+6720) 1024 = 34917 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=6720) (b:=1024) (left:=2707834) (right:=34917) check80488326_13 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdPair8540 : pairedTerms thirdRank 80488326 432 8540 = 2750904 := by
  let rows : List (ℕ × ℕ) := [(64,1428),(64,1291),(64,740),(64,1064),(64,488),(64,747),(64,627),(64,593),(64,584),(64,255),(64,248),(64,78),(28,10)]
  have ok : pairChunksOK thirdRank 80488326 (432+7744) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+7744) 796 = 8153 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=7744) (b:=796) (left:=2742751) (right:=8153) check80488326_14 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem third_witness_sum : ∃ rank : ℕ → ℕ, (∀ z < 187392, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 432 (432+8540), if p.Prime then rank (80488326/p+1)-rank p else 0) = 2750904 := by
  exact ⟨thirdRank, fun _ h => thirdRank_sound h, (pairedTerms_sum thirdRank 80488326 432 8540).symm.trans thirdPair8540⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem third_small_rank : Nat.count Nat.Prime 432 = 83 :=
  (thirdRank_sound (z:=432) (by decide)).symm.trans (by decide +kernel : thirdRank 432 = 83)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem third_partner_endpoint : Nat.count Nat.Prime 80488327 = 4696248 := by
  obtain ⟨rank,reads,total⟩ := third_witness_sum
  have p := @rank_interval_transfer 80488326 432 8540 187392 2750904 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  exact @count_from_meissel_values 431 80488326 7447070 83 2750904 4696248
    (by decide) (by decide) (by decide) third_survivor_certificate third_small_rank p (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem third_partner_value : Nat.nth Nat.Prime 4696248 = 80488327 := by
  rw [←third_partner_endpoint]
  exact Nat.nth_count (by norm_num : Nat.Prime 80488327)

private theorem splitAbove {base trail : List ℕ} {x measured result : ℕ}
    (meas : aboveWheel base x = measured) (checked : extendAt base x measured trail = result) :
    aboveWheel (trail++base) x = result :=
  (extendAt_sound _ _ _ _ meas).symm.trans checked

private theorem addSplit {p x result : ℕ} (base trail : List ℕ) (q prior below measured : ℕ)
    (left : aboveWheel (trail++base) x = prior) (hp : p < x) (hq : x/p = q)
    (low : aboveWheel base q = measured) (high : extendAt base q measured trail = below)
    (answer : prior-below = result) : aboveWheel (p::(trail++base)) x = result :=
  addPrime _ hp hq left (splitAbove low high) answer


private def cut84 := 433 :: cut83

private def cut85 := 439 :: cut84

private def cut86 := 443 :: cut85

private def cut87 := 449 :: cut86

private def cut88 := 457 :: cut87

private def cut89 := 461 :: cut88

private def cut90 := 463 :: cut89

private def cut91 := 467 :: cut90

private def cut92 := 479 :: cut91

private def cut93 := 487 :: cut92

private def cut94 := 491 :: cut93

private def cut95 := 499 :: cut94

private def cut96 := 503 :: cut95

private def cut97 := 509 :: cut96

private def cut98 := 521 :: cut97

private def cut99 := 523 :: cut98

private def cut100 := 541 :: cut99

private def cut101 := 547 :: cut100

private def cut102 := 557 :: cut101

private def cut103 := 563 :: cut102

private def cut104 := 569 :: cut103

private def cut105 := 571 :: cut104

private def cut106 := 577 :: cut105

private def cut107 := 587 :: cut106

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed4 : aboveWheel cut4 204663736 = 46780283 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed5 : aboveWheel cut5 204663736 = 42527530 := by
  exact addPrime (p:=11) (q:=18605794) (prior:=46780283) (below:=4252753) cut4 (by decide) (by decide) fourthFixed4 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed6 : aboveWheel cut6 204663736 = 39256181 := by
  exact addPrime (p:=13) (q:=15743364) (prior:=42527530) (below:=3271349) cut5 (by decide) (by decide) fourthFixed5 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed7 : aboveWheel cut7 204663736 = 36946993 := by
  exact addPrime (p:=17) (q:=12039043) (prior:=39256181) (below:=2309188) cut6 (by decide) (by decide) fourthFixed6 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed8 : aboveWheel cut8 204663736 = 35002414 := by
  exact addPrime (p:=19) (q:=10771775) (prior:=36946993) (below:=1944579) cut7 (by decide) (by decide) fourthFixed7 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed9 : aboveWheel cut9 204663736 = 33480573 := by
  exact addPrime (p:=23) (q:=8898423) (prior:=35002414) (below:=1521841) cut8 (by decide) (by decide) fourthFixed8 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed10 : aboveWheel cut10 204663736 = 32326069 := by
  exact addPrime (p:=29) (q:=7057370) (prior:=33480573) (below:=1154504) cut9 (by decide) (by decide) fourthFixed9 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed11 : aboveWheel cut11 204663736 = 31283287 := by
  exact addPrime (p:=31) (q:=6602056) (prior:=32326069) (below:=1042782) cut10 (by decide) (by decide) fourthFixed10 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed12 : aboveWheel cut12 204663736 = 30437793 := by
  exact addPrime (p:=37) (q:=5531452) (prior:=31283287) (below:=845494) cut11 (by decide) (by decide) fourthFixed11 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed13 : aboveWheel cut13 204663736 = 29695423 := by
  exact addPrime (p:=41) (q:=4991798) (prior:=30437793) (below:=742370) cut12 (by decide) (by decide) fourthFixed12 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed14 : aboveWheel cut14 204663736 = 29004875 := by
  exact addPrime (p:=43) (q:=4759621) (prior:=29695423) (below:=690548) cut13 (by decide) (by decide) fourthFixed13 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed15 : aboveWheel cut15 204663736 = 28387814 := by
  exact addPrime (p:=47) (q:=4354547) (prior:=29004875) (below:=617061) cut14 (by decide) (by decide) fourthFixed14 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed16 : aboveWheel cut16 204663736 = 27852289 := by
  exact addPrime (p:=53) (q:=3861579) (prior:=28387814) (below:=535525) cut15 (by decide) (by decide) fourthFixed15 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed17 : aboveWheel cut17 204663736 = 27380293 := by
  exact addPrime (p:=59) (q:=3468876) (prior:=27852289) (below:=471996) cut16 (by decide) (by decide) fourthFixed16 (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed18 : aboveWheel cut18 204663736 = 26931470 :=
  addSplit (p:=61) cut13 (cut17.take 4) 3355143 27380293 448823 486774 fourthFixed17
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed19 : aboveWheel cut19 204663736 = 26529478 :=
  addSplit (p:=67) cut14 (cut18.take 4) 3054682 26931470 401992 432847 fourthFixed18
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed20 : aboveWheel cut20 204663736 = 26155710 :=
  addSplit (p:=71) cut15 (cut19.take 4) 2882587 26529478 373768 399763 fourthFixed19
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed21 : aboveWheel cut21 204663736 = 25797209 :=
  addSplit (p:=73) cut16 (cut20.take 4) 2803612 26155710 358501 381483 fourthFixed20
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed22 : aboveWheel cut22 204663736 = 25470339 :=
  addSplit (p:=79) cut17 (cut21.take 4) 2590680 25797209 326870 346595 fourthFixed21
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed23 : aboveWheel cut23 204663736 = 25163043 :=
  addSplit (p:=83) cut18 (cut22.take 4) 2465828 25470339 307296 324545 fourthFixed22
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed24 : aboveWheel cut24 204663736 = 24879771 :=
  addSplit (p:=89) cut19 (cut23.take 4) 2299592 25163043 283272 298236 fourthFixed23
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed25 : aboveWheel cut25 204663736 = 24622643 :=
  addSplit (p:=97) cut20 (cut24.take 4) 2109935 24879771 257128 269903 fourthFixed24
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed26 : aboveWheel cut26 204663736 = 24378131 :=
  addSplit (p:=101) cut20 (cut25.take 5) 2026373 24622643 244512 259232 fourthFixed25
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed27 : aboveWheel cut27 204663736 = 24140659 :=
  addSplit (p:=103) cut20 (cut26.take 6) 1987026 24378131 237472 254197 fourthFixed26
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed28 : aboveWheel cut28 204663736 = 23914196 :=
  addSplit (p:=107) cut20 (cut27.take 7) 1912745 24140659 226463 244720 fourthFixed27
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed29 : aboveWheel cut29 204663736 = 23693903 :=
  addSplit (p:=109) cut20 (cut28.take 8) 1877648 23914196 220293 240232 fourthFixed28
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed30 : aboveWheel cut30 204663736 = 23483317 :=
  addSplit (p:=113) cut20 (cut29.take 9) 1811183 23693903 210586 231732 fourthFixed29
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed31 : aboveWheel cut31 204663736 = 23297597 :=
  addSplit (p:=127) cut20 (cut30.take 10) 1611525 23483317 185720 206222 fourthFixed30
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed32 : aboveWheel cut32 204663736 = 23118994 :=
  addSplit (p:=131) cut20 (cut31.take 11) 1562318 23297597 178603 199938 fourthFixed31
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed33 : aboveWheel cut33 204663736 = 22949575 :=
  addSplit (p:=137) cut20 (cut32.take 12) 1493895 23118994 169419 191196 fourthFixed32
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed34 : aboveWheel cut34 204663736 = 22783881 :=
  addSplit (p:=139) cut20 (cut33.take 13) 1472400 22949575 165694 188451 fourthFixed33
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed35 : aboveWheel cut35 204663736 = 22630550 :=
  addSplit (p:=149) cut20 (cut34.take 14) 1373582 22783881 153331 175827 fourthFixed34
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed36 : aboveWheel cut36 204663736 = 22480356 :=
  addSplit (p:=151) cut20 (cut35.take 15) 1355388 22630550 150194 173514 fourthFixed35
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed37 : aboveWheel cut37 204663736 = 22336979 :=
  addSplit (p:=157) cut20 (cut36.take 16) 1303590 22480356 143377 166885 fourthFixed36
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed38 : aboveWheel cut38 204663736 = 22199886 :=
  addSplit (p:=163) cut20 (cut37.take 17) 1255605 22336979 137093 160748 fourthFixed37
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed39 : aboveWheel cut39 204663736 = 22067017 :=
  addSplit (p:=167) cut20 (cut38.take 18) 1225531 22199886 132869 156905 fourthFixed38
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed40 : aboveWheel cut40 204663736 = 21939658 :=
  addSplit (p:=173) cut20 (cut39.take 19) 1183027 22067017 127359 151484 fourthFixed39
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed41 : aboveWheel cut41 204663736 = 21817449 :=
  addSplit (p:=179) cut20 (cut40.take 20) 1143372 21939658 122209 146404 fourthFixed40
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed42 : aboveWheel cut42 204663736 = 21697379 :=
  addSplit (p:=181) cut20 (cut41.take 21) 1130738 21817449 120070 144787 fourthFixed41
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed43 : aboveWheel cut43 204663736 = 21584421 :=
  addSplit (p:=191) cut20 (cut42.take 22) 1071537 21697379 112958 137218 fourthFixed42
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed44 : aboveWheel cut44 204663736 = 21473343 :=
  addSplit (p:=193) cut20 (cut43.take 23) 1060433 21584421 111078 135801 fourthFixed43
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed45 : aboveWheel cut45 204663736 = 21365207 :=
  addSplit (p:=197) cut20 (cut44.take 24) 1038902 21473343 108136 133045 fourthFixed44
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed46 : aboveWheel cut46 204663736 = 21258818 :=
  addSplit (p:=199) cut20 (cut45.take 25) 1028460 21365207 106389 131719 fourthFixed45
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed47 : aboveWheel cut47 204663736 = 21159179 :=
  addSplit (p:=211) cut20 (cut46.take 26) 969970 21258818 99639 124237 fourthFixed46
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed48 : aboveWheel cut48 204663736 = 21065526 :=
  addSplit (p:=223) cut20 (cut47.take 27) 917774 21159179 93653 117571 fourthFixed47
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed49 : aboveWheel cut49 204663736 = 20974065 :=
  addSplit (p:=227) cut20 (cut48.take 28) 901602 21065526 91461 115502 fourthFixed48
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed50 : aboveWheel cut50 204663736 = 20883915 :=
  addSplit (p:=229) cut20 (cut49.take 29) 893728 20974065 90150 114488 fourthFixed49
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed51 : aboveWheel cut51 204663736 = 20795825 :=
  addSplit (p:=233) cut20 (cut50.take 30) 878385 20883915 88090 112529 fourthFixed50
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed52 : aboveWheel cut52 204663736 = 20710460 :=
  addSplit (p:=239) cut20 (cut51.take 31) 856333 20795825 85365 109699 fourthFixed51
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed53 : aboveWheel cut53 204663736 = 20626256 :=
  addSplit (p:=241) cut20 (cut52.take 32) 849227 20710460 84204 108799 fourthFixed52
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed54 : aboveWheel cut54 204663736 = 20545894 :=
  addSplit (p:=251) cut20 (cut53.take 33) 815393 20626256 80362 104469 fourthFixed53
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed55 : aboveWheel cut55 204663736 = 20467832 :=
  addSplit (p:=257) cut20 (cut54.take 34) 796356 20545894 78062 102032 fourthFixed54
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed56 : aboveWheel cut56 204663736 = 20391979 :=
  addSplit (p:=263) cut20 (cut55.take 35) 778189 20467832 75853 99713 fourthFixed55
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed57 : aboveWheel cut57 204663736 = 20318208 :=
  addSplit (p:=269) cut20 (cut56.take 36) 760831 20391979 73771 97487 fourthFixed56
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed58 : aboveWheel cut58 204663736 = 20245349 :=
  addSplit (p:=271) cut20 (cut57.take 37) 755216 20318208 72859 96771 fourthFixed57
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed59 : aboveWheel cut59 204663736 = 20174443 :=
  addSplit (p:=277) cut20 (cut58.take 38) 738858 20245349 70906 94671 fourthFixed58
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed60 : aboveWheel cut60 204663736 = 20104884 :=
  addSplit (p:=281) cut20 (cut59.take 39) 728340 20174443 69559 93332 fourthFixed59
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed61 : aboveWheel cut61 204663736 = 20036145 :=
  addSplit (p:=283) cut20 (cut60.take 40) 723193 20104884 68739 92671 fourthFixed60
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed62 : aboveWheel cut62 204663736 = 19970117 :=
  addSplit (p:=293) cut20 (cut61.take 41) 698511 20036145 66028 89505 fourthFixed61
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed63 : aboveWheel cut63 204663736 = 19907435 :=
  addSplit (p:=307) cut20 (cut62.take 42) 666657 19970117 62682 85430 fourthFixed62
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed64 : aboveWheel cut64 204663736 = 19845848 :=
  addSplit (p:=311) cut20 (cut63.take 43) 658082 19907435 61587 84337 fourthFixed63
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed65 : aboveWheel cut65 204663736 = 19784917 :=
  addSplit (p:=313) cut20 (cut64.take 44) 653877 19845848 60931 83791 fourthFixed64
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed66 : aboveWheel cut66 204663736 = 19725014 :=
  addSplit (p:=317) cut20 (cut65.take 45) 645626 19784917 59903 82740 fourthFixed65
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed67 : aboveWheel cut67 204663736 = 19667890 :=
  addSplit (p:=331) cut20 (cut66.take 46) 618319 19725014 57124 79252 fourthFixed66
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed68 : aboveWheel cut68 204663736 = 19612021 :=
  addSplit (p:=337) cut20 (cut67.take 47) 607310 19667890 55869 77841 fourthFixed67
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed69 : aboveWheel cut69 204663736 = 19558002 :=
  addSplit (p:=347) cut20 (cut68.take 48) 589809 19612021 54019 75596 fourthFixed68
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed70 : aboveWheel cut70 204663736 = 19504502 :=
  addSplit (p:=349) cut20 (cut69.take 49) 586429 19558002 53500 75164 fourthFixed69
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed71 : aboveWheel cut71 204663736 = 19451813 :=
  addSplit (p:=353) cut20 (cut70.take 50) 579783 19504502 52689 74317 fourthFixed70
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed72 : aboveWheel cut72 204663736 = 19400217 :=
  addSplit (p:=359) cut20 (cut71.take 51) 570093 19451813 51596 73074 fourthFixed71
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed73 : aboveWheel cut73 204663736 = 19349939 :=
  addSplit (p:=367) cut20 (cut72.take 52) 557666 19400217 50278 71482 fourthFixed72
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed74 : aboveWheel cut74 204663736 = 19300643 :=
  addSplit (p:=373) cut20 (cut73.take 53) 548696 19349939 49296 70334 fourthFixed73
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed75 : aboveWheel cut75 204663736 = 19252291 :=
  addSplit (p:=379) cut20 (cut74.take 54) 540009 19300643 48352 69220 fourthFixed74
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed76 : aboveWheel cut76 204663736 = 19204580 :=
  addSplit (p:=383) cut20 (cut75.take 55) 534370 19252291 47711 68498 fourthFixed75
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed77 : aboveWheel cut77 204663736 = 19157760 :=
  addSplit (p:=389) cut20 (cut76.take 56) 526127 19204580 46820 67453 fourthFixed76
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed78 : aboveWheel cut78 204663736 = 19112055 :=
  addSplit (p:=397) cut20 (cut77.take 57) 515525 19157760 45705 66080 fourthFixed77
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed79 : aboveWheel cut79 204663736 = 19066933 :=
  addSplit (p:=401) cut20 (cut78.take 58) 510383 19112055 45122 65423 fourthFixed78
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed80 : aboveWheel cut80 204663736 = 19022814 :=
  addSplit (p:=409) cut20 (cut79.take 59) 500400 19066933 44119 64144 fourthFixed79
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed81 : aboveWheel cut81 204663736 = 18979890 :=
  addSplit (p:=419) cut20 (cut80.take 60) 488457 19022814 42924 62615 fourthFixed80
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed82 : aboveWheel cut82 204663736 = 18937294 :=
  addSplit (p:=421) cut20 (cut81.take 61) 486137 18979890 42596 62317 fourthFixed81
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed83 : aboveWheel cut83 204663736 = 18895787 :=
  addSplit (p:=431) cut20 (cut82.take 62) 474857 18937294 41507 60867 fourthFixed82
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed84 : aboveWheel cut84 204663736 = 18854578 :=
  addSplit (p:=433) cut20 (cut83.take 63) 472664 18895787 41209 60585 fourthFixed83
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed85 : aboveWheel cut85 204663736 = 18814043 :=
  addSplit (p:=439) cut20 (cut84.take 64) 466204 18854578 40535 59761 fourthFixed84
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed86 : aboveWheel cut86 204663736 = 18773970 :=
  addSplit (p:=443) cut20 (cut85.take 65) 461994 18814043 40073 59218 fourthFixed85
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed87 : aboveWheel cut87 204663736 = 18734501 :=
  addSplit (p:=449) cut20 (cut86.take 66) 455821 18773970 39469 58436 fourthFixed86
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed88 : aboveWheel cut88 204663736 = 18695787 :=
  addSplit (p:=457) cut20 (cut87.take 67) 447841 18734501 38714 57407 fourthFixed87
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed89 : aboveWheel cut89 204663736 = 18657472 :=
  addSplit (p:=461) cut20 (cut88.take 68) 443956 18695787 38315 56914 fourthFixed88
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed90 : aboveWheel cut90 204663736 = 18619410 :=
  addSplit (p:=463) cut20 (cut89.take 69) 442038 18657472 38062 56668 fourthFixed89
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed91 : aboveWheel cut91 204663736 = 18581739 :=
  addSplit (p:=467) cut20 (cut90.take 70) 438252 18619410 37671 56180 fourthFixed90
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed92 : aboveWheel cut92 204663736 = 18545081 :=
  addSplit (p:=479) cut20 (cut91.take 71) 427272 18581739 36658 54768 fourthFixed91
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed93 : aboveWheel cut93 204663736 = 18509074 :=
  addSplit (p:=487) cut20 (cut92.take 72) 420254 18545081 36007 53865 fourthFixed92
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed94 : aboveWheel cut94 204663736 = 18473414 :=
  addSplit (p:=491) cut20 (cut93.take 73) 416830 18509074 35660 53428 fourthFixed93
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed95 : aboveWheel cut95 204663736 = 18438364 :=
  addSplit (p:=499) cut20 (cut94.take 74) 410147 18473414 35050 52568 fourthFixed94
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed96 : aboveWheel cut96 204663736 = 18403634 :=
  addSplit (p:=503) cut20 (cut95.take 75) 406886 18438364 34730 52152 fourthFixed95
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed97 : aboveWheel cut97 204663736 = 18369332 :=
  addSplit (p:=509) cut20 (cut96.take 76) 402089 18403634 34302 51541 fourthFixed96
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed98 : aboveWheel cut98 204663736 = 18335830 :=
  addSplit (p:=521) cut20 (cut97.take 77) 392828 18369332 33502 50351 fourthFixed97
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed99 : aboveWheel cut99 204663736 = 18302492 :=
  addSplit (p:=523) cut20 (cut98.take 78) 391326 18335830 33338 50156 fourthFixed98
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed100 : aboveWheel cut100 204663736 = 18270247 :=
  addSplit (p:=541) cut20 (cut99.take 79) 378306 18302492 32245 48490 fourthFixed99
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed101 : aboveWheel cut101 204663736 = 18238373 :=
  addSplit (p:=547) cut20 (cut100.take 80) 374156 18270247 31874 47957 fourthFixed100
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed102 : aboveWheel cut102 204663736 = 18207042 :=
  addSplit (p:=557) cut20 (cut101.take 81) 367439 18238373 31331 47101 fourthFixed101
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed103 : aboveWheel cut103 204663736 = 18176057 :=
  addSplit (p:=563) cut20 (cut102.take 82) 363523 18207042 30985 46595 fourthFixed102
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed104 : aboveWheel cut104 204663736 = 18145379 :=
  addSplit (p:=569) cut20 (cut103.take 83) 359690 18176057 30678 46106 fourthFixed103
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed105 : aboveWheel cut105 204663736 = 18114820 :=
  addSplit (p:=571) cut20 (cut104.take 84) 358430 18145379 30559 45941 fourthFixed104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed106 : aboveWheel cut106 204663736 = 18084559 :=
  addSplit (p:=577) cut20 (cut105.take 85) 354703 18114820 30261 45466 fourthFixed105
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthFixed107 : aboveWheel cut107 204663736 = 18054791 :=
  addSplit (p:=587) cut20 (cut106.take 86) 348660 18084559 29768 44689 fourthFixed106
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthCut_exact : orderedPrimes 589 = cut107++wheelBasis := by
  have s0 := ordered_extend 0 30
  have v0 : advanceCut 0 30 = [29,23,19,17,13,11,7,5,3,2] := by decide +kernel
  rw [v0, (show orderedPrimes 0 = [] by rfl)] at s0
  have s1 := ordered_extend 30 30
  have v1 : advanceCut 30 30 = [59,53,47,43,41,37,31] := by decide +kernel
  rw [v1, s0] at s1
  have s2 := ordered_extend 60 30
  have v2 : advanceCut 60 30 = [89,83,79,73,71,67,61] := by decide +kernel
  rw [v2, s1] at s2
  have s3 := ordered_extend 90 30
  have v3 : advanceCut 90 30 = [113,109,107,103,101,97] := by decide +kernel
  rw [v3, s2] at s3
  have s4 := ordered_extend 120 30
  have v4 : advanceCut 120 30 = [149,139,137,131,127] := by decide +kernel
  rw [v4, s3] at s4
  have s5 := ordered_extend 150 30
  have v5 : advanceCut 150 30 = [179,173,167,163,157,151] := by decide +kernel
  rw [v5, s4] at s5
  have s6 := ordered_extend 180 30
  have v6 : advanceCut 180 30 = [199,197,193,191,181] := by decide +kernel
  rw [v6, s5] at s6
  have s7 := ordered_extend 210 30
  have v7 : advanceCut 210 30 = [239,233,229,227,223,211] := by decide +kernel
  rw [v7, s6] at s7
  have s8 := ordered_extend 240 30
  have v8 : advanceCut 240 30 = [269,263,257,251,241] := by decide +kernel
  rw [v8, s7] at s8
  have s9 := ordered_extend 270 30
  have v9 : advanceCut 270 30 = [293,283,281,277,271] := by decide +kernel
  rw [v9, s8] at s9
  have s10 := ordered_extend 300 30
  have v10 : advanceCut 300 30 = [317,313,311,307] := by decide +kernel
  rw [v10, s9] at s10
  have s11 := ordered_extend 330 30
  have v11 : advanceCut 330 30 = [359,353,349,347,337,331] := by decide +kernel
  rw [v11, s10] at s11
  have s12 := ordered_extend 360 30
  have v12 : advanceCut 360 30 = [389,383,379,373,367] := by decide +kernel
  rw [v12, s11] at s12
  have s13 := ordered_extend 390 30
  have v13 : advanceCut 390 30 = [419,409,401,397] := by decide +kernel
  rw [v13, s12] at s13
  have s14 := ordered_extend 420 30
  have v14 : advanceCut 420 30 = [449,443,439,433,431,421] := by decide +kernel
  rw [v14, s13] at s14
  have s15 := ordered_extend 450 30
  have v15 : advanceCut 450 30 = [479,467,463,461,457] := by decide +kernel
  rw [v15, s14] at s15
  have s16 := ordered_extend 480 30
  have v16 : advanceCut 480 30 = [509,503,499,491,487] := by decide +kernel
  rw [v16, s15] at s16
  have s17 := ordered_extend 510 30
  have v17 : advanceCut 510 30 = [523,521] := by decide +kernel
  rw [v17, s16] at s17
  have s18 := ordered_extend 540 30
  have v18 : advanceCut 540 30 = [569,563,557,547,541] := by decide +kernel
  rw [v18, s17] at s18
  have s19 := ordered_extend 570 19
  have v19 : advanceCut 570 19 = [587,577,571] := by decide +kernel
  rw [v19, s18] at s19
  exact s19

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourth_survivors : roughCount 589 204663736 = 18054791 := by
  have valid := ordered_valid 589
  have pr := fun p h => ((in_ordered 589 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 204663736
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 204663736)] at count
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, fourthCut_exact, ←aboveWheel_eq]
  exact fourthFixed107

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction1024 : pairedTerms (packedRank rankData) 204663736 590 1024 = 2667969 := by
  let rows : List (ℕ × ℕ) := [(32,202034),(32,136748),(32,131502),(32,75822),(32,121371),(32,116946),(32,89385),(32,108362),(32,104380),(32,81166),(32,97557),(32,75659),(32,73668),(32,107104),(32,103862),(32,67086),(32,82119),(32,47686),(32,62235),(32,75787),(32,59404),(32,72142),(32,85089),(32,13993),(32,54285),(32,26530),(32,103861),(32,50734),(32,62523),(32,48754),(32,59875),(32,70300)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+0) 1024 = 2667969 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact here

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction2048 : pairedTerms (packedRank rankData) 204663736 590 2048 = 3826653 := by
  let rows : List (ℕ × ℕ) := [(32,46212),(32,45212),(32,44282),(32,43567),(32,32255),(32,52774),(32,31105),(32,30542),(32,60335),(32,39449),(32,19448),(32,47799),(32,56556),(32,18568),(32,54864),(32,27081),(32,53396),(32,17542),(32,34452),(32,33975),(32,33541),(32,41397),(32,32583),(32,40262),(32,39817),(32,31414),(32,38736),(32,7630),(32,22639),(32,29944),(32,22137),(32,29170)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+1024) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+1024) 1024 = 1158684 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1024) (b:=1024) (left:=2667969) (right:=1158684) correction1024 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction3072 : pairedTerms (packedRank rankData) 204663736 590 3072 = 4616713 := by
  let rows : List (ℕ × ℕ) := [(32,28754),(32,49786),(32,42144),(32,20839),(32,34279),(32,20400),(32,40222),(32,13225),(32,26230),(32,25894),(32,19276),(32,25382),(32,25105),(32,24807),(32,12301),(32,18288),(32,24043),(32,23850),(32,17732),(32,29215),(32,17300),(32,28641),(32,33994),(32,11229),(32,16703),(32,32965),(32,10879),(32,26955),(32,26737),(32,21175),(32,20943),(32,20767)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+2048) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+2048) 1024 = 790060 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=2048) (b:=1024) (left:=3826653) (right:=790060) correction2048 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction4096 : pairedTerms (packedRank rankData) 204663736 590 4096 = 5165297 := by
  let rows : List (ℕ × ℕ) := [(32,20538),(32,20372),(32,15166),(32,20004),(32,19818),(32,24508),(32,14570),(32,19257),(32,28670),(32,4731),(32,23409),(32,13968),(32,18464),(32,18296),(32,22628),(32,13472),(32,8896),(32,22050),(32,21875),(32,21693),(32,4287),(32,21321),(32,12668),(32,12569),(32,16629),(32,16504),(32,20448),(32,8120),(32,12108),(32,16007),(32,19803),(32,15735)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+3072) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+3072) 1024 = 548584 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=3072) (b:=1024) (left:=4616713) (right:=548584) correction3072 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction5120 : pairedTerms (packedRank rankData) 204663736 590 5120 = 5573274 := by
  let rows : List (ℕ × ℕ) := [(32,7814),(32,15528),(32,7718),(32,26728),(32,7576),(32,11231),(32,11140),(32,14733),(32,21934),(32,14486),(32,14401),(32,10720),(32,17719),(32,10566),(32,6982),(32,17338),(32,6871),(32,13664),(32,10163),(32,13438),(32,10008),(32,6616),(32,19734),(32,16329),(32,12933),(32,9641),(32,12795),(32,15813),(32,3144),(32,9345),(32,18585),(32,12284)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+4096) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+4096) 1024 = 407977 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=4096) (b:=1024) (left:=5165297) (right:=407977) correction4096 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction6144 : pairedTerms (packedRank rankData) 204663736 590 6144 = 5892213 := by
  let rows : List (ℕ × ℕ) := [(32,12185),(32,6073),(32,12028),(32,11951),(32,23685),(32,8816),(32,8752),(32,5795),(32,5746),(32,8569),(32,11353),(32,14064),(32,8366),(32,11079),(32,5507),(32,16361),(32,5414),(32,13448),(32,13325),(32,10568),(32,15725),(32,5203),(32,5175),(32,10277),(32,5109),(32,5075),(32,15091),(32,7488),(32,7432),(32,7374),(32,12206),(32,9699)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+5120) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+5120) 1024 = 318939 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=5120) (b:=1024) (left:=5573274) (right:=318939) correction5120 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction7168 : pairedTerms (packedRank rankData) 204663736 590 7168 = 6142044 := by
  let rows : List (ℕ × ℕ) := [(32,7221),(32,9557),(32,9476),(32,7073),(32,9374),(32,9309),(32,4620),(32,13773),(32,11379),(32,6773),(32,6730),(32,4454),(32,6649),(32,6581),(32,10861),(32,8632),(32,4299),(32,8519),(32,6343),(32,6304),(32,2080),(32,6212),(32,6170),(32,10216),(32,8114),(32,12097),(32,9991),(32,5951),(32,5906),(32,9741),(32,7743),(32,7683)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+6144) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+6144) 1024 = 249831 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=6144) (b:=1024) (left:=5892213) (right:=249831) correction6144 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction8192 : pairedTerms (packedRank rankData) 204663736 590 8192 = 6328645 := by
  let rows : List (ℕ × ℕ) := [(32,3816),(32,3790),(32,7524),(32,9320),(32,3701),(32,9192),(32,3654),(32,5425),(32,3599),(32,5363),(32,8869),(32,5285),(32,6980),(32,3471),(32,10317),(32,5118),(32,8471),(32,5050),(32,3342),(32,6648),(32,4943),(32,6562),(32,1632),(32,4840),(32,6407),(32,4765),(32,4728),(32,7810),(32,6185),(32,7659),(32,7602),(32,4533)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+7168) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+7168) 1024 = 186601 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=7168) (b:=1024) (left:=6142044) (right:=186601) correction7168 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction9216 : pairedTerms (packedRank rankData) 204663736 590 9216 = 6480148 := by
  let rows : List (ℕ × ℕ) := [(32,4497),(32,7437),(32,5903),(32,2923),(32,5790),(32,5748),(32,2849),(32,5665),(32,7007),(32,1390),(32,5525),(32,5477),(32,4082),(32,6741),(32,4009),(32,5284),(32,3927),(32,5202),(32,2580),(32,7665),(32,5066),(32,6277),(32,3723),(32,4912),(32,1223),(32,3628),(32,6000),(32,3566),(32,3537),(32,4669),(32,4623),(32,4578)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+8192) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+8192) 1024 = 151503 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=8192) (b:=1024) (left:=6328645) (right:=151503) correction8192 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction10240 : pairedTerms (packedRank rankData) 204663736 590 10240 = 6584862 := by
  let rows : List (ℕ × ℕ) := [(32,4536),(32,4503),(32,4449),(32,4408),(32,2191),(32,2178),(32,2161),(32,3206),(32,5284),(32,3147),(32,4158),(32,5136),(32,2033),(32,4018),(32,3978),(32,3940),(32,4869),(32,1929),(32,1910),(32,2850),(32,4699),(32,2789),(32,2755),(32,1808),(32,2694),(32,3561),(32,4394),(32,1739),(32,4306),(32,1707),(32,2537),(32,841)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+9216) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+9216) 1024 = 104714 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=9216) (b:=1024) (left:=6480148) (right:=104714) correction9216 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction11264 : pairedTerms (packedRank rankData) 204663736 590 11264 = 6659420 := by
  let rows : List (ℕ × ℕ) := [(32,4982),(32,3289),(32,1631),(32,3222),(32,2393),(32,1588),(32,1574),(32,3888),(32,3067),(32,2273),(32,3741),(32,1474),(32,1455),(32,2887),(32,2140),(32,2818),(32,2081),(32,2055),(32,2028),(32,2003),(32,3297),(32,1955),(32,1287),(32,2539),(32,1257),(32,1243),(32,1844),(32,2423),(32,1195),(32,2343),(32,2309),(32,2277)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+10240) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+10240) 1024 = 74558 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=10240) (b:=1024) (left:=6584862) (right:=74558) correction10240 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction12288 : pairedTerms (packedRank rankData) 204663736 590 12288 = 6708519 := by
  let rows : List (ℕ × ℕ) := [(32,1127),(32,2223),(32,2732),(32,2685),(32,1585),(32,1557),(32,1536),(32,2009),(32,994),(32,2444),(32,961),(32,952),(32,2809),(32,1832),(32,897),(32,891),(32,1748),(32,1722),(32,1687),(32,1646),(32,1620),(32,1979),(32,1553),(32,1519),(32,1485),(32,733),(32,1441),(32,1049),(32,1028),(32,1009),(32,1320),(32,326)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+11264) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+11264) 1024 = 49099 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=11264) (b:=1024) (left:=6659420) (right:=49099) correction11264 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction13312 : pairedTerms (packedRank rankData) 204663736 590 13312 = 6730596 := by
  let rows : List (ℕ × ℕ) := [(32,1258),(32,1543),(32,1195),(32,1163),(32,1127),(32,828),(32,530),(32,1039),(32,1003),(32,976),(32,710),(32,689),(32,447),(32,655),(32,840),(32,403),(32,959),(32,366),(32,714),(32,515),(32,329),(32,473),(32,451),(32,436),(32,282),(32,932),(32,495),(32,463),(32,326),(32,305),(32,192),(32,433)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+12288) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+12288) 1024 = 22077 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=12288) (b:=1024) (left:=6708519) (right:=22077) correction12288 here (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction13717 : pairedTerms (packedRank rankData) 204663736 590 13717 = 6732098 := by
  let rows : List (ℕ × ℕ) := [(32,454),(32,69),(32,128),(32,228),(32,154),(32,166),(32,37),(32,95),(32,79),(32,52),(32,31),(32,6),(21,3)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+13312) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+13312) 405 = 1502 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=13312) (b:=405) (left:=6730596) (right:=1502) correction13312 here (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem fourth_partner_endpoint : Nat.count Nat.Prime 204663737 = 11322799 := by
  let rank := packedRank rankData
  have reads : ∀ z < 360448, rank z = Nat.count Nat.Prime z := fun z hz => unifiedRank_sound z (by omega)
  have cut : Nat.count Nat.Prime 590 = 107 :=
    (reads 590 (by decide)).symm.trans (by decide +kernel : packedRank rankData 590 = 107)
  have sum := (pairedTerms_sum (packedRank rankData) 204663736 590 13717).symm.trans correction13717
  have p := @rank_interval_transfer 204663736 590 13717 360448 6732098 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads sum
  exact @count_from_meissel_values 589 204663736 18054791 107 6732098 11322799
    (by decide) (by decide) (by decide) fourth_survivors cut p (by decide)

namespace PartnerGap

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem window_step {hits ds : List ℕ} {base rank width delta : ℕ}
    (prime : ∀ p ∈ hits, p.Prime) (ok : good hits base ds = true)
    (initial : Nat.count Nat.Prime base = rank) (size : ds.length = width) (zeros : ds.count 0 = delta) :
    Nat.count Nat.Prime (base+width) = rank+delta := by
  have h := certify hits ds base prime ok
  rw [size,zeros,initial] at h
  exact h

private def thirdPrBlock0 : List ℕ := [80488327,80488333,80488361,80488381,80488399,80488403,80488411,80488417]
private def thirdSpan0 : List ℕ := [0,2,3,2,7,2,0,2,3,2,83,2,23,2,3,2,13,2,5,2,3,2,6211,2,19,2,3,2,5,2,37,2,3,2,0,2,2833,2,3,2,139,2,13,2,3,2,7,2,5,2,3,2,389,2,0,2,3,2,5,2,7,2,3,2,5347,2,47,2,3,2,11,2,0,2,3,2,0,2,5,2,3,2,127,2,0,2,3,2,5,2,0,2,3,2,13,2]
private theorem thirdPrimeOK0 : primeChecks thirdPrBlock0 = true := by decide +kernel
private theorem thirdSpanOK0 : good thirdPrBlock0 80488327 thirdSpan0 = true := by decide +kernel
private theorem thirdBoundary1 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488423 = 4696256 :=
  @window_step thirdPrBlock0 thirdSpan0 80488327 4696248 96 8
    (primes_of_checks thirdPrimeOK0) thirdSpanOK0 base
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock1 : List ℕ := [80488451,80488469,80488481]
private def thirdSpan1 : List ℕ := [103,2,3,2,19,2,7,2,3,2,7643,2,5,2,3,2,79,2,11,2,3,2,5,2,13,2,3,2,0,2,41,2,3,2,7,2,137,2,3,2,11,2,5,2,3,2,0,2,7,2,3,2,5,2,23,2,3,2,0,2,593,2,3,2,47,2,17,2,3,2,31,2,5,2,3,2,7,2,2657,2,3,2,5,2,11,2,3,2,71,2,7,2,3,2,2417,2]
private theorem thirdPrimeOK1 : primeChecks thirdPrBlock1 = true := by decide +kernel
private theorem thirdSpanOK1 : good thirdPrBlock1 80488423 thirdSpan1 = true := by decide +kernel
private theorem thirdBoundary2 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488519 = 4696259 :=
  @window_step thirdPrBlock1 thirdSpan1 80488423 4696256 96 3
    (primes_of_checks thirdPrimeOK1) thirdSpanOK1 (thirdBoundary1 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock2 : List ℕ := [80488537,80488547,80488553,80488571,80488607,80488613]
private def thirdSpan2 : List ℕ := [317,2,3,2,17,2,5,2,3,2,11,2,733,2,3,2,5,2,0,2,3,2,7,2,29,2,3,2,0,2,1871,2,3,2,0,2,5,2,3,2,73,2,43,2,3,2,5,2,59,2,3,2,0,2,11,2,3,2,13,2,19,2,3,2,7,2,5,2,3,2,353,2,17,2,3,2,5,2,7,2,3,2,29,2,13,2,3,2,0,2,53,2,3,2,0,2]
private theorem thirdPrimeOK2 : primeChecks thirdPrBlock2 = true := by decide +kernel
private theorem thirdSpanOK2 : good thirdPrBlock2 80488519 thirdSpan2 = true := by decide +kernel
private theorem thirdBoundary3 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488615 = 4696265 :=
  @window_step thirdPrBlock2 thirdSpan2 80488519 4696259 96 6
    (primes_of_checks thirdPrimeOK2) thirdSpanOK2 (thirdBoundary2 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock3 : List ℕ := [80488619,80488621,80488631,80488633,80488649,80488651,80488673,80488697]
private def thirdSpan3 : List ℕ := [5,2,3,2,0,2,0,2,3,2,5,2,131,2,3,2,0,2,0,2,3,2,7159,2,7,2,3,2,419,2,5,2,3,2,0,2,0,2,3,2,5,2,113,2,3,2,11,2,89,2,3,2,7,2,83,2,3,2,0,2,5,2,3,2,31,2,7,2,3,2,5,2,761,2,3,2,229,2,17,2,3,2,0,2,41,2,3,2,6521,2,5,2,3,2,7,2]
private theorem thirdPrimeOK3 : primeChecks thirdPrBlock3 = true := by decide +kernel
private theorem thirdSpanOK3 : good thirdPrBlock3 80488615 thirdSpan3 = true := by decide +kernel
private theorem thirdBoundary4 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488711 = 4696273 :=
  @window_step thirdPrBlock3 thirdSpan3 80488615 4696265 96 8
    (primes_of_checks thirdPrimeOK3) thirdSpanOK3 (thirdBoundary3 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock4 : List ℕ := [80488711,80488763,80488787,80488789]
private def thirdSpan4 : List ℕ := [0,2,3,2,5,2,29,2,3,2,277,2,7,2,3,2,11,2,1217,2,3,2,13,2,5,2,3,2,613,2,31,2,3,2,5,2,239,2,3,2,7,2,23,2,3,2,97,2,13,2,3,2,0,2,5,2,3,2,19,2,11,2,3,2,5,2,919,2,3,2,41,2,263,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,23,2,37,2,3,2,5,2]
private theorem thirdPrimeOK4 : primeChecks thirdPrBlock4 = true := by decide +kernel
private theorem thirdSpanOK4 : good thirdPrBlock4 80488711 thirdSpan4 = true := by decide +kernel
private theorem thirdBoundary5 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488807 = 4696277 :=
  @window_step thirdPrBlock4 thirdSpan4 80488711 4696273 96 4
    (primes_of_checks thirdPrimeOK4) thirdSpanOK4 (thirdBoundary4 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock5 : List ℕ := [80488813,80488817,80488831,80488847,80488867,80488871]
private def thirdSpan5 : List ℕ := [7,2,3,2,13,2,0,2,3,2,0,2,43,2,3,2,167,2,5,2,3,2,17,2,0,2,3,2,5,2,11,2,3,2,89,2,3181,2,3,2,0,2,7,2,3,2,587,2,5,2,3,2,11,2,3163,2,3,2,5,2,0,2,3,2,0,2,4597,2,3,2,7,2,283,2,3,2,19,2,5,2,3,2,13,2,7,2,3,2,5,2,17,2,3,2,3109,2]
private theorem thirdPrimeOK5 : primeChecks thirdPrBlock5 = true := by decide +kernel
private theorem thirdSpanOK5 : good thirdPrBlock5 80488807 thirdSpan5 = true := by decide +kernel
private theorem thirdBoundary6 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488903 = 4696283 :=
  @window_step thirdPrBlock5 thirdSpan5 80488807 4696277 96 6
    (primes_of_checks thirdPrimeOK5) thirdSpanOK5 (thirdBoundary5 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock6 : List ℕ := [80488907,80488943,80488973,80488987]
private def thirdSpan6 : List ℕ := [11,2,3,2,0,2,67,2,3,2,79,2,5,2,3,2,7,2,19,2,3,2,5,2,31,2,3,2,17,2,7,2,3,2,23,2,241,2,3,2,0,2,5,2,3,2,29,2,61,2,3,2,5,2,47,2,3,2,7,2,4457,2,3,2,13,2,11,2,3,2,0,2,5,2,3,2,109,2,1307,2,3,2,5,2,0,2,3,2,11,2,13,2,3,2,19,2]
private theorem thirdPrimeOK6 : primeChecks thirdPrBlock6 = true := by decide +kernel
private theorem thirdSpanOK6 : good thirdPrBlock6 80488903 thirdSpan6 = true := by decide +kernel
private theorem thirdBoundary7 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488999 = 4696287 :=
  @window_step thirdPrBlock6 thirdSpan6 80488903 4696283 96 4
    (primes_of_checks thirdPrimeOK6) thirdSpanOK6 (thirdBoundary6 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock7 : List ℕ := [80489011,80489047,80489053,80489063,80489081,80489093]
private def thirdSpan7 : List ℕ := [17,2,3,2,7,2,5,2,3,2,3709,2,0,2,3,2,5,2,7,2,3,2,101,2,37,2,3,2,41,2,23,2,3,2,17,2,5,2,3,2,59,2,103,2,3,2,5,2,0,2,3,2,31,2,0,2,3,2,11,2,7,2,3,2,0,2,5,2,3,2,3319,2,13,2,3,2,5,2,43,2,3,2,0,2,5323,2,3,2,7,2,1087,2,3,2,0,2]
private theorem thirdPrimeOK7 : primeChecks thirdPrBlock7 = true := by decide +kernel
private theorem thirdSpanOK7 : good thirdPrBlock7 80488999 thirdSpan7 = true := by decide +kernel
private theorem thirdBoundary8 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489095 = 4696293 :=
  @window_step thirdPrBlock7 thirdSpan7 80488999 4696287 96 6
    (primes_of_checks thirdPrimeOK7) thirdSpanOK7 (thirdBoundary7 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock8 : List ℕ := [80489099,80489107,80489131,80489137,80489141,80489147,80489173,80489179,80489183]
private def thirdSpan8 : List ℕ := [5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,19,2,31,2,3,2,7937,2,191,2,3,2,11,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,0,2,13,2,3,2,317,2,5,2,3,2,859,2,3761,2,3,2,5,2,11,2,3,2,7,2,0,2,3,2,67,2,0,2,3,2,0,2,5,2,3,2,11,2]
private theorem thirdPrimeOK8 : primeChecks thirdPrBlock8 = true := by decide +kernel
private theorem thirdSpanOK8 : good thirdPrBlock8 80489095 thirdSpan8 = true := by decide +kernel
private theorem thirdBoundary9 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489191 = 4696302 :=
  @window_step thirdPrBlock8 thirdSpan8 80489095 4696293 96 9
    (primes_of_checks thirdPrimeOK8) thirdSpanOK8 (thirdBoundary8 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock9 : List ℕ := [80489209,80489231,80489243,80489251,80489257,80489261,80489267]
private def thirdSpan9 : List ℕ := [41,2,3,2,5,2,89,2,3,2,13,2,17,2,3,2,677,2,0,2,3,2,7,2,5,2,3,2,1103,2,71,2,3,2,5,2,7,2,3,2,0,2,11,2,3,2,17,2,29,2,3,2,0,2,5,2,3,2,43,2,0,2,3,2,5,2,0,2,3,2,0,2,19,2,3,2,0,2,7,2,3,2,41,2,5,2,3,2,13,2,137,2,3,2,5,2]
private theorem thirdPrimeOK9 : primeChecks thirdPrBlock9 = true := by decide +kernel
private theorem thirdSpanOK9 : good thirdPrBlock9 80489191 thirdSpan9 = true := by decide +kernel
private theorem thirdBoundary10 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489287 = 4696309 :=
  @window_step thirdPrBlock9 thirdSpan9 80489191 4696302 96 7
    (primes_of_checks thirdPrimeOK9) thirdSpanOK9 (thirdBoundary9 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock10 : List ℕ := [80489287,80489303,80489323,80489327,80489341,80489369,80489371]
private def thirdSpan10 : List ℕ := [0,2,3,2,4831,2,4153,2,3,2,7,2,11,2,3,2,0,2,5,2,3,2,263,2,7,2,3,2,5,2,61,2,3,2,11,2,0,2,3,2,0,2,2087,2,3,2,47,2,5,2,3,2,7,2,0,2,3,2,5,2,157,2,3,2,23,2,7,2,3,2,13,2,107,2,3,2,71,2,5,2,3,2,0,2,0,2,3,2,5,2,19,2,3,2,7,2]
private theorem thirdPrimeOK10 : primeChecks thirdPrBlock10 = true := by decide +kernel
private theorem thirdSpanOK10 : good thirdPrBlock10 80489287 thirdSpan10 = true := by decide +kernel
private theorem thirdBoundary11 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489383 = 4696316 :=
  @window_step thirdPrBlock10 thirdSpan10 80489287 4696309 96 7
    (primes_of_checks thirdPrimeOK10) thirdSpanOK10 (thirdBoundary10 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock11 : List ℕ := [80489399,80489401,80489419,80489447,80489473,80489477]
private def thirdSpan11 : List ℕ := [13,2,3,2,11,2,5879,2,3,2,37,2,5,2,3,2,0,2,0,2,3,2,5,2,17,2,3,2,3343,2,29,2,3,2,337,2,0,2,3,2,7,2,5,2,3,2,827,2,11,2,3,2,5,2,7,2,3,2,17,2,23,2,3,2,0,2,1721,2,3,2,11,2,5,2,3,2,1511,2,13,2,3,2,5,2,37,2,3,2,29,2,0,2,3,2,0,2]
private theorem thirdPrimeOK11 : primeChecks thirdPrBlock11 = true := by decide +kernel
private theorem thirdSpanOK11 : good thirdPrBlock11 80489383 thirdSpan11 = true := by decide +kernel
private theorem thirdBoundary12 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489479 = 4696322 :=
  @window_step thirdPrBlock11 thirdSpan11 80489383 4696316 96 6
    (primes_of_checks thirdPrimeOK11) thirdSpanOK11 (thirdBoundary11 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock12 : List ℕ := [80489483,80489503,80489527,80489551]
private def thirdSpan12 : List ℕ := [7,2,3,2,0,2,5,2,3,2,23,2,19,2,3,2,5,2,11,2,3,2,191,2,0,2,3,2,7,2,17,2,3,2,13,2,5,2,3,2,11,2,7,2,3,2,5,2,0,2,3,2,1747,2,97,2,3,2,211,2,13,2,3,2,17,2,5,2,3,2,7,2,0,2,3,2,5,2,503,2,3,2,61,2,7,2,3,2,19,2,3221,2,3,2,107,2]
private theorem thirdPrimeOK12 : primeChecks thirdPrBlock12 = true := by decide +kernel
private theorem thirdSpanOK12 : good thirdPrBlock12 80489479 thirdSpan12 = true := by decide +kernel
private theorem thirdBoundary13 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489575 = 4696326 :=
  @window_step thirdPrBlock12 thirdSpan12 80489479 4696322 96 4
    (primes_of_checks thirdPrimeOK12) thirdSpanOK12 (thirdBoundary12 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock13 : List ℕ := [80489603,80489623,80489639,80489641,80489657]
private def thirdSpan13 : List ℕ := [5,2,3,2,67,2,23,2,3,2,5,2,29,2,3,2,7,2,43,2,3,2,4919,2,311,2,3,2,0,2,5,2,3,2,31,2,17,2,3,2,5,2,13,2,3,2,5009,2,0,2,3,2,23,2,11,2,3,2,7,2,5,2,3,2,0,2,0,2,3,2,5,2,7,2,3,2,11,2,1637,2,3,2,0,2,103,2,3,2,739,2,5,2,3,2,13,2]
private theorem thirdPrimeOK13 : primeChecks thirdPrBlock13 = true := by decide +kernel
private theorem thirdSpanOK13 : good thirdPrBlock13 80489575 thirdSpan13 = true := by decide +kernel
private theorem thirdBoundary14 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489671 = 4696331 :=
  @window_step thirdPrBlock13 thirdSpan13 80489575 4696326 96 5
    (primes_of_checks thirdPrimeOK13) thirdSpanOK13 (thirdBoundary13 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock14 : List ℕ := [80489687,80489693,80489699,80489707,80489711,80489741,80489743]
private def thirdSpan14 : List ℕ := [31,2,3,2,5,2,179,2,3,2,19,2,41,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,0,2,5527,2,3,2,5,2,0,2,3,2,0,2,17,2,3,2,7,2,19,2,3,2,479,2,5,2,3,2,199,2,7,2,3,2,5,2,293,2,3,2,0,2,0,2,3,2,13,2,5309,2,3,2,691,2,5,2,3,2,7,2,11,2,3,2,5,2]
private theorem thirdPrimeOK14 : primeChecks thirdPrBlock14 = true := by decide +kernel
private theorem thirdSpanOK14 : good thirdPrBlock14 80489671 thirdSpan14 = true := by decide +kernel
private theorem thirdBoundary15 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489767 = 4696338 :=
  @window_step thirdPrBlock14 thirdSpan14 80489671 4696331 96 7
    (primes_of_checks thirdPrimeOK14) thirdSpanOK14 (thirdBoundary14 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock15 : List ℕ := [80489767,80489771,80489779,80489813,80489839]
private def thirdSpan15 : List ℕ := [0,2,3,2,0,2,7,2,3,2,1153,2,0,2,3,2,11,2,5,2,3,2,71,2,1019,2,3,2,5,2,1129,2,3,2,7,2,47,2,3,2,173,2,1607,2,3,2,0,2,5,2,3,2,29,2,3001,2,3,2,5,2,11,2,3,2,83,2,19,2,3,2,37,2,0,2,3,2,7,2,5,2,3,2,11,2,13,2,3,2,5,2,7,2,3,2,79,2]
private theorem thirdPrimeOK15 : primeChecks thirdPrBlock15 = true := by decide +kernel
private theorem thirdSpanOK15 : good thirdPrBlock15 80489767 thirdSpan15 = true := by decide +kernel
private theorem thirdBoundary16 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489863 = 4696343 :=
  @window_step thirdPrBlock15 thirdSpan15 80489767 4696338 96 5
    (primes_of_checks thirdPrimeOK15) thirdSpanOK15 (thirdBoundary15 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock16 : List ℕ := [80489863,80489869,80489891,80489953]
private def thirdSpan16 : List ℕ := [0,2,3,2,7213,2,0,2,3,2,73,2,5,2,3,2,4217,2,53,2,3,2,5,2,227,2,3,2,0,2,11,2,3,2,47,2,7,2,3,2,13,2,5,2,3,2,19,2,37,2,3,2,5,2,17,2,3,2,97,2,401,2,3,2,7,2,13,2,3,2,127,2,5,2,3,2,4241,2,7,2,3,2,5,2,19,2,3,2,17,2,0,2,3,2,6569,2]
private theorem thirdPrimeOK16 : primeChecks thirdPrBlock16 = true := by decide +kernel
private theorem thirdSpanOK16 : good thirdPrBlock16 80489863 thirdSpan16 = true := by decide +kernel
private theorem thirdBoundary17 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489959 = 4696347 :=
  @window_step thirdPrBlock16 thirdSpan16 80489863 4696343 96 4
    (primes_of_checks thirdPrimeOK16) thirdSpanOK16 (thirdBoundary16 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock17 : List ℕ := [80489963,80489989,80490017,80490029,80490037]
private def thirdSpan17 : List ℕ := [11,2,3,2,0,2,5,2,3,2,7,2,6277,2,3,2,5,2,1291,2,3,2,11,2,7,2,3,2,53,2,0,2,3,2,29,2,5,2,3,2,443,2,107,2,3,2,5,2,13,2,3,2,7,2,113,2,3,2,0,2,17,2,3,2,19,2,5,2,3,2,0,2,101,2,3,2,5,2,0,2,3,2,23,2,31,2,3,2,11,2,61,2,3,2,7,2]
private theorem thirdPrimeOK17 : primeChecks thirdPrBlock17 = true := by decide +kernel
private theorem thirdSpanOK17 : good thirdPrBlock17 80489959 thirdSpan17 = true := by decide +kernel
private theorem thirdBoundary18 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490055 = 4696352 :=
  @window_step thirdPrBlock17 thirdSpan17 80489959 4696347 96 5
    (primes_of_checks thirdPrimeOK17) thirdSpanOK17 (thirdBoundary17 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock18 : List ℕ := [80490077,80490079,80490089,80490107,80490119,80490149]
private def thirdSpan18 : List ℕ := [5,2,3,2,13,2,19,2,3,2,5,2,7,2,3,2,103,2,71,2,3,2,0,2,0,2,3,2,233,2,5,2,3,2,0,2,11,2,3,2,5,2,151,2,3,2,59,2,137,2,3,2,0,2,7,2,3,2,11,2,5,2,3,2,0,2,17,2,3,2,5,2,199,2,3,2,383,2,23,2,3,2,7,2,461,2,3,2,2027,2,5,2,3,2,0,2]
private theorem thirdPrimeOK18 : primeChecks thirdPrBlock18 = true := by decide +kernel
private theorem thirdSpanOK18 : good thirdPrBlock18 80490055 thirdSpan18 = true := by decide +kernel
private theorem thirdBoundary19 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490151 = 4696358 :=
  @window_step thirdPrBlock18 thirdSpan18 80490055 4696352 96 6
    (primes_of_checks thirdPrimeOK18) thirdSpanOK18 (thirdBoundary18 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock19 : List ℕ := [80490169,80490173,80490191,80490203,80490217,80490227]
private def thirdSpan19 : List ℕ := [7,2,3,2,5,2,11,2,3,2,2999,2,13,2,3,2,29,2,0,2,3,2,0,2,5,2,3,2,7,2,239,2,3,2,5,2,127,2,3,2,0,2,7,2,3,2,499,2,53,2,3,2,0,2,5,2,3,2,761,2,439,2,3,2,5,2,0,2,3,2,7,2,11,2,3,2,0,2,31,2,3,2,101,2,5,2,3,2,113,2,13,2,3,2,5,2]
private theorem thirdPrimeOK19 : primeChecks thirdPrBlock19 = true := by decide +kernel
private theorem thirdSpanOK19 : good thirdPrBlock19 80490151 thirdSpan19 = true := by decide +kernel
private theorem thirdBoundary20 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490247 = 4696364 :=
  @window_step thirdPrBlock19 thirdSpan19 80490151 4696358 96 6
    (primes_of_checks thirdPrimeOK19) thirdSpanOK19 (thirdBoundary19 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock20 : List ℕ := [80490253,80490269,80490301,80490331]
private def thirdSpan20 : List ℕ := [149,2,3,2,19,2,0,2,3,2,17,2,2609,2,3,2,7,2,5,2,3,2,0,2,23,2,3,2,5,2,7,2,3,2,37,2,29,2,3,2,109,2,11,2,3,2,13,2,5,2,3,2,1693,2,0,2,3,2,5,2,2069,2,3,2,11,2,139,2,3,2,23,2,7,2,3,2,293,2,5,2,3,2,83,2,0,2,3,2,5,2,59,2,3,2,29,2]
private theorem thirdPrimeOK20 : primeChecks thirdPrBlock20 = true := by decide +kernel
private theorem thirdSpanOK20 : good thirdPrBlock20 80490247 thirdSpan20 = true := by decide +kernel
private theorem thirdBoundary21 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490343 = 4696368 :=
  @window_step thirdPrBlock20 thirdSpan20 80490247 4696364 96 4
    (primes_of_checks thirdPrimeOK20) thirdSpanOK20 (thirdBoundary20 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock21 : List ℕ := [80490343,80490349,80490373,80490379,80490391,80490401]
private def thirdSpan21 : List ℕ := [0,2,3,2,7,2,0,2,3,2,31,2,5,2,3,2,17,2,7,2,3,2,5,2,43,2,3,2,13,2,0,2,3,2,11,2,0,2,3,2,67,2,5,2,3,2,7,2,0,2,3,2,5,2,13,2,3,2,0,2,7,2,3,2,1697,2,23,2,3,2,1847,2,5,2,3,2,4283,2,11,2,3,2,5,2,17,2,3,2,7,2,3917,2,3,2,1553,2]
private theorem thirdPrimeOK21 : primeChecks thirdPrBlock21 = true := by decide +kernel
private theorem thirdSpanOK21 : good thirdPrBlock21 80490343 thirdSpan21 = true := by decide +kernel
private theorem thirdBoundary22 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490439 = 4696374 :=
  @window_step thirdPrBlock21 thirdSpan21 80490343 4696368 96 6
    (primes_of_checks thirdPrimeOK21) thirdSpanOK21 (thirdBoundary21 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock22 : List ℕ := [80490439,80490451,80490463,80490469,80490481,80490511,80490533]
private def thirdSpan22 : List ℕ := [0,2,3,2,11,2,5,2,3,2,13,2,0,2,3,2,5,2,29,2,3,2,17,2,0,2,3,2,347,2,0,2,3,2,7,2,5,2,3,2,19,2,0,2,3,2,5,2,7,2,3,2,6089,2,79,2,3,2,7001,2,71,2,3,2,37,2,5,2,3,2,11,2,0,2,3,2,5,2,19,2,3,2,541,2,229,2,3,2,13,2,7,2,3,2,0,2]
private theorem thirdPrimeOK22 : primeChecks thirdPrBlock22 = true := by decide +kernel
private theorem thirdSpanOK22 : good thirdPrBlock22 80490439 thirdSpan22 = true := by decide +kernel
private theorem thirdBoundary23 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490535 = 4696381 :=
  @window_step thirdPrBlock22 thirdSpan22 80490439 4696374 96 7
    (primes_of_checks thirdPrimeOK22) thirdSpanOK22 (thirdBoundary22 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock23 : List ℕ := [80490583,80490607,80490611,80490617,80490629]
private def thirdSpan23 : List ℕ := [5,2,3,2,31,2,163,2,3,2,5,2,23,2,3,2,3049,2,11,2,3,2,7,2,397,2,3,2,17,2,5,2,3,2,421,2,7,2,3,2,5,2,37,2,3,2,1151,2,0,2,3,2,1277,2,2659,2,3,2,19,2,5,2,3,2,7,2,31,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,0,2,11,2,3,2,53,2,5,2,3,2,0,2]
private theorem thirdPrimeOK23 : primeChecks thirdPrBlock23 = true := by decide +kernel
private theorem thirdSpanOK23 : good thirdPrBlock23 80490535 thirdSpan23 = true := by decide +kernel
private theorem thirdBoundary24 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490631 = 4696386 :=
  @window_step thirdPrBlock23 thirdSpan23 80490535 4696381 96 5
    (primes_of_checks thirdPrimeOK23) thirdSpanOK23 (thirdBoundary23 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock24 : List ℕ := [80490653,80490671,80490673,80490677,80490679,80490703,80490721]
private def thirdSpan24 : List ℕ := [13,2,3,2,5,2,101,2,3,2,7,2,107,2,3,2,191,2,47,2,3,2,0,2,5,2,3,2,61,2,83,2,3,2,5,2,41,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,29,2,59,2,3,2,5,2,7,2,3,2,151,2,0,2,3,2,11,2,13,2,3,2,389,2,5,2,3,2,467,2,0,2,3,2,5,2]
private theorem thirdPrimeOK24 : primeChecks thirdPrBlock24 = true := by decide +kernel
private theorem thirdSpanOK24 : good thirdPrBlock24 80490631 thirdSpan24 = true := by decide +kernel
private theorem thirdBoundary25 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490727 = 4696393 :=
  @window_step thirdPrBlock24 thirdSpan24 80490631 4696386 96 7
    (primes_of_checks thirdPrimeOK24) thirdSpanOK24 (thirdBoundary24 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock25 : List ℕ := [80490727,80490737,80490769,80490779,80490793,80490811]
private def thirdSpan25 : List ℕ := [0,2,3,2,23,2,17,2,3,2,0,2,7,2,3,2,47,2,5,2,3,2,41,2,11,2,3,2,5,2,8431,2,3,2,13,2,2731,2,3,2,7,2,0,2,3,2,11,2,5,2,3,2,0,2,7,2,3,2,5,2,13,2,3,2,409,2,0,2,3,2,43,2,37,2,3,2,211,2,5,2,3,2,7,2,0,2,3,2,5,2,11,2,3,2,19,2]
private theorem thirdPrimeOK25 : primeChecks thirdPrBlock25 = true := by decide +kernel
private theorem thirdSpanOK25 : good thirdPrBlock25 80490727 thirdSpan25 = true := by decide +kernel
private theorem thirdBoundary26 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490823 = 4696399 :=
  @window_step thirdPrBlock25 thirdSpan25 80490727 4696393 96 6
    (primes_of_checks thirdPrimeOK25) thirdSpanOK25 (thirdBoundary25 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock26 : List ℕ := [80490829,80490899]
private def thirdSpan26 : List ℕ := [7,2,3,2,83,2,0,2,3,2,2333,2,5,2,3,2,11,2,4259,2,3,2,5,2,7823,2,3,2,7,2,521,2,3,2,107,2,19,2,3,2,29,2,5,2,3,2,17,2,7411,2,3,2,5,2,859,2,3,2,181,2,11,2,3,2,263,2,6067,2,3,2,7,2,5,2,3,2,0,2,1361,2,3,2,5,2,7,2,3,2,31,2,41,2,3,2,13,2]
private theorem thirdPrimeOK26 : primeChecks thirdPrBlock26 = true := by decide +kernel
private theorem thirdSpanOK26 : good thirdPrBlock26 80490823 thirdSpan26 = true := by decide +kernel
private theorem thirdBoundary27 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490919 = 4696401 :=
  @window_step thirdPrBlock26 thirdSpan26 80490823 4696399 96 2
    (primes_of_checks thirdPrimeOK26) thirdSpanOK26 (thirdBoundary26 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock27 : List ℕ := [80490929,80490959,80490983,80490997,80491001,80491009]
private def thirdSpan27 : List ℕ := [67,2,3,2,199,2,5,2,3,2,0,2,47,2,3,2,5,2,17,2,3,2,53,2,13,2,3,2,37,2,7,2,3,2,457,2,5,2,3,2,0,2,23,2,3,2,5,2,79,2,3,2,11,2,19,2,3,2,7,2,29,2,3,2,0,2,5,2,3,2,983,2,7,2,3,2,5,2,0,2,3,2,0,2,151,2,3,2,23,2,0,2,3,2,8819,2]
private theorem thirdPrimeOK27 : primeChecks thirdPrBlock27 = true := by decide +kernel
private theorem thirdSpanOK27 : good thirdPrBlock27 80490919 thirdSpan27 = true := by decide +kernel
private theorem thirdBoundary28 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491015 = 4696407 :=
  @window_step thirdPrBlock27 thirdSpan27 80490919 4696401 96 6
    (primes_of_checks thirdPrimeOK27) thirdSpanOK27 (thirdBoundary27 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock28 : List ℕ := [80491043,80491051,80491057,80491063,80491079,80491091,80491093]
private def thirdSpan28 : List ℕ := [5,2,3,2,7,2,13,2,3,2,5,2,1171,2,3,2,359,2,7,2,3,2,11,2,17,2,3,2,0,2,5,2,3,2,19,2,0,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,71,2,2617,2,3,2,13,2,5,2,3,2,0,2,11,2,3,2,5,2,19,2,3,2,0,2,0,2,3,2,31,2,13,2,3,2,7,2,5,2,3,2,179,2]
private theorem thirdPrimeOK28 : primeChecks thirdPrBlock28 = true := by decide +kernel
private theorem thirdSpanOK28 : good thirdPrBlock28 80491015 thirdSpan28 = true := by decide +kernel
private theorem thirdBoundary29 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491111 = 4696414 :=
  @window_step thirdPrBlock28 thirdSpan28 80491015 4696407 96 7
    (primes_of_checks thirdPrimeOK28) thirdSpanOK28 (thirdBoundary28 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock29 : List ℕ := [80491121,80491123,80491127,80491129,80491139,80491183,80491189]
private def thirdSpan29 : List ℕ := [937,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,4139,2,5,2,3,2,0,2,17,2,3,2,5,2,11,2,3,2,13,2,29,2,3,2,419,2,7,2,3,2,19,2,5,2,3,2,11,2,3947,2,3,2,5,2,13,2,3,2,223,2,0,2,3,2,7,2,0,2,3,2,163,2,5,2,3,2,137,2,7,2,3,2,5,2]
private theorem thirdPrimeOK29 : primeChecks thirdPrBlock29 = true := by decide +kernel
private theorem thirdSpanOK29 : good thirdPrBlock29 80491111 thirdSpan29 = true := by decide +kernel
private theorem thirdBoundary30 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491207 = 4696421 :=
  @window_step thirdPrBlock29 thirdSpan29 80491111 4696414 96 7
    (primes_of_checks thirdPrimeOK29) thirdSpanOK29 (thirdBoundary29 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock30 : List ℕ := [80491217,80491219,80491223,80491273,80491297]
private def thirdSpan30 : List ℕ := [3469,2,3,2,29,2,11,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,7,2,157,2,3,2,5,2,23,2,3,2,41,2,7,2,3,2,131,2,227,2,3,2,3793,2,5,2,3,2,53,2,2221,2,3,2,5,2,5939,2,3,2,7,2,0,2,3,2,17,2,11,2,3,2,23,2,5,2,3,2,4639,2,1993,2,3,2,5,2,0,2,3,2,11,2]
private theorem thirdPrimeOK30 : primeChecks thirdPrBlock30 = true := by decide +kernel
private theorem thirdSpanOK30 : good thirdPrBlock30 80491207 thirdSpan30 = true := by decide +kernel
private theorem thirdBoundary31 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491303 = 4696426 :=
  @window_step thirdPrBlock30 thirdSpan30 80491207 4696421 96 5
    (primes_of_checks thirdPrimeOK30) thirdSpanOK30 (thirdBoundary30 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock31 : List ℕ := [80491303,80491319,80491337,80491339,80491343,80491357,80491361,80491363,80491373,80491381,80491387]
private def thirdSpan31 : List ℕ := [0,2,3,2,13,2,569,2,3,2,7,2,5,2,3,2,0,2,67,2,3,2,5,2,7,2,3,2,719,2,13,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,241,2,71,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,11,2,7,2,3,2,0,2,5,2,3,2,17,2,0,2,3,2,5,2,0,2,3,2,19,2,313,2,3,2,7,2]
private theorem thirdPrimeOK31 : primeChecks thirdPrBlock31 = true := by decide +kernel
private theorem thirdSpanOK31 : good thirdPrBlock31 80491303 thirdSpan31 = true := by decide +kernel
private theorem thirdBoundary32 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491399 = 4696437 :=
  @window_step thirdPrBlock31 thirdSpan31 80491303 4696426 96 11
    (primes_of_checks thirdPrimeOK31) thirdSpanOK31 (thirdBoundary31 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock32 : List ℕ := [80491403,80491417,80491451,80491483]
private def thirdSpan32 : List ℕ := [43,2,3,2,0,2,5,2,3,2,307,2,7,2,3,2,5,2,0,2,3,2,23,2,1063,2,3,2,5107,2,19,2,3,2,11,2,5,2,3,2,7,2,79,2,3,2,5,2,17,2,3,2,0,2,7,2,3,2,127,2,7243,2,3,2,13,2,5,2,3,2,31,2,53,2,3,2,5,2,11,2,3,2,7,2,0,2,3,2,41,2,13,2,3,2,71,2]
private theorem thirdPrimeOK32 : primeChecks thirdPrBlock32 = true := by decide +kernel
private theorem thirdSpanOK32 : good thirdPrBlock32 80491399 thirdSpan32 = true := by decide +kernel
private theorem thirdBoundary33 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491495 = 4696441 :=
  @window_step thirdPrBlock32 thirdSpan32 80491399 4696437 96 4
    (primes_of_checks thirdPrimeOK32) thirdSpanOK32 (thirdBoundary32 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock33 : List ℕ := [80491507,80491529,80491553,80491561,80491573]
private def thirdSpan33 : List ℕ := [5,2,3,2,11,2,29,2,3,2,5,2,0,2,3,2,89,2,23,2,3,2,59,2,163,2,3,2,7,2,5,2,3,2,0,2,31,2,3,2,5,2,7,2,3,2,13,2,11,2,3,2,563,2,17,2,3,2,0,2,5,2,3,2,23,2,0,2,3,2,5,2,13,2,3,2,43,2,0,2,3,2,53,2,7,2,3,2,17,2,5,2,3,2,47,2]
private theorem thirdPrimeOK33 : primeChecks thirdPrBlock33 = true := by decide +kernel
private theorem thirdSpanOK33 : good thirdPrBlock33 80491495 thirdSpan33 = true := by decide +kernel
private theorem thirdBoundary34 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491591 = 4696446 :=
  @window_step thirdPrBlock33 thirdSpan33 80491495 4696441 96 5
    (primes_of_checks thirdPrimeOK33) thirdSpanOK33 (thirdBoundary33 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock34 : List ℕ := [80491591,80491633,80491637,80491643,80491679,80491681]
private def thirdSpan34 : List ℕ := [0,2,3,2,5,2,547,2,3,2,5087,2,541,2,3,2,7,2,11,2,3,2,37,2,5,2,3,2,13,2,7,2,3,2,5,2,223,2,3,2,11,2,0,2,3,2,0,2,197,2,3,2,0,2,5,2,3,2,7,2,17,2,3,2,5,2,19,2,3,2,821,2,7,2,3,2,97,2,433,2,3,2,2437,2,5,2,3,2,0,2,0,2,3,2,5,2]
private theorem thirdPrimeOK34 : primeChecks thirdPrBlock34 = true := by decide +kernel
private theorem thirdSpanOK34 : good thirdPrBlock34 80491591 thirdSpan34 = true := by decide +kernel
private theorem thirdBoundary35 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491687 = 4696452 :=
  @window_step thirdPrBlock34 thirdSpan34 80491591 4696446 96 6
    (primes_of_checks thirdPrimeOK34) thirdSpanOK34 (thirdBoundary34 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock35 : List ℕ := [80491699,80491721,80491727,80491739,80491759,80491769]
private def thirdSpan35 : List ℕ := [37,2,3,2,7,2,5011,2,3,2,11,2,0,2,3,2,139,2,5,2,3,2,283,2,127,2,3,2,5,2,31,2,3,2,0,2,13,2,3,2,0,2,6143,2,3,2,7,2,5,2,3,2,0,2,11,2,3,2,5,2,7,2,3,2,1949,2,17,2,3,2,61,2,0,2,3,2,11,2,5,2,3,2,0,2,19,2,3,2,5,2,47,2,3,2,449,2]
private theorem thirdPrimeOK35 : primeChecks thirdPrBlock35 = true := by decide +kernel
private theorem thirdSpanOK35 : good thirdPrBlock35 80491687 thirdSpan35 = true := by decide +kernel
private theorem thirdBoundary36 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491783 = 4696458 :=
  @window_step thirdPrBlock35 thirdSpan35 80491687 4696452 96 6
    (primes_of_checks thirdPrimeOK35) thirdSpanOK35 (thirdBoundary35 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock36 : List ℕ := [80491783,80491819,80491837,80491843,80491877]
private def thirdSpan36 : List ℕ := [0,2,3,2,17,2,7,2,3,2,191,2,5,2,3,2,1093,2,13,2,3,2,5,2,11,2,3,2,8221,2,109,2,3,2,7,2,0,2,3,2,83,2,5,2,3,2,11,2,7,2,3,2,5,2,0,2,3,2,31,2,0,2,3,2,19,2,29,2,3,2,13,2,5,2,3,2,7,2,97,2,3,2,5,2,89,2,3,2,47,2,7,2,3,2,0,2]
private theorem thirdPrimeOK36 : primeChecks thirdPrBlock36 = true := by decide +kernel
private theorem thirdSpanOK36 : good thirdPrBlock36 80491783 thirdSpan36 = true := by decide +kernel
private theorem thirdBoundary37 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491879 = 4696463 :=
  @window_step thirdPrBlock36 thirdSpan36 80491783 4696458 96 5
    (primes_of_checks thirdPrimeOK36) thirdSpanOK36 (thirdBoundary36 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock37 : List ℕ := [80491913,80491921,80491933,80491949,80491951,80491963]
private def thirdSpan37 : List ℕ := [13,2,3,2,173,2,5,2,3,2,17,2,3329,2,3,2,5,2,41,2,3,2,7,2,31,2,3,2,29,2,37,2,3,2,0,2,5,2,3,2,71,2,0,2,3,2,5,2,23,2,3,2,13,2,0,2,3,2,877,2,11,2,3,2,7,2,5,2,3,2,0,2,0,2,3,2,5,2,7,2,3,2,11,2,0,2,3,2,181,2,617,2,3,2,23,2]
private theorem thirdPrimeOK37 : primeChecks thirdPrBlock37 = true := by decide +kernel
private theorem thirdSpanOK37 : good thirdPrBlock37 80491879 thirdSpan37 = true := by decide +kernel
private theorem thirdBoundary38 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491975 = 4696469 :=
  @window_step thirdPrBlock37 thirdSpan37 80491879 4696463 96 6
    (primes_of_checks thirdPrimeOK37) thirdSpanOK37 (thirdBoundary37 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock38 : List ℕ := [80492017,80492029]
private def thirdSpan38 : List ℕ := [5,2,3,2,41,2,139,2,3,2,5,2,3491,2,3,2,17,2,991,2,3,2,2713,2,7,2,3,2,3347,2,5,2,3,2,13,2,857,2,3,2,5,2,0,2,3,2,137,2,29,2,3,2,7,2,0,2,3,2,131,2,5,2,3,2,6079,2,7,2,3,2,5,2,113,2,3,2,101,2,1933,2,3,2,37,2,17,2,3,2,73,2,5,2,3,2,7,2]
private theorem thirdPrimeOK38 : primeChecks thirdPrBlock38 = true := by decide +kernel
private theorem thirdSpanOK38 : good thirdPrBlock38 80491975 thirdSpan38 = true := by decide +kernel
private theorem thirdBoundary39 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492071 = 4696471 :=
  @window_step thirdPrBlock38 thirdSpan38 80491975 4696469 96 2
    (primes_of_checks thirdPrimeOK38) thirdSpanOK38 (thirdBoundary38 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock39 : List ℕ := [80492101,80492129]
private def thirdSpan39 : List ℕ := [11,2,3,2,5,2,577,2,3,2,29,2,7,2,3,2,13,2,31,2,3,2,11,2,5,2,3,2,977,2,0,2,3,2,5,2,53,2,3,2,7,2,13,2,3,2,199,2,353,2,3,2,61,2,5,2,3,2,0,2,37,2,3,2,5,2,11,2,3,2,107,2,41,2,3,2,397,2,271,2,3,2,7,2,5,2,3,2,11,2,17,2,3,2,5,2]
private theorem thirdPrimeOK39 : primeChecks thirdPrBlock39 = true := by decide +kernel
private theorem thirdSpanOK39 : good thirdPrBlock39 80492071 thirdSpan39 = true := by decide +kernel
private theorem thirdBoundary40 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492167 = 4696473 :=
  @window_step thirdPrBlock39 thirdSpan39 80492071 4696471 96 2
    (primes_of_checks thirdPrimeOK39) thirdSpanOK39 (thirdBoundary39 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock40 : List ℕ := [80492177,80492201,80492239,80492257,80492261]
private def thirdSpan40 : List ℕ := [7,2,3,2,163,2,43,2,3,2,0,2,1889,2,3,2,179,2,5,2,3,2,19,2,13,2,3,2,5,2,29,2,3,2,0,2,11,2,3,2,5851,2,7,2,3,2,31,2,5,2,3,2,127,2,1201,2,3,2,5,2,19,2,3,2,79,2,683,2,3,2,7,2,0,2,3,2,13,2,5,2,3,2,23,2,7,2,3,2,5,2,0,2,3,2,0,2]
private theorem thirdPrimeOK40 : primeChecks thirdPrBlock40 = true := by decide +kernel
private theorem thirdSpanOK40 : good thirdPrBlock40 80492167 thirdSpan40 = true := by decide +kernel
private theorem thirdBoundary41 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492263 = 4696478 :=
  @window_step thirdPrBlock40 thirdSpan40 80492167 4696473 96 5
    (primes_of_checks thirdPrimeOK40) thirdSpanOK40 (thirdBoundary40 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock41 : List ℕ := [80492287,80492299,80492311,80492317,80492327]
private def thirdSpan41 : List ℕ := [17,2,3,2,431,2,11,2,3,2,113,2,5,2,3,2,7,2,373,2,3,2,5,2,0,2,3,2,11,2,7,2,3,2,17,2,0,2,3,2,19,2,5,2,3,2,4729,2,0,2,3,2,5,2,0,2,3,2,7,2,317,2,3,2,0,2,181,2,3,2,149,2,5,2,3,2,3533,2,19,2,3,2,5,2,13,2,3,2,2377,2,37,2,3,2,11,2]
private theorem thirdPrimeOK41 : primeChecks thirdPrBlock41 = true := by decide +kernel
private theorem thirdSpanOK41 : good thirdPrBlock41 80492263 thirdSpan41 = true := by decide +kernel
private theorem thirdBoundary42 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492359 = 4696483 :=
  @window_step thirdPrBlock41 thirdSpan41 80492263 4696478 96 5
    (primes_of_checks thirdPrimeOK41) thirdSpanOK41 (thirdBoundary41 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock42 : List ℕ := [80492359,80492383,80492411,80492441]
private def thirdSpan42 : List ℕ := [0,2,3,2,7,2,5,2,3,2,1039,2,29,2,3,2,5,2,7,2,3,2,5503,2,0,2,3,2,23,2,41,2,3,2,67,2,5,2,3,2,13,2,11,2,3,2,5,2,1951,2,3,2,0,2,233,2,3,2,19,2,7,2,3,2,11,2,5,2,3,2,29,2,43,2,3,2,5,2,251,2,3,2,0,2,97,2,3,2,7,2,607,2,3,2,919,2]
private theorem thirdPrimeOK42 : primeChecks thirdPrBlock42 = true := by decide +kernel
private theorem thirdSpanOK42 : good thirdPrBlock42 80492359 thirdSpan42 = true := by decide +kernel
private theorem thirdBoundary43 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492455 = 4696487 :=
  @window_step thirdPrBlock42 thirdSpan42 80492359 4696483 96 4
    (primes_of_checks thirdPrimeOK42) thirdSpanOK42 (thirdBoundary42 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock43 : List ℕ := [80492483,80492507,80492509]
private def thirdSpan43 : List ℕ := [5,2,3,2,2029,2,7,2,3,2,5,2,11,2,3,2,41,2,127,2,3,2,13,2,23,2,3,2,0,2,5,2,3,2,7,2,211,2,3,2,5,2,163,2,3,2,17,2,7,2,3,2,0,2,0,2,3,2,151,2,5,2,3,2,223,2,8171,2,3,2,5,2,67,2,3,2,7,2,11,2,3,2,139,2,7529,2,3,2,103,2,5,2,3,2,347,2]
private theorem thirdPrimeOK43 : primeChecks thirdPrBlock43 = true := by decide +kernel
private theorem thirdSpanOK43 : good thirdPrBlock43 80492455 thirdSpan43 = true := by decide +kernel
private theorem thirdBoundary44 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492551 = 4696490 :=
  @window_step thirdPrBlock43 thirdSpan43 80492455 4696487 96 3
    (primes_of_checks thirdPrimeOK43) thirdSpanOK43 (thirdBoundary43 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock44 : List ℕ := [80492593,80492609,80492639,80492641]
private def thirdSpan44 : List ℕ := [4903,2,3,2,5,2,131,2,3,2,811,2,1907,2,3,2,757,2,17,2,3,2,7,2,5,2,3,2,59,2,13,2,3,2,5,2,7,2,3,2,1831,2,0,2,3,2,479,2,11,2,3,2,17,2,5,2,3,2,0,2,61,2,3,2,5,2,23,2,3,2,11,2,47,2,3,2,557,2,7,2,3,2,13,2,5,2,3,2,0,2,0,2,3,2,5,2]
private theorem thirdPrimeOK44 : primeChecks thirdPrBlock44 = true := by decide +kernel
private theorem thirdSpanOK44 : good thirdPrBlock44 80492551 thirdSpan44 = true := by decide +kernel
private theorem thirdBoundary45 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492647 = 4696494 :=
  @window_step thirdPrBlock44 thirdSpan44 80492551 4696490 96 4
    (primes_of_checks thirdPrimeOK44) thirdSpanOK44 (thirdBoundary44 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock45 : List ℕ := [80492677,80492681,80492693,80492701,80492707]
private def thirdSpan45 : List ℕ := [31,2,3,2,1733,2,83,2,3,2,7,2,13,2,3,2,23,2,5,2,3,2,643,2,7,2,3,2,5,2,0,2,3,2,0,2,19,2,3,2,11,2,43,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,13,2,7,2,3,2,41,2,29,2,3,2,37,2,5,2,3,2,1559,2,11,2,3,2,5,2,13,2,3,2,7,2]
private theorem thirdPrimeOK45 : primeChecks thirdPrBlock45 = true := by decide +kernel
private theorem thirdSpanOK45 : good thirdPrBlock45 80492647 thirdSpan45 = true := by decide +kernel
private theorem thirdBoundary46 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492743 = 4696499 :=
  @window_step thirdPrBlock45 thirdSpan45 80492647 4696494 96 5
    (primes_of_checks thirdPrimeOK45) thirdSpanOK45 (thirdBoundary45 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock46 : List ℕ := [80492747,80492761,80492767,80492779,80492803,80492809]
private def thirdSpan46 : List ℕ := [53,2,3,2,0,2,103,2,3,2,11,2,5,2,3,2,19,2,0,2,3,2,5,2,0,2,3,2,31,2,17,2,3,2,29,2,0,2,3,2,7,2,5,2,3,2,13,2,1483,2,3,2,5,2,7,2,3,2,23,2,0,2,3,2,17,2,0,2,3,2,229,2,5,2,3,2,11,2,197,2,3,2,5,2,1237,2,3,2,97,2,31,2,3,2,4679,2]
private theorem thirdPrimeOK46 : primeChecks thirdPrBlock46 = true := by decide +kernel
private theorem thirdSpanOK46 : good thirdPrBlock46 80492743 thirdSpan46 = true := by decide +kernel
private theorem thirdBoundary47 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492839 = 4696505 :=
  @window_step thirdPrBlock46 thirdSpan46 80492743 4696499 96 6
    (primes_of_checks thirdPrimeOK46) thirdSpanOK46 (thirdBoundary46 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock47 : List ℕ := [80492857,80492887,80492897]
private def thirdSpan47 : List ℕ := [7,2,3,2,137,2,5,2,3,2,53,2,5431,2,3,2,5,2,0,2,3,2,43,2,11,2,3,2,7,2,4691,2,3,2,19,2,5,2,3,2,233,2,7,2,3,2,5,2,0,2,3,2,1721,2,13,2,3,2,0,2,179,2,3,2,109,2,5,2,3,2,7,2,19,2,3,2,5,2,1049,2,3,2,173,2,7,2,3,2,1637,2,11,2,3,2,59,2]
private theorem thirdPrimeOK47 : primeChecks thirdPrBlock47 = true := by decide +kernel
private theorem thirdSpanOK47 : good thirdPrBlock47 80492839 thirdSpan47 = true := by decide +kernel
private theorem thirdBoundary48 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492935 = 4696508 :=
  @window_step thirdPrBlock47 thirdSpan47 80492839 4696505 96 3
    (primes_of_checks thirdPrimeOK47) thirdSpanOK47 (thirdBoundary47 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock48 : List ℕ := [80492953,80492959,80492969,80492983,80492989,80493001]
private def thirdSpan48 : List ℕ := [5,2,3,2,23,2,397,2,3,2,5,2,43,2,3,2,7,2,0,2,3,2,31,2,0,2,3,2,41,2,5,2,3,2,0,2,13,2,3,2,5,2,17,2,3,2,127,2,0,2,3,2,19,2,0,2,3,2,7,2,5,2,3,2,47,2,0,2,3,2,5,2,7,2,3,2,17,2,463,2,3,2,11,2,31,2,3,2,13,2,5,2,3,2,3323,2]
private theorem thirdPrimeOK48 : primeChecks thirdPrBlock48 = true := by decide +kernel
private theorem thirdSpanOK48 : good thirdPrBlock48 80492935 thirdSpan48 = true := by decide +kernel
private theorem thirdBoundary49 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493031 = 4696514 :=
  @window_step thirdPrBlock48 thirdSpan48 80492935 4696508 96 6
    (primes_of_checks thirdPrimeOK48) thirdSpanOK48 (thirdBoundary48 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock49 : List ℕ := [80493037,80493059,80493071,80493089,80493097,80493103,80493109]
private def thirdSpan49 : List ℕ := [23,2,3,2,5,2,0,2,3,2,6983,2,1433,2,3,2,389,2,7,2,3,2,181,2,5,2,3,2,0,2,11,2,3,2,5,2,29,2,3,2,0,2,809,2,3,2,7,2,17,2,3,2,11,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,13,2,0,2,3,2,4783,2,0,2,3,2,17,2,5,2,3,2,7,2,109,2,3,2,5,2]
private theorem thirdPrimeOK49 : primeChecks thirdPrBlock49 = true := by decide +kernel
private theorem thirdSpanOK49 : good thirdPrBlock49 80493031 thirdSpan49 = true := by decide +kernel
private theorem thirdBoundary50 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493127 = 4696521 :=
  @window_step thirdPrBlock49 thirdSpan49 80493031 4696514 96 7
    (primes_of_checks thirdPrimeOK49) thirdSpanOK49 (thirdBoundary49 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock50 : List ℕ := [80493137,80493163,80493173]
private def thirdSpan50 : List ℕ := [11,2,3,2,401,2,7,2,3,2,0,2,19,2,3,2,31,2,5,2,3,2,11,2,83,2,3,2,5,2,379,2,3,2,7,2,0,2,3,2,37,2,23,2,3,2,0,2,5,2,3,2,13,2,17,2,3,2,5,2,47,2,3,2,499,2,11,2,3,2,67,2,4621,2,3,2,7,2,5,2,3,2,41,2,107,2,3,2,5,2,7,2,3,2,61,2]
private theorem thirdPrimeOK50 : primeChecks thirdPrBlock50 = true := by decide +kernel
private theorem thirdSpanOK50 : good thirdPrBlock50 80493127 thirdSpan50 = true := by decide +kernel
private theorem thirdBoundary51 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493223 = 4696524 :=
  @window_step thirdPrBlock50 thirdSpan50 80493127 4696521 96 3
    (primes_of_checks thirdPrimeOK50) thirdSpanOK50 (thirdBoundary50 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock51 : List ℕ := [80493229,80493289]
private def thirdSpan51 : List ℕ := [2143,2,3,2,149,2,0,2,3,2,271,2,5,2,3,2,953,2,29,2,3,2,5,2,5881,2,3,2,307,2,19,2,3,2,13,2,7,2,3,2,101,2,5,2,3,2,677,2,229,2,3,2,5,2,241,2,3,2,11,2,13,2,3,2,7,2,0,2,3,2,281,2,5,2,3,2,29,2,7,2,3,2,5,2,23,2,3,2,199,2,7883,2,3,2,17,2]
private theorem thirdPrimeOK51 : primeChecks thirdPrBlock51 = true := by decide +kernel
private theorem thirdSpanOK51 : good thirdPrBlock51 80493223 thirdSpan51 = true := by decide +kernel
private theorem thirdBoundary52 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493319 = 4696526 :=
  @window_step thirdPrBlock51 thirdSpan51 80493223 4696524 96 2
    (primes_of_checks thirdPrimeOK51) thirdSpanOK51 (thirdBoundary51 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock52 : List ℕ := [80493319,80493323,80493349,80493359,80493383,80493409]
private def thirdSpan52 : List ℕ := [0,2,3,2,0,2,5,2,3,2,7,2,67,2,3,2,5,2,79,2,3,2,2393,2,7,2,3,2,11,2,0,2,3,2,23,2,5,2,3,2,0,2,13,2,3,2,5,2,19,2,3,2,7,2,41,2,3,2,43,2,53,2,3,2,0,2,5,2,3,2,37,2,11,2,3,2,5,2,883,2,3,2,433,2,113,2,3,2,283,2,0,2,3,2,7,2]
private theorem thirdPrimeOK52 : primeChecks thirdPrBlock52 = true := by decide +kernel
private theorem thirdSpanOK52 : good thirdPrBlock52 80493319 thirdSpan52 = true := by decide +kernel
private theorem thirdBoundary53 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493415 = 4696532 :=
  @window_step thirdPrBlock52 thirdSpan52 80493319 4696526 96 6
    (primes_of_checks thirdPrimeOK52) thirdSpanOK52 (thirdBoundary52 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock53 : List ℕ := [80493431,80493433,80493493]
private def thirdSpan53 : List ℕ := [5,2,3,2,17,2,3023,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,1087,2,13,2,3,2,19,2,5,2,3,2,2213,2,6397,2,3,2,5,2,11,2,3,2,337,2,37,2,3,2,1213,2,7,2,3,2,29,2,5,2,3,2,11,2,19,2,3,2,5,2,17,2,3,2,13,2,0,2,3,2,7,2,167,2,3,2,2087,2,5,2,3,2,2251,2]
private theorem thirdPrimeOK53 : primeChecks thirdPrBlock53 = true := by decide +kernel
private theorem thirdSpanOK53 : good thirdPrBlock53 80493415 thirdSpan53 = true := by decide +kernel
private theorem thirdBoundary54 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493511 = 4696535 :=
  @window_step thirdPrBlock53 thirdSpan53 80493415 4696532 96 3
    (primes_of_checks thirdPrimeOK53) thirdSpanOK53 (thirdBoundary53 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock54 : List ℕ := [80493533,80493541,80493547,80493559,80493571,80493593,80493601]
private def thirdSpan54 : List ℕ := [7,2,3,2,5,2,13,2,3,2,17,2,11,2,3,2,239,2,907,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,3433,2,7,2,3,2,19,2,0,2,3,2,47,2,5,2,3,2,13,2,0,2,3,2,5,2,31,2,3,2,7,2,23,2,3,2,61,2,11,2,3,2,0,2,5,2,3,2,67,2,0,2,3,2,5,2]
private theorem thirdPrimeOK54 : primeChecks thirdPrBlock54 = true := by decide +kernel
private theorem thirdSpanOK54 : good thirdPrBlock54 80493511 thirdSpan54 = true := by decide +kernel
private theorem thirdBoundary55 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493607 = 4696542 :=
  @window_step thirdPrBlock54 thirdSpan54 80493511 4696535 96 7
    (primes_of_checks thirdPrimeOK54) thirdSpanOK54 (thirdBoundary54 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock55 : List ℕ := [80493617,80493689]
private def thirdSpan55 : List ℕ := [97,2,3,2,11,2,173,2,3,2,0,2,41,2,3,2,7,2,5,2,3,2,23,2,1103,2,3,2,5,2,7,2,3,2,59,2,613,2,3,2,13,2,83,2,3,2,79,2,5,2,3,2,6619,2,5689,2,3,2,5,2,101,2,3,2,19,2,13,2,3,2,11,2,7,2,3,2,4637,2,5,2,3,2,0,2,17,2,3,2,5,2,53,2,3,2,31,2]
private theorem thirdPrimeOK55 : primeChecks thirdPrBlock55 = true := by decide +kernel
private theorem thirdSpanOK55 : good thirdPrBlock55 80493607 thirdSpan55 = true := by decide +kernel
private theorem thirdBoundary56 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493703 = 4696544 :=
  @window_step thirdPrBlock55 thirdSpan55 80493607 4696542 96 2
    (primes_of_checks thirdPrimeOK55) thirdSpanOK55 (thirdBoundary55 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock56 : List ℕ := [80493713,80493719,80493731,80493737,80493739,80493761,80493781,80493797]
private def thirdSpan56 : List ℕ := [191,2,3,2,7,2,19,2,3,2,0,2,5,2,3,2,0,2,7,2,3,2,5,2,701,2,3,2,0,2,67,2,3,2,0,2,0,2,3,2,11,2,5,2,3,2,7,2,13,2,3,2,5,2,211,2,3,2,0,2,7,2,3,2,23,2,509,2,3,2,373,2,5,2,3,2,103,2,0,2,3,2,5,2,11,2,3,2,7,2,17,2,3,2,0,2]
private theorem thirdPrimeOK56 : primeChecks thirdPrBlock56 = true := by decide +kernel
private theorem thirdSpanOK56 : good thirdPrBlock56 80493703 thirdSpan56 = true := by decide +kernel
private theorem thirdBoundary57 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493799 = 4696552 :=
  @window_step thirdPrBlock56 thirdSpan56 80493703 4696544 96 8
    (primes_of_checks thirdPrimeOK56) thirdSpanOK56 (thirdBoundary56 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock57 : List ℕ := [80493817,80493841,80493863,80493871,80493883]
private def thirdSpan57 : List ℕ := [563,2,3,2,13,2,5,2,3,2,11,2,79,2,3,2,5,2,0,2,3,2,29,2,19,2,3,2,17,2,13,2,3,2,7,2,5,2,3,2,293,2,0,2,3,2,5,2,7,2,3,2,1489,2,11,2,3,2,223,2,23,2,3,2,0,2,5,2,3,2,101,2,0,2,3,2,5,2,59,2,3,2,13,2,0,2,3,2,31,2,7,2,3,2,43,2]
private theorem thirdPrimeOK57 : primeChecks thirdPrBlock57 = true := by decide +kernel
private theorem thirdSpanOK57 : good thirdPrBlock57 80493799 thirdSpan57 = true := by decide +kernel
private theorem thirdBoundary58 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493895 = 4696557 :=
  @window_step thirdPrBlock57 thirdSpan57 80493799 4696552 96 5
    (primes_of_checks thirdPrimeOK57) thirdSpanOK57 (thirdBoundary57 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock58 : List ℕ := [80493901,80493913,80493923,80493983,80493989]
private def thirdSpan58 : List ℕ := [5,2,3,2,19,2,0,2,3,2,5,2,13,2,3,2,3571,2,0,2,3,2,7,2,11,2,3,2,0,2,5,2,3,2,17,2,7,2,3,2,5,2,19,2,3,2,11,2,251,2,3,2,41,2,31,2,3,2,61,2,5,2,3,2,7,2,73,2,3,2,5,2,1583,2,3,2,2237,2,7,2,3,2,2503,2,43,2,3,2,0,2,5,2,3,2,0,2]
private theorem thirdPrimeOK58 : primeChecks thirdPrBlock58 = true := by decide +kernel
private theorem thirdSpanOK58 : good thirdPrBlock58 80493895 thirdSpan58 = true := by decide +kernel
private theorem thirdBoundary59 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493991 = 4696562 :=
  @window_step thirdPrBlock58 thirdSpan58 80493895 4696557 96 5
    (primes_of_checks thirdPrimeOK58) thirdSpanOK58 (thirdBoundary58 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock59 : List ℕ := [80494019,80494021,80494039,80494061,80494069,80494079]
private def thirdSpan59 : List ℕ := [431,2,3,2,5,2,17,2,3,2,7,2,89,2,3,2,11,2,5407,2,3,2,19,2,5,2,3,2,0,2,0,2,3,2,5,2,3613,2,3,2,17,2,47,2,3,2,13,2,0,2,3,2,7,2,5,2,3,2,71,2,11,2,3,2,5,2,7,2,3,2,0,2,13,2,3,2,107,2,0,2,3,2,11,2,5,2,3,2,0,2,113,2,3,2,5,2]
private theorem thirdPrimeOK59 : primeChecks thirdPrBlock59 = true := by decide +kernel
private theorem thirdSpanOK59 : good thirdPrBlock59 80493991 thirdSpan59 = true := by decide +kernel
private theorem thirdBoundary60 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494087 = 4696568 :=
  @window_step thirdPrBlock59 thirdSpan59 80493991 4696562 96 6
    (primes_of_checks thirdPrimeOK59) thirdSpanOK59 (thirdBoundary59 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock60 : List ℕ := [80494087,80494091,80494093,80494103,80494109,80494123,80494153,80494157,80494159,80494163]
private def thirdSpan60 : List ℕ := [0,2,3,2,0,2,0,2,3,2,739,2,7,2,3,2,0,2,5,2,3,2,0,2,29,2,3,2,5,2,11,2,3,2,53,2,0,2,3,2,7,2,37,2,3,2,17,2,5,2,3,2,11,2,7,2,3,2,5,2,83,2,3,2,43,2,0,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,7,2,1301,2,3,2,5,2,4423,2,3,2,23,2]
private theorem thirdPrimeOK60 : primeChecks thirdPrBlock60 = true := by decide +kernel
private theorem thirdSpanOK60 : good thirdPrBlock60 80494087 thirdSpan60 = true := by decide +kernel
private theorem thirdBoundary61 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494183 = 4696578 :=
  @window_step thirdPrBlock60 thirdSpan60 80494087 4696568 96 10
    (primes_of_checks thirdPrimeOK60) thirdSpanOK60 (thirdBoundary60 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock61 : List ℕ := [80494217,80494223,80494229,80494243,80494247]
private def thirdSpan61 : List ℕ := [7,2,3,2,229,2,97,2,3,2,13,2,5,2,3,2,257,2,17,2,3,2,5,2,719,2,3,2,7,2,137,2,3,2,0,2,13,2,3,2,0,2,5,2,3,2,0,2,59,2,3,2,5,2,43,2,3,2,19,2,0,2,3,2,0,2,11,2,3,2,7,2,5,2,3,2,31,2,277,2,3,2,5,2,7,2,3,2,11,2,23,2,3,2,37,2]
private theorem thirdPrimeOK61 : primeChecks thirdPrBlock61 = true := by decide +kernel
private theorem thirdSpanOK61 : good thirdPrBlock61 80494183 thirdSpan61 = true := by decide +kernel
private theorem thirdBoundary62 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494279 = 4696583 :=
  @window_step thirdPrBlock61 thirdSpan61 80494183 4696578 96 5
    (primes_of_checks thirdPrimeOK61) thirdSpanOK61 (thirdBoundary61 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock62 : List ℕ := [80494283,80494339,80494361,80494367,80494373]
private def thirdSpan62 : List ℕ := [19,2,3,2,0,2,5,2,3,2,2239,2,919,2,3,2,5,2,13,2,3,2,4219,2,17,2,3,2,113,2,7,2,3,2,83,2,5,2,3,2,23,2,31,2,3,2,5,2,881,2,3,2,179,2,53,2,3,2,7,2,0,2,3,2,29,2,5,2,3,2,13,2,7,2,3,2,5,2,41,2,3,2,0,2,887,2,3,2,0,2,2267,2,3,2,0,2]
private theorem thirdPrimeOK62 : primeChecks thirdPrBlock62 = true := by decide +kernel
private theorem thirdSpanOK62 : good thirdPrBlock62 80494279 thirdSpan62 = true := by decide +kernel
private theorem thirdBoundary63 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494375 = 4696588 :=
  @window_step thirdPrBlock62 thirdSpan62 80494279 4696583 96 5
    (primes_of_checks thirdPrimeOK62) thirdSpanOK62 (thirdBoundary62 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock63 : List ℕ := [80494387,80494423,80494451]
private def thirdSpan63 : List ℕ := [5,2,3,2,7,2,11,2,3,2,5,2,0,2,3,2,131,2,7,2,3,2,103,2,73,2,3,2,11,2,5,2,3,2,43,2,23,2,3,2,5,2,281,2,3,2,7,2,0,2,3,2,13,2,109,2,3,2,751,2,5,2,3,2,17,2,61,2,3,2,5,2,11,2,3,2,0,2,13,2,3,2,23,2,29,2,3,2,7,2,5,2,3,2,11,2]
private theorem thirdPrimeOK63 : primeChecks thirdPrBlock63 = true := by decide +kernel
private theorem thirdSpanOK63 : good thirdPrBlock63 80494375 thirdSpan63 = true := by decide +kernel
private theorem thirdBoundary64 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494471 = 4696591 :=
  @window_step thirdPrBlock63 thirdSpan63 80494375 4696588 96 3
    (primes_of_checks thirdPrimeOK63) thirdSpanOK63 (thirdBoundary63 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock64 : List ℕ := [80494471,80494511,80494543,80494553,80494559]
private def thirdSpan64 : List ℕ := [0,2,3,2,5,2,7,2,3,2,1879,2,139,2,3,2,137,2,1459,2,3,2,1327,2,5,2,3,2,37,2,167,2,3,2,5,2,17,2,3,2,0,2,11,2,3,2,29,2,7,2,3,2,313,2,5,2,3,2,397,2,13,2,3,2,5,2,67,2,3,2,17,2,0,2,3,2,7,2,23,2,3,2,0,2,5,2,3,2,0,2,7,2,3,2,5,2]
private theorem thirdPrimeOK64 : primeChecks thirdPrBlock64 = true := by decide +kernel
private theorem thirdSpanOK64 : good thirdPrBlock64 80494471 thirdSpan64 = true := by decide +kernel
private theorem thirdBoundary65 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494567 = 4696596 :=
  @window_step thirdPrBlock64 thirdSpan64 80494471 4696591 96 5
    (primes_of_checks thirdPrimeOK64) thirdSpanOK64 (thirdBoundary64 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock65 : List ℕ := [80494567,80494571,80494607,80494637,80494639,80494649]
private def thirdSpan65 : List ℕ := [0,2,3,2,0,2,37,2,3,2,97,2,11,2,3,2,13,2,5,2,3,2,7,2,1471,2,3,2,5,2,47,2,3,2,11,2,7,2,3,2,0,2,13,2,3,2,1319,2,5,2,3,2,1021,2,19,2,3,2,5,2,151,2,3,2,7,2,29,2,3,2,0,2,0,2,3,2,17,2,5,2,3,2,0,2,53,2,3,2,5,2,653,2,3,2,13,2]
private theorem thirdPrimeOK65 : primeChecks thirdPrBlock65 = true := by decide +kernel
private theorem thirdSpanOK65 : good thirdPrBlock65 80494567 thirdSpan65 = true := by decide +kernel
private theorem thirdBoundary66 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494663 = 4696602 :=
  @window_step thirdPrBlock65 thirdSpan65 80494567 4696596 96 6
    (primes_of_checks thirdPrimeOK65) thirdSpanOK65 (thirdBoundary65 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock66 : List ℕ := [80494663,80494669,80494681,80494741,80494751]
private def thirdSpan66 : List ℕ := [0,2,3,2,11,2,0,2,3,2,7,2,5,2,3,2,3733,2,0,2,3,2,5,2,7,2,3,2,29,2,31,2,3,2,19,2,4073,2,3,2,59,2,5,2,3,2,107,2,11,2,3,2,5,2,149,2,3,2,37,2,241,2,3,2,383,2,7,2,3,2,11,2,5,2,3,2,13,2,0,2,3,2,5,2,1453,2,3,2,0,2,43,2,3,2,7,2]
private theorem thirdPrimeOK66 : primeChecks thirdPrBlock66 = true := by decide +kernel
private theorem thirdSpanOK66 : good thirdPrBlock66 80494663 thirdSpan66 = true := by decide +kernel
private theorem thirdBoundary67 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494759 = 4696607 :=
  @window_step thirdPrBlock66 thirdSpan66 80494663 4696602 96 5
    (primes_of_checks thirdPrimeOK66) thirdSpanOK66 (thirdBoundary66 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock67 : List ℕ := [80494783,80494793,80494819,80494829,80494831]
private def thirdSpan67 : List ℕ := [71,2,3,2,5581,2,5,2,3,2,487,2,7,2,3,2,5,2,11,2,3,2,3697,2,0,2,3,2,509,2,997,2,3,2,0,2,5,2,3,2,7,2,1499,2,3,2,5,2,29,2,3,2,19,2,7,2,3,2,13,2,0,2,3,2,5471,2,5,2,3,2,0,2,0,2,3,2,5,2,73,2,3,2,7,2,11,2,3,2,17,2,19,2,3,2,431,2]
private theorem thirdPrimeOK67 : primeChecks thirdPrBlock67 = true := by decide +kernel
private theorem thirdSpanOK67 : good thirdPrBlock67 80494759 thirdSpan67 = true := by decide +kernel
private theorem thirdBoundary68 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494855 = 4696612 :=
  @window_step thirdPrBlock67 thirdSpan67 80494759 4696607 96 5
    (primes_of_checks thirdPrimeOK67) thirdSpanOK67 (thirdBoundary67 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock68 : List ℕ := [80494861,80494867,80494907,80494913,80494919,80494927,80494933]
private def thirdSpan68 : List ℕ := [5,2,3,2,271,2,0,2,3,2,5,2,0,2,3,2,23,2,659,2,3,2,607,2,31,2,3,2,7,2,5,2,3,2,6947,2,6491,2,3,2,5,2,7,2,3,2,71,2,199,2,3,2,0,2,11,2,3,2,0,2,5,2,3,2,0,2,13,2,3,2,5,2,0,2,3,2,11,2,0,2,3,2,4057,2,7,2,3,2,37,2,5,2,3,2,17,2]
private theorem thirdPrimeOK68 : primeChecks thirdPrBlock68 = true := by decide +kernel
private theorem thirdSpanOK68 : good thirdPrBlock68 80494855 thirdSpan68 = true := by decide +kernel
private theorem thirdBoundary69 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494951 = 4696619 :=
  @window_step thirdPrBlock68 thirdSpan68 80494855 4696612 96 7
    (primes_of_checks thirdPrimeOK68) thirdSpanOK68 (thirdBoundary68 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock69 : List ℕ := [80494951,80494957,80494991,80495027,80495029,80495033]
private def thirdSpan69 : List ℕ := [0,2,3,2,5,2,0,2,3,2,239,2,19,2,3,2,7,2,53,2,3,2,13,2,5,2,3,2,281,2,7,2,3,2,5,2,7549,2,3,2,0,2,1009,2,3,2,11,2,13,2,3,2,31,2,5,2,3,2,7,2,43,2,3,2,5,2,17,2,3,2,521,2,7,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,19,2,11,2,3,2,5,2]
private theorem thirdPrimeOK69 : primeChecks thirdPrBlock69 = true := by decide +kernel
private theorem thirdSpanOK69 : good thirdPrBlock69 80494951 thirdSpan69 = true := by decide +kernel
private theorem thirdBoundary70 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495047 = 4696625 :=
  @window_step thirdPrBlock69 thirdSpan69 80494951 4696619 96 6
    (primes_of_checks thirdPrimeOK69) thirdSpanOK69 (thirdBoundary69 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock70 : List ℕ := [80495053,80495099,80495111,80495123,80495131]
private def thirdSpan70 : List ℕ := [179,2,3,2,7,2,0,2,3,2,59,2,2347,2,3,2,11,2,5,2,3,2,2477,2,89,2,3,2,5,2,13,2,3,2,101,2,109,2,3,2,3931,2,193,2,3,2,7,2,5,2,3,2,0,2,23,2,3,2,5,2,7,2,3,2,0,2,4409,2,3,2,3061,2,17,2,3,2,0,2,5,2,3,2,11,2,0,2,3,2,5,2,107,2,3,2,1291,2]
private theorem thirdPrimeOK70 : primeChecks thirdPrBlock70 = true := by decide +kernel
private theorem thirdSpanOK70 : good thirdPrBlock70 80495047 thirdSpan70 = true := by decide +kernel
private theorem thirdBoundary71 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495143 = 4696630 :=
  @window_step thirdPrBlock70 thirdSpan70 80495047 4696625 96 5
    (primes_of_checks thirdPrimeOK70) thirdSpanOK70 (thirdBoundary70 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock71 : List ℕ := [80495171,80495179,80495201,80495203,80495237]
private def thirdSpan71 : List ℕ := [83,2,3,2,23,2,7,2,3,2,17,2,5,2,3,2,97,2,47,2,3,2,5,2,4987,2,3,2,0,2,11,2,3,2,7,2,0,2,3,2,43,2,5,2,3,2,31,2,7,2,3,2,5,2,311,2,3,2,0,2,0,2,3,2,13,2,233,2,3,2,29,2,5,2,3,2,7,2,17,2,3,2,5,2,257,2,3,2,151,2,7,2,3,2,0,2]
private theorem thirdPrimeOK71 : primeChecks thirdPrBlock71 = true := by decide +kernel
private theorem thirdSpanOK71 : good thirdPrBlock71 80495143 thirdSpan71 = true := by decide +kernel
private theorem thirdBoundary72 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495239 = 4696635 :=
  @window_step thirdPrBlock71 thirdSpan71 80495143 4696630 96 5
    (primes_of_checks thirdPrimeOK71) thirdSpanOK71 (thirdBoundary71 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock72 : List ℕ := [80495243,80495257,80495273,80495279,80495297,80495299,80495321,80495333]
private def thirdSpan72 : List ℕ := [11,2,3,2,0,2,5,2,3,2,89,2,31,2,3,2,5,2,0,2,3,2,7,2,8933,2,3,2,19,2,43,2,3,2,0,2,5,2,3,2,0,2,691,2,3,2,5,2,53,2,3,2,269,2,59,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,83,2,13,2,3,2,5,2,7,2,3,2,0,2,17,2,3,2,11,2,29,2,3,2,0,2]
private theorem thirdPrimeOK72 : primeChecks thirdPrBlock72 = true := by decide +kernel
private theorem thirdSpanOK72 : good thirdPrBlock72 80495239 thirdSpan72 = true := by decide +kernel
private theorem thirdBoundary73 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495335 = 4696643 :=
  @window_step thirdPrBlock72 thirdSpan72 80495239 4696635 96 8
    (primes_of_checks thirdPrimeOK72) thirdSpanOK72 (thirdBoundary72 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock73 : List ℕ := [80495383,80495399,80495407,80495413]
private def thirdSpan73 : List ℕ := [5,2,3,2,359,2,41,2,3,2,5,2,419,2,3,2,107,2,97,2,3,2,17,2,7,2,3,2,13,2,5,2,3,2,277,2,11,2,3,2,5,2,23,2,3,2,19,2,0,2,3,2,7,2,13,2,3,2,11,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,59,2,0,2,3,2,61,2,19,2,3,2,23,2,5,2,3,2,7,2]
private theorem thirdPrimeOK73 : primeChecks thirdPrBlock73 = true := by decide +kernel
private theorem thirdSpanOK73 : good thirdPrBlock73 80495335 thirdSpan73 = true := by decide +kernel
private theorem thirdBoundary74 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495431 = 4696647 :=
  @window_step thirdPrBlock73 thirdSpan73 80495335 4696643 96 4
    (primes_of_checks thirdPrimeOK73) thirdSpanOK73 (thirdBoundary73 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock74 : List ℕ := [80495447,80495473,80495489,80495491,80495497,80495501,80495507,80495509]
private def thirdSpan74 : List ℕ := [163,2,3,2,5,2,11,2,3,2,13,2,7,2,3,2,0,2,251,2,3,2,523,2,5,2,3,2,11,2,37,2,3,2,5,2,13,2,3,2,7,2,0,2,3,2,2609,2,439,2,3,2,337,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,0,2,11,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,13,2,127,2,3,2,5,2]
private theorem thirdPrimeOK74 : primeChecks thirdPrBlock74 = true := by decide +kernel
private theorem thirdSpanOK74 : good thirdPrBlock74 80495431 thirdSpan74 = true := by decide +kernel
private theorem thirdBoundary75 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495527 = 4696655 :=
  @window_step thirdPrBlock74 thirdSpan74 80495431 4696647 96 8
    (primes_of_checks thirdPrimeOK74) thirdSpanOK74 (thirdBoundary74 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock75 : List ℕ := [80495531,80495543,80495551,80495557,80495563,80495573,80495581,80495603,80495617]
private def thirdSpan75 : List ℕ := [7,2,3,2,0,2,19,2,3,2,47,2,61,2,3,2,0,2,5,2,3,2,79,2,0,2,3,2,5,2,0,2,3,2,17,2,0,2,3,2,73,2,7,2,3,2,0,2,5,2,3,2,197,2,0,2,3,2,5,2,41,2,3,2,11,2,503,2,3,2,7,2,593,2,3,2,0,2,5,2,3,2,19,2,7,2,3,2,5,2,0,2,3,2,263,2]
private theorem thirdPrimeOK75 : primeChecks thirdPrBlock75 = true := by decide +kernel
private theorem thirdSpanOK75 : good thirdPrBlock75 80495527 thirdSpan75 = true := by decide +kernel
private theorem thirdBoundary76 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495623 = 4696664 :=
  @window_step thirdPrBlock75 thirdSpan75 80495527 4696655 96 9
    (primes_of_checks thirdPrimeOK75) thirdSpanOK75 (thirdBoundary75 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock76 : List ℕ := [80495651,80495659,80495693,80495717]
private def thirdSpan76 : List ℕ := [13,2,3,2,157,2,17,2,3,2,103,2,5,2,3,2,7,2,83,2,3,2,5,2,19,2,3,2,0,2,7,2,3,2,11,2,0,2,3,2,17,2,5,2,3,2,41,2,283,2,3,2,5,2,29,2,3,2,7,2,37,2,3,2,101,2,173,2,3,2,0,2,5,2,3,2,23,2,11,2,3,2,5,2,79,2,3,2,53,2,73,2,3,2,0,2]
private theorem thirdPrimeOK76 : primeChecks thirdPrBlock76 = true := by decide +kernel
private theorem thirdSpanOK76 : good thirdPrBlock76 80495623 thirdSpan76 = true := by decide +kernel
private theorem thirdBoundary77 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495719 = 4696668 :=
  @window_step thirdPrBlock76 thirdSpan76 80495623 4696664 96 4
    (primes_of_checks thirdPrimeOK76) thirdSpanOK76 (thirdBoundary76 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock77 : List ℕ := [80495719,80495729]
private def thirdSpan77 : List ℕ := [0,2,3,2,7,2,5,2,3,2,0]
private theorem thirdPrimeOK77 : primeChecks thirdPrBlock77 = true := by decide +kernel
private theorem thirdSpanOK77 : good thirdPrBlock77 80495719 thirdSpan77 = true := by decide +kernel
private def thirdRow0 : ℕ × ℕ × ℕ × ℕ := (201003,2764903,4696477,80492257)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK0 :
    rowOK inputPr thirdPrBlock40 inputSuffix0 thirdSpan40 2764891 201000 80492167 4696473 thirdRow0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue0 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow0.2.2.1 ∧ (thirdRow0.2.2.1+thirdRow0.1) ∣
    (Nat.nth Nat.Prime (thirdRow0.2.2.1-1)+Nat.nth Nat.Prime (thirdRow0.1-1)) :=
  rowOK_sound inputPr thirdPrBlock40 inputSuffix0 thirdSpan40 2764891 201000 80492167 4696473
    inputPr_sound (primes_of_checks thirdPrimeOK40) inputGood0 thirdSpanOK40 start (thirdBoundary40 base)
    201003 2764903 4696477 80492257 thirdRowOK0
private def thirdRow1 : ℕ × ℕ × ℕ × ℕ := (201011,2765093,4696249,80488327)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK1 :
    rowOK inputPr thirdPrBlock0 inputSuffix0 thirdSpan0 2764891 201000 80488327 4696248 thirdRow1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue1 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow1.2.2.1 ∧ (thirdRow1.2.2.1+thirdRow1.1) ∣
    (Nat.nth Nat.Prime (thirdRow1.2.2.1-1)+Nat.nth Nat.Prime (thirdRow1.1-1)) :=
  rowOK_sound inputPr thirdPrBlock0 inputSuffix0 thirdSpan0 2764891 201000 80488327 4696248
    inputPr_sound (primes_of_checks thirdPrimeOK0) inputGood0 thirdSpanOK0 start base
    201011 2765093 4696249 80488327 thirdRowOK1
private def thirdRow2 : ℕ × ℕ × ℕ × ℕ := (201094,2766259,4696670,80495729)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK2 :
    rowOK inputPr thirdPrBlock77 inputSuffix0 thirdSpan77 2764891 201000 80495719 4696668 thirdRow2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue2 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow2.2.2.1 ∧ (thirdRow2.2.2.1+thirdRow2.1) ∣
    (Nat.nth Nat.Prime (thirdRow2.2.2.1-1)+Nat.nth Nat.Prime (thirdRow2.1-1)) :=
  rowOK_sound inputPr thirdPrBlock77 inputSuffix0 thirdSpan77 2764891 201000 80495719 4696668
    inputPr_sound (primes_of_checks thirdPrimeOK77) inputGood0 thirdSpanOK77 start (thirdBoundary77 base)
    201094 2766259 4696670 80495729 thirdRowOK2
private def thirdRow3 : ℕ × ℕ × ℕ × ℕ := (201116,2766611,4696668,80495717)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK3 :
    rowOK inputPr thirdPrBlock76 inputSuffix0 thirdSpan76 2764891 201000 80495623 4696664 thirdRow3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue3 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow3.2.2.1 ∧ (thirdRow3.2.2.1+thirdRow3.1) ∣
    (Nat.nth Nat.Prime (thirdRow3.2.2.1-1)+Nat.nth Nat.Prime (thirdRow3.1-1)) :=
  rowOK_sound inputPr thirdPrBlock76 inputSuffix0 thirdSpan76 2764891 201000 80495623 4696664
    inputPr_sound (primes_of_checks thirdPrimeOK76) inputGood0 thirdSpanOK76 start (thirdBoundary76 base)
    201116 2766611 4696668 80495717 thirdRowOK3
private def thirdRow4 : ℕ × ℕ × ℕ × ℕ := (201122,2766671,4696560,80493923)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK4 :
    rowOK inputPr thirdPrBlock58 inputSuffix0 thirdSpan58 2764891 201000 80493895 4696557 thirdRow4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue4 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow4.2.2.1 ∧ (thirdRow4.2.2.1+thirdRow4.1) ∣
    (Nat.nth Nat.Prime (thirdRow4.2.2.1-1)+Nat.nth Nat.Prime (thirdRow4.1-1)) :=
  rowOK_sound inputPr thirdPrBlock58 inputSuffix0 thirdSpan58 2764891 201000 80493895 4696557
    inputPr_sound (primes_of_checks thirdPrimeOK58) inputGood0 thirdSpanOK58 start (thirdBoundary58 base)
    201122 2766671 4696560 80493923 thirdRowOK4
private def thirdRow5 : ℕ × ℕ × ℕ × ℕ := (201124,2766679,4696614,80494867)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK5 :
    rowOK inputPr thirdPrBlock68 inputSuffix0 thirdSpan68 2764891 201000 80494855 4696612 thirdRow5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue5 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow5.2.2.1 ∧ (thirdRow5.2.2.1+thirdRow5.1) ∣
    (Nat.nth Nat.Prime (thirdRow5.2.2.1-1)+Nat.nth Nat.Prime (thirdRow5.1-1)) :=
  rowOK_sound inputPr thirdPrBlock68 inputSuffix0 thirdSpan68 2764891 201000 80494855 4696612
    inputPr_sound (primes_of_checks thirdPrimeOK68) inputGood0 thirdSpanOK68 start (thirdBoundary68 base)
    201124 2766679 4696614 80494867 thirdRowOK5
private def sixRows : List (ℕ × ℕ × ℕ × ℕ) := [thirdRow0,thirdRow1,thirdRow2,thirdRow3,thirdRow4,thirdRow5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem six_witnesses (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    ∀ r ∈ sixRows, 0 < r.2.2.1 ∧ (r.2.2.1+r.1) ∣ (Nat.nth Nat.Prime (r.2.2.1-1)+Nat.nth Nat.Prime (r.1-1)) := by
  simp only [sixRows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨thirdRowValue0 start base, thirdRowValue1 start base, thirdRowValue2 start base, thirdRowValue3 start base, thirdRowValue4 start base, thirdRowValue5 start base,fun _ => trivial⟩

private def sixteenPrBlock0 : List ℕ := [32431181,32431183,32431213,32431237,32431253]
private def sixteenSpan0 : List ℕ := [0,2,0,2,3,2,4931,2,7,2,3,2,29,2,5,2,3,2,61,2,11,2,3,2,5,2,743,2,3,2,1291,2,0,2,3,2,7,2,23,2,3,2,11,2,5,2,3,2,199,2,7,2,3,2,5,2,0,2,3,2,2053,2,13,2,3,2,5147,2,4639,2,3,2,0,2,5,2,3,2,7,2,5653,2,3,2,5,2,11,2,3,2,19,2,7,2,3,2]
private theorem sixteenPrimeOK0 : primeChecks sixteenPrBlock0 = true := by decide +kernel
private theorem sixteenSpanOK0 : good sixteenPrBlock0 32431181 sixteenSpan0 = true := by decide +kernel
private theorem sixteenBoundary1 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431277 = 1998759 :=
  @window_step sixteenPrBlock0 sixteenSpan0 32431181 1998754 96 5
    (primes_of_checks sixteenPrimeOK0) sixteenSpanOK0 base
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock1 : List ℕ := [32431279,32431303,32431307,32431313,32431349]
private def sixteenSpan1 : List ℕ := [37,2,0,2,3,2,53,2,5,2,3,2,11,2,17,2,3,2,5,2,59,2,3,2,7,2,0,2,3,2,0,2,19,2,3,2,0,2,5,2,3,2,263,2,13,2,3,2,5,2,151,2,3,2,43,2,11,2,3,2,83,2,113,2,3,2,7,2,5,2,3,2,0,2,37,2,3,2,5,2,7,2,3,2,2477,2,31,2,3,2,29,2,41,2,3,2]
private theorem sixteenPrimeOK1 : primeChecks sixteenPrBlock1 = true := by decide +kernel
private theorem sixteenSpanOK1 : good sixteenPrBlock1 32431277 sixteenSpan1 = true := by decide +kernel
private theorem sixteenBoundary2 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431373 = 1998764 :=
  @window_step sixteenPrBlock1 sixteenSpan1 32431277 1998759 96 5
    (primes_of_checks sixteenPrimeOK1) sixteenSpanOK1 (sixteenBoundary1 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock2 : List ℕ := [32431387,32431433,32431463]
private def sixteenSpan2 : List ℕ := [13,2,5,2,3,2,107,2,887,2,3,2,5,2,0,2,3,2,311,2,17,2,3,2,2011,2,7,2,3,2,23,2,5,2,3,2,379,2,3089,2,3,2,5,2,43,2,3,2,11,2,19,2,3,2,7,2,1427,2,3,2,0,2,5,2,3,2,577,2,7,2,3,2,5,2,269,2,3,2,13,2,4219,2,3,2,47,2,251,2,3,2,0,2,5,2,3,2]
private theorem sixteenPrimeOK2 : primeChecks sixteenPrBlock2 = true := by decide +kernel
private theorem sixteenSpanOK2 : good sixteenPrBlock2 32431373 sixteenSpan2 = true := by decide +kernel
private theorem sixteenBoundary3 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431469 = 1998767 :=
  @window_step sixteenPrBlock2 sixteenSpan2 32431373 1998764 96 3
    (primes_of_checks sixteenPrimeOK2) sixteenSpanOK2 (sixteenBoundary2 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock3 : List ℕ := [32431471,32431493,32431501,32431513,32431561]
private def sixteenSpan3 : List ℕ := [7,2,0,2,3,2,5,2,13,2,3,2,3011,2,7,2,3,2,11,2,149,2,3,2,0,2,5,2,3,2,19,2,0,2,3,2,5,2,103,2,3,2,7,2,0,2,3,2,283,2,197,2,3,2,349,2,5,2,3,2,13,2,11,2,3,2,5,2,19,2,3,2,23,2,953,2,3,2,2591,2,31,2,3,2,7,2,5,2,3,2,223,2,0,2,3,2]
private theorem sixteenPrimeOK3 : primeChecks sixteenPrBlock3 = true := by decide +kernel
private theorem sixteenSpanOK3 : good sixteenPrBlock3 32431469 sixteenSpan3 = true := by decide +kernel
private theorem sixteenBoundary4 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431565 = 1998772 :=
  @window_step sixteenPrBlock3 sixteenSpan3 32431469 1998767 96 5
    (primes_of_checks sixteenPrimeOK3) sixteenSpanOK3 (sixteenBoundary3 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock4 : List ℕ := [32431571,32431577,32431591,32431639,32431643]
private def sixteenSpan4 : List ℕ := [5,2,7,2,3,2,0,2,37,2,3,2,0,2,5417,2,3,2,239,2,5,2,3,2,43,2,0,2,3,2,5,2,11,2,3,2,53,2,1279,2,3,2,13,2,7,2,3,2,19,2,5,2,3,2,11,2,163,2,3,2,5,2,199,2,3,2,17,2,13,2,3,2,7,2,0,2,3,2,0,2,5,2,3,2,2099,2,7,2,3,2,5,2,29,2,3,2]
private theorem sixteenPrimeOK4 : primeChecks sixteenPrBlock4 = true := by decide +kernel
private theorem sixteenSpanOK4 : good sixteenPrBlock4 32431565 sixteenSpan4 = true := by decide +kernel
private theorem sixteenBoundary5 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431661 = 1998777 :=
  @window_step sixteenPrBlock4 sixteenSpan4 32431565 1998772 96 5
    (primes_of_checks sixteenPrimeOK4) sixteenSpanOK4 (sixteenBoundary4 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock5 : List ℕ := [32431691,32431703,32431709,32431723,32431741,32431747]
private def sixteenSpan5 : List ℕ := [347,2,11,2,3,2,229,2,83,2,3,2,31,2,5,2,3,2,7,2,3469,2,3,2,5,2,61,2,3,2,0,2,7,2,3,2,41,2,17,2,3,2,0,2,5,2,3,2,0,2,13,2,3,2,5,2,227,2,3,2,7,2,0,2,3,2,19,2,11,2,3,2,17,2,5,2,3,2,47,2,0,2,3,2,5,2,0,2,3,2,11,2,523,2,3,2]
private theorem sixteenPrimeOK5 : primeChecks sixteenPrBlock5 = true := by decide +kernel
private theorem sixteenSpanOK5 : good sixteenPrBlock5 32431661 sixteenSpan5 = true := by decide +kernel
private theorem sixteenBoundary6 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431757 = 1998783 :=
  @window_step sixteenPrBlock5 sixteenSpan5 32431661 1998777 96 6
    (primes_of_checks sixteenPrimeOK5) sixteenSpanOK5 (sixteenBoundary5 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock6 : List ℕ := [32431781,32431829,32431837,32431843,32431849]
private def sixteenSpan6 : List ℕ := [179,2,5113,2,3,2,7,2,5,2,3,2,59,2,23,2,3,2,5,2,7,2,3,2,0,2,73,2,3,2,149,2,13,2,3,2,5399,2,5,2,3,2,2693,2,17,2,3,2,5,2,101,2,3,2,461,2,53,2,3,2,11,2,7,2,3,2,2659,2,5,2,3,2,0,2,29,2,3,2,5,2,0,2,3,2,13,2,0,2,3,2,7,2,0,2,3,2]
private theorem sixteenPrimeOK6 : primeChecks sixteenPrBlock6 = true := by decide +kernel
private theorem sixteenSpanOK6 : good sixteenPrBlock6 32431757 sixteenSpan6 = true := by decide +kernel
private theorem sixteenBoundary7 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431853 = 1998788 :=
  @window_step sixteenPrBlock6 sixteenSpan6 32431757 1998783 96 5
    (primes_of_checks sixteenPrimeOK6) sixteenSpanOK6 (sixteenBoundary6 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock7 : List ℕ := [32431891,32431907,32431939]
private def sixteenSpan7 : List ℕ := [97,2,5,2,3,2,31,2,7,2,3,2,5,2,13,2,3,2,1321,2,137,2,3,2,71,2,19,2,3,2,11,2,5,2,3,2,7,2,0,2,3,2,5,2,139,2,3,2,167,2,7,2,3,2,0,2,23,2,3,2,193,2,5,2,3,2,13,2,31,2,3,2,5,2,11,2,3,2,7,2,43,2,3,2,17,2,0,2,3,2,37,2,5,2,3,2]
private theorem sixteenPrimeOK7 : primeChecks sixteenPrBlock7 = true := by decide +kernel
private theorem sixteenSpanOK7 : good sixteenPrBlock7 32431853 sixteenSpan7 = true := by decide +kernel
private theorem sixteenBoundary8 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431949 = 1998791 :=
  @window_step sixteenPrBlock7 sixteenSpan7 32431853 1998788 96 3
    (primes_of_checks sixteenPrimeOK7) sixteenSpanOK7 (sixteenBoundary7 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock8 : List ℕ := [32431951,32431957,32431967,32431979,32431999,32432011,32432033,32432041]
private def sixteenSpan8 : List ℕ := [11,2,0,2,3,2,5,2,0,2,3,2,157,2,821,2,3,2,0,2,109,2,3,2,7,2,5,2,3,2,0,2,1213,2,3,2,5,2,7,2,3,2,191,2,11,2,3,2,13,2,0,2,3,2,439,2,5,2,3,2,101,2,0,2,3,2,5,2,37,2,3,2,47,2,13,2,3,2,1777,2,7,2,3,2,0,2,5,2,3,2,17,2,0,2,3,2]
private theorem sixteenPrimeOK8 : primeChecks sixteenPrBlock8 = true := by decide +kernel
private theorem sixteenSpanOK8 : good sixteenPrBlock8 32431949 sixteenSpan8 = true := by decide +kernel
private theorem sixteenBoundary9 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32432045 = 1998799 :=
  @window_step sixteenPrBlock8 sixteenSpan8 32431949 1998791 96 8
    (primes_of_checks sixteenPrimeOK8) sixteenSpanOK8 (sixteenBoundary8 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock9 : List ℕ := [32432051,32432077]
private def sixteenSpan9 : List ℕ := [5,2,23,2,3,2,0,2,61,2,3,2,7,2,11,2,3,2,29,2,5,2,3,2,19,2,7,2,3,2,5,2,0,2,3,2,11,2,283,2,3,2,67,2,1993,2,3,2,23,2,5,2,3,2,7,2,13,2,3,2,5,2,17,2,3,2,1459,2,7,2,3,2,127,2,983,2,3,2,59,2,5,2,3,2,4079,2,53,2,3,2,5,2,173,2,3,2]
private theorem sixteenPrimeOK9 : primeChecks sixteenPrBlock9 = true := by decide +kernel
private theorem sixteenSpanOK9 : good sixteenPrBlock9 32432045 sixteenSpan9 = true := by decide +kernel
private theorem sixteenBoundary10 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32432141 = 1998801 :=
  @window_step sixteenPrBlock9 sixteenSpan9 32432045 1998799 96 2
    (primes_of_checks sixteenPrimeOK9) sixteenSpanOK9 (sixteenBoundary9 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock10 : List ℕ := [32432143,32432149,32432159,32432173,32432203,32432207,32432219]
private def sixteenSpan10 : List ℕ := [7,2,0,2,3,2,11,2,0,2,3,2,13,2,5,2,3,2,0,2,71,2,3,2,5,2,83,2,3,2,227,2,0,2,3,2,211,2,13,2,3,2,7,2,5,2,3,2,41,2,11,2,3,2,5,2,7,2,3,2,4229,2,0,2,3,2,0,2,17,2,3,2,11,2,5,2,3,2,0]
private theorem sixteenPrimeOK10 : primeChecks sixteenPrBlock10 = true := by decide +kernel
private theorem sixteenSpanOK10 : good sixteenPrBlock10 32432141 sixteenSpan10 = true := by decide +kernel
private def sixteenRow0 : ℕ × ℕ × ℕ × ℕ := (201014,2765123,1998755,32431181)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK0 : rowOK inputPr sixteenPrBlock0 inputSuffix0 sixteenSpan0 2764891 201000 32431181 1998754 sixteenRow0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue0 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow0.2.2.1 ∧ (sixteenRow0.2.2.1+sixteenRow0.1) ∣
      (Nat.nth Nat.Prime (sixteenRow0.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow0.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock0 inputSuffix0 sixteenSpan0 2764891 201000 32431181 1998754
    inputPr_sound (primes_of_checks sixteenPrimeOK0) inputGood0 sixteenSpanOK0 start base
    201014 2765123 1998755 32431181 sixteenRowOK0
private def sixteenRow1 : ℕ × ℕ × ℕ × ℕ := (201030,2765299,1998770,32431501)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK1 : rowOK inputPr sixteenPrBlock3 inputSuffix0 sixteenSpan3 2764891 201000 32431469 1998767 sixteenRow1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue1 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow1.2.2.1 ∧ (sixteenRow1.2.2.1+sixteenRow1.1) ∣
      (Nat.nth Nat.Prime (sixteenRow1.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow1.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock3 inputSuffix0 sixteenSpan3 2764891 201000 32431469 1998767
    inputPr_sound (primes_of_checks sixteenPrimeOK3) inputGood0 sixteenSpanOK3 start (sixteenBoundary3 base)
    201030 2765299 1998770 32431501 sixteenRowOK1
private def sixteenRow2 : ℕ × ℕ × ℕ × ℕ := (201032,2765309,1998773,32431571)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK2 : rowOK inputPr sixteenPrBlock4 inputSuffix0 sixteenSpan4 2764891 201000 32431565 1998772 sixteenRow2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue2 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow2.2.2.1 ∧ (sixteenRow2.2.2.1+sixteenRow2.1) ∣
      (Nat.nth Nat.Prime (sixteenRow2.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow2.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock4 inputSuffix0 sixteenSpan4 2764891 201000 32431565 1998772
    inputPr_sound (primes_of_checks sixteenPrimeOK4) inputGood0 sixteenSpanOK4 start (sixteenBoundary4 base)
    201032 2765309 1998773 32431571 sixteenRowOK2
private def sixteenRow3 : ℕ × ℕ × ℕ × ℕ := (201074,2765921,1998794,32431967)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK3 : rowOK inputPr sixteenPrBlock8 inputSuffix0 sixteenSpan8 2764891 201000 32431949 1998791 sixteenRow3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue3 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow3.2.2.1 ∧ (sixteenRow3.2.2.1+sixteenRow3.1) ∣
      (Nat.nth Nat.Prime (sixteenRow3.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow3.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock8 inputSuffix0 sixteenSpan8 2764891 201000 32431949 1998791
    inputPr_sound (primes_of_checks sixteenPrimeOK8) inputGood0 sixteenSpanOK8 start (sixteenBoundary8 base)
    201074 2765921 1998794 32431967 sixteenRowOK3
private def sixteenRow4 : ℕ × ℕ × ℕ × ℕ := (201090,2766199,1998788,32431849)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK4 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue4 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow4.2.2.1 ∧ (sixteenRow4.2.2.1+sixteenRow4.1) ∣
      (Nat.nth Nat.Prime (sixteenRow4.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow4.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201090 2766199 1998788 32431849 sixteenRowOK4
private def sixteenRow5 : ℕ × ℕ × ℕ × ℕ := (201091,2766217,1998779,32431703)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK5 : rowOK inputPr sixteenPrBlock5 inputSuffix0 sixteenSpan5 2764891 201000 32431661 1998777 sixteenRow5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue5 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow5.2.2.1 ∧ (sixteenRow5.2.2.1+sixteenRow5.1) ∣
      (Nat.nth Nat.Prime (sixteenRow5.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow5.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock5 inputSuffix0 sixteenSpan5 2764891 201000 32431661 1998777
    inputPr_sound (primes_of_checks sixteenPrimeOK5) inputGood0 sixteenSpanOK5 start (sixteenBoundary5 base)
    201091 2766217 1998779 32431703 sixteenRowOK5
private def sixteenRow6 : ℕ × ℕ × ℕ × ℕ := (201097,2766287,1998798,32432033)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK6 : rowOK inputPr sixteenPrBlock8 inputSuffix0 sixteenSpan8 2764891 201000 32431949 1998791 sixteenRow6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue6 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow6.2.2.1 ∧ (sixteenRow6.2.2.1+sixteenRow6.1) ∣
      (Nat.nth Nat.Prime (sixteenRow6.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow6.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock8 inputSuffix0 sixteenSpan8 2764891 201000 32431949 1998791
    inputPr_sound (primes_of_checks sixteenPrimeOK8) inputGood0 sixteenSpanOK8 start (sixteenBoundary8 base)
    201097 2766287 1998798 32432033 sixteenRowOK6
private def sixteenRow7 : ℕ × ℕ × ℕ × ℕ := (201106,2766389,1998806,32432203)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK7 : rowOK inputPr sixteenPrBlock10 inputSuffix0 sixteenSpan10 2764891 201000 32432141 1998801 sixteenRow7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue7 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow7.2.2.1 ∧ (sixteenRow7.2.2.1+sixteenRow7.1) ∣
      (Nat.nth Nat.Prime (sixteenRow7.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow7.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock10 inputSuffix0 sixteenSpan10 2764891 201000 32432141 1998801
    inputPr_sound (primes_of_checks sixteenPrimeOK10) inputGood0 sixteenSpanOK10 start (sixteenBoundary10 base)
    201106 2766389 1998806 32432203 sixteenRowOK7
private def sixteenRow8 : ℕ × ℕ × ℕ × ℕ := (201109,2766493,1998787,32431843)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK8 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue8 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow8.2.2.1 ∧ (sixteenRow8.2.2.1+sixteenRow8.1) ∣
      (Nat.nth Nat.Prime (sixteenRow8.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow8.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201109 2766493 1998787 32431843 sixteenRowOK8
private def sixteenRow9 : ℕ × ℕ × ℕ × ℕ := (201110,2766521,1998779,32431703)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK9 : rowOK inputPr sixteenPrBlock5 inputSuffix0 sixteenSpan5 2764891 201000 32431661 1998777 sixteenRow9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue9 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow9.2.2.1 ∧ (sixteenRow9.2.2.1+sixteenRow9.1) ∣
      (Nat.nth Nat.Prime (sixteenRow9.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow9.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock5 inputSuffix0 sixteenSpan5 2764891 201000 32431661 1998777
    inputPr_sound (primes_of_checks sixteenPrimeOK5) inputGood0 sixteenSpanOK5 start (sixteenBoundary5 base)
    201110 2766521 1998779 32431703 sixteenRowOK9
private def sixteenRow10 : ℕ × ℕ × ℕ × ℕ := (201111,2766539,1998784,32431781)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK10 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue10 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow10.2.2.1 ∧ (sixteenRow10.2.2.1+sixteenRow10.1) ∣
      (Nat.nth Nat.Prime (sixteenRow10.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow10.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201111 2766539 1998784 32431781 sixteenRowOK10
private def sixteenRow11 : ℕ × ℕ × ℕ × ℕ := (201112,2766551,1998788,32431849)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK11 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue11 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow11.2.2.1 ∧ (sixteenRow11.2.2.1+sixteenRow11.1) ∣
      (Nat.nth Nat.Prime (sixteenRow11.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow11.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201112 2766551 1998788 32431849 sixteenRowOK11
private def sixteenRow12 : ℕ × ℕ × ℕ × ℕ := (201114,2766583,1998788,32431849)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK12 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue12 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow12.2.2.1 ∧ (sixteenRow12.2.2.1+sixteenRow12.1) ∣
      (Nat.nth Nat.Prime (sixteenRow12.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow12.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201114 2766583 1998788 32431849 sixteenRowOK12
private def sixteenRow13 : ℕ × ℕ × ℕ × ℕ := (201121,2766667,1998785,32431829)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK13 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue13 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow13.2.2.1 ∧ (sixteenRow13.2.2.1+sixteenRow13.1) ∣
      (Nat.nth Nat.Prime (sixteenRow13.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow13.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201121 2766667 1998785 32431829 sixteenRowOK13
private def sixteenRow14 : ℕ × ℕ × ℕ × ℕ := (201123,2766677,1998808,32432219)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK14 : rowOK inputPr sixteenPrBlock10 inputSuffix0 sixteenSpan10 2764891 201000 32432141 1998801 sixteenRow14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue14 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow14.2.2.1 ∧ (sixteenRow14.2.2.1+sixteenRow14.1) ∣
      (Nat.nth Nat.Prime (sixteenRow14.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow14.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock10 inputSuffix0 sixteenSpan10 2764891 201000 32432141 1998801
    inputPr_sound (primes_of_checks sixteenPrimeOK10) inputGood0 sixteenSpanOK10 start (sixteenBoundary10 base)
    201123 2766677 1998808 32432219 sixteenRowOK14
private def sixteenRows : List (ℕ × ℕ × ℕ × ℕ) := [sixteenRow0,sixteenRow1,sixteenRow2,sixteenRow3,sixteenRow4,sixteenRow5,sixteenRow6,sixteenRow7,sixteenRow8,sixteenRow9,sixteenRow10,sixteenRow11,sixteenRow12,sixteenRow13,sixteenRow14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fifteen_witnesses (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    ∀ r ∈ sixteenRows, 0 < r.2.2.1 ∧ (r.2.2.1+r.1) ∣ (Nat.nth Nat.Prime (r.2.2.1-1)+Nat.nth Nat.Prime (r.1-1)) := by
  simp only [sixteenRows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨sixteenRowValue0 start base, sixteenRowValue1 start base, sixteenRowValue2 start base, sixteenRowValue3 start base, sixteenRowValue4 start base, sixteenRowValue5 start base, sixteenRowValue6 start base, sixteenRowValue7 start base, sixteenRowValue8 start base, sixteenRowValue9 start base, sixteenRowValue10 start base, sixteenRowValue11 start base, sixteenRowValue12 start base, sixteenRowValue13 start base, sixteenRowValue14 start base,fun _ => trivial⟩

end PartnerGap

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed4 : aboveWheel cut4 12879858 = 2943967 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed5 : aboveWheel cut5 12879858 = 2676334 :=
  addPrime (p:=11) (q:=1170896) (prior:=2943967) (below:=267633) cut4 (by decide) (by decide) nearFifteenFixed4 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed6 : aboveWheel cut6 12879858 = 2470462 :=
  addPrime (p:=13) (q:=990758) (prior:=2676334) (below:=205872) cut5 (by decide) (by decide) nearFifteenFixed5 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed7 : aboveWheel cut7 12879858 = 2325141 :=
  addPrime (p:=17) (q:=757638) (prior:=2470462) (below:=145321) cut6 (by decide) (by decide) nearFifteenFixed6 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed8 : aboveWheel cut8 12879858 = 2202765 :=
  addPrime (p:=19) (q:=677887) (prior:=2325141) (below:=122376) cut7 (by decide) (by decide) nearFifteenFixed7 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed9 : aboveWheel cut9 12879858 = 2106995 :=
  addPrime (p:=23) (q:=559993) (prior:=2202765) (below:=95770) cut8 (by decide) (by decide) nearFifteenFixed8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed10 : aboveWheel cut10 12879858 = 2034343 :=
  addPrime (p:=29) (q:=444133) (prior:=2106995) (below:=72652) cut9 (by decide) (by decide) nearFifteenFixed9 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed11 : aboveWheel cut11 12879858 = 1968721 :=
  addPrime (p:=31) (q:=415479) (prior:=2034343) (below:=65622) cut10 (by decide) (by decide) nearFifteenFixed10 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed12 : aboveWheel cut12 12879858 = 1915507 :=
  addPrime (p:=37) (q:=348104) (prior:=1968721) (below:=53214) cut11 (by decide) (by decide) nearFifteenFixed11 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed13 : aboveWheel cut13 12879858 = 1868769 :=
  addPrime (p:=41) (q:=314142) (prior:=1915507) (below:=46738) cut12 (by decide) (by decide) nearFifteenFixed12 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed14 : aboveWheel cut14 12879858 = 1825277 :=
  addPrime (p:=43) (q:=299531) (prior:=1868769) (below:=43492) cut13 (by decide) (by decide) nearFifteenFixed13 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed15 : aboveWheel cut15 12879858 = 1786388 :=
  addPrime (p:=47) (q:=274039) (prior:=1825277) (below:=38889) cut14 (by decide) (by decide) nearFifteenFixed14 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed16 : aboveWheel cut16 12879858 = 1752610 :=
  addPrime (p:=53) (q:=243016) (prior:=1786388) (below:=33778) cut15 (by decide) (by decide) nearFifteenFixed15 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed17 : aboveWheel cut17 12879858 = 1722830 :=
  addPrime (p:=59) (q:=218302) (prior:=1752610) (below:=29780) cut16 (by decide) (by decide) nearFifteenFixed16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed18 : aboveWheel cut18 12879858 = 1694508 :=
  addPrime (p:=61) (q:=211145) (prior:=1722830) (below:=28322) cut17 (by decide) (by decide) nearFifteenFixed17 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed19 : aboveWheel cut19 12879858 = 1669159 :=
  addPrime (p:=67) (q:=192236) (prior:=1694508) (below:=25349) cut18 (by decide) (by decide) nearFifteenFixed18 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed20 : aboveWheel cut20 12879858 = 1645625 :=
  addPrime (p:=71) (q:=181406) (prior:=1669159) (below:=23534) cut19 (by decide) (by decide) nearFifteenFixed19 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed21 : aboveWheel cut21 12879858 = 1623086 :=
  addPrime (p:=73) (q:=176436) (prior:=1645625) (below:=22539) cut20 (by decide) (by decide) nearFifteenFixed20 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed22 : aboveWheel cut22 12879858 = 1602576 :=
  addPrime (p:=79) (q:=163036) (prior:=1623086) (below:=20510) cut21 (by decide) (by decide) nearFifteenFixed21 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed23 : aboveWheel cut23 12879858 = 1583341 :=
  addPrime (p:=83) (q:=155179) (prior:=1602576) (below:=19235) cut22 (by decide) (by decide) nearFifteenFixed22 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed24 : aboveWheel cut24 12879858 = 1565675 :=
  addPrime (p:=89) (q:=144717) (prior:=1583341) (below:=17666) cut23 (by decide) (by decide) nearFifteenFixed23 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed25 : aboveWheel cut25 12879858 = 1549696 :=
  addPrime (p:=97) (q:=132782) (prior:=1565675) (below:=15979) cut24 (by decide) (by decide) nearFifteenFixed24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed26 : aboveWheel cut26 12879858 = 1534560 :=
  addPrime (p:=101) (q:=127523) (prior:=1549696) (below:=15136) cut25 (by decide) (by decide) nearFifteenFixed25 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed27 : aboveWheel cut27 12879858 = 1519893 :=
  addPrime (p:=103) (q:=125047) (prior:=1534560) (below:=14667) cut26 (by decide) (by decide) nearFifteenFixed26 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed28 : aboveWheel cut28 12879858 = 1505951 :=
  addPrime (p:=107) (q:=120372) (prior:=1519893) (below:=13942) cut27 (by decide) (by decide) nearFifteenFixed27 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed29 : aboveWheel cut29 12879858 = 1492431 :=
  addPrime (p:=109) (q:=118163) (prior:=1505951) (below:=13520) cut28 (by decide) (by decide) nearFifteenFixed28 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed30 : aboveWheel cut30 12879858 = 1479548 :=
  addPrime (p:=113) (q:=113981) (prior:=1492431) (below:=12883) cut29 (by decide) (by decide) nearFifteenFixed29 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed31 : aboveWheel cut31 12879858 = 1468226 :=
  addPrime (p:=127) (q:=101416) (prior:=1479548) (below:=11322) cut30 (by decide) (by decide) nearFifteenFixed30 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed32 : aboveWheel cut32 12879858 = 1457365 :=
  addPrime (p:=131) (q:=98319) (prior:=1468226) (below:=10861) cut31 (by decide) (by decide) nearFifteenFixed31 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed33 : aboveWheel cut33 12879858 = 1447081 :=
  addPrime (p:=137) (q:=94013) (prior:=1457365) (below:=10284) cut32 (by decide) (by decide) nearFifteenFixed32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed34 : aboveWheel cut34 12879858 = 1437043 :=
  addPrime (p:=139) (q:=92660) (prior:=1447081) (below:=10038) cut33 (by decide) (by decide) nearFifteenFixed33 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed35 : aboveWheel cut35 12879858 = 1427768 :=
  addPrime (p:=149) (q:=86442) (prior:=1437043) (below:=9275) cut34 (by decide) (by decide) nearFifteenFixed34 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed36 : aboveWheel cut36 12879858 = 1418688 :=
  addPrime (p:=151) (q:=85297) (prior:=1427768) (below:=9080) cut35 (by decide) (by decide) nearFifteenFixed35 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed37 : aboveWheel cut37 12879858 = 1410019 :=
  addPrime (p:=157) (q:=82037) (prior:=1418688) (below:=8669) cut36 (by decide) (by decide) nearFifteenFixed36 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed38 : aboveWheel cut38 12879858 = 1401741 :=
  addPrime (p:=163) (q:=79017) (prior:=1410019) (below:=8278) cut37 (by decide) (by decide) nearFifteenFixed37 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed39 : aboveWheel cut39 12879858 = 1393718 :=
  addPrime (p:=167) (q:=77124) (prior:=1401741) (below:=8023) cut38 (by decide) (by decide) nearFifteenFixed38 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed40 : aboveWheel cut40 12879858 = 1386019 :=
  addPrime (p:=173) (q:=74450) (prior:=1393718) (below:=7699) cut39 (by decide) (by decide) nearFifteenFixed39 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed41 : aboveWheel cut41 12879858 = 1378619 :=
  addPrime (p:=179) (q:=71954) (prior:=1386019) (below:=7400) cut40 (by decide) (by decide) nearFifteenFixed40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed42 : aboveWheel cut42 12879858 = 1371344 :=
  addPrime (p:=181) (q:=71159) (prior:=1378619) (below:=7275) cut41 (by decide) (by decide) nearFifteenFixed41 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed43 : aboveWheel cut43 12879858 = 1364471 :=
  addPrime (p:=191) (q:=67433) (prior:=1371344) (below:=6873) cut42 (by decide) (by decide) nearFifteenFixed42 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed44 : aboveWheel cut44 12879858 = 1357702 :=
  addPrime (p:=193) (q:=66735) (prior:=1364471) (below:=6769) cut43 (by decide) (by decide) nearFifteenFixed43 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed45 : aboveWheel cut45 12879858 = 1351091 :=
  addPrime (p:=197) (q:=65379) (prior:=1357702) (below:=6611) cut44 (by decide) (by decide) nearFifteenFixed44 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed46 : aboveWheel cut46 12879858 = 1344567 :=
  addPrime (p:=199) (q:=64722) (prior:=1351091) (below:=6524) cut45 (by decide) (by decide) nearFifteenFixed45 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed47 : aboveWheel cut47 12879858 = 1338412 :=
  addPrime (p:=211) (q:=61041) (prior:=1344567) (below:=6155) cut46 (by decide) (by decide) nearFifteenFixed46 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed48 : aboveWheel cut48 12879858 = 1332583 :=
  addPrime (p:=223) (q:=57757) (prior:=1338412) (below:=5829) cut47 (by decide) (by decide) nearFifteenFixed47 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed49 : aboveWheel cut49 12879858 = 1326865 :=
  addPrime (p:=227) (q:=56739) (prior:=1332583) (below:=5718) cut48 (by decide) (by decide) nearFifteenFixed48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed50 : aboveWheel cut50 12879858 = 1321201 :=
  addPrime (p:=229) (q:=56243) (prior:=1326865) (below:=5664) cut49 (by decide) (by decide) nearFifteenFixed49 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenFixed51 : aboveWheel cut51 12879858 = 1315634 :=
  addPrime (p:=233) (q:=55278) (prior:=1321201) (below:=5567) cut50 (by decide) (by decide) nearFifteenFixed50 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenSurvivors : roughCount 234 12879858 = 1315634 := by
  have valid := ordered_valid 234
  have pr := fun p h => ((in_ordered 234 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 12879858
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 12879858)] at count
  have cut : orderedPrimes 234 = cut51++wheelBasis := by
    have e := ordered_extend 230 4
    have d : advanceCut 230 4 = [233] := by decide +kernel
    rw [d, firstCut_exact] at e
    exact e
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, cut, ←aboveWheel_eq]
  exact nearFifteenFixed51
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked0 : pairedTerms wideRank 12879858 235 128 = 94703 := by
  let rows : List (ℕ × ℕ) := [(8,10836),(8,0),(8,10287),(8,4977),(8,9721),(8,9436),(8,4658),(8,4511),(8,0),(8,12837),(8,4193),(8,0),(8,7999),(8,0),(8,11508),(8,3740)]
  have ok : pairChunksOK wideRank 12879858 (235+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 12879858 (235+0) 128 = 94703 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=128) (left:=0) (right:=94703) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked1 : pairedTerms wideRank 12879858 235 256 = 162092 := by
  let rows : List (ℕ × ℕ) := [(8,3669),(8,3616),(8,7091),(8,3473),(8,6774),(8,3310),(8,0),(8,6456),(8,6297),(8,3104),(8,6114),(8,2986),(8,5908),(8,2920),(8,2858),(8,2813)]
  have ok : pairChunksOK wideRank 12879858 (235+128) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 12879858 (235+128) 128 = 67389 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=128) (b:=128) (left:=94703) (right:=67389) nearFifteenPacked0 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked2 : pairedTerms wideRank 12879858 235 384 = 211593 := by
  let rows : List (ℕ × ℕ) := [(8,2789),(8,5472),(8,2694),(8,2639),(8,2630),(8,0),(8,2548),(8,2517),(8,2480),(8,4877),(8,4812),(8,0),(8,4682),(8,4600),(8,2275),(8,4486)]
  have ok : pairChunksOK wideRank 12879858 (235+256) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 12879858 (235+256) 128 = 49501 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=256) (b:=128) (left:=162092) (right:=49501) nearFifteenPacked1 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked3 : pairedTerms wideRank 12879858 235 512 = 250269 := by
  let rows : List (ℕ × ℕ) := [(8,2230),(8,2193),(8,2156),(8,4283),(8,2114),(8,4189),(8,2049),(8,2039),(8,2024),(8,2006),(8,1980),(8,1955),(8,1926),(8,1906),(8,1890),(8,3736)]
  have ok : pairChunksOK wideRank 12879858 (235+384) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 12879858 (235+384) 128 = 38676 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=384) (b:=128) (left:=211593) (right:=38676) nearFifteenPacked2 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked4 : pairedTerms wideRank 12879858 235 1024 = 350837 := by
  let rows : List (ℕ × ℕ) := [(32,9081),(32,5219),(32,10073),(32,6430),(32,6231),(32,7469),(32,5765),(32,6963),(32,8012),(32,6435),(32,6193),(32,6015),(32,2328),(32,5670),(32,4390),(32,4294)]
  have ok : pairChunksOK wideRank 12879858 (235+512) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 12879858 (235+512) 512 = 100568 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=512) (b:=512) (left:=250269) (right:=100568) nearFifteenPacked3 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked5 : pairedTerms wideRank 12879858 235 1664 = 419269 := by
  let rows : List (ℕ × ℕ) := [(32,5158),(32,7029),(32,981),(32,3778),(32,1831),(32,5350),(32,4330),(32,5020),(32,2430),(32,3952),(32,4582),(32,3726),(64,4985),(64,5376),(64,5106),(64,4798)]
  have ok : pairChunksOK wideRank 12879858 (235+1024) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 12879858 (235+1024) 640 = 68432 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1024) (b:=640) (left:=350837) (right:=68432) nearFifteenPacked4 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked6 : pairedTerms wideRank 12879858 235 2688 = 466942 := by
  let rows : List (ℕ × ℕ) := [(64,3981),(64,4830),(64,5020),(64,4224),(64,2218),(64,3757),(64,3129),(64,3638),(64,3046),(64,1270),(64,2388),(64,2175),(64,3007),(64,1822),(64,1864),(64,1304)]
  have ok : pairChunksOK wideRank 12879858 (235+1664) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 12879858 (235+1664) 1024 = 47673 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=1664) (b:=1024) (left:=419269) (right:=47673) nearFifteenPacked5 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked7 : pairedTerms wideRank 12879858 235 3354 = 473702 := by
  let rows : List (ℕ × ℕ) := [(64,1186),(64,1212),(64,803),(64,706),(64,812),(64,596),(64,667),(64,348),(64,240),(64,181),(26,9)]
  have ok : pairChunksOK wideRank 12879858 (235+2688) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 12879858 (235+2688) 666 = 6760 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=2688) (b:=666) (left:=466942) (right:=6760) nearFifteenPacked6 here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPairs : ∃ rank : ℕ → ℕ, (∀ z < 102400, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 235 (235+3354), if p.Prime then rank (12879858/p+1)-rank p else 0) = 473702 := by
  exact ⟨wideRank, fun _ h => wideRank_sound h, (pairedTerms_sum wideRank 12879858 235 3354).symm.trans nearFifteenPacked7⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenEndpoint : Nat.count Nat.Prime 12879859 = 841982 := by
  obtain ⟨rank,reads,total⟩ := nearFifteenPairs
  have p := @rank_interval_transfer 12879858 235 3354 102400 473702 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  exact @count_from_meissel_values 234 12879858 1315634 51 473702 841982
    (by decide) (by decide) (by decide) nearFifteenSurvivors (by decide +kernel) p (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPrime : Nat.nth Nat.Prime 841982 = 12879859 := by
  rw [←nearFifteenEndpoint]
  exact Nat.nth_count (by norm_num : Nat.Prime 12879859)

namespace PartnerGap

private def nearbyFifteenPr : List ℕ := [12879859,12879883,12879887,12879913,12879941,12879943,12879947,12879983,12880001,12880003,12880009,12880019,12880061,12880093,12880099,12880103,12880117,12880121,12880129,12880139,12880151,12880171,12880183,12880187,12880199,12880201,12880247,12880261,12880267,12880277,12880279,12880289,12880291,12880319,12880331,12880337,12880393,12880409,12880411,12880447,12880457,12880471,12880487,12880501,12880513,12880523,12880559,12880589,12880649,12880657,12880691,12880709,12880711,12880723,12880729,12880739,12880741,12880783,12880787,12880793,12880811,12880823,12880831,12880859,12880913,12880919,12880927,12880949,12880979,12880997,12880999]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearbyFifteenPr_sound : ∀ p ∈ nearbyFifteenPr, Nat.Prime p := by
  apply primes_of_checks
  unfold nearbyFifteenPr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl
private def q15Span0 : List ℕ := [0,2,3,2,17,2,5,2,3,2,3181,2,397,2,3,2,5,2,59,2,3,2,7,2,0,2,3,2,0,2,11,2,3,2,13,2,5,2,3,2,263,2,53,2,3,2,5,2,383,2,3,2,11,2,0,2,3,2,3037,2,13,2,3,2,7,2,5,2,3,2,19,2,17,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,0,2,239,2,3,2,1231,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK0 : good nearbyFifteenPr 12879859 q15Span0 = true := by decide +kernel
private def q15Span1 : List ℕ := [5,2,3,2,37,2,2711,2,3,2,5,2,19,2,3,2,13,2,29,2,3,2,11,2,7,2,3,2,0,2,5,2,3,2,269,2,89,2,3,2,5,2,13,2,3,2,0,2,0,2,3,2,7,2,0,2,3,2,67,2,5,2,3,2,0,2,7,2,3,2,5,2,41,2,3,2,29,2,17,2,3,2,1283,2,71,2,3,2,11,2,5,2,3,2,7,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK1 : good nearbyFifteenPr 12879955 q15Span1 = true := by decide +kernel
private def q15Span2 : List ℕ := [131,2,3,2,5,2,197,2,3,2,0,2,7,2,3,2,17,2,23,2,3,2,211,2,5,2,3,2,113,2,19,2,3,2,5,2,11,2,3,2,7,2,0,2,3,2,31,2,0,2,3,2,0,2,5,2,3,2,11,2,1493,2,3,2,5,2,0,2,3,2,0,2,157,2,3,2,13,2,0,2,3,2,7,2,5,2,3,2,0,2,181,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK2 : good nearbyFifteenPr 12880051 q15Span2 = true := by decide +kernel
private def q15Span3 : List ℕ := [7,2,3,2,0,2,11,2,3,2,19,2,31,2,3,2,1153,2,5,2,3,2,17,2,0,2,3,2,5,2,43,2,3,2,37,2,0,2,3,2,0,2,7,2,3,2,73,2,5,2,3,2,0,2,0,2,3,2,5,2,23,2,3,2,61,2,127,2,3,2,7,2,11,2,3,2,277,2,5,2,3,2,1913,2,7,2,3,2,5,2,17,2,3,2,11,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK3 : good nearbyFifteenPr 12880147 q15Span3 = true := by decide +kernel
private def q15Span4 : List ℕ := [997,2,3,2,0,2,983,2,3,2,23,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,17,2,7,2,3,2,0,2,0,2,3,2,13,2,5,2,3,2,0,2,0,2,3,2,5,2,599,2,3,2,7,2,47,2,3,2,11,2,13,2,3,2,131,2,5,2,3,2,0,2,29,2,3,2,5,2,467,2,3,2,0,2,61,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK4 : good nearbyFifteenPr 12880243 q15Span4 = true := by decide +kernel
private def q15Span5 : List ℕ := [17,2,3,2,7,2,5,2,3,2,43,2,11,2,3,2,5,2,7,2,3,2,13,2,2039,2,3,2,3121,2,173,2,3,2,11,2,5,2,3,2,29,2,1069,2,3,2,5,2,13,2,3,2,23,2,0,2,3,2,47,2,7,2,3,2,37,2,5,2,3,2,0,2,0,2,3,2,5,2,11,2,3,2,109,2,19,2,3,2,7,2,101,2,3,2,1867,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK5 : good nearbyFifteenPr 12880339 q15Span5 = true := by decide +kernel
private def q15Span6 : List ℕ := [5,2,3,2,11,2,7,2,3,2,5,2,0,2,3,2,151,2,569,2,3,2,0,2,103,2,3,2,449,2,5,2,3,2,7,2,0,2,3,2,5,2,37,2,3,2,3229,2,7,2,3,2,0,2,1439,2,3,2,2333,2,5,2,3,2,19,2,0,2,3,2,5,2,1297,2,3,2,7,2,0,2,3,2,13,2,41,2,3,2,0,2,5,2,3,2,23,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK6 : good nearbyFifteenPr 12880435 q15Span6 = true := by decide +kernel
private def q15Span7 : List ℕ := [31,2,3,2,5,2,19,2,3,2,587,2,13,2,3,2,673,2,11,2,3,2,7,2,5,2,3,2,0,2,359,2,3,2,5,2,7,2,3,2,11,2,293,2,3,2,17,2,3343,2,3,2,257,2,5,2,3,2,0,2,3371,2,3,2,5,2,3571,2,3,2,41,2,137,2,3,2,43,2,7,2,3,2,19,2,5,2,3,2,2693,2,13,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK7 : good nearbyFifteenPr 12880531 q15Span7 = true := by decide +kernel
private def q15Span8 : List ℕ := [193,2,3,2,73,2,2609,2,3,2,7,2,109,2,3,2,53,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,179,2,487,2,3,2,23,2,29,2,3,2,13,2,5,2,3,2,7,2,11,2,3,2,5,2,83,2,3,2,0,2,7,2,3,2,683,2,13,2,3,2,11,2,5,2,3,2,0,2,0,2,3,2,5,2,31,2,3,2,7,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK8 : good nearbyFifteenPr 12880627 q15Span8 = true := by decide +kernel
private def q15Span9 : List ℕ := [0,2,3,2,19,2,0,2,3,2,1709,2,5,2,3,2,0,2,0,2,3,2,5,2,11,2,3,2,13,2,151,2,3,2,113,2,23,2,3,2,7,2,5,2,3,2,11,2,619,2,3,2,5,2,7,2,3,2,17,2,0,2,3,2,0,2,479,2,3,2,0,2,5,2,3,2,307,2,461,2,3,2,5,2,2281,2,3,2,0,2,11,2,3,2,67,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK9 : good nearbyFifteenPr 12880723 q15Span9 = true := by decide +kernel
private def q15Span10 : List ℕ := [7,2,3,2,0,2,5,2,3,2,13,2,0,2,3,2,5,2,131,2,3,2,19,2,29,2,3,2,7,2,17,2,3,2,83,2,5,2,3,2,0,2,7,2,3,2,5,2,47,2,3,2,79,2,2339,2,3,2,137,2,11,2,3,2,17,2,5,2,3,2,7,2,71,2,3,2,5,2,23,2,3,2,11,2,7,2,3,2,13,2,1667,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK10 : good nearbyFifteenPr 12880819 q15Span10 = true := by decide +kernel
private def q15Span11 : List ℕ := [5,2,3,2,0,2,37,2,3,2,5,2,0,2,3,2,7,2,13,2,3,2,1249,2,59,2,3,2,23,2,5,2,3,2,0,2,17,2,3,2,5,2,389,2,3,2,47,2,2377,2,3,2,11,2,613,2,3,2,7,2,5,2,3,2,0,2,107,2,3,2,5,2,7,2,3,2,139,2,19,2,3,2,0,2,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK11 : good nearbyFifteenPr 12880915 q15Span11 = true := by decide +kernel
private def q15Tail11 := q15Span11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good11 : good nearbyFifteenPr 12880915 q15Tail11 = true :=
  q15SpanOK11
private def q15Tail10 := q15Span10 ++ q15Tail11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good10 : good nearbyFifteenPr 12880819 q15Tail10 = true :=
  good_append nearbyFifteenPr q15Span10 q15Tail11 12880819 q15SpanOK10 q15Good11
private def q15Tail9 := q15Span9 ++ q15Tail10
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good9 : good nearbyFifteenPr 12880723 q15Tail9 = true :=
  good_append nearbyFifteenPr q15Span9 q15Tail10 12880723 q15SpanOK9 q15Good10
private def q15Tail8 := q15Span8 ++ q15Tail9
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good8 : good nearbyFifteenPr 12880627 q15Tail8 = true :=
  good_append nearbyFifteenPr q15Span8 q15Tail9 12880627 q15SpanOK8 q15Good9
private def q15Tail7 := q15Span7 ++ q15Tail8
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good7 : good nearbyFifteenPr 12880531 q15Tail7 = true :=
  good_append nearbyFifteenPr q15Span7 q15Tail8 12880531 q15SpanOK7 q15Good8
private def q15Tail6 := q15Span6 ++ q15Tail7
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good6 : good nearbyFifteenPr 12880435 q15Tail6 = true :=
  good_append nearbyFifteenPr q15Span6 q15Tail7 12880435 q15SpanOK6 q15Good7
private def q15Tail5 := q15Span5 ++ q15Tail6
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good5 : good nearbyFifteenPr 12880339 q15Tail5 = true :=
  good_append nearbyFifteenPr q15Span5 q15Tail6 12880339 q15SpanOK5 q15Good6
private def q15Tail4 := q15Span4 ++ q15Tail5
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good4 : good nearbyFifteenPr 12880243 q15Tail4 = true :=
  good_append nearbyFifteenPr q15Span4 q15Tail5 12880243 q15SpanOK4 q15Good5
private def q15Tail3 := q15Span3 ++ q15Tail4
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good3 : good nearbyFifteenPr 12880147 q15Tail3 = true :=
  good_append nearbyFifteenPr q15Span3 q15Tail4 12880147 q15SpanOK3 q15Good4
private def q15Tail2 := q15Span2 ++ q15Tail3
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good2 : good nearbyFifteenPr 12880051 q15Tail2 = true :=
  good_append nearbyFifteenPr q15Span2 q15Tail3 12880051 q15SpanOK2 q15Good3
private def q15Tail1 := q15Span1 ++ q15Tail2
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good1 : good nearbyFifteenPr 12879955 q15Tail1 = true :=
  good_append nearbyFifteenPr q15Span1 q15Tail2 12879955 q15SpanOK1 q15Good2
private def q15Tail0 := q15Span0 ++ q15Tail1
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good0 : good nearbyFifteenPr 12879859 q15Tail0 = true :=
  good_append nearbyFifteenPr q15Span0 q15Tail1 12879859 q15SpanOK0 q15Good1
private def q15Rows0 : List (ℕ × ℕ × ℕ × ℕ) := [(201009,2765039,842021,12880411),(201010,2765053,842006,12880187),(201012,2765099,842008,12880201)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK0 : q15Rows0.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows1 : List (ℕ × ℕ × ℕ × ℕ) := [(201015,2765131,842007,12880199),(201016,2765143,842006,12880187),(201021,2765207,842005,12880183)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK1 : q15Rows1.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows2 : List (ℕ × ℕ × ℕ × ℕ) := [(201028,2765281,842030,12880589),(201047,2765519,842035,12880711),(201054,2765641,842038,12880739)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK2 : q15Rows2.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows3 : List (ℕ × ℕ × ℕ × ℕ) := [(201058,2765731,842030,12880589),(201059,2765753,841999,12880117),(201060,2765767,841990,12879983)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK3 : q15Rows3.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows4 : List (ℕ × ℕ × ℕ × ℕ) := [(201066,2765821,842038,12880739),(201068,2765837,842036,12880723),(201078,2765953,842052,12880997)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK4 : q15Rows4.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows5 : List (ℕ × ℕ × ℕ × ℕ) := [(201083,2766059,842035,12880711),(201085,2766119,842039,12880741),(201092,2766227,841996,12880093)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK5 : q15Rows5.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows6 : List (ℕ × ℕ × ℕ × ℕ) := [(201098,2766293,842032,12880657),(201099,2766301,842031,12880649),(201101,2766329,842035,12880711)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK6 : q15Rows6.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows7 : List (ℕ × ℕ × ℕ × ℕ) := [(201103,2766341,842053,12880999),(201105,2766367,842047,12880913),(201108,2766487,841990,12879983)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK7 : q15Rows7.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows8 : List (ℕ × ℕ × ℕ × ℕ) := [(201113,2766581,841983,12879859),(201115,2766593,841999,12880117),(201117,2766623,841999,12880117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK8 : q15Rows8.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows9 : List (ℕ × ℕ × ℕ × ℕ) := [(201118,2766637,841990,12879983),(201119,2766649,841987,12879941),(201120,2766661,842030,12880589)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK9 : q15Rows9.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows : List (ℕ × ℕ × ℕ × ℕ) := q15Rows0 ++ q15Rows1 ++ q15Rows2 ++ q15Rows3 ++ q15Rows4 ++ q15Rows5 ++ q15Rows6 ++ q15Rows7 ++ q15Rows8 ++ q15Rows9
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirty_witnesses (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 12879859 = 841982) :
    ∀ r ∈ q15Rows, 0 < r.2.2.1 ∧ (r.2.2.1+r.1) ∣ (Nat.nth Nat.Prime (r.2.2.1-1)+Nat.nth Nat.Prime (r.1-1)) := by
  have all : q15Rows.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by simp only [q15Rows, List.all_append, q15RowsOK0, q15RowsOK1, q15RowsOK2, q15RowsOK3, q15RowsOK4, q15RowsOK5, q15RowsOK6, q15RowsOK7, q15RowsOK8, q15RowsOK9, Bool.and_self]
  rintro ⟨n,s,m,x⟩ mem
  exact rowOK_sound inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982
    inputPr_sound nearbyFifteenPr_sound inputGood0 q15Good0 start base n s m x (List.all_eq_true.mp all (n,s,m,x) mem)

private def last18Pr : List ℕ := [204663737,204663751,204663769,204663773,204663779,204663827,204663847,204663857,204663859,204663863,204663883,204663887,204663911,204663917,204663931,204663937,204663947,204663971,204663989,204663997,204664001,204664013,204664063,204664073,204664079,204664099,204664123,204664129,204664153,204664157,204664231,204664237,204664259,204664261,204664283,204664289,204664307,204664337,204664379,204664433,204664441,204664457,204664459,204664507,204664531,204664553,204664567,204664591,204664601,204664609,204664619,204664631,204664657,204664673,204664703,204664721,204664763,204664783,204664793,204664843,204664847,204664849,204664897,204664909,204664937,204664949,204664963,204664981,204664987,204665009,204665011,204665033,204665047,204665089,204665137,204665143,204665173,204665177,204665179,204665183,204665189,204665233,204665269,204665281,204665287,204665297,204665299,204665333,204665341,204665353,204665371,204665387,204665411,204665413,204665437,204665449,204665459,204665519,204665543,204665579,204665599,204665621,204665639,204665653,204665711,204665717,204665719,204665743,204665761,204665779,204665801]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem last18Pr_sound : ∀ p ∈ last18Pr, Nat.Prime p := by
  apply primes_of_checks
  unfold last18Pr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl

private def last18Span0 : List ℕ := [0,2,7,2,3,2,59,2,5,2,3,2,73,2,0,2,3,2,5,2,1181,2,3,2,37,2,19,2,3,2,7,2,0,2,3,2,0,2,5,2,3,2,0,2,7,2,3,2,5,2,157,2,3,2,3947,2,53,2,3,2,13,2,17,2,3,2,47,2,5,2,3,2,7,2,11,2,3,2,5,2,29,2,3,2,23,2,7,2,3,2,0,2,31,2,3,2]

private theorem last18SpanOK0 : good last18Pr 204663737 last18Span0 = true := by decide +kernel

private def last18Span1 : List ℕ := [11,2,5,2,3,2,19,2,41,2,3,2,5,2,0,2,3,2,7,2,13553,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,593,2,2731,2,3,2,5,2,11,2,3,2,211,2,0,2,3,2,0,2,97,2,3,2,7,2,5,2,3,2,11,2,13,2,3,2,5,2,7,2,3,2,0,2,23,2,3,2,0,2,12611,2,3,2,41,2,5,2,3,2]

private theorem last18SpanOK1 : good last18Pr 204663833 last18Span1 = true := by decide +kernel

private def last18Span2 : List ℕ := [107,2,0,2,3,2,5,2,0,2,3,2,163,2,11,2,3,2,0,2,7,2,3,2,13,2,5,2,3,2,23,2,43,2,3,2,5,2,61,2,3,2,0,2,83,2,3,2,7,2,13,2,3,2,37,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,0,2,17,2,3,2,587,2,11,2,3,2,0,2,5,2,3,2,7,2,491,2,3,2]

private theorem last18SpanOK2 : good last18Pr 204663929 last18Span2 = true := by decide +kernel

private def last18Span3 : List ℕ := [5,2,5323,2,3,2,11,2,7,2,3,2,17,2,8287,2,3,2,6269,2,5,2,3,2,29,2,23,2,3,2,5,2,13,2,3,2,7,2,0,2,3,2,19,2,719,2,3,2,0,2,5,2,3,2,0,2,10937,2,3,2,5,2,41,2,3,2,11897,2,383,2,3,2,11,2,0,2,3,2,7,2,5,2,3,2,13,2,53,2,3,2,5,2,7,2,3,2]

private theorem last18SpanOK3 : good last18Pr 204664025 last18Span3 = true := by decide +kernel

private def last18Span4 : List ℕ := [181,2,0,2,3,2,313,2,0,2,3,2,43,2,5,2,3,2,17,2,11,2,3,2,5,2,8233,2,3,2,467,2,0,2,3,2,0,2,7,2,3,2,11,2,5,2,3,2,41,2,233,2,3,2,5,2,109,2,3,2,19,2,127,2,3,2,7,2,23,2,3,2,103,2,5,2,3,2,7187,2,7,2,3,2,5,2,11,2,3,2,61,2,13,2,3,2]

private theorem last18SpanOK4 : good last18Pr 204664121 last18Span4 = true := by decide +kernel

private def last18Span5 : List ℕ := [53,2,19,2,3,2,29,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,17,2,7,2,3,2,3847,2,641,2,3,2,2531,2,5,2,3,2,0,2,0,2,3,2,5,2,163,2,3,2,7,2,11,2,3,2,97,2,37,2,3,2,0,2,5,2,3,2,0,2,13,2,3,2,5,2,67,2,3,2,1279,2,211,2,3,2,0,2,17,2,3,2]

private theorem last18SpanOK5 : good last18Pr 204664217 last18Span5 = true := by decide +kernel

private def last18Span6 : List ℕ := [7,2,5,2,3,2,509,2,419,2,3,2,5,2,7,2,3,2,191,2,19,2,3,2,0,2,11,2,3,2,13,2,5,2,3,2,271,2,499,2,3,2,5,2,107,2,3,2,11,2,173,2,3,2,47,2,7,2,3,2,23,2,5,2,3,2,0,2,1483,2,3,2,5,2,31,2,3,2,43,2,317,2,3,2,7,2,103,2,3,2,2903,2,5,2,3,2]

private theorem last18SpanOK6 : good last18Pr 204664313 last18Span6 = true := by decide +kernel

private def last18Span7 : List ℕ := [19,2,7,2,3,2,5,2,347,2,3,2,13,2,13901,2,3,2,11,2,53,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,13,2,3,2,59,2,7,2,3,2,0,2,0,2,3,2,149,2,5,2,3,2,11831,2,11,2,3,2,5,2,43,2,3,2,7,2,179,2,3,2,1583,2,89,2,3,2,11,2,5,2,3,2,13,2,37,2,3,2]

private theorem last18SpanOK7 : good last18Pr 204664409 last18Span7 = true := by decide +kernel

private def last18Span8 : List ℕ := [5,2,0,2,3,2,23,2,17,2,3,2,9601,2,421,2,3,2,7,2,5,2,3,2,71,2,0,2,3,2,5,2,7,2,3,2,5333,2,239,2,3,2,17,2,8429,2,3,2,0,2,5,2,3,2,11,2,19,2,3,2,5,2,0,2,3,2,29,2,31,2,3,2,13,2,7,2,3,2,113,2,5,2,3,2,79,2,0,2,3,2,5,2,6679,2,3,2]

private theorem last18SpanOK8 : good last18Pr 204664505 last18Span8 = true := by decide +kernel

private def last18Span9 : List ℕ := [0,2,11,2,3,2,7,2,0,2,3,2,109,2,5,2,3,2,0,2,7,2,3,2,5,2,821,2,3,2,0,2,2447,2,3,2,19,2,5471,2,3,2,1471,2,5,2,3,2,7,2,8543,2,3,2,5,2,0,2,3,2,41,2,7,2,3,2,89,2,11,2,3,2,0,2,5,2,3,2,167,2,13,2,3,2,5,2,29,2,3,2,7,2,947,2,3,2]

private theorem last18SpanOK9 : good last18Pr 204664601 last18Span9 = true := by decide +kernel

private def last18Span10 : List ℕ := [31,2,61,2,3,2,0,2,5,2,3,2,173,2,137,2,3,2,5,2,17,2,3,2,0,2,37,2,3,2,193,2,157,2,3,2,7,2,5,2,3,2,8237,2,23,2,3,2,5,2,7,2,3,2,17,2,313,2,3,2,11,2,13,2,3,2,0,2,5,2,3,2,661,2,73,2,3,2,5,2,257,2,3,2,3517,2,0,2,3,2,23,2,7,2,3,2]

private theorem last18SpanOK10 : good last18Pr 204664697 last18Span10 = true := by decide +kernel

private def last18Span11 : List ℕ := [0,2,5,2,3,2,8599,2,11,2,3,2,5,2,4871,2,3,2,13,2,71,2,3,2,7,2,17,2,3,2,11,2,5,2,3,2,1231,2,7,2,3,2,5,2,13,2,3,2,179,2,0,2,3,2,0,2,0,2,3,2,17,2,5,2,3,2,7,2,29,2,3,2,5,2,11,2,3,2,37,2,7,2,3,2,3767,2,23,2,3,2,31,2,5,2,3,2]

private theorem last18SpanOK11 : good last18Pr 204664793 last18Span11 = true := by decide +kernel

private def last18Span12 : List ℕ := [11,2,271,2,3,2,5,2,0,2,3,2,7,2,19,2,3,2,41,2,0,2,3,2,331,2,5,2,3,2,29,2,17,2,3,2,5,2,307,2,3,2,47,2,11,2,3,2,0,2,9649,2,3,2,7,2,5,2,3,2,0,2,521,2,3,2,5,2,7,2,3,2,1907,2,0,2,3,2,13,2,83,2,3,2,547,2,5,2,3,2,19,2,0,2,3,2]

private theorem last18SpanOK12 : good last18Pr 204664889 last18Span12 = true := by decide +kernel

private def last18Span13 : List ℕ := [5,2,0,2,3,2,5437,2,13,2,3,2,2297,2,7,2,3,2,491,2,5,2,3,2,0,2,0,2,3,2,5,2,19,2,3,2,11,2,17,2,3,2,7,2,2459,2,3,2,0,2,5,2,3,2,6607,2,7,2,3,2,5,2,0,2,3,2,277,2,97,2,3,2,17,2,149,2,3,2,23,2,5,2,3,2,7,2,13,2,3,2,5,2,1693,2,3,2]

private theorem last18SpanOK13 : good last18Pr 204664985 last18Span13 = true := by decide +kernel

private def last18Span14 : List ℕ := [5801,2,7,2,3,2,11,2,0,2,3,2,19,2,5,2,3,2,131,2,67,2,3,2,5,2,5711,2,3,2,7,2,193,2,3,2,349,2,47,2,3,2,13,2,5,2,3,2,139,2,11,2,3,2,5,2,0,2,3,2,601,2,0,2,3,2,211,2,13,2,3,2,7,2,5,2,3,2,17,2,3433,2,3,2,5,2,7,2,3,2,53,2,0,2,3,2]

private theorem last18SpanOK14 : good last18Pr 204665081 last18Span14 = true := by decide +kernel

private def last18Span15 : List ℕ := [0,2,0,2,3,2,0,2,5,2,3,2,0,2,1033,2,3,2,5,2,11,2,3,2,13,2,929,2,3,2,19,2,7,2,3,2,47,2,5,2,3,2,11,2,79,2,3,2,5,2,13,2,3,2,2879,2,0,2,3,2,7,2,71,2,3,2,227,2,5,2,3,2,151,2,7,2,3,2,5,2,367,2,3,2,17,2,11,2,3,2,29,2,0,2,3,2]

private theorem last18SpanOK15 : good last18Pr 204665177 last18Span15 = true := by decide +kernel

private def last18Span16 : List ℕ := [1319,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,257,2,7,2,3,2,0,2,0,2,3,2,1297,2,5,2,3,2,61,2,739,2,3,2,5,2,31,2,3,2,7,2,12743,2,3,2,953,2,11,2,3,2,0,2,5,2,3,2,23,2,0,2,3,2,5,2,167,2,3,2,11,2,0,2,3,2,13,2,19,2,3,2,7,2,5,2,3,2]

private theorem last18SpanOK16 : good last18Pr 204665273 last18Span16 = true := by decide +kernel

private def last18Span17 : List ℕ := [67,2,0,2,3,2,5,2,7,2,3,2,71,2,13,2,3,2,0,2,37,2,3,2,10627,2,5,2,3,2,41,2,47,2,3,2,5,2,139,2,3,2,0,2,0,2,3,2,11,2,7,2,3,2,43,2,5,2,3,2,103,2,17,2,3,2,5,2,0,2,3,2,29,2,1283,2,3,2,7,2,0,2,3,2,127,2,5,2,3,2,0,2,7,2,3,2]

private theorem last18SpanOK17 : good last18Pr 204665369 last18Span17 = true := by decide +kernel

private def last18Span18 : List ℕ := [5,2,83,2,3,2,2917,2,19,2,3,2,23,2,4423,2,3,2,11,2,5,2,3,2,7,2,101,2,3,2,5,2,3677,2,3,2,73,2,7,2,3,2,281,2,43,2,3,2,13,2,5,2,3,2,0,2,12577,2,3,2,5,2,11,2,3,2,7,2,17,2,3,2,37,2,13,2,3,2,0,2,5,2,3,2,11,2,151,2,3,2,5,2,29,2,3,2]

private theorem last18SpanOK18 : good last18Pr 204665465 last18Span18 = true := by decide +kernel

private def last18Span19 : List ℕ := [3221,2,41,2,3,2,17,2,23,2,3,2,7,2,5,2,3,2,0,2,1381,2,3,2,5,2,7,2,3,2,13,2,11,2,3,2,2089,2,0,2,3,2,3863,2,5,2,3,2,223,2,37,2,3,2,5,2,13,2,3,2,0,2,131,2,3,2,31,2,7,2,3,2,83,2,5,2,3,2,0,2,107,2,3,2,5,2,73,2,3,2,251,2,0,2,3,2]

private theorem last18SpanOK19 : good last18Pr 204665561 last18Span19 = true := by decide +kernel

private def last18Span20 : List ℕ := [7,2,11,2,3,2,19,2,5,2,3,2,13,2,7,2,3,2,5,2,433,2,3,2,11,2,47,2,3,2,617,2,31,2,3,2,101,2,5,2,3,2,7,2,19,2,3,2,5,2,23,2,3,2,0,2,7,2,3,2,0,2,0,2,3,2,2633,2,5,2,3,2,199,2,29,2,3,2,5,2,17,2,3,2,7,2,0,2,3,2,11,2,59,2,3,2]

private theorem last18SpanOK20 : good last18Pr 204665657 last18Span20 = true := by decide +kernel

private def last18Span21 : List ℕ := [23,2,5,2,3,2,37,2,0,2,3,2,5,2,43,2,3,2,17,2,13,2,3,2,19,2,0,2,3,2,7,2,5,2,3,2,29,2,11,2,3,2,5,2,7,2,3,2,0]

private theorem last18SpanOK21 : good last18Pr 204665753 last18Span21 = true := by decide +kernel

private def last18Tail21 := last18Span21

private theorem last18Good21 : good last18Pr 204665753 last18Tail21 = true := last18SpanOK21

private def last18Tail20 := last18Span20 ++ last18Tail21

private theorem last18Good20 : good last18Pr 204665657 last18Tail20 = true := good_append last18Pr last18Span20 last18Tail21 204665657 last18SpanOK20 last18Good21

private def last18Tail19 := last18Span19 ++ last18Tail20

private theorem last18Good19 : good last18Pr 204665561 last18Tail19 = true := good_append last18Pr last18Span19 last18Tail20 204665561 last18SpanOK19 last18Good20

private def last18Tail18 := last18Span18 ++ last18Tail19

private theorem last18Good18 : good last18Pr 204665465 last18Tail18 = true := good_append last18Pr last18Span18 last18Tail19 204665465 last18SpanOK18 last18Good19

private def last18Tail17 := last18Span17 ++ last18Tail18

private theorem last18Good17 : good last18Pr 204665369 last18Tail17 = true := good_append last18Pr last18Span17 last18Tail18 204665369 last18SpanOK17 last18Good18

private def last18Tail16 := last18Span16 ++ last18Tail17

private theorem last18Good16 : good last18Pr 204665273 last18Tail16 = true := good_append last18Pr last18Span16 last18Tail17 204665273 last18SpanOK16 last18Good17

private def last18Tail15 := last18Span15 ++ last18Tail16

private theorem last18Good15 : good last18Pr 204665177 last18Tail15 = true := good_append last18Pr last18Span15 last18Tail16 204665177 last18SpanOK15 last18Good16

private def last18Tail14 := last18Span14 ++ last18Tail15

private theorem last18Good14 : good last18Pr 204665081 last18Tail14 = true := good_append last18Pr last18Span14 last18Tail15 204665081 last18SpanOK14 last18Good15

private def last18Tail13 := last18Span13 ++ last18Tail14

private theorem last18Good13 : good last18Pr 204664985 last18Tail13 = true := good_append last18Pr last18Span13 last18Tail14 204664985 last18SpanOK13 last18Good14

private def last18Tail12 := last18Span12 ++ last18Tail13

private theorem last18Good12 : good last18Pr 204664889 last18Tail12 = true := good_append last18Pr last18Span12 last18Tail13 204664889 last18SpanOK12 last18Good13

private def last18Tail11 := last18Span11 ++ last18Tail12

private theorem last18Good11 : good last18Pr 204664793 last18Tail11 = true := good_append last18Pr last18Span11 last18Tail12 204664793 last18SpanOK11 last18Good12

private def last18Tail10 := last18Span10 ++ last18Tail11

private theorem last18Good10 : good last18Pr 204664697 last18Tail10 = true := good_append last18Pr last18Span10 last18Tail11 204664697 last18SpanOK10 last18Good11

private def last18Tail9 := last18Span9 ++ last18Tail10

private theorem last18Good9 : good last18Pr 204664601 last18Tail9 = true := good_append last18Pr last18Span9 last18Tail10 204664601 last18SpanOK9 last18Good10

private def last18Tail8 := last18Span8 ++ last18Tail9

private theorem last18Good8 : good last18Pr 204664505 last18Tail8 = true := good_append last18Pr last18Span8 last18Tail9 204664505 last18SpanOK8 last18Good9

private def last18Tail7 := last18Span7 ++ last18Tail8

private theorem last18Good7 : good last18Pr 204664409 last18Tail7 = true := good_append last18Pr last18Span7 last18Tail8 204664409 last18SpanOK7 last18Good8

private def last18Tail6 := last18Span6 ++ last18Tail7

private theorem last18Good6 : good last18Pr 204664313 last18Tail6 = true := good_append last18Pr last18Span6 last18Tail7 204664313 last18SpanOK6 last18Good7

private def last18Tail5 := last18Span5 ++ last18Tail6

private theorem last18Good5 : good last18Pr 204664217 last18Tail5 = true := good_append last18Pr last18Span5 last18Tail6 204664217 last18SpanOK5 last18Good6

private def last18Tail4 := last18Span4 ++ last18Tail5

private theorem last18Good4 : good last18Pr 204664121 last18Tail4 = true := good_append last18Pr last18Span4 last18Tail5 204664121 last18SpanOK4 last18Good5

private def last18Tail3 := last18Span3 ++ last18Tail4

private theorem last18Good3 : good last18Pr 204664025 last18Tail3 = true := good_append last18Pr last18Span3 last18Tail4 204664025 last18SpanOK3 last18Good4

private def last18Tail2 := last18Span2 ++ last18Tail3

private theorem last18Good2 : good last18Pr 204663929 last18Tail2 = true := good_append last18Pr last18Span2 last18Tail3 204663929 last18SpanOK2 last18Good3

private def last18Tail1 := last18Span1 ++ last18Tail2

private theorem last18Good1 : good last18Pr 204663833 last18Tail1 = true := good_append last18Pr last18Span1 last18Tail2 204663833 last18SpanOK1 last18Good2

private def last18Tail0 := last18Span0 ++ last18Tail1

private theorem last18Good0 : good last18Pr 204663737 last18Tail0 = true := good_append last18Pr last18Span0 last18Tail1 204663737 last18SpanOK0 last18Good1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201050 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 204663737 = 11322799) :
    0 < (11322840 : ℕ) ∧ (11322840+201050) ∣ (Nat.nth Nat.Prime (11322840-1)+Nat.nth Nat.Prime (201050-1)) :=
  rowOK_sound inputPr last18Pr inputSuffix0 last18Tail0 2764891 201000 204663737 11322799
    inputPr_sound last18Pr_sound inputGood0 last18Good0 input_anchor partner_anchor 201050 2765579 11322840 204664441 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201062 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 204663737 = 11322799) :
    0 < (11322800 : ℕ) ∧ (11322800+201062) ∣ (Nat.nth Nat.Prime (11322800-1)+Nat.nth Nat.Prime (201062-1)) :=
  rowOK_sound inputPr last18Pr inputSuffix0 last18Tail0 2764891 201000 204663737 11322799
    inputPr_sound last18Pr_sound inputGood0 last18Good0 input_anchor partner_anchor 201062 2765779 11322800 204663737 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201086 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 204663737 = 11322799) :
    0 < (11322907 : ℕ) ∧ (11322907+201086) ∣ (Nat.nth Nat.Prime (11322907-1)+Nat.nth Nat.Prime (201086-1)) :=
  rowOK_sound inputPr last18Pr inputSuffix0 last18Tail0 2764891 201000 204663737 11322799
    inputPr_sound last18Pr_sound inputGood0 last18Good0 input_anchor partner_anchor 201086 2766131 11322907 204665743 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201088 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 204663737 = 11322799) :
    0 < (11322910 : ℕ) ∧ (11322910+201088) ∣ (Nat.nth Nat.Prime (11322910-1)+Nat.nth Nat.Prime (201088-1)) :=
  rowOK_sound inputPr last18Pr inputSuffix0 last18Tail0 2764891 201000 204663737 11322799
    inputPr_sound last18Pr_sound inputGood0 last18Good0 input_anchor partner_anchor 201088 2766163 11322910 204665801 (by decide +kernel)

private def last19Pr : List ℕ := [533974901]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem last19Pr_sound : ∀ p ∈ last19Pr, Nat.Prime p := by
  apply primes_of_checks
  unfold last19Pr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl

private def last19Span0 : List ℕ := [0]

private theorem last19SpanOK0 : good last19Pr 533974901 last19Span0 = true := by decide +kernel

private def last19Tail0 := last19Span0

private theorem last19Good0 : good last19Pr 533974901 last19Tail0 = true := last19SpanOK0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201023 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 533974901 = 28048456) :
    0 < (28048457 : ℕ) ∧ (28048457+201023) ∣ (Nat.nth Nat.Prime (28048457-1)+Nat.nth Nat.Prime (201023-1)) :=
  rowOK_sound inputPr last19Pr inputSuffix0 last19Tail0 2764891 201000 533974901 28048456
    inputPr_sound last19Pr_sound inputGood0 last19Good0 input_anchor partner_anchor 201023 2765219 28048457 533974901 (by decide +kernel)

private def last20Pr : List ℕ := [1418926807]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem last20Pr_sound : ∀ p ∈ last20Pr, Nat.Prime p := by
  apply primes_of_checks
  unfold last20Pr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl

private def last20Span0 : List ℕ := [0]

private theorem last20SpanOK0 : good last20Pr 1418926807 last20Span0 = true := by decide +kernel

private def last20Tail0 := last20Span0

private theorem last20Good0 : good last20Pr 1418926807 last20Tail0 = true := last20SpanOK0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201089 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 1418926807 = 70883560) :
    0 < (70883561 : ℕ) ∧ (70883561+201089) ∣ (Nat.nth Nat.Prime (70883561-1)+Nat.nth Nat.Prime (201089-1)) :=
  rowOK_sound inputPr last20Pr inputSuffix0 last20Tail0 2764891 201000 1418926807 70883560
    inputPr_sound last20Pr_sound inputGood0 last20Good0 input_anchor partner_anchor 201089 2766193 70883561 1418926807 (by decide +kernel)

end PartnerGap

end A247824EndpointCounts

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

open A247824EndpointCounts

/-- It suffices to certify the small queried ranks, the recursive sieve counts,
and the semiprime sums in the fourteen rows. -/
private theorem anchors_from_meissel (rank : ℕ → ℕ)
    (reads : ∀ r ∈ anchorRows, ∀ z, r.queries z → rank z = Nat.count Nat.Prime z)
    (evidence : ∀ r ∈ anchorRows, r.evidence rank) : H1 := by
  have lookup (x v : ℕ) (mem : (x,v) ∈ anchorRows.map (fun r => (r.upper+1,r.finalCount))) :
      Nat.count Nat.Prime x = v := by
    obtain ⟨r,member,keys⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj keys
    exact anchor_count r member rank (reads r member) (evidence r member)
  refine ⟨lookup _ _ (by decide +kernel), lookup _ _ (by decide +kernel), ?_⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact lookup _ _ (by decide +kernel)

/-- A prime-count table correct below 67,520,066 suffices for every lookup.
Each row consists of the inclusive endpoint, cutoff, cutoff rank, survivor count,
semiprime correction, and final rank. The fold computes the survivor count. -/
theorem anchors_from_bounded_counts (rank : ℕ → ℕ)
    (correct : ∀ z, z ≤ 67520065 → rank z = Nat.count Nat.Prime z) :
    let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (2764890,140,34,309310,108343,201000), (5800079,179,41,621575,221615,400000),
      (2,1,0,2,0,1), (12251548,230,50,1256748,453355,803442),
      (32431180,318,66,3138697,1140008,1998754), (80488326,431,83,7447070,2750904,4696248),
      (204663736,589,107,18054791,6732098,11322799), (533974900,811,141,44845648,16797332,28048456),
      (1418926806,1123,188,113524909,42641536,70883560), (3810541416,1561,246,291981601,110597529,181384317),
      (10286205948,2174,326,754858963,287385713,467473575), (27839672320,3030,434,1959387832,749065826,1210322439),
      (75423821658,4225,578,5100345157,1957779793,3142565941),
      (554879887636,8217,1029,34792013649,13450589832,21341424845)]
    let sieve := fun (ps : List ℕ) (x : ℕ) =>
      (ps.foldr (fun p (rest : ℕ → ℕ) t => rest t - rest (t/p)) (fun t => t)) x
    (∀ row ∈ rows, let x := row.1; let c := row.2.1
      rank (c+1) = row.2.2.1 ∧
      sieve ((List.range (c+1)).filter (fun p => decide p.Prime)) x = row.2.2.2.1 ∧
      (∑ p ∈ (Finset.Icc (c+1) x.sqrt).filter Nat.Prime, (rank (x/p+1)-rank p)) = row.2.2.2.2.1) → H1 := by
  intro rows sieve checks
  apply anchors_from_meissel rank
  · exact fun r hr z queried => correct z (anchor_query_bound r hr queried)
  · intro r hr
    let tuple := fun a : AnchorRow =>
      (a.upper,a.cutoff,a.cutoffCount,a.survivorsCount,a.pairCount,a.finalCount)
    have member : tuple r ∈ rows := by
      change tuple r ∈ anchorRows.map tuple
      exact List.mem_map.mpr ⟨r,hr,rfl⟩
    obtain ⟨cut,survivors,pairs⟩ := checks (tuple r) member
    refine ⟨cut,?_,pairs⟩
    rw [← fold_survivors]
    exact survivors

/-- There are exactly 803442 primes below the first endpoint of the second partner interval. -/
theorem first_partner_endpoint : Nat.count Nat.Prime 12251549 = 803442 :=
  A247824EndpointCounts.first_partner_endpoint

/-- The second nontrivial partner interval starts after exactly 1998754 primes. -/
theorem second_partner_endpoint : Nat.count Nat.Prime 32431181 = 1998754 :=
  A247824EndpointCounts.second_partner_endpoint

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- The 803443rd prime is the lower endpoint for quotient 15. -/
theorem first_partner_value : Nat.nth Nat.Prime 803442 = 12251549 := by
  rw [←first_partner_endpoint]
  exact Nat.nth_count (by norm_num : Nat.Prime 12251549)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- The 1998755th prime is the lower endpoint for quotient 16. -/
theorem second_partner_value : Nat.nth Nat.Prime 1998754 = 32431181 := by
  rw [←second_partner_endpoint]
  exact Nat.nth_count (by norm_num : Nat.Prime 32431181)

/-- Both input rank anchors required by H1 follow from the certified prime counts. -/
theorem input_endpoint_counts : Nat.count Nat.Prime 2764891 = 201000 ∧ Nat.count Nat.Prime 5800080 = 400000 :=
  ⟨A247824EndpointCounts.lowerInputEndpoint, A247824EndpointCounts.upperInputEndpoint⟩

/-- Explicit partners for the first and last indices of the leased interval. -/
theorem boundary_witnesses :
    (294281 ∈ { m : ℕ | 0 < m ∧ (m+201001) ∣
      (Nat.nth Nat.Prime (m-1) + Nat.nth Nat.Prime (201001-1)) }) ∧
    (803476 ∈ { m : ℕ | 0 < m ∧ (m+400000) ∣
      (Nat.nth Nat.Prime (m-1) + Nat.nth Nat.Prime (400000-1)) }) :=
  A247824EndpointCounts.PartnerGap.boundary_partners input_endpoint_counts.1 input_endpoint_counts.2
    A247824EndpointCounts.firstInputWitnessEndpoint first_partner_endpoint
    A247824EndpointCounts.PartnerGap.partner_gap

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified_indices_eq : ([201001,201002,201004,201005,201006,201007,201008,201013,201017,201018,201019,201020,201022,201024,201025,201026,201027,201029,201031,201033,201034,201035,201036,201037,201038,201039,201040,201041,201042,201043,201044,201045,201046,201048,201049,201051,201052,201053,201055,201056,201057,201061,201063,201064,201065,201067,201069,201070,201071,201072,201073,201075,201076,201077,201079,201080,201081,201082,201084,201087,201093,201095,201096,201100,201102,201104,201107,201125,201126,201127,201128] : List ℕ) = A247824EndpointCounts.PartnerGap.verifiedRows.map Prod.fst := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem certified_input_count :
    let indices := ([201001,201002,201004,201005,201006,201007,201008,201013,201017,201018,201019,201020,201022,201024,201025,201026,201027,201029,201031,201033,201034,201035,201036,201037,201038,201039,201040,201041,201042,201043,201044,201045,201046,201048,201049,201051,201052,201053,201055,201056,201057,201061,201063,201064,201065,201067,201069,201070,201071,201072,201073,201075,201076,201077,201079,201080,201081,201082,201084,201087,201093,201095,201096,201100,201102,201104,201107,201125,201126,201127,201128] : List ℕ)
    indices.length = 71 ∧ indices.Nodup := by decide +kernel

theorem certified_input_partners : ∀ n ∈ ([201001,201002,201004,201005,201006,201007,201008,201013,201017,201018,201019,201020,201022,201024,201025,201026,201027,201029,201031,201033,201034,201035,201036,201037,201038,201039,201040,201041,201042,201043,201044,201045,201046,201048,201049,201051,201052,201053,201055,201056,201057,201061,201063,201064,201065,201067,201069,201070,201071,201072,201073,201075,201076,201077,201079,201080,201081,201082,201084,201087,201093,201095,201096,201100,201102,201104,201107,201125,201126,201127,201128] : List ℕ),
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  intro n mem
  rw [certified_indices_eq] at mem
  obtain ⟨⟨i,s,m,x⟩,hr,eq⟩ := List.mem_map.mp mem
  change i = n at eq
  subst n
  exact ⟨m, A247824EndpointCounts.PartnerGap.near_interval_witnesses
    input_endpoint_counts.1 A247824EndpointCounts.firstInputWitnessEndpoint (i,s,m,x) hr⟩

/-- The quotient-17 interval starts at the 4696249th prime. -/
theorem third_partner_endpoint : Nat.count Nat.Prime 80488327 = 4696248 :=
  A247824EndpointCounts.third_partner_endpoint

theorem third_partner_value : Nat.nth Nat.Prime 4696248 = 80488327 :=
  A247824EndpointCounts.third_partner_value

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem third_indices_eq : ([201003,201011,201094,201116,201122,201124] : List ℕ) = A247824EndpointCounts.PartnerGap.sixRows.map Prod.fst := by
  decide +kernel

theorem quotient_seventeen_partners : ∀ n ∈ ([201003,201011,201094,201116,201122,201124] : List ℕ),
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  intro n mem
  rw [third_indices_eq] at mem
  obtain ⟨⟨i,s,m,x⟩,hr,eq⟩ := List.mem_map.mp mem
  change i = n at eq
  subst n
  exact ⟨m, A247824EndpointCounts.PartnerGap.six_witnesses
    input_endpoint_counts.1 third_partner_endpoint (i,s,m,x) hr⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem sixteen_indices_eq : ([201014,201030,201032,201074,201090,201091,201097,201106,201109,201110,201111,201112,201114,201121,201123] : List ℕ) = A247824EndpointCounts.PartnerGap.sixteenRows.map Prod.fst := by
  decide +kernel

theorem quotient_sixteen_partners : ∀ n ∈ ([201014,201030,201032,201074,201090,201091,201097,201106,201109,201110,201111,201112,201114,201121,201123] : List ℕ),
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  intro n mem
  rw [sixteen_indices_eq] at mem
  obtain ⟨⟨i,s,m,x⟩,hr,eq⟩ := List.mem_map.mp mem
  change i = n at eq
  subst n
  exact ⟨m, A247824EndpointCounts.PartnerGap.fifteen_witnesses
    input_endpoint_counts.1 second_partner_endpoint (i,s,m,x) hr⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- All 93 certified inputs are distinct, and each has a partner for the original divisibility statement. -/
theorem verified_input_cases :
    let indices : List ℕ := [201001,201002,201004,201005,201006,201007,201008,201013,201017,201018,201019,201020,201022,201024,201025,201026,201027,201029,201031,201033,201034,201035,201036,201037,201038,201039,201040,201041,201042,201043,201044,201045,201046,201048,201049,201051,201052,201053,201055,201056,201057,201061,201063,201064,201065,201067,201069,201070,201071,201072,201073,201075,201076,201077,201079,201080,201081,201082,201084,201087,201093,201095,201096,201100,201102,201104,201107,201125,201126,201127,201128] ++ ([201003,201011,201094,201116,201122,201124] ++ ([201014,201030,201032,201074,201090,201091,201097,201106,201109,201110,201111,201112,201114,201121,201123] ++ [400000]))
    indices.length = 93 ∧ indices.Nodup ∧ ∀ n ∈ indices,
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro n mem
  rcases List.mem_append.mp mem with a | b
  · exact certified_input_partners n a
  rcases List.mem_append.mp b with a | b
  · exact quotient_seventeen_partners n a
  rcases List.mem_append.mp b with a | b
  · exact quotient_sixteen_partners n a
  · have eq : n = 400000 := by simpa using b
    subst n
    exact ⟨803476, boundary_witnesses.2⟩

/-- The additional short quotient-15 window starts after exactly 841982 primes. -/
theorem nearby_quotient_fifteen_rank : Nat.count Nat.Prime 12879859 = 841982 :=
  A247824EndpointCounts.nearFifteenEndpoint

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem fifteen_indices_eq : ([201009,201010,201012,201015,201016,201021,201028,201047,201054,201058,201059,201060,201066,201068,201078,201083,201085,201092,201098,201099,201101,201103,201105,201108,201113,201115,201117,201118,201119,201120] : List ℕ) = A247824EndpointCounts.PartnerGap.q15Rows.map Prod.fst := by
  decide +kernel

theorem quotient_fifteen_partners : ∀ n ∈ ([201009,201010,201012,201015,201016,201021,201028,201047,201054,201058,201059,201060,201066,201068,201078,201083,201085,201092,201098,201099,201101,201103,201105,201108,201113,201115,201117,201118,201119,201120] : List ℕ), ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  intro n mem
  rw [fifteen_indices_eq] at mem
  obtain ⟨⟨i,s,m,x⟩,hr,eq⟩ := List.mem_map.mp mem
  change i = n at eq
  subst n
  exact ⟨m, A247824EndpointCounts.PartnerGap.thirty_witnesses
    input_endpoint_counts.1 nearby_quotient_fifteen_rank (i,s,m,x) hr⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem first_window_routes : ∀ i : Fin 128,
    let n := 201001+i.val
    n ∈ ([201001,201002,201004,201005,201006,201007,201008,201013,201017,201018,201019,201020,201022,201024,201025,201026,201027,201029,201031,201033,201034,201035,201036,201037,201038,201039,201040,201041,201042,201043,201044,201045,201046,201048,201049,201051,201052,201053,201055,201056,201057,201061,201063,201064,201065,201067,201069,201070,201071,201072,201073,201075,201076,201077,201079,201080,201081,201082,201084,201087,201093,201095,201096,201100,201102,201104,201107,201125,201126,201127,201128] : List ℕ) ∨ n ∈ ([201009,201010,201012,201015,201016,201021,201028,201047,201054,201058,201059,201060,201066,201068,201078,201083,201085,201092,201098,201099,201101,201103,201105,201108,201113,201115,201117,201118,201119,201120] : List ℕ) ∨ n ∈ ([201014,201030,201032,201074,201090,201091,201097,201106,201109,201110,201111,201112,201114,201121,201123] : List ℕ) ∨
      n ∈ ([201003,201011,201094,201116,201122,201124] : List ℕ) ∨ n ∈ ([201023,201050,201062,201086,201088,201089] : List ℕ) := by decide +kernel

/-- Every input among the first 128 of the leased interval, with six explicitly listed exceptions, has a checked partner. -/
theorem first_window_except_six (n : ℕ) (lo : 201001 ≤ n) (hi : n ≤ 201128)
    (covered : n ∉ ([201023,201050,201062,201086,201088,201089] : List ℕ)) :
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  have h := first_window_routes ⟨n-201001,by omega⟩
  dsimp only at h
  rw [show 201001 + (n-201001) = n by omega] at h
  rcases h with a | b | c | d | e
  · exact certified_input_partners n a
  · exact quotient_fifteen_partners n b
  · exact quotient_sixteen_partners n c
  · exact quotient_seventeen_partners n d
  · exact (covered e).elim

/-- The prime starting the quotient-18 interval has index 11,322,800. -/
theorem quotient_eighteen_endpoint : Nat.count Nat.Prime 204663737 = 11322799 :=
  A247824EndpointCounts.fourth_partner_endpoint

/-- All but two inputs in the opening 128-term window have unconditional divisibility witnesses. -/
theorem first_window_except_two (n : ℕ) (low : 201001 ≤ n) (high : n ≤ 201128)
    (covered : n ∉ ([201023,201089] : List ℕ)) :
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  by_cases old : n ∈ ([201023,201050,201062,201086,201088,201089] : List ℕ)
  · have h : n = 201050 ∨ n = 201062 ∨ n = 201086 ∨ n = 201088 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at old covered
      omega
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨11322840, A247824EndpointCounts.PartnerGap.partner201050 input_endpoint_counts.1 quotient_eighteen_endpoint⟩
    · exact ⟨11322800, A247824EndpointCounts.PartnerGap.partner201062 input_endpoint_counts.1 quotient_eighteen_endpoint⟩
    · exact ⟨11322907, A247824EndpointCounts.PartnerGap.partner201086 input_endpoint_counts.1 quotient_eighteen_endpoint⟩
    · exact ⟨11322910, A247824EndpointCounts.PartnerGap.partner201088 input_endpoint_counts.1 quotient_eighteen_endpoint⟩
  · exact first_window_except_six n low high old

/-- Two absolute prime counts suffice for the two remaining indices. -/
theorem remaining_two_partners
    (a : Nat.count Nat.Prime 533974901 = 28048456)
    (b : Nat.count Nat.Prime 1418926807 = 70883560) :
    (28048457 ∈ { m : ℕ | 0 < m ∧ (m+201023) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (201023-1)) }) ∧
    (70883561 ∈ { m : ℕ | 0 < m ∧ (m+201089) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (201089-1)) }) :=
  ⟨A247824EndpointCounts.PartnerGap.partner201023 input_endpoint_counts.1 a,
   A247824EndpointCounts.PartnerGap.partner201089 input_endpoint_counts.1 b⟩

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
