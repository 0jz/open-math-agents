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


private def rankFactor : ℕ := 0x17c331c187f20bb43016934344e8ac2e83b68cdc436bd6533a2c134a6d2810b8a9b65fea62368c1548a3c0cb17d529d4111510195601c8a127f4504de852724df6d2bb6d53ba9b773412a95bf89a8630bdaa6ca7c92e218990ab81aa7d917be12fe2c504e312788eb83152f7099e93fe020e0eb54c5d22be1a7be26078e1319723c9b199d679ae422b8492fd8f71640043a9e672df68e1a56cf1db03ed3af3bf16d39ae1b0313ab1b5a7d33de858b98f69ec104ecc9c030e5a0a533cc8d37c5f82d147f6ece2f87983a4c31a8ec0d73d1d217ddc0d74e382245f7ddfb2a1591735c6391bf9d8c29499332b7977154278245de518c28e93f0f3c12e9f67217e8339a31414ab770e9feaaafa692eb7c793af25a5ee610f6692f322b20113bf886353826f4935675d5fdbd9abb881aa6e73e22c23e9aeaa312ea1e6ffd6b9db5c171c15ac6db0a54d203215d21f9c84ac0298924a79a59cd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem rankFactor_ok : rankFactor = Nat.factorial 432 := by decide +kernel

private def smallPrimeFlag (n : ℕ) : Bool :=
  if n ≤ 230 then decide n.Prime else if n ≤ 53360 then n.gcd (Nat.factorial 230) == 1 else if n ≤ 187392 then n.gcd rankFactor == 1 else decide n.Prime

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
  · by_cases upper : n ≤ 187392
    · simp only [smallPrimeFlag, if_neg little, if_neg range, if_pos upper, rankFactor_ok, beq_iff_eq]
      constructor
      · intro cop
        by_contra composite
        have hp := Nat.minFac_prime (by omega : n ≠ 1)
        have square := Nat.minFac_sq_le_self (by omega : 0 < n) composite
        have lim : n.minFac ≤ 432 := (Nat.le_sqrt'.mpr (square.trans upper)).trans (by decide +kernel : Nat.sqrt 187392 ≤ 432)
        have one := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos lim)
        rw [cop] at one
        exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 1) one)) hp.one_lt
      · intro hp
        exact hp.coprime_iff_not_dvd.mpr (fun dvd => (by omega : ¬ n ≤ 432) (hp.dvd_factorial.mp dvd))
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

private def sectionOK : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, previous, last => previous == last
  | base :: rows, start, previous, last =>
    (base == previous) && sectionOK rows (start+64) (base+localRank start 64) last

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem section_append (xs ys : List ℕ) (start previous middle last : ℕ)
    (front : sectionOK xs start previous middle = true)
    (back : sectionOK ys (start+xs.length*64) middle last = true) :
    sectionOK (xs ++ ys) start previous last = true := by
  induction xs generalizing start previous with
  | nil =>
    have e : previous = middle := beq_iff_eq.mp front
    simpa [e] using back
  | cons a xs ih =>
    simp only [sectionOK, Bool.and_eq_true] at front
    simp only [List.cons_append, sectionOK, Bool.and_eq_true]
    exact ⟨front.1,ih (start+64) (a+localRank start 64) front.2 (by
      simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using back)⟩

private def readRank (rows : List ℕ) (start i j : ℕ) : ℕ :=
  (rows[i]?).getD 0 + localRank (start+i*64) j

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem readRank_sound (rows : List ℕ) (start last i j : ℕ)
    (ok : sectionOK rows start (Nat.count Nat.Prime start) last = true) (within : i < rows.length) :
    readRank rows start i j = Nat.count Nat.Prime (start+i*64+j) := by
  induction rows generalizing start i with
  | nil => simp at within
  | cons base rows ih =>
    simp only [sectionOK, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨beg,rest⟩ := ok
    subst base
    rw [← localRank_sound] at rest
    cases i with
    | zero =>
      simpa [readRank] using (localRank_sound start j).symm
    | succ i =>
      have bound : i < rows.length := by simpa using within
      have step := ih (start+64) i rest bound
      simpa [readRank, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using step

private def block0 : List ℕ := [0,18,31,43,54,66,76,86,97,105,115,126,135,145,154,162]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct0 : sectionOK block0 0 0 172 = true := by decide +kernel
private def block1 : List ℕ := [172,181,190,198,207,217,222,233,242,251,261,269,278,283,293,299]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct1 : sectionOK block1 1024 172 309 = true := by decide +kernel
private def block2 : List ℕ := [309,318,326,333,342,350,360,367,375,381,390,401,409,417,424,431]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct2 : sectionOK block2 2048 309 439 = true := by decide +kernel
private def block3 : List ℕ := [439,445,452,461,468,478,482,491,502,510,518,525,532,539,549,557]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct3 : sectionOK block3 3072 439 564 = true := by decide +kernel
private def block4 : List ℕ := [564,573,578,588,594,600,607,615,623,631,639,646,651,657,667,676]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct4 : sectionOK block4 4096 564 685 = true := by decide +kernel
private def block5 : List ℕ := [685,690,697,704,708,718,727,734,739,750,757,764,775,780,785,793]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct5 : sectionOK block5 5120 685 801 = true := by decide +kernel
private def block6 : List ℕ := [801,807,816,824,834,838,843,852,857,867,873,881,889,896,905,910]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct6 : sectionOK block6 6144 801 916 = true := by decide +kernel
private def block7 : List ℕ := [916,924,929,937,941,948,958,967,973,982,987,993,1002,1007,1013,1022]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct7 : sectionOK block7 7168 916 1028 = true := by decide +kernel
private def block8 : List ℕ := [1028,1035,1044,1049,1057,1060,1068,1075,1084,1093,1100,1108,1113,1121,1127,1134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct8 : sectionOK block8 8192 1028 1142 = true := by decide +kernel
private def block9 : List ℕ := [1142,1148,1157,1163,1173,1180,1184,1193,1199,1208,1215,1222,1229,1233,1242,1249]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct9 : sectionOK block9 9216 1142 1254 = true := by decide +kernel
private def block10 : List ℕ := [1254,1264,1271,1276,1283,1289,1295,1303,1310,1315,1322,1329,1336,1342,1349,1356]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct10 : sectionOK block10 10240 1254 1362 = true := by decide +kernel
private def block11 : List ℕ := [1362,1369,1374,1381,1389,1393,1399,1405,1409,1421,1426,1434,1440,1446,1455,1460]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct11 : sectionOK block11 11264 1362 1469 = true := by decide +kernel
private def block12 : List ℕ := [1469,1475,1482,1489,1498,1505,1514,1519,1526,1532,1540,1547,1555,1560,1569,1574]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct12 : sectionOK block12 12288 1469 1580 = true := by decide +kernel
private def block13 : List ℕ := [1580,1586,1592,1600,1605,1611,1619,1628,1633,1641,1648,1654,1659,1664,1671,1675]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct13 : sectionOK block13 13312 1580 1681 = true := by decide +kernel
private def block14 : List ℕ := [1681,1686,1696,1700,1709,1716,1722,1733,1739,1746,1753,1757,1764,1771,1777,1786]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct14 : sectionOK block14 14336 1681 1794 = true := by decide +kernel
private def block15 : List ℕ := [1794,1801,1808,1814,1820,1830,1836,1844,1848,1857,1862,1868,1877,1882,1889,1893]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct15 : sectionOK block15 15360 1794 1900 = true := by decide +kernel
private def block16 : List ℕ := [1900,1906,1912,1919,1924,1933,1938,1943,1948,1955,1962,1969,1975,1983,1986,1994]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct16 : sectionOK block16 16384 1900 2002 = true := by decide +kernel
private def block17 : List ℕ := [2002,2009,2016,2024,2029,2034,2042,2047,2053,2062,2068,2074,2082,2090,2097,2104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct17 : sectionOK block17 17408 2002 2110 = true := by decide +kernel
private def block18 : List ℕ := [2110,2118,2125,2129,2133,2140,2146,2149,2154,2159,2165,2170,2176,2184,2190,2196]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct18 : sectionOK block18 18432 2110 2205 = true := by decide +kernel
private def block19 : List ℕ := [2205,2214,2222,2225,2231,2238,2243,2250,2257,2266,2271,2280,2286,2292,2298,2307]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct19 : sectionOK block19 19456 2205 2312 = true := by decide +kernel
private def block20 : List ℕ := [2312,2318,2323,2328,2334,2342,2346,2353,2360,2367,2373,2381,2388,2391,2397,2406]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct20 : sectionOK block20 20480 2312 2413 = true := by decide +kernel
private def block21 : List ℕ := [2413,2420,2429,2434,2441,2448,2455,2460,2466,2475,2482,2489,2493,2500,2507,2512]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct21 : sectionOK block21 21504 2413 2517 = true := by decide +kernel
private def block22 : List ℕ := [2517,2524,2531,2538,2546,2550,2557,2563,2571,2580,2585,2592,2597,2604,2608,2612]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct22 : sectionOK block22 22528 2517 2618 = true := by decide +kernel
private def block23 : List ℕ := [2618,2627,2635,2640,2647,2654,2663,2668,2676,2686,2692,2699,2701,2707,2714,2719]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct23 : sectionOK block23 23552 2618 2725 = true := by decide +kernel
private def block24 : List ℕ := [2725,2729,2735,2740,2745,2751,2757,2763,2769,2775,2781,2788,2795,2800,2810,2811]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct24 : sectionOK block24 24576 2725 2818 = true := by decide +kernel
private def block25 : List ℕ := [2818,2826,2832,2838,2845,2851,2858,2865,2870,2876,2883,2890,2896,2904,2909,2914]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct25 : sectionOK block25 25600 2818 2918 = true := by decide +kernel
private def block26 : List ℕ := [2918,2926,2936,2941,2948,2954,2961,2968,2975,2979,2984,2989,2993,3000,3005,3012]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct26 : sectionOK block26 26624 2918 3016 = true := by decide +kernel
private def block27 : List ℕ := [3016,3022,3031,3040,3045,3053,3059,3064,3070,3076,3080,3087,3092,3098,3104,3114]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct27 : sectionOK block27 27648 3016 3124 = true := by decide +kernel
private def block28 : List ℕ := [3124,3130,3136,3142,3149,3153,3159,3163,3172,3179,3185,3190,3199,3204,3208,3215]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct28 : sectionOK block28 28672 3124 3221 = true := by decide +kernel
private def block29 : List ℕ := [3221,3226,3230,3238,3242,3247,3251,3261,3267,3274,3279,3284,3288,3295,3301,3306]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct29 : sectionOK block29 29696 3221 3314 = true := by decide +kernel
private def block30 : List ℕ := [3314,3319,3325,3333,3338,3344,3350,3357,3365,3373,3380,3385,3388,3396,3401,3407]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct30 : sectionOK block30 30720 3314 3414 = true := by decide +kernel
private def block31 : List ℕ := [3414,3419,3423,3427,3432,3440,3447,3454,3459,3465,3476,3483,3489,3496,3503,3507]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct31 : sectionOK block31 31744 3414 3512 = true := by decide +kernel
private def block32 : List ℕ := [3512,3520,3525,3532,3540,3547,3553,3560,3562,3570,3577,3583,3590,3598,3607,3611]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct32 : sectionOK block32 32768 3512 3619 = true := by decide +kernel
private def block33 : List ℕ := [3619,3625,3631,3637,3642,3644,3652,3657,3666,3673,3678,3684,3692,3698,3705,3711]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct33 : sectionOK block33 33792 3619 3716 = true := by decide +kernel
private def block34 : List ℕ := [3716,3723,3728,3732,3738,3746,3751,3756,3764,3768,3776,3780,3788,3793,3795,3801]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct34 : sectionOK block34 34816 3716 3808 = true := by decide +kernel
private def block35 : List ℕ := [3808,3814,3819,3828,3833,3839,3844,3850,3857,3861,3868,3874,3882,3887,3894,3903]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct35 : sectionOK block35 35840 3808 3908 = true := by decide +kernel
private def block36 : List ℕ := [3908,3916,3922,3929,3934,3939,3945,3950,3958,3962,3969,3978,3985,3992,3995,4000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct36 : sectionOK block36 36864 3908 4006 = true := by decide +kernel
private def block37 : List ℕ := [4006,4010,4018,4022,4025,4033,4038,4048,4052,4058,4059,4064,4072,4080,4087,4092]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct37 : sectionOK block37 37888 4006 4098 = true := by decide +kernel
private def block38 : List ℕ := [4098,4105,4109,4116,4124,4131,4136,4143,4150,4154,4161,4165,4172,4177,4183,4192]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct38 : sectionOK block38 38912 4098 4197 = true := by decide +kernel
private def block39 : List ℕ := [4197,4203,4209,4215,4222,4228,4231,4235,4240,4247,4252,4260,4263,4268,4275,4282]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct39 : sectionOK block39 39936 4197 4288 = true := by decide +kernel
private def block40 : List ℕ := [4288,4294,4300,4306,4314,4322,4326,4332,4337,4343,4349,4359,4363,4369,4375,4382]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct40 : sectionOK block40 40960 4288 4391 = true := by decide +kernel
private def block41 : List ℕ := [4391,4397,4403,4407,4417,4422,4428,4435,4446,4450,4455,4461,4471,4476,4483,4489]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct41 : sectionOK block41 41984 4391 4495 = true := by decide +kernel
private def block42 : List ℕ := [4495,4502,4506,4510,4515,4521,4523,4530,4535,4540,4547,4553,4557,4564,4568,4574]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct42 : sectionOK block42 43008 4495 4583 = true := by decide +kernel
private def block43 : List ℕ := [4583,4589,4596,4603,4611,4613,4618,4621,4631,4635,4643,4649,4656,4661,4668,4675]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct43 : sectionOK block43 44032 4583 4678 = true := by decide +kernel
private def block44 : List ℕ := [4678,4682,4690,4694,4700,4707,4714,4718,4723,4729,4735,4740,4746,4753,4756,4761]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct44 : sectionOK block44 45056 4678 4767 = true := by decide +kernel
private def block45 : List ℕ := [4767,4773,4780,4785,4791,4796,4802,4809,4815,4821,4827,4834,4840,4846,4849,4852]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct45 : sectionOK block45 46080 4767 4858 = true := by decide +kernel
private def block46 : List ℕ := [4858,4867,4870,4876,4883,4890,4893,4902,4908,4914,4923,4928,4934,4939,4946,4950]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct46 : sectionOK block46 47104 4858 4956 = true := by decide +kernel
private def block47 : List ℕ := [4956,4961,4966,4972,4977,4982,4990,4997,5002,5008,5014,5022,5029,5032,5038,5045]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct47 : sectionOK block47 48128 4956 5051 = true := by decide +kernel
private def block48 : List ℕ := [5051,5060,5065,5070,5075,5083,5089,5094,5100,5106,5113,5120,5124,5130,5137,5145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct48 : sectionOK block48 49152 5051 5152 = true := by decide +kernel
private def block49 : List ℕ := [5152,5157,5162,5169,5175,5178,5186,5191,5196,5199,5204,5211,5216,5223,5229,5232]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct49 : sectionOK block49 50176 5152 5239 = true := by decide +kernel
private def block50 : List ℕ := [5239,5246,5249,5256,5265,5273,5279,5286,5291,5297,5304,5310,5315,5322,5327,5332]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct50 : sectionOK block50 51200 5239 5339 = true := by decide +kernel
private def block51 : List ℕ := [5339,5344,5349,5355,5358,5365,5371,5376,5384,5388,5394,5400,5407,5412,5420,5426]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem correct51 : sectionOK block51 52224 5339 5432 = true := by decide +kernel
private def suffix52 : List ℕ := []
private theorem suffixValid52 : sectionOK suffix52 53248 5432 5432 = true := rfl
private def suffix51 := block51 ++ suffix52
private theorem suffixValid51 : sectionOK suffix51 52224 5339 5432 = true :=
  section_append block51 suffix52 _ _ _ _ correct51 suffixValid52
private def suffix50 := block50 ++ suffix51
private theorem suffixValid50 : sectionOK suffix50 51200 5239 5432 = true :=
  section_append block50 suffix51 _ _ _ _ correct50 suffixValid51
private def suffix49 := block49 ++ suffix50
private theorem suffixValid49 : sectionOK suffix49 50176 5152 5432 = true :=
  section_append block49 suffix50 _ _ _ _ correct49 suffixValid50
private def suffix48 := block48 ++ suffix49
private theorem suffixValid48 : sectionOK suffix48 49152 5051 5432 = true :=
  section_append block48 suffix49 _ _ _ _ correct48 suffixValid49
private def suffix47 := block47 ++ suffix48
private theorem suffixValid47 : sectionOK suffix47 48128 4956 5432 = true :=
  section_append block47 suffix48 _ _ _ _ correct47 suffixValid48
private def suffix46 := block46 ++ suffix47
private theorem suffixValid46 : sectionOK suffix46 47104 4858 5432 = true :=
  section_append block46 suffix47 _ _ _ _ correct46 suffixValid47
private def suffix45 := block45 ++ suffix46
private theorem suffixValid45 : sectionOK suffix45 46080 4767 5432 = true :=
  section_append block45 suffix46 _ _ _ _ correct45 suffixValid46
private def suffix44 := block44 ++ suffix45
private theorem suffixValid44 : sectionOK suffix44 45056 4678 5432 = true :=
  section_append block44 suffix45 _ _ _ _ correct44 suffixValid45
private def suffix43 := block43 ++ suffix44
private theorem suffixValid43 : sectionOK suffix43 44032 4583 5432 = true :=
  section_append block43 suffix44 _ _ _ _ correct43 suffixValid44
private def suffix42 := block42 ++ suffix43
private theorem suffixValid42 : sectionOK suffix42 43008 4495 5432 = true :=
  section_append block42 suffix43 _ _ _ _ correct42 suffixValid43
private def suffix41 := block41 ++ suffix42
private theorem suffixValid41 : sectionOK suffix41 41984 4391 5432 = true :=
  section_append block41 suffix42 _ _ _ _ correct41 suffixValid42
private def suffix40 := block40 ++ suffix41
private theorem suffixValid40 : sectionOK suffix40 40960 4288 5432 = true :=
  section_append block40 suffix41 _ _ _ _ correct40 suffixValid41
private def suffix39 := block39 ++ suffix40
private theorem suffixValid39 : sectionOK suffix39 39936 4197 5432 = true :=
  section_append block39 suffix40 _ _ _ _ correct39 suffixValid40
private def suffix38 := block38 ++ suffix39
private theorem suffixValid38 : sectionOK suffix38 38912 4098 5432 = true :=
  section_append block38 suffix39 _ _ _ _ correct38 suffixValid39
private def suffix37 := block37 ++ suffix38
private theorem suffixValid37 : sectionOK suffix37 37888 4006 5432 = true :=
  section_append block37 suffix38 _ _ _ _ correct37 suffixValid38
private def suffix36 := block36 ++ suffix37
private theorem suffixValid36 : sectionOK suffix36 36864 3908 5432 = true :=
  section_append block36 suffix37 _ _ _ _ correct36 suffixValid37
private def suffix35 := block35 ++ suffix36
private theorem suffixValid35 : sectionOK suffix35 35840 3808 5432 = true :=
  section_append block35 suffix36 _ _ _ _ correct35 suffixValid36
private def suffix34 := block34 ++ suffix35
private theorem suffixValid34 : sectionOK suffix34 34816 3716 5432 = true :=
  section_append block34 suffix35 _ _ _ _ correct34 suffixValid35
private def suffix33 := block33 ++ suffix34
private theorem suffixValid33 : sectionOK suffix33 33792 3619 5432 = true :=
  section_append block33 suffix34 _ _ _ _ correct33 suffixValid34
private def suffix32 := block32 ++ suffix33
private theorem suffixValid32 : sectionOK suffix32 32768 3512 5432 = true :=
  section_append block32 suffix33 _ _ _ _ correct32 suffixValid33
private def suffix31 := block31 ++ suffix32
private theorem suffixValid31 : sectionOK suffix31 31744 3414 5432 = true :=
  section_append block31 suffix32 _ _ _ _ correct31 suffixValid32
private def suffix30 := block30 ++ suffix31
private theorem suffixValid30 : sectionOK suffix30 30720 3314 5432 = true :=
  section_append block30 suffix31 _ _ _ _ correct30 suffixValid31
private def suffix29 := block29 ++ suffix30
private theorem suffixValid29 : sectionOK suffix29 29696 3221 5432 = true :=
  section_append block29 suffix30 _ _ _ _ correct29 suffixValid30
private def suffix28 := block28 ++ suffix29
private theorem suffixValid28 : sectionOK suffix28 28672 3124 5432 = true :=
  section_append block28 suffix29 _ _ _ _ correct28 suffixValid29
private def suffix27 := block27 ++ suffix28
private theorem suffixValid27 : sectionOK suffix27 27648 3016 5432 = true :=
  section_append block27 suffix28 _ _ _ _ correct27 suffixValid28
private def suffix26 := block26 ++ suffix27
private theorem suffixValid26 : sectionOK suffix26 26624 2918 5432 = true :=
  section_append block26 suffix27 _ _ _ _ correct26 suffixValid27
private def suffix25 := block25 ++ suffix26
private theorem suffixValid25 : sectionOK suffix25 25600 2818 5432 = true :=
  section_append block25 suffix26 _ _ _ _ correct25 suffixValid26
private def suffix24 := block24 ++ suffix25
private theorem suffixValid24 : sectionOK suffix24 24576 2725 5432 = true :=
  section_append block24 suffix25 _ _ _ _ correct24 suffixValid25
private def suffix23 := block23 ++ suffix24
private theorem suffixValid23 : sectionOK suffix23 23552 2618 5432 = true :=
  section_append block23 suffix24 _ _ _ _ correct23 suffixValid24
private def suffix22 := block22 ++ suffix23
private theorem suffixValid22 : sectionOK suffix22 22528 2517 5432 = true :=
  section_append block22 suffix23 _ _ _ _ correct22 suffixValid23
private def suffix21 := block21 ++ suffix22
private theorem suffixValid21 : sectionOK suffix21 21504 2413 5432 = true :=
  section_append block21 suffix22 _ _ _ _ correct21 suffixValid22
private def suffix20 := block20 ++ suffix21
private theorem suffixValid20 : sectionOK suffix20 20480 2312 5432 = true :=
  section_append block20 suffix21 _ _ _ _ correct20 suffixValid21
private def suffix19 := block19 ++ suffix20
private theorem suffixValid19 : sectionOK suffix19 19456 2205 5432 = true :=
  section_append block19 suffix20 _ _ _ _ correct19 suffixValid20
private def suffix18 := block18 ++ suffix19
private theorem suffixValid18 : sectionOK suffix18 18432 2110 5432 = true :=
  section_append block18 suffix19 _ _ _ _ correct18 suffixValid19
private def suffix17 := block17 ++ suffix18
private theorem suffixValid17 : sectionOK suffix17 17408 2002 5432 = true :=
  section_append block17 suffix18 _ _ _ _ correct17 suffixValid18
private def suffix16 := block16 ++ suffix17
private theorem suffixValid16 : sectionOK suffix16 16384 1900 5432 = true :=
  section_append block16 suffix17 _ _ _ _ correct16 suffixValid17
private def suffix15 := block15 ++ suffix16
private theorem suffixValid15 : sectionOK suffix15 15360 1794 5432 = true :=
  section_append block15 suffix16 _ _ _ _ correct15 suffixValid16
private def suffix14 := block14 ++ suffix15
private theorem suffixValid14 : sectionOK suffix14 14336 1681 5432 = true :=
  section_append block14 suffix15 _ _ _ _ correct14 suffixValid15
private def suffix13 := block13 ++ suffix14
private theorem suffixValid13 : sectionOK suffix13 13312 1580 5432 = true :=
  section_append block13 suffix14 _ _ _ _ correct13 suffixValid14
private def suffix12 := block12 ++ suffix13
private theorem suffixValid12 : sectionOK suffix12 12288 1469 5432 = true :=
  section_append block12 suffix13 _ _ _ _ correct12 suffixValid13
private def suffix11 := block11 ++ suffix12
private theorem suffixValid11 : sectionOK suffix11 11264 1362 5432 = true :=
  section_append block11 suffix12 _ _ _ _ correct11 suffixValid12
private def suffix10 := block10 ++ suffix11
private theorem suffixValid10 : sectionOK suffix10 10240 1254 5432 = true :=
  section_append block10 suffix11 _ _ _ _ correct10 suffixValid11
private def suffix9 := block9 ++ suffix10
private theorem suffixValid9 : sectionOK suffix9 9216 1142 5432 = true :=
  section_append block9 suffix10 _ _ _ _ correct9 suffixValid10
private def suffix8 := block8 ++ suffix9
private theorem suffixValid8 : sectionOK suffix8 8192 1028 5432 = true :=
  section_append block8 suffix9 _ _ _ _ correct8 suffixValid9
private def suffix7 := block7 ++ suffix8
private theorem suffixValid7 : sectionOK suffix7 7168 916 5432 = true :=
  section_append block7 suffix8 _ _ _ _ correct7 suffixValid8
private def suffix6 := block6 ++ suffix7
private theorem suffixValid6 : sectionOK suffix6 6144 801 5432 = true :=
  section_append block6 suffix7 _ _ _ _ correct6 suffixValid7
private def suffix5 := block5 ++ suffix6
private theorem suffixValid5 : sectionOK suffix5 5120 685 5432 = true :=
  section_append block5 suffix6 _ _ _ _ correct5 suffixValid6
private def suffix4 := block4 ++ suffix5
private theorem suffixValid4 : sectionOK suffix4 4096 564 5432 = true :=
  section_append block4 suffix5 _ _ _ _ correct4 suffixValid5
private def suffix3 := block3 ++ suffix4
private theorem suffixValid3 : sectionOK suffix3 3072 439 5432 = true :=
  section_append block3 suffix4 _ _ _ _ correct3 suffixValid4
private def suffix2 := block2 ++ suffix3
private theorem suffixValid2 : sectionOK suffix2 2048 309 5432 = true :=
  section_append block2 suffix3 _ _ _ _ correct2 suffixValid3
private def suffix1 := block1 ++ suffix2
private theorem suffixValid1 : sectionOK suffix1 1024 172 5432 = true :=
  section_append block1 suffix2 _ _ _ _ correct1 suffixValid2
private def suffix0 := block0 ++ suffix1
private theorem suffixValid0 : sectionOK suffix0 0 0 5432 = true :=
  section_append block0 suffix1 _ _ _ _ correct0 suffixValid1
private def tabRank (z : ℕ) := readRank suffix0 0 (z/64) (z%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tabRank_sound {z : ℕ} (lim : z < 53248) : tabRank z = Nat.count Nat.Prime z := by
  have lengthEq : suffix0.length = 832 := by decide +kernel
  have small : z / 64 < suffix0.length := by rw [lengthEq]; omega
  have law := readRank_sound suffix0 0 5432 (z/64) (z%64) suffixValid0 small
  have index : 0+(z/64)*64+z%64 = z := by omega
  simpa only [tabRank,index] using law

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
private def upperBlock0 : List ℕ := [5432,5438,5442,5449,5453,5457,5466,5472,5477,5483,5489,5497,5503,5506,5512,5517]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect0 : sectionOK upperBlock0 53248 5432 5520 = true := by decide +kernel
private def upperBlock1 : List ℕ := [5520,5527,5532,5541,5548,5556,5562,5567,5573,5577,5582,5588,5593,5600,5605,5612]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect1 : sectionOK upperBlock1 54272 5520 5616 = true := by decide +kernel
private def upperBlock2 : List ℕ := [5616,5623,5627,5632,5637,5641,5650,5657,5662,5671,5679,5683,5688,5695,5700,5706]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect2 : sectionOK upperBlock2 55296 5616 5711 = true := by decide +kernel
private def upperBlock3 : List ℕ := [5711,5716,5722,5731,5737,5743,5749,5755,5763,5768,5777,5782,5788,5796,5802,5809]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect3 : sectionOK upperBlock3 56320 5711 5814 = true := by decide +kernel
private def upperBlock4 : List ℕ := [5814,5821,5825,5830,5835,5840,5848,5855,5862,5867,5872,5877,5885,5891,5900,5902]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect4 : sectionOK upperBlock4 57344 5814 5908 = true := by decide +kernel
private def upperBlock5 : List ℕ := [5908,5916,5922,5926,5932,5937,5943,5948,5949,5958,5963,5972,5979,5985,5993,5995]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect5 : sectionOK upperBlock5 58368 5908 6003 = true := by decide +kernel
private def upperBlock6 : List ℕ := [6003,6012,6018,6023,6028,6036,6042,6047,6050,6054,6060,6066,6073,6079,6083,6089]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect6 : sectionOK upperBlock6 59392 6003 6094 = true := by decide +kernel
private def upperBlock7 : List ℕ := [6094,6098,6104,6107,6116,6122,6129,6132,6141,6145,6151,6154,6160,6163,6168,6174]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect7 : sectionOK upperBlock7 60416 6094 6179 = true := by decide +kernel
private def upperBlock8 : List ℕ := [6179,6186,6194,6200,6208,6214,6217,6222,6226,6234,6240,6248,6253,6256,6263,6266]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect8 : sectionOK upperBlock8 61440 6179 6270 = true := by decide +kernel
private def upperBlock9 : List ℕ := [6270,6277,6283,6290,6294,6300,6304,6310,6316,6322,6328,6332,6336,6340,6348,6357]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect9 : sectionOK upperBlock9 62464 6270 6363 = true := by decide +kernel
private def upperBlock10 : List ℕ := [6363,6369,6377,6384,6393,6399,6406,6410,6413,6419,6424,6430,6434,6440,6444,6448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect10 : sectionOK upperBlock10 63488 6363 6453 = true := by decide +kernel
private def upperBlock11 : List ℕ := [6453,6456,6465,6470,6474,6479,6485,6491,6495,6501,6510,6517,6521,6526,6532,6538]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect11 : sectionOK upperBlock11 64512 6453 6542 = true := by decide +kernel
private def upperBlock12 : List ℕ := [6542,6552,6559,6567,6572,6579,6582,6590,6595,6602,6606,6610,6613,6618,6624,6629]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect12 : sectionOK upperBlock12 65536 6542 6636 = true := by decide +kernel
private def upperBlock13 : List ℕ := [6636,6642,6646,6654,6658,6664,6670,6676,6682,6687,6695,6702,6706,6711,6720,6726]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect13 : sectionOK upperBlock13 66560 6636 6734 = true := by decide +kernel
private def upperBlock14 : List ℕ := [6734,6739,6743,6750,6757,6763,6771,6775,6780,6785,6791,6796,6799,6802,6808,6817]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect14 : sectionOK upperBlock14 67584 6734 6820 = true := by decide +kernel
private def upperBlock15 : List ℕ := [6820,6825,6831,6838,6842,6851,6853,6859,6864,6869,6877,6880,6885,6893,6902,6904]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect15 : sectionOK upperBlock15 68608 6820 6906 = true := by decide +kernel
private def upperBlock16 : List ℕ := [6906,6910,6914,6920,6927,6932,6938,6944,6951,6959,6965,6971,6976,6982,6987,6994]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect16 : sectionOK upperBlock16 69632 6906 6999 = true := by decide +kernel
private def upperBlock17 : List ℕ := [6999,7005,7009,7013,7020,7028,7036,7040,7047,7050,7058,7067,7074,7082,7087,7091]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect17 : sectionOK upperBlock17 70656 6999 7095 = true := by decide +kernel
private def upperBlock18 : List ℕ := [7095,7102,7106,7113,7120,7128,7133,7140,7145,7152,7158,7164,7166,7173,7177,7181]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect18 : sectionOK upperBlock18 71680 7095 7190 = true := by decide +kernel
private def upperBlock19 : List ℕ := [7190,7197,7200,7206,7215,7221,7227,7232,7234,7238,7243,7249,7255,7260,7267,7273]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect19 : sectionOK upperBlock19 72704 7190 7281 = true := by decide +kernel
private def upperBlock20 : List ℕ := [7281,7285,7289,7295,7300,7305,7311,7317,7325,7330,7336,7342,7347,7353,7361,7363]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect20 : sectionOK upperBlock20 73728 7281 7371 = true := by decide +kernel
private def upperBlock21 : List ℕ := [7371,7376,7384,7392,7393,7399,7403,7409,7416,7421,7429,7434,7437,7447,7452,7460]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect21 : sectionOK upperBlock21 74752 7371 7465 = true := by decide +kernel
private def upperBlock22 : List ℕ := [7465,7471,7474,7479,7487,7491,7498,7501,7508,7512,7517,7522,7531,7536,7540,7545]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect22 : sectionOK upperBlock22 75776 7465 7550 = true := by decide +kernel
private def upperBlock23 : List ℕ := [7550,7556,7562,7567,7573,7577,7582,7588,7595,7602,7607,7613,7622,7629,7635,7643]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect23 : sectionOK upperBlock23 76800 7550 7649 = true := by decide +kernel
private def upperBlock24 : List ℕ := [7649,7653,7658,7663,7669,7673,7681,7685,7691,7694,7698,7705,7712,7718,7722,7726]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect24 : sectionOK upperBlock24 77824 7649 7733 = true := by decide +kernel
private def upperBlock25 : List ℕ := [7733,7740,7743,7748,7752,7759,7765,7770,7777,7784,7788,7792,7799,7805,7810,7814]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect25 : sectionOK upperBlock25 78848 7733 7824 = true := by decide +kernel
private def upperBlock26 : List ℕ := [7824,7829,7837,7840,7844,7852,7859,7865,7870,7874,7879,7884,7890,7899,7904,7912]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect26 : sectionOK upperBlock26 79872 7824 7915 = true := by decide +kernel
private def upperBlock27 : List ℕ := [7915,7923,7930,7938,7942,7949,7952,7959,7965,7970,7974,7980,7986,7994,7999,8004]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect27 : sectionOK upperBlock27 80896 7915 8009 = true := by decide +kernel
private def upperBlock28 : List ℕ := [8009,8017,8025,8028,8034,8043,8048,8053,8057,8064,8070,8078,8081,8086,8095,8097]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect28 : sectionOK upperBlock28 81920 8009 8103 = true := by decide +kernel
private def upperBlock29 : List ℕ := [8103,8107,8113,8118,8120,8129,8134,8139,8148,8152,8157,8164,8168,8173,8177,8183]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect29 : sectionOK upperBlock29 82944 8103 8187 = true := by decide +kernel
private def upperBlock30 : List ℕ := [8187,8192,8198,8203,8211,8215,8222,8227,8235,8242,8245,8250,8257,8262,8267,8271]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect30 : sectionOK upperBlock30 83968 8187 8277 = true := by decide +kernel
private def upperBlock31 : List ℕ := [8277,8282,8289,8293,8302,8305,8311,8316,8321,8326,8334,8340,8345,8349,8355,8360]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect31 : sectionOK upperBlock31 84992 8277 8363 = true := by decide +kernel
private def upperBlock32 : List ℕ := [8363,8368,8375,8381,8388,8394,8403,8408,8413,8420,8423,8428,8434,8437,8441,8448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect32 : sectionOK upperBlock32 86016 8363 8453 = true := by decide +kernel
private def upperBlock33 : List ℕ := [8453,8458,8464,8470,8476,8482,8486,8491,8499,8506,8514,8522,8527,8531,8537,8543]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect33 : sectionOK upperBlock33 87040 8453 8548 = true := by decide +kernel
private def upperBlock34 : List ℕ := [8548,8552,8555,8559,8563,8568,8572,8577,8580,8584,8591,8595,8605,8611,8616,8623]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect34 : sectionOK upperBlock34 88064 8548 8630 = true := by decide +kernel
private def upperBlock35 : List ℕ := [8630,8636,8641,8647,8651,8657,8663,8671,8677,8684,8688,8693,8700,8706,8712,8720]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect35 : sectionOK upperBlock35 89088 8630 8727 = true := by decide +kernel
private def upperBlock36 : List ℕ := [8727,8732,8740,8745,8748,8755,8760,8767,8771,8777,8782,8785,8791,8797,8802,8805]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect36 : sectionOK upperBlock36 90112 8727 8812 = true := by decide +kernel
private def upperBlock37 : List ℕ := [8812,8821,8826,8831,8837,8843,8849,8855,8859,8863,8867,8874,8877,8885,8889,8894]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect37 : sectionOK upperBlock37 91136 8812 8899 = true := by decide +kernel
private def upperBlock38 : List ℕ := [8899,8906,8912,8917,8928,8934,8937,8943,8951,8958,8965,8973,8978,8983,8987,8994]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect38 : sectionOK upperBlock38 92160 8899 9000 = true := by decide +kernel
private def upperBlock39 : List ℕ := [9000,9005,9013,9018,9023,9031,9037,9041,9043,9047,9052,9056,9065,9072,9077,9082]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect39 : sectionOK upperBlock39 93184 9000 9087 = true := by decide +kernel
private def upperBlock40 : List ℕ := [9087,9091,9098,9104,9111,9114,9123,9129,9132,9138,9146,9151,9155,9161,9168,9173]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect40 : sectionOK upperBlock40 94208 9087 9180 = true := by decide +kernel
private def upperBlock41 : List ℕ := [9180,9188,9192,9198,9206,9211,9216,9221,9228,9235,9239,9246,9252,9258,9260,9266]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect41 : sectionOK upperBlock41 95232 9180 9271 = true := by decide +kernel
private def upperBlock42 : List ℕ := [9271,9277,9283,9287,9295,9299,9303,9309,9315,9323,9327,9332,9340,9343,9347,9354]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect42 : sectionOK upperBlock42 96256 9271 9357 = true := by decide +kernel
private def upperBlock43 : List ℕ := [9357,9361,9368,9374,9378,9386,9391,9394,9399,9405,9411,9417,9423,9426,9429,9434]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect43 : sectionOK upperBlock43 97280 9357 9439 = true := by decide +kernel
private def upperBlock44 : List ℕ := [9439,9444,9452,9459,9463,9468,9473,9480,9485,9490,9499,9505,9510,9518,9524,9530]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect44 : sectionOK upperBlock44 98304 9439 9533 = true := by decide +kernel
private def upperBlock45 : List ℕ := [9533,9539,9544,9547,9556,9560,9566,9572,9580,9585,9589,9594,9598,9603,9609,9613]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect45 : sectionOK upperBlock45 99328 9533 9618 = true := by decide +kernel
private def upperBlock46 : List ℕ := [9618,9626,9630,9638,9642,9647,9652,9657,9663,9666,9672,9677,9685,9691,9696,9702]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect46 : sectionOK upperBlock46 100352 9618 9708 = true := by decide +kernel
private def upperBlock47 : List ℕ := [9708,9714,9721,9727,9733,9738,9745,9749,9756,9761,9768,9777,9782,9789,9796,9801]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperCorrect47 : sectionOK upperBlock47 101376 9708 9805 = true := by decide +kernel
private def upperSuffix47 := upperBlock47
private theorem upperValid47 : sectionOK upperSuffix47 101376 9708 9805 = true := upperCorrect47
private def upperSuffix46 := upperBlock46 ++ upperSuffix47
private theorem upperValid46 : sectionOK upperSuffix46 100352 9618 9805 = true :=
  section_append upperBlock46 upperSuffix47 _ _ _ _ upperCorrect46 upperValid47
private def upperSuffix45 := upperBlock45 ++ upperSuffix46
private theorem upperValid45 : sectionOK upperSuffix45 99328 9533 9805 = true :=
  section_append upperBlock45 upperSuffix46 _ _ _ _ upperCorrect45 upperValid46
private def upperSuffix44 := upperBlock44 ++ upperSuffix45
private theorem upperValid44 : sectionOK upperSuffix44 98304 9439 9805 = true :=
  section_append upperBlock44 upperSuffix45 _ _ _ _ upperCorrect44 upperValid45
private def upperSuffix43 := upperBlock43 ++ upperSuffix44
private theorem upperValid43 : sectionOK upperSuffix43 97280 9357 9805 = true :=
  section_append upperBlock43 upperSuffix44 _ _ _ _ upperCorrect43 upperValid44
private def upperSuffix42 := upperBlock42 ++ upperSuffix43
private theorem upperValid42 : sectionOK upperSuffix42 96256 9271 9805 = true :=
  section_append upperBlock42 upperSuffix43 _ _ _ _ upperCorrect42 upperValid43
private def upperSuffix41 := upperBlock41 ++ upperSuffix42
private theorem upperValid41 : sectionOK upperSuffix41 95232 9180 9805 = true :=
  section_append upperBlock41 upperSuffix42 _ _ _ _ upperCorrect41 upperValid42
private def upperSuffix40 := upperBlock40 ++ upperSuffix41
private theorem upperValid40 : sectionOK upperSuffix40 94208 9087 9805 = true :=
  section_append upperBlock40 upperSuffix41 _ _ _ _ upperCorrect40 upperValid41
private def upperSuffix39 := upperBlock39 ++ upperSuffix40
private theorem upperValid39 : sectionOK upperSuffix39 93184 9000 9805 = true :=
  section_append upperBlock39 upperSuffix40 _ _ _ _ upperCorrect39 upperValid40
private def upperSuffix38 := upperBlock38 ++ upperSuffix39
private theorem upperValid38 : sectionOK upperSuffix38 92160 8899 9805 = true :=
  section_append upperBlock38 upperSuffix39 _ _ _ _ upperCorrect38 upperValid39
private def upperSuffix37 := upperBlock37 ++ upperSuffix38
private theorem upperValid37 : sectionOK upperSuffix37 91136 8812 9805 = true :=
  section_append upperBlock37 upperSuffix38 _ _ _ _ upperCorrect37 upperValid38
private def upperSuffix36 := upperBlock36 ++ upperSuffix37
private theorem upperValid36 : sectionOK upperSuffix36 90112 8727 9805 = true :=
  section_append upperBlock36 upperSuffix37 _ _ _ _ upperCorrect36 upperValid37
private def upperSuffix35 := upperBlock35 ++ upperSuffix36
private theorem upperValid35 : sectionOK upperSuffix35 89088 8630 9805 = true :=
  section_append upperBlock35 upperSuffix36 _ _ _ _ upperCorrect35 upperValid36
private def upperSuffix34 := upperBlock34 ++ upperSuffix35
private theorem upperValid34 : sectionOK upperSuffix34 88064 8548 9805 = true :=
  section_append upperBlock34 upperSuffix35 _ _ _ _ upperCorrect34 upperValid35
private def upperSuffix33 := upperBlock33 ++ upperSuffix34
private theorem upperValid33 : sectionOK upperSuffix33 87040 8453 9805 = true :=
  section_append upperBlock33 upperSuffix34 _ _ _ _ upperCorrect33 upperValid34
private def upperSuffix32 := upperBlock32 ++ upperSuffix33
private theorem upperValid32 : sectionOK upperSuffix32 86016 8363 9805 = true :=
  section_append upperBlock32 upperSuffix33 _ _ _ _ upperCorrect32 upperValid33
private def upperSuffix31 := upperBlock31 ++ upperSuffix32
private theorem upperValid31 : sectionOK upperSuffix31 84992 8277 9805 = true :=
  section_append upperBlock31 upperSuffix32 _ _ _ _ upperCorrect31 upperValid32
private def upperSuffix30 := upperBlock30 ++ upperSuffix31
private theorem upperValid30 : sectionOK upperSuffix30 83968 8187 9805 = true :=
  section_append upperBlock30 upperSuffix31 _ _ _ _ upperCorrect30 upperValid31
private def upperSuffix29 := upperBlock29 ++ upperSuffix30
private theorem upperValid29 : sectionOK upperSuffix29 82944 8103 9805 = true :=
  section_append upperBlock29 upperSuffix30 _ _ _ _ upperCorrect29 upperValid30
private def upperSuffix28 := upperBlock28 ++ upperSuffix29
private theorem upperValid28 : sectionOK upperSuffix28 81920 8009 9805 = true :=
  section_append upperBlock28 upperSuffix29 _ _ _ _ upperCorrect28 upperValid29
private def upperSuffix27 := upperBlock27 ++ upperSuffix28
private theorem upperValid27 : sectionOK upperSuffix27 80896 7915 9805 = true :=
  section_append upperBlock27 upperSuffix28 _ _ _ _ upperCorrect27 upperValid28
private def upperSuffix26 := upperBlock26 ++ upperSuffix27
private theorem upperValid26 : sectionOK upperSuffix26 79872 7824 9805 = true :=
  section_append upperBlock26 upperSuffix27 _ _ _ _ upperCorrect26 upperValid27
private def upperSuffix25 := upperBlock25 ++ upperSuffix26
private theorem upperValid25 : sectionOK upperSuffix25 78848 7733 9805 = true :=
  section_append upperBlock25 upperSuffix26 _ _ _ _ upperCorrect25 upperValid26
private def upperSuffix24 := upperBlock24 ++ upperSuffix25
private theorem upperValid24 : sectionOK upperSuffix24 77824 7649 9805 = true :=
  section_append upperBlock24 upperSuffix25 _ _ _ _ upperCorrect24 upperValid25
private def upperSuffix23 := upperBlock23 ++ upperSuffix24
private theorem upperValid23 : sectionOK upperSuffix23 76800 7550 9805 = true :=
  section_append upperBlock23 upperSuffix24 _ _ _ _ upperCorrect23 upperValid24
private def upperSuffix22 := upperBlock22 ++ upperSuffix23
private theorem upperValid22 : sectionOK upperSuffix22 75776 7465 9805 = true :=
  section_append upperBlock22 upperSuffix23 _ _ _ _ upperCorrect22 upperValid23
private def upperSuffix21 := upperBlock21 ++ upperSuffix22
private theorem upperValid21 : sectionOK upperSuffix21 74752 7371 9805 = true :=
  section_append upperBlock21 upperSuffix22 _ _ _ _ upperCorrect21 upperValid22
private def upperSuffix20 := upperBlock20 ++ upperSuffix21
private theorem upperValid20 : sectionOK upperSuffix20 73728 7281 9805 = true :=
  section_append upperBlock20 upperSuffix21 _ _ _ _ upperCorrect20 upperValid21
private def upperSuffix19 := upperBlock19 ++ upperSuffix20
private theorem upperValid19 : sectionOK upperSuffix19 72704 7190 9805 = true :=
  section_append upperBlock19 upperSuffix20 _ _ _ _ upperCorrect19 upperValid20
private def upperSuffix18 := upperBlock18 ++ upperSuffix19
private theorem upperValid18 : sectionOK upperSuffix18 71680 7095 9805 = true :=
  section_append upperBlock18 upperSuffix19 _ _ _ _ upperCorrect18 upperValid19
private def upperSuffix17 := upperBlock17 ++ upperSuffix18
private theorem upperValid17 : sectionOK upperSuffix17 70656 6999 9805 = true :=
  section_append upperBlock17 upperSuffix18 _ _ _ _ upperCorrect17 upperValid18
private def upperSuffix16 := upperBlock16 ++ upperSuffix17
private theorem upperValid16 : sectionOK upperSuffix16 69632 6906 9805 = true :=
  section_append upperBlock16 upperSuffix17 _ _ _ _ upperCorrect16 upperValid17
private def upperSuffix15 := upperBlock15 ++ upperSuffix16
private theorem upperValid15 : sectionOK upperSuffix15 68608 6820 9805 = true :=
  section_append upperBlock15 upperSuffix16 _ _ _ _ upperCorrect15 upperValid16
private def upperSuffix14 := upperBlock14 ++ upperSuffix15
private theorem upperValid14 : sectionOK upperSuffix14 67584 6734 9805 = true :=
  section_append upperBlock14 upperSuffix15 _ _ _ _ upperCorrect14 upperValid15
private def upperSuffix13 := upperBlock13 ++ upperSuffix14
private theorem upperValid13 : sectionOK upperSuffix13 66560 6636 9805 = true :=
  section_append upperBlock13 upperSuffix14 _ _ _ _ upperCorrect13 upperValid14
private def upperSuffix12 := upperBlock12 ++ upperSuffix13
private theorem upperValid12 : sectionOK upperSuffix12 65536 6542 9805 = true :=
  section_append upperBlock12 upperSuffix13 _ _ _ _ upperCorrect12 upperValid13
private def upperSuffix11 := upperBlock11 ++ upperSuffix12
private theorem upperValid11 : sectionOK upperSuffix11 64512 6453 9805 = true :=
  section_append upperBlock11 upperSuffix12 _ _ _ _ upperCorrect11 upperValid12
private def upperSuffix10 := upperBlock10 ++ upperSuffix11
private theorem upperValid10 : sectionOK upperSuffix10 63488 6363 9805 = true :=
  section_append upperBlock10 upperSuffix11 _ _ _ _ upperCorrect10 upperValid11
private def upperSuffix9 := upperBlock9 ++ upperSuffix10
private theorem upperValid9 : sectionOK upperSuffix9 62464 6270 9805 = true :=
  section_append upperBlock9 upperSuffix10 _ _ _ _ upperCorrect9 upperValid10
private def upperSuffix8 := upperBlock8 ++ upperSuffix9
private theorem upperValid8 : sectionOK upperSuffix8 61440 6179 9805 = true :=
  section_append upperBlock8 upperSuffix9 _ _ _ _ upperCorrect8 upperValid9
private def upperSuffix7 := upperBlock7 ++ upperSuffix8
private theorem upperValid7 : sectionOK upperSuffix7 60416 6094 9805 = true :=
  section_append upperBlock7 upperSuffix8 _ _ _ _ upperCorrect7 upperValid8
private def upperSuffix6 := upperBlock6 ++ upperSuffix7
private theorem upperValid6 : sectionOK upperSuffix6 59392 6003 9805 = true :=
  section_append upperBlock6 upperSuffix7 _ _ _ _ upperCorrect6 upperValid7
private def upperSuffix5 := upperBlock5 ++ upperSuffix6
private theorem upperValid5 : sectionOK upperSuffix5 58368 5908 9805 = true :=
  section_append upperBlock5 upperSuffix6 _ _ _ _ upperCorrect5 upperValid6
private def upperSuffix4 := upperBlock4 ++ upperSuffix5
private theorem upperValid4 : sectionOK upperSuffix4 57344 5814 9805 = true :=
  section_append upperBlock4 upperSuffix5 _ _ _ _ upperCorrect4 upperValid5
private def upperSuffix3 := upperBlock3 ++ upperSuffix4
private theorem upperValid3 : sectionOK upperSuffix3 56320 5711 9805 = true :=
  section_append upperBlock3 upperSuffix4 _ _ _ _ upperCorrect3 upperValid4
private def upperSuffix2 := upperBlock2 ++ upperSuffix3
private theorem upperValid2 : sectionOK upperSuffix2 55296 5616 9805 = true :=
  section_append upperBlock2 upperSuffix3 _ _ _ _ upperCorrect2 upperValid3
private def upperSuffix1 := upperBlock1 ++ upperSuffix2
private theorem upperValid1 : sectionOK upperSuffix1 54272 5520 9805 = true :=
  section_append upperBlock1 upperSuffix2 _ _ _ _ upperCorrect1 upperValid2
private def upperSuffix0 := upperBlock0 ++ upperSuffix1
private theorem upperValid0 : sectionOK upperSuffix0 53248 5432 9805 = true :=
  section_append upperBlock0 upperSuffix1 _ _ _ _ upperCorrect0 upperValid1
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem boundaryRank : Nat.count Nat.Prime 53248 = 5432 := by
  have h := readRank_sound suffix0 0 5432 831 64 suffixValid0 (by decide +kernel)
  have v : readRank suffix0 0 831 64 = 5432 := by decide +kernel
  exact h.symm.trans v

private def wideRank (z : ℕ) : ℕ :=
  if z < 53248 then tabRank z else readRank upperSuffix0 53248 ((z-53248)/64) ((z-53248)%64)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem wideRank_sound {z : ℕ} (hz : z < 102400) : wideRank z = Nat.count Nat.Prime z := by
  by_cases low : z < 53248
  · simpa [wideRank, low] using (tabRank_sound low)
  · have lengthEq : upperSuffix0.length = 768 := by decide +kernel
    have good : (z-53248)/64 < upperSuffix0.length := by rw [lengthEq]; omega
    have ok : sectionOK upperSuffix0 53248 (Nat.count Nat.Prime 53248) 9805 = true := by
      rw [boundaryRank]
      exact upperValid0
    have h := readRank_sound upperSuffix0 53248 9805 ((z-53248)/64) ((z-53248)%64) ok good
    have e : 53248+((z-53248)/64)*64+(z-53248)%64 = z := by omega
    simpa only [wideRank, if_neg low, e] using h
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

private def divisorModulus : ℕ := 0x104af62d7ac94fff0d924b574c8b6db18a0ae1cd233b06714254c0b170b7e04f8d7a0e6de1dbd5a79ac35346cd9c012a88b04957359d7a177a09c5eafc8c721e280825811c537f0ed162e4d4515e99d19c3f4d1f0ec6eb18444360f07c006770ebda316d52da8aa75ca877b5d32c3eaf12f9963e181661b3d8cb155cf61c2d84e8db3716d9a06c0242d518e8a139a09d068b8aa87b35ccba51bd484353e6cfec90c4473c68ac9e00356984b73daeda6223e8a69f0e0ef572eff62874c6b2b8aa8308f6c313d6593dc76eab2a892feefdf9ffdc94e474a9886213cb4dccb46353527b04b210bb062ce7bbc40c830e0aaadf9ffac66cf65437d72a05bbec57eb3f3e38a4ddf727b10b489df9ef7e8792aebbf962794cc0420c221c8dabd04acfa618ea8a03ba8d6616d7de354e75657ff722d1b4c88dec922026ee948c5238456a79486acc92ff156b4e8bd175f47f7bc2b3e1de97841c749831a2553afe1ae17172a94418786d4ea7b0e777437fe33a14cd69b4dd1356da25b7d2094d222b8faea4303d4a0a2904cc82406a5408d6e1889b2ce7ea3fe9c3ebbb2f616966cb4fc65c49911d9b6a715e86c5684071664b652cab6239c43a1bfe0c6df149da40510ebde9e36d75a50c025e039c615a95cba5d3a33479dc3edeb746d2dff040c1ac5485ac7ef10427b13e1f43c1e33cf2e38372af039873120bf1ad94cfa70aa71a6f600453b08b0aa5190f70c6d0b92bde8423ce0fd81ef6cecdeb2f2e5e2042173ea2ccb51e803068bcb1acab3472fd95c0bf87b5fea2f7c828d0bab91caa48c7b56c03f1c34090f83de148aedb234a8da976681d988c3af596c31bd232ed372f2c547471b831d21e529d160647399d040560e1c8836a1f8dbe1976b784b44aa63bf36e9b35a82aa670bd902496dd71ad2b1ec56b17a9ad77c11d7cc1ea0b501ad49ea38e8e3ae30e6ee2d82c4dc3a9cb1da3c8c2c73d09f29ddedb9439c2f72855247bdc928193461e7c01b1a5b3d87eee018176fbb60ebc078a9b9e7e8693ffeb7a36bea6f6c81c14dc6eb78b291e71615b02b6769a1b2b40e1162fb31f8639d0122f65712c070546f6c7a7603853c1353e4869e572444f971ba562b9057ef194e782f9da3f7aa2f7e70c47342b04b85e7e40b96d61106a69807d941bcb4497344d6b8ed5be1a1833b32e9d0a25608c3c9a6e150f0f23849371ed55b9063e950ff2379491f900c412aef8ef2922aed0b4cf46cba607d735cf6e53f4180931ff2acd25f14d8640be89304507d6069218a6e4980c676e1e7b831b0e48ab5883ecde2bbdd154e229cd85f734c35fe331d6b17a873a9b54545e0f37a16240b8b3ecc3597c635b248647257a15e3cb3acadebd12421aa611dc53682b6f074f59a9928168aa29eedd9d4cd6d6e7922c55aa218a087ab13f94d3ebc52394ceb29e7ec17d89868c8ffc37782dac54e8f6b827382943fb008b8de56e3e74b0f464d4d1da57a618c7a466b8721500103b00660376aef1b8b0e998d98eb221282633c5d56b9fc815b0c8e08bc8bbabfcac6d5e0759f4bd6a19bdbf6c0bac63be75f58d6aab0b5b0caf04697a5cc2d30fc02b0904eac2a4bf03ef8e0cd9fea72b73c8f0c7786422e4ba92b1686d347619fa142e72aecf4810669525ad23aca569e7ad58d0d6dee34e5a6441858b86d0d0b138f2080962971b9dcb38580f6d410ab65dac7189bef41e299b0563b2fca6c374f4690f5cd5f05cf56ed48fe178321c067639759808887445b3ca74ab3cf611983f91f6f1ab15239e3f03fc6698b790a9da245d20e97f45aec270f71c1db9c7074f8ff99c4b8b84624f14f29d842045e8b563679f6aec6e4bf2af7110d07e4abcd4afcade6a7ab78dd0d5abaa7650a45675ac2ce7dbdc0fee1a082000007ee2a91a876dfaafed2bb44e8ba158c971dc62b174106b41250618f48900edddbfa780510212d087eae27c80aba5e1837adc54b2fae576a712a38e62e660b78746662a92272803bf626116b43f32b70dc47f670b1e3c4643b3e2561842399d65b463ba1d6f97c1bd65bae8c9862bf9c7aa5a5edab028c7b648d00c26f86caf4393f6703fa1eeae63d3b2766d49e31bb18a774d46008eeb64cfe477893f9c5849958be465d4f8f26efa797b26eba86514e811b4546ed990c4ed7d4a8c0ddc2631768482d10e3ddceba60c3ea5a8cad521e48fcb6b246c6456639465885bf3d6365346b899972e505278815732b28baa1a8efcefe06d03b5d59a2f9332eaa3649b16f0672db7425afa9a478e000

private theorem coverBlock0 : covered divisorModulus 2 96 = true := by decide +kernel
private theorem coverPrefix0 : covered divisorModulus 2 96 = true := coverBlock0
private theorem coverBlock1 : covered divisorModulus 98 96 = true := by decide +kernel
private theorem coverPrefix1 : covered divisorModulus 2 192 = true := by
  rw [show (192:ℕ) = 96+96 by decide, covered_add, coverPrefix0, coverBlock1]
  rfl
private theorem coverBlock2 : covered divisorModulus 194 96 = true := by decide +kernel
private theorem coverPrefix2 : covered divisorModulus 2 288 = true := by
  rw [show (288:ℕ) = 192+96 by decide, covered_add, coverPrefix1, coverBlock2]
  rfl
private theorem coverBlock3 : covered divisorModulus 290 96 = true := by decide +kernel
private theorem coverPrefix3 : covered divisorModulus 2 384 = true := by
  rw [show (384:ℕ) = 288+96 by decide, covered_add, coverPrefix2, coverBlock3]
  rfl
private theorem coverBlock4 : covered divisorModulus 386 96 = true := by decide +kernel
private theorem coverPrefix4 : covered divisorModulus 2 480 = true := by
  rw [show (480:ℕ) = 384+96 by decide, covered_add, coverPrefix3, coverBlock4]
  rfl
private theorem coverBlock5 : covered divisorModulus 482 96 = true := by decide +kernel
private theorem coverPrefix5 : covered divisorModulus 2 576 = true := by
  rw [show (576:ℕ) = 480+96 by decide, covered_add, coverPrefix4, coverBlock5]
  rfl
private theorem coverBlock6 : covered divisorModulus 578 96 = true := by decide +kernel
private theorem coverPrefix6 : covered divisorModulus 2 672 = true := by
  rw [show (672:ℕ) = 576+96 by decide, covered_add, coverPrefix5, coverBlock6]
  rfl
private theorem coverBlock7 : covered divisorModulus 674 96 = true := by decide +kernel
private theorem coverPrefix7 : covered divisorModulus 2 768 = true := by
  rw [show (768:ℕ) = 672+96 by decide, covered_add, coverPrefix6, coverBlock7]
  rfl
private theorem coverBlock8 : covered divisorModulus 770 96 = true := by decide +kernel
private theorem coverPrefix8 : covered divisorModulus 2 864 = true := by
  rw [show (864:ℕ) = 768+96 by decide, covered_add, coverPrefix7, coverBlock8]
  rfl
private theorem coverBlock9 : covered divisorModulus 866 96 = true := by decide +kernel
private theorem coverPrefix9 : covered divisorModulus 2 960 = true := by
  rw [show (960:ℕ) = 864+96 by decide, covered_add, coverPrefix8, coverBlock9]
  rfl
private theorem coverBlock10 : covered divisorModulus 962 96 = true := by decide +kernel
private theorem coverPrefix10 : covered divisorModulus 2 1056 = true := by
  rw [show (1056:ℕ) = 960+96 by decide, covered_add, coverPrefix9, coverBlock10]
  rfl
private theorem coverBlock11 : covered divisorModulus 1058 96 = true := by decide +kernel
private theorem coverPrefix11 : covered divisorModulus 2 1152 = true := by
  rw [show (1152:ℕ) = 1056+96 by decide, covered_add, coverPrefix10, coverBlock11]
  rfl
private theorem coverBlock12 : covered divisorModulus 1154 96 = true := by decide +kernel
private theorem coverPrefix12 : covered divisorModulus 2 1248 = true := by
  rw [show (1248:ℕ) = 1152+96 by decide, covered_add, coverPrefix11, coverBlock12]
  rfl
private theorem coverBlock13 : covered divisorModulus 1250 96 = true := by decide +kernel
private theorem coverPrefix13 : covered divisorModulus 2 1344 = true := by
  rw [show (1344:ℕ) = 1248+96 by decide, covered_add, coverPrefix12, coverBlock13]
  rfl
private theorem coverBlock14 : covered divisorModulus 1346 96 = true := by decide +kernel
private theorem coverPrefix14 : covered divisorModulus 2 1440 = true := by
  rw [show (1440:ℕ) = 1344+96 by decide, covered_add, coverPrefix13, coverBlock14]
  rfl
private theorem coverBlock15 : covered divisorModulus 1442 96 = true := by decide +kernel
private theorem coverPrefix15 : covered divisorModulus 2 1536 = true := by
  rw [show (1536:ℕ) = 1440+96 by decide, covered_add, coverPrefix14, coverBlock15]
  rfl
private theorem coverBlock16 : covered divisorModulus 1538 96 = true := by decide +kernel
private theorem coverPrefix16 : covered divisorModulus 2 1632 = true := by
  rw [show (1632:ℕ) = 1536+96 by decide, covered_add, coverPrefix15, coverBlock16]
  rfl
private theorem coverBlock17 : covered divisorModulus 1634 96 = true := by decide +kernel
private theorem coverPrefix17 : covered divisorModulus 2 1728 = true := by
  rw [show (1728:ℕ) = 1632+96 by decide, covered_add, coverPrefix16, coverBlock17]
  rfl
private theorem coverBlock18 : covered divisorModulus 1730 96 = true := by decide +kernel
private theorem coverPrefix18 : covered divisorModulus 2 1824 = true := by
  rw [show (1824:ℕ) = 1728+96 by decide, covered_add, coverPrefix17, coverBlock18]
  rfl
private theorem coverBlock19 : covered divisorModulus 1826 96 = true := by decide +kernel
private theorem coverPrefix19 : covered divisorModulus 2 1920 = true := by
  rw [show (1920:ℕ) = 1824+96 by decide, covered_add, coverPrefix18, coverBlock19]
  rfl
private theorem coverBlock20 : covered divisorModulus 1922 96 = true := by decide +kernel
private theorem coverPrefix20 : covered divisorModulus 2 2016 = true := by
  rw [show (2016:ℕ) = 1920+96 by decide, covered_add, coverPrefix19, coverBlock20]
  rfl
private theorem coverBlock21 : covered divisorModulus 2018 96 = true := by decide +kernel
private theorem coverPrefix21 : covered divisorModulus 2 2112 = true := by
  rw [show (2112:ℕ) = 2016+96 by decide, covered_add, coverPrefix20, coverBlock21]
  rfl
private theorem coverBlock22 : covered divisorModulus 2114 96 = true := by decide +kernel
private theorem coverPrefix22 : covered divisorModulus 2 2208 = true := by
  rw [show (2208:ℕ) = 2112+96 by decide, covered_add, coverPrefix21, coverBlock22]
  rfl
private theorem coverBlock23 : covered divisorModulus 2210 96 = true := by decide +kernel
private theorem coverPrefix23 : covered divisorModulus 2 2304 = true := by
  rw [show (2304:ℕ) = 2208+96 by decide, covered_add, coverPrefix22, coverBlock23]
  rfl
private theorem coverBlock24 : covered divisorModulus 2306 96 = true := by decide +kernel
private theorem coverPrefix24 : covered divisorModulus 2 2400 = true := by
  rw [show (2400:ℕ) = 2304+96 by decide, covered_add, coverPrefix23, coverBlock24]
  rfl
private theorem coverBlock25 : covered divisorModulus 2402 96 = true := by decide +kernel
private theorem coverPrefix25 : covered divisorModulus 2 2496 = true := by
  rw [show (2496:ℕ) = 2400+96 by decide, covered_add, coverPrefix24, coverBlock25]
  rfl
private theorem coverBlock26 : covered divisorModulus 2498 96 = true := by decide +kernel
private theorem coverPrefix26 : covered divisorModulus 2 2592 = true := by
  rw [show (2592:ℕ) = 2496+96 by decide, covered_add, coverPrefix25, coverBlock26]
  rfl
private theorem coverBlock27 : covered divisorModulus 2594 96 = true := by decide +kernel
private theorem coverPrefix27 : covered divisorModulus 2 2688 = true := by
  rw [show (2688:ℕ) = 2592+96 by decide, covered_add, coverPrefix26, coverBlock27]
  rfl
private theorem coverBlock28 : covered divisorModulus 2690 96 = true := by decide +kernel
private theorem coverPrefix28 : covered divisorModulus 2 2784 = true := by
  rw [show (2784:ℕ) = 2688+96 by decide, covered_add, coverPrefix27, coverBlock28]
  rfl
private theorem coverBlock29 : covered divisorModulus 2786 96 = true := by decide +kernel
private theorem coverPrefix29 : covered divisorModulus 2 2880 = true := by
  rw [show (2880:ℕ) = 2784+96 by decide, covered_add, coverPrefix28, coverBlock29]
  rfl
private theorem coverBlock30 : covered divisorModulus 2882 96 = true := by decide +kernel
private theorem coverPrefix30 : covered divisorModulus 2 2976 = true := by
  rw [show (2976:ℕ) = 2880+96 by decide, covered_add, coverPrefix29, coverBlock30]
  rfl
private theorem coverBlock31 : covered divisorModulus 2978 96 = true := by decide +kernel
private theorem coverPrefix31 : covered divisorModulus 2 3072 = true := by
  rw [show (3072:ℕ) = 2976+96 by decide, covered_add, coverPrefix30, coverBlock31]
  rfl
private theorem coverBlock32 : covered divisorModulus 3074 96 = true := by decide +kernel
private theorem coverPrefix32 : covered divisorModulus 2 3168 = true := by
  rw [show (3168:ℕ) = 3072+96 by decide, covered_add, coverPrefix31, coverBlock32]
  rfl
private theorem coverBlock33 : covered divisorModulus 3170 96 = true := by decide +kernel
private theorem coverPrefix33 : covered divisorModulus 2 3264 = true := by
  rw [show (3264:ℕ) = 3168+96 by decide, covered_add, coverPrefix32, coverBlock33]
  rfl
private theorem coverBlock34 : covered divisorModulus 3266 96 = true := by decide +kernel
private theorem coverPrefix34 : covered divisorModulus 2 3360 = true := by
  rw [show (3360:ℕ) = 3264+96 by decide, covered_add, coverPrefix33, coverBlock34]
  rfl
private theorem coverBlock35 : covered divisorModulus 3362 96 = true := by decide +kernel
private theorem coverPrefix35 : covered divisorModulus 2 3456 = true := by
  rw [show (3456:ℕ) = 3360+96 by decide, covered_add, coverPrefix34, coverBlock35]
  rfl
private theorem coverBlock36 : covered divisorModulus 3458 96 = true := by decide +kernel
private theorem coverPrefix36 : covered divisorModulus 2 3552 = true := by
  rw [show (3552:ℕ) = 3456+96 by decide, covered_add, coverPrefix35, coverBlock36]
  rfl
private theorem coverBlock37 : covered divisorModulus 3554 96 = true := by decide +kernel
private theorem coverPrefix37 : covered divisorModulus 2 3648 = true := by
  rw [show (3648:ℕ) = 3552+96 by decide, covered_add, coverPrefix36, coverBlock37]
  rfl
private theorem coverBlock38 : covered divisorModulus 3650 96 = true := by decide +kernel
private theorem coverPrefix38 : covered divisorModulus 2 3744 = true := by
  rw [show (3744:ℕ) = 3648+96 by decide, covered_add, coverPrefix37, coverBlock38]
  rfl
private theorem coverBlock39 : covered divisorModulus 3746 96 = true := by decide +kernel
private theorem coverPrefix39 : covered divisorModulus 2 3840 = true := by
  rw [show (3840:ℕ) = 3744+96 by decide, covered_add, coverPrefix38, coverBlock39]
  rfl
private theorem coverBlock40 : covered divisorModulus 3842 96 = true := by decide +kernel
private theorem coverPrefix40 : covered divisorModulus 2 3936 = true := by
  rw [show (3936:ℕ) = 3840+96 by decide, covered_add, coverPrefix39, coverBlock40]
  rfl
private theorem coverBlock41 : covered divisorModulus 3938 96 = true := by decide +kernel
private theorem coverPrefix41 : covered divisorModulus 2 4032 = true := by
  rw [show (4032:ℕ) = 3936+96 by decide, covered_add, coverPrefix40, coverBlock41]
  rfl
private theorem coverBlock42 : covered divisorModulus 4034 96 = true := by decide +kernel
private theorem coverPrefix42 : covered divisorModulus 2 4128 = true := by
  rw [show (4128:ℕ) = 4032+96 by decide, covered_add, coverPrefix41, coverBlock42]
  rfl
private theorem coverBlock43 : covered divisorModulus 4130 96 = true := by decide +kernel
private theorem coverPrefix43 : covered divisorModulus 2 4224 = true := by
  rw [show (4224:ℕ) = 4128+96 by decide, covered_add, coverPrefix42, coverBlock43]
  rfl
private theorem coverBlock44 : covered divisorModulus 4226 96 = true := by decide +kernel
private theorem coverPrefix44 : covered divisorModulus 2 4320 = true := by
  rw [show (4320:ℕ) = 4224+96 by decide, covered_add, coverPrefix43, coverBlock44]
  rfl
private theorem coverBlock45 : covered divisorModulus 4322 96 = true := by decide +kernel
private theorem coverPrefix45 : covered divisorModulus 2 4416 = true := by
  rw [show (4416:ℕ) = 4320+96 by decide, covered_add, coverPrefix44, coverBlock45]
  rfl
private theorem coverBlock46 : covered divisorModulus 4418 96 = true := by decide +kernel
private theorem coverPrefix46 : covered divisorModulus 2 4512 = true := by
  rw [show (4512:ℕ) = 4416+96 by decide, covered_add, coverPrefix45, coverBlock46]
  rfl
private theorem coverBlock47 : covered divisorModulus 4514 96 = true := by decide +kernel
private theorem coverPrefix47 : covered divisorModulus 2 4608 = true := by
  rw [show (4608:ℕ) = 4512+96 by decide, covered_add, coverPrefix46, coverBlock47]
  rfl
private theorem coverBlock48 : covered divisorModulus 4610 96 = true := by decide +kernel
private theorem coverPrefix48 : covered divisorModulus 2 4704 = true := by
  rw [show (4704:ℕ) = 4608+96 by decide, covered_add, coverPrefix47, coverBlock48]
  rfl
private theorem coverBlock49 : covered divisorModulus 4706 96 = true := by decide +kernel
private theorem coverPrefix49 : covered divisorModulus 2 4800 = true := by
  rw [show (4800:ℕ) = 4704+96 by decide, covered_add, coverPrefix48, coverBlock49]
  rfl
private theorem coverBlock50 : covered divisorModulus 4802 96 = true := by decide +kernel
private theorem coverPrefix50 : covered divisorModulus 2 4896 = true := by
  rw [show (4896:ℕ) = 4800+96 by decide, covered_add, coverPrefix49, coverBlock50]
  rfl
private theorem coverBlock51 : covered divisorModulus 4898 96 = true := by decide +kernel
private theorem coverPrefix51 : covered divisorModulus 2 4992 = true := by
  rw [show (4992:ℕ) = 4896+96 by decide, covered_add, coverPrefix50, coverBlock51]
  rfl
private theorem coverBlock52 : covered divisorModulus 4994 96 = true := by decide +kernel
private theorem coverPrefix52 : covered divisorModulus 2 5088 = true := by
  rw [show (5088:ℕ) = 4992+96 by decide, covered_add, coverPrefix51, coverBlock52]
  rfl
private theorem coverBlock53 : covered divisorModulus 5090 96 = true := by decide +kernel
private theorem coverPrefix53 : covered divisorModulus 2 5184 = true := by
  rw [show (5184:ℕ) = 5088+96 by decide, covered_add, coverPrefix52, coverBlock53]
  rfl
private theorem coverBlock54 : covered divisorModulus 5186 96 = true := by decide +kernel
private theorem coverPrefix54 : covered divisorModulus 2 5280 = true := by
  rw [show (5280:ℕ) = 5184+96 by decide, covered_add, coverPrefix53, coverBlock54]
  rfl
private theorem coverBlock55 : covered divisorModulus 5282 96 = true := by decide +kernel
private theorem coverPrefix55 : covered divisorModulus 2 5376 = true := by
  rw [show (5376:ℕ) = 5280+96 by decide, covered_add, coverPrefix54, coverBlock55]
  rfl
private theorem coverBlock56 : covered divisorModulus 5378 96 = true := by decide +kernel
private theorem coverPrefix56 : covered divisorModulus 2 5472 = true := by
  rw [show (5472:ℕ) = 5376+96 by decide, covered_add, coverPrefix55, coverBlock56]
  rfl
private theorem coverBlock57 : covered divisorModulus 5474 96 = true := by decide +kernel
private theorem coverPrefix57 : covered divisorModulus 2 5568 = true := by
  rw [show (5568:ℕ) = 5472+96 by decide, covered_add, coverPrefix56, coverBlock57]
  rfl
private theorem coverBlock58 : covered divisorModulus 5570 96 = true := by decide +kernel
private theorem coverPrefix58 : covered divisorModulus 2 5664 = true := by
  rw [show (5664:ℕ) = 5568+96 by decide, covered_add, coverPrefix57, coverBlock58]
  rfl
private theorem coverBlock59 : covered divisorModulus 5666 96 = true := by decide +kernel
private theorem coverPrefix59 : covered divisorModulus 2 5760 = true := by
  rw [show (5760:ℕ) = 5664+96 by decide, covered_add, coverPrefix58, coverBlock59]
  rfl
private theorem coverBlock60 : covered divisorModulus 5762 96 = true := by decide +kernel
private theorem coverPrefix60 : covered divisorModulus 2 5856 = true := by
  rw [show (5856:ℕ) = 5760+96 by decide, covered_add, coverPrefix59, coverBlock60]
  rfl
private theorem coverBlock61 : covered divisorModulus 5858 96 = true := by decide +kernel
private theorem coverPrefix61 : covered divisorModulus 2 5952 = true := by
  rw [show (5952:ℕ) = 5856+96 by decide, covered_add, coverPrefix60, coverBlock61]
  rfl
private theorem coverBlock62 : covered divisorModulus 5954 96 = true := by decide +kernel
private theorem coverPrefix62 : covered divisorModulus 2 6048 = true := by
  rw [show (6048:ℕ) = 5952+96 by decide, covered_add, coverPrefix61, coverBlock62]
  rfl
private theorem coverBlock63 : covered divisorModulus 6050 96 = true := by decide +kernel
private theorem coverPrefix63 : covered divisorModulus 2 6144 = true := by
  rw [show (6144:ℕ) = 6048+96 by decide, covered_add, coverPrefix62, coverBlock63]
  rfl
private theorem coverBlock64 : covered divisorModulus 6146 96 = true := by decide +kernel
private theorem coverPrefix64 : covered divisorModulus 2 6240 = true := by
  rw [show (6240:ℕ) = 6144+96 by decide, covered_add, coverPrefix63, coverBlock64]
  rfl
private theorem coverBlock65 : covered divisorModulus 6242 96 = true := by decide +kernel
private theorem coverPrefix65 : covered divisorModulus 2 6336 = true := by
  rw [show (6336:ℕ) = 6240+96 by decide, covered_add, coverPrefix64, coverBlock65]
  rfl
private theorem coverBlock66 : covered divisorModulus 6338 96 = true := by decide +kernel
private theorem coverPrefix66 : covered divisorModulus 2 6432 = true := by
  rw [show (6432:ℕ) = 6336+96 by decide, covered_add, coverPrefix65, coverBlock66]
  rfl
private theorem coverBlock67 : covered divisorModulus 6434 96 = true := by decide +kernel
private theorem coverPrefix67 : covered divisorModulus 2 6528 = true := by
  rw [show (6528:ℕ) = 6432+96 by decide, covered_add, coverPrefix66, coverBlock67]
  rfl
private theorem coverBlock68 : covered divisorModulus 6530 96 = true := by decide +kernel
private theorem coverPrefix68 : covered divisorModulus 2 6624 = true := by
  rw [show (6624:ℕ) = 6528+96 by decide, covered_add, coverPrefix67, coverBlock68]
  rfl
private theorem coverBlock69 : covered divisorModulus 6626 96 = true := by decide +kernel
private theorem coverPrefix69 : covered divisorModulus 2 6720 = true := by
  rw [show (6720:ℕ) = 6624+96 by decide, covered_add, coverPrefix68, coverBlock69]
  rfl
private theorem coverBlock70 : covered divisorModulus 6722 96 = true := by decide +kernel
private theorem coverPrefix70 : covered divisorModulus 2 6816 = true := by
  rw [show (6816:ℕ) = 6720+96 by decide, covered_add, coverPrefix69, coverBlock70]
  rfl
private theorem coverBlock71 : covered divisorModulus 6818 96 = true := by decide +kernel
private theorem coverPrefix71 : covered divisorModulus 2 6912 = true := by
  rw [show (6912:ℕ) = 6816+96 by decide, covered_add, coverPrefix70, coverBlock71]
  rfl
private theorem coverBlock72 : covered divisorModulus 6914 96 = true := by decide +kernel
private theorem coverPrefix72 : covered divisorModulus 2 7008 = true := by
  rw [show (7008:ℕ) = 6912+96 by decide, covered_add, coverPrefix71, coverBlock72]
  rfl
private theorem coverBlock73 : covered divisorModulus 7010 96 = true := by decide +kernel
private theorem coverPrefix73 : covered divisorModulus 2 7104 = true := by
  rw [show (7104:ℕ) = 7008+96 by decide, covered_add, coverPrefix72, coverBlock73]
  rfl
private theorem coverBlock74 : covered divisorModulus 7106 96 = true := by decide +kernel
private theorem coverPrefix74 : covered divisorModulus 2 7200 = true := by
  rw [show (7200:ℕ) = 7104+96 by decide, covered_add, coverPrefix73, coverBlock74]
  rfl
private theorem coverBlock75 : covered divisorModulus 7202 96 = true := by decide +kernel
private theorem coverPrefix75 : covered divisorModulus 2 7296 = true := by
  rw [show (7296:ℕ) = 7200+96 by decide, covered_add, coverPrefix74, coverBlock75]
  rfl
private theorem coverBlock76 : covered divisorModulus 7298 96 = true := by decide +kernel
private theorem coverPrefix76 : covered divisorModulus 2 7392 = true := by
  rw [show (7392:ℕ) = 7296+96 by decide, covered_add, coverPrefix75, coverBlock76]
  rfl
private theorem coverBlock77 : covered divisorModulus 7394 96 = true := by decide +kernel
private theorem coverPrefix77 : covered divisorModulus 2 7488 = true := by
  rw [show (7488:ℕ) = 7392+96 by decide, covered_add, coverPrefix76, coverBlock77]
  rfl
private theorem coverBlock78 : covered divisorModulus 7490 96 = true := by decide +kernel
private theorem coverPrefix78 : covered divisorModulus 2 7584 = true := by
  rw [show (7584:ℕ) = 7488+96 by decide, covered_add, coverPrefix77, coverBlock78]
  rfl
private theorem coverBlock79 : covered divisorModulus 7586 96 = true := by decide +kernel
private theorem coverPrefix79 : covered divisorModulus 2 7680 = true := by
  rw [show (7680:ℕ) = 7584+96 by decide, covered_add, coverPrefix78, coverBlock79]
  rfl
private theorem coverBlock80 : covered divisorModulus 7682 96 = true := by decide +kernel
private theorem coverPrefix80 : covered divisorModulus 2 7776 = true := by
  rw [show (7776:ℕ) = 7680+96 by decide, covered_add, coverPrefix79, coverBlock80]
  rfl
private theorem coverBlock81 : covered divisorModulus 7778 96 = true := by decide +kernel
private theorem coverPrefix81 : covered divisorModulus 2 7872 = true := by
  rw [show (7872:ℕ) = 7776+96 by decide, covered_add, coverPrefix80, coverBlock81]
  rfl
private theorem coverBlock82 : covered divisorModulus 7874 96 = true := by decide +kernel
private theorem coverPrefix82 : covered divisorModulus 2 7968 = true := by
  rw [show (7968:ℕ) = 7872+96 by decide, covered_add, coverPrefix81, coverBlock82]
  rfl
private theorem coverBlock83 : covered divisorModulus 7970 96 = true := by decide +kernel
private theorem coverPrefix83 : covered divisorModulus 2 8064 = true := by
  rw [show (8064:ℕ) = 7968+96 by decide, covered_add, coverPrefix82, coverBlock83]
  rfl
private theorem coverBlock84 : covered divisorModulus 8066 96 = true := by decide +kernel
private theorem coverPrefix84 : covered divisorModulus 2 8160 = true := by
  rw [show (8160:ℕ) = 8064+96 by decide, covered_add, coverPrefix83, coverBlock84]
  rfl
private theorem coverBlock85 : covered divisorModulus 8162 96 = true := by decide +kernel
private theorem coverPrefix85 : covered divisorModulus 2 8256 = true := by
  rw [show (8256:ℕ) = 8160+96 by decide, covered_add, coverPrefix84, coverBlock85]
  rfl
private theorem coverBlock86 : covered divisorModulus 8258 96 = true := by decide +kernel
private theorem coverPrefix86 : covered divisorModulus 2 8352 = true := by
  rw [show (8352:ℕ) = 8256+96 by decide, covered_add, coverPrefix85, coverBlock86]
  rfl
private theorem coverBlock87 : covered divisorModulus 8354 96 = true := by decide +kernel
private theorem coverPrefix87 : covered divisorModulus 2 8448 = true := by
  rw [show (8448:ℕ) = 8352+96 by decide, covered_add, coverPrefix86, coverBlock87]
  rfl
private theorem coverBlock88 : covered divisorModulus 8450 96 = true := by decide +kernel
private theorem coverPrefix88 : covered divisorModulus 2 8544 = true := by
  rw [show (8544:ℕ) = 8448+96 by decide, covered_add, coverPrefix87, coverBlock88]
  rfl
private theorem coverBlock89 : covered divisorModulus 8546 96 = true := by decide +kernel
private theorem coverPrefix89 : covered divisorModulus 2 8640 = true := by
  rw [show (8640:ℕ) = 8544+96 by decide, covered_add, coverPrefix88, coverBlock89]
  rfl
private theorem coverBlock90 : covered divisorModulus 8642 96 = true := by decide +kernel
private theorem coverPrefix90 : covered divisorModulus 2 8736 = true := by
  rw [show (8736:ℕ) = 8640+96 by decide, covered_add, coverPrefix89, coverBlock90]
  rfl
private theorem coverBlock91 : covered divisorModulus 8738 96 = true := by decide +kernel
private theorem coverPrefix91 : covered divisorModulus 2 8832 = true := by
  rw [show (8832:ℕ) = 8736+96 by decide, covered_add, coverPrefix90, coverBlock91]
  rfl
private theorem coverBlock92 : covered divisorModulus 8834 96 = true := by decide +kernel
private theorem coverPrefix92 : covered divisorModulus 2 8928 = true := by
  rw [show (8928:ℕ) = 8832+96 by decide, covered_add, coverPrefix91, coverBlock92]
  rfl
private theorem coverBlock93 : covered divisorModulus 8930 71 = true := by decide +kernel
private theorem coverPrefix93 : covered divisorModulus 2 8999 = true := by
  rw [show (8999:ℕ) = 8928+71 by decide, covered_add, coverPrefix92, coverBlock93]
  rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime_from_modulus {n : ℕ} (positive : 1 < n) (lim : n.sqrt ≤ 9000)
    (cop : n.gcd divisorModulus = 1) : Nat.Prime n := by
  by_contra composite
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) composite
  have ub := (Nat.le_sqrt'.mpr sq).trans lim
  have two := hp.two_le
  have dp := covered_at coverPrefix93 (i:=n.minFac-2) (by omega)
  rw [show 2+(n.minFac-2) = n.minFac by omega] at dp
  have bad := Nat.dvd_gcd (Nat.minFac_dvd n) dp
  rw [cop] at bad
  exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 1) bad)) hp.one_lt
private def primeChecks (xs : List ℕ) : Bool := xs.all fun p => decide (1 < p ∧ p ≤ 81000000 ∧ p.gcd divisorModulus = 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem primes_of_checks {xs : List ℕ} (h : primeChecks xs = true) : ∀ p ∈ xs, Nat.Prime p := by
  intro p hp
  have hit := List.all_eq_true.mp h p hp
  obtain ⟨pos,upper,cop⟩ := of_decide_eq_true hit
  exact prime_from_modulus pos ((Nat.sqrt_le_sqrt upper).trans (by decide +kernel)) cop

private theorem primeChecks_cons {p : ℕ} {ps : List ℕ}
    (valid : 1 < p ∧ p ≤ 81000000 ∧ p.gcd divisorModulus = 1) (tail : primeChecks ps = true) :
    primeChecks (p::ps) = true := by
  change (decide (1 < p ∧ p ≤ 81000000 ∧ p.gcd divisorModulus = 1) && primeChecks ps) = true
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

private def thirdBlock0 : List ℕ := [9805,9811,9816,9823,9829,9834,9837,9842,9847,9852,9855,9864,9866,9871,9874,9879]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect0 : sectionOK thirdBlock0 102400 9805 9886 = true := by decide +kernel
private def thirdBlock1 : List ℕ := [9886,9890,9893,9901,9906,9911,9914,9920,9924,9933,9940,9946,9952,9957,9962,9968]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect1 : sectionOK thirdBlock1 103424 9886 9971 = true := by decide +kernel
private def thirdBlock2 : List ℕ := [9971,9976,9983,9988,9995,10003,10010,10015,10021,10026,10029,10033,10037,10045,10050,10059]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect2 : sectionOK thirdBlock2 104448 9971 10062 = true := by decide +kernel
private def thirdBlock3 : List ℕ := [10062,10070,10073,10079,10085,10090,10092,10098,10105,10110,10113,10117,10124,10132,10140,10146]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect3 : sectionOK thirdBlock3 105472 10062 10151 = true := by decide +kernel
private def thirdBlock4 : List ℕ := [10151,10156,10159,10167,10175,10181,10188,10192,10198,10204,10210,10214,10219,10224,10229,10232]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect4 : sectionOK thirdBlock4 106496 10151 10236 = true := by decide +kernel
private def thirdBlock5 : List ℕ := [10236,10238,10244,10248,10255,10260,10267,10271,10278,10283,10288,10297,10302,10307,10312,10317]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect5 : sectionOK thirdBlock5 107520 10236 10324 = true := by decide +kernel
private def thirdBlock6 : List ℕ := [10324,10328,10332,10336,10343,10347,10356,10365,10369,10374,10382,10386,10391,10397,10403,10409]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect6 : sectionOK thirdBlock6 108544 10324 10416 = true := by decide +kernel
private def thirdBlock7 : List ℕ := [10416,10423,10427,10431,10435,10444,10451,10453,10460,10463,10465,10471,10477,10479,10484,10490]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect7 : sectionOK thirdBlock7 109568 10416 10499 = true := by decide +kernel
private def thirdBlock8 : List ℕ := [10499,10507,10509,10515,10519,10525,10534,10538,10543,10549,10555,10559,10565,10567,10573,10580]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect8 : sectionOK thirdBlock8 110592 10499 10585 = true := by decide +kernel
private def thirdBlock9 : List ℕ := [10585,10591,10595,10602,10611,10614,10620,10623,10630,10635,10644,10650,10657,10660,10664,10668]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect9 : sectionOK thirdBlock9 111616 10585 10674 = true := by decide +kernel
private def thirdBlock10 : List ℕ := [10674,10679,10682,10687,10690,10698,10705,10712,10721,10731,10734,10738,10744,10748,10752,10757]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect10 : sectionOK thirdBlock10 112640 10674 10761 = true := by decide +kernel
private def thirdBlock11 : List ℕ := [10761,10765,10772,10777,10781,10788,10794,10799,10804,10811,10816,10820,10824,10830,10832,10839]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect11 : sectionOK thirdBlock11 113664 10761 10846 = true := by decide +kernel
private def thirdBlock12 : List ℕ := [10846,10851,10859,10863,10868,10872,10878,10884,10888,10894,10901,10906,10909,10914,10919,10926]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect12 : sectionOK thirdBlock12 114688 10846 10930 = true := by decide +kernel
private def thirdBlock13 : List ℕ := [10930,10938,10947,10958,10961,10966,10969,10976,10981,10987,10991,10996,11002,11009,11012,11015]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect13 : sectionOK thirdBlock13 115712 10930 11021 = true := by decide +kernel
private def thirdBlock14 : List ℕ := [11021,11026,11031,11037,11044,11051,11055,11059,11066,11071,11078,11083,11087,11093,11097,11102]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect14 : sectionOK thirdBlock14 116736 11021 11110 = true := by decide +kernel
private def thirdBlock15 : List ℕ := [11110,11117,11124,11129,11135,11141,11144,11149,11156,11159,11165,11172,11174,11180,11184,11192]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect15 : sectionOK thirdBlock15 117760 11110 11196 = true := by decide +kernel
private def thirdBlock16 : List ℕ := [11196,11202,11209,11214,11217,11225,11229,11234,11240,11245,11249,11251,11257,11262,11270,11276]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect16 : sectionOK thirdBlock16 118784 11196 11282 = true := by decide +kernel
private def thirdBlock17 : List ℕ := [11282,11290,11295,11301,11306,11313,11317,11323,11328,11332,11338,11341,11346,11351,11358,11366]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect17 : sectionOK thirdBlock17 119808 11282 11371 = true := by decide +kernel
private def thirdBlock18 : List ℕ := [11371,11378,11387,11394,11399,11402,11407,11411,11419,11426,11432,11438,11445,11452,11457,11460]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect18 : sectionOK thirdBlock18 120832 11371 11462 = true := by decide +kernel
private def thirdBlock19 : List ℕ := [11462,11466,11473,11482,11487,11493,11499,11505,11510,11515,11521,11528,11534,11537,11542,11546]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect19 : sectionOK thirdBlock19 121856 11462 11554 = true := by decide +kernel
private def thirdBlock20 : List ℕ := [11554,11559,11565,11569,11575,11578,11584,11589,11593,11601,11608,11614,11619,11625,11631,11638]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect20 : sectionOK thirdBlock20 122880 11554 11641 = true := by decide +kernel
private def thirdBlock21 : List ℕ := [11641,11646,11653,11655,11662,11668,11672,11682,11684,11691,11697,11701,11704,11711,11721,11725]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect21 : sectionOK thirdBlock21 123904 11641 11729 = true := by decide +kernel
private def thirdBlock22 : List ℕ := [11729,11734,11738,11745,11749,11756,11762,11766,11772,11776,11781,11786,11794,11801,11807,11809]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect22 : sectionOK thirdBlock22 124928 11729 11816 = true := by decide +kernel
private def thirdBlock23 : List ℕ := [11816,11821,11829,11834,11837,11845,11849,11854,11859,11866,11870,11876,11881,11888,11891,11894]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect23 : sectionOK thirdBlock23 125952 11816 11900 = true := by decide +kernel
private def thirdBlock24 : List ℕ := [11900,11904,11908,11913,11917,11925,11930,11935,11939,11944,11951,11958,11967,11971,11978,11983]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect24 : sectionOK thirdBlock24 126976 11900 11987 = true := by decide +kernel
private def thirdBlock25 : List ℕ := [11987,11991,11995,12000,12006,12011,12018,12025,12033,12038,12043,12050,12055,12058,12064,12070]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect25 : sectionOK thirdBlock25 128000 11987 12079 = true := by decide +kernel
private def thirdBlock26 : List ℕ := [12079,12083,12089,12094,12099,12105,12110,12117,12125,12131,12136,12139,12145,12149,12154,12159]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect26 : sectionOK thirdBlock26 129024 12079 12163 = true := by decide +kernel
private def thirdBlock27 : List ℕ := [12163,12170,12174,12179,12186,12192,12198,12205,12211,12215,12224,12227,12232,12238,12239,12244]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect27 : sectionOK thirdBlock27 130048 12163 12251 = true := by decide +kernel
private def thirdBlock28 : List ℕ := [12251,12255,12258,12264,12271,12275,12281,12288,12291,12297,12302,12308,12314,12319,12326,12329]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect28 : sectionOK thirdBlock28 131072 12251 12333 = true := by decide +kernel
private def thirdBlock29 : List ℕ := [12333,12339,12342,12350,12355,12361,12365,12373,12376,12384,12391,12397,12403,12406,12414,12418]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect29 : sectionOK thirdBlock29 132096 12333 12425 = true := by decide +kernel
private def thirdBlock30 : List ℕ := [12425,12430,12434,12441,12447,12453,12458,12462,12466,12472,12478,12483,12488,12490,12496,12502]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect30 : sectionOK thirdBlock30 133120 12425 12507 = true := by decide +kernel
private def thirdBlock31 : List ℕ := [12507,12513,12520,12525,12533,12537,12542,12545,12549,12555,12559,12563,12569,12574,12580,12586]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect31 : sectionOK thirdBlock31 134144 12507 12589 = true := by decide +kernel
private def thirdBlock32 : List ℕ := [12589,12596,12602,12608,12613,12622,12625,12634,12641,12648,12652,12656,12662,12665,12670,12675]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect32 : sectionOK thirdBlock32 135168 12589 12680 = true := by decide +kernel
private def thirdBlock33 : List ℕ := [12680,12686,12692,12700,12708,12715,12723,12727,12732,12739,12743,12750,12754,12761,12764,12770]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect33 : sectionOK thirdBlock33 136192 12680 12777 = true := by decide +kernel
private def thirdBlock34 : List ℕ := [12777,12782,12786,12794,12799,12804,12810,12815,12819,12824,12828,12833,12839,12843,12850,12855]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect34 : sectionOK thirdBlock34 137216 12777 12861 = true := by decide +kernel
private def thirdBlock35 : List ℕ := [12861,12866,12871,12878,12884,12889,12897,12904,12907,12911,12916,12923,12926,12929,12935,12939]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect35 : sectionOK thirdBlock35 138240 12861 12941 = true := by decide +kernel
private def thirdBlock36 : List ℕ := [12941,12949,12956,12962,12969,12972,12978,12984,12990,12995,13000,13005,13011,13015,13019,13026]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect36 : sectionOK thirdBlock36 139264 12941 13032 = true := by decide +kernel
private def thirdBlock37 : List ℕ := [13032,13038,13043,13051,13054,13060,13067,13074,13080,13086,13092,13097,13099,13105,13111,13117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect37 : sectionOK thirdBlock37 140288 13032 13125 = true := by decide +kernel
private def thirdBlock38 : List ℕ := [13125,13129,13133,13138,13143,13149,13157,13162,13169,13175,13180,13185,13192,13196,13203,13209]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect38 : sectionOK thirdBlock38 141312 13125 13212 = true := by decide +kernel
private def thirdBlock39 : List ℕ := [13212,13216,13221,13223,13233,13237,13242,13246,13252,13258,13263,13266,13269,13275,13277,13286]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect39 : sectionOK thirdBlock39 142336 13212 13289 = true := by decide +kernel
private def thirdBlock40 : List ℕ := [13289,13293,13298,13307,13312,13318,13324,13328,13333,13337,13343,13347,13350,13356,13361,13367]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect40 : sectionOK thirdBlock40 143360 13289 13372 = true := by decide +kernel
private def thirdBlock41 : List ℕ := [13372,13377,13383,13387,13393,13397,13404,13409,13414,13418,13425,13430,13435,13439,13443,13447]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect41 : sectionOK thirdBlock41 144384 13372 13452 = true := by decide +kernel
private def thirdBlock42 : List ℕ := [13452,13460,13467,13472,13478,13485,13490,13495,13499,13505,13512,13519,13523,13529,13534,13539]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect42 : sectionOK thirdBlock42 145408 13452 13546 = true := by decide +kernel
private def thirdBlock43 : List ℕ := [13546,13549,13555,13560,13566,13570,13574,13580,13586,13591,13595,13600,13606,13613,13619,13625]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect43 : sectionOK thirdBlock43 146432 13546 13631 = true := by decide +kernel
private def thirdBlock44 : List ℕ := [13631,13636,13642,13647,13653,13659,13665,13669,13672,13676,13681,13687,13692,13696,13700,13707]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect44 : sectionOK thirdBlock44 147456 13631 13712 = true := by decide +kernel
private def thirdBlock45 : List ℕ := [13712,13718,13721,13728,13734,13739,13744,13750,13756,13762,13772,13778,13781,13788,13793,13801]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect45 : sectionOK thirdBlock45 148480 13712 13807 = true := by decide +kernel
private def thirdBlock46 : List ℕ := [13807,13815,13820,13821,13828,13832,13838,13844,13850,13855,13861,13866,13873,13878,13883,13889]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect46 : sectionOK thirdBlock46 149504 13807 13894 = true := by decide +kernel
private def thirdBlock47 : List ℕ := [13894,13901,13905,13908,13913,13918,13925,13930,13937,13941,13946,13951,13959,13964,13969,13975]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect47 : sectionOK thirdBlock47 150528 13894 13982 = true := by decide +kernel
private def thirdBlock48 : List ℕ := [13982,13990,13996,14003,14008,14014,14019,14023,14030,14036,14039,14046,14051,14054,14063,14066]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect48 : sectionOK thirdBlock48 151552 13982 14072 = true := by decide +kernel
private def thirdBlock49 : List ℕ := [14072,14078,14082,14087,14093,14100,14108,14112,14117,14123,14124,14129,14135,14140,14148,14156]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect49 : sectionOK thirdBlock49 152576 14072 14159 = true := by decide +kernel
private def thirdBlock50 : List ℕ := [14159,14164,14167,14173,14175,14181,14186,14191,14200,14204,14209,14216,14221,14227,14231,14234]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect50 : sectionOK thirdBlock50 153600 14159 14242 = true := by decide +kernel
private def thirdBlock51 : List ℕ := [14242,14246,14252,14258,14264,14270,14273,14278,14282,14288,14294,14300,14306,14311,14315,14322]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect51 : sectionOK thirdBlock51 154624 14242 14327 = true := by decide +kernel
private def thirdBlock52 : List ℕ := [14327,14335,14342,14349,14356,14357,14360,14365,14372,14373,14380,14384,14387,14391,14397,14401]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect52 : sectionOK thirdBlock52 155648 14327 14407 = true := by decide +kernel
private def thirdBlock53 : List ℕ := [14407,14416,14420,14424,14428,14433,14439,14444,14450,14459,14468,14473,14478,14482,14488,14491]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect53 : sectionOK thirdBlock53 156672 14407 14497 = true := by decide +kernel
private def thirdBlock54 : List ℕ := [14497,14501,14507,14512,14519,14523,14528,14532,14535,14542,14545,14552,14557,14561,14568,14574]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect54 : sectionOK thirdBlock54 157696 14497 14577 = true := by decide +kernel
private def thirdBlock55 : List ℕ := [14577,14584,14587,14592,14596,14601,14605,14610,14618,14621,14626,14631,14637,14643,14648,14655]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect55 : sectionOK thirdBlock55 158720 14577 14662 = true := by decide +kernel
private def thirdBlock56 : List ℕ := [14662,14670,14677,14680,14683,14689,14696,14701,14707,14710,14714,14720,14725,14727,14736,14743]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect56 : sectionOK thirdBlock56 159744 14662 14750 = true := by decide +kernel
private def thirdBlock57 : List ℕ := [14750,14756,14761,14764,14770,14777,14782,14785,14790,14797,14801,14806,14811,14818,14823,14825]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect57 : sectionOK thirdBlock57 160768 14750 14835 = true := by decide +kernel
private def thirdBlock58 : List ℕ := [14835,14838,14843,14851,14855,14860,14862,14865,14873,14875,14879,14884,14891,14897,14903,14912]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect58 : sectionOK thirdBlock58 161792 14835 14915 = true := by decide +kernel
private def thirdBlock59 : List ℕ := [14915,14922,14928,14934,14939,14943,14950,14955,14959,14963,14969,14975,14979,14986,14990,14995]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect59 : sectionOK thirdBlock59 162816 14915 14999 = true := by decide +kernel
private def thirdBlock60 : List ℕ := [14999,15007,15009,15018,15024,15028,15033,15040,15045,15051,15059,15062,15066,15072,15077,15081]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect60 : sectionOK thirdBlock60 163840 14999 15086 = true := by decide +kernel
private def thirdBlock61 : List ℕ := [15086,15089,15092,15098,15103,15107,15112,15115,15121,15126,15132,15140,15146,15149,15157,15161]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect61 : sectionOK thirdBlock61 164864 15086 15167 = true := by decide +kernel
private def thirdBlock62 : List ℕ := [15167,15171,15174,15179,15181,15188,15192,15198,15204,15209,15211,15215,15224,15230,15235,15241]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect62 : sectionOK thirdBlock62 165888 15167 15247 = true := by decide +kernel
private def thirdBlock63 : List ℕ := [15247,15252,15260,15267,15273,15279,15283,15289,15294,15301,15305,15308,15315,15318,15324,15327]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect63 : sectionOK thirdBlock63 166912 15247 15334 = true := by decide +kernel
private def thirdBlock64 : List ℕ := [15334,15337,15342,15348,15350,15356,15361,15365,15368,15375,15380,15385,15389,15395,15398,15403]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect64 : sectionOK thirdBlock64 167936 15334 15408 = true := by decide +kernel
private def thirdBlock65 : List ℕ := [15408,15414,15419,15424,15428,15434,15442,15446,15450,15456,15460,15467,15472,15479,15484,15490]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect65 : sectionOK thirdBlock65 168960 15408 15495 = true := by decide +kernel
private def thirdBlock66 : List ℕ := [15495,15501,15507,15510,15518,15525,15531,15537,15541,15548,15551,15556,15562,15570,15576,15581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect66 : sectionOK thirdBlock66 169984 15495 15585 = true := by decide +kernel
private def thirdBlock67 : List ℕ := [15585,15591,15596,15601,15606,15610,15613,15618,15624,15631,15635,15642,15648,15654,15660,15665]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect67 : sectionOK thirdBlock67 171008 15585 15670 = true := by decide +kernel
private def thirdBlock68 : List ℕ := [15670,15674,15679,15687,15691,15698,15702,15708,15713,15721,15727,15733,15737,15743,15747,15752]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect68 : sectionOK thirdBlock68 172032 15670 15758 = true := by decide +kernel
private def thirdBlock69 : List ℕ := [15758,15762,15767,15772,15780,15783,15785,15790,15795,15799,15806,15812,15818,15823,15829,15834]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect69 : sectionOK thirdBlock69 173056 15758 15843 = true := by decide +kernel
private def thirdBlock70 : List ℕ := [15843,15848,15852,15857,15863,15867,15872,15878,15882,15889,15893,15900,15903,15909,15914,15919]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect70 : sectionOK thirdBlock70 174080 15843 15925 = true := by decide +kernel
private def thirdBlock71 : List ℕ := [15925,15927,15929,15933,15938,15943,15948,15953,15955,15961,15967,15972,15978,15983,15991,15999]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect71 : sectionOK thirdBlock71 175104 15925 16003 = true := by decide +kernel
private def thirdBlock72 : List ℕ := [16003,16009,16016,16020,16029,16035,16043,16050,16056,16060,16065,16073,16076,16083,16090,16091]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect72 : sectionOK thirdBlock72 176128 16003 16097 = true := by decide +kernel
private def thirdBlock73 : List ℕ := [16097,16101,16106,16111,16114,16120,16126,16129,16132,16135,16141,16146,16153,16159,16163,16168]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect73 : sectionOK thirdBlock73 177152 16097 16173 = true := by decide +kernel
private def thirdBlock74 : List ℕ := [16173,16178,16184,16190,16194,16201,16206,16215,16219,16222,16229,16236,16245,16248,16254,16260]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect74 : sectionOK thirdBlock74 178176 16173 16264 = true := by decide +kernel
private def thirdBlock75 : List ℕ := [16264,16270,16276,16281,16288,16294,16301,16306,16313,16318,16326,16330,16338,16345,16350,16352]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect75 : sectionOK thirdBlock75 179200 16264 16357 = true := by decide +kernel
private def thirdBlock76 : List ℕ := [16357,16365,16372,16377,16381,16388,16391,16396,16399,16406,16408,16411,16413,16418,16422,16426]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect76 : sectionOK thirdBlock76 180224 16357 16433 = true := by decide +kernel
private def thirdBlock77 : List ℕ := [16433,16440,16441,16447,16451,16456,16460,16464,16472,16477,16480,16488,16494,16500,16509,16514]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect77 : sectionOK thirdBlock77 181248 16433 16519 = true := by decide +kernel
private def thirdBlock78 : List ℕ := [16519,16523,16528,16533,16540,16545,16553,16560,16563,16568,16574,16581,16585,16591,16594,16596]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect78 : sectionOK thirdBlock78 182272 16519 16601 = true := by decide +kernel
private def thirdBlock79 : List ℕ := [16601,16609,16615,16622,16629,16636,16638,16644,16647,16651,16656,16662,16669,16674,16680,16684]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect79 : sectionOK thirdBlock79 183296 16601 16690 = true := by decide +kernel
private def thirdBlock80 : List ℕ := [16690,16695,16699,16704,16710,16716,16722,16727,16731,16735,16740,16746,16753,16759,16765,16769]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect80 : sectionOK thirdBlock80 184320 16690 16775 = true := by decide +kernel
private def thirdBlock81 : List ℕ := [16775,16780,16783,16790,16798,16801,16809,16815,16822,16828,16834,16842,16847,16853,16859,16866]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect81 : sectionOK thirdBlock81 185344 16775 16869 = true := by decide +kernel
private def thirdBlock82 : List ℕ := [16869,16874,16879,16880,16886,16892,16899,16905,16910,16913,16916,16922,16930,16938,16943,16946]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCorrect82 : sectionOK thirdBlock82 186368 16869 16954 = true := by decide +kernel
private def thirdSuffix82 := thirdBlock82
private theorem thirdValid82 : sectionOK thirdSuffix82 186368 16869 16954 = true :=
  thirdCorrect82
private def thirdSuffix81 := thirdBlock81 ++ thirdSuffix82
private theorem thirdValid81 : sectionOK thirdSuffix81 185344 16775 16954 = true :=
  section_append thirdBlock81 thirdSuffix82 _ _ _ _ thirdCorrect81 thirdValid82
private def thirdSuffix80 := thirdBlock80 ++ thirdSuffix81
private theorem thirdValid80 : sectionOK thirdSuffix80 184320 16690 16954 = true :=
  section_append thirdBlock80 thirdSuffix81 _ _ _ _ thirdCorrect80 thirdValid81
private def thirdSuffix79 := thirdBlock79 ++ thirdSuffix80
private theorem thirdValid79 : sectionOK thirdSuffix79 183296 16601 16954 = true :=
  section_append thirdBlock79 thirdSuffix80 _ _ _ _ thirdCorrect79 thirdValid80
private def thirdSuffix78 := thirdBlock78 ++ thirdSuffix79
private theorem thirdValid78 : sectionOK thirdSuffix78 182272 16519 16954 = true :=
  section_append thirdBlock78 thirdSuffix79 _ _ _ _ thirdCorrect78 thirdValid79
private def thirdSuffix77 := thirdBlock77 ++ thirdSuffix78
private theorem thirdValid77 : sectionOK thirdSuffix77 181248 16433 16954 = true :=
  section_append thirdBlock77 thirdSuffix78 _ _ _ _ thirdCorrect77 thirdValid78
private def thirdSuffix76 := thirdBlock76 ++ thirdSuffix77
private theorem thirdValid76 : sectionOK thirdSuffix76 180224 16357 16954 = true :=
  section_append thirdBlock76 thirdSuffix77 _ _ _ _ thirdCorrect76 thirdValid77
private def thirdSuffix75 := thirdBlock75 ++ thirdSuffix76
private theorem thirdValid75 : sectionOK thirdSuffix75 179200 16264 16954 = true :=
  section_append thirdBlock75 thirdSuffix76 _ _ _ _ thirdCorrect75 thirdValid76
private def thirdSuffix74 := thirdBlock74 ++ thirdSuffix75
private theorem thirdValid74 : sectionOK thirdSuffix74 178176 16173 16954 = true :=
  section_append thirdBlock74 thirdSuffix75 _ _ _ _ thirdCorrect74 thirdValid75
private def thirdSuffix73 := thirdBlock73 ++ thirdSuffix74
private theorem thirdValid73 : sectionOK thirdSuffix73 177152 16097 16954 = true :=
  section_append thirdBlock73 thirdSuffix74 _ _ _ _ thirdCorrect73 thirdValid74
private def thirdSuffix72 := thirdBlock72 ++ thirdSuffix73
private theorem thirdValid72 : sectionOK thirdSuffix72 176128 16003 16954 = true :=
  section_append thirdBlock72 thirdSuffix73 _ _ _ _ thirdCorrect72 thirdValid73
private def thirdSuffix71 := thirdBlock71 ++ thirdSuffix72
private theorem thirdValid71 : sectionOK thirdSuffix71 175104 15925 16954 = true :=
  section_append thirdBlock71 thirdSuffix72 _ _ _ _ thirdCorrect71 thirdValid72
private def thirdSuffix70 := thirdBlock70 ++ thirdSuffix71
private theorem thirdValid70 : sectionOK thirdSuffix70 174080 15843 16954 = true :=
  section_append thirdBlock70 thirdSuffix71 _ _ _ _ thirdCorrect70 thirdValid71
private def thirdSuffix69 := thirdBlock69 ++ thirdSuffix70
private theorem thirdValid69 : sectionOK thirdSuffix69 173056 15758 16954 = true :=
  section_append thirdBlock69 thirdSuffix70 _ _ _ _ thirdCorrect69 thirdValid70
private def thirdSuffix68 := thirdBlock68 ++ thirdSuffix69
private theorem thirdValid68 : sectionOK thirdSuffix68 172032 15670 16954 = true :=
  section_append thirdBlock68 thirdSuffix69 _ _ _ _ thirdCorrect68 thirdValid69
private def thirdSuffix67 := thirdBlock67 ++ thirdSuffix68
private theorem thirdValid67 : sectionOK thirdSuffix67 171008 15585 16954 = true :=
  section_append thirdBlock67 thirdSuffix68 _ _ _ _ thirdCorrect67 thirdValid68
private def thirdSuffix66 := thirdBlock66 ++ thirdSuffix67
private theorem thirdValid66 : sectionOK thirdSuffix66 169984 15495 16954 = true :=
  section_append thirdBlock66 thirdSuffix67 _ _ _ _ thirdCorrect66 thirdValid67
private def thirdSuffix65 := thirdBlock65 ++ thirdSuffix66
private theorem thirdValid65 : sectionOK thirdSuffix65 168960 15408 16954 = true :=
  section_append thirdBlock65 thirdSuffix66 _ _ _ _ thirdCorrect65 thirdValid66
private def thirdSuffix64 := thirdBlock64 ++ thirdSuffix65
private theorem thirdValid64 : sectionOK thirdSuffix64 167936 15334 16954 = true :=
  section_append thirdBlock64 thirdSuffix65 _ _ _ _ thirdCorrect64 thirdValid65
private def thirdSuffix63 := thirdBlock63 ++ thirdSuffix64
private theorem thirdValid63 : sectionOK thirdSuffix63 166912 15247 16954 = true :=
  section_append thirdBlock63 thirdSuffix64 _ _ _ _ thirdCorrect63 thirdValid64
private def thirdSuffix62 := thirdBlock62 ++ thirdSuffix63
private theorem thirdValid62 : sectionOK thirdSuffix62 165888 15167 16954 = true :=
  section_append thirdBlock62 thirdSuffix63 _ _ _ _ thirdCorrect62 thirdValid63
private def thirdSuffix61 := thirdBlock61 ++ thirdSuffix62
private theorem thirdValid61 : sectionOK thirdSuffix61 164864 15086 16954 = true :=
  section_append thirdBlock61 thirdSuffix62 _ _ _ _ thirdCorrect61 thirdValid62
private def thirdSuffix60 := thirdBlock60 ++ thirdSuffix61
private theorem thirdValid60 : sectionOK thirdSuffix60 163840 14999 16954 = true :=
  section_append thirdBlock60 thirdSuffix61 _ _ _ _ thirdCorrect60 thirdValid61
private def thirdSuffix59 := thirdBlock59 ++ thirdSuffix60
private theorem thirdValid59 : sectionOK thirdSuffix59 162816 14915 16954 = true :=
  section_append thirdBlock59 thirdSuffix60 _ _ _ _ thirdCorrect59 thirdValid60
private def thirdSuffix58 := thirdBlock58 ++ thirdSuffix59
private theorem thirdValid58 : sectionOK thirdSuffix58 161792 14835 16954 = true :=
  section_append thirdBlock58 thirdSuffix59 _ _ _ _ thirdCorrect58 thirdValid59
private def thirdSuffix57 := thirdBlock57 ++ thirdSuffix58
private theorem thirdValid57 : sectionOK thirdSuffix57 160768 14750 16954 = true :=
  section_append thirdBlock57 thirdSuffix58 _ _ _ _ thirdCorrect57 thirdValid58
private def thirdSuffix56 := thirdBlock56 ++ thirdSuffix57
private theorem thirdValid56 : sectionOK thirdSuffix56 159744 14662 16954 = true :=
  section_append thirdBlock56 thirdSuffix57 _ _ _ _ thirdCorrect56 thirdValid57
private def thirdSuffix55 := thirdBlock55 ++ thirdSuffix56
private theorem thirdValid55 : sectionOK thirdSuffix55 158720 14577 16954 = true :=
  section_append thirdBlock55 thirdSuffix56 _ _ _ _ thirdCorrect55 thirdValid56
private def thirdSuffix54 := thirdBlock54 ++ thirdSuffix55
private theorem thirdValid54 : sectionOK thirdSuffix54 157696 14497 16954 = true :=
  section_append thirdBlock54 thirdSuffix55 _ _ _ _ thirdCorrect54 thirdValid55
private def thirdSuffix53 := thirdBlock53 ++ thirdSuffix54
private theorem thirdValid53 : sectionOK thirdSuffix53 156672 14407 16954 = true :=
  section_append thirdBlock53 thirdSuffix54 _ _ _ _ thirdCorrect53 thirdValid54
private def thirdSuffix52 := thirdBlock52 ++ thirdSuffix53
private theorem thirdValid52 : sectionOK thirdSuffix52 155648 14327 16954 = true :=
  section_append thirdBlock52 thirdSuffix53 _ _ _ _ thirdCorrect52 thirdValid53
private def thirdSuffix51 := thirdBlock51 ++ thirdSuffix52
private theorem thirdValid51 : sectionOK thirdSuffix51 154624 14242 16954 = true :=
  section_append thirdBlock51 thirdSuffix52 _ _ _ _ thirdCorrect51 thirdValid52
private def thirdSuffix50 := thirdBlock50 ++ thirdSuffix51
private theorem thirdValid50 : sectionOK thirdSuffix50 153600 14159 16954 = true :=
  section_append thirdBlock50 thirdSuffix51 _ _ _ _ thirdCorrect50 thirdValid51
private def thirdSuffix49 := thirdBlock49 ++ thirdSuffix50
private theorem thirdValid49 : sectionOK thirdSuffix49 152576 14072 16954 = true :=
  section_append thirdBlock49 thirdSuffix50 _ _ _ _ thirdCorrect49 thirdValid50
private def thirdSuffix48 := thirdBlock48 ++ thirdSuffix49
private theorem thirdValid48 : sectionOK thirdSuffix48 151552 13982 16954 = true :=
  section_append thirdBlock48 thirdSuffix49 _ _ _ _ thirdCorrect48 thirdValid49
private def thirdSuffix47 := thirdBlock47 ++ thirdSuffix48
private theorem thirdValid47 : sectionOK thirdSuffix47 150528 13894 16954 = true :=
  section_append thirdBlock47 thirdSuffix48 _ _ _ _ thirdCorrect47 thirdValid48
private def thirdSuffix46 := thirdBlock46 ++ thirdSuffix47
private theorem thirdValid46 : sectionOK thirdSuffix46 149504 13807 16954 = true :=
  section_append thirdBlock46 thirdSuffix47 _ _ _ _ thirdCorrect46 thirdValid47
private def thirdSuffix45 := thirdBlock45 ++ thirdSuffix46
private theorem thirdValid45 : sectionOK thirdSuffix45 148480 13712 16954 = true :=
  section_append thirdBlock45 thirdSuffix46 _ _ _ _ thirdCorrect45 thirdValid46
private def thirdSuffix44 := thirdBlock44 ++ thirdSuffix45
private theorem thirdValid44 : sectionOK thirdSuffix44 147456 13631 16954 = true :=
  section_append thirdBlock44 thirdSuffix45 _ _ _ _ thirdCorrect44 thirdValid45
private def thirdSuffix43 := thirdBlock43 ++ thirdSuffix44
private theorem thirdValid43 : sectionOK thirdSuffix43 146432 13546 16954 = true :=
  section_append thirdBlock43 thirdSuffix44 _ _ _ _ thirdCorrect43 thirdValid44
private def thirdSuffix42 := thirdBlock42 ++ thirdSuffix43
private theorem thirdValid42 : sectionOK thirdSuffix42 145408 13452 16954 = true :=
  section_append thirdBlock42 thirdSuffix43 _ _ _ _ thirdCorrect42 thirdValid43
private def thirdSuffix41 := thirdBlock41 ++ thirdSuffix42
private theorem thirdValid41 : sectionOK thirdSuffix41 144384 13372 16954 = true :=
  section_append thirdBlock41 thirdSuffix42 _ _ _ _ thirdCorrect41 thirdValid42
private def thirdSuffix40 := thirdBlock40 ++ thirdSuffix41
private theorem thirdValid40 : sectionOK thirdSuffix40 143360 13289 16954 = true :=
  section_append thirdBlock40 thirdSuffix41 _ _ _ _ thirdCorrect40 thirdValid41
private def thirdSuffix39 := thirdBlock39 ++ thirdSuffix40
private theorem thirdValid39 : sectionOK thirdSuffix39 142336 13212 16954 = true :=
  section_append thirdBlock39 thirdSuffix40 _ _ _ _ thirdCorrect39 thirdValid40
private def thirdSuffix38 := thirdBlock38 ++ thirdSuffix39
private theorem thirdValid38 : sectionOK thirdSuffix38 141312 13125 16954 = true :=
  section_append thirdBlock38 thirdSuffix39 _ _ _ _ thirdCorrect38 thirdValid39
private def thirdSuffix37 := thirdBlock37 ++ thirdSuffix38
private theorem thirdValid37 : sectionOK thirdSuffix37 140288 13032 16954 = true :=
  section_append thirdBlock37 thirdSuffix38 _ _ _ _ thirdCorrect37 thirdValid38
private def thirdSuffix36 := thirdBlock36 ++ thirdSuffix37
private theorem thirdValid36 : sectionOK thirdSuffix36 139264 12941 16954 = true :=
  section_append thirdBlock36 thirdSuffix37 _ _ _ _ thirdCorrect36 thirdValid37
private def thirdSuffix35 := thirdBlock35 ++ thirdSuffix36
private theorem thirdValid35 : sectionOK thirdSuffix35 138240 12861 16954 = true :=
  section_append thirdBlock35 thirdSuffix36 _ _ _ _ thirdCorrect35 thirdValid36
private def thirdSuffix34 := thirdBlock34 ++ thirdSuffix35
private theorem thirdValid34 : sectionOK thirdSuffix34 137216 12777 16954 = true :=
  section_append thirdBlock34 thirdSuffix35 _ _ _ _ thirdCorrect34 thirdValid35
private def thirdSuffix33 := thirdBlock33 ++ thirdSuffix34
private theorem thirdValid33 : sectionOK thirdSuffix33 136192 12680 16954 = true :=
  section_append thirdBlock33 thirdSuffix34 _ _ _ _ thirdCorrect33 thirdValid34
private def thirdSuffix32 := thirdBlock32 ++ thirdSuffix33
private theorem thirdValid32 : sectionOK thirdSuffix32 135168 12589 16954 = true :=
  section_append thirdBlock32 thirdSuffix33 _ _ _ _ thirdCorrect32 thirdValid33
private def thirdSuffix31 := thirdBlock31 ++ thirdSuffix32
private theorem thirdValid31 : sectionOK thirdSuffix31 134144 12507 16954 = true :=
  section_append thirdBlock31 thirdSuffix32 _ _ _ _ thirdCorrect31 thirdValid32
private def thirdSuffix30 := thirdBlock30 ++ thirdSuffix31
private theorem thirdValid30 : sectionOK thirdSuffix30 133120 12425 16954 = true :=
  section_append thirdBlock30 thirdSuffix31 _ _ _ _ thirdCorrect30 thirdValid31
private def thirdSuffix29 := thirdBlock29 ++ thirdSuffix30
private theorem thirdValid29 : sectionOK thirdSuffix29 132096 12333 16954 = true :=
  section_append thirdBlock29 thirdSuffix30 _ _ _ _ thirdCorrect29 thirdValid30
private def thirdSuffix28 := thirdBlock28 ++ thirdSuffix29
private theorem thirdValid28 : sectionOK thirdSuffix28 131072 12251 16954 = true :=
  section_append thirdBlock28 thirdSuffix29 _ _ _ _ thirdCorrect28 thirdValid29
private def thirdSuffix27 := thirdBlock27 ++ thirdSuffix28
private theorem thirdValid27 : sectionOK thirdSuffix27 130048 12163 16954 = true :=
  section_append thirdBlock27 thirdSuffix28 _ _ _ _ thirdCorrect27 thirdValid28
private def thirdSuffix26 := thirdBlock26 ++ thirdSuffix27
private theorem thirdValid26 : sectionOK thirdSuffix26 129024 12079 16954 = true :=
  section_append thirdBlock26 thirdSuffix27 _ _ _ _ thirdCorrect26 thirdValid27
private def thirdSuffix25 := thirdBlock25 ++ thirdSuffix26
private theorem thirdValid25 : sectionOK thirdSuffix25 128000 11987 16954 = true :=
  section_append thirdBlock25 thirdSuffix26 _ _ _ _ thirdCorrect25 thirdValid26
private def thirdSuffix24 := thirdBlock24 ++ thirdSuffix25
private theorem thirdValid24 : sectionOK thirdSuffix24 126976 11900 16954 = true :=
  section_append thirdBlock24 thirdSuffix25 _ _ _ _ thirdCorrect24 thirdValid25
private def thirdSuffix23 := thirdBlock23 ++ thirdSuffix24
private theorem thirdValid23 : sectionOK thirdSuffix23 125952 11816 16954 = true :=
  section_append thirdBlock23 thirdSuffix24 _ _ _ _ thirdCorrect23 thirdValid24
private def thirdSuffix22 := thirdBlock22 ++ thirdSuffix23
private theorem thirdValid22 : sectionOK thirdSuffix22 124928 11729 16954 = true :=
  section_append thirdBlock22 thirdSuffix23 _ _ _ _ thirdCorrect22 thirdValid23
private def thirdSuffix21 := thirdBlock21 ++ thirdSuffix22
private theorem thirdValid21 : sectionOK thirdSuffix21 123904 11641 16954 = true :=
  section_append thirdBlock21 thirdSuffix22 _ _ _ _ thirdCorrect21 thirdValid22
private def thirdSuffix20 := thirdBlock20 ++ thirdSuffix21
private theorem thirdValid20 : sectionOK thirdSuffix20 122880 11554 16954 = true :=
  section_append thirdBlock20 thirdSuffix21 _ _ _ _ thirdCorrect20 thirdValid21
private def thirdSuffix19 := thirdBlock19 ++ thirdSuffix20
private theorem thirdValid19 : sectionOK thirdSuffix19 121856 11462 16954 = true :=
  section_append thirdBlock19 thirdSuffix20 _ _ _ _ thirdCorrect19 thirdValid20
private def thirdSuffix18 := thirdBlock18 ++ thirdSuffix19
private theorem thirdValid18 : sectionOK thirdSuffix18 120832 11371 16954 = true :=
  section_append thirdBlock18 thirdSuffix19 _ _ _ _ thirdCorrect18 thirdValid19
private def thirdSuffix17 := thirdBlock17 ++ thirdSuffix18
private theorem thirdValid17 : sectionOK thirdSuffix17 119808 11282 16954 = true :=
  section_append thirdBlock17 thirdSuffix18 _ _ _ _ thirdCorrect17 thirdValid18
private def thirdSuffix16 := thirdBlock16 ++ thirdSuffix17
private theorem thirdValid16 : sectionOK thirdSuffix16 118784 11196 16954 = true :=
  section_append thirdBlock16 thirdSuffix17 _ _ _ _ thirdCorrect16 thirdValid17
private def thirdSuffix15 := thirdBlock15 ++ thirdSuffix16
private theorem thirdValid15 : sectionOK thirdSuffix15 117760 11110 16954 = true :=
  section_append thirdBlock15 thirdSuffix16 _ _ _ _ thirdCorrect15 thirdValid16
private def thirdSuffix14 := thirdBlock14 ++ thirdSuffix15
private theorem thirdValid14 : sectionOK thirdSuffix14 116736 11021 16954 = true :=
  section_append thirdBlock14 thirdSuffix15 _ _ _ _ thirdCorrect14 thirdValid15
private def thirdSuffix13 := thirdBlock13 ++ thirdSuffix14
private theorem thirdValid13 : sectionOK thirdSuffix13 115712 10930 16954 = true :=
  section_append thirdBlock13 thirdSuffix14 _ _ _ _ thirdCorrect13 thirdValid14
private def thirdSuffix12 := thirdBlock12 ++ thirdSuffix13
private theorem thirdValid12 : sectionOK thirdSuffix12 114688 10846 16954 = true :=
  section_append thirdBlock12 thirdSuffix13 _ _ _ _ thirdCorrect12 thirdValid13
private def thirdSuffix11 := thirdBlock11 ++ thirdSuffix12
private theorem thirdValid11 : sectionOK thirdSuffix11 113664 10761 16954 = true :=
  section_append thirdBlock11 thirdSuffix12 _ _ _ _ thirdCorrect11 thirdValid12
private def thirdSuffix10 := thirdBlock10 ++ thirdSuffix11
private theorem thirdValid10 : sectionOK thirdSuffix10 112640 10674 16954 = true :=
  section_append thirdBlock10 thirdSuffix11 _ _ _ _ thirdCorrect10 thirdValid11
private def thirdSuffix9 := thirdBlock9 ++ thirdSuffix10
private theorem thirdValid9 : sectionOK thirdSuffix9 111616 10585 16954 = true :=
  section_append thirdBlock9 thirdSuffix10 _ _ _ _ thirdCorrect9 thirdValid10
private def thirdSuffix8 := thirdBlock8 ++ thirdSuffix9
private theorem thirdValid8 : sectionOK thirdSuffix8 110592 10499 16954 = true :=
  section_append thirdBlock8 thirdSuffix9 _ _ _ _ thirdCorrect8 thirdValid9
private def thirdSuffix7 := thirdBlock7 ++ thirdSuffix8
private theorem thirdValid7 : sectionOK thirdSuffix7 109568 10416 16954 = true :=
  section_append thirdBlock7 thirdSuffix8 _ _ _ _ thirdCorrect7 thirdValid8
private def thirdSuffix6 := thirdBlock6 ++ thirdSuffix7
private theorem thirdValid6 : sectionOK thirdSuffix6 108544 10324 16954 = true :=
  section_append thirdBlock6 thirdSuffix7 _ _ _ _ thirdCorrect6 thirdValid7
private def thirdSuffix5 := thirdBlock5 ++ thirdSuffix6
private theorem thirdValid5 : sectionOK thirdSuffix5 107520 10236 16954 = true :=
  section_append thirdBlock5 thirdSuffix6 _ _ _ _ thirdCorrect5 thirdValid6
private def thirdSuffix4 := thirdBlock4 ++ thirdSuffix5
private theorem thirdValid4 : sectionOK thirdSuffix4 106496 10151 16954 = true :=
  section_append thirdBlock4 thirdSuffix5 _ _ _ _ thirdCorrect4 thirdValid5
private def thirdSuffix3 := thirdBlock3 ++ thirdSuffix4
private theorem thirdValid3 : sectionOK thirdSuffix3 105472 10062 16954 = true :=
  section_append thirdBlock3 thirdSuffix4 _ _ _ _ thirdCorrect3 thirdValid4
private def thirdSuffix2 := thirdBlock2 ++ thirdSuffix3
private theorem thirdValid2 : sectionOK thirdSuffix2 104448 9971 16954 = true :=
  section_append thirdBlock2 thirdSuffix3 _ _ _ _ thirdCorrect2 thirdValid3
private def thirdSuffix1 := thirdBlock1 ++ thirdSuffix2
private theorem thirdValid1 : sectionOK thirdSuffix1 103424 9886 16954 = true :=
  section_append thirdBlock1 thirdSuffix2 _ _ _ _ thirdCorrect1 thirdValid2
private def thirdSuffix0 := thirdBlock0 ++ thirdSuffix1
private theorem thirdValid0 : sectionOK thirdSuffix0 102400 9805 16954 = true :=
  section_append thirdBlock0 thirdSuffix1 _ _ _ _ thirdCorrect0 thirdValid1
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperRankBoundary : Nat.count Nat.Prime 102400 = 9805 := by
  have v : wideRank 102399 = 9805 := by decide +kernel
  have h := wideRank_sound (z:=102399) (by decide)
  have comp : ¬ Nat.Prime 102399 := by norm_num
  rw [show (102400:ℕ) = 102399+1 by decide, Nat.count_succ, if_neg comp, ←h, v]

private def thirdRank (z : ℕ) := if z < 102400 then wideRank z else
  readRank thirdSuffix0 102400 ((z-102400)/64) ((z-102400)%64)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRank_sound {z : ℕ} (hz : z < 187392) : thirdRank z = Nat.count Nat.Prime z := by
  by_cases low : z < 102400
  · simpa [thirdRank, low] using (wideRank_sound low)
  · have len : thirdSuffix0.length = 1328 := by decide +kernel
    have bound : (z-102400)/64 < thirdSuffix0.length := by rw [len]; omega
    have ok : sectionOK thirdSuffix0 102400 (Nat.count Nat.Prime 102400) 16954 = true := by
      rw [upperRankBoundary]; exact thirdValid0
    have h := readRank_sound thirdSuffix0 102400 16954 ((z-102400)/64) ((z-102400)%64) ok bound
    have index : 102400 + ((z-102400)/64)*64 + (z-102400)%64 = z := by omega
    simpa only [thirdRank, if_neg low, index] using h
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
