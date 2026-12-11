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


private def rankFactor : ℕ := 0x72b20ce22e5616f923901a946b02b2ad0417882d9172d88c1940fec763b0cdf02ca5862cfa70e47fb8fd10615bf61187cd564a017355802212a526453e1fb9791014f070d77f8ff4dd54a6d1d58969293734e0b6bc22f3ceea788aa33be35eed4bdc1c8ceb94084399d98e13e69a2b9fa6c5583836a15798ba1a10edd81160a15662cdf587df6b816c570f9b11a466d1b4c328180f614e964f3a5ec61c3f2b759b21687a122f9faefc86fe69a3efd14829639596eb7f2de6eab6b444d06233d34d0651e6fed17db4d0025e58db7cad8824c3e93ed24df588a0a4530be2676e995f870172b9e765ec2886bce140000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem rankFactor_ok : rankFactor = Nat.factorial 320 := by decide +kernel

private def smallPrimeFlag (n : ℕ) : Bool :=
  if n ≤ 230 then decide n.Prime else if n ≤ 53360 then n.gcd (Nat.factorial 230) == 1 else if n ≤ 102400 then n.gcd rankFactor == 1 else decide n.Prime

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
  · by_cases upper : n ≤ 102400
    · simp only [smallPrimeFlag, if_neg little, if_neg range, if_pos upper, rankFactor_ok, beq_iff_eq]
      constructor
      · intro cop
        by_contra composite
        have hp := Nat.minFac_prime (by omega : n ≠ 1)
        have square := Nat.minFac_sq_le_self (by omega : 0 < n) composite
        have lim : n.minFac ≤ 320 := (Nat.le_sqrt'.mpr (square.trans upper)).trans (by decide +kernel : Nat.sqrt 102400 ≤ 320)
        have one := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos lim)
        rw [cop] at one
        exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 1) one)) hp.one_lt
      · intro hp
        exact hp.coprime_iff_not_dvd.mpr (fun dvd => (by omega : ¬ n ≤ 320) (hp.dvd_factorial.mp dvd))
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid52 : sectionOK suffix52 53248 5432 5432 = true := rfl
private def suffix51 := block51 ++ suffix52
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid51 : sectionOK suffix51 52224 5339 5432 = true :=
  section_append block51 suffix52 _ _ _ _ correct51 suffixValid52
private def suffix50 := block50 ++ suffix51
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid50 : sectionOK suffix50 51200 5239 5432 = true :=
  section_append block50 suffix51 _ _ _ _ correct50 suffixValid51
private def suffix49 := block49 ++ suffix50
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid49 : sectionOK suffix49 50176 5152 5432 = true :=
  section_append block49 suffix50 _ _ _ _ correct49 suffixValid50
private def suffix48 := block48 ++ suffix49
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid48 : sectionOK suffix48 49152 5051 5432 = true :=
  section_append block48 suffix49 _ _ _ _ correct48 suffixValid49
private def suffix47 := block47 ++ suffix48
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid47 : sectionOK suffix47 48128 4956 5432 = true :=
  section_append block47 suffix48 _ _ _ _ correct47 suffixValid48
private def suffix46 := block46 ++ suffix47
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid46 : sectionOK suffix46 47104 4858 5432 = true :=
  section_append block46 suffix47 _ _ _ _ correct46 suffixValid47
private def suffix45 := block45 ++ suffix46
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid45 : sectionOK suffix45 46080 4767 5432 = true :=
  section_append block45 suffix46 _ _ _ _ correct45 suffixValid46
private def suffix44 := block44 ++ suffix45
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid44 : sectionOK suffix44 45056 4678 5432 = true :=
  section_append block44 suffix45 _ _ _ _ correct44 suffixValid45
private def suffix43 := block43 ++ suffix44
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid43 : sectionOK suffix43 44032 4583 5432 = true :=
  section_append block43 suffix44 _ _ _ _ correct43 suffixValid44
private def suffix42 := block42 ++ suffix43
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid42 : sectionOK suffix42 43008 4495 5432 = true :=
  section_append block42 suffix43 _ _ _ _ correct42 suffixValid43
private def suffix41 := block41 ++ suffix42
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid41 : sectionOK suffix41 41984 4391 5432 = true :=
  section_append block41 suffix42 _ _ _ _ correct41 suffixValid42
private def suffix40 := block40 ++ suffix41
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid40 : sectionOK suffix40 40960 4288 5432 = true :=
  section_append block40 suffix41 _ _ _ _ correct40 suffixValid41
private def suffix39 := block39 ++ suffix40
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid39 : sectionOK suffix39 39936 4197 5432 = true :=
  section_append block39 suffix40 _ _ _ _ correct39 suffixValid40
private def suffix38 := block38 ++ suffix39
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid38 : sectionOK suffix38 38912 4098 5432 = true :=
  section_append block38 suffix39 _ _ _ _ correct38 suffixValid39
private def suffix37 := block37 ++ suffix38
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid37 : sectionOK suffix37 37888 4006 5432 = true :=
  section_append block37 suffix38 _ _ _ _ correct37 suffixValid38
private def suffix36 := block36 ++ suffix37
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid36 : sectionOK suffix36 36864 3908 5432 = true :=
  section_append block36 suffix37 _ _ _ _ correct36 suffixValid37
private def suffix35 := block35 ++ suffix36
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid35 : sectionOK suffix35 35840 3808 5432 = true :=
  section_append block35 suffix36 _ _ _ _ correct35 suffixValid36
private def suffix34 := block34 ++ suffix35
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid34 : sectionOK suffix34 34816 3716 5432 = true :=
  section_append block34 suffix35 _ _ _ _ correct34 suffixValid35
private def suffix33 := block33 ++ suffix34
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid33 : sectionOK suffix33 33792 3619 5432 = true :=
  section_append block33 suffix34 _ _ _ _ correct33 suffixValid34
private def suffix32 := block32 ++ suffix33
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid32 : sectionOK suffix32 32768 3512 5432 = true :=
  section_append block32 suffix33 _ _ _ _ correct32 suffixValid33
private def suffix31 := block31 ++ suffix32
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid31 : sectionOK suffix31 31744 3414 5432 = true :=
  section_append block31 suffix32 _ _ _ _ correct31 suffixValid32
private def suffix30 := block30 ++ suffix31
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid30 : sectionOK suffix30 30720 3314 5432 = true :=
  section_append block30 suffix31 _ _ _ _ correct30 suffixValid31
private def suffix29 := block29 ++ suffix30
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid29 : sectionOK suffix29 29696 3221 5432 = true :=
  section_append block29 suffix30 _ _ _ _ correct29 suffixValid30
private def suffix28 := block28 ++ suffix29
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid28 : sectionOK suffix28 28672 3124 5432 = true :=
  section_append block28 suffix29 _ _ _ _ correct28 suffixValid29
private def suffix27 := block27 ++ suffix28
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid27 : sectionOK suffix27 27648 3016 5432 = true :=
  section_append block27 suffix28 _ _ _ _ correct27 suffixValid28
private def suffix26 := block26 ++ suffix27
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid26 : sectionOK suffix26 26624 2918 5432 = true :=
  section_append block26 suffix27 _ _ _ _ correct26 suffixValid27
private def suffix25 := block25 ++ suffix26
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid25 : sectionOK suffix25 25600 2818 5432 = true :=
  section_append block25 suffix26 _ _ _ _ correct25 suffixValid26
private def suffix24 := block24 ++ suffix25
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid24 : sectionOK suffix24 24576 2725 5432 = true :=
  section_append block24 suffix25 _ _ _ _ correct24 suffixValid25
private def suffix23 := block23 ++ suffix24
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid23 : sectionOK suffix23 23552 2618 5432 = true :=
  section_append block23 suffix24 _ _ _ _ correct23 suffixValid24
private def suffix22 := block22 ++ suffix23
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid22 : sectionOK suffix22 22528 2517 5432 = true :=
  section_append block22 suffix23 _ _ _ _ correct22 suffixValid23
private def suffix21 := block21 ++ suffix22
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid21 : sectionOK suffix21 21504 2413 5432 = true :=
  section_append block21 suffix22 _ _ _ _ correct21 suffixValid22
private def suffix20 := block20 ++ suffix21
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid20 : sectionOK suffix20 20480 2312 5432 = true :=
  section_append block20 suffix21 _ _ _ _ correct20 suffixValid21
private def suffix19 := block19 ++ suffix20
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid19 : sectionOK suffix19 19456 2205 5432 = true :=
  section_append block19 suffix20 _ _ _ _ correct19 suffixValid20
private def suffix18 := block18 ++ suffix19
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid18 : sectionOK suffix18 18432 2110 5432 = true :=
  section_append block18 suffix19 _ _ _ _ correct18 suffixValid19
private def suffix17 := block17 ++ suffix18
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid17 : sectionOK suffix17 17408 2002 5432 = true :=
  section_append block17 suffix18 _ _ _ _ correct17 suffixValid18
private def suffix16 := block16 ++ suffix17
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid16 : sectionOK suffix16 16384 1900 5432 = true :=
  section_append block16 suffix17 _ _ _ _ correct16 suffixValid17
private def suffix15 := block15 ++ suffix16
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid15 : sectionOK suffix15 15360 1794 5432 = true :=
  section_append block15 suffix16 _ _ _ _ correct15 suffixValid16
private def suffix14 := block14 ++ suffix15
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid14 : sectionOK suffix14 14336 1681 5432 = true :=
  section_append block14 suffix15 _ _ _ _ correct14 suffixValid15
private def suffix13 := block13 ++ suffix14
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid13 : sectionOK suffix13 13312 1580 5432 = true :=
  section_append block13 suffix14 _ _ _ _ correct13 suffixValid14
private def suffix12 := block12 ++ suffix13
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid12 : sectionOK suffix12 12288 1469 5432 = true :=
  section_append block12 suffix13 _ _ _ _ correct12 suffixValid13
private def suffix11 := block11 ++ suffix12
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid11 : sectionOK suffix11 11264 1362 5432 = true :=
  section_append block11 suffix12 _ _ _ _ correct11 suffixValid12
private def suffix10 := block10 ++ suffix11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid10 : sectionOK suffix10 10240 1254 5432 = true :=
  section_append block10 suffix11 _ _ _ _ correct10 suffixValid11
private def suffix9 := block9 ++ suffix10
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid9 : sectionOK suffix9 9216 1142 5432 = true :=
  section_append block9 suffix10 _ _ _ _ correct9 suffixValid10
private def suffix8 := block8 ++ suffix9
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid8 : sectionOK suffix8 8192 1028 5432 = true :=
  section_append block8 suffix9 _ _ _ _ correct8 suffixValid9
private def suffix7 := block7 ++ suffix8
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid7 : sectionOK suffix7 7168 916 5432 = true :=
  section_append block7 suffix8 _ _ _ _ correct7 suffixValid8
private def suffix6 := block6 ++ suffix7
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid6 : sectionOK suffix6 6144 801 5432 = true :=
  section_append block6 suffix7 _ _ _ _ correct6 suffixValid7
private def suffix5 := block5 ++ suffix6
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid5 : sectionOK suffix5 5120 685 5432 = true :=
  section_append block5 suffix6 _ _ _ _ correct5 suffixValid6
private def suffix4 := block4 ++ suffix5
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid4 : sectionOK suffix4 4096 564 5432 = true :=
  section_append block4 suffix5 _ _ _ _ correct4 suffixValid5
private def suffix3 := block3 ++ suffix4
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid3 : sectionOK suffix3 3072 439 5432 = true :=
  section_append block3 suffix4 _ _ _ _ correct3 suffixValid4
private def suffix2 := block2 ++ suffix3
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid2 : sectionOK suffix2 2048 309 5432 = true :=
  section_append block2 suffix3 _ _ _ _ correct2 suffixValid3
private def suffix1 := block1 ++ suffix2
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem suffixValid1 : sectionOK suffix1 1024 172 5432 = true :=
  section_append block1 suffix2 _ _ _ _ correct1 suffixValid2
private def suffix0 := block0 ++ suffix1
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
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
private theorem batchStart : pairedTerms tabRank 12251548 231 0 = 0 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part0_0 : pairedTerms tabRank 12251548 231 8 = 5320 :=
  pairedTerms_join (a:=0) (b:=8) (left:=0) (right:=5320) batchStart (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part0_8 : pairedTerms tabRank 12251548 231 16 = 15668 :=
  pairedTerms_join (a:=8) (b:=8) (left:=5320) (right:=10348) part0_0 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part0_16 : pairedTerms tabRank 12251548 231 24 = 20634 :=
  pairedTerms_join (a:=16) (b:=8) (left:=15668) (right:=4966) part0_8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part0_24 : pairedTerms tabRank 12251548 231 32 = 25494 :=
  pairedTerms_join (a:=24) (b:=8) (left:=20634) (right:=4860) part0_16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part0_32 : pairedTerms tabRank 12251548 231 40 = 34917 :=
  pairedTerms_join (a:=32) (b:=8) (left:=25494) (right:=9423) part0_24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part0_40 : pairedTerms tabRank 12251548 231 48 = 44097 :=
  pairedTerms_join (a:=40) (b:=8) (left:=34917) (right:=9180) part0_32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part0_48 : pairedTerms tabRank 12251548 231 56 = 53038 :=
  pairedTerms_join (a:=48) (b:=8) (left:=44097) (right:=8941) part0_40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch0 : pairedTerms tabRank 12251548 231 64 = 57349 :=
  pairedTerms_join (a:=56) (b:=8) (left:=53038) (right:=4311) part0_48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part1_0 : pairedTerms tabRank 12251548 231 72 = 57349 :=
  pairedTerms_join (a:=64) (b:=8) (left:=57349) (right:=0) batch0 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part1_8 : pairedTerms tabRank 12251548 231 80 = 61483 :=
  pairedTerms_join (a:=72) (b:=8) (left:=57349) (right:=4134) part1_0 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part1_16 : pairedTerms tabRank 12251548 231 88 = 73629 :=
  pairedTerms_join (a:=80) (b:=8) (left:=61483) (right:=12146) part1_8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part1_24 : pairedTerms tabRank 12251548 231 96 = 73629 :=
  pairedTerms_join (a:=88) (b:=8) (left:=73629) (right:=0) part1_16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part1_32 : pairedTerms tabRank 12251548 231 104 = 77488 :=
  pairedTerms_join (a:=96) (b:=8) (left:=73629) (right:=3859) part1_24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part1_40 : pairedTerms tabRank 12251548 231 112 = 81279 :=
  pairedTerms_join (a:=104) (b:=8) (left:=77488) (right:=3791) part1_32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part1_48 : pairedTerms tabRank 12251548 231 120 = 88644 :=
  pairedTerms_join (a:=112) (b:=8) (left:=81279) (right:=7365) part1_40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch1 : pairedTerms tabRank 12251548 231 128 = 92281 :=
  pairedTerms_join (a:=120) (b:=8) (left:=88644) (right:=3637) part1_48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part2_0 : pairedTerms tabRank 12251548 231 136 = 95855 :=
  pairedTerms_join (a:=128) (b:=8) (left:=92281) (right:=3574) batch1 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part2_8 : pairedTerms tabRank 12251548 231 144 = 102808 :=
  pairedTerms_join (a:=136) (b:=8) (left:=95855) (right:=6953) part2_0 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part2_16 : pairedTerms tabRank 12251548 231 152 = 106201 :=
  pairedTerms_join (a:=144) (b:=8) (left:=102808) (right:=3393) part2_8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part2_24 : pairedTerms tabRank 12251548 231 160 = 112870 :=
  pairedTerms_join (a:=152) (b:=8) (left:=106201) (right:=6669) part2_16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part2_32 : pairedTerms tabRank 12251548 231 168 = 116121 :=
  pairedTerms_join (a:=160) (b:=8) (left:=112870) (right:=3251) part2_24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part2_40 : pairedTerms tabRank 12251548 231 176 = 119340 :=
  pairedTerms_join (a:=168) (b:=8) (left:=116121) (right:=3219) part2_32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part2_48 : pairedTerms tabRank 12251548 231 184 = 122503 :=
  pairedTerms_join (a:=176) (b:=8) (left:=119340) (right:=3163) part2_40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch2 : pairedTerms tabRank 12251548 231 192 = 128683 :=
  pairedTerms_join (a:=184) (b:=8) (left:=122503) (right:=6180) part2_48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part3_0 : pairedTerms tabRank 12251548 231 200 = 128683 :=
  pairedTerms_join (a:=192) (b:=8) (left:=128683) (right:=0) batch2 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part3_8 : pairedTerms tabRank 12251548 231 208 = 134691 :=
  pairedTerms_join (a:=200) (b:=8) (left:=128683) (right:=6008) part3_0 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part3_16 : pairedTerms tabRank 12251548 231 216 = 140584 :=
  pairedTerms_join (a:=208) (b:=8) (left:=134691) (right:=5893) part3_8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part3_24 : pairedTerms tabRank 12251548 231 224 = 143486 :=
  pairedTerms_join (a:=216) (b:=8) (left:=140584) (right:=2902) part3_16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part3_32 : pairedTerms tabRank 12251548 231 232 = 149167 :=
  pairedTerms_join (a:=224) (b:=8) (left:=143486) (right:=5681) part3_24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part3_40 : pairedTerms tabRank 12251548 231 240 = 154777 :=
  pairedTerms_join (a:=232) (b:=8) (left:=149167) (right:=5610) part3_32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part3_48 : pairedTerms tabRank 12251548 231 248 = 154777 :=
  pairedTerms_join (a:=240) (b:=8) (left:=154777) (right:=0) part3_40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch3 : pairedTerms tabRank 12251548 231 256 = 157501 :=
  pairedTerms_join (a:=248) (b:=8) (left:=154777) (right:=2724) part3_48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch4 : pairedTerms tabRank 12251548 231 320 = 180531 :=
  pairedTerms_join (a:=256) (b:=64) (left:=157501) (right:=23030) batch3 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch5 : pairedTerms tabRank 12251548 231 384 = 205307 :=
  pairedTerms_join (a:=320) (b:=64) (left:=180531) (right:=24776) batch4 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch6 : pairedTerms tabRank 12251548 231 448 = 227737 :=
  pairedTerms_join (a:=384) (b:=64) (left:=205307) (right:=22430) batch5 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part7_0 : pairedTerms tabRank 12251548 231 456 = 229670 :=
  pairedTerms_join (a:=448) (b:=8) (left:=227737) (right:=1933) batch6 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part7_8 : pairedTerms tabRank 12251548 231 464 = 231581 :=
  pairedTerms_join (a:=456) (b:=8) (left:=229670) (right:=1911) part7_0 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part7_16 : pairedTerms tabRank 12251548 231 472 = 233466 :=
  pairedTerms_join (a:=464) (b:=8) (left:=231581) (right:=1885) part7_8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part7_24 : pairedTerms tabRank 12251548 231 480 = 235326 :=
  pairedTerms_join (a:=472) (b:=8) (left:=233466) (right:=1860) part7_16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part7_32 : pairedTerms tabRank 12251548 231 488 = 235326 :=
  pairedTerms_join (a:=480) (b:=8) (left:=235326) (right:=0) part7_24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part7_40 : pairedTerms tabRank 12251548 231 496 = 237164 :=
  pairedTerms_join (a:=488) (b:=8) (left:=235326) (right:=1838) part7_32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part7_48 : pairedTerms tabRank 12251548 231 504 = 240784 :=
  pairedTerms_join (a:=496) (b:=8) (left:=237164) (right:=3620) part7_40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch7 : pairedTerms tabRank 12251548 231 512 = 242573 :=
  pairedTerms_join (a:=504) (b:=8) (left:=240784) (right:=1789) part7_48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part8_0 : pairedTerms tabRank 12251548 231 520 = 244353 :=
  pairedTerms_join (a:=512) (b:=8) (left:=242573) (right:=1780) batch7 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part8_8 : pairedTerms tabRank 12251548 231 528 = 247860 :=
  pairedTerms_join (a:=520) (b:=8) (left:=244353) (right:=3507) part8_0 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part8_16 : pairedTerms tabRank 12251548 231 536 = 249600 :=
  pairedTerms_join (a:=528) (b:=8) (left:=247860) (right:=1740) part8_8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part8_24 : pairedTerms tabRank 12251548 231 544 = 253033 :=
  pairedTerms_join (a:=536) (b:=8) (left:=249600) (right:=3433) part8_16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part8_32 : pairedTerms tabRank 12251548 231 552 = 253033 :=
  pairedTerms_join (a:=544) (b:=8) (left:=253033) (right:=0) part8_24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part8_40 : pairedTerms tabRank 12251548 231 560 = 254711 :=
  pairedTerms_join (a:=552) (b:=8) (left:=253033) (right:=1678) part8_32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part8_48 : pairedTerms tabRank 12251548 231 568 = 256368 :=
  pairedTerms_join (a:=560) (b:=8) (left:=254711) (right:=1657) part8_40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch8 : pairedTerms tabRank 12251548 231 576 = 256368 :=
  pairedTerms_join (a:=568) (b:=8) (left:=256368) (right:=0) part8_48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part9_0 : pairedTerms tabRank 12251548 231 584 = 259622 :=
  pairedTerms_join (a:=576) (b:=8) (left:=256368) (right:=3254) batch8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part9_8 : pairedTerms tabRank 12251548 231 592 = 261227 :=
  pairedTerms_join (a:=584) (b:=8) (left:=259622) (right:=1605) part9_0 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part9_16 : pairedTerms tabRank 12251548 231 600 = 266007 :=
  pairedTerms_join (a:=592) (b:=8) (left:=261227) (right:=4780) part9_8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part9_24 : pairedTerms tabRank 12251548 231 608 = 266007 :=
  pairedTerms_join (a:=600) (b:=8) (left:=266007) (right:=0) part9_16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part9_32 : pairedTerms tabRank 12251548 231 616 = 267572 :=
  pairedTerms_join (a:=608) (b:=8) (left:=266007) (right:=1565) part9_24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part9_40 : pairedTerms tabRank 12251548 231 624 = 269109 :=
  pairedTerms_join (a:=616) (b:=8) (left:=267572) (right:=1537) part9_32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part9_48 : pairedTerms tabRank 12251548 231 632 = 272166 :=
  pairedTerms_join (a:=624) (b:=8) (left:=269109) (right:=3057) part9_40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch9 : pairedTerms tabRank 12251548 231 640 = 273686 :=
  pairedTerms_join (a:=632) (b:=8) (left:=272166) (right:=1520) part9_48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part10_0 : pairedTerms tabRank 12251548 231 648 = 275186 :=
  pairedTerms_join (a:=640) (b:=8) (left:=273686) (right:=1500) batch9 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part10_8 : pairedTerms tabRank 12251548 231 656 = 278164 :=
  pairedTerms_join (a:=648) (b:=8) (left:=275186) (right:=2978) part10_0 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part10_16 : pairedTerms tabRank 12251548 231 664 = 279644 :=
  pairedTerms_join (a:=656) (b:=8) (left:=278164) (right:=1480) part10_8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part10_24 : pairedTerms tabRank 12251548 231 672 = 279644 :=
  pairedTerms_join (a:=664) (b:=8) (left:=279644) (right:=0) part10_16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part10_32 : pairedTerms tabRank 12251548 231 680 = 281090 :=
  pairedTerms_join (a:=672) (b:=8) (left:=279644) (right:=1446) part10_24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part10_40 : pairedTerms tabRank 12251548 231 688 = 282528 :=
  pairedTerms_join (a:=680) (b:=8) (left:=281090) (right:=1438) part10_32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part10_48 : pairedTerms tabRank 12251548 231 696 = 283955 :=
  pairedTerms_join (a:=688) (b:=8) (left:=282528) (right:=1427) part10_40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch10 : pairedTerms tabRank 12251548 231 704 = 285368 :=
  pairedTerms_join (a:=696) (b:=8) (left:=283955) (right:=1413) part10_48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part11_0 : pairedTerms tabRank 12251548 231 712 = 288158 :=
  pairedTerms_join (a:=704) (b:=8) (left:=285368) (right:=2790) batch10 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part11_8 : pairedTerms tabRank 12251548 231 720 = 289538 :=
  pairedTerms_join (a:=712) (b:=8) (left:=288158) (right:=1380) part11_0 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part11_16 : pairedTerms tabRank 12251548 231 728 = 290909 :=
  pairedTerms_join (a:=720) (b:=8) (left:=289538) (right:=1371) part11_8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part11_24 : pairedTerms tabRank 12251548 231 736 = 290909 :=
  pairedTerms_join (a:=728) (b:=8) (left:=290909) (right:=0) part11_16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part11_32 : pairedTerms tabRank 12251548 231 744 = 293604 :=
  pairedTerms_join (a:=736) (b:=8) (left:=290909) (right:=2695) part11_24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part11_40 : pairedTerms tabRank 12251548 231 752 = 294937 :=
  pairedTerms_join (a:=744) (b:=8) (left:=293604) (right:=1333) part11_32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part11_48 : pairedTerms tabRank 12251548 231 760 = 296259 :=
  pairedTerms_join (a:=752) (b:=8) (left:=294937) (right:=1322) part11_40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch11 : pairedTerms tabRank 12251548 231 768 = 298870 :=
  pairedTerms_join (a:=760) (b:=8) (left:=296259) (right:=2611) part11_48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part12_0 : pairedTerms tabRank 12251548 231 776 = 298870 :=
  pairedTerms_join (a:=768) (b:=8) (left:=298870) (right:=0) batch11 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part12_8 : pairedTerms tabRank 12251548 231 784 = 301431 :=
  pairedTerms_join (a:=776) (b:=8) (left:=298870) (right:=2561) part12_0 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part12_16 : pairedTerms tabRank 12251548 231 792 = 303968 :=
  pairedTerms_join (a:=784) (b:=8) (left:=301431) (right:=2537) part12_8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part12_24 : pairedTerms tabRank 12251548 231 800 = 303968 :=
  pairedTerms_join (a:=792) (b:=8) (left:=303968) (right:=0) part12_16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part12_32 : pairedTerms tabRank 12251548 231 808 = 306467 :=
  pairedTerms_join (a:=800) (b:=8) (left:=303968) (right:=2499) part12_24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part12_40 : pairedTerms tabRank 12251548 231 816 = 307706 :=
  pairedTerms_join (a:=808) (b:=8) (left:=306467) (right:=1239) part12_32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem part12_48 : pairedTerms tabRank 12251548 231 824 = 310156 :=
  pairedTerms_join (a:=816) (b:=8) (left:=307706) (right:=2450) part12_40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12 : pairedTerms tabRank 12251548 231 832 = 311369 :=
  pairedTerms_join (a:=824) (b:=8) (left:=310156) (right:=1213) part12_48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch13 : pairedTerms tabRank 12251548 231 896 = 323082 :=
  pairedTerms_join (a:=832) (b:=64) (left:=311369) (right:=11713) batch12 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch14 : pairedTerms tabRank 12251548 231 960 = 330762 :=
  pairedTerms_join (a:=896) (b:=64) (left:=323082) (right:=7680) batch13 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch15 : pairedTerms tabRank 12251548 231 1024 = 340073 :=
  pairedTerms_join (a:=960) (b:=64) (left:=330762) (right:=9311) batch14 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch16 : pairedTerms tabRank 12251548 231 1088 = 349743 :=
  pairedTerms_join (a:=1024) (b:=64) (left:=340073) (right:=9670) batch15 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch17 : pairedTerms tabRank 12251548 231 1152 = 356111 :=
  pairedTerms_join (a:=1088) (b:=64) (left:=349743) (right:=6368) batch16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch18 : pairedTerms tabRank 12251548 231 1216 = 362054 :=
  pairedTerms_join (a:=1152) (b:=64) (left:=356111) (right:=5943) batch17 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch19 : pairedTerms tabRank 12251548 231 1280 = 370946 :=
  pairedTerms_join (a:=1216) (b:=64) (left:=362054) (right:=8892) batch18 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch20 : pairedTerms tabRank 12251548 231 1344 = 377762 :=
  pairedTerms_join (a:=1280) (b:=64) (left:=370946) (right:=6816) batch19 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch21 : pairedTerms tabRank 12251548 231 1408 = 385607 :=
  pairedTerms_join (a:=1344) (b:=64) (left:=377762) (right:=7845) batch20 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch22 : pairedTerms tabRank 12251548 231 1472 = 390288 :=
  pairedTerms_join (a:=1408) (b:=64) (left:=385607) (right:=4681) batch21 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch23 : pairedTerms tabRank 12251548 231 1536 = 395375 :=
  pairedTerms_join (a:=1472) (b:=64) (left:=390288) (right:=5087) batch22 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch24 : pairedTerms tabRank 12251548 231 1600 = 399582 :=
  pairedTerms_join (a:=1536) (b:=64) (left:=395375) (right:=4207) batch23 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch25 : pairedTerms tabRank 12251548 231 1664 = 404649 :=
  pairedTerms_join (a:=1600) (b:=64) (left:=399582) (right:=5067) batch24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch26 : pairedTerms tabRank 12251548 231 1728 = 408388 :=
  pairedTerms_join (a:=1664) (b:=64) (left:=404649) (right:=3739) batch25 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch27 : pairedTerms tabRank 12251548 231 1792 = 412876 :=
  pairedTerms_join (a:=1728) (b:=64) (left:=408388) (right:=4488) batch26 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch28 : pairedTerms tabRank 12251548 231 1856 = 416646 :=
  pairedTerms_join (a:=1792) (b:=64) (left:=412876) (right:=3770) batch27 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch29 : pairedTerms tabRank 12251548 231 1920 = 421064 :=
  pairedTerms_join (a:=1856) (b:=64) (left:=416646) (right:=4418) batch28 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch30 : pairedTerms tabRank 12251548 231 1984 = 423536 :=
  pairedTerms_join (a:=1920) (b:=64) (left:=421064) (right:=2472) batch29 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch31 : pairedTerms tabRank 12251548 231 2048 = 426614 :=
  pairedTerms_join (a:=1984) (b:=64) (left:=423536) (right:=3078) batch30 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch32 : pairedTerms tabRank 12251548 231 2112 = 429859 :=
  pairedTerms_join (a:=2048) (b:=64) (left:=426614) (right:=3245) batch31 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch33 : pairedTerms tabRank 12251548 231 2176 = 433219 :=
  pairedTerms_join (a:=2112) (b:=64) (left:=429859) (right:=3360) batch32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch34 : pairedTerms tabRank 12251548 231 2240 = 435712 :=
  pairedTerms_join (a:=2176) (b:=64) (left:=433219) (right:=2493) batch33 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch35 : pairedTerms tabRank 12251548 231 2304 = 437154 :=
  pairedTerms_join (a:=2240) (b:=64) (left:=435712) (right:=1442) batch34 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch36 : pairedTerms tabRank 12251548 231 2368 = 439315 :=
  pairedTerms_join (a:=2304) (b:=64) (left:=437154) (right:=2161) batch35 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch37 : pairedTerms tabRank 12251548 231 2432 = 441046 :=
  pairedTerms_join (a:=2368) (b:=64) (left:=439315) (right:=1731) batch36 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch38 : pairedTerms tabRank 12251548 231 2496 = 443756 :=
  pairedTerms_join (a:=2432) (b:=64) (left:=441046) (right:=2710) batch37 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch39 : pairedTerms tabRank 12251548 231 2560 = 445386 :=
  pairedTerms_join (a:=2496) (b:=64) (left:=443756) (right:=1630) batch38 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch40 : pairedTerms tabRank 12251548 231 2624 = 447045 :=
  pairedTerms_join (a:=2560) (b:=64) (left:=445386) (right:=1659) batch39 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch41 : pairedTerms tabRank 12251548 231 2688 = 448352 :=
  pairedTerms_join (a:=2624) (b:=64) (left:=447045) (right:=1307) batch40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch42 : pairedTerms tabRank 12251548 231 2752 = 449365 :=
  pairedTerms_join (a:=2688) (b:=64) (left:=448352) (right:=1013) batch41 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch43 : pairedTerms tabRank 12251548 231 2816 = 450258 :=
  pairedTerms_join (a:=2752) (b:=64) (left:=449365) (right:=893) batch42 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch44 : pairedTerms tabRank 12251548 231 2880 = 451032 :=
  pairedTerms_join (a:=2816) (b:=64) (left:=450258) (right:=774) batch43 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch45 : pairedTerms tabRank 12251548 231 2944 = 451594 :=
  pairedTerms_join (a:=2880) (b:=64) (left:=451032) (right:=562) batch44 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch46 : pairedTerms tabRank 12251548 231 3008 = 452217 :=
  pairedTerms_join (a:=2944) (b:=64) (left:=451594) (right:=623) batch45 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch47 : pairedTerms tabRank 12251548 231 3072 = 452647 :=
  pairedTerms_join (a:=3008) (b:=64) (left:=452217) (right:=430) batch46 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch48 : pairedTerms tabRank 12251548 231 3136 = 453094 :=
  pairedTerms_join (a:=3072) (b:=64) (left:=452647) (right:=447) batch47 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch49 : pairedTerms tabRank 12251548 231 3200 = 453265 :=
  pairedTerms_join (a:=3136) (b:=64) (left:=453094) (right:=171) batch48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch50 : pairedTerms tabRank 12251548 231 3264 = 453354 :=
  pairedTerms_join (a:=3200) (b:=64) (left:=453265) (right:=89) batch49 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch51 : pairedTerms tabRank 12251548 231 3270 = 453355 :=
  pairedTerms_join (a:=3264) (b:=6) (left:=453354) (right:=1) batch50 (by decide +kernel) (by decide)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid47 : sectionOK upperSuffix47 101376 9708 9805 = true := upperCorrect47
private def upperSuffix46 := upperBlock46 ++ upperSuffix47
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid46 : sectionOK upperSuffix46 100352 9618 9805 = true :=
  section_append upperBlock46 upperSuffix47 _ _ _ _ upperCorrect46 upperValid47
private def upperSuffix45 := upperBlock45 ++ upperSuffix46
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid45 : sectionOK upperSuffix45 99328 9533 9805 = true :=
  section_append upperBlock45 upperSuffix46 _ _ _ _ upperCorrect45 upperValid46
private def upperSuffix44 := upperBlock44 ++ upperSuffix45
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid44 : sectionOK upperSuffix44 98304 9439 9805 = true :=
  section_append upperBlock44 upperSuffix45 _ _ _ _ upperCorrect44 upperValid45
private def upperSuffix43 := upperBlock43 ++ upperSuffix44
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid43 : sectionOK upperSuffix43 97280 9357 9805 = true :=
  section_append upperBlock43 upperSuffix44 _ _ _ _ upperCorrect43 upperValid44
private def upperSuffix42 := upperBlock42 ++ upperSuffix43
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid42 : sectionOK upperSuffix42 96256 9271 9805 = true :=
  section_append upperBlock42 upperSuffix43 _ _ _ _ upperCorrect42 upperValid43
private def upperSuffix41 := upperBlock41 ++ upperSuffix42
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid41 : sectionOK upperSuffix41 95232 9180 9805 = true :=
  section_append upperBlock41 upperSuffix42 _ _ _ _ upperCorrect41 upperValid42
private def upperSuffix40 := upperBlock40 ++ upperSuffix41
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid40 : sectionOK upperSuffix40 94208 9087 9805 = true :=
  section_append upperBlock40 upperSuffix41 _ _ _ _ upperCorrect40 upperValid41
private def upperSuffix39 := upperBlock39 ++ upperSuffix40
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid39 : sectionOK upperSuffix39 93184 9000 9805 = true :=
  section_append upperBlock39 upperSuffix40 _ _ _ _ upperCorrect39 upperValid40
private def upperSuffix38 := upperBlock38 ++ upperSuffix39
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid38 : sectionOK upperSuffix38 92160 8899 9805 = true :=
  section_append upperBlock38 upperSuffix39 _ _ _ _ upperCorrect38 upperValid39
private def upperSuffix37 := upperBlock37 ++ upperSuffix38
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid37 : sectionOK upperSuffix37 91136 8812 9805 = true :=
  section_append upperBlock37 upperSuffix38 _ _ _ _ upperCorrect37 upperValid38
private def upperSuffix36 := upperBlock36 ++ upperSuffix37
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid36 : sectionOK upperSuffix36 90112 8727 9805 = true :=
  section_append upperBlock36 upperSuffix37 _ _ _ _ upperCorrect36 upperValid37
private def upperSuffix35 := upperBlock35 ++ upperSuffix36
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid35 : sectionOK upperSuffix35 89088 8630 9805 = true :=
  section_append upperBlock35 upperSuffix36 _ _ _ _ upperCorrect35 upperValid36
private def upperSuffix34 := upperBlock34 ++ upperSuffix35
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid34 : sectionOK upperSuffix34 88064 8548 9805 = true :=
  section_append upperBlock34 upperSuffix35 _ _ _ _ upperCorrect34 upperValid35
private def upperSuffix33 := upperBlock33 ++ upperSuffix34
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid33 : sectionOK upperSuffix33 87040 8453 9805 = true :=
  section_append upperBlock33 upperSuffix34 _ _ _ _ upperCorrect33 upperValid34
private def upperSuffix32 := upperBlock32 ++ upperSuffix33
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid32 : sectionOK upperSuffix32 86016 8363 9805 = true :=
  section_append upperBlock32 upperSuffix33 _ _ _ _ upperCorrect32 upperValid33
private def upperSuffix31 := upperBlock31 ++ upperSuffix32
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid31 : sectionOK upperSuffix31 84992 8277 9805 = true :=
  section_append upperBlock31 upperSuffix32 _ _ _ _ upperCorrect31 upperValid32
private def upperSuffix30 := upperBlock30 ++ upperSuffix31
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid30 : sectionOK upperSuffix30 83968 8187 9805 = true :=
  section_append upperBlock30 upperSuffix31 _ _ _ _ upperCorrect30 upperValid31
private def upperSuffix29 := upperBlock29 ++ upperSuffix30
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid29 : sectionOK upperSuffix29 82944 8103 9805 = true :=
  section_append upperBlock29 upperSuffix30 _ _ _ _ upperCorrect29 upperValid30
private def upperSuffix28 := upperBlock28 ++ upperSuffix29
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid28 : sectionOK upperSuffix28 81920 8009 9805 = true :=
  section_append upperBlock28 upperSuffix29 _ _ _ _ upperCorrect28 upperValid29
private def upperSuffix27 := upperBlock27 ++ upperSuffix28
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid27 : sectionOK upperSuffix27 80896 7915 9805 = true :=
  section_append upperBlock27 upperSuffix28 _ _ _ _ upperCorrect27 upperValid28
private def upperSuffix26 := upperBlock26 ++ upperSuffix27
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid26 : sectionOK upperSuffix26 79872 7824 9805 = true :=
  section_append upperBlock26 upperSuffix27 _ _ _ _ upperCorrect26 upperValid27
private def upperSuffix25 := upperBlock25 ++ upperSuffix26
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid25 : sectionOK upperSuffix25 78848 7733 9805 = true :=
  section_append upperBlock25 upperSuffix26 _ _ _ _ upperCorrect25 upperValid26
private def upperSuffix24 := upperBlock24 ++ upperSuffix25
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid24 : sectionOK upperSuffix24 77824 7649 9805 = true :=
  section_append upperBlock24 upperSuffix25 _ _ _ _ upperCorrect24 upperValid25
private def upperSuffix23 := upperBlock23 ++ upperSuffix24
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid23 : sectionOK upperSuffix23 76800 7550 9805 = true :=
  section_append upperBlock23 upperSuffix24 _ _ _ _ upperCorrect23 upperValid24
private def upperSuffix22 := upperBlock22 ++ upperSuffix23
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid22 : sectionOK upperSuffix22 75776 7465 9805 = true :=
  section_append upperBlock22 upperSuffix23 _ _ _ _ upperCorrect22 upperValid23
private def upperSuffix21 := upperBlock21 ++ upperSuffix22
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid21 : sectionOK upperSuffix21 74752 7371 9805 = true :=
  section_append upperBlock21 upperSuffix22 _ _ _ _ upperCorrect21 upperValid22
private def upperSuffix20 := upperBlock20 ++ upperSuffix21
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid20 : sectionOK upperSuffix20 73728 7281 9805 = true :=
  section_append upperBlock20 upperSuffix21 _ _ _ _ upperCorrect20 upperValid21
private def upperSuffix19 := upperBlock19 ++ upperSuffix20
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid19 : sectionOK upperSuffix19 72704 7190 9805 = true :=
  section_append upperBlock19 upperSuffix20 _ _ _ _ upperCorrect19 upperValid20
private def upperSuffix18 := upperBlock18 ++ upperSuffix19
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid18 : sectionOK upperSuffix18 71680 7095 9805 = true :=
  section_append upperBlock18 upperSuffix19 _ _ _ _ upperCorrect18 upperValid19
private def upperSuffix17 := upperBlock17 ++ upperSuffix18
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid17 : sectionOK upperSuffix17 70656 6999 9805 = true :=
  section_append upperBlock17 upperSuffix18 _ _ _ _ upperCorrect17 upperValid18
private def upperSuffix16 := upperBlock16 ++ upperSuffix17
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid16 : sectionOK upperSuffix16 69632 6906 9805 = true :=
  section_append upperBlock16 upperSuffix17 _ _ _ _ upperCorrect16 upperValid17
private def upperSuffix15 := upperBlock15 ++ upperSuffix16
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid15 : sectionOK upperSuffix15 68608 6820 9805 = true :=
  section_append upperBlock15 upperSuffix16 _ _ _ _ upperCorrect15 upperValid16
private def upperSuffix14 := upperBlock14 ++ upperSuffix15
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid14 : sectionOK upperSuffix14 67584 6734 9805 = true :=
  section_append upperBlock14 upperSuffix15 _ _ _ _ upperCorrect14 upperValid15
private def upperSuffix13 := upperBlock13 ++ upperSuffix14
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid13 : sectionOK upperSuffix13 66560 6636 9805 = true :=
  section_append upperBlock13 upperSuffix14 _ _ _ _ upperCorrect13 upperValid14
private def upperSuffix12 := upperBlock12 ++ upperSuffix13
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid12 : sectionOK upperSuffix12 65536 6542 9805 = true :=
  section_append upperBlock12 upperSuffix13 _ _ _ _ upperCorrect12 upperValid13
private def upperSuffix11 := upperBlock11 ++ upperSuffix12
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid11 : sectionOK upperSuffix11 64512 6453 9805 = true :=
  section_append upperBlock11 upperSuffix12 _ _ _ _ upperCorrect11 upperValid12
private def upperSuffix10 := upperBlock10 ++ upperSuffix11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid10 : sectionOK upperSuffix10 63488 6363 9805 = true :=
  section_append upperBlock10 upperSuffix11 _ _ _ _ upperCorrect10 upperValid11
private def upperSuffix9 := upperBlock9 ++ upperSuffix10
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid9 : sectionOK upperSuffix9 62464 6270 9805 = true :=
  section_append upperBlock9 upperSuffix10 _ _ _ _ upperCorrect9 upperValid10
private def upperSuffix8 := upperBlock8 ++ upperSuffix9
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid8 : sectionOK upperSuffix8 61440 6179 9805 = true :=
  section_append upperBlock8 upperSuffix9 _ _ _ _ upperCorrect8 upperValid9
private def upperSuffix7 := upperBlock7 ++ upperSuffix8
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid7 : sectionOK upperSuffix7 60416 6094 9805 = true :=
  section_append upperBlock7 upperSuffix8 _ _ _ _ upperCorrect7 upperValid8
private def upperSuffix6 := upperBlock6 ++ upperSuffix7
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid6 : sectionOK upperSuffix6 59392 6003 9805 = true :=
  section_append upperBlock6 upperSuffix7 _ _ _ _ upperCorrect6 upperValid7
private def upperSuffix5 := upperBlock5 ++ upperSuffix6
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid5 : sectionOK upperSuffix5 58368 5908 9805 = true :=
  section_append upperBlock5 upperSuffix6 _ _ _ _ upperCorrect5 upperValid6
private def upperSuffix4 := upperBlock4 ++ upperSuffix5
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid4 : sectionOK upperSuffix4 57344 5814 9805 = true :=
  section_append upperBlock4 upperSuffix5 _ _ _ _ upperCorrect4 upperValid5
private def upperSuffix3 := upperBlock3 ++ upperSuffix4
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid3 : sectionOK upperSuffix3 56320 5711 9805 = true :=
  section_append upperBlock3 upperSuffix4 _ _ _ _ upperCorrect3 upperValid4
private def upperSuffix2 := upperBlock2 ++ upperSuffix3
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid2 : sectionOK upperSuffix2 55296 5616 9805 = true :=
  section_append upperBlock2 upperSuffix3 _ _ _ _ upperCorrect2 upperValid3
private def upperSuffix1 := upperBlock1 ++ upperSuffix2
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperValid1 : sectionOK upperSuffix1 54272 5520 9805 = true :=
  section_append upperBlock1 upperSuffix2 _ _ _ _ upperCorrect1 upperValid2
private def upperSuffix0 := upperBlock0 ++ upperSuffix1
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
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
private theorem secondPairStart : pairedTerms wideRank 32431180 319 0 = 0 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair8 : pairedTerms wideRank 32431180 319 8 = 0 :=
  pairedTerms_join (a:=0) (b:=8) (left:=0) (right:=0) secondPairStart (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair16 : pairedTerms wideRank 32431180 319 16 = 9351 :=
  pairedTerms_join (a:=8) (b:=8) (left:=0) (right:=9351) secondPair8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair24 : pairedTerms wideRank 32431180 319 24 = 18555 :=
  pairedTerms_join (a:=16) (b:=8) (left:=9351) (right:=9204) secondPair16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair32 : pairedTerms wideRank 32431180 319 32 = 36418 :=
  pairedTerms_join (a:=24) (b:=8) (left:=18555) (right:=17863) secondPair24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair40 : pairedTerms wideRank 32431180 319 40 = 45225 :=
  pairedTerms_join (a:=32) (b:=8) (left:=36418) (right:=8807) secondPair32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair48 : pairedTerms wideRank 32431180 319 48 = 53900 :=
  pairedTerms_join (a:=40) (b:=8) (left:=45225) (right:=8675) secondPair40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair56 : pairedTerms wideRank 32431180 319 56 = 70767 :=
  pairedTerms_join (a:=48) (b:=8) (left:=53900) (right:=16867) secondPair48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair64 : pairedTerms wideRank 32431180 319 64 = 79019 :=
  pairedTerms_join (a:=56) (b:=8) (left:=70767) (right:=8252) secondPair56 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair72 : pairedTerms wideRank 32431180 319 72 = 95256 :=
  pairedTerms_join (a:=64) (b:=8) (left:=79019) (right:=16237) secondPair64 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair80 : pairedTerms wideRank 32431180 319 80 = 103169 :=
  pairedTerms_join (a:=72) (b:=8) (left:=95256) (right:=7913) secondPair72 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair88 : pairedTerms wideRank 32431180 319 88 = 111006 :=
  pairedTerms_join (a:=80) (b:=8) (left:=103169) (right:=7837) secondPair80 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair96 : pairedTerms wideRank 32431180 319 96 = 118697 :=
  pairedTerms_join (a:=88) (b:=8) (left:=111006) (right:=7691) secondPair88 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair104 : pairedTerms wideRank 32431180 319 104 = 133711 :=
  pairedTerms_join (a:=96) (b:=8) (left:=118697) (right:=15014) secondPair96 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair112 : pairedTerms wideRank 32431180 319 112 = 133711 :=
  pairedTerms_join (a:=104) (b:=8) (left:=133711) (right:=0) secondPair104 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair120 : pairedTerms wideRank 32431180 319 120 = 148348 :=
  pairedTerms_join (a:=112) (b:=8) (left:=133711) (right:=14637) secondPair112 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair128 : pairedTerms wideRank 32431180 319 128 = 162704 :=
  pairedTerms_join (a:=120) (b:=8) (left:=148348) (right:=14356) secondPair120 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair136 : pairedTerms wideRank 32431180 319 136 = 169768 :=
  pairedTerms_join (a:=128) (b:=8) (left:=162704) (right:=7064) secondPair128 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair144 : pairedTerms wideRank 32431180 319 144 = 183591 :=
  pairedTerms_join (a:=136) (b:=8) (left:=169768) (right:=13823) secondPair136 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair152 : pairedTerms wideRank 32431180 319 152 = 197245 :=
  pairedTerms_join (a:=144) (b:=8) (left:=183591) (right:=13654) secondPair144 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair160 : pairedTerms wideRank 32431180 319 160 = 197245 :=
  pairedTerms_join (a:=152) (b:=8) (left:=197245) (right:=0) secondPair152 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair168 : pairedTerms wideRank 32431180 319 168 = 203896 :=
  pairedTerms_join (a:=160) (b:=8) (left:=197245) (right:=6651) secondPair160 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair176 : pairedTerms wideRank 32431180 319 176 = 216946 :=
  pairedTerms_join (a:=168) (b:=8) (left:=203896) (right:=13050) secondPair168 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair184 : pairedTerms wideRank 32431180 319 184 = 223344 :=
  pairedTerms_join (a:=176) (b:=8) (left:=216946) (right:=6398) secondPair176 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair192 : pairedTerms wideRank 32431180 319 192 = 235992 :=
  pairedTerms_join (a:=184) (b:=8) (left:=223344) (right:=12648) secondPair184 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair200 : pairedTerms wideRank 32431180 319 200 = 235992 :=
  pairedTerms_join (a:=192) (b:=8) (left:=235992) (right:=0) secondPair192 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair208 : pairedTerms wideRank 32431180 319 208 = 248286 :=
  pairedTerms_join (a:=200) (b:=8) (left:=235992) (right:=12294) secondPair200 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair216 : pairedTerms wideRank 32431180 319 216 = 248286 :=
  pairedTerms_join (a:=208) (b:=8) (left:=248286) (right:=0) secondPair208 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair224 : pairedTerms wideRank 32431180 319 224 = 254239 :=
  pairedTerms_join (a:=216) (b:=8) (left:=248286) (right:=5953) secondPair216 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair232 : pairedTerms wideRank 32431180 319 232 = 260134 :=
  pairedTerms_join (a:=224) (b:=8) (left:=254239) (right:=5895) secondPair224 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair240 : pairedTerms wideRank 32431180 319 240 = 265930 :=
  pairedTerms_join (a:=232) (b:=8) (left:=260134) (right:=5796) secondPair232 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair248 : pairedTerms wideRank 32431180 319 248 = 271664 :=
  pairedTerms_join (a:=240) (b:=8) (left:=265930) (right:=5734) secondPair240 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair256 : pairedTerms wideRank 32431180 319 256 = 282996 :=
  pairedTerms_join (a:=248) (b:=8) (left:=271664) (right:=11332) secondPair248 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair264 : pairedTerms wideRank 32431180 319 264 = 288592 :=
  pairedTerms_join (a:=256) (b:=8) (left:=282996) (right:=5596) secondPair256 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair272 : pairedTerms wideRank 32431180 319 272 = 294100 :=
  pairedTerms_join (a:=264) (b:=8) (left:=288592) (right:=5508) secondPair264 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair280 : pairedTerms wideRank 32431180 319 280 = 299558 :=
  pairedTerms_join (a:=272) (b:=8) (left:=294100) (right:=5458) secondPair272 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair288 : pairedTerms wideRank 32431180 319 288 = 310351 :=
  pairedTerms_join (a:=280) (b:=8) (left:=299558) (right:=10793) secondPair280 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair296 : pairedTerms wideRank 32431180 319 296 = 320977 :=
  pairedTerms_join (a:=288) (b:=8) (left:=310351) (right:=10626) secondPair288 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair304 : pairedTerms wideRank 32431180 319 304 = 331474 :=
  pairedTerms_join (a:=296) (b:=8) (left:=320977) (right:=10497) secondPair296 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair312 : pairedTerms wideRank 32431180 319 312 = 331474 :=
  pairedTerms_join (a:=304) (b:=8) (left:=331474) (right:=0) secondPair304 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair320 : pairedTerms wideRank 32431180 319 320 = 336616 :=
  pairedTerms_join (a:=312) (b:=8) (left:=331474) (right:=5142) secondPair312 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair328 : pairedTerms wideRank 32431180 319 328 = 346750 :=
  pairedTerms_join (a:=320) (b:=8) (left:=336616) (right:=10134) secondPair320 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair336 : pairedTerms wideRank 32431180 319 336 = 356762 :=
  pairedTerms_join (a:=328) (b:=8) (left:=346750) (right:=10012) secondPair328 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair344 : pairedTerms wideRank 32431180 319 344 = 366626 :=
  pairedTerms_join (a:=336) (b:=8) (left:=356762) (right:=9864) secondPair336 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair352 : pairedTerms wideRank 32431180 319 352 = 366626 :=
  pairedTerms_join (a:=344) (b:=8) (left:=366626) (right:=0) secondPair344 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair360 : pairedTerms wideRank 32431180 319 360 = 376280 :=
  pairedTerms_join (a:=352) (b:=8) (left:=366626) (right:=9654) secondPair352 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair368 : pairedTerms wideRank 32431180 319 368 = 381050 :=
  pairedTerms_join (a:=360) (b:=8) (left:=376280) (right:=4770) secondPair360 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair376 : pairedTerms wideRank 32431180 319 376 = 385774 :=
  pairedTerms_join (a:=368) (b:=8) (left:=381050) (right:=4724) secondPair368 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair384 : pairedTerms wideRank 32431180 319 384 = 390433 :=
  pairedTerms_join (a:=376) (b:=8) (left:=385774) (right:=4659) secondPair376 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair392 : pairedTerms wideRank 32431180 319 392 = 395045 :=
  pairedTerms_join (a:=384) (b:=8) (left:=390433) (right:=4612) secondPair384 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair400 : pairedTerms wideRank 32431180 319 400 = 395045 :=
  pairedTerms_join (a:=392) (b:=8) (left:=395045) (right:=0) secondPair392 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair408 : pairedTerms wideRank 32431180 319 408 = 399599 :=
  pairedTerms_join (a:=400) (b:=8) (left:=395045) (right:=4554) secondPair400 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair416 : pairedTerms wideRank 32431180 319 416 = 408580 :=
  pairedTerms_join (a:=408) (b:=8) (left:=399599) (right:=8981) secondPair408 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair424 : pairedTerms wideRank 32431180 319 424 = 413016 :=
  pairedTerms_join (a:=416) (b:=8) (left:=408580) (right:=4436) secondPair416 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair432 : pairedTerms wideRank 32431180 319 432 = 417432 :=
  pairedTerms_join (a:=424) (b:=8) (left:=413016) (right:=4416) secondPair424 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair440 : pairedTerms wideRank 32431180 319 440 = 426156 :=
  pairedTerms_join (a:=432) (b:=8) (left:=417432) (right:=8724) secondPair432 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair448 : pairedTerms wideRank 32431180 319 448 = 430477 :=
  pairedTerms_join (a:=440) (b:=8) (left:=426156) (right:=4321) secondPair440 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair456 : pairedTerms wideRank 32431180 319 456 = 438999 :=
  pairedTerms_join (a:=448) (b:=8) (left:=430477) (right:=8522) secondPair448 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair464 : pairedTerms wideRank 32431180 319 464 = 438999 :=
  pairedTerms_join (a:=456) (b:=8) (left:=438999) (right:=0) secondPair456 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair472 : pairedTerms wideRank 32431180 319 472 = 443175 :=
  pairedTerms_join (a:=464) (b:=8) (left:=438999) (right:=4176) secondPair464 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair480 : pairedTerms wideRank 32431180 319 480 = 447297 :=
  pairedTerms_join (a:=472) (b:=8) (left:=443175) (right:=4122) secondPair472 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair488 : pairedTerms wideRank 32431180 319 488 = 447297 :=
  pairedTerms_join (a:=480) (b:=8) (left:=447297) (right:=0) secondPair480 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair496 : pairedTerms wideRank 32431180 319 496 = 455431 :=
  pairedTerms_join (a:=488) (b:=8) (left:=447297) (right:=8134) secondPair488 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair504 : pairedTerms wideRank 32431180 319 504 = 459445 :=
  pairedTerms_join (a:=496) (b:=8) (left:=455431) (right:=4014) secondPair496 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair512 : pairedTerms wideRank 32431180 319 512 = 471411 :=
  pairedTerms_join (a:=504) (b:=8) (left:=459445) (right:=11966) secondPair504 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair544 : pairedTerms wideRank 32431180 319 544 = 486911 :=
  pairedTerms_join (a:=512) (b:=32) (left:=471411) (right:=15500) secondPair512 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair576 : pairedTerms wideRank 32431180 319 576 = 505733 :=
  pairedTerms_join (a:=544) (b:=32) (left:=486911) (right:=18822) secondPair544 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair608 : pairedTerms wideRank 32431180 319 608 = 516617 :=
  pairedTerms_join (a:=576) (b:=32) (left:=505733) (right:=10884) secondPair576 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair640 : pairedTerms wideRank 32431180 319 640 = 534220 :=
  pairedTerms_join (a:=608) (b:=32) (left:=516617) (right:=17603) secondPair608 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair672 : pairedTerms wideRank 32431180 319 672 = 547825 :=
  pairedTerms_join (a:=640) (b:=32) (left:=534220) (right:=13605) secondPair640 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair704 : pairedTerms wideRank 32431180 319 704 = 567531 :=
  pairedTerms_join (a:=672) (b:=32) (left:=547825) (right:=19706) secondPair672 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair736 : pairedTerms wideRank 32431180 319 736 = 583452 :=
  pairedTerms_join (a:=704) (b:=32) (left:=567531) (right:=15921) secondPair704 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair768 : pairedTerms wideRank 32431180 319 768 = 592791 :=
  pairedTerms_join (a:=736) (b:=32) (left:=583452) (right:=9339) secondPair736 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair800 : pairedTerms wideRank 32431180 319 800 = 613924 :=
  pairedTerms_join (a:=768) (b:=32) (left:=592791) (right:=21133) secondPair768 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair832 : pairedTerms wideRank 32431180 319 832 = 619823 :=
  pairedTerms_join (a:=800) (b:=32) (left:=613924) (right:=5899) secondPair800 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair864 : pairedTerms wideRank 32431180 319 864 = 634072 :=
  pairedTerms_join (a:=832) (b:=32) (left:=619823) (right:=14249) secondPair832 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair896 : pairedTerms wideRank 32431180 319 896 = 645152 :=
  pairedTerms_join (a:=864) (b:=32) (left:=634072) (right:=11080) secondPair864 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair928 : pairedTerms wideRank 32431180 319 928 = 658659 :=
  pairedTerms_join (a:=896) (b:=32) (left:=645152) (right:=13507) secondPair896 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair960 : pairedTerms wideRank 32431180 319 960 = 666539 :=
  pairedTerms_join (a:=928) (b:=32) (left:=658659) (right:=7880) secondPair928 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair992 : pairedTerms wideRank 32431180 319 992 = 687007 :=
  pairedTerms_join (a:=960) (b:=32) (left:=666539) (right:=20468) secondPair960 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1024 : pairedTerms wideRank 32431180 319 1024 = 694523 :=
  pairedTerms_join (a:=992) (b:=32) (left:=687007) (right:=7516) secondPair992 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1056 : pairedTerms wideRank 32431180 319 1056 = 701784 :=
  pairedTerms_join (a:=1024) (b:=32) (left:=694523) (right:=7261) secondPair1024 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1088 : pairedTerms wideRank 32431180 319 1088 = 706541 :=
  pairedTerms_join (a:=1056) (b:=32) (left:=701784) (right:=4757) secondPair1056 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1120 : pairedTerms wideRank 32431180 319 1120 = 718135 :=
  pairedTerms_join (a:=1088) (b:=32) (left:=706541) (right:=11594) secondPair1088 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1152 : pairedTerms wideRank 32431180 319 1152 = 729507 :=
  pairedTerms_join (a:=1120) (b:=32) (left:=718135) (right:=11372) secondPair1120 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1184 : pairedTerms wideRank 32431180 319 1184 = 744995 :=
  pairedTerms_join (a:=1152) (b:=32) (left:=729507) (right:=15488) secondPair1152 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1216 : pairedTerms wideRank 32431180 319 1216 = 751453 :=
  pairedTerms_join (a:=1184) (b:=32) (left:=744995) (right:=6458) secondPair1184 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1248 : pairedTerms wideRank 32431180 319 1248 = 759887 :=
  pairedTerms_join (a:=1216) (b:=32) (left:=751453) (right:=8434) secondPair1216 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1280 : pairedTerms wideRank 32431180 319 1280 = 770227 :=
  pairedTerms_join (a:=1248) (b:=32) (left:=759887) (right:=10340) secondPair1248 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1312 : pairedTerms wideRank 32431180 319 1312 = 784354 :=
  pairedTerms_join (a:=1280) (b:=32) (left:=770227) (right:=14127) secondPair1280 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1344 : pairedTerms wideRank 32431180 319 1344 = 788298 :=
  pairedTerms_join (a:=1312) (b:=32) (left:=784354) (right:=3944) secondPair1312 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1376 : pairedTerms wideRank 32431180 319 1376 = 796044 :=
  pairedTerms_join (a:=1344) (b:=32) (left:=788298) (right:=7746) secondPair1344 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1408 : pairedTerms wideRank 32431180 319 1408 = 805502 :=
  pairedTerms_join (a:=1376) (b:=32) (left:=796044) (right:=9458) secondPair1376 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1472 : pairedTerms wideRank 32431180 319 1472 = 821994 :=
  pairedTerms_join (a:=1408) (b:=64) (left:=805502) (right:=16492) secondPair1408 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1536 : pairedTerms wideRank 32431180 319 1536 = 830801 :=
  pairedTerms_join (a:=1472) (b:=64) (left:=821994) (right:=8807) secondPair1472 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1600 : pairedTerms wideRank 32431180 319 1600 = 847740 :=
  pairedTerms_join (a:=1536) (b:=64) (left:=830801) (right:=16939) secondPair1536 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1664 : pairedTerms wideRank 32431180 319 1664 = 857495 :=
  pairedTerms_join (a:=1600) (b:=64) (left:=847740) (right:=9755) secondPair1600 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1728 : pairedTerms wideRank 32431180 319 1728 = 873220 :=
  pairedTerms_join (a:=1664) (b:=64) (left:=857495) (right:=15725) secondPair1664 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1792 : pairedTerms wideRank 32431180 319 1792 = 885283 :=
  pairedTerms_join (a:=1728) (b:=64) (left:=873220) (right:=12063) secondPair1728 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1856 : pairedTerms wideRank 32431180 319 1856 = 898356 :=
  pairedTerms_join (a:=1792) (b:=64) (left:=885283) (right:=13073) secondPair1792 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1920 : pairedTerms wideRank 32431180 319 1920 = 906693 :=
  pairedTerms_join (a:=1856) (b:=64) (left:=898356) (right:=8337) secondPair1856 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair1984 : pairedTerms wideRank 32431180 319 1984 = 920105 :=
  pairedTerms_join (a:=1920) (b:=64) (left:=906693) (right:=13412) secondPair1920 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2048 : pairedTerms wideRank 32431180 319 2048 = 930460 :=
  pairedTerms_join (a:=1984) (b:=64) (left:=920105) (right:=10355) secondPair1984 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2112 : pairedTerms wideRank 32431180 319 2112 = 942940 :=
  pairedTerms_join (a:=2048) (b:=64) (left:=930460) (right:=12480) secondPair2048 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2176 : pairedTerms wideRank 32431180 319 2176 = 951378 :=
  pairedTerms_join (a:=2112) (b:=64) (left:=942940) (right:=8438) secondPair2112 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2240 : pairedTerms wideRank 32431180 319 2240 = 960610 :=
  pairedTerms_join (a:=2176) (b:=64) (left:=951378) (right:=9232) secondPair2176 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2304 : pairedTerms wideRank 32431180 319 2304 = 967271 :=
  pairedTerms_join (a:=2240) (b:=64) (left:=960610) (right:=6661) secondPair2240 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2368 : pairedTerms wideRank 32431180 319 2368 = 975852 :=
  pairedTerms_join (a:=2304) (b:=64) (left:=967271) (right:=8581) secondPair2304 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2432 : pairedTerms wideRank 32431180 319 2432 = 988298 :=
  pairedTerms_join (a:=2368) (b:=64) (left:=975852) (right:=12446) secondPair2368 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2496 : pairedTerms wideRank 32431180 319 2496 = 996255 :=
  pairedTerms_join (a:=2432) (b:=64) (left:=988298) (right:=7957) secondPair2432 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2560 : pairedTerms wideRank 32431180 319 2560 = 1003008 :=
  pairedTerms_join (a:=2496) (b:=64) (left:=996255) (right:=6753) secondPair2496 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2624 : pairedTerms wideRank 32431180 319 2624 = 1010454 :=
  pairedTerms_join (a:=2560) (b:=64) (left:=1003008) (right:=7446) secondPair2560 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2688 : pairedTerms wideRank 32431180 319 2688 = 1016742 :=
  pairedTerms_join (a:=2624) (b:=64) (left:=1010454) (right:=6288) secondPair2624 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2752 : pairedTerms wideRank 32431180 319 2752 = 1023675 :=
  pairedTerms_join (a:=2688) (b:=64) (left:=1016742) (right:=6933) secondPair2688 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2816 : pairedTerms wideRank 32431180 319 2816 = 1028705 :=
  pairedTerms_join (a:=2752) (b:=64) (left:=1023675) (right:=5030) secondPair2752 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2880 : pairedTerms wideRank 32431180 319 2880 = 1034352 :=
  pairedTerms_join (a:=2816) (b:=64) (left:=1028705) (right:=5647) secondPair2816 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair2944 : pairedTerms wideRank 32431180 319 2944 = 1041347 :=
  pairedTerms_join (a:=2880) (b:=64) (left:=1034352) (right:=6995) secondPair2880 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3008 : pairedTerms wideRank 32431180 319 3008 = 1046568 :=
  pairedTerms_join (a:=2944) (b:=64) (left:=1041347) (right:=5221) secondPair2944 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3072 : pairedTerms wideRank 32431180 319 3072 = 1053054 :=
  pairedTerms_join (a:=3008) (b:=64) (left:=1046568) (right:=6486) secondPair3008 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3136 : pairedTerms wideRank 32431180 319 3136 = 1056530 :=
  pairedTerms_join (a:=3072) (b:=64) (left:=1053054) (right:=3476) secondPair3072 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3200 : pairedTerms wideRank 32431180 319 3200 = 1062531 :=
  pairedTerms_join (a:=3136) (b:=64) (left:=1056530) (right:=6001) secondPair3136 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3264 : pairedTerms wideRank 32431180 319 3264 = 1068907 :=
  pairedTerms_join (a:=3200) (b:=64) (left:=1062531) (right:=6376) secondPair3200 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3328 : pairedTerms wideRank 32431180 319 3328 = 1074393 :=
  pairedTerms_join (a:=3264) (b:=64) (left:=1068907) (right:=5486) secondPair3264 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3392 : pairedTerms wideRank 32431180 319 3392 = 1079058 :=
  pairedTerms_join (a:=3328) (b:=64) (left:=1074393) (right:=4665) secondPair3328 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3456 : pairedTerms wideRank 32431180 319 3456 = 1082958 :=
  pairedTerms_join (a:=3392) (b:=64) (left:=1079058) (right:=3900) secondPair3392 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3520 : pairedTerms wideRank 32431180 319 3520 = 1086701 :=
  pairedTerms_join (a:=3456) (b:=64) (left:=1082958) (right:=3743) secondPair3456 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3584 : pairedTerms wideRank 32431180 319 3584 = 1090302 :=
  pairedTerms_join (a:=3520) (b:=64) (left:=1086701) (right:=3601) secondPair3520 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3648 : pairedTerms wideRank 32431180 319 3648 = 1094739 :=
  pairedTerms_join (a:=3584) (b:=64) (left:=1090302) (right:=4437) secondPair3584 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3712 : pairedTerms wideRank 32431180 319 3712 = 1098929 :=
  pairedTerms_join (a:=3648) (b:=64) (left:=1094739) (right:=4190) secondPair3648 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3776 : pairedTerms wideRank 32431180 319 3776 = 1102041 :=
  pairedTerms_join (a:=3712) (b:=64) (left:=1098929) (right:=3112) secondPair3712 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3840 : pairedTerms wideRank 32431180 319 3840 = 1105436 :=
  pairedTerms_join (a:=3776) (b:=64) (left:=1102041) (right:=3395) secondPair3776 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3904 : pairedTerms wideRank 32431180 319 3904 = 1107866 :=
  pairedTerms_join (a:=3840) (b:=64) (left:=1105436) (right:=2430) secondPair3840 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair3968 : pairedTerms wideRank 32431180 319 3968 = 1111714 :=
  pairedTerms_join (a:=3904) (b:=64) (left:=1107866) (right:=3848) secondPair3904 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4032 : pairedTerms wideRank 32431180 319 4032 = 1113872 :=
  pairedTerms_join (a:=3968) (b:=64) (left:=1111714) (right:=2158) secondPair3968 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4096 : pairedTerms wideRank 32431180 319 4096 = 1115930 :=
  pairedTerms_join (a:=4032) (b:=64) (left:=1113872) (right:=2058) secondPair4032 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4160 : pairedTerms wideRank 32431180 319 4160 = 1118222 :=
  pairedTerms_join (a:=4096) (b:=64) (left:=1115930) (right:=2292) secondPair4096 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4224 : pairedTerms wideRank 32431180 319 4224 = 1120694 :=
  pairedTerms_join (a:=4160) (b:=64) (left:=1118222) (right:=2472) secondPair4160 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4288 : pairedTerms wideRank 32431180 319 4288 = 1123021 :=
  pairedTerms_join (a:=4224) (b:=64) (left:=1120694) (right:=2327) secondPair4224 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4352 : pairedTerms wideRank 32431180 319 4352 = 1125184 :=
  pairedTerms_join (a:=4288) (b:=64) (left:=1123021) (right:=2163) secondPair4288 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4416 : pairedTerms wideRank 32431180 319 4416 = 1127193 :=
  pairedTerms_join (a:=4352) (b:=64) (left:=1125184) (right:=2009) secondPair4352 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4480 : pairedTerms wideRank 32431180 319 4480 = 1128582 :=
  pairedTerms_join (a:=4416) (b:=64) (left:=1127193) (right:=1389) secondPair4416 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4544 : pairedTerms wideRank 32431180 319 4544 = 1129896 :=
  pairedTerms_join (a:=4480) (b:=64) (left:=1128582) (right:=1314) secondPair4480 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4608 : pairedTerms wideRank 32431180 319 4608 = 1131102 :=
  pairedTerms_join (a:=4544) (b:=64) (left:=1129896) (right:=1206) secondPair4544 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4672 : pairedTerms wideRank 32431180 319 4672 = 1132944 :=
  pairedTerms_join (a:=4608) (b:=64) (left:=1131102) (right:=1842) secondPair4608 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4736 : pairedTerms wideRank 32431180 319 4736 = 1134454 :=
  pairedTerms_join (a:=4672) (b:=64) (left:=1132944) (right:=1510) secondPair4672 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4800 : pairedTerms wideRank 32431180 319 4800 = 1135653 :=
  pairedTerms_join (a:=4736) (b:=64) (left:=1134454) (right:=1199) secondPair4736 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4864 : pairedTerms wideRank 32431180 319 4864 = 1136440 :=
  pairedTerms_join (a:=4800) (b:=64) (left:=1135653) (right:=787) secondPair4800 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4928 : pairedTerms wideRank 32431180 319 4928 = 1137244 :=
  pairedTerms_join (a:=4864) (b:=64) (left:=1136440) (right:=804) secondPair4864 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair4992 : pairedTerms wideRank 32431180 319 4992 = 1137940 :=
  pairedTerms_join (a:=4928) (b:=64) (left:=1137244) (right:=696) secondPair4928 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair5056 : pairedTerms wideRank 32431180 319 5056 = 1138286 :=
  pairedTerms_join (a:=4992) (b:=64) (left:=1137940) (right:=346) secondPair4992 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair5120 : pairedTerms wideRank 32431180 319 5120 = 1138991 :=
  pairedTerms_join (a:=5056) (b:=64) (left:=1138286) (right:=705) secondPair5056 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair5184 : pairedTerms wideRank 32431180 319 5184 = 1139446 :=
  pairedTerms_join (a:=5120) (b:=64) (left:=1138991) (right:=455) secondPair5120 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair5248 : pairedTerms wideRank 32431180 319 5248 = 1139779 :=
  pairedTerms_join (a:=5184) (b:=64) (left:=1139446) (right:=333) secondPair5184 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair5312 : pairedTerms wideRank 32431180 319 5312 = 1139905 :=
  pairedTerms_join (a:=5248) (b:=64) (left:=1139779) (right:=126) secondPair5248 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair5376 : pairedTerms wideRank 32431180 319 5376 = 1140008 :=
  pairedTerms_join (a:=5312) (b:=64) (left:=1139905) (right:=103) secondPair5312 (by decide +kernel) (by decide)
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
private theorem lowerInputPairStart : pairedTerms tabRank 2764890 141 0 = 0 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair16 : pairedTerms tabRank 2764890 141 16 = 4154 :=
  pairedTerms_join (a:=0) (b:=16) (left:=0) (right:=4154) lowerInputPairStart (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair32 : pairedTerms tabRank 2764890 141 32 = 9939 :=
  pairedTerms_join (a:=16) (b:=16) (left:=4154) (right:=5785) lowerInputPair16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair48 : pairedTerms tabRank 2764890 141 48 = 15267 :=
  pairedTerms_join (a:=32) (b:=16) (left:=9939) (right:=5328) lowerInputPair32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair64 : pairedTerms tabRank 2764890 141 64 = 21766 :=
  pairedTerms_join (a:=48) (b:=16) (left:=15267) (right:=6499) lowerInputPair48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair80 : pairedTerms tabRank 2764890 141 80 = 23279 :=
  pairedTerms_join (a:=64) (b:=16) (left:=21766) (right:=1513) lowerInputPair64 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair88 : pairedTerms tabRank 2764890 141 88 = 26120 :=
  pairedTerms_join (a:=80) (b:=8) (left:=23279) (right:=2841) lowerInputPair80 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair96 : pairedTerms tabRank 2764890 141 96 = 28889 :=
  pairedTerms_join (a:=88) (b:=8) (left:=26120) (right:=2769) lowerInputPair88 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair112 : pairedTerms tabRank 2764890 141 112 = 32844 :=
  pairedTerms_join (a:=96) (b:=16) (left:=28889) (right:=3955) lowerInputPair96 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair128 : pairedTerms tabRank 2764890 141 128 = 35331 :=
  pairedTerms_join (a:=112) (b:=16) (left:=32844) (right:=2487) lowerInputPair112 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair144 : pairedTerms tabRank 2764890 141 144 = 41202 :=
  pairedTerms_join (a:=128) (b:=16) (left:=35331) (right:=5871) lowerInputPair128 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair160 : pairedTerms tabRank 2764890 141 160 = 42309 :=
  pairedTerms_join (a:=144) (b:=16) (left:=41202) (right:=1107) lowerInputPair144 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair176 : pairedTerms tabRank 2764890 141 176 = 45445 :=
  pairedTerms_join (a:=160) (b:=16) (left:=42309) (right:=3136) lowerInputPair160 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair192 : pairedTerms tabRank 2764890 141 192 = 47447 :=
  pairedTerms_join (a:=176) (b:=16) (left:=45445) (right:=2002) lowerInputPair176 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair208 : pairedTerms tabRank 2764890 141 208 = 49346 :=
  pairedTerms_join (a:=192) (b:=16) (left:=47447) (right:=1899) lowerInputPair192 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair224 : pairedTerms tabRank 2764890 141 224 = 52103 :=
  pairedTerms_join (a:=208) (b:=16) (left:=49346) (right:=2757) lowerInputPair208 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair240 : pairedTerms tabRank 2764890 141 240 = 54707 :=
  pairedTerms_join (a:=224) (b:=16) (left:=52103) (right:=2604) lowerInputPair224 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair256 : pairedTerms tabRank 2764890 141 256 = 56389 :=
  pairedTerms_join (a:=240) (b:=16) (left:=54707) (right:=1682) lowerInputPair240 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair320 : pairedTerms tabRank 2764890 141 320 = 64722 :=
  pairedTerms_join (a:=256) (b:=64) (left:=56389) (right:=8333) lowerInputPair256 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair384 : pairedTerms tabRank 2764890 141 384 = 71861 :=
  pairedTerms_join (a:=320) (b:=64) (left:=64722) (right:=7139) lowerInputPair320 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair448 : pairedTerms tabRank 2764890 141 448 = 76298 :=
  pairedTerms_join (a:=384) (b:=64) (left:=71861) (right:=4437) lowerInputPair384 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair512 : pairedTerms tabRank 2764890 141 512 = 81748 :=
  pairedTerms_join (a:=448) (b:=64) (left:=76298) (right:=5450) lowerInputPair448 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair576 : pairedTerms tabRank 2764890 141 576 = 85699 :=
  pairedTerms_join (a:=512) (b:=64) (left:=81748) (right:=3951) lowerInputPair512 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair640 : pairedTerms tabRank 2764890 141 640 = 89546 :=
  pairedTerms_join (a:=576) (b:=64) (left:=85699) (right:=3847) lowerInputPair576 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair704 : pairedTerms tabRank 2764890 141 704 = 92563 :=
  pairedTerms_join (a:=640) (b:=64) (left:=89546) (right:=3017) lowerInputPair640 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair768 : pairedTerms tabRank 2764890 141 768 = 95250 :=
  pairedTerms_join (a:=704) (b:=64) (left:=92563) (right:=2687) lowerInputPair704 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair832 : pairedTerms tabRank 2764890 141 832 = 97629 :=
  pairedTerms_join (a:=768) (b:=64) (left:=95250) (right:=2379) lowerInputPair768 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair896 : pairedTerms tabRank 2764890 141 896 = 99933 :=
  pairedTerms_join (a:=832) (b:=64) (left:=97629) (right:=2304) lowerInputPair832 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair960 : pairedTerms tabRank 2764890 141 960 = 101907 :=
  pairedTerms_join (a:=896) (b:=64) (left:=99933) (right:=1974) lowerInputPair896 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair1024 : pairedTerms tabRank 2764890 141 1024 = 103300 :=
  pairedTerms_join (a:=960) (b:=64) (left:=101907) (right:=1393) lowerInputPair960 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair1088 : pairedTerms tabRank 2764890 141 1088 = 104473 :=
  pairedTerms_join (a:=1024) (b:=64) (left:=103300) (right:=1173) lowerInputPair1024 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair1152 : pairedTerms tabRank 2764890 141 1152 = 105708 :=
  pairedTerms_join (a:=1088) (b:=64) (left:=104473) (right:=1235) lowerInputPair1088 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair1216 : pairedTerms tabRank 2764890 141 1216 = 106441 :=
  pairedTerms_join (a:=1152) (b:=64) (left:=105708) (right:=733) lowerInputPair1152 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair1280 : pairedTerms tabRank 2764890 141 1280 = 106941 :=
  pairedTerms_join (a:=1216) (b:=64) (left:=106441) (right:=500) lowerInputPair1216 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair1344 : pairedTerms tabRank 2764890 141 1344 = 107691 :=
  pairedTerms_join (a:=1280) (b:=64) (left:=106941) (right:=750) lowerInputPair1280 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair1408 : pairedTerms tabRank 2764890 141 1408 = 108032 :=
  pairedTerms_join (a:=1344) (b:=64) (left:=107691) (right:=341) lowerInputPair1344 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair1472 : pairedTerms tabRank 2764890 141 1472 = 108292 :=
  pairedTerms_join (a:=1408) (b:=64) (left:=108032) (right:=260) lowerInputPair1408 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair1522 : pairedTerms tabRank 2764890 141 1522 = 108343 :=
  pairedTerms_join (a:=1472) (b:=50) (left:=108292) (right:=51) lowerInputPair1472 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPairs : ∃ rank : ℕ → ℕ, (∀ z < 53248, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 141 (141+1522), if p.Prime then rank (2764890/p+1)-rank p else 0) = 108343 := by
  exact ⟨tabRank, fun _ h => tabRank_sound h, (pairedTerms_sum tabRank 2764890 141 1522).symm.trans lowerInputPair1522⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPairStart : pairedTerms tabRank 5800079 180 0 = 0 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair16 : pairedTerms tabRank 5800079 180 16 = 9840 :=
  pairedTerms_join (a:=0) (b:=16) (left:=0) (right:=9840) upperInputPairStart (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair32 : pairedTerms tabRank 5800079 180 32 = 19075 :=
  pairedTerms_join (a:=16) (b:=16) (left:=9840) (right:=9235) upperInputPair16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair48 : pairedTerms tabRank 5800079 180 48 = 24654 :=
  pairedTerms_join (a:=32) (b:=16) (left:=19075) (right:=5579) upperInputPair32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair56 : pairedTerms tabRank 5800079 180 56 = 30099 :=
  pairedTerms_join (a:=48) (b:=8) (left:=24654) (right:=5445) upperInputPair48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair64 : pairedTerms tabRank 5800079 180 64 = 35371 :=
  pairedTerms_join (a:=56) (b:=8) (left:=30099) (right:=5272) upperInputPair56 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair80 : pairedTerms tabRank 5800079 180 80 = 40366 :=
  pairedTerms_join (a:=64) (b:=16) (left:=35371) (right:=4995) upperInputPair64 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair96 : pairedTerms tabRank 5800079 180 96 = 47491 :=
  pairedTerms_join (a:=80) (b:=16) (left:=40366) (right:=7125) upperInputPair80 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair112 : pairedTerms tabRank 5800079 180 112 = 54307 :=
  pairedTerms_join (a:=96) (b:=16) (left:=47491) (right:=6816) upperInputPair96 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair128 : pairedTerms tabRank 5800079 180 128 = 58573 :=
  pairedTerms_join (a:=112) (b:=16) (left:=54307) (right:=4266) upperInputPair112 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair144 : pairedTerms tabRank 5800079 180 144 = 64729 :=
  pairedTerms_join (a:=128) (b:=16) (left:=58573) (right:=6156) upperInputPair128 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair160 : pairedTerms tabRank 5800079 180 160 = 68595 :=
  pairedTerms_join (a:=144) (b:=16) (left:=64729) (right:=3866) upperInputPair144 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair176 : pairedTerms tabRank 5800079 180 176 = 74147 :=
  pairedTerms_join (a:=160) (b:=16) (left:=68595) (right:=5552) upperInputPair160 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair192 : pairedTerms tabRank 5800079 180 192 = 77727 :=
  pairedTerms_join (a:=176) (b:=16) (left:=74147) (right:=3580) upperInputPair176 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair208 : pairedTerms tabRank 5800079 180 208 = 82874 :=
  pairedTerms_join (a:=192) (b:=16) (left:=77727) (right:=5147) upperInputPair192 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair224 : pairedTerms tabRank 5800079 180 224 = 87795 :=
  pairedTerms_join (a:=208) (b:=16) (left:=82874) (right:=4921) upperInputPair208 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair240 : pairedTerms tabRank 5800079 180 240 = 90941 :=
  pairedTerms_join (a:=224) (b:=16) (left:=87795) (right:=3146) upperInputPair224 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair256 : pairedTerms tabRank 5800079 180 256 = 95506 :=
  pairedTerms_join (a:=240) (b:=16) (left:=90941) (right:=4565) upperInputPair240 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair320 : pairedTerms tabRank 5800079 180 320 = 110875 :=
  pairedTerms_join (a:=256) (b:=64) (left:=95506) (right:=15369) upperInputPair256 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair384 : pairedTerms tabRank 5800079 180 384 = 120681 :=
  pairedTerms_join (a:=320) (b:=64) (left:=110875) (right:=9806) upperInputPair320 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair448 : pairedTerms tabRank 5800079 180 448 = 132708 :=
  pairedTerms_join (a:=384) (b:=64) (left:=120681) (right:=12027) upperInputPair384 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair512 : pairedTerms tabRank 5800079 180 512 = 143440 :=
  pairedTerms_join (a:=448) (b:=64) (left:=132708) (right:=10732) upperInputPair448 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair576 : pairedTerms tabRank 5800079 180 576 = 150453 :=
  pairedTerms_join (a:=512) (b:=64) (left:=143440) (right:=7013) upperInputPair512 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair640 : pairedTerms tabRank 5800079 180 640 = 156903 :=
  pairedTerms_join (a:=576) (b:=64) (left:=150453) (right:=6450) upperInputPair576 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair704 : pairedTerms tabRank 5800079 180 704 = 165684 :=
  pairedTerms_join (a:=640) (b:=64) (left:=156903) (right:=8781) upperInputPair640 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair768 : pairedTerms tabRank 5800079 180 768 = 170975 :=
  pairedTerms_join (a:=704) (b:=64) (left:=165684) (right:=5291) upperInputPair704 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair832 : pairedTerms tabRank 5800079 180 832 = 175859 :=
  pairedTerms_join (a:=768) (b:=64) (left:=170975) (right:=4884) upperInputPair768 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair896 : pairedTerms tabRank 5800079 180 896 = 182025 :=
  pairedTerms_join (a:=832) (b:=64) (left:=175859) (right:=6166) upperInputPair832 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair960 : pairedTerms tabRank 5800079 180 960 = 186637 :=
  pairedTerms_join (a:=896) (b:=64) (left:=182025) (right:=4612) upperInputPair896 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1024 : pairedTerms tabRank 5800079 180 1024 = 190384 :=
  pairedTerms_join (a:=960) (b:=64) (left:=186637) (right:=3747) upperInputPair960 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1088 : pairedTerms tabRank 5800079 180 1088 = 193854 :=
  pairedTerms_join (a:=1024) (b:=64) (left:=190384) (right:=3470) upperInputPair1024 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1152 : pairedTerms tabRank 5800079 180 1152 = 198603 :=
  pairedTerms_join (a:=1088) (b:=64) (left:=193854) (right:=4749) upperInputPair1088 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1216 : pairedTerms tabRank 5800079 180 1216 = 200047 :=
  pairedTerms_join (a:=1152) (b:=64) (left:=198603) (right:=1444) upperInputPair1152 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1280 : pairedTerms tabRank 5800079 180 1280 = 203694 :=
  pairedTerms_join (a:=1216) (b:=64) (left:=200047) (right:=3647) upperInputPair1216 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1344 : pairedTerms tabRank 5800079 180 1344 = 206411 :=
  pairedTerms_join (a:=1280) (b:=64) (left:=203694) (right:=2717) upperInputPair1280 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1408 : pairedTerms tabRank 5800079 180 1408 = 208872 :=
  pairedTerms_join (a:=1344) (b:=64) (left:=206411) (right:=2461) upperInputPair1344 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1472 : pairedTerms tabRank 5800079 180 1472 = 211106 :=
  pairedTerms_join (a:=1408) (b:=64) (left:=208872) (right:=2234) upperInputPair1408 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1536 : pairedTerms tabRank 5800079 180 1536 = 212874 :=
  pairedTerms_join (a:=1472) (b:=64) (left:=211106) (right:=1768) upperInputPair1472 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1600 : pairedTerms tabRank 5800079 180 1600 = 214454 :=
  pairedTerms_join (a:=1536) (b:=64) (left:=212874) (right:=1580) upperInputPair1536 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1664 : pairedTerms tabRank 5800079 180 1664 = 215685 :=
  pairedTerms_join (a:=1600) (b:=64) (left:=214454) (right:=1231) upperInputPair1600 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1728 : pairedTerms tabRank 5800079 180 1728 = 217230 :=
  pairedTerms_join (a:=1664) (b:=64) (left:=215685) (right:=1545) upperInputPair1664 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1792 : pairedTerms tabRank 5800079 180 1792 = 217913 :=
  pairedTerms_join (a:=1728) (b:=64) (left:=217230) (right:=683) upperInputPair1728 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1856 : pairedTerms tabRank 5800079 180 1856 = 219202 :=
  pairedTerms_join (a:=1792) (b:=64) (left:=217913) (right:=1289) upperInputPair1792 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1920 : pairedTerms tabRank 5800079 180 1920 = 220052 :=
  pairedTerms_join (a:=1856) (b:=64) (left:=219202) (right:=850) upperInputPair1856 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair1984 : pairedTerms tabRank 5800079 180 1984 = 220721 :=
  pairedTerms_join (a:=1920) (b:=64) (left:=220052) (right:=669) upperInputPair1920 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair2048 : pairedTerms tabRank 5800079 180 2048 = 220987 :=
  pairedTerms_join (a:=1984) (b:=64) (left:=220721) (right:=266) upperInputPair1984 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair2112 : pairedTerms tabRank 5800079 180 2112 = 221340 :=
  pairedTerms_join (a:=2048) (b:=64) (left:=220987) (right:=353) upperInputPair2048 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair2176 : pairedTerms tabRank 5800079 180 2176 = 221549 :=
  pairedTerms_join (a:=2112) (b:=64) (left:=221340) (right:=209) upperInputPair2112 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair2229 : pairedTerms tabRank 5800079 180 2229 = 221615 :=
  pairedTerms_join (a:=2176) (b:=53) (left:=221549) (right:=66) upperInputPair2176 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPairs : ∃ rank : ℕ → ℕ, (∀ z < 53248, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 180 (180+2229), if p.Prime then rank (5800079/p+1)-rank p else 0) = 221615 := by
  exact ⟨tabRank, fun _ h => tabRank_sound h, (pairedTerms_sum tabRank 5800079 180 2229).symm.trans upperInputPair2229⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPairStart : pairedTerms tabRank 4169056 161 0 = 0 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair8 : pairedTerms tabRank 4169056 161 8 = 5497 :=
  pairedTerms_join (a:=0) (b:=8) (left:=0) (right:=5497) firstInputWitnessPairStart (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair16 : pairedTerms tabRank 4169056 161 16 = 8139 :=
  pairedTerms_join (a:=8) (b:=8) (left:=5497) (right:=2642) firstInputWitnessPair8 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair24 : pairedTerms tabRank 4169056 161 24 = 13223 :=
  pairedTerms_join (a:=16) (b:=8) (left:=8139) (right:=5084) firstInputWitnessPair16 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair32 : pairedTerms tabRank 4169056 161 32 = 15629 :=
  pairedTerms_join (a:=24) (b:=8) (left:=13223) (right:=2406) firstInputWitnessPair24 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair40 : pairedTerms tabRank 4169056 161 40 = 22657 :=
  pairedTerms_join (a:=32) (b:=8) (left:=15629) (right:=7028) firstInputWitnessPair32 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair48 : pairedTerms tabRank 4169056 161 48 = 22657 :=
  pairedTerms_join (a:=40) (b:=8) (left:=22657) (right:=0) firstInputWitnessPair40 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair56 : pairedTerms tabRank 4169056 161 56 = 24847 :=
  pairedTerms_join (a:=48) (b:=8) (left:=22657) (right:=2190) firstInputWitnessPair48 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair64 : pairedTerms tabRank 4169056 161 64 = 26934 :=
  pairedTerms_join (a:=56) (b:=8) (left:=24847) (right:=2087) firstInputWitnessPair56 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair72 : pairedTerms tabRank 4169056 161 72 = 31025 :=
  pairedTerms_join (a:=64) (b:=8) (left:=26934) (right:=4091) firstInputWitnessPair64 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair80 : pairedTerms tabRank 4169056 161 80 = 34980 :=
  pairedTerms_join (a:=72) (b:=8) (left:=31025) (right:=3955) firstInputWitnessPair72 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair88 : pairedTerms tabRank 4169056 161 88 = 36916 :=
  pairedTerms_join (a:=80) (b:=8) (left:=34980) (right:=1936) firstInputWitnessPair80 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair96 : pairedTerms tabRank 4169056 161 96 = 38784 :=
  pairedTerms_join (a:=88) (b:=8) (left:=36916) (right:=1868) firstInputWitnessPair88 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair104 : pairedTerms tabRank 4169056 161 104 = 42406 :=
  pairedTerms_join (a:=96) (b:=8) (left:=38784) (right:=3622) firstInputWitnessPair96 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair112 : pairedTerms tabRank 4169056 161 112 = 45901 :=
  pairedTerms_join (a:=104) (b:=8) (left:=42406) (right:=3495) firstInputWitnessPair104 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair120 : pairedTerms tabRank 4169056 161 120 = 47600 :=
  pairedTerms_join (a:=112) (b:=8) (left:=45901) (right:=1699) firstInputWitnessPair112 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair128 : pairedTerms tabRank 4169056 161 128 = 50943 :=
  pairedTerms_join (a:=120) (b:=8) (left:=47600) (right:=3343) firstInputWitnessPair120 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair136 : pairedTerms tabRank 4169056 161 136 = 52554 :=
  pairedTerms_join (a:=128) (b:=8) (left:=50943) (right:=1611) firstInputWitnessPair128 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair144 : pairedTerms tabRank 4169056 161 144 = 52554 :=
  pairedTerms_join (a:=136) (b:=8) (left:=52554) (right:=0) firstInputWitnessPair136 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair152 : pairedTerms tabRank 4169056 161 152 = 55624 :=
  pairedTerms_join (a:=144) (b:=8) (left:=52554) (right:=3070) firstInputWitnessPair144 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair160 : pairedTerms tabRank 4169056 161 160 = 58640 :=
  pairedTerms_join (a:=152) (b:=8) (left:=55624) (right:=3016) firstInputWitnessPair152 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair168 : pairedTerms tabRank 4169056 161 168 = 58640 :=
  pairedTerms_join (a:=160) (b:=8) (left:=58640) (right:=0) firstInputWitnessPair160 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair176 : pairedTerms tabRank 4169056 161 176 = 60078 :=
  pairedTerms_join (a:=168) (b:=8) (left:=58640) (right:=1438) firstInputWitnessPair168 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair184 : pairedTerms tabRank 4169056 161 184 = 61486 :=
  pairedTerms_join (a:=176) (b:=8) (left:=60078) (right:=1408) firstInputWitnessPair176 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair192 : pairedTerms tabRank 4169056 161 192 = 64221 :=
  pairedTerms_join (a:=184) (b:=8) (left:=61486) (right:=2735) firstInputWitnessPair184 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair200 : pairedTerms tabRank 4169056 161 200 = 66891 :=
  pairedTerms_join (a:=192) (b:=8) (left:=64221) (right:=2670) firstInputWitnessPair192 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair208 : pairedTerms tabRank 4169056 161 208 = 68191 :=
  pairedTerms_join (a:=200) (b:=8) (left:=66891) (right:=1300) firstInputWitnessPair200 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair216 : pairedTerms tabRank 4169056 161 216 = 69473 :=
  pairedTerms_join (a:=208) (b:=8) (left:=68191) (right:=1282) firstInputWitnessPair208 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair224 : pairedTerms tabRank 4169056 161 224 = 71982 :=
  pairedTerms_join (a:=216) (b:=8) (left:=69473) (right:=2509) firstInputWitnessPair216 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair232 : pairedTerms tabRank 4169056 161 232 = 73212 :=
  pairedTerms_join (a:=224) (b:=8) (left:=71982) (right:=1230) firstInputWitnessPair224 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair240 : pairedTerms tabRank 4169056 161 240 = 74420 :=
  pairedTerms_join (a:=232) (b:=8) (left:=73212) (right:=1208) firstInputWitnessPair232 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair248 : pairedTerms tabRank 4169056 161 248 = 75615 :=
  pairedTerms_join (a:=240) (b:=8) (left:=74420) (right:=1195) firstInputWitnessPair240 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair256 : pairedTerms tabRank 4169056 161 256 = 76788 :=
  pairedTerms_join (a:=248) (b:=8) (left:=75615) (right:=1173) firstInputWitnessPair248 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair264 : pairedTerms tabRank 4169056 161 264 = 79075 :=
  pairedTerms_join (a:=256) (b:=8) (left:=76788) (right:=2287) firstInputWitnessPair256 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair272 : pairedTerms tabRank 4169056 161 272 = 80186 :=
  pairedTerms_join (a:=264) (b:=8) (left:=79075) (right:=1111) firstInputWitnessPair264 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair280 : pairedTerms tabRank 4169056 161 280 = 82383 :=
  pairedTerms_join (a:=272) (b:=8) (left:=80186) (right:=2197) firstInputWitnessPair272 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair288 : pairedTerms tabRank 4169056 161 288 = 83461 :=
  pairedTerms_join (a:=280) (b:=8) (left:=82383) (right:=1078) firstInputWitnessPair280 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair296 : pairedTerms tabRank 4169056 161 296 = 84525 :=
  pairedTerms_join (a:=288) (b:=8) (left:=83461) (right:=1064) firstInputWitnessPair288 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair304 : pairedTerms tabRank 4169056 161 304 = 87633 :=
  pairedTerms_join (a:=296) (b:=8) (left:=84525) (right:=3108) firstInputWitnessPair296 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair312 : pairedTerms tabRank 4169056 161 312 = 88652 :=
  pairedTerms_join (a:=304) (b:=8) (left:=87633) (right:=1019) firstInputWitnessPair304 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair320 : pairedTerms tabRank 4169056 161 320 = 89645 :=
  pairedTerms_join (a:=312) (b:=8) (left:=88652) (right:=993) firstInputWitnessPair312 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair328 : pairedTerms tabRank 4169056 161 328 = 90619 :=
  pairedTerms_join (a:=320) (b:=8) (left:=89645) (right:=974) firstInputWitnessPair320 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair336 : pairedTerms tabRank 4169056 161 336 = 91585 :=
  pairedTerms_join (a:=328) (b:=8) (left:=90619) (right:=966) firstInputWitnessPair328 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair344 : pairedTerms tabRank 4169056 161 344 = 93481 :=
  pairedTerms_join (a:=336) (b:=8) (left:=91585) (right:=1896) firstInputWitnessPair336 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair352 : pairedTerms tabRank 4169056 161 352 = 94412 :=
  pairedTerms_join (a:=344) (b:=8) (left:=93481) (right:=931) firstInputWitnessPair344 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair360 : pairedTerms tabRank 4169056 161 360 = 94412 :=
  pairedTerms_join (a:=352) (b:=8) (left:=94412) (right:=0) firstInputWitnessPair352 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair368 : pairedTerms tabRank 4169056 161 368 = 96230 :=
  pairedTerms_join (a:=360) (b:=8) (left:=94412) (right:=1818) firstInputWitnessPair360 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair376 : pairedTerms tabRank 4169056 161 376 = 96230 :=
  pairedTerms_join (a:=368) (b:=8) (left:=96230) (right:=0) firstInputWitnessPair368 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair384 : pairedTerms tabRank 4169056 161 384 = 97109 :=
  pairedTerms_join (a:=376) (b:=8) (left:=96230) (right:=879) firstInputWitnessPair376 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair392 : pairedTerms tabRank 4169056 161 392 = 97977 :=
  pairedTerms_join (a:=384) (b:=8) (left:=97109) (right:=868) firstInputWitnessPair384 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair400 : pairedTerms tabRank 4169056 161 400 = 98823 :=
  pairedTerms_join (a:=392) (b:=8) (left:=97977) (right:=846) firstInputWitnessPair392 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair408 : pairedTerms tabRank 4169056 161 408 = 99660 :=
  pairedTerms_join (a:=400) (b:=8) (left:=98823) (right:=837) firstInputWitnessPair400 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair416 : pairedTerms tabRank 4169056 161 416 = 101316 :=
  pairedTerms_join (a:=408) (b:=8) (left:=99660) (right:=1656) firstInputWitnessPair408 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair424 : pairedTerms tabRank 4169056 161 424 = 102134 :=
  pairedTerms_join (a:=416) (b:=8) (left:=101316) (right:=818) firstInputWitnessPair416 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair432 : pairedTerms tabRank 4169056 161 432 = 102937 :=
  pairedTerms_join (a:=424) (b:=8) (left:=102134) (right:=803) firstInputWitnessPair424 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair440 : pairedTerms tabRank 4169056 161 440 = 104519 :=
  pairedTerms_join (a:=432) (b:=8) (left:=102937) (right:=1582) firstInputWitnessPair432 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair448 : pairedTerms tabRank 4169056 161 448 = 106073 :=
  pairedTerms_join (a:=440) (b:=8) (left:=104519) (right:=1554) firstInputWitnessPair440 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair456 : pairedTerms tabRank 4169056 161 456 = 106837 :=
  pairedTerms_join (a:=448) (b:=8) (left:=106073) (right:=764) firstInputWitnessPair448 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair464 : pairedTerms tabRank 4169056 161 464 = 108349 :=
  pairedTerms_join (a:=456) (b:=8) (left:=106837) (right:=1512) firstInputWitnessPair456 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair472 : pairedTerms tabRank 4169056 161 472 = 109089 :=
  pairedTerms_join (a:=464) (b:=8) (left:=108349) (right:=740) firstInputWitnessPair464 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair480 : pairedTerms tabRank 4169056 161 480 = 109089 :=
  pairedTerms_join (a:=472) (b:=8) (left:=109089) (right:=0) firstInputWitnessPair472 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair488 : pairedTerms tabRank 4169056 161 488 = 111260 :=
  pairedTerms_join (a:=480) (b:=8) (left:=109089) (right:=2171) firstInputWitnessPair480 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair496 : pairedTerms tabRank 4169056 161 496 = 111974 :=
  pairedTerms_join (a:=488) (b:=8) (left:=111260) (right:=714) firstInputWitnessPair488 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair504 : pairedTerms tabRank 4169056 161 504 = 113378 :=
  pairedTerms_join (a:=496) (b:=8) (left:=111974) (right:=1404) firstInputWitnessPair496 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair512 : pairedTerms tabRank 4169056 161 512 = 113378 :=
  pairedTerms_join (a:=504) (b:=8) (left:=113378) (right:=0) firstInputWitnessPair504 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair544 : pairedTerms tabRank 4169056 161 544 = 116731 :=
  pairedTerms_join (a:=512) (b:=32) (left:=113378) (right:=3353) firstInputWitnessPair512 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair576 : pairedTerms tabRank 4169056 161 576 = 119256 :=
  pairedTerms_join (a:=544) (b:=32) (left:=116731) (right:=2525) firstInputWitnessPair544 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair608 : pairedTerms tabRank 4169056 161 608 = 122258 :=
  pairedTerms_join (a:=576) (b:=32) (left:=119256) (right:=3002) firstInputWitnessPair576 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair640 : pairedTerms tabRank 4169056 161 640 = 124535 :=
  pairedTerms_join (a:=608) (b:=32) (left:=122258) (right:=2277) firstInputWitnessPair608 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair672 : pairedTerms tabRank 4169056 161 672 = 127762 :=
  pairedTerms_join (a:=640) (b:=32) (left:=124535) (right:=3227) firstInputWitnessPair640 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair704 : pairedTerms tabRank 4169056 161 704 = 130295 :=
  pairedTerms_join (a:=672) (b:=32) (left:=127762) (right:=2533) firstInputWitnessPair672 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair736 : pairedTerms tabRank 4169056 161 736 = 132237 :=
  pairedTerms_join (a:=704) (b:=32) (left:=130295) (right:=1942) firstInputWitnessPair704 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair768 : pairedTerms tabRank 4169056 161 768 = 133627 :=
  pairedTerms_join (a:=736) (b:=32) (left:=132237) (right:=1390) firstInputWitnessPair736 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair800 : pairedTerms tabRank 4169056 161 800 = 135843 :=
  pairedTerms_join (a:=768) (b:=32) (left:=133627) (right:=2216) firstInputWitnessPair768 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair832 : pairedTerms tabRank 4169056 161 832 = 137943 :=
  pairedTerms_join (a:=800) (b:=32) (left:=135843) (right:=2100) firstInputWitnessPair800 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair864 : pairedTerms tabRank 4169056 161 864 = 139931 :=
  pairedTerms_join (a:=832) (b:=32) (left:=137943) (right:=1988) firstInputWitnessPair832 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair896 : pairedTerms tabRank 4169056 161 896 = 141825 :=
  pairedTerms_join (a:=864) (b:=32) (left:=139931) (right:=1894) firstInputWitnessPair864 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair928 : pairedTerms tabRank 4169056 161 928 = 143270 :=
  pairedTerms_join (a:=896) (b:=32) (left:=141825) (right:=1445) firstInputWitnessPair896 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair960 : pairedTerms tabRank 4169056 161 960 = 145324 :=
  pairedTerms_join (a:=928) (b:=32) (left:=143270) (right:=2054) firstInputWitnessPair928 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair992 : pairedTerms tabRank 4169056 161 992 = 146299 :=
  pairedTerms_join (a:=960) (b:=32) (left:=145324) (right:=975) firstInputWitnessPair960 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1024 : pairedTerms tabRank 4169056 161 1024 = 147532 :=
  pairedTerms_join (a:=992) (b:=32) (left:=146299) (right:=1233) firstInputWitnessPair992 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1056 : pairedTerms tabRank 4169056 161 1056 = 148696 :=
  pairedTerms_join (a:=1024) (b:=32) (left:=147532) (right:=1164) firstInputWitnessPair1024 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1088 : pairedTerms tabRank 4169056 161 1088 = 150083 :=
  pairedTerms_join (a:=1056) (b:=32) (left:=148696) (right:=1387) firstInputWitnessPair1056 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1120 : pairedTerms tabRank 4169056 161 1120 = 151122 :=
  pairedTerms_join (a:=1088) (b:=32) (left:=150083) (right:=1039) firstInputWitnessPair1088 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1152 : pairedTerms tabRank 4169056 161 1152 = 152833 :=
  pairedTerms_join (a:=1120) (b:=32) (left:=151122) (right:=1711) firstInputWitnessPair1120 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1184 : pairedTerms tabRank 4169056 161 1184 = 153526 :=
  pairedTerms_join (a:=1152) (b:=32) (left:=152833) (right:=693) firstInputWitnessPair1152 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1216 : pairedTerms tabRank 4169056 161 1216 = 154181 :=
  pairedTerms_join (a:=1184) (b:=32) (left:=153526) (right:=655) firstInputWitnessPair1184 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1248 : pairedTerms tabRank 4169056 161 1248 = 154601 :=
  pairedTerms_join (a:=1216) (b:=32) (left:=154181) (right:=420) firstInputWitnessPair1216 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1280 : pairedTerms tabRank 4169056 161 1280 = 155787 :=
  pairedTerms_join (a:=1248) (b:=32) (left:=154601) (right:=1186) firstInputWitnessPair1248 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1312 : pairedTerms tabRank 4169056 161 1312 = 156712 :=
  pairedTerms_join (a:=1280) (b:=32) (left:=155787) (right:=925) firstInputWitnessPair1280 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1344 : pairedTerms tabRank 4169056 161 1344 = 157743 :=
  pairedTerms_join (a:=1312) (b:=32) (left:=156712) (right:=1031) firstInputWitnessPair1312 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1376 : pairedTerms tabRank 4169056 161 1376 = 158221 :=
  pairedTerms_join (a:=1344) (b:=32) (left:=157743) (right:=478) firstInputWitnessPair1344 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1408 : pairedTerms tabRank 4169056 161 1408 = 158946 :=
  pairedTerms_join (a:=1376) (b:=32) (left:=158221) (right:=725) firstInputWitnessPair1376 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1472 : pairedTerms tabRank 4169056 161 1472 = 160334 :=
  pairedTerms_join (a:=1408) (b:=64) (left:=158946) (right:=1388) firstInputWitnessPair1408 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1536 : pairedTerms tabRank 4169056 161 1536 = 160977 :=
  pairedTerms_join (a:=1472) (b:=64) (left:=160334) (right:=643) firstInputWitnessPair1472 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1600 : pairedTerms tabRank 4169056 161 1600 = 161866 :=
  pairedTerms_join (a:=1536) (b:=64) (left:=160977) (right:=889) firstInputWitnessPair1536 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1664 : pairedTerms tabRank 4169056 161 1664 = 162332 :=
  pairedTerms_join (a:=1600) (b:=64) (left:=161866) (right:=466) firstInputWitnessPair1600 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1728 : pairedTerms tabRank 4169056 161 1728 = 162716 :=
  pairedTerms_join (a:=1664) (b:=64) (left:=162332) (right:=384) firstInputWitnessPair1664 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1792 : pairedTerms tabRank 4169056 161 1792 = 162979 :=
  pairedTerms_join (a:=1728) (b:=64) (left:=162716) (right:=263) firstInputWitnessPair1728 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1856 : pairedTerms tabRank 4169056 161 1856 = 163097 :=
  pairedTerms_join (a:=1792) (b:=64) (left:=162979) (right:=118) firstInputWitnessPair1792 (by decide +kernel) (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1881 : pairedTerms tabRank 4169056 161 1881 = 163111 :=
  pairedTerms_join (a:=1856) (b:=25) (left:=163097) (right:=14) firstInputWitnessPair1856 (by decide +kernel) (by decide)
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
private theorem prime0 : Nat.Prime 12251549 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime1 : Nat.Prime 12251567 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime2 : Nat.Prime 12251581 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime3 : Nat.Prime 12251587 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime4 : Nat.Prime 12251597 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime5 : Nat.Prime 12251609 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime6 : Nat.Prime 12251623 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime7 : Nat.Prime 12251633 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime8 : Nat.Prime 12251641 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime9 : Nat.Prime 12251647 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime10 : Nat.Prime 12251653 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime11 : Nat.Prime 12251671 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime12 : Nat.Prime 12251677 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime13 : Nat.Prime 12251719 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime14 : Nat.Prime 12251731 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime15 : Nat.Prime 12251737 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime16 : Nat.Prime 12251741 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime17 : Nat.Prime 12251761 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime18 : Nat.Prime 12251797 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime19 : Nat.Prime 12251803 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime20 : Nat.Prime 12251807 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime21 : Nat.Prime 12251887 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime22 : Nat.Prime 12251909 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime23 : Nat.Prime 12251929 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime24 : Nat.Prime 12251963 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime25 : Nat.Prime 12251969 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime26 : Nat.Prime 12251971 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime27 : Nat.Prime 12251977 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime28 : Nat.Prime 12251983 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime29 : Nat.Prime 12252029 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime30 : Nat.Prime 12252041 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime31 : Nat.Prime 12252043 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem prime32 : Nat.Prime 12252059 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem marked_primes : ∀ p ∈ marked, Nat.Prime p := by
  simp only [marked, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff]
  exact ⟨prime0,prime1,prime2,prime3,prime4,prime5,prime6,prime7,prime8,prime9,prime10,prime11,prime12,prime13,prime14,prime15,prime16,prime17,prime18,prime19,prime20,prime21,prime22,prime23,prime24,prime25,prime26,prime27,prime28,prime29,prime30,prime31,prime32,fun _ => trivial⟩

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
private theorem inputPrime0 : Nat.Prime 2764891 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime1 : Nat.Prime 2764901 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime2 : Nat.Prime 2764903 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime3 : Nat.Prime 2764907 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime4 : Nat.Prime 2764913 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime5 : Nat.Prime 2764933 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime6 : Nat.Prime 2764939 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime7 : Nat.Prime 2764967 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime8 : Nat.Prime 2765039 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime9 : Nat.Prime 2765053 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime10 : Nat.Prime 2765093 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime11 : Nat.Prime 2765099 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime12 : Nat.Prime 2765117 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime13 : Nat.Prime 2765123 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime14 : Nat.Prime 2765131 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime15 : Nat.Prime 2765143 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime16 : Nat.Prime 2765173 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime17 : Nat.Prime 2765177 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime18 : Nat.Prime 2765183 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime19 : Nat.Prime 2765197 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime20 : Nat.Prime 2765207 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime21 : Nat.Prime 2765209 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime22 : Nat.Prime 2765219 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime23 : Nat.Prime 2765227 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime24 : Nat.Prime 2765233 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime25 : Nat.Prime 2765239 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime26 : Nat.Prime 2765251 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime27 : Nat.Prime 2765281 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime28 : Nat.Prime 2765297 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime29 : Nat.Prime 2765299 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime30 : Nat.Prime 2765303 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime31 : Nat.Prime 2765309 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime32 : Nat.Prime 2765333 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime33 : Nat.Prime 2765351 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime34 : Nat.Prime 2765363 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime35 : Nat.Prime 2765369 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime36 : Nat.Prime 2765383 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime37 : Nat.Prime 2765387 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime38 : Nat.Prime 2765419 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime39 : Nat.Prime 2765429 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime40 : Nat.Prime 2765437 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime41 : Nat.Prime 2765453 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime42 : Nat.Prime 2765461 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime43 : Nat.Prime 2765471 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime44 : Nat.Prime 2765473 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime45 : Nat.Prime 2765513 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime46 : Nat.Prime 2765519 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime47 : Nat.Prime 2765531 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime48 : Nat.Prime 2765551 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime49 : Nat.Prime 2765579 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime50 : Nat.Prime 2765591 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime51 : Nat.Prime 2765597 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime52 : Nat.Prime 2765617 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime53 : Nat.Prime 2765641 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime54 : Nat.Prime 2765671 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime55 : Nat.Prime 2765677 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime56 : Nat.Prime 2765689 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime57 : Nat.Prime 2765731 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime58 : Nat.Prime 2765753 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime59 : Nat.Prime 2765767 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime60 : Nat.Prime 2765771 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime61 : Nat.Prime 2765779 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime62 : Nat.Prime 2765783 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime63 : Nat.Prime 2765797 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime64 : Nat.Prime 2765813 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime65 : Nat.Prime 2765821 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime66 : Nat.Prime 2765831 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime67 : Nat.Prime 2765837 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime68 : Nat.Prime 2765839 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime69 : Nat.Prime 2765857 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime70 : Nat.Prime 2765863 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime71 : Nat.Prime 2765879 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime72 : Nat.Prime 2765891 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime73 : Nat.Prime 2765921 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime74 : Nat.Prime 2765927 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime75 : Nat.Prime 2765929 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime76 : Nat.Prime 2765941 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime77 : Nat.Prime 2765953 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime78 : Nat.Prime 2765969 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime79 : Nat.Prime 2765977 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime80 : Nat.Prime 2766007 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime81 : Nat.Prime 2766013 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime82 : Nat.Prime 2766059 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime83 : Nat.Prime 2766109 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime84 : Nat.Prime 2766119 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime85 : Nat.Prime 2766131 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime86 : Nat.Prime 2766151 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime87 : Nat.Prime 2766163 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime88 : Nat.Prime 2766193 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime89 : Nat.Prime 2766199 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime90 : Nat.Prime 2766217 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime91 : Nat.Prime 2766227 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime92 : Nat.Prime 2766251 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime93 : Nat.Prime 2766259 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime94 : Nat.Prime 2766263 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime95 : Nat.Prime 2766277 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime96 : Nat.Prime 2766287 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime97 : Nat.Prime 2766293 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime98 : Nat.Prime 2766301 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime99 : Nat.Prime 2766317 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime100 : Nat.Prime 2766329 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime101 : Nat.Prime 2766331 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime102 : Nat.Prime 2766341 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime103 : Nat.Prime 2766349 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime104 : Nat.Prime 2766367 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime105 : Nat.Prime 2766389 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime106 : Nat.Prime 2766431 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime107 : Nat.Prime 2766487 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime108 : Nat.Prime 2766493 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime109 : Nat.Prime 2766521 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime110 : Nat.Prime 2766539 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime111 : Nat.Prime 2766551 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime112 : Nat.Prime 2766581 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime113 : Nat.Prime 2766583 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime114 : Nat.Prime 2766593 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime115 : Nat.Prime 2766611 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime116 : Nat.Prime 2766623 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime117 : Nat.Prime 2766637 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime118 : Nat.Prime 2766649 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime119 : Nat.Prime 2766661 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime120 : Nat.Prime 2766667 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime121 : Nat.Prime 2766671 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime122 : Nat.Prime 2766677 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime123 : Nat.Prime 2766679 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime124 : Nat.Prime 2766691 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime125 : Nat.Prime 2766713 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime126 : Nat.Prime 2766727 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPrime127 : Nat.Prime 2766737 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPr_sound : ∀ p ∈ inputPr, Nat.Prime p := by
  simp only [inputPr, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff]
  exact ⟨inputPrime0,inputPrime1,inputPrime2,inputPrime3,inputPrime4,inputPrime5,inputPrime6,inputPrime7,inputPrime8,inputPrime9,inputPrime10,inputPrime11,inputPrime12,inputPrime13,inputPrime14,inputPrime15,inputPrime16,inputPrime17,inputPrime18,inputPrime19,inputPrime20,inputPrime21,inputPrime22,inputPrime23,inputPrime24,inputPrime25,inputPrime26,inputPrime27,inputPrime28,inputPrime29,inputPrime30,inputPrime31,inputPrime32,inputPrime33,inputPrime34,inputPrime35,inputPrime36,inputPrime37,inputPrime38,inputPrime39,inputPrime40,inputPrime41,inputPrime42,inputPrime43,inputPrime44,inputPrime45,inputPrime46,inputPrime47,inputPrime48,inputPrime49,inputPrime50,inputPrime51,inputPrime52,inputPrime53,inputPrime54,inputPrime55,inputPrime56,inputPrime57,inputPrime58,inputPrime59,inputPrime60,inputPrime61,inputPrime62,inputPrime63,inputPrime64,inputPrime65,inputPrime66,inputPrime67,inputPrime68,inputPrime69,inputPrime70,inputPrime71,inputPrime72,inputPrime73,inputPrime74,inputPrime75,inputPrime76,inputPrime77,inputPrime78,inputPrime79,inputPrime80,inputPrime81,inputPrime82,inputPrime83,inputPrime84,inputPrime85,inputPrime86,inputPrime87,inputPrime88,inputPrime89,inputPrime90,inputPrime91,inputPrime92,inputPrime93,inputPrime94,inputPrime95,inputPrime96,inputPrime97,inputPrime98,inputPrime99,inputPrime100,inputPrime101,inputPrime102,inputPrime103,inputPrime104,inputPrime105,inputPrime106,inputPrime107,inputPrime108,inputPrime109,inputPrime110,inputPrime111,inputPrime112,inputPrime113,inputPrime114,inputPrime115,inputPrime116,inputPrime117,inputPrime118,inputPrime119,inputPrime120,inputPrime121,inputPrime122,inputPrime123,inputPrime124,inputPrime125,inputPrime126,inputPrime127,fun _ => trivial⟩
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
private theorem partnerPrime0 : Nat.Prime 4168831 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime1 : Nat.Prime 4168861 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime2 : Nat.Prime 4168883 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime3 : Nat.Prime 4168889 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime4 : Nat.Prime 4168891 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime5 : Nat.Prime 4168933 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime6 : Nat.Prime 4168939 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime7 : Nat.Prime 4168943 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime8 : Nat.Prime 4168951 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime9 : Nat.Prime 4168981 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime10 : Nat.Prime 4168987 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime11 : Nat.Prime 4169057 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime12 : Nat.Prime 4169083 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime13 : Nat.Prime 4169093 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime14 : Nat.Prime 4169101 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime15 : Nat.Prime 4169119 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime16 : Nat.Prime 4169129 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime17 : Nat.Prime 4169147 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime18 : Nat.Prime 4169161 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime19 : Nat.Prime 4169171 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime20 : Nat.Prime 4169177 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime21 : Nat.Prime 4169203 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime22 : Nat.Prime 4169213 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime23 : Nat.Prime 4169251 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime24 : Nat.Prime 4169257 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime25 : Nat.Prime 4169273 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime26 : Nat.Prime 4169281 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime27 : Nat.Prime 4169293 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime28 : Nat.Prime 4169299 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime29 : Nat.Prime 4169327 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime30 : Nat.Prime 4169329 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime31 : Nat.Prime 4169387 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime32 : Nat.Prime 4169393 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime33 : Nat.Prime 4169401 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime34 : Nat.Prime 4169423 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime35 : Nat.Prime 4169441 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime36 : Nat.Prime 4169443 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime37 : Nat.Prime 4169453 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime38 : Nat.Prime 4169491 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime39 : Nat.Prime 4169497 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime40 : Nat.Prime 4169513 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime41 : Nat.Prime 4169521 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime42 : Nat.Prime 4169527 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime43 : Nat.Prime 4169549 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime44 : Nat.Prime 4169551 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime45 : Nat.Prime 4169579 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime46 : Nat.Prime 4169597 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime47 : Nat.Prime 4169603 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime48 : Nat.Prime 4169609 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime49 : Nat.Prime 4169621 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime50 : Nat.Prime 4169623 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime51 : Nat.Prime 4169651 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime52 : Nat.Prime 4169653 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime53 : Nat.Prime 4169657 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime54 : Nat.Prime 4169663 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime55 : Nat.Prime 4169677 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime56 : Nat.Prime 4169689 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime57 : Nat.Prime 4169713 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime58 : Nat.Prime 4169719 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime59 : Nat.Prime 4169723 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime60 : Nat.Prime 4169729 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime61 : Nat.Prime 4169731 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime62 : Nat.Prime 4169747 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime63 : Nat.Prime 4169771 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime64 : Nat.Prime 4169783 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime65 : Nat.Prime 4169807 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime66 : Nat.Prime 4169821 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime67 : Nat.Prime 4169827 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime68 : Nat.Prime 4169849 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime69 : Nat.Prime 4169909 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime70 : Nat.Prime 4169929 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime71 : Nat.Prime 4169941 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime72 : Nat.Prime 4169951 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPrime73 : Nat.Prime 4169953 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPr_sound : ∀ p ∈ partnerPr, Nat.Prime p := by
  simp only [partnerPr, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff]
  exact ⟨partnerPrime0,partnerPrime1,partnerPrime2,partnerPrime3,partnerPrime4,partnerPrime5,partnerPrime6,partnerPrime7,partnerPrime8,partnerPrime9,partnerPrime10,partnerPrime11,partnerPrime12,partnerPrime13,partnerPrime14,partnerPrime15,partnerPrime16,partnerPrime17,partnerPrime18,partnerPrime19,partnerPrime20,partnerPrime21,partnerPrime22,partnerPrime23,partnerPrime24,partnerPrime25,partnerPrime26,partnerPrime27,partnerPrime28,partnerPrime29,partnerPrime30,partnerPrime31,partnerPrime32,partnerPrime33,partnerPrime34,partnerPrime35,partnerPrime36,partnerPrime37,partnerPrime38,partnerPrime39,partnerPrime40,partnerPrime41,partnerPrime42,partnerPrime43,partnerPrime44,partnerPrime45,partnerPrime46,partnerPrime47,partnerPrime48,partnerPrime49,partnerPrime50,partnerPrime51,partnerPrime52,partnerPrime53,partnerPrime54,partnerPrime55,partnerPrime56,partnerPrime57,partnerPrime58,partnerPrime59,partnerPrime60,partnerPrime61,partnerPrime62,partnerPrime63,partnerPrime64,partnerPrime65,partnerPrime66,partnerPrime67,partnerPrime68,partnerPrime69,partnerPrime70,partnerPrime71,partnerPrime72,partnerPrime73,fun _ => trivial⟩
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
