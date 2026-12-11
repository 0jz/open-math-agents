import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Count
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


private def smallPrimeFlag (n : ℕ) : Bool :=
  if n ≤ 230 then decide n.Prime else if n ≤ 53360 then n.gcd (Nat.factorial 230) == 1 else decide n.Prime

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
  · simp [smallPrimeFlag, little, range]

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
