import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Count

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
