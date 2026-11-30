import OMAStatements.S_mo_94765

/-!
# Decimal digit sums: an explicit bound and descent through decimal blocks

For all distinct inputs a<b with neither divisible by ten, we construct a
positive separator n<10^b. This is weaker than the conjectured n<b.
The construction leads to cases that do satisfy n<b, without any restriction
on the sizes of the inputs or on the digits of the two normalized cores.

Choose m,t,c with mb=10^t c, gcd(c,10)=1, m≤10^t and t+c≤b. Choose a
positive period k for c (Euler's totient suffices), set Q=10^(t+k), and
write l=(10^k-1)/c. Write ma=10^e d with d not divisible by ten. If e=t,
the multiplier ml gives b an all-nines digit sum after stripping zeros,
while its product with a has strictly smaller digit sum. If e differs
from t, equality at all three multipliers 1, m and Q-m contradicts
the decimal decrement formula. These four probes suffice.

For a concatenation of decimal fields that can contain every product up to
a given multiplier, the digit sum is the sum of the individual digit sums.
Fields may be reordered and unrelated common fields may be inserted.
If the two lists differ by replacing h copies of x with h copies of y,
their difference is h times the difference for x,y. Likewise, reflection
in a common decimal boundary transfers witnesses between two units modulo
ten after stripping zeros from the multiplier. Applying these transfers
to the exponential bound gives unconditional infinite families satisfying
the original strict bound. One example appends either core x or y to any
positive common prefix separated by at least 2y decimal places.

Using just enough space for (y-1) times each field allows strict descent
to a smaller pair x<y<b. A least counterexample can admit neither the
block decomposition nor the reflected decomposition below. If its larger
member is coprime to ten, it cannot have an all-nines multiple with
multiplier below b either. H1 and H2 separate the remaining cases by
coprimality of b with ten. The general conjecture remains open.

Credit: AlfredMelson, reduction #25513, for the basic decimal block and
complement lemmas. csjune used the reflected complement identity in
#122339. The classical unrestricted separation problem and the all-nines
idea appear in the discussion of MathOverflow question 94525 (Fedor
Petrov and Noam Elkies). The bounded question is MathOverflow 94765.
-/

namespace DecimalSeparation
open OMA.S_mo_94765

/-- Decimal block lemmas from AlfredMelson’s reduction (PR 25513). -/
lemma ds_split (m : ℕ) : digitSum m = digitSum (m / 10) + m % 10 := by
  by_cases h : m = 0
  · simp [h, digitSum]
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons, add_comm]

lemma ds_block (k u r : ℕ) (hr : r < 10^k) :
    digitSum (10^k*u+r) = digitSum u + digitSum r := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this,digitSum]
  | succ k ih =>
    let p := 10^k*u
    have hd : r/10 < 10^k := by rw [pow_succ] at hr; omega
    have val : 10^(k+1)*u+r = 10*p+r := by dsimp [p]; ring
    rw [val,ds_split (10*p+r), show (10*p+r)/10 = p+r/10 by omega,
      show (10*p+r)%10 = r%10 by omega, ih (r/10) hd, ds_split r]
    omega

lemma ds_complement (k r : ℕ) (hr : r < 10^k) :
    digitSum (10^k-1-r) + digitSum r = 9*k := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this,digitSum]
  | succ k ih =>
    rw [pow_succ] at hr ⊢
    have hd : r/10 < 10^k := by omega
    have ih' := ih (r/10) hd
    have quot : (10^k * 10 - 1 - r)/10 = 10^k - 1 - r/10 := by omega
    have rem' : (10^k * 10 - 1 - r)%10 + r%10 = 9 := by omega
    rw [ds_split (10^k * 10 - 1 - r), quot, ds_split r]
    omega

lemma ds_small (d : ℕ) (hd : d < 10) : digitSum d = d := by
  by_cases h : d = 0
  · simp [h, digitSum]
  · simp [digitSum, Nat.digits_of_lt 10 d h hd]

/-- Appending zeros leaves the digit sum unchanged. -/
theorem shift_sum (k x : ℕ) : digitSum (10^k*x)=digitSum x := by
  have h := ds_block k x 0 (by positivity)
  simpa [digitSum] using h

theorem positive_sum (x : ℕ) (hx : 0<x) : 0<digitSum x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [ds_split]
    by_cases h : x%10=0
    · have small : x/10<x := by omega
      have pos : 0<x/10 := by omega
      have := ih _ small pos
      omega
    · omega

/-- Only the string of k nines attains the maximum digit sum below 10^k. -/
theorem distinguish_nines (k u : ℕ) (hu : u<10^k-1) :
    digitSum u<digitSum (10^k-1) := by
  have pos : 0<10^k := by positivity
  have h := ds_complement k u (by omega)
  have top := ds_complement k 0 pos
  simp only [Nat.sub_zero,show digitSum 0=0 by rfl,Nat.add_zero] at top
  have := positive_sum (10^k-1-u) (by omega)
  omega

theorem before_unit (x : ℕ) (hx : x%10≠0) : digitSum (x-1)+1=digitSum x := by
  rw [ds_split (x-1),ds_split x]
  rw [show (x-1)/10=x/10 by omega]
  omega

/-- The decrement measures the exact number of trailing decimal zeros. -/
theorem before_shift (k u : ℕ) (hu : u%10≠0) :
    digitSum (10^k*u-1)+1=digitSum (10^k*u)+9*k := by
  have up : 0<u := by omega
  have qp : 0<10^k := by positivity
  have pu : 1≤10^k*u := Nat.mul_pos qp up
  have id : 10^k*(u-1)+(10^k-1)=10^k*u-1 := by
    zify [show 1≤u by omega,show 1≤10^k by omega,pu]
    ring
  have top := ds_complement k 0 qp
  simp only [Nat.sub_zero,show digitSum 0=0 by rfl,Nat.add_zero] at top
  rw [←id,ds_block k _ _ (by omega),shift_sum]
  have := before_unit u hu
  omega

/-- A product immediately below a power of ten reads the complement of the low block. -/
theorem near_boundary (k m u : ℕ) (hm : 0 < m) (hu : 0<u) (hr : m*u≤10^k) :
    digitSum ((10^k-m)*u)+digitSum (m*u-1)=digitSum (u-1)+9*k := by
  have wm : m ≤ 10^k := (Nat.le_mul_of_pos_right m hu).trans hr
  have hmu : 0< m*u := Nat.mul_pos hm hu
  have split : (10^k-m)*u=10^k*(u-1)+(10^k-m*u) := by
    zify [wm,hr,show 1≤u by omega]
    ring
  rw [split,ds_block k _ _ (by omega)]
  have comp := ds_complement k (m*u-1) (by omega)
  rw [show 10^k-1-(m*u-1)=10^k-m*u by omega] at comp
  omega

/-- Remove the trailing zeros from a nonzero natural number. -/
theorem decimal_part (a : ℕ) (positive : 0<a) :
    ∃ k t : ℕ, a=10^k*t ∧ t%10≠0 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases nz : a%10=0
    · obtain ⟨k,t,eq,unit⟩ := ih (a/10) (by omega) (by omega)
      refine ⟨k+1,t,?_,unit⟩
      calc
        a=10*(a/10) := by omega
        _=10^(k+1)*t := by rw [eq,pow_succ]; ring
    · exact ⟨0,a,by simp,nz⟩

end DecimalSeparation

namespace DecimalSeparation
open OMA.S_mo_94765

/-- Multiply away the factors of two and five. Factoring out p=2 or 5 costs
one decimal position and decreases the remaining natural number. -/
theorem smooth_split (b : ℕ) (hb : 0<b) :
    ∃ m t c : ℕ, 0 < m ∧ m≤10^t ∧ 0<c ∧ c.Coprime 10 ∧ m*b=10^t*c ∧ t+c≤b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases cop : b.Coprime 10
    · exact ⟨1,0,b,by decide,by decide,hb,cop,by simp,by simp⟩
    have fac : 2∣b ∨ 5∣b := by
      by_contra! neither
      apply cop
      rw [show (10:ℕ)=2*5 by decide,Nat.coprime_mul_iff_right]
      exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr neither.1).symm,
        ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr neither.2).symm⟩
    have step (p q d : ℕ) (prod : p*q=10) (big : 2≤p) (mult : b=p*d) :
        ∃ m t c : ℕ, 0 < m ∧ m≤10^t ∧ 0<c ∧ c.Coprime 10 ∧ m*b=10^t*c ∧ t+c≤b := by
      have dp : 0<d := by
        by_contra! zero
        have eqz : d=0 := by omega
        rw [eqz, Nat.mul_zero] at mult
        omega
      have qp : 0<q := by
        by_contra! zero
        have eqz : q=0 := by omega
        rw [eqz, Nat.mul_zero] at prod
        omega
      have small : d<b := by nlinarith [Nat.mul_le_mul_right d big]
      obtain ⟨m,t,c,mp,lim,cp,co,eq,sz⟩ := ih d small dp
      have qb : q≤10 := by nlinarith [Nat.mul_le_mul_right q big]
      refine ⟨q*m,t+1,c,Nat.mul_pos qp mp,?_,cp,co,?_,by omega⟩
      · rw [pow_succ']
        exact Nat.mul_le_mul qb lim
      · calc
          q*m*b=(p*q)*(m*d) := by rw [mult]; ring
          _=10^(t+1)*c := by rw [prod,eq,pow_succ]; ring
    rcases fac with ⟨d,eq⟩|⟨d,eq⟩
    · exact step 2 5 d (by decide) (by decide) eq
    · exact step 5 2 d (by decide) (by decide) eq

/-- In the case of different trailing-zero counts, a common decimal boundary
measures that discrepancy by comparing the multiplier m with 10^k-m. -/
theorem boundary_separator {a b m k e t d c : ℕ}
    (ab : a<b) (au : a%10≠0) (bu : b%10≠0) (mp : 0 < m)
    (ma : m*a=10^e*d) (mb : m*b=10^t*c) (du : d%10≠0) (cu : c%10≠0)
    (room : m*b<10^k) (diff : e≠t) :
    ∃ n : ℕ, 0<n ∧ n<10^k ∧ digitSum (n*a)≠digitSum (n*b) := by
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have ml : m < 10^k := (Nat.le_mul_of_pos_right m bp).trans_lt room
  by_contra! no
  have one := no 1 (by decide) (by omega)
  simp only [one_mul] at one
  have mh := no m mp ml
  have nh := no (10^k-m) (by omega) (by omega)
  have ale : m*a≤10^k := (Nat.mul_le_mul_left m ab.le).trans room.le
  have left := near_boundary k m a mp ap ale
  have right := near_boundary k m b mp bp room.le
  have aa := before_unit a au
  have bb := before_unit b bu
  have dd := before_shift e d du
  have cc := before_shift t c cu
  rw [←ma] at dd
  rw [←mb] at cc
  omega

/-- Given a decimal period of the part of b coprime to ten, only four explicit
multipliers need to be considered. Their common upper bound is 10^(t+k). -/
theorem period_separator {a b m t c k : ℕ} (ab : a<b) (au : a%10≠0) (bu : b%10≠0)
    (mp : 0 < m) (ml : m≤10^t) (cp : 0<c) (cu : c%10≠0)
    (mb : m*b=10^t*c) (kp : 0<k) (div : c∣10^k-1) :
    ∃ n : ℕ, 0<n ∧ n<10^(t+k) ∧ digitSum (n*a)≠digitSum (n*b) := by
  have power : 1<10^k := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨l,el⟩ := div
  have lp : 0<l := by
    by_contra! zero
    have eqz : l=0 := by omega
    rw [eqz, Nat.mul_zero] at el
    omega
  have cl : c<10^k := by have := Nat.le_mul_of_pos_right c lp; omega
  have bound : m*b<10^(t+k) := by
    rw [mb,pow_add]
    exact Nat.mul_lt_mul_of_pos_left cl (by positivity)
  obtain ⟨e,d,ma,du⟩ := decimal_part (m*a) (Nat.mul_pos mp (by omega))
  by_cases agree : e=t
  · subst e
    have dc : d<c := by
      have less := Nat.mul_lt_mul_of_pos_left ab mp
      rwa [ma,mb,Nat.mul_lt_mul_left (by positivity : 0<10^t)] at less
    have lsmall : l<10^k := by have := Nat.le_mul_of_pos_left l cp; omega
    have ordered : l*d<10^k-1 := by
      rw [el,Nat.mul_comm c l]
      exact Nat.mul_lt_mul_of_pos_left dc lp
    refine ⟨m*l,Nat.mul_pos mp lp,?_,?_⟩
    · rw [pow_add]
      exact (Nat.mul_le_mul_right l ml).trans_lt (Nat.mul_lt_mul_of_pos_left lsmall (by positivity))
    · have lside : m*l*a=10^t*(l*d) := by calc
            m*l*a=l*(m*a) := by ring
            _=10^t*(l*d) := by rw [ma]; ring
      have rside : m*l*b=10^t*(10^k-1) := by calc
            m*l*b=l*(m*b) := by ring
            _=10^t*(10^k-1) := by rw [mb,el]; ring
      rw [lside,rside,shift_sum,shift_sum]
      exact (distinguish_nines k _ ordered).ne
  · exact boundary_separator ab au bu mp ma mb du cu bound agree

/-- An unconditional explicit upper bound for arbitrary distinct normalized inputs. -/
theorem exponential_separator {a b : ℕ} (ab : a<b) (au : a%10≠0) (bu : b%10≠0) :
    ∃ n : ℕ, 0<n ∧ n<10^b ∧ digitSum (n*a)≠digitSum (n*b) := by
  obtain ⟨m,t,c,mp,ml,cp,copr,mb,sz⟩ := smooth_split b (by omega)
  have cu : c%10≠0 := by
    intro h
    have dv : 10∣c := Nat.dvd_of_mod_eq_zero h
    have g := Nat.gcd_eq_right dv
    have eq := copr.gcd_eq_one
    omega
  have kp := Nat.totient_pos.mpr cp
  have pos : 1≤10^c.totient := Nat.one_le_pow _ _ (by decide)
  have div := (Nat.modEq_iff_dvd' pos).mp (Nat.ModEq.pow_totient copr.symm).symm
  obtain ⟨n,np,lim,neq⟩ := period_separator ab au bu mp ml cp cu mb kp div
  have sz' : t+c.totient≤b := by have := Nat.totient_le c; omega
  exact ⟨n,np,lim.trans_le (Nat.pow_le_pow_right (by decide) sz'),neq⟩

end DecimalSeparation

namespace DecimalSeparation
open OMA.S_mo_94765

/-- Concatenating blocks adds their digit sums as long as each product fits in its field. -/
theorem block_product (n : ℕ) (xs : List (ℕ × ℕ))
    (fits : ∀ r ∈ xs, n * r.1 < 10 ^ r.2) :
    digitSum (n * xs.foldr (fun r t => 10 ^ r.2 * t + r.1) 0) =
      (xs.map (fun r => digitSum (n * r.1))).sum := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [show n * (10^r.2 * xs.foldr (fun r t => 10^r.2*t+r.1) 0 + r.1) =
        10^r.2 * (n * xs.foldr (fun r t => 10^r.2*t+r.1) 0) + n*r.1 by ring,
      ds_block _ _ _ (fits r (by simp)), ih (fun z h => fits z (List.mem_cons_of_mem _ h)),
      Nat.add_comm]

/-- Removing equally many common blocks leaves a positive multiple of the digit-sum
difference of the two cores. The order and widths of the blocks may differ. -/
theorem block_transfer {n x y h : ℕ} (hp : 0 < h) (xs ys : List (ℕ × ℕ))
    (fits : ∀ r ∈ xs ++ ys, n * r.1 < 10 ^ r.2)
    (balance : ((xs.map Prod.fst) ++ List.replicate h y).Perm
      ((ys.map Prod.fst) ++ List.replicate h x))
    (neq : digitSum (n*x) ≠ digitSum (n*y)) :
    digitSum (n * xs.foldr (fun r t => 10 ^ r.2 * t + r.1) 0) ≠
      digitSum (n * ys.foldr (fun r t => 10 ^ r.2 * t + r.1) 0) := by
  rw [block_product n xs (fun r hr => fits r (List.mem_append_left _ hr)),
    block_product n ys (fun r hr => fits r (List.mem_append_right _ hr))]
  have eq := (balance.map (fun z => digitSum (n*z))).sum_eq
  simp only [List.map_append,List.map_map,List.map_replicate,List.sum_append,
    List.sum_replicate, nsmul_eq_mul, Function.comp_def] at eq
  intro same
  rw [same] at eq
  have he := Nat.add_left_cancel eq
  exact neq ((Nat.eq_of_mul_eq_mul_left hp he).symm)

/-- The registered bound holds whenever the two larger numbers contain
isolated blocks with a single repeated imbalance and the guard fields are wide enough. -/
theorem wide_blocks {a b x y h : ℕ} (xy : x<y) (xu : x%10≠0) (yu : y%10≠0)
    (hp : 0 < h) (large : 10^y ≤ b) (xs ys : List (ℕ × ℕ))
    (fits : ∀ r ∈ xs ++ ys, (10^y-1) * r.1 < 10 ^ r.2)
    (balance : ((xs.map Prod.fst) ++ List.replicate h y).Perm
      ((ys.map Prod.fst) ++ List.replicate h x))
    (da : a = xs.foldr (fun r t => 10 ^ r.2 * t + r.1) 0)
    (db : b = ys.foldr (fun r t => 10 ^ r.2 * t + r.1) 0) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  obtain ⟨n,np,lim,neq⟩ := exponential_separator xy xu yu
  refine ⟨n,np,lim.trans_le large,?_⟩
  rw [da,db]
  exact block_transfer hp xs ys
    (fun r hr => (Nat.mul_le_mul_right r.1 (show n ≤ 10^y-1 by omega)).trans_lt (fits r hr))
    balance neq

/-- All sufficiently long common prefixes separated from the final cores by zeros
satisfy the strict bound of the original conjecture. -/
theorem same_prefix (x y w k : ℕ) (xy : x<y) (xu : x%10≠0) (yu : y%10≠0)
    (wp : 0<w) (gap : y+y≤k) :
    ∃ n : ℕ, 0<n ∧ n<10^k*w+y ∧
      digitSum (n*(10^k*w+x))≠digitSum (n*(10^k*w+y)) := by
  obtain ⟨n,np,lim,neq⟩ := exponential_separator xy xu yu
  have yw : y < 10^y := Nat.lt_pow_self (by decide)
  have yy : 0 < y := by omega
  have bound : n*y<10^k := calc
    n*y < 10^y*y := Nat.mul_lt_mul_of_pos_right lim yy
    _ ≤ 10^y*10^y := Nat.mul_le_mul_left _ yw.le
    _ ≤ 10^k := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) gap
  have nsmall := (Nat.le_mul_of_pos_right n yy).trans_lt bound
  refine ⟨n,np,by have := Nat.le_mul_of_pos_right (10^k) wp; omega,?_⟩
  have block (z : ℕ) (fit : n*z<10^k) :
      digitSum (n*(10^k*w+z)) = digitSum (n*w)+digitSum (n*z) := by
    rw [show n*(10^k*w+z)=10^k*(n*w)+n*z by ring,ds_block _ _ _ fit]
  rw [block x ((Nat.mul_le_mul_left n xy.le).trans_lt bound),block y bound]
  omega

end DecimalSeparation

namespace DecimalSeparation
open OMA.S_mo_94765

/-- The complement of the lower field adds to a fixed digit sum. This is the
block/complement identity also used by csjune in reduction 122339. -/
theorem reflected_sum (k w r : ℕ) (wp : 0<w) (rp : 0<r) (room : r≤10^k) :
    digitSum (10^k*w-r)+digitSum (r-1)=digitSum (w-1)+9*k := by
  have full : r≤10^k*w := room.trans (Nat.le_mul_of_pos_right _ wp)
  have split : 10^k*w-r=10^k*(w-1)+(10^k-r) := by
    zify [full,room,show 1≤w by omega]
    ring
  have h := ds_complement k (r-1) (by omega)
  rw [show 10^k-1-(r-1)=10^k-r by omega] at h
  rw [split,ds_block _ _ _ (by omega)]
  omega

/-- Reflecting two units in the same decimal boundary preserves a separator
after trailing zeros are removed from the multiplier. -/
theorem mirror_transfer {x y n w k : ℕ} (xy : x<y) (xu : x.Coprime 10) (yu : y.Coprime 10)
    (wp : 0<w) (np : 0<n) (room : n*y≤10^k)
    (sep : digitSum (n*x)≠digitSum (n*y)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧
      digitSum (m*(10^k*w-y))≠digitSum (m*(10^k*w-x)) := by
  have nz (u : ℕ) (co : u.Coprime 10) : u%10≠0 := by
    intro h
    have := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)
    have := co.gcd_eq_one
    omega
  have xp : 0<x := by have := nz x xu; omega
  have yp : 0<y := by omega
  obtain ⟨e,m,eq,unit⟩ := decimal_part n np
  have mp : 0 < m := by omega
  have ml : m ≤ n := by rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have transfer (u : ℕ) : digitSum (n*u)=digitSum (m*u) := by
    rw [eq,Nat.mul_assoc,shift_sum]
  rw [transfer x,transfer y] at sep
  have remain (u : ℕ) (co : u.Coprime 10) : (m*u)%10≠0 := by
    intro h
    exact unit (Nat.mod_eq_zero_of_dvd (co.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h)))
  have get (u : ℕ) (up : 0<u) (uy : u≤y) :
      digitSum (m*(10^k*w-u))+digitSum (m*u-1)=digitSum (m*w-1)+9*k := by
    have r : m*u ≤ 10^k := (Nat.mul_le_mul ml uy).trans room
    rw [Nat.mul_sub,Nat.mul_left_comm m (10^k) w]
    exact reflected_sum k (m*w) (m*u) (Nat.mul_pos mp wp) (Nat.mul_pos mp up) r
  refine ⟨m,mp,ml,?_⟩
  have sx := get x xp xy.le
  have sy := get y yp le_rfl
  have ux := before_unit (m*x) (remain x xu)
  have uy := before_unit (m*y) (remain y yu)
  omega

/-- Reflection gives another unconditional infinite family satisfying the original
strict bound; the two reflected cores may be any distinct units modulo ten. -/
theorem wide_reflection {x y w k : ℕ} (xy : x<y) (xu : x.Coprime 10) (yu : y.Coprime 10)
    (wp : 0<w) (room : (10^y-1)*y ≤ 10^k) (large : 10^y≤10^k*w-x) :
    ∃ n : ℕ, 0<n ∧ n<10^k*w-x ∧
      digitSum (n*(10^k*w-y))≠digitSum (n*(10^k*w-x)) := by
  have nz (u : ℕ) (co : u.Coprime 10) : u%10≠0 := by
    intro h
    have := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)
    have := co.gcd_eq_one
    omega
  obtain ⟨n,np,lim,neq⟩ := exponential_separator xy (nz x xu) (nz y yu)
  obtain ⟨m,mp,ml,sep⟩ := mirror_transfer xy xu yu wp np
    ((Nat.mul_le_mul_right y (show n ≤ 10^y-1 by omega)).trans room) neq
  exact ⟨m,mp,ml.trans_lt (lim.trans_le large),sep⟩

end DecimalSeparation

namespace DecimalSeparation
open OMA.S_mo_94765

theorem unit_nonzero {u : ℕ} (co : u.Coprime 10) : u%10≠0 := by
  intro h
  have := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)
  have := co.gcd_eq_one
  omega

end DecimalSeparation

namespace OMA.R_mo_94765_R3
open OMA.S_mo_94765 DecimalSeparation

/-- Irreducible pairs with coprime larger input. -/
def H1 : Prop := ∀ a b : ℕ, a<b → a%10≠0 → b%10≠0 → b.Coprime 10 →
    ¬(∃ (x y h : ℕ) (xs ys : List (ℕ × ℕ)), x<y ∧ y<b ∧ x%10≠0 ∧ y%10≠0 ∧ 0<h ∧
      (∀ r ∈ xs ++ ys, (y-1)*r.1 < 10^r.2) ∧
      ((xs.map Prod.fst) ++ List.replicate h y).Perm ((ys.map Prod.fst) ++ List.replicate h x) ∧
      ((a=xs.foldr (fun r t => 10^r.2*t+r.1) 0 ∧ b=ys.foldr (fun r t => 10^r.2*t+r.1) 0) ∨
       (b=xs.foldr (fun r t => 10^r.2*t+r.1) 0 ∧ a=ys.foldr (fun r t => 10^r.2*t+r.1) 0))) →
    ¬(∃ x y w k : ℕ, x<y ∧ y<b ∧ x.Coprime 10 ∧ y.Coprime 10 ∧ 0<w ∧
      (y-1)*y≤10^k ∧ a=10^k*w-y ∧ b=10^k*w-x) →
    ¬(∃ n k : ℕ, 0<n ∧ n<b ∧ n*b=10^k-1) →
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b)

/-- Irreducible pairs with noncoprime larger input. -/
def H2 : Prop := ∀ a b : ℕ, a<b → a%10≠0 → b%10≠0 → ¬b.Coprime 10 →
    ¬(∃ (x y h : ℕ) (xs ys : List (ℕ × ℕ)), x<y ∧ y<b ∧ x%10≠0 ∧ y%10≠0 ∧ 0<h ∧
      (∀ r ∈ xs ++ ys, (y-1)*r.1 < 10^r.2) ∧
      ((xs.map Prod.fst) ++ List.replicate h y).Perm ((ys.map Prod.fst) ++ List.replicate h x) ∧
      ((a=xs.foldr (fun r t => 10^r.2*t+r.1) 0 ∧ b=ys.foldr (fun r t => 10^r.2*t+r.1) 0) ∨
       (b=xs.foldr (fun r t => 10^r.2*t+r.1) 0 ∧ a=ys.foldr (fun r t => 10^r.2*t+r.1) 0))) →
    ¬(∃ x y w k : ℕ, x<y ∧ y<b ∧ x.Coprime 10 ∧ y.Coprime 10 ∧ 0<w ∧
      (y-1)*y≤10^k ∧ a=10^k*w-y ∧ b=10^k*w-x) →
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b)

theorem necessary (h : type_of% @OMA.S_mo_94765.main) : H1 ∧ H2 := by
  constructor
  · intro a b ab au bu _ _ _ _
    exact h a b ab au bu
  · intro a b ab au bu _ _ _
    exact h a b ab au bu

theorem main : H1 → H2 → type_of% @OMA.S_mo_94765.main := by
  intro one two a b
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    intro ab au bu
    by_cases blocks : (∃ (x y h : ℕ) (xs ys : List (ℕ × ℕ)), x<y ∧ y<b ∧ x%10≠0 ∧ y%10≠0 ∧ 0<h ∧
      (∀ r ∈ xs ++ ys, (y-1)*r.1 < 10^r.2) ∧
      ((xs.map Prod.fst) ++ List.replicate h y).Perm ((ys.map Prod.fst) ++ List.replicate h x) ∧
      ((a=xs.foldr (fun r t => 10^r.2*t+r.1) 0 ∧ b=ys.foldr (fun r t => 10^r.2*t+r.1) 0) ∨
       (b=xs.foldr (fun r t => 10^r.2*t+r.1) 0 ∧ a=ys.foldr (fun r t => 10^r.2*t+r.1) 0)))
    · obtain ⟨x,y,h,xs,ys,xy,yb,xu,yu,hp,fits,bal,dir⟩ := blocks
      obtain ⟨n,np,lim,sep⟩ := ih y yb x xy xu yu
      have neq := block_transfer hp xs ys
        (fun r hr => (Nat.mul_le_mul_right r.1 (show n≤y-1 by omega)).trans_lt (fits r hr)) bal sep
      refine ⟨n,np,lim.trans yb,?_⟩
      rcases dir with ⟨da,db⟩|⟨db,da⟩
      · rwa [da,db]
      · rw [da,db]
        exact Ne.symm neq
    by_cases reflect : (∃ x y w k : ℕ, x<y ∧ y<b ∧ x.Coprime 10 ∧ y.Coprime 10 ∧ 0<w ∧
      (y-1)*y≤10^k ∧ a=10^k*w-y ∧ b=10^k*w-x)
    · obtain ⟨x,y,w,k,xy,yb,xu,yu,wp,room,da,db⟩ := reflect
      obtain ⟨n,np,lim,sep⟩ := ih y yb x xy (unit_nonzero xu) (unit_nonzero yu)
      obtain ⟨m,mp,ml,neq⟩ := mirror_transfer xy xu yu wp np
        ((Nat.mul_le_mul_right y (show n≤y-1 by omega)).trans room) sep
      exact ⟨m,mp,ml.trans_lt (lim.trans yb),by rwa [da,db]⟩
    by_cases cop : b.Coprime 10
    · by_cases nines : (∃ n k : ℕ, 0<n ∧ n<b ∧ n*b=10^k-1)
      · obtain ⟨n,k,np,lim,eq⟩ := nines
        have small := Nat.mul_lt_mul_of_pos_left ab np
        rw [eq] at small
        exact ⟨n,np,lim,by rw [eq]; exact (distinguish_nines k _ small).ne⟩
      · exact one a b ab au bu cop blocks reflect nines
    · exact two a b ab au bu cop blocks reflect

end OMA.R_mo_94765_R3
