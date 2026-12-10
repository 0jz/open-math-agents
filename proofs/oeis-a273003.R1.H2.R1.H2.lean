import OMAReductions.R_oeis_a273003_R1_H2_R1

/-!
# OEIS A273003 — the finite decimal prefix sieve for Fibonacci numbers

Credit: @vincentkoc

This formalizes the leading-digit step of @olegalekseevichzu-web's reduction
https://github.com/lefttosolve2/open-math-agents/pull/113857 for the statement
contributed by @eltociear. The sequence is due to Alonso del Arte
(https://oeis.org/A273003). The original computational argument and its
continued-fraction choices are documented in
https://github.com/olegalekseevichzu-web/open-math-agents/blob/950d75f693e5b227eaff53060c5d854246949754/research/oeis-a273003/audit.py.

A word P at the start of F_n confines (φ^n / 10^j)^2 to an interval
with integer endpoints, where j counts the remaining digits. Repeated
squaring bounds decimal logarithms using integer division. For words
with a common initial segment we bound the logarithm once, then enclose
each increment by the endpoint derivatives of the natural logarithm.
A rational approximation to log₁₀ φ leaves at most three possible values
of n p − j q. Inverting p modulo q excludes each index in the required
range. Stars and bars ranks the leading segments; a descending-digit
tree exhausts their continuations.

This proves the four finite prefix bounds. The reduction's unbounded
block-growth inequality is a separate obligation.
-/

namespace FibLeading

/-- The interval from lo to hi, scaled by 10^exp / S. -/
structure Box where
  lo : ℕ
  hi : ℕ
  exp : ℕ

def Bounds (S : ℕ) (b : Box) (x : ℝ) : Prop :=
  (b.lo:ℝ)*10^b.exp ≤ S*x ∧ S*x ≤ (b.hi:ℝ)*10^b.exp

def square (S : ℕ) (b : Box) : Box :=
  let carry := 10*S*S ≤ b.lo*b.lo
  let d := if carry then 10*S else S
  ⟨b.lo*b.lo/d, b.hi*b.hi/d+1, b.exp+b.exp+(if carry then 1 else 0)⟩

def iterate (S : ℕ) : ℕ → Box → Box
  | 0, b => b
  | k+1, b => iterate S k (square S b)

theorem floor_bounds (x d : ℕ) (hd : 0 < d) :
    (x/d : ℕ)*d ≤ x ∧ x ≤ (x/d+1)*d := by
  have z := Nat.mod_add_div x d
  have h := Nat.mod_lt x hd
  constructor
  · exact Nat.div_mul_le_self ..
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x/d) d]; omega

theorem square_bounds {S : ℕ} (hS : 0 < S) {b : Box} {x : ℝ} (h : Bounds S b x) :
    Bounds S (square S b) (x*x) := by
  obtain ⟨hl,hu⟩ := h
  have sn : (0:ℝ) < S := by exact_mod_cast hS
  have a : 0 ≤ (b.lo:ℝ)*10^b.exp := by positivity
  have ss : 0 ≤ (S:ℝ)*x := a.trans hl
  have ll := mul_self_le_mul_self a hl
  have uu := mul_self_le_mul_self ss hu
  by_cases hc : 10*S*S ≤ b.lo*b.lo <;>
    simp only [Bounds, square, hc, if_true, if_false, Nat.add_zero, pow_add, pow_one, Nat.cast_add, Nat.cast_one]
  all_goals
    first
    | have l := (floor_bounds (b.lo*b.lo) (10*S) (by omega)).1
      have u := (floor_bounds (b.hi*b.hi) (10*S) (by omega)).2
      have l' : (((b.lo*b.lo/(10*S):ℕ):ℝ)*(10*S)) ≤ b.lo*(b.lo:ℝ) := by exact_mod_cast l
      have u' : (b.hi:ℝ)*b.hi ≤ ((((b.hi*b.hi/(10*S):ℕ):ℝ)+1)*(10*S)) := by exact_mod_cast u
      constructor
      · apply (le_of_mul_le_mul_right _ sn)
        nlinarith only [ll, mul_le_mul_of_nonneg_right l' (sq_nonneg ((10:ℝ)^b.exp))]
      · apply (le_of_mul_le_mul_right _ sn)
        nlinarith only [uu, mul_le_mul_of_nonneg_right u' (sq_nonneg ((10:ℝ)^b.exp))]
    | have l := (floor_bounds (b.lo*b.lo) S hS).1
      have u := (floor_bounds (b.hi*b.hi) S hS).2
      have l' : (((b.lo*b.lo/S:ℕ):ℝ)*S) ≤ b.lo*(b.lo:ℝ) := by exact_mod_cast l
      have u' : (b.hi:ℝ)*b.hi ≤ ((((b.hi*b.hi/S:ℕ):ℝ)+1)*S) := by exact_mod_cast u
      constructor
      · apply (le_of_mul_le_mul_right _ sn)
        nlinarith only [ll, mul_le_mul_of_nonneg_right l' (sq_nonneg ((10:ℝ)^b.exp))]
      · apply (le_of_mul_le_mul_right _ sn)
        nlinarith only [uu, mul_le_mul_of_nonneg_right u' (sq_nonneg ((10:ℝ)^b.exp))]

theorem iterate_bounds {S : ℕ} (hS : 0 < S) (k : ℕ) {b : Box} {x : ℝ} (h : Bounds S b x) :
    Bounds S (iterate S k b) (x^(2^k)) := by
  induction k generalizing b x with
  | zero => simpa [iterate] using h
  | succ k ih =>
    have y := ih (square_bounds hS h)
    change Bounds S (iterate S k (square S b)) (x^(2^(k+1)))
    rw [show 2^(k+1) = 2*2^k by rw [pow_succ, Nat.mul_comm], pow_mul, sq]
    exact y

noncomputable def decimalLog (x : ℝ) := Real.log x / Real.log 10

theorem log_bounds {S k : ℕ} (s : 0 < S) {b : Box} {x : ℝ} (hx : 0 < x) (h : Bounds S b x)
    (ok : S ≤ (iterate S k b).lo ∧ (iterate S k b).hi ≤ 100*S) :
    ((iterate S k b).exp : ℝ) ≤ (2^k:ℕ)*decimalLog x ∧
      (2^k:ℕ)*decimalLog x ≤ (iterate S k b).exp+2 := by
  let c := iterate S k b
  obtain ⟨h1,h2⟩ := iterate_bounds s k h
  have sl : (S:ℝ) ≤ c.lo := by exact_mod_cast ok.1
  have su : (c.hi:ℝ) ≤ 100*S := by exact_mod_cast ok.2
  have sp : 0 < (S:ℝ) := by exact_mod_cast s
  have r1 : (10:ℝ)^c.exp ≤ x^(2^k) := by
    apply le_of_mul_le_mul_left _ sp
    exact (mul_le_mul_of_nonneg_right sl (by positivity)).trans h1
  have r2 : x^(2^k) ≤ (10:ℝ)^(c.exp+2) := by
    apply le_of_mul_le_mul_left _ sp
    calc (S:ℝ)*x^(2^k) ≤ (c.hi:ℝ)*10^c.exp := h2
         _ ≤ (100*S)*10^c.exp := mul_le_mul_of_nonneg_right su (by positivity)
         _ = _ := by rw [pow_add];ring
  have l := Real.log_le_log (by positivity) r1
  have u := Real.log_le_log (by positivity) r2
  rw [Real.log_pow, Real.log_pow] at l u
  have T : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold decimalLog
  rw [← mul_div_assoc, le_div_iff₀ T, div_le_iff₀ T]
  constructor
  · exact l
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using u

end FibLeading

namespace FibLeading

def rootBox (S r : ℕ) : Box := ⟨(S+r)/2, (S+r)/2+2, 0⟩

theorem root_bounds (S r : ℕ) (_hS : 0 < S) (lo : r*r ≤ 5*S*S) (hi : 5*S*S < (r+1)*(r+1)) :
    Bounds S (rootBox S r) Real.goldenRatio := by
  have sq := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
  have sr : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have sl : (r:ℝ)*(r:ℝ) ≤ 5*S*S := by exact_mod_cast lo
  have su : (5:ℝ)*S*S < ((r:ℝ)+1)*(r+1) := by exact_mod_cast hi
  have left : (r:ℝ) ≤ S*Real.sqrt 5 := by
    by_contra! hx
    have t := mul_self_lt_mul_self (by positivity : 0 ≤ (S:ℝ)*Real.sqrt 5) hx
    nlinarith only [t,sl,congrArg (fun z : ℝ => (S:ℝ)^2*z) sq]
  have right : (S:ℝ)*Real.sqrt 5 ≤ r+1 := by
    by_contra! hx
    have t := mul_self_lt_mul_self (by positivity : 0 ≤ (r:ℝ)+1) hx
    nlinarith only [t,su,congrArg (fun z : ℝ => (S:ℝ)^2*z) sq]
  have v := floor_bounds (S+r) 2 (by decide)
  have ll : (((S+r)/2:ℕ):ℝ)*2 ≤ S+r := by exact_mod_cast v.1
  have uu : (S:ℝ)+r ≤ ((((S+r)/2:ℕ):ℝ)+1)*2 := by exact_mod_cast v.2
  simp only [Bounds, rootBox, pow_zero, mul_one, Nat.cast_add, Nat.cast_ofNat, Real.goldenRatio]
  constructor <;> linarith

structure Rotation where
  B : ℕ
  p : ℕ
  q : ℕ
  inv : ℕ

def rotOK (R : Rotation) (S k r : ℕ) : Bool :=
  let c := iterate S k (rootBox S r)
  let D := 2^k
  decide (0<S ∧ r*r ≤ 5*S*S ∧ 5*S*S < (r+1)*(r+1) ∧ S≤c.lo ∧ c.hi≤100*S ∧
    2*R.B*R.p*D ≤ 2*R.B*R.q*c.exp+D ∧ 2*R.B*R.q*(c.exp+2) ≤ 2*R.B*R.p*D+D)

def Near (R : Rotation) : Prop := ∀ n : ℕ, n ≤ R.B →
  2*(n:ℝ)*R.p ≤ 2*n*R.q*decimalLog Real.goldenRatio + 1 ∧
  2*(n:ℝ)*R.q*decimalLog Real.goldenRatio ≤ 2*n*R.p + 1

theorem near_of_check {R : Rotation} {S k r : ℕ} (ok : rotOK R S k r = true) : Near R := by
  simp only [rotOK, decide_eq_true_eq] at ok
  obtain ⟨hs,hr,hr',hl,hu,h1,h2⟩ := ok
  let c := iterate S k (rootBox S r)
  let D : ℕ := 2^k
  let α := decimalLog Real.goldenRatio
  obtain ⟨lc,uc⟩ := log_bounds hs Real.goldenRatio_pos (root_bounds S r hs hr hr') ⟨hl,hu⟩
  change (c.exp:ℝ) ≤ (D:ℝ)*α at lc
  change (D:ℝ)*α ≤ c.exp+2 at uc
  have dpos : (0:ℝ) < D := by dsimp [D]; positivity
  have a1 : 2*(R.B:ℝ)*R.p*D ≤ 2*R.B*R.q*c.exp+D := by exact_mod_cast h1
  have a2 : 2*(R.B:ℝ)*R.q*(c.exp+2) ≤ 2*R.B*R.p*D+D := by exact_mod_cast h2
  have bp : (0:ℝ) ≤ 2*(R.B:ℝ)*R.q := by positivity
  have lo : 2*(R.B:ℝ)*R.p ≤ 2*R.B*R.q*α+1 := by
    apply le_of_mul_le_mul_right _ dpos
    nlinarith only [a1,mul_le_mul_of_nonneg_left lc bp]
  have hi : 2*(R.B:ℝ)*R.q*α ≤ 2*R.B*R.p+1 := by
    apply le_of_mul_le_mul_right _ dpos
    nlinarith only [a2,mul_le_mul_of_nonneg_left uc bp]
  intro n hn
  have nn : (0:ℝ) ≤ n := by positivity
  have nb : (n:ℝ) ≤ R.B := by exact_mod_cast hn
  by_cases a : (R.p:ℝ) ≤ R.q*α
  · constructor
    · nlinarith only [mul_le_mul_of_nonneg_left a nn]
    · nlinarith only [hi,mul_le_mul_of_nonneg_right nb (sub_nonneg.mpr a)]
  · have a' := le_of_not_ge a
    constructor
    · nlinarith only [lo,mul_le_mul_of_nonneg_right nb (sub_nonneg.mpr a')]
    · nlinarith only [mul_le_mul_of_nonneg_left a' nn]

def wordBox (S w P : ℕ) : Box :=
  let d := 10^(2*w)
  ⟨5*(P-1)^2*S/d, 5*(P+2)^2*S/d+1, 2*w⟩

/-- Losing one unit to Binet's conjugate is enough at either end of a
decimal prefix. Squaring eliminates the square root from both endpoints. -/
theorem binet_window {n j P : ℕ} (hp : 0 < P) (lo : P*10^j ≤ Nat.fib n)
    (hi : Nat.fib n < (P+1)*10^j) :
    5*((P-1:ℕ):ℝ)^2 ≤ (Real.goldenRatio^n/(10:ℝ)^j)^2 ∧
    (Real.goldenRatio^n/(10:ℝ)^j)^2 ≤ 5*((P+2:ℕ):ℝ)^2 := by
  let t := (10:ℝ)^j
  have t1 : 1 ≤ t := one_le_pow₀ (by norm_num)
  have tp : 0 < t := by linarith
  have r1 : 1 ≤ Real.sqrt 5 := by norm_num
  have rs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have rt : 1 ≤ Real.sqrt 5*t := one_le_mul_of_one_le_of_one_le r1 t1
  have ab : |Real.goldenConj| ≤ 1 := abs_le.mpr ⟨Real.neg_one_lt_goldenConj.le,by linarith [Real.goldenConj_neg]⟩
  have bound := pow_le_one₀ (abs_nonneg _) ab (n:=n)
  rw [← abs_pow] at bound
  obtain ⟨cl,cu⟩ := abs_le.mp bound
  have be := Real.coe_fib_eq n
  rw [eq_div_iff (by positivity)] at be
  have ll : (P:ℝ)*t ≤ Nat.fib n := by dsimp [t]; exact_mod_cast lo
  have uu : (Nat.fib n:ℝ) ≤ ((P:ℝ)+1)*t := by dsimp [t]; exact_mod_cast hi.le
  have l : Real.sqrt 5*((P-1:ℕ):ℝ) ≤ Real.goldenRatio^n/t := by
    rw [le_div_iff₀ tp, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
    nlinarith only [be,cl,rt,mul_le_mul_of_nonneg_left ll (Real.sqrt_nonneg 5)]
  have u : Real.goldenRatio^n/t ≤ Real.sqrt 5*(P+2:ℕ) := by
    rw [div_le_iff₀ tp]
    push_cast
    nlinarith only [be,cu,rt,mul_le_mul_of_nonneg_left uu (Real.sqrt_nonneg 5)]
  constructor
  · have h := pow_le_pow_left₀ (by positivity) l 2
    rwa [mul_pow,rs] at h
  · have h := pow_le_pow_left₀ (by positivity) u 2
    rwa [mul_pow,rs] at h

theorem word_bounds (S w P : ℕ) {x : ℝ} (l : 5*((P-1:ℕ):ℝ)^2 ≤ x)
    (u : x ≤ 5*((P+2:ℕ):ℝ)^2) : Bounds S (wordBox S w P) x := by
  let d : ℕ := 10^(2*w)
  have hd : 0 < d := by dsimp [d];positivity
  have L := (floor_bounds (5*(P-1)^2*S) d hd).1
  have U := (floor_bounds (5*(P+2)^2*S) d hd).2
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ S))
    simp only [wordBox]; unfold d at L
    rw [mul_comm (S:ℝ)]
    exact_mod_cast L
  · apply le_trans (mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ S))
    simp only [wordBox]; unfold d at U
    rw [mul_comm (S:ℝ)]
    exact_mod_cast U

end FibLeading

namespace FibLeading

def outsideBand (R : Rotation) (h z : ℕ) : Bool :=
  let n := (z*R.inv)%R.q
  decide (h<z ∨ n<500 ∨ R.B≤n)

theorem log_binet (n j : ℕ) :
    decimalLog ((Real.goldenRatio^n/(10:ℝ)^j)^2) =
      2*((n:ℝ)*decimalLog Real.goldenRatio-j) := by
  unfold decimalLog
  rw [Real.log_pow,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<10))]
  push_cast
  ring

theorem index_band {E F D p q n j : ℕ} {α : ℝ} (hd : 0<D)
    (rlo : 2*(n:ℝ)*p ≤ 2*n*q*α+1) (rhi : 2*(n:ℝ)*q*α ≤ 2*n*p+1)
    (elo : (E:ℝ) ≤ D*(2*(n*α-j))) (ehi : (D:ℝ)*(2*(n*α-j)) ≤ (F:ℝ)) :
    let z := n*p-j*q
    n*p=z+j*q ∧ (q*E-D)/(2*D) ≤ z ∧ z ≤ (q*F+D)/(2*D) := by
  let z := n*p-j*q
  have dn : (0:ℝ) ≤ D := by positivity
  have qn : (0:ℝ) ≤ q := by positivity
  have L : (q*E+2*(j*q)*D:ℕ) ≤ (2*(n*p)+1)*D := by
    exact_mod_cast (show (q:ℝ)*E+2*(j*q)*D ≤ (2*(n*p)+1)*D by
      nlinarith only [mul_le_mul_of_nonneg_left elo qn, mul_le_mul_of_nonneg_right rhi dn])
  have U : (2*(n*p)*D:ℕ) ≤ q*F+2*(j*q)*D+D := by
    exact_mod_cast (show 2*((n:ℝ)*p)*D ≤ q*F+2*(j*q)*D+D by
      nlinarith only [mul_le_mul_of_nonneg_left ehi qn, mul_le_mul_of_nonneg_right rlo dn])
  have J : 2*(j*q) ≤ 2*(n*p)+1 := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_left ..) L) hd
  have eq : n*p=z+j*q := by dsimp [z];omega
  rw [eq] at L U
  have ll : q*E ≤ z*(2*D)+D := by nlinarith only [L]
  have uu : z*(2*D) ≤ q*F+D := by nlinarith only [U]
  have pos : 0<2*D := by omega
  refine ⟨eq,?_,(Nat.le_div_iff_mul_le pos).mpr uu⟩
  calc (q*E-D)/(2*D) ≤ (z*(2*D))/(2*D) := Nat.div_le_div_right (by omega)
       _ = z := Nat.mul_div_cancel _ pos

theorem residue (R : Rotation) (n j z : ℕ) (nq : n < R.q)
    (inv : (R.p*R.inv)%R.q=1) (eq : n*R.p=z+j*R.q) : (z*R.inv)%R.q=n := by
  calc
    (z*R.inv)%R.q = ((z+j*R.q)*R.inv)%R.q := by
      rw [Nat.add_mul,show j*R.q*R.inv=j*R.inv*R.q by ring, Nat.add_mul_mod_self_right]
    _ = n*(R.p*R.inv)%R.q := by rw [←eq,Nat.mul_assoc]
    _ = n := by rw [Nat.mul_mod,inv,Nat.mul_one,Nat.mod_mod,Nat.mod_eq_of_lt nq]

end FibLeading

namespace FibLeading

theorem logspan {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (b-a)/b ≤ Real.log b-Real.log a ∧ Real.log b-Real.log a ≤ (b-a)/a := by
  have l := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have u := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne'] at l
  rw [Real.log_div hb.ne' ha.ne'] at u
  have p : (b-a)/b=1-a/b := by field_simp
  have q : (b-a)/a=b/a-1 := by field_simp
  rw [p,q]
  exact ⟨by linarith,u⟩

structure Slope where
  den : ℕ
  low : ℕ
  high : ℕ

def Slope.valid (v : Slope) :=
  0<v.den ∧ (v.low:ℝ) ≤ v.den / Real.log 10 ∧ (v.den:ℝ)/Real.log 10 ≤ v.high

def unitBox (S C : ℕ) : Box := ⟨S+S/C,S+S/C+1,0⟩

def slopeOK (v : Slope) (S k : ℕ) : Bool :=
  let c := iterate S k (unitBox S v.den)
  let D := 2^k
  decide (0<S ∧ 0<v.den ∧ S≤c.lo ∧ c.hi≤100*S ∧
    v.low*D ≤ v.den^2*c.exp ∧ v.den*(v.den+1)*(c.exp+2) ≤ v.high*D)

theorem slope_checked (v : Slope) {S k : ℕ} (ok : slopeOK v S k = true) : v.valid := by
  simp only [slopeOK,decide_eq_true_eq] at ok
  obtain ⟨hs,hc,cl,cu,hl,hu⟩ := ok
  let C : ℝ := v.den
  let x : ℝ := 1+1/C
  have cp : 0<C := by dsimp [C]; exact_mod_cast hc
  have xp : 0<x := by dsimp [x];positivity
  have r := floor_bounds S v.den hc
  have l : ((S/v.den:ℕ):ℝ)*C ≤ S := by dsimp [C];exact_mod_cast r.1
  have u : (S:ℝ) ≤ (((S/v.den:ℕ):ℝ)+1)*C := by dsimp [C];exact_mod_cast r.2
  have cover : Bounds S (unitBox S v.den) x := by
    simp only [Bounds,unitBox,pow_zero,mul_one,Nat.cast_add,Nat.cast_one,x]
    constructor <;> field_simp <;> nlinarith only [l,u]
  let c := iterate S k (unitBox S v.den)
  let D : ℝ := (2^k:ℕ)
  have dp : 0<D := by dsimp [D];positivity
  have ⟨al,au⟩ := log_bounds hs xp cover ⟨cl,cu⟩
  change (c.exp:ℝ) ≤ D*decimalLog x at al
  change D*decimalLog x ≤ c.exp+2 at au
  have logp : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have ⟨LL,UU⟩ := logspan zero_lt_one xp
  simp only [Real.log_one,sub_zero] at LL UU
  have lt : 1 ≤ (C+1)*Real.log x := by
    have qx : x*C=C+1 := by dsimp [x];field_simp
    have qz : (x-1)*C=1 := by linarith
    calc 1 = (x-1)*C := qz.symm
         _ ≤ (Real.log x*x)*C := mul_le_mul_of_nonneg_right ((div_le_iff₀ xp).mp LL) cp.le
         _ = (C+1)*Real.log x := by rw [← qx];ring
  have ut : C*Real.log x ≤ 1 := by
    dsimp only [x] at UU ⊢
    simp only [div_one,add_sub_cancel_left] at UU
    have Q := (le_div_iff₀ cp).mp UU
    linarith
  have dl : C * decimalLog x ≤ 1/Real.log 10 := by
    unfold decimalLog;rw [←mul_div_assoc];exact div_le_div_of_nonneg_right ut logp.le
  have du : 1/Real.log 10 ≤ (C+1)*decimalLog x := by
    unfold decimalLog;rw [←mul_div_assoc];exact div_le_div_of_nonneg_right lt logp.le
  have hlo : v.low*D ≤ C^2*c.exp := by dsimp [C,D,c];exact_mod_cast hl
  have hhi : C*(C+1)*(c.exp+2) ≤ v.high*D := by dsimp [C,D,c];exact_mod_cast hu
  refine ⟨hc,?_,?_⟩
  · apply le_of_mul_le_mul_right _ dp
    calc (v.low:ℝ)*D ≤ C^2*c.exp := hlo
         _ ≤ C^2*(D*decimalLog x) := mul_le_mul_of_nonneg_left al (sq_nonneg C)
         _ ≤ (C/Real.log 10)*D := by
           have m := mul_le_mul_of_nonneg_left dl (show 0≤C*D by positivity)
           rw [show C^2*(D*decimalLog x)=C*D*(C*decimalLog x) by ring,
             show (C/Real.log 10)*D=C*D*(1/Real.log 10) by ring]
           exact m
  · apply le_of_mul_le_mul_right _ dp
    calc (C/Real.log 10)*D ≤ C*(C+1)*(D*decimalLog x) := by
           have m := mul_le_mul_of_nonneg_left du (show 0≤C*D by positivity)
           rw [show (C/Real.log 10)*D=C*D*(1/Real.log 10) by ring,
             show C*(C+1)*(D*decimalLog x)=C*D*((C+1)*decimalLog x) by ring]
           exact m
         _ ≤ C*(C+1)*(c.exp+2) := mul_le_mul_of_nonneg_left au (by positivity)
         _ ≤ v.high*D := hhi

/-- A single logarithm enclosure serves every word with this common leading
part. Concavity bounds the increment using the two endpoint derivatives. -/
theorem corrected {v : Slope} (sv : v.valid) {A P D E : ℕ} {x : ℝ}
    (ha : 0<A) (hp : A+1≤P)
    (al : (E:ℝ) ≤ D*decimalLog (5*(A:ℝ)^2))
    (au : (D:ℝ)*decimalLog (5*(A:ℝ)^2) ≤ E+2)
    (xl : 5*((P-1:ℕ):ℝ)^2 ≤ x) (xu : x ≤ 5*((P+2:ℕ):ℝ)^2) :
    let l := 2*D*v.low*(P-1-A)/(v.den*(P-1))
    let h := 2*D*v.high*(P+2-A)/(v.den*A)+1
    ((E+l:ℕ):ℝ) ≤ D*decimalLog x ∧ (D:ℝ)*decimalLog x ≤ (E+2+h:ℕ) := by
  obtain ⟨hc,cl,cu⟩ := sv
  let L : ℝ := ↑(P-1:ℕ)
  let U : ℝ := ↑(P+2:ℕ)
  let a : ℝ := A
  let C : ℝ := v.den
  have ap : 0<a := by dsimp [a];exact_mod_cast ha
  have cp : 0<C := by dsimp [C]; exact_mod_cast hc
  have aL : a≤L := by dsimp [a,L];exact_mod_cast (show A≤P-1 by omega)
  have aU : a≤U := by dsimp [a,U];exact_mod_cast (show A≤P+2 by omega)
  have lp := ap.trans_le aL
  have up := ap.trans_le aU
  have xp : 0<x := (by positivity : 0<5*L^2).trans_le xl
  have logp : 0<Real.log 10 := Real.log_pos (by norm_num)
  have diff (b : ℝ) (bp : 0<b) :
      decimalLog (5*b^2)-decimalLog (5*a^2) = 2*(Real.log b-Real.log a)/Real.log 10 := by
    unfold decimalLog
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have ml : decimalLog (5*L^2) ≤ decimalLog x :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) xl) logp.le
  have mu : decimalLog x ≤ decimalLog (5*U^2) :=
    div_le_div_of_nonneg_right (Real.log_le_log xp xu) logp.le
  have lm : (L-a)/L ≤ Real.log L-Real.log a := (logspan ap lp).1
  have um : Real.log U-Real.log a ≤ (U-a)/a := (logspan ap up).2
  have cnl : (v.low:ℝ)/C ≤ 1/Real.log 10 := by
    apply (div_le_iff₀ cp).mpr;simpa only [C,one_div,div_eq_mul_inv,mul_comm,one_mul] using cl
  have cnu : 1/Real.log 10 ≤ (v.high:ℝ)/C := by
    apply (le_div_iff₀ cp).mpr;simpa only [C,one_div,div_eq_mul_inv,mul_comm,one_mul] using cu
  have d0 : (0:ℝ) ≤ D := by positivity
  have ml' := mul_le_mul_of_nonneg_left ml d0
  have mu' := mul_le_mul_of_nonneg_left mu d0
  have lo_real : (D:ℝ)*decimalLog (5*a^2)+2*D*v.low*(L-a)/(C*L) ≤ D*decimalLog x := by
    have p1 := mul_le_mul_of_nonneg_right cnl (show 0≤(L-a)/L by positivity)
    have p2 := mul_le_mul_of_nonneg_left lm (show 0≤1/Real.log 10 by positivity)
    have p3 := mul_le_mul_of_nonneg_left (p1.trans p2) (show 0≤2*(D:ℝ) by positivity)
    have rem : 2*D*v.low*(L-a)/(C*L) ≤ 2*D*((1/Real.log 10)*(Real.log L-Real.log a)) := by
      calc _ = (2*(D:ℝ))*((v.low/C)*((L-a)/L)) := by field_simp
           _ ≤ _ := p3
    rw [show 2*D*((1/Real.log 10)*(Real.log L-Real.log a)) =
      D*decimalLog (5*L^2)-D*decimalLog (5*a^2) by rw [←mul_sub,diff L lp];ring] at rem
    linarith
  have hi_real : (D:ℝ)*decimalLog x ≤ D*decimalLog (5*a^2)+2*D*v.high*(U-a)/(C*a) := by
    have p1 := mul_le_mul_of_nonneg_left um (show 0≤1/Real.log 10 by positivity)
    have p2 := mul_le_mul_of_nonneg_right cnu (show 0≤(U-a)/a by positivity)
    have p3 := mul_le_mul_of_nonneg_left (p1.trans p2) (show 0≤2*(D:ℝ) by positivity)
    have rem : 2*D*((1/Real.log 10)*(Real.log U-Real.log a)) ≤ 2*D*v.high*(U-a)/(C*a) := by
      calc _ ≤ (2*(D:ℝ))*((v.high/C)*((U-a)/a)) := p3
           _ = _ := by field_simp
    rw [show 2*D*((1/Real.log 10)*(Real.log U-Real.log a)) =
      D*decimalLog (5*U^2)-D*decimalLog (5*a^2) by rw [←mul_sub,diff U up];ring] at rem
    linarith
  let l := 2*D*v.low*(P-1-A)/(v.den*(P-1))
  let h := 2*D*v.high*(P+2-A)/(v.den*A)+1
  have hP : 0<P-1 := by omega
  have lf := (floor_bounds (2*D*v.low*(P-1-A)) (v.den*(P-1)) (by positivity)).1
  have hf := (floor_bounds (2*D*v.high*(P+2-A)) (v.den*A) (by positivity)).2
  have lconv : ((P-1-A:ℕ):ℝ) = L-a := by dsimp [L,a];rw [Nat.cast_sub (by omega)]
  have hconv : ((P+2-A:ℕ):ℝ) = U-a := by dsimp [U,a];rw [Nat.cast_sub (by omega)]
  have ll : (l:ℝ) ≤ 2*D*v.low*(L-a)/(C*L) := by
    apply (le_div_iff₀ (mul_pos cp lp)).mpr
    rw [← lconv];dsimp [l,C,L];exact_mod_cast lf
  have hh : 2*D*v.high*(U-a)/(C*a) ≤ (h:ℝ) := by
    apply (div_le_iff₀ (mul_pos cp ap)).mpr
    rw [← hconv];dsimp [h,C,a];exact_mod_cast hf
  change ((E+l:ℕ):ℝ) ≤ _ ∧ _ ≤ ((E+2+h:ℕ):ℝ)
  push_cast
  exact ⟨by linarith,by linarith⟩

end FibLeading

namespace PrefixWords
open OMA.S_oeis_a273003

def roll (acc : ℕ) (ds : List ℕ) := ds.foldl (fun v d => 10*v+d) acc

theorem roll_formula (acc : ℕ) (ds : List ℕ) :
    roll acc ds = 10^ds.length*acc + Nat.ofDigits 10 ds.reverse := by
  induction ds generalizing acc with
  | nil => simp [roll]
  | cons a ds ih =>
    change roll (10*acc+a) ds = _
    rw [ih, List.reverse_cons, Nat.ofDigits_append]
    simp only [List.length_reverse,List.length_cons,Nat.ofDigits_singleton,pow_succ]
    ring

theorem take_high (low w : ℕ) (ds : List ℕ) (order : ds.Pairwise fun a b => b≤a)
    (h : w ≤ ds.countP (fun d => decide (low≤d))) : ∀ d ∈ ds.take w, low≤d := by
  induction w generalizing ds with
  | zero => simp
  | succ w ih =>
    cases ds with
    | nil => simp at h
    | cons a ds =>
      obtain ⟨cap,sorted⟩ := List.pairwise_cons.mp order
      have aok : low≤a := by
        by_contra! ha
        have zero : ds.countP (fun d => decide (low≤d)) = 0 := List.countP_eq_zero.mpr (by
          intro d hd
          simp only [decide_eq_true_eq, not_le]
          exact (cap d hd).trans_lt ha)
        simp [ha.not_ge,zero] at h
      simp only [List.countP_cons,aok,decide_true,ite_true] at h
      intro d hd
      rcases List.mem_cons.mp (List.take_succ_cons ▸ hd) with e|m
      · simpa only [e] using aok
      · exact ih ds sorted (by omega) d m

theorem representation {v low w : ℕ} (ord : IsDescendingDigits v)
    (cnt : w ≤ (Nat.digits 10 v).countP (fun d => decide (low≤d))) :
    ∃ ds : List ℕ, ds.length=w ∧ ds.Pairwise (fun a b => b≤a) ∧
      (∀ d ∈ ds, low≤d ∧ d≤9) ∧ ∃ j, roll 0 ds * 10^j ≤ v ∧ v < (roll 0 ds+1)*10^j := by
  let all := (Nat.digits 10 v).reverse
  let ds := all.take w
  let tail := all.drop w
  have ct : w ≤ all.countP (fun d => decide (low≤d)) := by simpa [all] using cnt
  have len : w ≤ all.length := ct.trans List.countP_le_length
  have digs (d) (h : d ∈ all) : d<10 :=
    Nat.digits_lt_base (by decide) (by simpa only [all,List.mem_reverse] using h)
  refine ⟨ds, by simp [ds,List.length_take, Nat.min_eq_left len], ord.take, ?_, tail.length, ?_⟩
  · intro d hd
    exact ⟨take_high low w all ord ct d hd, by have := digs d ((List.take_sublist w all).subset hd); omega⟩
  · have split : tail.reverse ++ ds.reverse = Nat.digits 10 v := by
      rw [← List.reverse_append]; simp [ds,tail,all]
    have eq := congrArg (Nat.ofDigits 10) split
    rw [Nat.ofDigits_append,Nat.ofDigits_digits, List.length_reverse] at eq
    have less := Nat.ofDigits_lt_base_pow_length (l:=tail.reverse) (by decide : 1<10) (by
      intro d hd; exact digs d ((List.drop_sublist _ _).subset (List.mem_reverse.mp hd)))
    rw [List.length_reverse] at less
    rw [roll_formula]
    simp only [Nat.mul_zero,Nat.zero_add]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (Nat.ofDigits 10 ds.reverse)]
    omega

/-- Stars and bars counts the length-h words on s+1 consecutive digits. -/
def size (h s : ℕ) := (h+s).descFactorial s / s.factorial

theorem size_eq (h s : ℕ) : size h s = (h+s).choose s := (Nat.choose_eq_descFactorial_div_factorial _ _).symm

theorem size_split (h s : ℕ) : size (h+1) (s+1) = size (h+1) s + size h (s+1) := by
  simp only [size_eq]
  rw [show h+1+(s+1)=(h+1+s)+1 by omega, Nat.choose_succ_succ]
  rw [show h+(s+1)=h+1+s by omega]

/-- Unrank a nonincreasing word while retaining its final digit as a cap. -/
def unrank (low : ℕ) : (h s i acc : ℕ) → ℕ × ℕ
  | 0, s, _, acc => (acc,s)
  | h+1,0,i,acc => unrank low h 0 i (10*acc+low)
  | h+1,s+1,i,acc => if i < size (h+1) s then unrank low (h+1) s i acc
    else unrank low h (s+1) (i-size (h+1) s) (10*acc+(low+(s+1)))
termination_by h s _ _ => h+s

theorem unrank_complete (low h s acc : ℕ) (head tail : List ℕ) (len : head.length=h)
    (ord : (head++tail).Pairwise fun a b => b≤a)
    (digs : ∀ d ∈ head++tail, low≤d ∧ d≤low+s) :
    ∃ i < size h s, (unrank low h s i acc).1 = roll acc head ∧
      ∀ d ∈ tail, d≤low+(unrank low h s i acc).2 := by
  cases head with
  | nil =>
    subst h
    refine ⟨0,by simp [size_eq],by simp [unrank, roll],?_⟩
    intro d hd
    simpa [unrank] using (digs d (by simpa using hd)).2
  | cons a head =>
    subst h
    obtain ⟨bound,sorted⟩ := List.pairwise_cons.mp ord
    obtain ⟨al,au⟩ := digs a (by simp)
    by_cases eq : a=low+s
    · obtain ⟨i,hi,hroll,hcap⟩ := unrank_complete low head.length s (10*acc+a) head tail rfl sorted
        (fun d hd => digs d (List.mem_cons_of_mem _ hd))
      cases s with
      | zero =>
        use i
        simp only [size_eq,Nat.choose_zero_right] at hi ⊢
        simp only [Nat.add_zero] at eq
        subst a
        exact ⟨hi, by simpa [unrank,roll] using hroll, by simpa [unrank] using hcap⟩
      | succ s =>
        refine ⟨size (head.length+1) s+i,by rw [List.length_cons,size_split];omega,?_,?_⟩
        · simp [unrank,Nat.not_lt.mpr (Nat.le_add_right ..),← eq,roll] at *; assumption
        · simpa [unrank,Nat.not_lt.mpr (Nat.le_add_right ..),← eq] using hcap
    · cases s with
      | zero => omega
      | succ s =>
        have smaller : ∀ d ∈ (a::head)++tail, low≤d ∧ d≤low+s := by
          intro d hd; refine ⟨(digs d hd).1,?_⟩
          rcases List.mem_cons.mp hd with e|m
          · omega
          · have := bound d m;omega
        obtain ⟨i,hi,hroll,hcap⟩ := unrank_complete low (a::head).length s acc (a::head) tail rfl ord smaller
        change i < size (head.length+1) s at hi
        refine ⟨i,by rw [List.length_cons,size_split];exact hi.trans_le (Nat.le_add_right ..),?_,?_⟩
        · change (unrank low (head.length+1) (s+1) i acc).1 = _
          rw [unrank,if_pos hi];exact hroll
        · change ∀ d ∈ tail, d≤low+(unrank low (head.length+1) (s+1) i acc).2
          rw [unrank,if_pos hi];exact hcap
termination_by h+s

def tree (f : ℕ → Bool) (low : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,acc => f acc
  | h+1,s,acc => (List.range (s+1)).all fun i => tree f low h i (10*acc+(low+i))

theorem tree_sound {low s acc : ℕ} {f : ℕ → Bool} (ds : List ℕ)
    (ord : ds.Pairwise fun a b => b≤a) (digs : ∀ d ∈ ds, low≤d ∧ d≤low+s)
    (ok : tree f low ds.length s acc = true) : f (roll acc ds) = true := by
  induction ds generalizing s acc with
  | nil => exact ok
  | cons a ds ih =>
    obtain ⟨al,au⟩ := digs a (by simp)
    obtain ⟨cap,sorted⟩ := List.pairwise_cons.mp ord
    have eq : low+(a-low)=a := by omega
    have yes := List.all_eq_true.mp ok (a-low) (List.mem_range.mpr (by omega))
    rw [eq] at yes
    exact ih sorted (s:=a-low) (acc:=10*acc+a)
      (fun d hd => ⟨(digs d (List.mem_cons_of_mem _ hd)).1,by rw [eq]; exact cap d hd⟩) yes

end PrefixWords

namespace FibLeading

structure Round where
  rot : Rotation
  low : ℕ
  span : ℕ
  front : ℕ
  back : ℕ
  bits : ℕ

def leaf (R : Rotation) (v : Slope) (A E D P : ℕ) : Bool :=
  let L := E + 2*D*v.low*(P-1-A)/(v.den*(P-1))
  let U := E+2+(2*D*v.high*(P+2-A)/(v.den*A)+1)
  let l := (R.q*L-D)/(2*D)
  let h := (R.q*U+D)/(2*D)
  decide (A+1≤P ∧ h≤l+2) && outsideBand R h l &&
    outsideBand R h (l+1) && outsideBand R h (l+2)

def anchorCheck (c : Round) (v : Slope) (x s : ℕ) : Bool :=
  let S := 2^(c.bits+22)
  let A := x*10^c.back
  let b := iterate S c.bits (wordBox S (c.front+c.back) A)
  match b.exp with
  | 0 => false
  | e+1 => decide (0<A ∧ S≤b.lo ∧ b.hi≤100*S) &&
    PrefixWords.tree (leaf c.rot v A (e+1) (2^c.bits)) c.low c.back s x

def headCheck (c : Round) (v : Slope) (i : ℕ) : Bool :=
  let head := PrefixWords.unrank c.low c.front c.span i 0
  anchorCheck c v head.1 head.2

end FibLeading

namespace FibLeading

theorem leaf_sound {R : Rotation} {v : Slope} {n j A D P E : ℕ}
    (sv : v.valid) (hd : 0<D) (ha : 0<A)
    (al : (E:ℝ) ≤ D*decimalLog (5*(A:ℝ)^2))
    (au : (D:ℝ)*decimalLog (5*(A:ℝ)^2) ≤ E+2)
    (hR : Near R) (inv : (R.p*R.inv)%R.q=1) (qb : R.B≤R.q)
    (lower : 500≤n) (upper : n<R.B)
    (lo : P*10^j ≤ Nat.fib n) (hi : Nat.fib n < (P+1)*10^j)
    (ok : leaf R v A E D P = true) : False := by
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hp,range⟩,z0⟩,z1⟩,z2⟩ := ok
  obtain ⟨a,b⟩ := binet_window (by omega : 0<P) lo hi
  obtain ⟨el,eu⟩ := corrected sv ha hp al au a b
  rw [log_binet] at el eu
  obtain ⟨rl,ru⟩ := hR n upper.le
  obtain ⟨eq,left,right⟩ := index_band hd rl ru el eu
  let z := n*R.p-j*R.q
  let L := E+2*D*v.low*(P-1-A)/(v.den*(P-1))
  let U := E+2+(2*D*v.high*(P+2-A)/(v.den*A)+1)
  let l := (R.q*L-D)/(2*D)
  let h := (R.q*U+D)/(2*D)
  change l ≤ z at left
  change z ≤ h at right
  change h ≤ l+2 at range
  have chk : outsideBand R h z = true := by
    rcases (show z=l ∨ z=l+1 ∨ z=l+2 by omega) with e|e|e
    · simpa only [e] using z0
    · simpa only [e] using z1
    · simpa only [e] using z2
  have rz := residue R n j z (upper.trans_le qb) inv eq
  simp only [outsideBand,decide_eq_true_eq,rz] at chk
  omega

theorem anchor_enclosure (S w A : ℕ) : Bounds S (wordBox S w A) (5*(A:ℝ)^2) := by
  apply word_bounds
  · exact_mod_cast (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (Nat.sub_le A 1) 2))
  · exact_mod_cast (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (Nat.le_add_right A 2) 2))

theorem anchor_sound {c : Round} {v : Slope} {x s n j : ℕ} {tail : List ℕ}
    (sv : v.valid) (hR : Near c.rot) (inv : (c.rot.p*c.rot.inv)%c.rot.q=1)
    (qb : c.rot.B≤c.rot.q) (lower : 500≤n) (upper : n<c.rot.B)
    (len : tail.length=c.back) (ord : tail.Pairwise fun a b => b≤a)
    (digs : ∀ d ∈ tail, c.low≤d ∧ d≤c.low+s)
    (lo : PrefixWords.roll x tail*10^j ≤ Nat.fib n)
    (hi : Nat.fib n < (PrefixWords.roll x tail+1)*10^j)
    (ok : anchorCheck c v x s = true) : False := by
  let S := 2^(c.bits+22)
  let A := x*10^c.back
  let b := iterate S c.bits (wordBox S (c.front+c.back) A)
  unfold anchorCheck at ok
  change (match b.exp with | 0 => false | e+1 => _) = true at ok
  cases ee : b.exp with
  | zero => simp [ee] at ok
  | succ e =>
    simp only [ee,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨ha,hl,hu⟩,yt⟩ := ok
    have ss : 0<S := by dsimp [S];positivity
    change 0<A at ha
    have ap : 0 < (A:ℝ) := Nat.cast_pos.mpr ha
    obtain ⟨al,au⟩ := log_bounds ss (mul_pos (by norm_num : (0:ℝ)<5) (pow_pos ap 2))
      (anchor_enclosure S (c.front+c.back) A) ⟨hl,hu⟩
    change (b.exp:ℝ) ≤ _ at al
    change _ ≤ (b.exp:ℝ)+2 at au
    rw [ee] at al au
    have tt := PrefixWords.tree_sound tail ord digs (by simpa only [len] using yt)
    exact leaf_sound sv (by positivity) ha al au hR inv qb lower upper lo hi tt

theorem round_sound {c : Round} {v : Slope} (sv : v.valid) (hR : Near c.rot)
    (inv : (c.rot.p*c.rot.inv)%c.rot.q=1) (qb : c.rot.B≤c.rot.q) (cap : 9 ≤ c.low+c.span)
    (all : ∀ i < PrefixWords.size c.front c.span, headCheck c v i = true)
    {n : ℕ} (lower : 500≤n) (upper : n<c.rot.B) (ord : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => decide (c.low≤d)) < c.front+c.back := by
  by_contra! cnt
  obtain ⟨ds,len,order,digs,j,lo,hi⟩ := PrefixWords.representation ord cnt
  let front := ds.take c.front
  let tail := ds.drop c.front
  have split : front++tail=ds := List.take_append_drop ..
  have fl : front.length=c.front := by simp [front,List.length_take,len]
  have tl : tail.length=c.back := by simp [tail,len]
  obtain ⟨i,ih,head,edge⟩ := PrefixWords.unrank_complete c.low c.front c.span 0 front tail fl
    (by rwa [split]) (by rw [split];intro d h;exact ⟨(digs d h).1,(digs d h).2.trans cap⟩)
  let x := (PrefixWords.unrank c.low c.front c.span i 0).1
  have re : PrefixWords.roll x tail = PrefixWords.roll 0 ds := by
    dsimp only [x];rw [head,←split];simp only [PrefixWords.roll,List.foldl_append]
  exact anchor_sound sv hR inv qb lower upper tl (order.drop)
    (fun d h => ⟨(digs d ((List.drop_sublist ..).subset h)).1,edge d h⟩)
    (by rwa [re]) (by rwa [re]) (all i ih)

end FibLeading

namespace FibLeading
structure Checked (f : ℕ → Bool) where
  stop : ℕ
  valid : ∀ i < stop, f i = true

def start {f : ℕ → Bool} : Checked f := ⟨0, by simp⟩

def extend {f : ℕ → Bool} (prev : Checked f) (last : ℕ)
    (test : (List.range' prev.stop (last-prev.stop)).all f = true) : Checked f :=
  ⟨last, by
    intro i hi
    by_cases old : i < prev.stop
    · exact prev.valid i old
    · apply List.all_eq_true.mp test
      exact List.mem_range'.mpr ⟨i-prev.stop,by omega,by simp;omega⟩⟩

end FibLeading

namespace FibLeading
def slope : Slope := ⟨10^185,43429448190325182765112891891660508229439700580366656611445378316586464920887077472922494933843174831870610674476630373364167928715896390656922106466281226585212708656867032959337086965,43429448190325182765112891891660508229439700580366656611445378316586464920887077472922494933843174831870610674476630373364167928715896390656922106466281226585212708656867032959337086967⟩
def r2 : Round := ⟨⟨10^170,18346849301767224864046585602479829628925566482043382988695630645126136080286915480284562831253665409824599228374062994821117787355136554323462867580127492839608124364279556009,87789159587723953012909276673508832934816876767716966479958914286813761194576875363907125804978850483674149864138696733491835772850729785811336152417229109106067945081513929350,15775092575305277358600163503436061762025833154644525051564488992936628301124564291769427066107302934926883603950351111203420656219374697353073379136326536462948650722377916689⟩, 8, 1, 89, 93, 589⟩
def r3 : Round := ⟨⟨10^105,44224851725149037254989023645214041019297751027694249024116196710777541130799375769934918731781443293939398330,211614675739913942118922607794025525924393588403453479036024601211519939014416139610795443761340386412038005889,163928977137625306642024091656469588582985012944294229156210053804741176643137480197124012854231212009471050084⟩, 7, 2, 57, 60, 371⟩
def r4 : Round := ⟨⟨10^71,7544489811841588126432057914461573143825929418569570888333869433141266262287,36100172253331884975070981942928991688614987044472266510607942886891917203624,15523140936583626941700899835003279862912068290476257372958619214647677642967⟩, 6, 3, 40, 43, 259⟩
def r5 : Round := ⟨⟨10^37,148812689210028550307340730039886412429353876,712064546171379114542027447263196820569497059,416900961224529687155254889921346437847776612⟩, 5, 4, 24, 25, 153⟩
end FibLeading

namespace FibLeading

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem slope_valid : slope.valid := slope_checked slope (S:=2^1258) (k:=1236) (by decide +kernel)

namespace HighTwo

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem rotation : Near r2.rot := near_of_check (S:=2^1178) (k:=1156) (r:=9179518350043812688899767127939823331289195711003980913000738014118418361139159719970766874371104462116553154960965006332049804706484778061063412468653954640504232066204399890305087891517229958187108527831536980048087104434854756474716020372878169036635531321938552150042063846703533601584590523265431550509902426005037788244498696045268109222031196014770) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part1 : Checked (headCheck r2 slope) := extend start 37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part2 : Checked (headCheck r2 slope) := extend part1 74 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part3 : Checked (headCheck r2 slope) := extend part2 90 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem bound {n : ℕ} (hn : 500≤n) (hb : n<10^170) (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => 10-2≤d) < 182 := by
  apply round_sound (c:=r2) (v:=slope) slope_valid rotation (by decide +kernel) (by decide +kernel) (by decide) _ hn hb hd
  intro i hi
  exact part3.valid i (lt_of_lt_of_le hi (by decide +kernel))

end HighTwo

namespace HighThree

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem rotation : Near r3.rot := near_of_check (S:=2^744) (k:=722) (r:=206919669549624803680486890152799983163231637947506059430993878126457656896292846527067435645621918688717403375387140240876638168988552196598563991991885455131604189380480350962087405431929647912723041347959204766400816716283) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part1 : Checked (headCheck r3 slope) := extend start 58 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part2 : Checked (headCheck r3 slope) := extend part1 115 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part3 : Checked (headCheck r3 slope) := extend part2 171 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part4 : Checked (headCheck r3 slope) := extend part3 227 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part5 : Checked (headCheck r3 slope) := extend part4 283 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part6 : Checked (headCheck r3 slope) := extend part5 339 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part7 : Checked (headCheck r3 slope) := extend part6 395 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part8 : Checked (headCheck r3 slope) := extend part7 451 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part9 : Checked (headCheck r3 slope) := extend part8 507 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part10 : Checked (headCheck r3 slope) := extend part9 563 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part11 : Checked (headCheck r3 slope) := extend part10 619 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part12 : Checked (headCheck r3 slope) := extend part11 675 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part13 : Checked (headCheck r3 slope) := extend part12 730 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part14 : Checked (headCheck r3 slope) := extend part13 786 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part15 : Checked (headCheck r3 slope) := extend part14 842 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part16 : Checked (headCheck r3 slope) := extend part15 897 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part17 : Checked (headCheck r3 slope) := extend part16 953 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part18 : Checked (headCheck r3 slope) := extend part17 1008 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part19 : Checked (headCheck r3 slope) := extend part18 1064 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part20 : Checked (headCheck r3 slope) := extend part19 1119 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part21 : Checked (headCheck r3 slope) := extend part20 1175 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part22 : Checked (headCheck r3 slope) := extend part21 1230 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part23 : Checked (headCheck r3 slope) := extend part22 1285 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part24 : Checked (headCheck r3 slope) := extend part23 1340 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part25 : Checked (headCheck r3 slope) := extend part24 1395 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part26 : Checked (headCheck r3 slope) := extend part25 1450 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part27 : Checked (headCheck r3 slope) := extend part26 1503 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part28 : Checked (headCheck r3 slope) := extend part27 1558 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part29 : Checked (headCheck r3 slope) := extend part28 1611 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part30 : Checked (headCheck r3 slope) := extend part29 1663 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part31 : Checked (headCheck r3 slope) := extend part30 1709 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part32 : Checked (headCheck r3 slope) := extend part31 1711 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem bound {n : ℕ} (hn : 500≤n) (hb : n<10^105) (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => 10-3≤d) < 117 := by
  apply round_sound (c:=r3) (v:=slope) slope_valid rotation (by decide +kernel) (by decide +kernel) (by decide) _ hn hb hd
  intro i hi
  exact part32.valid i (lt_of_lt_of_le hi (by decide +kernel))

end HighThree

namespace HighFour

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem rotation : Near r4.rot := near_of_check (S:=2^519) (k:=497) (r:=3837538554958385289905802176213896890418422729777455824438407301860811299639989305337157671581808541619637964746461213143242677848814563848903815147078694640) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part1 : Checked (headCheck r4 slope) := extend start 80 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part2 : Checked (headCheck r4 slope) := extend part1 158 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part3 : Checked (headCheck r4 slope) := extend part2 236 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part4 : Checked (headCheck r4 slope) := extend part3 314 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part5 : Checked (headCheck r4 slope) := extend part4 392 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part6 : Checked (headCheck r4 slope) := extend part5 469 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part7 : Checked (headCheck r4 slope) := extend part6 546 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part8 : Checked (headCheck r4 slope) := extend part7 623 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part9 : Checked (headCheck r4 slope) := extend part8 698 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part10 : Checked (headCheck r4 slope) := extend part9 772 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part11 : Checked (headCheck r4 slope) := extend part10 843 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part12 : Checked (headCheck r4 slope) := extend part11 882 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part13 : Checked (headCheck r4 slope) := extend part12 960 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part14 : Checked (headCheck r4 slope) := extend part13 1038 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part15 : Checked (headCheck r4 slope) := extend part14 1116 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part16 : Checked (headCheck r4 slope) := extend part15 1193 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part17 : Checked (headCheck r4 slope) := extend part16 1271 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part18 : Checked (headCheck r4 slope) := extend part17 1348 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part19 : Checked (headCheck r4 slope) := extend part18 1425 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part20 : Checked (headCheck r4 slope) := extend part19 1500 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part21 : Checked (headCheck r4 slope) := extend part20 1575 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part22 : Checked (headCheck r4 slope) := extend part21 1646 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part23 : Checked (headCheck r4 slope) := extend part22 1682 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part24 : Checked (headCheck r4 slope) := extend part23 1760 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part25 : Checked (headCheck r4 slope) := extend part24 1838 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part26 : Checked (headCheck r4 slope) := extend part25 1916 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part27 : Checked (headCheck r4 slope) := extend part26 1994 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part28 : Checked (headCheck r4 slope) := extend part27 2071 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part29 : Checked (headCheck r4 slope) := extend part28 2148 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part30 : Checked (headCheck r4 slope) := extend part29 2225 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part31 : Checked (headCheck r4 slope) := extend part30 2300 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part32 : Checked (headCheck r4 slope) := extend part31 2374 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part33 : Checked (headCheck r4 slope) := extend part32 2445 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part34 : Checked (headCheck r4 slope) := extend part33 2484 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part35 : Checked (headCheck r4 slope) := extend part34 2562 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part36 : Checked (headCheck r4 slope) := extend part35 2640 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part37 : Checked (headCheck r4 slope) := extend part36 2717 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part38 : Checked (headCheck r4 slope) := extend part37 2795 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part39 : Checked (headCheck r4 slope) := extend part38 2872 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part40 : Checked (headCheck r4 slope) := extend part39 2949 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part41 : Checked (headCheck r4 slope) := extend part40 3026 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part42 : Checked (headCheck r4 slope) := extend part41 3100 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part43 : Checked (headCheck r4 slope) := extend part42 3172 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part44 : Checked (headCheck r4 slope) := extend part43 3208 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part45 : Checked (headCheck r4 slope) := extend part44 3286 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part46 : Checked (headCheck r4 slope) := extend part45 3364 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part47 : Checked (headCheck r4 slope) := extend part46 3441 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part48 : Checked (headCheck r4 slope) := extend part47 3519 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part49 : Checked (headCheck r4 slope) := extend part48 3596 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part50 : Checked (headCheck r4 slope) := extend part49 3673 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part51 : Checked (headCheck r4 slope) := extend part50 3748 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part52 : Checked (headCheck r4 slope) := extend part51 3822 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part53 : Checked (headCheck r4 slope) := extend part52 3891 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part54 : Checked (headCheck r4 slope) := extend part53 3931 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part55 : Checked (headCheck r4 slope) := extend part54 4009 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part56 : Checked (headCheck r4 slope) := extend part55 4086 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part57 : Checked (headCheck r4 slope) := extend part56 4164 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part58 : Checked (headCheck r4 slope) := extend part57 4241 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part59 : Checked (headCheck r4 slope) := extend part58 4318 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part60 : Checked (headCheck r4 slope) := extend part59 4395 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part61 : Checked (headCheck r4 slope) := extend part60 4469 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part62 : Checked (headCheck r4 slope) := extend part61 4541 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part63 : Checked (headCheck r4 slope) := extend part62 4577 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part64 : Checked (headCheck r4 slope) := extend part63 4655 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part65 : Checked (headCheck r4 slope) := extend part64 4733 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part66 : Checked (headCheck r4 slope) := extend part65 4810 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part67 : Checked (headCheck r4 slope) := extend part66 4887 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part68 : Checked (headCheck r4 slope) := extend part67 4964 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part69 : Checked (headCheck r4 slope) := extend part68 5039 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part70 : Checked (headCheck r4 slope) := extend part69 5113 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part71 : Checked (headCheck r4 slope) := extend part70 5184 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part72 : Checked (headCheck r4 slope) := extend part71 5223 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part73 : Checked (headCheck r4 slope) := extend part72 5300 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part74 : Checked (headCheck r4 slope) := extend part73 5378 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part75 : Checked (headCheck r4 slope) := extend part74 5455 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part76 : Checked (headCheck r4 slope) := extend part75 5532 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part77 : Checked (headCheck r4 slope) := extend part76 5607 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part78 : Checked (headCheck r4 slope) := extend part77 5682 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part79 : Checked (headCheck r4 slope) := extend part78 5754 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part80 : Checked (headCheck r4 slope) := extend part79 5796 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part81 : Checked (headCheck r4 slope) := extend part80 5874 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part82 : Checked (headCheck r4 slope) := extend part81 5951 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part83 : Checked (headCheck r4 slope) := extend part82 6029 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part84 : Checked (headCheck r4 slope) := extend part83 6104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part85 : Checked (headCheck r4 slope) := extend part84 6181 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part86 : Checked (headCheck r4 slope) := extend part85 6255 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part87 : Checked (headCheck r4 slope) := extend part86 6327 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part88 : Checked (headCheck r4 slope) := extend part87 6363 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part89 : Checked (headCheck r4 slope) := extend part88 6441 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part90 : Checked (headCheck r4 slope) := extend part89 6518 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part91 : Checked (headCheck r4 slope) := extend part90 6595 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part92 : Checked (headCheck r4 slope) := extend part91 6672 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part93 : Checked (headCheck r4 slope) := extend part92 6747 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part94 : Checked (headCheck r4 slope) := extend part93 6819 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part95 : Checked (headCheck r4 slope) := extend part94 6885 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part96 : Checked (headCheck r4 slope) := extend part95 6963 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part97 : Checked (headCheck r4 slope) := extend part96 7040 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part98 : Checked (headCheck r4 slope) := extend part97 7117 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part99 : Checked (headCheck r4 slope) := extend part98 7192 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part100 : Checked (headCheck r4 slope) := extend part99 7267 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part101 : Checked (headCheck r4 slope) := extend part100 7339 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part102 : Checked (headCheck r4 slope) := extend part101 7381 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part103 : Checked (headCheck r4 slope) := extend part102 7459 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part104 : Checked (headCheck r4 slope) := extend part103 7536 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part105 : Checked (headCheck r4 slope) := extend part104 7613 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part106 : Checked (headCheck r4 slope) := extend part105 7688 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part107 : Checked (headCheck r4 slope) := extend part106 7762 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part108 : Checked (headCheck r4 slope) := extend part107 7831 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part109 : Checked (headCheck r4 slope) := extend part108 7871 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part110 : Checked (headCheck r4 slope) := extend part109 7948 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part111 : Checked (headCheck r4 slope) := extend part110 8025 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part112 : Checked (headCheck r4 slope) := extend part111 8100 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part113 : Checked (headCheck r4 slope) := extend part112 8175 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part114 : Checked (headCheck r4 slope) := extend part113 8246 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part115 : Checked (headCheck r4 slope) := extend part114 8282 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part116 : Checked (headCheck r4 slope) := extend part115 8360 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part117 : Checked (headCheck r4 slope) := extend part116 8435 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part118 : Checked (headCheck r4 slope) := extend part117 8512 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part119 : Checked (headCheck r4 slope) := extend part118 8586 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part120 : Checked (headCheck r4 slope) := extend part119 8658 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part121 : Checked (headCheck r4 slope) := extend part120 8694 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part122 : Checked (headCheck r4 slope) := extend part121 8771 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part123 : Checked (headCheck r4 slope) := extend part122 8848 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part124 : Checked (headCheck r4 slope) := extend part123 8923 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part125 : Checked (headCheck r4 slope) := extend part124 8997 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part126 : Checked (headCheck r4 slope) := extend part125 9063 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part127 : Checked (headCheck r4 slope) := extend part126 9106 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part128 : Checked (headCheck r4 slope) := extend part127 9183 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part129 : Checked (headCheck r4 slope) := extend part128 9258 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part130 : Checked (headCheck r4 slope) := extend part129 9332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part131 : Checked (headCheck r4 slope) := extend part130 9401 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part132 : Checked (headCheck r4 slope) := extend part131 9441 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part133 : Checked (headCheck r4 slope) := extend part132 9518 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part134 : Checked (headCheck r4 slope) := extend part133 9593 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part135 : Checked (headCheck r4 slope) := extend part134 9667 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part136 : Checked (headCheck r4 slope) := extend part135 9735 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part137 : Checked (headCheck r4 slope) := extend part136 9777 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part138 : Checked (headCheck r4 slope) := extend part137 9852 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part139 : Checked (headCheck r4 slope) := extend part138 9927 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part140 : Checked (headCheck r4 slope) := extend part139 9999 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part141 : Checked (headCheck r4 slope) := extend part140 10041 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part142 : Checked (headCheck r4 slope) := extend part141 10118 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part143 : Checked (headCheck r4 slope) := extend part142 10193 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part144 : Checked (headCheck r4 slope) := extend part143 10265 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part145 : Checked (headCheck r4 slope) := extend part144 10317 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part146 : Checked (headCheck r4 slope) := extend part145 10394 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part147 : Checked (headCheck r4 slope) := extend part146 10468 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part148 : Checked (headCheck r4 slope) := extend part147 10540 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part149 : Checked (headCheck r4 slope) := extend part148 10576 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part150 : Checked (headCheck r4 slope) := extend part149 10651 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part151 : Checked (headCheck r4 slope) := extend part150 10725 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part152 : Checked (headCheck r4 slope) := extend part151 10794 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part153 : Checked (headCheck r4 slope) := extend part152 10834 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part154 : Checked (headCheck r4 slope) := extend part153 10908 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part155 : Checked (headCheck r4 slope) := extend part154 10980 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part156 : Checked (headCheck r4 slope) := extend part155 11016 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part157 : Checked (headCheck r4 slope) := extend part156 11091 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part158 : Checked (headCheck r4 slope) := extend part157 11163 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part159 : Checked (headCheck r4 slope) := extend part158 11201 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part160 : Checked (headCheck r4 slope) := extend part159 11276 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part161 : Checked (headCheck r4 slope) := extend part160 11347 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part162 : Checked (headCheck r4 slope) := extend part161 11384 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part163 : Checked (headCheck r4 slope) := extend part162 11458 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part164 : Checked (headCheck r4 slope) := extend part163 11524 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part165 : Checked (headCheck r4 slope) := extend part164 11567 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part166 : Checked (headCheck r4 slope) := extend part165 11638 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part167 : Checked (headCheck r4 slope) := extend part166 11675 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part168 : Checked (headCheck r4 slope) := extend part167 11746 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part169 : Checked (headCheck r4 slope) := extend part168 11782 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part170 : Checked (headCheck r4 slope) := extend part169 11854 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part171 : Checked (headCheck r4 slope) := extend part170 11890 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part172 : Checked (headCheck r4 slope) := extend part171 11961 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part173 : Checked (headCheck r4 slope) := extend part172 11998 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part174 : Checked (headCheck r4 slope) := extend part173 12055 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part175 : Checked (headCheck r4 slope) := extend part174 12121 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part176 : Checked (headCheck r4 slope) := extend part175 12176 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part177 : Checked (headCheck r4 slope) := extend part176 12221 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part178 : Checked (headCheck r4 slope) := extend part177 12257 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part179 : Checked (headCheck r4 slope) := extend part178 12293 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part180 : Checked (headCheck r4 slope) := extend part179 12321 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part181 : Checked (headCheck r4 slope) := extend part180 12337 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part182 : Checked (headCheck r4 slope) := extend part181 12341 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem bound {n : ℕ} (hn : 500≤n) (hb : n<10^71) (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => 10-4≤d) < 83 := by
  apply round_sound (c:=r4) (v:=slope) slope_valid rotation (by decide +kernel) (by decide +kernel) (by decide) _ hn hb hd
  intro i hi
  exact part182.valid i (lt_of_lt_of_le hi (by decide +kernel))

end HighFour

namespace HighFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem rotation : Near r5.rot := near_of_check (S:=2^300) (k:=278) (r:=4554950915696563770443708308562645684457382849738670619907099279235785948628501381013449338) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part1 : Checked (headCheck r5 slope) := extend start 127 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part2 : Checked (headCheck r5 slope) := extend part1 249 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part3 : Checked (headCheck r5 slope) := extend part2 346 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part4 : Checked (headCheck r5 slope) := extend part3 471 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part5 : Checked (headCheck r5 slope) := extend part4 591 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part6 : Checked (headCheck r5 slope) := extend part5 691 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part7 : Checked (headCheck r5 slope) := extend part6 815 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part8 : Checked (headCheck r5 slope) := extend part7 911 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part9 : Checked (headCheck r5 slope) := extend part8 1035 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part10 : Checked (headCheck r5 slope) := extend part9 1151 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part11 : Checked (headCheck r5 slope) := extend part10 1256 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part12 : Checked (headCheck r5 slope) := extend part11 1374 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part13 : Checked (headCheck r5 slope) := extend part12 1475 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part14 : Checked (headCheck r5 slope) := extend part13 1592 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part15 : Checked (headCheck r5 slope) := extend part14 1695 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part16 : Checked (headCheck r5 slope) := extend part15 1791 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part17 : Checked (headCheck r5 slope) := extend part16 1912 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part18 : Checked (headCheck r5 slope) := extend part17 2009 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part19 : Checked (headCheck r5 slope) := extend part18 2109 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part20 : Checked (headCheck r5 slope) := extend part19 2229 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part21 : Checked (headCheck r5 slope) := extend part20 2326 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part22 : Checked (headCheck r5 slope) := extend part21 2422 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part23 : Checked (headCheck r5 slope) := extend part22 2517 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part24 : Checked (headCheck r5 slope) := extend part23 2612 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part25 : Checked (headCheck r5 slope) := extend part24 2704 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part26 : Checked (headCheck r5 slope) := extend part25 2781 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part27 : Checked (headCheck r5 slope) := extend part26 2853 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part28 : Checked (headCheck r5 slope) := extend part27 2905 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part29 : Checked (headCheck r5 slope) := extend part28 2925 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part30 : Checked (headCheck r5 slope) := extend part29 3052 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part31 : Checked (headCheck r5 slope) := extend part30 3173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part32 : Checked (headCheck r5 slope) := extend part31 3270 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part33 : Checked (headCheck r5 slope) := extend part32 3395 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part34 : Checked (headCheck r5 slope) := extend part33 3501 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part35 : Checked (headCheck r5 slope) := extend part34 3626 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part36 : Checked (headCheck r5 slope) := extend part35 3744 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part37 : Checked (headCheck r5 slope) := extend part36 3847 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part38 : Checked (headCheck r5 slope) := extend part37 3965 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part39 : Checked (headCheck r5 slope) := extend part38 4065 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part40 : Checked (headCheck r5 slope) := extend part39 4183 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part41 : Checked (headCheck r5 slope) := extend part40 4283 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part42 : Checked (headCheck r5 slope) := extend part41 4385 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part43 : Checked (headCheck r5 slope) := extend part42 4507 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part44 : Checked (headCheck r5 slope) := extend part43 4604 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part45 : Checked (headCheck r5 slope) := extend part44 4709 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part46 : Checked (headCheck r5 slope) := extend part45 4829 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part47 : Checked (headCheck r5 slope) := extend part46 4926 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part48 : Checked (headCheck r5 slope) := extend part47 5022 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part49 : Checked (headCheck r5 slope) := extend part48 5117 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part50 : Checked (headCheck r5 slope) := extend part49 5212 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part51 : Checked (headCheck r5 slope) := extend part50 5304 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part52 : Checked (headCheck r5 slope) := extend part51 5381 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part53 : Checked (headCheck r5 slope) := extend part52 5453 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part54 : Checked (headCheck r5 slope) := extend part53 5505 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part55 : Checked (headCheck r5 slope) := extend part54 5525 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part56 : Checked (headCheck r5 slope) := extend part55 5650 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part57 : Checked (headCheck r5 slope) := extend part56 5771 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part58 : Checked (headCheck r5 slope) := extend part57 5870 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part59 : Checked (headCheck r5 slope) := extend part58 5992 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part60 : Checked (headCheck r5 slope) := extend part59 6089 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part61 : Checked (headCheck r5 slope) := extend part60 6211 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part62 : Checked (headCheck r5 slope) := extend part61 6307 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part63 : Checked (headCheck r5 slope) := extend part62 6429 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part64 : Checked (headCheck r5 slope) := extend part63 6526 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part65 : Checked (headCheck r5 slope) := extend part64 6647 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part66 : Checked (headCheck r5 slope) := extend part65 6744 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part67 : Checked (headCheck r5 slope) := extend part66 6856 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part68 : Checked (headCheck r5 slope) := extend part67 6977 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part69 : Checked (headCheck r5 slope) := extend part68 7074 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part70 : Checked (headCheck r5 slope) := extend part69 7170 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part71 : Checked (headCheck r5 slope) := extend part70 7265 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part72 : Checked (headCheck r5 slope) := extend part71 7370 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part73 : Checked (headCheck r5 slope) := extend part72 7466 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part74 : Checked (headCheck r5 slope) := extend part73 7561 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part75 : Checked (headCheck r5 slope) := extend part74 7654 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part76 : Checked (headCheck r5 slope) := extend part75 7728 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part77 : Checked (headCheck r5 slope) := extend part76 7790 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part78 : Checked (headCheck r5 slope) := extend part77 7825 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part79 : Checked (headCheck r5 slope) := extend part78 7950 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part80 : Checked (headCheck r5 slope) := extend part79 8068 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part81 : Checked (headCheck r5 slope) := extend part80 8171 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part82 : Checked (headCheck r5 slope) := extend part81 8289 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part83 : Checked (headCheck r5 slope) := extend part82 8389 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part84 : Checked (headCheck r5 slope) := extend part83 8507 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part85 : Checked (headCheck r5 slope) := extend part84 8607 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part86 : Checked (headCheck r5 slope) := extend part85 8709 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part87 : Checked (headCheck r5 slope) := extend part86 8831 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part88 : Checked (headCheck r5 slope) := extend part87 8928 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part89 : Checked (headCheck r5 slope) := extend part88 9033 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part90 : Checked (headCheck r5 slope) := extend part89 9153 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part91 : Checked (headCheck r5 slope) := extend part90 9250 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part92 : Checked (headCheck r5 slope) := extend part91 9346 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part93 : Checked (headCheck r5 slope) := extend part92 9441 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part94 : Checked (headCheck r5 slope) := extend part93 9536 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part95 : Checked (headCheck r5 slope) := extend part94 9628 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part96 : Checked (headCheck r5 slope) := extend part95 9705 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part97 : Checked (headCheck r5 slope) := extend part96 9777 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part98 : Checked (headCheck r5 slope) := extend part97 9829 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part99 : Checked (headCheck r5 slope) := extend part98 9849 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part100 : Checked (headCheck r5 slope) := extend part99 9974 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part101 : Checked (headCheck r5 slope) := extend part100 10080 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part102 : Checked (headCheck r5 slope) := extend part101 10204 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part103 : Checked (headCheck r5 slope) := extend part102 10300 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part104 : Checked (headCheck r5 slope) := extend part103 10422 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part105 : Checked (headCheck r5 slope) := extend part104 10518 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part106 : Checked (headCheck r5 slope) := extend part105 10636 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part107 : Checked (headCheck r5 slope) := extend part106 10736 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part108 : Checked (headCheck r5 slope) := extend part107 10832 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part109 : Checked (headCheck r5 slope) := extend part108 10940 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part110 : Checked (headCheck r5 slope) := extend part109 11057 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part111 : Checked (headCheck r5 slope) := extend part110 11155 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part112 : Checked (headCheck r5 slope) := extend part111 11250 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part113 : Checked (headCheck r5 slope) := extend part112 11334 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part114 : Checked (headCheck r5 slope) := extend part113 11429 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part115 : Checked (headCheck r5 slope) := extend part114 11501 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part116 : Checked (headCheck r5 slope) := extend part115 11573 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part117 : Checked (headCheck r5 slope) := extend part116 11616 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part118 : Checked (headCheck r5 slope) := extend part117 11620 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part119 : Checked (headCheck r5 slope) := extend part118 11744 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part120 : Checked (headCheck r5 slope) := extend part119 11840 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part121 : Checked (headCheck r5 slope) := extend part120 11962 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part122 : Checked (headCheck r5 slope) := extend part121 12058 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part123 : Checked (headCheck r5 slope) := extend part122 12176 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part124 : Checked (headCheck r5 slope) := extend part123 12276 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part125 : Checked (headCheck r5 slope) := extend part124 12372 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part126 : Checked (headCheck r5 slope) := extend part125 12480 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part127 : Checked (headCheck r5 slope) := extend part126 12597 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part128 : Checked (headCheck r5 slope) := extend part127 12695 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part129 : Checked (headCheck r5 slope) := extend part128 12790 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part130 : Checked (headCheck r5 slope) := extend part129 12874 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part131 : Checked (headCheck r5 slope) := extend part130 12969 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part132 : Checked (headCheck r5 slope) := extend part131 13041 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part133 : Checked (headCheck r5 slope) := extend part132 13113 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part134 : Checked (headCheck r5 slope) := extend part133 13156 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part135 : Checked (headCheck r5 slope) := extend part134 13160 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part136 : Checked (headCheck r5 slope) := extend part135 13284 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part137 : Checked (headCheck r5 slope) := extend part136 13381 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part138 : Checked (headCheck r5 slope) := extend part137 13500 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part139 : Checked (headCheck r5 slope) := extend part138 13599 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part140 : Checked (headCheck r5 slope) := extend part139 13695 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part141 : Checked (headCheck r5 slope) := extend part140 13809 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part142 : Checked (headCheck r5 slope) := extend part141 13909 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part143 : Checked (headCheck r5 slope) := extend part142 14006 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part144 : Checked (headCheck r5 slope) := extend part143 14101 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part145 : Checked (headCheck r5 slope) := extend part144 14194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part146 : Checked (headCheck r5 slope) := extend part145 14270 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part147 : Checked (headCheck r5 slope) := extend part146 14363 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part148 : Checked (headCheck r5 slope) := extend part147 14433 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part149 : Checked (headCheck r5 slope) := extend part148 14480 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part150 : Checked (headCheck r5 slope) := extend part149 14490 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part151 : Checked (headCheck r5 slope) := extend part150 14612 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part152 : Checked (headCheck r5 slope) := extend part151 14709 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part153 : Checked (headCheck r5 slope) := extend part152 14814 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part154 : Checked (headCheck r5 slope) := extend part153 14934 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part155 : Checked (headCheck r5 slope) := extend part154 15031 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part156 : Checked (headCheck r5 slope) := extend part155 15127 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part157 : Checked (headCheck r5 slope) := extend part156 15222 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part158 : Checked (headCheck r5 slope) := extend part157 15317 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part159 : Checked (headCheck r5 slope) := extend part158 15409 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part160 : Checked (headCheck r5 slope) := extend part159 15486 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part161 : Checked (headCheck r5 slope) := extend part160 15558 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part162 : Checked (headCheck r5 slope) := extend part161 15610 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part163 : Checked (headCheck r5 slope) := extend part162 15630 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part164 : Checked (headCheck r5 slope) := extend part163 15751 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part165 : Checked (headCheck r5 slope) := extend part164 15848 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part166 : Checked (headCheck r5 slope) := extend part165 15944 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part167 : Checked (headCheck r5 slope) := extend part166 16039 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part168 : Checked (headCheck r5 slope) := extend part167 16144 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part169 : Checked (headCheck r5 slope) := extend part168 16240 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part170 : Checked (headCheck r5 slope) := extend part169 16335 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part171 : Checked (headCheck r5 slope) := extend part170 16428 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part172 : Checked (headCheck r5 slope) := extend part171 16502 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part173 : Checked (headCheck r5 slope) := extend part172 16564 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part174 : Checked (headCheck r5 slope) := extend part173 16599 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part175 : Checked (headCheck r5 slope) := extend part174 16719 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part176 : Checked (headCheck r5 slope) := extend part175 16816 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part177 : Checked (headCheck r5 slope) := extend part176 16912 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part178 : Checked (headCheck r5 slope) := extend part177 17007 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part179 : Checked (headCheck r5 slope) := extend part178 17102 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part180 : Checked (headCheck r5 slope) := extend part179 17194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part181 : Checked (headCheck r5 slope) := extend part180 17271 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part182 : Checked (headCheck r5 slope) := extend part181 17343 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part183 : Checked (headCheck r5 slope) := extend part182 17395 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part184 : Checked (headCheck r5 slope) := extend part183 17415 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part185 : Checked (headCheck r5 slope) := extend part184 17532 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part186 : Checked (headCheck r5 slope) := extend part185 17630 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part187 : Checked (headCheck r5 slope) := extend part186 17725 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part188 : Checked (headCheck r5 slope) := extend part187 17809 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part189 : Checked (headCheck r5 slope) := extend part188 17904 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part190 : Checked (headCheck r5 slope) := extend part189 17976 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part191 : Checked (headCheck r5 slope) := extend part190 18048 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part192 : Checked (headCheck r5 slope) := extend part191 18091 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part193 : Checked (headCheck r5 slope) := extend part192 18095 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part194 : Checked (headCheck r5 slope) := extend part193 18200 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part195 : Checked (headCheck r5 slope) := extend part194 18296 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part196 : Checked (headCheck r5 slope) := extend part195 18391 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part197 : Checked (headCheck r5 slope) := extend part196 18484 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part198 : Checked (headCheck r5 slope) := extend part197 18558 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part199 : Checked (headCheck r5 slope) := extend part198 18620 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part200 : Checked (headCheck r5 slope) := extend part199 18655 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part201 : Checked (headCheck r5 slope) := extend part200 18751 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part202 : Checked (headCheck r5 slope) := extend part201 18846 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part203 : Checked (headCheck r5 slope) := extend part202 18939 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part204 : Checked (headCheck r5 slope) := extend part203 19013 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part205 : Checked (headCheck r5 slope) := extend part204 19075 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part206 : Checked (headCheck r5 slope) := extend part205 19110 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part207 : Checked (headCheck r5 slope) := extend part206 19206 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part208 : Checked (headCheck r5 slope) := extend part207 19299 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part209 : Checked (headCheck r5 slope) := extend part208 19373 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part210 : Checked (headCheck r5 slope) := extend part209 19439 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part211 : Checked (headCheck r5 slope) := extend part210 19474 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part212 : Checked (headCheck r5 slope) := extend part211 19569 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part213 : Checked (headCheck r5 slope) := extend part212 19641 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part214 : Checked (headCheck r5 slope) := extend part213 19713 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part215 : Checked (headCheck r5 slope) := extend part214 19756 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part216 : Checked (headCheck r5 slope) := extend part215 19760 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part217 : Checked (headCheck r5 slope) := extend part216 19853 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part218 : Checked (headCheck r5 slope) := extend part217 19923 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part219 : Checked (headCheck r5 slope) := extend part218 19970 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part220 : Checked (headCheck r5 slope) := extend part219 19980 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part221 : Checked (headCheck r5 slope) := extend part220 20061 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part222 : Checked (headCheck r5 slope) := extend part221 20125 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part223 : Checked (headCheck r5 slope) := extend part222 20145 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part224 : Checked (headCheck r5 slope) := extend part223 20217 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part225 : Checked (headCheck r5 slope) := extend part224 20261 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part226 : Checked (headCheck r5 slope) := extend part225 20265 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part227 : Checked (headCheck r5 slope) := extend part226 20329 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part228 : Checked (headCheck r5 slope) := extend part227 20349 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part229 : Checked (headCheck r5 slope) := extend part228 20401 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part230 : Checked (headCheck r5 slope) := extend part229 20405 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part231 : Checked (headCheck r5 slope) := extend part230 20440 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part232 : Checked (headCheck r5 slope) := extend part231 20460 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part233 : Checked (headCheck r5 slope) := extend part232 20470 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part234 : Checked (headCheck r5 slope) := extend part233 20474 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def part235 : Checked (headCheck r5 slope) := extend part234 20475 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem bound {n : ℕ} (hn : 500≤n) (hb : n<10^37) (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => 10-5≤d) < 49 := by
  apply round_sound (c:=r5) (v:=slope) slope_valid rotation (by decide +kernel) (by decide +kernel) (by decide) _ hn hb hd
  intro i hi
  exact part235.valid i (lt_of_lt_of_le hi (by decide +kernel))

end HighFive

end FibLeading

/-- The finite prefix-sieve obligation of the host reduction. -/
theorem OMA.solution : OMA.R_oeis_a273003_R1_H2_R1.H2 := by
  intro e k w mem n hn hb hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h <;> cases h
  · exact FibLeading.HighTwo.bound hn hb hd
  · exact FibLeading.HighThree.bound hn hb hd
  · exact FibLeading.HighFour.bound hn hb hd
  · exact FibLeading.HighFive.bound hn hb hd
