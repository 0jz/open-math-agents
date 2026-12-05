import OMAStatements.S_mo_476529

open MeasureTheory Real Set Filter Polynomial
noncomputable section
namespace Spectral
structure Spec (ι : Type*) where
  w : ι → ℝ
  a : ι → ℝ
  pos : ∀ i, 0 < a i
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
abbrev tilt (p : Spec ι) (s : ℝ) (i : ι) := p.w i * exp (-p.a i*s)
abbrev valS (p : Spec ι) (s : ℝ) := ∑ i, tilt p s i
def Quadratic (f : ℝ → ℝ) : Prop := ∃ a b c : ℝ, ∀ x, f x = a*x^2+b*x+c
def Tests (p : Spec ι) : Prop := ∀ s ≥ 0, ∀ f : ℝ → ℝ, Quadratic f → (∀ x, 0 ≤ f x) → 0 ≤ ∑ i, tilt p s i * f (p.a i)
lemma quad_sum (w : ι → ℝ) (f : ι → ℝ → ℝ) (h : ∀ i, Quadratic (f i)) : Quadratic (fun x => ∑ i, w i * f i x) := by
  choose a b c hc using h
  refine ⟨∑ i, w i*a i, ∑ i, w i*b i, ∑ i, w i*c i, fun x => ?_⟩
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i hi; rw [hc]; ring
lemma tests_prod {p : Spec ι} {q : Spec κ} (hp : Tests p) (hq : Tests q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (f : ℝ → ℝ → ℝ) (hl : ∀ y, Quadratic (fun x => f x y)) (hr : ∀ x, Quadratic (f x))
    (hf : ∀ x y, 0 ≤ f x y) : 0 ≤ ∑ k : ι × κ, (tilt p s k.1 * tilt q t k.2) * f (p.a k.1) (q.a k.2) := by
  rw [Fintype.sum_prod_type]
  simpa only [Finset.mul_sum, mul_assoc] using hp s hs (fun x => ∑ j, tilt q t j * f x (q.a j)) (quad_sum _ _ (fun j => hl _)) (fun x => hq t ht _ (hr _) (hf _))
lemma lap {d : ℝ} (hd : 0 < d) : (∫ t : ℝ in Ioi 0, t * exp (-d*t)) = 1 / d^2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (by norm_num) (by norm_num) hd
  norm_num [Real.Gamma_add_one, Real.Gamma_one, Real.rpow_neg hd.le, div_eq_mul_inv] at h ⊢
  exact h
lemma lap_int {d : ℝ} (hd : 0 < d) : IntegrableOn (fun t : ℝ => t * exp (-d*t)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) (by norm_num) hd
lemma lap_pos (d w : ι → ℝ) (hd : ∀ i, 0 < d i) (h : ∀ t > 0, 0 ≤ ∑ i, w i * exp (-d i*t)) : 0 ≤ ∑ i, w i / (d i)^2 := by
  have hh : 0 ≤ ∫ t : ℝ in Ioi 0, ∑ i, w i * (t * exp (-d i*t)) := by
    apply setIntegral_nonneg measurableSet_Ioi; intro t ht
    calc
      0 ≤ t * ∑ i, w i * exp (-d i*t) := mul_nonneg (le_of_lt ht) (h t ht)
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [integral_finsetSum] at hh
  · simp only [integral_const_mul, lap (hd _), div_eq_mul_inv, one_mul] at hh ⊢; exact hh
  · intro i hi; exact (lap_int (hd i)).const_mul _
lemma shifted {p : Spec ι} {q : Spec κ} (hp : Tests p) (hq : Tests q) {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) (c d : ℝ) :
    0 ≤ ∑ k : ι × κ, tilt p s k.1 * tilt q z k.2 * (c*(p.a k.1*q.a k.2/(p.a k.1+q.a k.2))+d)^2 := by
  let F := fun x y : ℝ => (c*(x*y)+d*(x+y))^2
  have hl (y) : Quadratic (fun x => F x y) := ⟨(c*y+d)^2, 2*(c*y+d)*(d*y), (d*y)^2, fun x => by dsimp [F]; ring⟩
  have hr (x) : Quadratic (F x) := ⟨(c*x+d)^2, 2*(c*x+d)*(d*x), (d*x)^2, fun y => by dsimp [F]; ring⟩
  let D := fun k : ι × κ => p.a k.1+q.a k.2
  have hD (k) : 0 < D k := add_pos (p.pos _) (q.pos _)
  have h := lap_pos D (fun k => tilt p s k.1*tilt q z k.2 * F (p.a k.1) (q.a k.2)) hD (by
    intro t ht
    have hh := tests_prod hp hq (add_nonneg hs ht.le) (add_nonneg hz ht.le) F hl hr (fun x y => sq_nonneg _)
    convert hh using 1; apply Finset.sum_congr rfl; intro k hk
    dsimp [tilt, D]; simp only [neg_add_rev, add_mul, mul_add, exp_add]; ring)
  convert h using 1; apply Finset.sum_congr rfl; intro k hk
  have hne : p.a k.1 + q.a k.2 ≠ 0 := (hD k).ne'
  dsimp only [D,F]; field_simp [hne]
lemma gauss_shift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x u : ℝ) :
    exp (-a*u^2) * exp (-b*(x-u)^2) = exp (-(a*b/(a+b))*x^2) * exp (-(a+b)*(u - b*x/(a+b))^2) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [ne_of_gt (add_pos ha hb)]; ring
lemma gauss_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (∫ u : ℝ, exp (-a*u^2)* exp (-b*(x-u)^2)) = exp (-(a*b/(a+b))*x^2) * √(π/(a+b)) := by
  simp only [gauss_shift ha hb, integral_const_mul]
  rw [integral_sub_right_eq_self (fun u : ℝ => exp (-(a+b)*u^2)), integral_gaussian]
lemma gauss_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    Integrable (fun u : ℝ => exp (-a*u^2)* exp (-b*(x-u)^2)) := by
  simp_rw [gauss_shift ha hb]; exact ((integrable_exp_neg_mul_sq (add_pos ha hb)).comp_sub_right _).const_mul _
lemma gauss_finite (a b w : ι → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (x : ℝ) :
    (∫ u : ℝ, ∑ i, w i * (exp (-a i*u^2) * exp (-b i*(x-u)^2))) = ∑ i, w i * (exp (-(a i*b i/(a i+b i))*x^2) * √(π/(a i+b i))) := by
  rw [integral_finsetSum]
  · simp only [integral_const_mul, gauss_int (ha _) (hb _)]
  · intro i hi; exact (gauss_integrable (ha _) (hb _) _).const_mul _
def prodSpec (p : Spec ι) (q : Spec κ) : Spec (ι × κ) where
  w k := p.w k.1*q.w k.2*√(π/(p.a k.1+q.a k.2))
  a k := p.a k.1*q.a k.2/(p.a k.1+q.a k.2)
  pos k := div_pos (mul_pos (p.pos _) (q.pos _)) (add_pos (p.pos _) (q.pos _))
lemma convolution_moment (p : Spec ι) (q : Spec κ) (x : ℝ) (f : ℝ → ℝ) :
    (∫ u : ℝ, ∑ k : ι × κ, tilt p (u^2) k.1 * tilt q ((x-u)^2) k.2 * f ((prodSpec p q).a k)) = ∑ k, tilt (prodSpec p q) (x^2) k * f ((prodSpec p q).a k) := by
  convert gauss_finite (fun k : ι × κ => p.a k.1) (fun k => q.a k.2) (fun k => p.w k.1*q.w k.2*f ((prodSpec p q).a k)) (fun k => p.pos _) (fun k => q.pos _) x using 1
  · apply integral_congr_ae; filter_upwards with u; apply Finset.sum_congr rfl; intros; dsimp only [tilt]; ring
  · apply Finset.sum_congr rfl; intros; dsimp [tilt, prodSpec]; ring
lemma square_conv {p : Spec ι} {q : Spec κ} (hp : Tests p) (hq : Tests q) (c d : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ∑ k, tilt (prodSpec p q) s k * (c*(prodSpec p q).a k+d)^2 := by
  have h := convolution_moment p q (√s) (fun y => (c*y+d)^2)
  rw [Real.sq_sqrt hs] at h; rw [← h]; exact integral_nonneg (fun u => shifted hp hq (sq_nonneg _) (sq_nonneg _) _ _)

abbrev mg (p : Spec ι) (c : ℝ) (f : ℝ → ℝ) (s : ℝ) := ∑ i, p.w i * exp ((c-p.a i)*s) * f (p.a i)
lemma mgDeriv (p : Spec ι) (c : ℝ) (f : ℝ → ℝ) (s : ℝ) : HasDerivAt (mg p c f) (mg p c (fun a => (c-a)*f a) s) s := by
  apply HasDerivAt.fun_sum; intro i hi
  have h : HasDerivAt (fun s : ℝ => (c-p.a i)*s) (c-p.a i) s := by simpa using (hasDerivAt_id s).const_mul (c-p.a i)
  exact ((h.exp.const_mul (p.w i)).mul_const (f (p.a i))).congr_deriv (by ring)
def TiltConvex (R : ℝ → ℝ) : Prop := ∀ c : ℝ, ConvexOn ℝ (Ici 0) (fun s => exp (c*s)*R s)
abbrev shaped (P Q : ℝ → ℝ) := TiltConvex (fun s => ∫ u : ℝ, P (u^2)* Q ((√s-u)^2))
lemma expsplit (c a s : ℝ) : exp ((c-a)*s) = exp (c*s)*exp (-a*s) := by rw [← exp_add]; congr 1; ring
lemma tc_of_sq (p : Spec ι) (h : ∀ s ≥ 0, ∀ c : ℝ, 0 ≤ ∑ i, tilt p s i*(c-p.a i)^2) : TiltConvex (valS p) := by
  intro c
  let f := mg p c (fun _ => 1)
  let g := mg p c (fun a => c-a)
  let j := mg p c (fun a => (c-a)^2)
  have he : (fun s => exp (c*s)*valS p s) = f := by funext s; simp only [f,mg,valS,tilt, Finset.mul_sum, expsplit, mul_one, mul_left_comm]
  rw [he]
  have hf (s) : HasDerivAt f (g s) s := by simpa only [mul_one] using mgDeriv p c (fun _ => 1) s
  have hg (s) : HasDerivAt g (j s) s := by simpa only [j, sq] using mgDeriv p c (fun a => c-a) s
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := g) (f'' := j) (convex_Ici _)
  · exact fun s hs => (hf s).continuousAt.continuousWithinAt
  · exact fun s hs => (hf s).hasDerivWithinAt
  · exact fun s hs => (hg s).hasDerivWithinAt
  · intro s hs
    have H := mul_nonneg (exp_pos (c*s)).le (h s (interior_subset hs) c)
    simp only [j,mg,expsplit]
    simpa only [tilt, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using H
lemma spec_shape {p : Spec ι} {q : Spec κ} (hp : Tests p) (hq : Tests q) : shaped (valS p) (valS q) := by
  have H := tc_of_sq (prodSpec p q) (fun s hs c => by simpa only [neg_one_mul, sub_eq_neg_add] using square_conv hp hq (-1) c hs)
  intro c; apply (H c).congr; intro s hs
  have hh := convolution_moment p q (√s) (fun _ => 1)
  simp only [Real.sq_sqrt (show 0 ≤ s from hs),Fintype.sum_prod_type, mul_one] at hh
  simp only [valS,Fintype.sum_prod_type, ← hh, Finset.sum_mul]
  simp only [Finset.mul_sum]
lemma log_of_tc {f : ℝ → ℝ} (h : TiltConvex f) (hp : ∀ s ≥ 0, 0 < f s) : ConvexOn ℝ (Ici 0) (fun s => log (f s)) := by
  refine ⟨convex_Ici _, ?_⟩; intro x hx y hy a b ha hb hab; simp only [smul_eq_mul]
  by_cases hxy : x=y
  · subst y; rw [← add_mul, ← add_mul, hab, one_mul, one_mul]
  let c := (log (f y)-log (f x))/(x-y)
  have he : c*x+log (f x)=c*y+log (f y) := by dsimp [c]; field_simp [sub_ne_zero.mpr hxy]; ring
  have h1 := (h c).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1
  have hg (s) (hs : 0 ≤ s) : exp (c*s)*f s = exp (c*s+log (f s)) := by rw [exp_add,exp_log (hp _ hs)]
  rw [hg _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)), hg _ hx, hg _ hy, ← he, ← add_mul, hab, one_mul, exp_le_exp] at h1
  nlinarith [congrArg (fun u => b*u) he, congrArg (fun u => u*(c*x+log (f x))) hab]
lemma tc_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, TiltConvex (f n)) (hg : ∀ s ≥ 0, Tendsto (fun n => f n s) atTop (nhds (g s))) : TiltConvex g := by
  intro c; refine ⟨convex_Ici _, ?_⟩; intro x hx y hy a b ha hb hab
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hg _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)))) ((tendsto_const_nhds.smul (tendsto_const_nhds.mul (hg x hx))).add (tendsto_const_nhds.smul (tendsto_const_nhds.mul (hg y hy)))) (fun n => (hf n c).2 hx hy ha hb hab)
lemma shape_lim {P Q : ℕ → ℝ → ℝ} {p q : ℝ → ℝ} (ht : ∀ n, shaped (P n) (Q n)) (hp : ∀ n, ContinuousOn (P n) (Ici 0)) (hq : ∀ n, ContinuousOn (Q n) (Ici 0)) {dom : ℝ → ℝ} (hd : Integrable dom) {M : ℝ} (hbd : ∀ n u, |P n (u^2)| ≤ dom u) (hbq : ∀ n s, 0 ≤ s → |Q n s| ≤ M) (hpl : ∀ s > 0, Tendsto (fun n => P n s) atTop (nhds (p s))) (hql : ∀ s > 0, Tendsto (fun n => Q n s) atTop (nhds (q s))) : shaped p q := by
  apply tc_limit ht; intro s hs
  refine tendsto_integral_of_dominated_convergence (fun u => dom u*M) ?_ (hd.mul_const M) ?_ ?_
  · intro n; apply Continuous.aestronglyMeasurable
    exact ((hp n).comp_continuous (f := fun u : ℝ => u^2) (by fun_prop) (fun u => sq_nonneg u)).mul ((hq n).comp_continuous (f := fun u : ℝ => (√s-u)^2) (by fun_prop) (fun u => sq_nonneg (√s-u)))
  · intro n; filter_upwards with u; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbd _ _) (hbq _ _ (sq_nonneg _)) (abs_nonneg _) ((abs_nonneg _).trans (hbd n u))
  · filter_upwards [volume.ae_ne (0:ℝ), volume.ae_ne (√s)] with u hu hs'; exact (hpl _ (sq_pos_of_ne_zero hu)).mul (hql _ (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hs'))))

def PS (P : ℝ[X]) {e h : ℝ} (he : 0 < e) (hh : 0 < h) : Spec P.support where
  w k := P.coeff k
  a k := e+h*(k:ℕ)
  pos k := by positivity
lemma PS_mom (P : ℝ[X]) {e h : ℝ} (he : 0 < e) (hh : 0 < h) (s : ℝ) (g : ℝ → ℝ) :
    (∑ i, tilt (PS P he hh) s i * g ((PS P he hh).a i)) = exp (-e*s) * P.sum (fun i w => w*exp (-h*s)^i*g (e+h*i)) := by
  rw [Polynomial.sum_def]; conv_rhs => rw [← Finset.sum_coe_sort, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k hk; simp only [tilt,PS]
  rw [show -(e+h*(k:ℕ))*s = -e*s + (k:ℕ)*(-h*s) by ring, exp_add, Real.exp_nat_mul]; ring
abbrev eu (P : ℝ[X]) := X * derivative P
lemma eval_mom (P : ℝ[X]) (A B C z : ℝ) : P.sum (fun i w => w*z^i*(A*i^2+B*i+C)) = A*(eu (eu P)).eval z+B*(eu P).eval z+C*P.eval z := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.sum_add_index]
    · rw [hP,hQ]; simp only [eu, Polynomial.derivative_add, mul_add, eval_add]; ring
    all_goals intros; ring
  | monomial i w =>
    rw [Polynomial.sum_monomial_index]
    · have he (a : ℝ) : eu (monomial i a) = monomial i ((i:ℝ)*a) := by
        cases i with
        | zero => simp [eu]
        | succ i => simp [eu, X_mul_monomial, Nat.cast_succ]; ring
      rw [he, he]; simp [eval_monomial]; ring
    · ring
lemma valPS (P : ℝ[X]) {e h : ℝ} (he : 0 < e) (hh : 0 < h) : valS (PS P he hh) = fun s => exp (-e*s)*P.eval (exp (-h*s)) := by
  funext s; have H := PS_mom P he hh s (fun _ => 1); have J := eval_mom P 0 0 1 (exp (-h*s))
  simp only [zero_mul,zero_add,one_mul,mul_one] at H J; rw [J] at H; exact H
def B : ℕ → (ℕ → ℝ) → ℝ[X]
  | 0, f => C (f 0)
  | n+1, f => (1-X)*B n f + X*B n (fun k => f (k+1))
def D (f : ℕ → ℝ) (k : ℕ) : ℝ := (k:ℝ)*(f k-f (k-1))
lemma B_zero (n : ℕ) : B n (fun _ => 0) = 0 := by induction n with | zero => simp [B] | succ n ih => simp [B, ih]
lemma B_linear (n : ℕ) (f g : ℕ → ℝ) (c : ℝ) : B n (fun k => c*f k+g k) = C c * B n f+B n g := by
  induction n generalizing f g with
  | zero => simp [B]
  | succ n ih => simp only [B, ih]; ring
lemma gen_B (n : ℕ) (f : ℕ → ℝ) : eu (B n f) = B n (D f) := by
  induction n generalizing f with
  | zero => simp [B,D,eu]
  | succ n ih =>
    have idf : (fun k => D f (k+1)) = fun k => 1*D (fun j => f (j+1)) k + (-1 * f k + f (k+1)) := by funext k; cases k <;> simp [D] <;> ring
    simp only [eu, B, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X, idf]
    rw [B_linear, B_linear]; simp only [map_neg, map_one]; dsimp [eu] at ih
    linear_combination (1-X) * ih f + X * ih (fun k => f (k+1))
lemma B_nonneg (n : ℕ) (f : ℕ → ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) (hf : ∀ k ≤ n, 0 ≤ f k) : 0 ≤ (B n f).eval z := by
  induction n generalizing f with
  | zero => simpa [B] using hf 0 le_rfl
  | succ n ih =>
    simp only [B,eval_add,eval_mul,eval_sub,eval_one,eval_X]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (ih _ (fun k hk => hf k (by omega)))) (mul_nonneg hz.1 (ih _ (fun k hk => hf (k+1) (by omega))))
lemma convex_generator {f : ℕ → ℝ} {n : ℕ} (hf : ∀ k ≤ n, 0 < f k) (hm : ∀ k < n, f k ≤ f (k+1)) (hc : ∀ k, k+2 ≤ n → f (k+1)^2 ≤ f k*f (k+2)) {k : ℕ} (hk : k ≤ n) : (D f k)^2 ≤ f k * D (D f) k := by
  cases k with
  | zero => simp [D]
  | succ k =>
    cases k with
    | zero => simp [D]; nlinarith [mul_nonneg (hf 0 (by omega)).le (sub_nonneg.mpr (hm 0 (by omega)))]
    | succ k =>
      have H := hc k hk
      have H2 := mul_nonneg (hf (k+1) (by omega)).le (sub_nonneg.mpr (hm (k+1) (by omega)))
      simp [D, Nat.cast_succ] at *
      nlinarith only [mul_nonneg (show 0 ≤ ((k:ℝ)+2) * (k+1) by positivity) (sub_nonneg.mpr H), mul_nonneg (show 0 ≤ (k:ℝ)+2 by positivity) H2]
lemma quad_pos {a b c : ℝ} (h : ∀ x : ℝ, 0 ≤ a*x^2+b*x+c) {u v w : ℝ} (hu : 0 < u) (hv : v^2 ≤ u*w) : 0 ≤ a*w+b*v+c*u := by
  have ha : 0 ≤ a := by
    by_contra! hn
    have hc : 0 ≤ c := by simpa using h 0
    let t := √((c+1)/(-a))
    have ht : t^2 = (c+1)/(-a) := Real.sq_sqrt (div_nonneg (by linarith) (neg_nonneg.mpr hn.le))
    have he := (eq_div_iff (neg_ne_zero.mpr hn.ne)).mp ht
    nlinarith only [h t, h (-t), he]
  have hm := mul_nonneg (h (v/u)) (sq_nonneg u)
  field_simp [hu.ne'] at hm; apply nonneg_of_mul_nonneg_right _ hu; nlinarith [mul_nonneg ha (sub_nonneg.mpr hv)]
lemma approx_tests {f : ℕ → ℝ} {n : ℕ} (hf : ∀ k ≤ n, 0 < f k) (hm : ∀ k < n, f k ≤ f (k+1)) (hc : ∀ k, k+2 ≤ n → f (k+1)^2 ≤ f k*f (k+2)) {e h : ℝ} (he : 0 < e) (hh : 0 < h) : Tests (PS (B n f) he hh) := by
  intro s hs g hg hg0; rw [PS_mom]; apply mul_nonneg (exp_pos _).le
  obtain ⟨a,b,c,hg⟩ := hg
  let A := a*h^2
  let E := 2*a*e*h+b*h
  let Cc := a*e^2+b*e+c
  have h1 (x : ℝ) : g (e+h*x)= A*x^2+E*x+Cc := by rw [hg]; dsimp [A,E,Cc]; ring
  simp_rw [h1, eval_mom, gen_B]
  have hl (k) (hk : k ≤ n) := quad_pos (fun x => h1 x ▸ hg0 (e+h*x)) (hf k hk) (convex_generator hf hm hc hk)
  have H := B_nonneg n _ (show exp (-h*s) ∈ Icc 0 1 from ⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) hs)⟩) hl
  have eqp : B n (fun k => A*D (D f) k + E*D f k + Cc*f k) = C A * B n (D (D f)) + C E * B n (D f) + C Cc * B n f := by
    convert B_linear n (D (D f)) (fun k => E*D f k + Cc*f k) A using 1
    · congr 1; funext k; ring
    · rw [B_linear]; have h2 := B_linear n f (fun _ => 0) Cc; simp only [add_zero,B_zero] at h2; rw [h2]; ring
  rw [eqp,eval_add,eval_add,eval_mul,eval_mul,eval_mul,eval_C,eval_C,eval_C] at H; exact H
lemma bern_rec (n k : ℕ) (hk : k ≤ n) : bernsteinPolynomial ℝ (n+1) (k+1) = (1-X)*bernsteinPolynomial ℝ n (k+1) + X*bernsteinPolynomial ℝ n k := by
  rcases lt_or_eq_of_le hk with h|rfl
  · simp only [bernsteinPolynomial, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, pow_succ']; rw [show n-k = n-(k+1)+1 by omega, pow_succ (1-X)]; ring
  · simp [bernsteinPolynomial, pow_succ]; ring
lemma B_explicit (n : ℕ) (f : ℕ → ℝ) : B n f = ∑ i ∈ Finset.range (n+1), C (f i)*bernsteinPolynomial ℝ n i := by
  induction n generalizing f with
  | zero => simp [B, bernsteinPolynomial]
  | succ n ih =>
    rw [B, ih, ih, Finset.sum_range_succ' (fun i => C (f i)*bernsteinPolynomial ℝ (n+1) i)]; simp_rw [Finset.mul_sum]
    have ee : ∑ i ∈ Finset.range (n+1), C (f (i+1))*bernsteinPolynomial ℝ (n+1) (i+1) = ∑ i ∈ Finset.range (n+1), (C (f (i+1))*((1-X)*bernsteinPolynomial ℝ n (i+1)) + C (f (i+1))*(X*bernsteinPolynomial ℝ n i)) := Finset.sum_congr rfl (fun i hi => by rw [bern_rec n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), mul_add])
    rw [ee, Finset.sum_add_distrib, Finset.sum_range_succ' (fun i => (1-X)*(C (f i)*bernsteinPolynomial ℝ n i)), Finset.sum_range_succ (fun i => C (f (i+1))*((1-X)*bernsteinPolynomial ℝ n (i+1)))]
    simp only [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n), mul_zero, add_zero]
    have e0 : bernsteinPolynomial ℝ (n+1) 0 = (1-X)*bernsteinPolynomial ℝ n 0 := by simp [bernsteinPolynomial,pow_succ,mul_comm]
    rw [e0]; simp only [mul_left_comm]; abel
lemma B_BA (n : ℕ) (f : C(unitInterval,ℝ)) (ff : ℕ → ℝ) (hf : ∀ i : Fin (n+1), ff i = f (bernstein.z i)) (z : unitInterval) : (B n ff).eval (z:ℝ) = bernsteinApproximation n f z := by
  rw [B_explicit, Polynomial.eval_finsetSum, bernsteinApproximation.apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro i hi; rw [Polynomial.eval_mul, Polynomial.eval_C, hf]; exact mul_comm _ _
lemma B_abs (f : ℕ → ℝ) (n : ℕ) (M z : ℝ) (hz : z ∈ Icc 0 1) (hM : ∀ k ≤ n, |f k| ≤ M) : |(B n f).eval z| ≤ M := by
  induction n generalizing f with
  | zero => simpa [B] using hM 0 le_rfl
  | succ n ih =>
    simp only [B, eval_add,eval_mul,eval_sub,eval_X,eval_one]; refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hz.1, abs_of_nonneg (sub_nonneg.mpr hz.2)]
    calc
      _ ≤ (1-z)*M+z*M := add_le_add (mul_le_mul_of_nonneg_left (ih f (fun k hk => hM k (by omega))) (sub_nonneg.mpr hz.2)) (mul_le_mul_of_nonneg_left (ih _ (fun k hk => hM (k+1) (by omega))) hz.1)
      _ = _ := by ring

abbrev prof (p : ℝ → ℝ) (s : ℝ) := p (√s)
lemma prof_anti {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) : AntitoneOn (prof p) (Ici 0) := by
  intro s hs u hu hsu; by_contra! h
  have hlt : s < u := hsu.lt_of_ne (by rintro rfl; exact lt_irrefl _ h)
  have hn : ∀ t ∈ Set.Ioi (√u), prof p s ≤ p t := by
    intro t ht
    have ht' : 0 ≤ t := (sqrt_nonneg _).trans (le_of_lt ht)
    have ht2 : u < t^2 := by nlinarith [mul_self_lt_mul_self (sqrt_nonneg u) ht, Real.sq_sqrt hu]
    have hh := hp.2.2.2.2.slope_mono_adjacent hs (Set.mem_Ici.mpr (sq_nonneg t)) hlt ht2
    rw [Real.sqrt_sq ht'] at hh
    have hb := (div_pos (sub_pos.mpr (log_lt_log (hp.1 _) h)) (sub_pos.mpr hlt)).trans_le hh
    have hc := (lt_div_iff₀ (sub_pos.mpr ht2)).mp hb
    exact le_of_lt ((Real.log_lt_log_iff (hp.1 _) (hp.1 _)).mp (by dsimp [prof] at *; linarith [Real.log_lt_log (hp.1 _) h]))
  have hi : IntegrableOn (fun _ : ℝ => prof p s) (Set.Ioi (√u)) := hp.2.1.integrableOn.mono' aestronglyMeasurable_const (ae_restrict_mem measurableSet_Ioi |>.mono (fun t ht => by rw [Real.norm_eq_abs, abs_of_pos (hp.1 _)]; exact hn t ht))
  simpa [integrableOn_const_iff, (hp.1 _).ne', Real.volume_Ioi,prof] using hi
lemma prof_sq {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) (u : ℝ) : prof p (u^2) = p u := by simp [prof, sqrt_sq_eq_abs, ← hp.2.2.2.1 u]
lemma bound_zero {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) {s : ℝ} (hs : 0 ≤ s) : prof p s ≤ p 0 := by simpa only [prof,sqrt_zero] using prof_anti hp (show 0 ≤ (0:ℝ) from le_rfl) hs hs
lemma prof_cont {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) {s : ℝ} (hs : 0 < s) : ContinuousAt (prof p) s := by
  have hc := hp.2.2.2.2.continuousOn_interior
  rw [interior_Ici] at hc
  simpa only [Function.comp_def,exp_log (hp.1 _)] using Real.continuous_exp.continuousAt.comp (hc.continuousAt (Ioi_mem_nhds hs))
abbrev samples (p : ℝ → ℝ) (e L : ℝ) (n k : ℕ) := prof p (e+L*(1-(k:ℝ)/n))
lemma sample_props {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) {e L : ℝ} (he : 0 < e) (hL : 0 < L) (n : ℕ) : (∀ k ≤ n, 0 < samples p e L n k) ∧ (∀ k < n, samples p e L n k ≤ samples p e L n (k+1)) ∧ (∀ k, k+2 ≤ n → samples p e L n (k+1)^2 ≤ samples p e L n k * samples p e L n (k+2)) := by
  let z := fun k : ℕ => e+L*(1-(k:ℝ)/n)
  have h0 (k : ℕ) (hk : k ≤ n) : 0 ≤ z k := by
    have hh : (k:ℝ)/n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
    dsimp [z]; positivity
  have h1 (k : ℕ) : z (k+1) ≤ z k := by dsimp [z]; push_cast; gcongr; linarith
  refine ⟨fun k _ => hp.1 _, fun k hk => prof_anti hp (h0 _ (by omega)) (h0 k hk.le) (h1 k), ?_⟩
  intro k hk
  have mid := hp.2.2.2.2.2 (x := z k) (y := z (k+2)) (h0 k (by omega)) (h0 (k+2) hk) (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  have heq : (1/2:ℝ)*z k + (1/2)*z (k+2) = z (k+1) := by dsimp [z]; push_cast; ring
  simp only [smul_eq_mul,heq] at mid
  apply (Real.log_le_log_iff (sq_pos_of_pos (hp.1 _)) (mul_pos (hp.1 _) (hp.1 _))).mp
  rw [Real.log_mul (hp.1 _).ne' (hp.1 _).ne', Real.log_pow]
  change (2:ℝ)*log (prof p (z (k+1))) ≤ log (prof p (z k)) + log (prof p (z (k+2))); dsimp [prof]; linarith
abbrev eta (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
lemma eta_pos (n : ℕ) : 0 < eta n := by dsimp [eta]; positivity
lemma eta_tend : Tendsto eta atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
abbrev damp (e s : ℝ) := exp (-e*s)
abbrev squash (h s : ℝ) := (1-damp h s)/h
lemma damp_mem {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) : damp h s ∈ Icc 0 1 := ⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) hs)⟩
lemma squash_nn {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) : 0 ≤ squash h s := div_nonneg (sub_nonneg.mpr (damp_mem hh hs).2) hh.le
lemma squash_tend (s : ℝ) : Tendsto (fun n : ℕ => squash (eta n) s) atTop (nhds s) := by
  have hd := ((hasDerivAt_id (0:ℝ)).const_mul (-s)).exp
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have h0 : Tendsto eta atTop (nhdsWithin 0 ({0}:Set ℝ)ᶜ) := tendsto_nhdsWithin_iff.mpr ⟨eta_tend, Eventually.of_forall (fun n => (eta_pos n).ne')⟩
  convert (hd.comp h0).neg using 1
  · funext n; simp [slope, div_eq_mul_inv,squash,damp]; ring
  · simp
abbrev Pn (p : ℝ → ℝ) (e h : ℝ) (n : ℕ) (s : ℝ) := damp e s*(B n (samples p e (1/h) n)).eval (damp h s)
abbrev Ph (p : ℝ → ℝ) (e h s : ℝ) := damp e s*prof p (e+squash h s)
abbrev Pe (p : ℝ → ℝ) (e s : ℝ) := damp e s*prof p (e+s)
lemma Pn_shape {p q : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) (hq : q ∈ OMA.S_mo_476529.C) {e h : ℝ} (he : 0 < e) (hh : 0 < h) (n : ℕ) : shaped (Pn p e h n) (Pn q e h n) := by
  obtain ⟨p1,p2,p3⟩ := sample_props hp he (one_div_pos.mpr hh) n
  obtain ⟨q1,q2,q3⟩ := sample_props hq he (one_div_pos.mpr hh) n
  simpa only [valPS] using spec_shape (approx_tests p1 p2 p3 he hh) (approx_tests q1 q2 q3 he hh)
lemma Pn_tend {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) {e h s : ℝ} (he : 0 < e) (hh : 0 < h) (hs : 0 ≤ s) : Tendsto (fun n => Pn p e h n s) atTop (nhds (Ph p e h s)) := by
  let F : C(unitInterval,ℝ) := ⟨fun z => prof p (e+1/h*(1-z)), by
    apply continuous_iff_continuousAt.mpr; intro z
    have hc : ContinuousAt (fun z : unitInterval => e+1/h*(1-(z:ℝ))) z := by fun_prop
    exact ContinuousAt.comp (f := fun z : unitInterval => e+1/h*(1-(z:ℝ))) (prof_cont hp (add_pos_of_pos_of_nonneg he (mul_nonneg (by positivity) (sub_nonneg.mpr z.2.2)))) hc⟩
  let z : unitInterval := ⟨_, damp_mem hh hs⟩
  have hc : Continuous (fun g : C(unitInterval,ℝ) => g z) := by fun_prop
  have H : Tendsto (fun n => bernsteinApproximation n F z) atTop (nhds (F z)) := hc.continuousAt.tendsto.comp (bernsteinApproximation_uniform F)
  have heq (n) := B_BA n F (samples p e (1/h) n) (fun i => rfl) z
  have ez : F z = prof p (e+squash h s) := by dsimp only [F,z,squash,ContinuousMap.coe_mk]; congr 2; ring
  rw [ez] at H; exact tendsto_const_nhds.mul (H.congr (fun n => (heq n).symm))
lemma Pn_bound {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) {e h s : ℝ} (he : 0 < e) (hh : 0 < h) (hs : 0 ≤ s) (n : ℕ) : |Pn p e h n s| ≤ damp e s*p 0 := by
  rw [Pn,abs_mul,abs_of_pos (exp_pos _)]; apply mul_le_mul_of_nonneg_left _ (exp_pos _).le; apply B_abs _ _ _ _ (damp_mem hh hs)
  intro k hk; rw [abs_of_pos (hp.1 _)]; apply bound_zero hp
  have : (k:ℝ)/n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  positivity
lemma Ph_cont {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) {e h : ℝ} (he : 0 < e) (hh : 0 < h) : ContinuousOn (Ph p e h) (Ici 0) := by
  intro s hs; apply ContinuousAt.continuousWithinAt; apply ContinuousAt.mul (by unfold damp; fun_prop)
  exact ContinuousAt.comp (f := fun s => e+squash h s) (prof_cont hp (add_pos_of_pos_of_nonneg he (squash_nn hh hs))) (by unfold squash damp; fun_prop)
lemma Ph_tend {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) {e s : ℝ} (he : 0 < e) (hs : 0 < s) : Tendsto (fun n => Ph p e (eta n) s) atTop (nhds (Pe p e s)) := tendsto_const_nhds.mul ((prof_cont hp (add_pos he hs)).tendsto.comp (tendsto_const_nhds.add (squash_tend s)))
lemma Pe_cont {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) {e : ℝ} (he : 0 < e) : ContinuousOn (Pe p e) (Ici 0) := by
  intro s hs; apply ContinuousAt.continuousWithinAt; apply ContinuousAt.mul (by unfold damp; fun_prop)
  exact (prof_cont hp (add_pos_of_pos_of_nonneg he hs)).comp (show ContinuousAt (fun s : ℝ => e+s) s by fun_prop)
lemma Pe_tend {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) {s : ℝ} (hs : 0 < s) : Tendsto (fun n => Pe p (eta n) s) atTop (nhds (prof p s)) := by
  have H := (prof_cont hp hs).tendsto.comp (show Tendsto (fun n => eta n+s) atTop (nhds s) by simpa using eta_tend.add_const s)
  have G : Tendsto (fun n => damp (eta n) s) atTop (nhds 1) := by simpa [damp,Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (eta_tend.neg.mul_const s)
  simpa only [Pe,Function.comp_apply,one_mul] using G.mul H
lemma Ph_bound {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) {e h s : ℝ} (he : 0 < e) (hh : 0 < h) (hs : 0 ≤ s) : |Ph p e h s| ≤ damp e s*p 0 := by
  rw [Ph, abs_mul, abs_of_pos (exp_pos _),abs_of_pos (hp.1 _)]; exact mul_le_mul_of_nonneg_left (bound_zero hp (add_nonneg he.le (squash_nn hh hs))) (exp_pos _).le
lemma Pe_bound {p : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) : |Pe p e s| ≤ prof p s := by
  rw [Pe,abs_mul, abs_of_pos (exp_pos _), abs_of_pos (hp.1 _)]; exact (mul_le_of_le_one_left (hp.1 _).le (damp_mem he hs).2).trans (prof_anti hp hs (add_nonneg he.le hs) (by linarith))
lemma full_shape {p q : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) (hq : q ∈ OMA.S_mo_476529.C) : shaped (prof p) (prof q) := by
  have step1 {e h : ℝ} (he : 0 < e) (hh : 0 < h) : shaped (Ph p e h) (Ph q e h) := by
    apply shape_lim (Pn_shape hp hq he hh) (fun n => by unfold Pn damp; fun_prop) (fun n => by unfold Pn damp; fun_prop) ((integrable_exp_neg_mul_sq he).mul_const (p 0)) (M := q 0)
    · exact fun n u => Pn_bound hp he hh (sq_nonneg u) n
    · exact fun n s hs => (Pn_bound hq he hh hs n).trans (mul_le_of_le_one_left (hq.1 _).le (damp_mem he hs).2)
    · exact fun s hs => Pn_tend hp he hh hs.le
    · exact fun s hs => Pn_tend hq he hh hs.le
  have step2 {e : ℝ} (he : 0 < e) : shaped (Pe p e) (Pe q e) := by
    apply shape_lim (fun n => step1 he (eta_pos n)) (fun n => Ph_cont hp he (eta_pos n)) (fun n => Ph_cont hq he (eta_pos n)) ((integrable_exp_neg_mul_sq he).mul_const (p 0)) (M := q 0)
    · exact fun n u => Ph_bound hp he (eta_pos n) (sq_nonneg u)
    · exact fun n s hs => (Ph_bound hq he (eta_pos n) hs).trans (mul_le_of_le_one_left (hq.1 _).le (damp_mem he hs).2)
    · exact fun s hs => Ph_tend hp he hs
    · exact fun s hs => Ph_tend hq he hs
  apply shape_lim (fun n => step2 (eta_pos n)) (fun n => Pe_cont hp (eta_pos n)) (fun n => Pe_cont hq (eta_pos n)) hp.2.1 (M := q 0)
  · intro n u; simpa only [prof_sq hp] using Pe_bound hp (eta_pos n) (sq_nonneg u)
  · exact fun n s hs => (Pe_bound hq (eta_pos n) hs).trans (bound_zero hq hs)
  · exact fun s hs => Pe_tend hp hs
  · exact fun s hs => Pe_tend hq hs
lemma positive {p q : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) (hq : q ∈ OMA.S_mo_476529.C) (x : ℝ) : 0 < convolution p q (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  change 0 < ∫ t : ℝ, p t * q (x-t)
  have h : ∀ t : ℝ, 0 < p t * q (x-t) := fun t => mul_pos (hp.1 _) (hq.1 _)
  apply (integral_pos_iff_support_of_nonneg (fun t => (h t).le) ?_).mpr
  · have he : Function.support (fun t => p t * q (x-t)) = Set.univ := Set.eq_univ_of_forall (fun t => (h t).ne'); rw [he]; simp
  · apply (hp.2.1.mul_const (q 0)).mono'
    · exact hp.2.1.aestronglyMeasurable.mul (hq.2.1.aestronglyMeasurable.comp_measurePreserving (volume.measurePreserving_sub_left x))
    · filter_upwards with t; rw [Real.norm_eq_abs, abs_of_pos (h t)]; apply mul_le_mul_of_nonneg_left _ (hp.1 _).le
      simpa only [prof_sq hq] using bound_zero hq (sq_nonneg (x-t))
lemma even_conv {p q : ℝ → ℝ} (hp : p ∈ OMA.S_mo_476529.C) (hq : q ∈ OMA.S_mo_476529.C) (x : ℝ) : convolution p q (ContinuousLinearMap.mul ℝ ℝ) volume x = convolution p q (ContinuousLinearMap.mul ℝ ℝ) volume |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_neg hx]; change (∫ t : ℝ, p t * q (x-t)) = ∫ t : ℝ, p t * q (-x-t)
  rw [← integral_neg_eq_self (fun t : ℝ => p t * q (-x-t))]; apply integral_congr_ae; filter_upwards with t
  rw [hp.2.2.2.1 t, hp.2.2.2.1 (-t), hq.2.2.2.1 (x-t), hq.2.2.2.1 (-x - -t), abs_neg, show -x - -t = -(x-t) by ring, abs_neg]
end Spectral
open Spectral

theorem OMA.solution : type_of% @OMA.S_mo_476529.main := by
  intro p q hp hq
  refine ⟨positive hp hq, ?_, ?_, even_conv hp hq, ?_⟩
  · exact hp.2.1.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hq.2.1
  · rw [integral_convolution _ hp.2.1 hq.2.1, hp.2.2.1, hq.2.2.1]; simp
  · apply log_of_tc _ (fun s _ => positive hp hq (√s))
    change TiltConvex (fun s => ∫ u : ℝ, p u * q (√s-u))
    simpa only [shaped, prof_sq hp,prof_sq hq] using full_shape hp hq
end