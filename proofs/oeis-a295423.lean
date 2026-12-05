import OMAStatements.S_oeis_a295423
namespace PG
open Finset ArithmeticFunction Real Chebyshev
lemma conv (F : ℕ → ℝ) (hF : ∀ n, F n = ∑ i ∈ Ioc 0 n, Real.log i) (n b : ℕ) (h : n≤b) : F n = ∑ i ∈ Ioc 0 b, Λ i * ((n/i : ℕ):ℝ) := by
  rw [hF]; simp_rw [← ArithmeticFunction.log_apply, ← vonMangoldt_mul_zeta]; rw [sum_Ioc_mul_zeta_eq_sum]
  apply sum_subset_zero_on_sdiff (Ioc_subset_Ioc_right h) <;> intros <;> simp_all [Finset.mem_Ioc,Finset.mem_sdiff,Nat.div_eq_of_lt]
def weight (z : ℕ) : ℤ := z + ((z/30 : ℕ):ℤ) - ((z/2:ℕ):ℤ) - ((z/3:ℕ):ℤ) - ((z/5:ℕ):ℤ)
lemma wt (z : ℕ) : 0 ≤ weight z ∧ weight z ≤ 1 ∧ (1 ≤ z → z < 6 → weight z=1) := by
  have cert : ∀ i : Fin 30, 0 ≤ weight i ∧ weight i ≤ 1 := by decide
  have ww : weight z = weight (z%30) := by
    have wh (m : ℕ) : weight (m+30)=weight m := by simp [weight]; omega
    induction z using Nat.strong_induction_on with
    | h z ih =>
      by_cases hz : z<30
      · simp [Nat.mod_eq_of_lt hz]
      · rw [← Nat.sub_add_cancel (show 30≤z by omega), wh, ih (z-30) (by omega),Nat.add_mod_right]
  have hu := cert ⟨z%30,by omega⟩
  refine ⟨ww ▸ hu.1,ww ▸ hu.2,?_⟩
  intro hz hlt; interval_cases z <;> decide
lemma weight_div (n i a b : ℕ) (ha : a*b=30) : (30*n/i)/a = b*n/i := by
  have h0 : 0<a := by cases a <;> simp_all
  rw [Nat.div_div_eq_div_mul, mul_comm i, ← Nat.div_div_eq_div_mul, ← ha, Nat.mul_assoc, Nat.mul_div_cancel_left _ h0]
lemma sand (F : ℕ → ℝ) (hF : ∀ n, F n = ∑ i ∈ Ioc 0 n, Real.log i) (n : ℕ) :
    let V := F (30*n) + F n - F (15*n) - F (10*n) - F (6*n)
    psi ((30*n:ℕ):ℝ) - psi ((5*n:ℕ):ℝ) ≤ V ∧ V ≤ psi ((30*n:ℕ):ℝ) := by
  let S := Ioc 0 (30*n)
  let w (i : ℕ) := weight (30*n/i)
  have eqw : F (30*n) + F n - F (15*n) - F (10*n) - F (6*n) = ∑ i ∈ S, Λ i * (w i : ℝ) := by
    rw [conv F hF (30*n) (30*n) (by omega),conv F hF n (30*n) (by omega),conv F hF (15*n) (30*n) (by omega),conv F hF (10*n) (30*n) (by omega),conv F hF (6*n) (30*n) (by omega)]
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro i hi
    unfold w weight; rw [weight_div n i 30 1 (by decide),weight_div n i 2 15 (by decide),weight_div n i 3 10 (by decide),weight_div n i 5 6 (by decide),one_mul]; simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast]; ring
  dsimp only; rw [eqw]; simp only [psi, Nat.floor_natCast]
  have sub : Ioc 0 (5*n) ⊆ S := Ioc_subset_Ioc_right (by omega)
  constructor
  · rw [← sum_sdiff_eq_sub sub, ← sum_sdiff sub (f:=fun i => Λ i * (w i : ℝ))]
    have hn : ∀ i, 0 ≤ Λ i * (w i : ℝ) := fun i => mul_nonneg vonMangoldt_nonneg (by exact_mod_cast (wt (30*n/i)).1)
    apply le_add_of_le_of_nonneg _ (sum_nonneg (fun i _ => hn i)); apply sum_le_sum; intro i hi
    simp [S,Finset.mem_sdiff,Finset.mem_Ioc] at hi
    have hi0 := hi.1.1
    have hlt := hi.2 hi0
    have hw : w i = 1 := (wt _).2.2 (by apply (Nat.le_div_iff_mul_le hi0).mpr; simpa using hi.1.2) (by apply (Nat.div_lt_iff_lt_mul hi0).mpr; omega)
    simp [hw]
  · apply sum_le_sum; intro i hi
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (wt (30*n/i)).2.1 : (w i : ℝ) ≤ 1) vonMangoldt_nonneg) (by simp)
lemma logfac (n : ℕ) (hn : 0<n) : let F := ∑ i ∈ Ioc 0 n, Real.log i
    (n:ℝ)*Real.log n-n+1 ≤ F ∧ F ≤ (n:ℝ)*Real.log n-n+1 + Real.log n := by
  have hm : MonotoneOn Real.log (Set.Icc ((1:ℕ):ℝ) n) := Real.strictMonoOn_log.monotoneOn.mono (fun _ h => lt_of_lt_of_le (by norm_num) h.1)
  have h1 := hm.sum_le_integral_Ico (show 1≤n by omega)
  have h2 := hm.integral_le_sum_Ico (show 1≤n by omega)
  simp [integral_log] at h1 h2
  have eq1 : ∑ i ∈ Ioc 0 n, Real.log i = ∑ i ∈ Ico 1 n, Real.log i + Real.log n := by
    rw [show Ioc 0 n = insert n (Ico 1 n) by ext; simp; omega, sum_insert right_notMem_Ico,add_comm]
  have eq2 : ∑ i ∈ Ico 1 n, Real.log ((i:ℝ)+1) = ∑ i ∈ Ioc 0 n, Real.log i := by
    have e := sum_Ico_add' (fun i : ℕ => Real.log i) 1 n 1
    simp only [Nat.cast_add,Nat.cast_one] at e
    rw [e, show Ioc 0 n = insert 1 (Ico (1+1) (n+1)) by ext; simp; omega]; simp
  dsimp only; constructor <;> linarith
lemma verror (F : ℕ → ℝ) (hF : ∀ n, F n = ∑ i ∈ Ioc 0 n, Real.log i) (n : ℕ) (hn : 0<n) :
    let C := 30 * Real.log 30 - 15 * Real.log 15 - 10 * Real.log 10 - 6 * Real.log 6
    let V := F (30*n)+F n - F (15*n)-F (10*n)-F (6*n)
    |V - (C*n - 1)| ≤ 5*Real.log (30*n) := by
  let f (x : ℝ) := x*Real.log x-x+1
  have b (a : ℕ) (ha : a>0) (hb : a≤30) : f (a*n) ≤ F (a*n) ∧ F (a*n) ≤ f (a*n) + Real.log (30*n) := by
    rw [hF]; have ht := logfac (a*n) (Nat.mul_pos ha hn)
    dsimp only at ht; push_cast at ht
    have hlog : Real.log ((a:ℝ)*n) ≤ Real.log (30*n) := Real.log_le_log (by positivity) (by gcongr; exact_mod_cast hb)
    exact ⟨ht.1,ht.2.trans (by dsimp [f]; linarith)⟩
  have eq : f (30*n)+f n-f (15*n)-f (10*n)-f (6*n)=(30 * Real.log 30 - 15 * Real.log 15 - 10 * Real.log 10 - 6 * Real.log 6)*n-1 := by simp [f,Real.log_mul,hn.ne']; ring
  have b1 := b 1 (by decide) (by decide)
  have b6 := b 6 (by decide) (by decide)
  have b10 := b 10 (by decide) (by decide)
  have b15 := b 15 (by decide) (by decide)
  have b30 := b 30 (by decide) (by decide)
  norm_num only [one_mul,Nat.cast_ofNat,Nat.cast_one] at *
  rw [abs_le]; constructor <;> linarith only [eq,b1.1,b1.2,b6.1,b6.2,b10.1,b10.2,b15.1,b15.2,b30.1,b30.2]
lemma C_low : 25 ≤ 30 * Real.log 30 - 15 * Real.log 15 - 10 * Real.log 10 - 6 * Real.log 6 := by
  rw [show (30:ℝ)=2*(3*5) by norm_num,show (15:ℝ)=3*5 by norm_num,show (10:ℝ)=2*5 by norm_num,show (6:ℝ)=2*3 by norm_num]; simp [Real.log_mul]
  have h3 := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
  have h5 := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (by norm_num : (2:ℝ)^2 ≤ 5)
  rw [Real.log_pow,Real.log_pow] at h3; rw [Real.log_pow] at h5; norm_num at h3 h5; linarith [Real.log_two_gt_d9]
lemma sqrt_err {x : ℝ} (hx : 1 ≤ x) : psi x - theta x ≤ 18 * Real.sqrt x := by
  have hh (n : ℕ) (hn : 2≤n) : psi (x ^ (n:ℝ)⁻¹) ≤ (Real.log 4+4)*x.sqrt := by
    grw [psi_le_const_mul_self (by positivity),Real.sqrt_eq_rpow]; gcongr
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have h4 : Real.log 4 < 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  nlinarith [psi_sub_theta_le_psi_add_psi_add_psi x,hh 2 (by decide),hh 3 (by decide),hh 5 (by decide),mul_le_mul_of_nonneg_right h4.le (Real.sqrt_nonneg x)]
abbrev Goal (n : ℕ) := ∃ p : ℕ, p.Prime ∧ n<p ∧ 3*p<4*n
lemma prime_large (C : ℝ) (hc : 25≤C)
    (up : ∀ n : ℕ, 0<n → psi (30*n) ≤ psi (5*n) + C*n - 1 + 5*Real.log (30*n))
    (lo : ∀ n : ℕ, 0<n → C*n - 1 - 5*Real.log (30*n) ≤ psi (30*n))
    (n : ℕ) (hn : 300000000 ≤ n) : Goal n := by
  let t := n/300+1
  have ht : 1000000 ≤ t := by dsimp [t]; omega
  have htr : (1000000:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ)<t := by linarith only [htr]
  have L := lo (13*t) (by omega)
  have U := up (10*t) (by omega)
  push_cast at L U; ring_nf at L U
  have sc (a : ℝ) (ha : 1≤a) (hb : a≤400) : Real.sqrt ((t:ℝ)*a) ≤ t/50 := by
    apply Real.sqrt_le_iff.mpr; constructor
    · positivity
    · nlinarith only [mul_le_mul_of_nonneg_left htr hp.le,mul_le_mul_of_nonneg_left hb hp.le]
  have logle (a : ℝ) (ha : 1≤a) (hb : a≤400) : Real.log ((t:ℝ)*a) ≤ t/25 := by
    linarith only [Real.log_sqrt (show 0≤(t:ℝ)*a by positivity),Real.log_le_sub_one_of_pos (x:=(Real.sqrt ((t:ℝ)*a))) (Real.sqrt_pos_of_pos (by positivity)),sc a ha hb]
  have H := sqrt_err (x:=(t:ℝ)*390) (by linarith only [htr])
  have J := sqrt_err (x:=(t:ℝ)*50) (by linarith only [htr])
  have Z := Chebyshev.theta_le_log4_mul_x (x := (t:ℝ)*50) (by positivity)
  have hlog : Real.log 4 ≤ 7/5 := by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have gap : theta ((t:ℝ)*300) < theta ((t:ℝ)*390) := by
    linarith only [hp,L,U,H,J,Z,sc 390 (by norm_num) (by norm_num),sc 50 (by norm_num) (by norm_num),logle 390 (by norm_num) (by norm_num),logle 300 (by norm_num) (by norm_num),theta_le_psi ((t:ℝ)*300),mul_le_mul_of_nonneg_right hlog hp.le,mul_le_mul_of_nonneg_right hc hp.le]
  unfold Goal; by_contra! h
  apply gap.not_ge; apply le_of_eq; simp only [theta]; congr 1
  ext p; simp only [mem_filter,mem_Ioc]
  have hu (a : ℕ) : ⌊(t:ℝ)*a⌋₊ = t*a := by rw [← Nat.cast_mul,Nat.floor_natCast]
  rw [show ⌊(t:ℝ)*390⌋₊ = t*390 from hu 390,show ⌊(t:ℝ)*300⌋₊ = t*300 from hu 300]
  by_cases hpp : p.Prime
  · specialize h p hpp; simp [hpp]; dsimp [t]; omega
  · simp [hpp]
def chain (x : ℕ) : List ℕ → Prop
  | [] => 300000000 ≤ x
  | p :: ps => p.Prime ∧ 3*p<4*x ∧ chain p ps
lemma valid (x : ℕ) (l : List ℕ) (hc : chain x l) (n : ℕ) (hxn : x≤n) (hn : n<300000000) : Goal n := by
  induction l generalizing x with
  | nil => unfold chain at hc; omega
  | cons p l ih =>
    by_cases h : p≤n
    · exact ih p hc.2.2 h
    · exact ⟨p,hc.1,by omega,by linarith [hc.2.1]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma finite_range (n : ℕ) (hn : 9≤n) (hb : n<300000000) : Goal n := by
  apply valid 9 [11,13,17,19,23,29,37,47,61,79,103,137,181,241,317,421,557,739,983,1307,1741,2311,3079,4099,5449,7253,9661,12853,17137,22817,30403,40531,54037,72047,96059,128053,170711,227611,303473,404597,539449,719239,958973,1278623,1704809,2273077,3030767,4041007,5388007,7183987,9578627,12771497,17028659,22704839,30273109,40364141,53818847,71758451,95677913,127570537,170094049,226792043,302389369] _ n hn hb
  dsimp only [chain]; repeat' apply And.intro
  all_goals norm_num
lemma supply (n : ℕ) (hn : 9≤n) : Goal n := by
  by_cases h : n<300000000
  · exact finite_range n hn h
  let F := fun n : ℕ => ∑ i ∈ Ioc 0 n, Real.log i
  apply prime_large _ C_low _ _ n (by omega) <;> intro t ht <;> have s := sand F (fun _ => rfl) t <;> have v := verror F (fun _ => rfl) t ht <;> dsimp only at s v <;> push_cast at s <;> rw [abs_le] at v <;> linarith only [s.1,s.2,v.1,v.2]
end PG

namespace W
open OMA.S_oeis_a295423 Finset Classical
abbrev R (k : ℕ) := (Nat.sqrt (8*k+1)-1)/2
abbrev C := consecutiveStartCount
def H (k n : ℕ) := (List.range n).flatMap fun i => List.replicate (C k (i+1)-C k (i+2)) (if i%2=0 then DyckStep.U else DyckStep.D)
def E (L : List DyckStep) := (L.filter (fun s => decide (s = DyckStep.U))).length
lemma criterion {k l a : ℕ} (hl : 0 < l) (ha : 0 < a) : a ≤ C k l ↔ a*l + l*(l-1)/2 ≤ k := by
  unfold C consecutiveStartCount; rw [Nat.le_div_iff_mul_le hl]; have := Nat.mul_pos ha hl; omega
lemma monoC (k i : ℕ) : C k (i+2) ≤ C k (i+1) := by
  by_cases h : C k (i+2) = 0
  · simp [h]
  apply (criterion (by omega) (by omega)).mpr
  have hg := (criterion (k := k) (l := i+2) (a := C k (i+2)) (by omega) (by omega)).mp (le_refl _)
  rw [show i+2-1 = i+1 by omega] at hg; simp only [Nat.add_sub_cancel] at *
  have : (i+1)*i ≤ (i+2)*(i+1) := by nlinarith
  exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.div_le_div_right this)) hg
lemma cle (k n : ℕ) : C k (n+1) ≤ k := by
  induction n with
  | zero => simp [C,consecutiveStartCount]
  | succ n ih => exact (monoC k n).trans ih
lemma cut (k i : ℕ) (h : R k ≤ i) : C k (i+1) = 0 := by
  by_contra! hn
  have hi := (criterion (a:=1) (by omega : 0 < i+1) (by decide)).mp (by omega : 1 ≤ C k (i+1))
  have hs := Nat.lt_succ_sqrt (8*k+1)
  have hsq : Nat.sqrt (8*k+1)+1 ≤ 2*i+3 := by unfold R at h; omega
  simp only [one_mul,Nat.add_sub_cancel] at hi
  have he : 2 ∣ (i+1)*i := by rcases Nat.even_or_odd i with ⟨a,ha⟩|⟨a,ha⟩ <;> subst i <;> [use (a+a+1)*a; use (a+1)*(2*a+1)] <;> ring
  have h2 := Nat.div_mul_cancel he; nlinarith [Nat.mul_self_le_mul_self hsq]
lemma H_succ (k n : ℕ) : H k (n+1) = H k n ++ List.replicate (C k (n+1) - C k (n+2)) (if n%2=0 then .U else .D) := by simp [H,List.range_succ]
lemma H_len (k n : ℕ) : (H k n).length = k - C k (n+1) := by
  induction n with
  | zero => simp [H,C,consecutiveStartCount]
  | succ n ih => rw [H_succ,List.length_append,List.length_replicate,ih]; change _ = k - C k (n+2); have := monoC k n; have := cle k n; omega
lemma hl (k : ℕ) : (H k (R k)).length=k := by simp [H_len,cut k _ (le_refl _)]
def T (k n u : ℕ) : ℕ := ∑ i ∈ range n, if i%2 = 0 then (C k (i+1)-u) - (C k (i+2)-u) else 0
lemma half_sum (k n u : ℕ) : E ((H k n).take (k-u)) = T k n u := by
  induction n with
  | zero => simp [E,H,T]
  | succ n ih =>
    rw [H_succ,List.take_append,show T k (n+1) u = T k n u + _ from sum_range_succ _ _,← ih]
    simp only [E,List.filter_append,List.length_append,List.take_replicate,H_len]
    split_ifs <;> simp <;> have := monoC k n <;> have := cle k n <;> omega
lemma east (k u : ℕ) : E ((pathSteps k).take (k-u)) = T k (R k) u := by
  change E (((H k (R k)) ++ _).take _) = _
  rw [List.take_append]; simp [hl,half_sum]
def jump (k l u : ℕ) : ℤ := ((C k l-u : ℕ) : ℤ) - ((C (k-1) l-u : ℕ) : ℤ)
lemma jump_eq (k l u : ℕ) (hk : k>0) (hl : l>0) : jump k l u = if ∃ a : ℕ, u < a ∧ k = a*l+l*(l-1)/2 then (1:ℤ) else 0 := by
  have bounds (z : ℕ) : (C z l+1)*l + l*(l-1)/2 > z := by
    by_contra! h; have := (criterion hl (Nat.succ_pos _)).mpr h; omega
  have le0 : C (k-1) l ≤ C k l := by
    by_cases h : C (k-1) l = 0
    · simp [h]
    exact (criterion hl (by omega)).mpr (le_trans ((criterion hl (by omega : 0 < C (k-1) l)).mp (le_refl _)) (by omega))
  unfold jump; split_ifs with h
  · obtain ⟨a,ha,he⟩ := h
    have hp : 0 < a := by omega
    have ha1 := (criterion hl hp).mpr he.ge
    have ha2 : C k l < a+1 := by by_contra! h; have := (criterion hl (Nat.succ_pos _)).mp h; nlinarith
    have ha3 : C (k-1) l < a := by by_contra! h; have := (criterion hl hp).mp h; omega
    have ha4 := bounds (k-1)
    have hle : a ≤ C (k-1) l+1 := by by_contra! hl'; have := Nat.mul_lt_mul_of_pos_right hl' hl; omega
    omega
  · by_cases h0 : C k l ≤ u
    · omega
    by_cases he : C (k-1) l = C k l
    · rw [he]; simp
    have hpos : 0 < C k l := by omega
    have hle := (criterion hl hpos).mp (le_refl (C k l))
    have hgt : k-1 < C k l*l+l*(l-1)/2 := by by_contra! hh; have := (criterion hl hpos).mpr hh; omega
    exact (h ⟨C k l,by omega,by omega⟩).elim
lemma jo (k d u : ℕ) (hd : Odd d) (hk : k>0) : jump k d u = if d ∣ k ∧ 2*u+d < 2*(k/d) then 1 else 0 := by
  obtain ⟨v,rfl⟩ := hd; rw [jump_eq _ _ _ hk (by omega)]
  have hh : (2*v+1)*(2*v+1-1)/2 = (2*v+1)*v := by rw [show 2*v+1-1=2*v by omega,show (2*v+1)*(2*v) = ((2*v+1)*v)*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]
  rw [hh]; congr 1; apply propext; constructor
  · rintro ⟨a,ha,hea⟩; have h : k=(2*v+1)*(a+v) := by rw [hea]; ring
    simp [h]; omega
  · rintro ⟨⟨e,he⟩,hu⟩; rw [he,Nat.mul_div_cancel_left _ (by omega)] at hu; refine ⟨e-v,by omega,?_⟩
    have : e-v+v=e := by omega
    nlinarith only [congrArg (fun n => (2*v+1)*n) this,he]
lemma je (k d u : ℕ) (hd : d>0) (hk : Odd k) : jump k (2*d) u = if d ∣ k ∧ 2*u+2*d < k/d then 1 else 0 := by
  obtain ⟨x,hx⟩ := hk; rw [jump_eq _ _ _ (by omega) (by omega)]
  have hh : 2*d*(2*d-1)/2 = d*(2*d-1) := by rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [hh]; congr 1; apply propext; constructor
  · rintro ⟨a,ha,hea⟩; have h : k=d*(2*a+(2*d-1)) := by rw [hea]; ring
    simp [h,hd]; omega
  · rintro ⟨⟨e,he⟩,hu⟩; rw [he,Nat.mul_div_cancel_left _ hd] at hu
    have ho : Odd e := (Nat.odd_mul.mp (he ▸ (show Odd k from ⟨x,hx⟩))).2
    obtain ⟨b,rfl⟩ := ho; refine ⟨b+1-d,by omega,?_⟩
    have hh : 2*(b+1-d)+(2*d-1)=2*b+1 := by omega
    nlinarith only [he,congrArg (fun n => d*n) hh]
def cell (k d u : ℕ) : ℤ := (if 2*u+d < 2*(k/d) then 1 else 0) - (if 2*u+2*d < k/d then 1 else 0)
lemma T_pair (k n u : ℕ) : T k (2*n) u = ∑ i ∈ range n, ((C k (2*i+1)-u) - (C k (2*i+2)-u)) := by
  induction n with
  | zero => simp [T]
  | succ n ih => rw [Nat.mul_succ,T,sum_range_succ,sum_range_succ,← T,ih,sum_range_succ]; simp
lemma R_bound (k : ℕ) : R k ≤ 2*k := by
  have hs := Nat.sqrt_le (8*k+1); by_contra! h
  have h' : 4*k+3 ≤ (8*k+1).sqrt := by unfold R at h; omega
  nlinarith [Nat.mul_self_le_mul_self h']
lemma T_extend (k n u : ℕ) (hn : R k ≤ n) : T k n u = T k (R k) u := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [T,sum_range_succ,← T,ih,cut k n hn]; simp
lemma odd_reindex (k u : ℕ) (hk : Odd k) :
    (∑ i ∈ range k, (if (2*i+1) ∣ k ∧ 2*u+(2*i+1)<2*(k/(2*i+1)) then (1:ℤ) else 0)) = ∑ d ∈ k.divisors, if 2*u+d<2*(k/d) then 1 else 0 := by
  have hk0 : 0<k := by obtain ⟨a,ha⟩ := hk; omega
  apply sum_bij_ne_zero (fun i _ _ => 2*i+1)
  · intro i hi h; split_ifs at h with h' <;> simp_all [hk0.ne']
  · intros; omega
  · intro d hd hh; have hdv := (Nat.mem_divisors.mp hd).1
    have ho : Odd d := by obtain ⟨b,hb⟩ := hdv; exact (Nat.odd_mul.mp (hb ▸ hk)).1
    obtain ⟨i,rfl⟩ := ho; have hh' := Nat.le_of_dvd hk0 hdv
    exact ⟨i,by simp; omega,by simpa [hdv] using hh,rfl⟩
  · intro i hi hh; split_ifs at hh with h' <;> simp_all
lemma even_reindex (k u : ℕ) (hk : 0 < k) :
    (∑ i ∈ range k, (if (i+1) ∣ k ∧ 2*u+2*(i+1)<k/(i+1) then (1:ℤ) else 0)) = ∑ d ∈ k.divisors, if 2*u+2*d<k/d then 1 else 0 := by
  apply sum_bij_ne_zero (fun i _ _ => i+1)
  · intro i hi h; split_ifs at h with h' <;> simp_all [hk.ne']
  · intros; omega
  · intro d hd hh; have hdv := (Nat.mem_divisors.mp hd).1
    have hp := Nat.pos_of_dvd_of_pos hdv hk; have hle := Nat.le_of_dvd hk hdv
    cases d with
    | zero => omega
    | succ i => exact ⟨i,by simp; omega,by simpa [hdv] using hh,rfl⟩
  · intro i hi hh; split_ifs at hh with h' <;> simp_all
lemma formula (k u : ℕ) (hk : Odd k) : (E ((pathSteps k).take (k-u)) : ℤ) - (E ((pathSteps (k-1)).take (k-1-u)) : ℤ) = ∑ d ∈ k.divisors, cell k d u := by
  have h0 : 0 < k := by obtain ⟨s,hs⟩ := hk; omega
  have hb := R_bound (k-1); simp only [east]
  rw [← T_extend k (2*k) u (R_bound k),← T_extend (k-1) (2*k) u (by omega),T_pair,T_pair]; push_cast; rw [← sum_sub_distrib]
  trans ∑ i ∈ range k, (jump k (2*i+1) u - jump k (2*(i+1)) u)
  · apply sum_congr rfl; intro i hi; have h1 := monoC k (2*i); have h2 := monoC (k-1) (2*i); simp only [jump,Nat.mul_add,mul_one]; omega
  · simp_rw [fun i => jo k (2*i+1) u ⟨i,rfl⟩ h0, fun i => je k (i+1) u (Nat.succ_pos _) hk,cell]
    rw [sum_sub_distrib,sum_sub_distrib,odd_reindex k u hk,even_reindex k u h0]
lemma central (p q u : ℕ) (hp : Odd p) (hq : Odd q) (hpq : q<p) (hp2 : p<2*q)
    (isol : ∀ d, d ∣ p*q → 2*d < q ∨ d = q ∨ d = p ∨ 2*p < d) (hu : u ≤ p-q/2) :
    ∑ d ∈ (p*q).divisors, cell (p*q) d u = (if u < p-q/2 then 1 else 0) + (if u < q-p/2 then 1 else 0) := by
  have hp0 : 0<p := by omega
  have hq0 : 0<q := by omega
  have hk := Nat.mul_pos hp0 hq0
  have hqm : q ∈ (p*q).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,hk.ne'⟩
  have hpm : p ∈ (p*q).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hk.ne'⟩
  have hr : ({q,p} : Finset ℕ) ⊆ (p*q).divisors := by intro d hd; simp at hd; rcases hd with rfl|rfl <;> assumption
  rw [← sum_subset hr]
  · rw [sum_insert (by simpa using hpq.ne),sum_singleton]; simp only [cell,Nat.mul_div_cancel _ hq0,Nat.mul_div_cancel_left _ hp0]
    obtain ⟨a,ha⟩ := hp; obtain ⟨b,hb⟩ := hq; split_ifs <;> omega
  · intro d hd hn; have hdv := (Nat.mem_divisors.mp hd).1; have hprod := Nat.div_mul_cancel hdv
    have hd0 := Nat.pos_of_dvd_of_pos hdv hk; simp at hn
    rcases isol d hdv with hh|hh|hh|hh
    · have hg : 2*p < p*q/d := by by_contra! hh'; nlinarith only [hprod,Nat.mul_le_mul_right d hh',Nat.mul_lt_mul_of_pos_left hh hp0]
      unfold cell; split_ifs <;> omega
    · exact (hn.1 hh).elim
    · exact (hn.2 hh).elim
    · have hg : 2*(p*q/d) < q := by
        by_contra! hh'; have he : p*q/d>0 := by omega
        nlinarith only [hprod,Nat.mul_le_mul_left p hh',Nat.mul_lt_mul_of_pos_right hh he]
      unfold cell; split_ifs <;> omega
def flip : DyckStep → DyckStep | .U => .D | .D => .U
lemma fliplen (l : List DyckStep) : E (l.map flip) + E l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [E,flip] at * <;> omega
lemma reflect1 (l : List DyckStep) (u : ℕ) (hu : u ≤ l.length) : E ((l++l.reverse.map flip).take (l.length+u)) = E (l.take (l.length-u)) + u := by
  rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,← List.map_take,List.take_reverse]
  have f := fliplen ((l.drop (l.length-u)).reverse); have g := congrArg E (List.take_append_drop (l.length-u) l)
  simp only [E,List.filter_append,List.length_append,List.filter_reverse,List.length_reverse,List.length_drop] at *; omega
def wh (k u : ℕ) := E ((pathSteps k).take (k-u)) - E ((pathSteps (k-1)).take (k-1-u))
lemma diag (k : ℕ) (hk : 0<k) : let a := (List.range (k-1)).map (fun i => wh k (i+1)); diagramWidths k = a.reverse ++ wh k 0 :: a := by
  let e := fun k j => E ((pathSteps k).take j)
  have ref (k u : ℕ) (hu : u ≤ k) : e k (k+u) = e k (k-u)+u := by
    let l := H k (R k); have hl' : l.length=k := hl k
    have hf := reflect1 l u (by omega); rw [hl'] at hf
    change E ((l ++ l.reverse.map flip).take _) = E ((l ++ l.reverse.map flip).take _) + _
    rw [hf,List.take_append]; simp [hl']
  dsimp only; apply List.ext_getElem
  · simp [diagramWidths]; omega
  · intro i hi hi'; simp only [diagramWidths,List.getElem_map,List.getElem_range]; change e k (i+1) - e (k-1) i = _
    rw [List.getElem_append]; split_ifs with h
    · simp only [List.length_reverse,List.length_map,List.length_range] at h
      simp only [List.getElem_reverse,List.getElem_map,List.getElem_range,List.length_map,List.length_range,wh]; congr 2 <;> omega
    · simp only [List.length_reverse,List.length_map,List.length_range] at h
      by_cases hi0 : i=k-1
      · subst i; simp [wh,e,Nat.sub_add_cancel (by omega : 1≤k)]
      · have he : i - (((List.range (k-1)).map (fun i => wh k (i+1))).reverse.length) = (i-k)+1 := by simp; omega
        simp only [he,List.getElem_cons_succ,List.getElem_map,List.getElem_range]
        let u := i-k+1; have hu : u ≤ k-1 := by simp [diagramWidths] at hi; dsimp [u]; omega
        have h1 : i+1 = k+u := by dsimp [u]; omega
        have h2 : i = (k-1)+u := by dsimp [u]; omega
        change _ = wh k u
        rw [h1,ref _ _ (by omega),show e (k-1) i = e (k-1) ((k-1)+u) by rw [← h2],ref _ _ hu]; simp [wh,e]; omega
end W

namespace Mid
open OMA.S_oeis_a295423
def sizes (l : List ℕ) := ((l.splitOn 0).filter (fun run => !run.isEmpty)).map List.sum
lemma cut (l r : List ℕ) : sizes (l ++ 0 :: r) = sizes l ++ sizes r := by simp [sizes,List.splitOn_append_cons_self,List.filter_append]
lemma one (l : List ℕ) (h : 0 ∉ l) (hn : l ≠ []) : sizes l = [l.sum] := by simp [sizes,List.splitOn_eq_singleton h,hn]
lemma revlen (l : List ℕ) : (sizes l.reverse).length = (sizes l).length := by
  by_cases h : 0 ∈ l
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem h
    have hr : (a ++ 0 :: b).reverse = b.reverse ++ 0 :: a.reverse := by simp
    rw [hr,cut,cut,List.length_append,List.length_append,revlen b,revlen a]; omega
  · by_cases hn : l = []
    · simp [hn]
    · rw [one l h hn,one l.reverse (by simpa using h) (by simpa using hn)]; simp
termination_by l.length
lemma endgame (f b : List ℕ) (c : ℕ) (hc : c>0) (hb : 0 ∉ b) :
    let l := f.reverse ++ 0 :: ((b.reverse ++ c :: b) ++ 0 :: f)
    Odd (sizes l).length ∧ (sizes l)[(sizes l).length / 2]? = some (2*b.sum+c) := by
  dsimp only; rw [cut,cut,one (b.reverse ++ c :: b) (by simp [hb,hc.ne]) (by simp)]
  have hl := revlen f
  simp only [List.singleton_append,List.length_append,List.length_cons,List.sum_append,List.sum_reverse,List.sum_cons]
  constructor
  · exact ⟨(sizes f).length,by omega⟩
  · have h : ((sizes f.reverse).length+((sizes f).length+1))/2 = (sizes f.reverse).length := by omega
    rw [h,List.getElem?_append_right (le_refl _)]; simp; omega
lemma shape {k L S : ℕ} (w : ℕ → ℕ) (hs : 0<S) (hl : S≤L) (hk : L<k)
    (h : ∀ u ≤ L, w u = (if u<L then 1 else 0) + (if u<S then 1 else 0)) :
    let a := (List.range (k-1)).map (fun i => w (i+1))
    ∃ f b, a = b ++ 0 :: f ∧ 0 ∉ b ∧ b.sum = L-1+(S-1) ∧ w 0 = 2 := by
  let b := List.replicate (S-1) 2 ++ List.replicate (L-S) 1
  let a := (List.range (k-1)).map (fun i => w (i+1))
  have bl : b.length = L-1 := by simp [b]; omega
  have al : a.length = k-1 := by simp [a]
  have pfx : a.take (L-1) = b := by
    apply List.ext_getElem
    · simp [bl,al]; omega
    · intro i hi hi'; rw [bl] at hi'; simp only [List.getElem_take,a,List.getElem_map,List.getElem_range]; rw [h _ (by omega)]
      by_cases hlt : i < S-1
      · simp [b,hlt,show i+1 < L by omega,show i+1 < S by omega]
      · simp [b,List.getElem_append,hlt,show i+1 < L by omega,show ¬ i+1 < S by omega]
  refine ⟨a.drop L,b,?_,?_,?_,?_⟩
  · have hi : L-1<a.length := by omega
    have ha := List.take_concat_get hi
    have hz : a[L-1] = 0 := by simp [a,h,show L-1+1=L by omega,show ¬ L<S by omega]
    have had := List.take_append_drop L a; rw [← show L-1+1=L by omega,← ha] at had
    simpa [pfx,hz,show L-1+1=L by omega] using had.symm
  · simp [b]
  · simp [b]; omega
  · simp [h,hs,show 0<L by omega]
def Occurs (m : ℕ) := ∃ k : ℕ, 0<k ∧ Odd (partSizes k).length ∧ (partSizes k)[(partSizes k).length / 2]? = some m
lemma pair (p q : ℕ) (hp : Odd p) (hq : Odd q) (hpq : q<p) (hp2 : p<2*q)
    (isol : ∀ d, d ∣ p*q → 2*d < q ∨ d = q ∨ d = p ∨ 2*p < d) : Occurs (p+q) := by
  let k := p*q
  have hq1 : 1<q := by omega
  have hk : 0<k := Nat.mul_pos (by omega) (by omega)
  have hm : p < k := by simpa [k] using (Nat.mul_lt_mul_of_pos_left hq1 (by omega : 0<p))
  have h := shape (k:=k) (L:=p-q/2) (S:=q-p/2) (W.wh k) (by omega) (by omega) (by omega) (by
    intro u hu
    have hw := W.formula k u (Nat.odd_mul.mpr ⟨hp,hq⟩)
    rw [W.central p q u hp hq hpq hp2 isol hu] at hw
    unfold W.wh; split_ifs at * <;> omega)
  obtain ⟨f,b,ha,hb,hbs,hc⟩ := h
  have hd := W.diag k hk; dsimp only at hd; rw [ha,hc] at hd
  have e := endgame f b 2 (by decide) hb
  have ha' : 2*b.sum+2=p+q := by obtain ⟨i,hi⟩ := hp; obtain ⟨j,hj⟩ := hq; omega
  refine ⟨k,hk,?_⟩; change Odd (sizes (diagramWidths k)).length ∧ _
  have heq : partSizes k = sizes (diagramWidths k) := rfl
  rw [heq,hd,← ha']; simpa [List.append_assoc] using e
set_option maxRecDepth 10000 in
lemma small (m : ℕ) (hm : m ∈ ([8,12,16] : List ℕ)) : Occurs m := by
  simp at hm; rcases hm with rfl | rfl | rfl
  · exact ⟨15,by decide,⟨1,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨6,by decide,⟨0,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨63,by decide,⟨2,by decide +kernel⟩,by decide +kernel⟩
lemma isolated {p q d : ℕ} (hp : p.Prime) (hq : Odd q) (hd : d ∣ p*q) : 2*d < q ∨ d = q ∨ d = p ∨ 2*p < d := by
  obtain ⟨e,he⟩ := hd; have pp : p ∣ d * e := ⟨q,he.symm⟩
  rcases hp.dvd_mul.mp pp with ⟨t,ht⟩ | ⟨t,ht⟩
  · subst d; have hte : q=t*e := by nlinarith [hp.pos]
    obtain ⟨s,hs⟩ := (Nat.odd_mul.mp (hte ▸ hq)).1
    by_cases h : t=1
    · simp [h]
    · right; right; right; simpa [mul_comm] using Nat.mul_lt_mul_of_pos_left (by omega : 2<t) hp.pos
  · subst e; have hdt : q=d*t := by nlinarith [hp.pos]
    obtain ⟨s,hs⟩ := (Nat.odd_mul.mp (hdt ▸ hq)).2
    by_cases h : t=1
    · right; left; simpa [h] using hdt.symm
    · left; have hdpos : 0<d := by by_contra! h; interval_cases d; simp_all
      nlinarith [Nat.mul_lt_mul_of_pos_right (by omega : 2<t) hdpos]
end Mid

theorem OMA.solution : type_of% @OMA.S_oeis_a295423.main := by
  intro m hm he hx; obtain ⟨n,rfl⟩ := he
  by_cases h : 9≤n
  · obtain ⟨p,hp,hl,hu⟩ := PG.supply n h
    let q := n+n-p
    have hpo : Odd p := hp.odd_of_ne_two (by omega)
    have hqo : Odd q := by rw [Nat.odd_iff] at hpo ⊢; dsimp [q]; omega
    have hsum : n+n=p+q := by dsimp [q]; omega
    rw [hsum]; exact Mid.pair p q hpo hqo (by dsimp [q]; omega) (by dsimp [q]; omega) (fun _ hd => Mid.isolated hp hqo hd)
  · apply Mid.small; simp at hx ⊢; omega