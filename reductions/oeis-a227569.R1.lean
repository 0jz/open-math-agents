import OMAStatements.S_oeis_a227569
import Mathlib

/-! Finite exclusion tests for complementary Engel expansions, OEIS A227569.
Contribution by @minimumnz. -/

namespace OMA.R_oeis_a227569_R1
open OMA.S_oeis_a227569
open Finset

/-- Once the next denominator is greater than N, each added factor is at least N+1.
The remaining terms are bounded by a geometric series. -/
lemma tail_interval (a : ℕ → ℕ) (inc : StrictMono a) (pos : ∀ i, 0 < a i)
    (r N : ℕ) (hN : 0 < N) (cut : N < a r) :
    let t := fun k => 1 / ∏ i ∈ range (k+1), (a i : ℝ)
    let P := ∏ i ∈ range r, (a i : ℝ)
    (∑ k ∈ range r, t k) < F a ∧ F a ≤ (∑ k ∈ range r, t k) + 1/(P*N) := by
  intro t P
  have posP : 0 < P := prod_pos (fun i _ => by exact_mod_cast pos i)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let q := ((N:ℝ)+1)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  have q1 : q < 1 := by dsimp [q]; exact (inv_lt_one₀ (by positivity)).2 (by linarith)
  have pt (i : ℕ) : 0 < t i := by
    dsimp [t]
    exact one_div_pos.mpr (prod_pos fun j _ => by exact_mod_cast pos j)
  have maj (i : ℕ) : t (i+r) ≤ (q/P)*q^i := by
    have hprod : ((N:ℝ)+1)^(i+1) ≤ ∏ j ∈ range (i+1), (a (r+j) : ℝ) := by
      calc
        _ = ∏ _j ∈ range (i+1), ((N:ℝ)+1) := by simp
        _ ≤ _ := prod_le_prod (fun _ _ => by positivity) (fun j _ => by
          exact_mod_cast le_trans cut (inc.monotone (Nat.le_add_right r j)))
    dsimp [t]
    rw [show i+r+1 = r+(i+1) by omega,prod_range_add]
    change 1/(P * _) ≤ _
    calc
      _ ≤ 1/(P*((N:ℝ)+1)^(i+1)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hprod posP.le)
      _ = _ := by dsimp [q]; rw [pow_succ]; simp [div_eq_mul_inv, mul_comm,mul_left_comm,mul_assoc]
  have geom := summable_geometric_of_lt_one hq.le q1
  have bound := geom.mul_left (q/P)
  have summ := bound.of_nonneg_of_le (fun i => (pt (i+r)).le) maj
  have all := (summable_nat_add_iff (f:=t) r).mp summ
  have split := all.sum_add_tsum_nat_add r
  change _ = F a at split
  have upper := summ.tsum_le_tsum maj bound
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq.le q1] at upper
  have eq : (q/P)*(1-q)⁻¹ = 1/(P*N) := by
    dsimp [q]
    have nz : (N:ℝ)+1 ≠ 0 := by positivity
    have diff : 1-((N:ℝ)+1)⁻¹ ≠ 0 := by change 1-q ≠ 0;linarith
    field_simp [ne_of_gt hn,ne_of_gt posP,nz,diff]
    ring
  rw [eq] at upper
  have lower := summ.tsum_pos (fun i => (pt (i+r)).le) 0 (pt (0+r))
  exact ⟨by linarith,by linarith⟩

/-- Integer numerator and denominator after appending the digits of an Engel prefix. -/
lemma word_sum (W : List ℕ → ℕ × ℕ) (empty : W [] = (0,1))
    (append : ∀ l d, W (l++[d]) = ((W l).1*d+1,(W l).2*d))
    (a : ℕ → ℕ) (pos : ∀ i, 0 < a i) (r : ℕ) :
    let w := W ((List.range r).map a)
    (w.2 : ℝ) = ∏ i ∈ range r, (a i : ℝ) ∧
    (w.1 : ℝ) = (w.2 : ℝ) * ∑ k ∈ range r, (1 / ∏ i ∈ range (k+1), (a i : ℝ)) := by
  induction r with
  | zero => simp [empty]
  | succ r ih =>
    dsimp only at ih ⊢
    rw [List.range_succ,List.map_append,List.map_singleton,append,prod_range_succ,sum_range_succ]
    push_cast
    obtain ⟨den,num⟩ := ih
    constructor
    · rw [den]
    · rw [num,prod_range_succ,←den]
      have dpos : 0 < ((W ((List.range r).map a)).2 : ℝ) := by
        rw [den]; exact prod_pos (fun i _ => by exact_mod_cast pos i)
      have apos : 0 < (a r : ℝ) := by exact_mod_cast pos r
      field_simp

lemma prefix_data (W : List ℕ → ℕ × ℕ) (empty : W [] = (0,1))
    (append : ∀ l d, W (l++[d]) = ((W l).1*d+1,(W l).2*d))
    (a : ℕ → ℕ) (inc : StrictMono a) (pos : ∀ i, 0 < a i)
    (N : ℕ) (hn : 0 < N) :
    ∃ l : List ℕ, l.Pairwise (· < ·) ∧
      (∀ x, x ∈ l ↔ x ∈ Set.range a ∧ x ≤ N) ∧
      0 < (W l).2 ∧ ((W l).1 : ℝ) < (W l).2 * F a ∧
      (N:ℝ) * (W l).2 * F a ≤ N * (W l).1 + 1 := by
  classical
  have ex : ∃ r, N < a r := ⟨N+1,lt_of_lt_of_le (Nat.lt_succ_self N) (inc.id_le (N+1))⟩
  let r := Nat.find ex
  let l := (List.range r).map a
  have cut : N < a r := Nat.find_spec ex
  refine ⟨l,List.pairwise_map.mpr ((List.pairwise_lt_range (n:=r)).imp (fun h => inc h)),?_,?_⟩
  · intro x
    change x ∈ (List.range r).map a ↔ _
    simp only [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,Nat.le_of_not_gt (Nat.find_min ex hi)⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      refine ⟨i,?_,rfl⟩
      by_contra! late
      exact (not_lt_of_ge hi) (cut.trans_le (inc.monotone late))
  · have ws := word_sum W empty append a pos r
    change ((W l).2 : ℝ) = _ ∧ ((W l).1 : ℝ) = _ at ws
    obtain ⟨prod,sm⟩ := ws
    have den : 0 < ((W l).2 : ℝ) := by
      rw [prod]; exact prod_pos fun i _ => by exact_mod_cast pos i
    have nr : 0 < (N:ℝ) := by exact_mod_cast hn
    obtain ⟨lower,upper⟩ := tail_interval a inc pos r N hn cut
    rw [←prod] at upper
    have mul := mul_le_mul_of_nonneg_left upper (mul_pos den nr).le
    have cancel : ((W l).2 : ℝ)*N * (1/((W l).2 * (N:ℝ))) = 1 := by
      field_simp
    exact ⟨by exact_mod_cast den,by nlinarith [mul_lt_mul_of_pos_left lower den],
      by rw [mul_add,cancel] at mul; nlinarith [congrArg (fun x : ℝ => (N:ℝ)*x) sm]⟩

/-- Either half of a hypothetical complementary pair determines which finite
test applies, according as 2 and 3 belong to the same part or different parts. -/
lemma exclude (side : Prop) (W : List ℕ → ℕ × ℕ) (empty : W [] = (0,1))
    (append : ∀ l d, W (l++[d]) = ((W l).1*d+1,(W l).2*d))
    (test : ∃ N ≥ 3, ∀ l m : List ℕ, l.Pairwise (· < ·) → m.Pairwise (· < ·) →
      (∀ x, x ∈ l → x ∉ m) → (∀ x, (x ∈ l ∨ x ∈ m) ↔ 0 < x ∧ x ≤ N) →
      ((2 ∈ l ↔ 3 ∈ l) ↔ side) →
      let A := W l
      let B := W m
      let s := A.1*B.2+B.1*A.2
      2*A.2*B.2 ≤ s ∨ N*s+A.2+B.2 < N*(2*A.2*B.2))
    (a b : ℕ → ℕ) (ha : StrictMono a) (hb : StrictMono b)
    (dis : Disjoint (Set.range a) (Set.range b))
    (cov : Set.range a ∪ Set.range b = {m : ℕ | 0 < m})
    (caseH : (2 ∈ Set.range a ↔ 3 ∈ Set.range a) ↔ side) :
    F a + F b ≠ 2 := by
  intro eq
  obtain ⟨N,hn,h⟩ := test
  have mem (x : ℕ) : (x ∈ Set.range a ∨ x ∈ Set.range b) ↔ 0<x := by
    change x ∈ Set.range a ∪ Set.range b ↔ _
    rw [cov]; rfl
  obtain ⟨l,hl,ml,pl,la,ua⟩ := prefix_data W empty append a ha
    (fun i => (mem _).mp (Or.inl ⟨i,rfl⟩)) N (by omega)
  obtain ⟨m,hm,mm,pm,lb,ub⟩ := prefix_data W empty append b hb
    (fun i => (mem _).mp (Or.inr ⟨i,rfl⟩)) N (by omega)
  have bounds := h l m hl hm
    (fun x xl xm => Set.disjoint_left.mp dis ((ml x).mp xl).1 ((mm x).mp xm).1)
    (fun x => by rw [ml,mm,←mem];tauto)
    (by rw [ml,ml];simpa only [show 2 ≤ N by omega,show 3 ≤ N by omega,and_true] using caseH)
  dsimp only at bounds
  have dp : 0 < ((W l).2 : ℝ) := by exact_mod_cast pl
  have dq : 0 < ((W m).2 : ℝ) := by exact_mod_cast pm
  have eqlo := congrArg (fun x : ℝ => (W l).2 * (W m).2 * x) eq
  have eqhi := congrArg (fun x : ℝ => (N:ℝ) * (W l).2 * (W m).2 * x) eq
  rcases bounds with tooHigh|tooLow
  · have highCast : (2:ℝ)*(W l).2*(W m).2 ≤ (W l).1*(W m).2+(W m).1*(W l).2 := by exact_mod_cast tooHigh
    nlinarith only [highCast,eqlo,mul_lt_mul_of_pos_right la dq,mul_lt_mul_of_pos_right lb dp]
  · have lowCast : (N:ℝ)*((W l).1*(W m).2+(W m).1*(W l).2)+(W l).2+(W m).2 <
        N*(2*(W l).2*(W m).2) := by exact_mod_cast tooLow
    nlinarith only [lowCast,eqhi,mul_le_mul_of_nonneg_right ua dq.le,mul_le_mul_of_nonneg_right ub dp.le]

/-- A finite exclusion certificate when 2 and 3 belong to the same part. -/
def H1 : Prop :=
  let W := fun (l : List ℕ) => l.foldl
    (fun (z : ℕ × ℕ) d => (z.1*d+1,z.2*d)) (0,1)
  ∃ N ≥ 3, ∀ l m : List ℕ, l.Pairwise (· < ·) → m.Pairwise (· < ·) →
    (∀ x, x ∈ l → x ∉ m) → (∀ x, (x ∈ l ∨ x ∈ m) ↔ 0 < x ∧ x ≤ N) →
    (2 ∈ l ↔ 3 ∈ l) →
    let A := W l
    let B := W m
    let s := A.1*B.2+B.1*A.2
    2*A.2*B.2 ≤ s ∨ N*s+A.2+B.2 < N*(2*A.2*B.2)

/-- A finite exclusion certificate when 2 and 3 belong to different parts. -/
def H2 : Prop :=
  let W := fun (l : List ℕ) => l.foldl
    (fun (z : ℕ × ℕ) d => (z.1*d+1,z.2*d)) (0,1)
  ∃ N ≥ 3, ∀ l m : List ℕ, l.Pairwise (· < ·) → m.Pairwise (· < ·) →
    (∀ x, x ∈ l → x ∉ m) → (∀ x, (x ∈ l ∨ x ∈ m) ↔ 0 < x ∧ x ≤ N) →
    ¬ (2 ∈ l ↔ 3 ∈ l) →
    let A := W l
    let B := W m
    let s := A.1*B.2+B.1*A.2
    2*A.2*B.2 ≤ s ∨ N*s+A.2+B.2 < N*(2*A.2*B.2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227569.main := by
  intro same different
  rintro ⟨a,b,ha,hb,dis,cov,eq⟩
  let W := fun (l : List ℕ) => l.foldl (fun (z : ℕ × ℕ) d => (z.1*d+1,z.2*d)) (0,1)
  have append (l : List ℕ) (d : ℕ) : W (l++[d]) = ((W l).1*d+1,(W l).2*d) := by
    simp [W,List.foldl_append]
  by_cases h : 2 ∈ Set.range a ↔ 3 ∈ Set.range a
  · apply exclude True W rfl append _ a b ha hb dis cov (by simp only [iff_true];exact h) eq
    simpa only [H1,W,iff_true] using same
  · apply exclude False W rfl append _ a b ha hb dis cov (by simp only [iff_false];exact h) eq
    simpa only [H2,W,iff_false] using different

/-- An infinite surviving branch cannot eventually put every digit in one part.
In that situation u (the fixed other product) stays constant, v is multiplied
by n+1, and the positive integer residual e is multiplied by n+1 and reduced
by u. Eventually e outgrows the permitted interval. -/
lemma no_constant_tail (B u : ℕ) (v e : ℕ → ℕ)
    (positive : ∀ n ≥ B, 0 < e n)
    (upper : ∀ n ≥ B, n*e n ≤ u+v n)
    (weight : ∀ n ≥ B, v (n+1) = (n+1)*v n)
    (residual : ∀ n ≥ B, e (n+1)+u = (n+1)*e n) : False := by
  let k := B+2*u+2
  have bk : B ≤ k := by dsimp [k];omega
  have first : u+1 ≤ e (k+1) := by
    have h := residual k bk
    have lo := Nat.mul_le_mul_left (k+1) (positive k bk)
    dsimp [k] at *
    omega
  let t := k+1
  have inv (n : ℕ) (h : t ≤ n) : v n + v t*u ≤ v t*e n := by
    induction n, h using Nat.le_induction with
    | base =>
      have h := Nat.mul_le_mul_left (v t) first
      change v t + v t*u ≤ v t*e (k+1)
      nlinarith only [h]
    | succ n hn ih =>
      have b : B ≤ n := by dsimp [t] at hn;omega
      have h := Nat.mul_le_mul_left (n+1) ih
      have j := congrArg (fun x => v t*x) (residual n b)
      have two := Nat.mul_le_mul_right (v t*u) (show 2 ≤ n+1 by dsimp [t,k] at hn;omega)
      rw [weight n b]
      nlinarith only [h,j,two]
  let z := t+v t+u+2
  have tz : t ≤ z := by dsimp [z];omega
  have bz : B ≤ z := by dsimp [t] at tz;omega
  have lim := upper z bz
  have i := inv z tz
  have gap := Nat.mul_le_mul_right (e z) (show v t+u+1 ≤ z by dsimp [z];omega)
  have tail := Nat.mul_le_mul_left (u+1) (positive z bz)
  nlinarith only [lim,i,gap,tail,Nat.zero_le (v t*u)]

/-- Appending one digit changes the scaled deficit by a single multiplication
and subtraction. Interchanging the two parts gives the other transition. -/
lemma deficit_step (p q u v k : ℤ) :
    2*(k*p)*q - ((k*u+1)*q+v*(k*p)) = k*(2*p*q-(u*q+v*p))-q := by ring

/-- A child which survives the upper and lower tests has a surviving parent. -/
lemma parent_survives {e e' u v n : ℕ} (pos : 0 < e')
    (step : e'+u=(n+1)*e) (upper : (n+1)*e' ≤ u+(n+1)*v) :
    0 < e ∧ n*e ≤ u+v := by
  constructor
  · by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at step
    omega
  · by_contra! miss
    have scaled := Nat.mul_le_mul_left (n+1) (show u+v+1 ≤ n*e from miss)
    have link := congrArg (fun x => (n+1)*x) step
    nlinarith only [scaled,link,upper,step,Nat.zero_le (n*e'),Nat.zero_le e']

/-- There are 24 surviving labeled partitions through level 64. The two
labels are distinguished and the placement of 1 is counted. The filter
computes the two integer inequalities of the finite tests above. -/
theorem count_at_64 :
    let kids := fun (n : ℕ) (s : ℕ × ℕ × ℕ) =>
      let (u,v,e) := s
      [(u,n*v,n*e-u),(n*u,v,n*e-v)].filter
        (fun (x,y,r) => decide (0 < r ∧ n*r ≤ x+y))
    let states := (List.range' 1 64).foldl
      (fun l n => l.flatMap (kids n)) [(1,1,2)]
    states.length = 24 := by decide

end OMA.R_oeis_a227569_R1
