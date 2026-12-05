import OMAStatements.S_mo_509359
open MeasureTheory Set OMA.S_mo_509359
namespace P
abbrev Lip (f : ℝ → ℝ) := ∃ K, LipschitzWith K f
lemma aff (a b : ℝ) : Lip (fun x => a*x+b) := by
  refine ⟨‖a‖₊, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simp [Real.dist_eq, ← mul_sub, Real.norm_eq_abs]
lemma comp {f g : ℝ → ℝ} (h : Lip f) (k : Lip g) : Lip (fun x => f (g x)) := by
  obtain ⟨_,h⟩ := h; obtain ⟨_,k⟩ := k; exact ⟨_,h.comp k⟩
lemma ladd {f g : ℝ → ℝ} (h : Lip f) (k : Lip g) : Lip (fun x => f x + g x) := by
  obtain ⟨_,h⟩ := h; obtain ⟨_,k⟩ := k; exact ⟨_,h.add k⟩
lemma lmul (a : ℝ) {f : ℝ → ℝ} (h : Lip f) : Lip (fun x => a*f x) := by
  simpa using comp (aff a 0) h
noncomputable def w (n : ℕ) : ℝ := (1/2:ℝ)^n * (1/2)
noncomputable def u : ℕ → ℝ → ℝ
  | 0, x => min (1/2) (max 0 (16*x-3/2))
  | n+1, x => (1/4)*(u n (16*x) + u n (16*x-1))
lemma ulip (n : ℕ) : Lip (u n) := by
  induction n with
  | zero =>
    obtain ⟨K,h⟩ := aff 16 (-(3/2))
    have constL (c : ℝ) : Lip (fun _ : ℝ => c) := by simpa using aff 0 c
    obtain ⟨_,h0⟩ := constL 0; obtain ⟨_,h1⟩ := constL (1/2)
    exact ⟨_, h1.min (h0.max h)⟩
  | succ n ih =>
    apply lmul; apply ladd
    · simpa using comp ih (aff 16 0)
    · exact comp ih (aff 16 (-1))
lemma umono (n : ℕ) : Monotone (u n) := by
  induction n with
  | zero => intro x y h; exact min_le_min le_rfl (max_le_max le_rfl (by linarith))
  | succ n ih => intro x y h; apply mul_le_mul_of_nonneg_left _ (by norm_num); apply add_le_add <;> apply ih <;> linarith
lemma uends (n : ℕ) : (∀ x ≤ 0, u n x = 0) ∧ (∀ x ≥ 1/8, u n x = w n) := by
  induction n with
  | zero =>
    constructor <;> intro x h
    · simp [u,max_eq_left (show 16*x-3/2 ≤ 0 by linarith)]
    · rw [u, max_eq_right (by linarith), min_eq_left (by linarith)]; norm_num [w]
  | succ n ih =>
    constructor <;> intro x h
    · simp [u, ih.1 _ (show 16*x ≤ 0 by linarith), ih.1 _ (show 16*x-1 ≤ 0 by linarith)]
    · rw [u, ih.2 _ (by linarith), ih.2 _ (by linarith)]; unfold w; rw [pow_succ]; ring
lemma urange (n : ℕ) (x : ℝ) : 0 ≤ u n x ∧ u n x ≤ w n := by
  have h := umono n (min_le_left x 0); have k := umono n (le_max_left x (1/8))
  rw [(uends n).1 _ (min_le_right _ _)] at h; rw [(uends n).2 _ (le_max_right _ _)] at k
  exact ⟨h,k⟩
lemma wsum : HasSum w 1 := by
  have h : HasSum w ((1-(1/2:ℝ))⁻¹ * (1/2)) := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right (1/2)
  norm_num at h; exact h
lemma usum (x : ℝ) : Summable (fun n => u n x) := Summable.of_nonneg_of_le (fun n => (urange n x).1) (fun n => (urange n x).2) wsum.summable
noncomputable def A (x : ℝ) := ∑' n, u n x
lemma Aleft {x : ℝ} (h : x ≤ 0) : A x = 0 := by simp [A,fun n => (uends n).1 x h]
lemma Aright {x : ℝ} (h : 1/8 ≤ x) : A x = 1 := by simpa [A,fun n => (uends n).2 x h] using wsum.tsum_eq
lemma Amono : Monotone A := fun x y h => (usum x).tsum_le_tsum (fun n => umono n h) (usum y)
lemma Arec {j : ℕ} (hj : j ≤ 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/3)) : A ((j+x)/16) = (j + A x)/4 := by
  have hstep (t : ℝ) : A t = u 0 t + (1/4)*(A (16*t) + A (16*t-1)) := by
    conv_lhs => rw [A, (usum t).tsum_eq_zero_add]
    simp only [u, tsum_mul_left, (usum _).tsum_add (usum _), A]
  rw [hstep]; rcases hx with ⟨hx,hy⟩
  have he (a : ℝ) : 16*((a+x)/16) = a+x := by ring
  simp only [he,u]
  interval_cases j <;> norm_num only [Nat.cast_zero,Nat.cast_one,zero_add]
  · rw [max_eq_left (by linarith),min_eq_right (by norm_num), Aleft (x := x-1) (by linarith)]; ring
  · rw [max_eq_left (by linarith),min_eq_right (by norm_num), Aright (x := 1+x) (by linarith), show 1+x-1=x by ring]; ring
lemma prim : ∃ g : ℝ → ℝ, IntegrableOn g (Ioo 0 1) ∧ (∀ x, 0 ≤ g x) ∧ ∀ a b : ℝ, a ≤ b → (∫ t in a..b, g t) = (A b-2*A ((1-b)/4))-(A a-2*A ((1-a)/4)) := by
  let F (n : ℕ) (x : ℝ) := u n x - 2*u n ((1-x)/4)
  have monoF (n : ℕ) : Monotone (F n) := by
    intro x y h; dsimp [F]; have := umono n h; have := umono n (show (1-y)/4 ≤ (1-x)/4 by linarith); linarith
  have acF (n : ℕ) (a b : ℝ) : AbsolutelyContinuousOnInterval (F n) a b := by
    obtain ⟨K,hk⟩ := ulip n
    have hk1 : LipschitzWith 1 (fun x : ℝ => (1-x)/4) := by
      apply LipschitzWith.of_dist_le_mul; intro x y
      simp only [Real.dist_eq, NNReal.coe_one, one_mul,←sub_div, abs_div]; norm_num; rw [abs_sub_comm y x]; linarith [abs_nonneg (x-y)]
    have hk2 : LipschitzWith 2 (fun x : ℝ => 2*x) := by
      apply LipschitzWith.of_dist_le_mul; simp [Real.dist_eq,←mul_sub]
    exact (hk.sub (hk2.comp (hk.comp hk1))).lipschitzOnWith.absolutelyContinuousOnInterval
  let g (x : ℝ) := ∑' n, deriv (F n) x
  have hp (x : ℝ) : 0 ≤ g x := tsum_nonneg fun n => (monoF n).deriv_nonneg
  have hi (a b : ℝ) (hab : a ≤ b) : (∫ t in a..b, g t) = (A b-2*A ((1-b)/4))-(A a-2*A ((1-a)/4)) := by
    have ev (n : ℕ) : (∫ t in Ioc a b, deriv (F n) t) = F n b - F n a := by rw [←intervalIntegral.integral_of_le hab]; exact (acF n a b).integral_deriv_eq_sub
    have inn (n : ℕ) : Integrable (deriv (F n)) (volume.restrict (Ioc a b)) := ((acF n a b).intervalIntegrable_deriv).1
    have sn : Summable (fun n => ∫ t in Ioc a b, ‖deriv (F n) t‖) := by
      simp only [Real.norm_eq_abs, abs_of_nonneg (Monotone.deriv_nonneg (monoF _) : 0 ≤ deriv (F _) _),ev]
      apply Summable.of_nonneg_of_le (fun n => sub_nonneg.mpr (monoF n hab)) (f := fun n => (3:ℝ)*w n) _ (wsum.summable.mul_left 3)
      intro n; dsimp [F]; linarith [(urange n a).1,(urange n b).2,(urange n ((1-a)/4)).2,(urange n ((1-b)/4)).1]
    have sf (x : ℝ) : Summable (fun n => F n x) := (usum x).sub ((usum _).mul_left 2)
    have ef (x : ℝ) : ∑' n, F n x = A x-2*A ((1-x)/4) := ((usum _).hasSum.sub ((usum _).hasSum.mul_left 2)).tsum_eq
    rw [intervalIntegral.integral_of_le hab, show (∫ t in Ioc a b, g t) = _ from (integral_tsum_of_summable_integral_norm inn sn).symm, ← ef, ← ef]
    simp only [ev, (sf b).tsum_sub (sf a)]
  refine ⟨g, ?_, hp, hi⟩
  have h := hi 0 1 zero_le_one
  rw [intervalIntegral.integral_of_le zero_le_one, sub_self, zero_div, sub_zero, Aleft (le_refl 0),Aright (x:=1) (by norm_num),Aright (x:=1/4) (by norm_num)] at h
  have : IntegrableOn g (Ioc 0 1) := by by_contra hn; rw [integral_undef hn] at h; norm_num at h
  exact this.mono_set Ioo_subset_Ioc_self

def z (k : ℕ) := 4*(k/2)+k%2
def c (k : ℕ) : ℕ := if k=0 then 0 else 16*c (k/4) + z (k%4)
termination_by k
decreasing_by omega
lemma cz : c 0 = 0 := by rw [c]; simp
lemma ce (k : ℕ) : c k = 16*c (k/4) + z (k%4) := by by_cases h : k=0 <;> simp [h,cz,z,c.eq_def k]
lemma cs (k : ℕ) : c k < c (k+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [ce k, ce (k+1)]; unfold z
    by_cases hh : k%4 = 3
    · have h1 := ih (k/4) (show k/4 < k by omega)
      rw [show (k+1)/4=k/4+1 by omega]; omega
    · rw [show (k+1)/4=k/4 by omega]; omega
lemma cm : StrictMono c := strictMono_nat_of_lt_succ cs
lemma cadd (a b : ℕ) : c a + c b ≤ c (a+b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases h0 : a=0
    · simp [h0,cz]
    have ha := ih (a/4) (by omega) (b/4)
    rw [ce a,ce b,ce (a+b)]; unfold z
    rcases le_or_gt 4 (a%4+b%4) with h | h
    · rw [show (a+b)/4=(a/4+b/4)+1 by omega]; have := cs (a/4+b/4); omega
    · rw [show (a+b)/4=a/4+b/4 by omega]; omega
lemma cblock (n j k : ℕ) (hk : k < 4^n) : c (j*4^n+k) = c j*16^n+c k := by
  induction n generalizing k with
  | zero =>
    have h : k=0 := by simpa using hk
    simp [h,cz]
  | succ n ih =>
    have he : j*4^(n+1)+k=(j*4^n)*4+k := by rw [pow_succ]; ring
    rw [ce (j*4^(n+1)+k),he, show (j*4^n*4+k)/4=j*4^n+k/4 by omega, show (j*4^n*4+k)%4=k%4 by omega,ih _ (by rw [pow_succ] at hk; omega),ce k,pow_succ]; ring
lemma cdigit (j : ℕ) (hj : j<4) : c j = z j := by rw [ce,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,cz]; simp
noncomputable def X (n k : ℕ) : ℝ := c k / (16:ℝ)^n
noncomputable def V (n k : ℕ) : ℝ := k / (4:ℝ)^n
lemma Xb {n j k : ℕ} (hj : j<4) (hk : k<4^n) : X (n+1) (j*4^n+k) = ((z j:ℝ)+X n k)/16 := by
  simp only [X,cblock _ _ _ hk,cdigit j hj,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]; field_simp
lemma Vb (n j k : ℕ) : V (n+1) (j*4^n+k) = (j + V n k)/4 := by simp only [V,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]; field_simp
lemma digitsInd {T : ℕ → ℕ → Prop} (zero : T 0 0) (step : ∀ n j k, j < 4 → k<4^n → T n k → T (n+1) (j*4^n+k)) : ∀ n k, k<4^n → T n k := by
  intro n; induction n with
  | zero =>
    intro k hk
    have h : k=0 := by simpa using hk
    simpa [h] using zero
  | succ n ih =>
    intro k hk; let m := 4^n; have hm : 0 < m := by dsimp [m]; positivity
    have h1 : k/m<4 := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [m,pow_succ,mul_comm] using hk)
    have h := step n (k/m) (k%m) h1 (Nat.mod_lt _ hm) (ih _ (Nat.mod_lt _ hm))
    change T (n+1) (k/m*m+k%m) at h; simpa [Nat.div_add_mod'] using h
lemma vals : ∀ n k, k<4^n → X n k ∈ Icc (0:ℝ) (1/3) ∧ V n k ≤ 1 ∧ V n k ≤ A (X n k) ∧ V n k ≤ 2*A (X n k/4) ∧ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+4*t=X n k ∧ A s+2*A t=V n k := by
  apply digitsInd
  · refine ⟨?_,?_,?_,?_,(0:ℝ),0,?_,?_,?_,?_⟩ <;> norm_num [X,V,cz,Aleft (le_refl 0),mem_Icc]
  · intro n j k hj hk H
    rcases H with ⟨⟨hx,hy⟩, hv,ha,hb,s,t,hs,ht,he,hm⟩
    rw [Xb hj hk,Vb]; let a := j%2; let b := j/2
    have hab : a≤1 := by dsimp [a]; omega
    have hbb : b≤1 := by dsimp [b]; omega
    have e1 : (j:ℝ) = a+2*b := by exact_mod_cast (show j=a+2*b by dsimp [a,b]; omega)
    have e2 : (z j:ℝ) = a+4*b := by exact_mod_cast (show z j=a+4*b by dsimp [a,b,z]; omega)
    rw [e1,e2]
    have aa : (a:ℝ) ≤ 1 := by exact_mod_cast hab
    have bb : (b:ℝ) ≤ 1 := by exact_mod_cast hbb
    have za : 0 ≤ (a:ℝ) := by positivity
    have zb : 0 ≤ (b:ℝ) := by positivity
    refine ⟨⟨by linarith,by linarith⟩,by linarith,?_,?_,((a:ℝ)+s)/16,((b:ℝ)+t)/16,by positivity,by positivity,by linarith,?_⟩
    · by_cases hz : b=0
      · simp only [hz,Nat.cast_zero,mul_zero,add_zero]; rw [Arec hab ⟨hx,hy⟩]; linarith
      · have : (b:ℝ)=1 := by exact_mod_cast (show b=1 by omega)
        rw [Aright (by linarith)]; linarith
    · rw [show ((a:ℝ)+4*b+X n k)/16/4 = (b+((a:ℝ)+X n k)/4)/16 by ring,Arec hbb ⟨by linarith,by linarith⟩]
      by_cases hz : a=0
      · simp only [hz,Nat.cast_zero,zero_add]; linarith
      · have h1 : (a:ℝ)=1 := by exact_mod_cast (show a=1 by omega)
        rw [Aright (by linarith)]; linarith
    · rw [Arec hab ⟨hs,by linarith⟩,Arec hbb ⟨ht,by linarith⟩]; linarith
lemma Anon (x : ℝ) (hx : 0 ≤ x) : 0 ≤ A x := by simpa [Aleft (le_refl 0)] using Amono hx
lemma floorLemma (n k : ℕ) (hk : k+2<4^n) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hs : x+y=X n (k+2)) : V n (k+1) ≤ A x+2*A (y/4) := by
  by_contra! h
  let M := (4:ℝ)^n
  have hM : 0 < M := by dsimp [M]; positivity
  let a := ⌊A x * M⌋₊; let b := ⌊(2*A (y/4))*M⌋₊
  have ha : (a:ℝ) ≤ A x * M := Nat.floor_le (mul_nonneg (Anon _ hx) hM.le)
  have hb : (b:ℝ) ≤ 2*A (y/4)*M := Nat.floor_le (by have := Anon _ (show 0 ≤ y/4 by positivity); positivity)
  have hq : A x * M + 2*A (y/4)*M < k+1 := by
    have hh := (lt_div_iff₀ hM).mp h
    simpa only [add_mul,Nat.cast_add,Nat.cast_one] using hh
  have hab : a+b < k+1 := by exact_mod_cast (show (a:ℝ)+b < k+1 by linarith)
  have fa := (vals n (a+1) (by omega)).2.2.1
  have fb := (vals n (b+1) (by omega)).2.2.2.1
  have Hx : x < X n (a+1) := by
    apply lt_of_not_ge; intro hl; have h' := fa.trans (Amono hl)
    have : A x * M < (a:ℝ)+1 := Nat.lt_floor_add_one _
    exact (not_lt_of_ge ((div_le_iff₀ hM).mp h')) (by simpa using this)
  have Hy : y < X n (b+1) := by
    apply lt_of_not_ge; intro hl
    have h' := fb.trans (mul_le_mul_of_nonneg_left (Amono (div_le_div_of_nonneg_right hl (by norm_num))) (by norm_num))
    have : (2*A (y/4))*M < (b:ℝ)+1 := Nat.lt_floor_add_one _
    exact (not_lt_of_ge ((div_le_iff₀ hM).mp h')) (by simpa using this)
  have hc := (cadd (a+1) (b+1)).trans (cm.monotone (show a+1+(b+1) ≤ k+2 by omega))
  have hX : X n (a+1) + X n (b+1) ≤ X n (k+2) := by unfold X; rw [←add_div]; apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast hc
  linarith
lemma gaps (g : ℝ → ℝ) (hprim : ∀ a b : ℝ, a ≤ b → (∫ t in a..b, g t) = (A b-2*A ((1-b)/4))-(A a-2*A ((1-a)/4))) (n k : ℕ) (hk : k+2 < 4^n) :
  (1:ℝ)/4^n ≤ concentration g (1-X n k) - concentration g (1-X n (k+2)) := by
  have wd (d : ℝ) (hd : d ∈ Icc (0:ℝ) (1/3)) (x : ℝ) (hx : x ∈ Icc 0 (1-(1-d))) :
      (∫ t in x..(x+(1-d)), g t) = 3-A x-2*A ((d-x)/4) := by
    rcases hd with ⟨hd,hd'⟩; rcases hx with ⟨hx,hx'⟩
    rw [hprim _ _ (by linarith),Aright (x:=x+(1-d)) (by linarith),Aright (x:=(1-x)/4) (by linarith),show 1-(x+(1-d))=d-x by ring]; ring
  have lb (d : ℝ) (hd : d ∈ Icc (0:ℝ) (1/3)) (x : ℝ) (hx : x ∈ Icc 0 (1-(1-d))) :
      3-A x-2*A ((d-x)/4) ≤ concentration g (1-d) := by
    rw [← wd d hd x hx]; apply le_csSup _ (Set.mem_image_of_mem _ hx)
    refine ⟨3,?_⟩; rintro _ ⟨z,hz,rfl⟩; dsimp only; rw [wd d hd z hz]; linarith [Anon _ hz.1, Anon ((d-z)/4) (by linarith [hz.2])]
  have hi := vals n k (by omega)
  obtain ⟨s,t,hs,ht,hst,he⟩ := hi.2.2.2.2
  have hL := lb _ hi.1 s ⟨hs,by linarith⟩
  rw [show (X n k-s)/4=t by linarith] at hL
  have hj := vals n (k+2) hk
  have hU : concentration g (1-X n (k+2)) ≤ 3-V n (k+1) := by
    apply csSup_le ((nonempty_Icc.mpr (show 0 ≤ 1-(1-X n (k+2)) by linarith [hj.1.1])).image _)
    rintro _ ⟨x,hx,rfl⟩; dsimp only; rw [wd _ hj.1 x hx]
    linarith [floorLemma n k hk x (X n (k+2)-x) hx.1 (by linarith [hx.2]) (by ring)]
  unfold V at he hU; push_cast at hU; rw [add_div] at hU; linarith
lemma test (q : ℝ → ℝ) (gap : ∀ n k : ℕ, k+2<4^n → (1:ℝ)/4^n ≤ q (1-X n k)-q (1-X n (k+2))) : ¬AbsolutelyContinuousOnInterval q 0 1 := by
  intro ac
  have diff (i : ℕ) : c (4*i+2)=c (4*i)+4 := by rw [ce (4*i+2),ce (4*i)]; simp [z,show (4*i+2)/4=i by omega]
  obtain ⟨δ,hδ,ht⟩ := (absolutelyContinuousOnInterval_iff q 0 1).mp ac (1/4) (by norm_num)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ (show (1/4:ℝ)<1 by norm_num)
  let m := n+1
  let L (i : ℕ) : ℝ := 1-(c (4*i+2):ℝ)/16^m
  let R (i : ℕ) : ℝ := 1-(c (4*i):ℝ)/16^m
  have hpos : 0 < (16:ℝ)^m := by positivity
  have srt (i j : ℕ) (h : i ≤ j) : (c i:ℝ)/16^m ≤ (c j:ℝ)/16^m := div_le_div_of_nonneg_right (by exact_mod_cast cm.monotone h) hpos.le
  have ord (i : ℕ) : L i ≤ R i := by dsimp [L,R]; linarith [srt (4*i) (4*i+2) (by omega)]
  have idx (i : ℕ) (hi : i < 4^n) : 4*i+2<4^m := by dsimp [m]; rw [pow_succ]; omega
  let E : ℕ × (ℕ → ℝ × ℝ) := (4^n,fun i => (L i,R i))
  have he : E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 := by
    constructor
    · intro i hi
      have hh : (c (4*i+2):ℝ)/16^m ≤ 1/3 := (vals m _ (idx i (Finset.mem_range.mp hi))).1.2
      simp only [E,uIcc_of_le zero_le_one,mem_Icc]
      have hv : R i ≤ 1 := sub_le_self _ (by positivity)
      have hl : 0 ≤ L i := by dsimp [L]; linarith
      exact ⟨⟨hl,(ord i).trans hv⟩,hl.trans (ord i),hv⟩
    · intro i hi j hj hne
      change Disjoint (uIoc (L i) (R i)) (uIoc (L j) (R j))
      rw [uIoc_of_le (ord _),uIoc_of_le (ord _)]
      have sp (a b : ℕ) (h : a<b) : R b ≤ L a := by dsimp [L,R]; linarith [srt (4*a+2) (4*b) (by omega)]
      apply Set.disjoint_left.mpr; rintro y ⟨hi1,hi2⟩ ⟨hj1,hj2⟩
      rcases lt_or_gt_of_ne hne with hij|hji
      · linarith [sp _ _ hij]
      · linarith [sp _ _ hji]
  have lens (i : ℕ) : dist (L i) (R i) = 4/16^m := by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (ord i))]; simp [L,R,diff,add_div]
  have len : (4:ℝ)^n*(4/16^m) < δ := by
    have e : (4:ℝ)^n*(4/16^m) = (1/4:ℝ)^n/4 := by dsimp [m]; rw [pow_succ, div_pow,one_pow,show (16:ℝ)=(4:ℝ)*4 by norm_num,mul_pow]; field_simp
    rw [e]; linarith [show 0 ≤ (1/4:ℝ)^n by positivity]
  have hsmall := ht E he (by simpa [E,lens] using len)
  have amp (i : ℕ) (hi : i ∈ Finset.range (4^n)) : 1/4^m ≤ dist (q (L i)) (q (R i)) := by
    have h := gap m (4*i) (idx _ (Finset.mem_range.mp hi))
    change _ ≤ q (R i)-q (L i) at h
    rw [dist_comm,Real.dist_eq]; exact h.trans (le_abs_self _)
  have hsum := Finset.sum_le_sum amp
  simp only [E] at hsmall
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hsum
  have e : (4:ℝ)^n*(1/4^m)=1/4 := by dsimp [m]; rw [pow_succ]; field_simp
  linarith
end P

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509359.main) := by
  intro h
  obtain ⟨g,hg,hp,he⟩ := P.prim
  exact P.test _ (P.gaps g he) (h g hg (Filter.Eventually.of_forall hp))