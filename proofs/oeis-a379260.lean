import OMAStatements.S_oeis_a379260

namespace BitGuard

def lim := 120000
def rep (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let t := rep d k; let z := d*2^k; if z < lim then t ||| (t <<< z) else t
lemma rep_on (d k a : ℕ) (ha : a < 2^k) (hb : d*a < lim) : (rep d k).testBit (d*a) = true := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    subst a
    simp [rep]
  | succ k ih =>
    rw [rep]
    by_cases hl : a < 2^k
    · split <;> simp [Nat.testBit_or,ih _ hl hb]
    · have ht : 2^k ≤ a := by omega
      have e := Nat.mul_le_mul_left d ht
      rw [if_pos (e.trans_lt hb),Nat.testBit_or,Nat.testBit_shiftLeft]
      simp only [decide_eq_true e,Bool.true_and,Bool.or_eq_true]
      right
      rw [← Nat.mul_sub]
      apply ih
      · rw [pow_succ] at ha; omega
      · rw [Nat.mul_sub]; omega

def mask (d : ℕ) := rep d 17
lemma mask_on (d n : ℕ) (hd : 0 < d) (hn : n < lim) (h : d ∣ n) : (mask d).testBit n = true := by
  obtain ⟨a,rfl⟩ := h
  apply rep_on _ _ _ _ hn
  have ha : a ≤ d*a := Nat.le_mul_of_pos_left _ hd
  unfold lim at hn; omega

def merge (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | j::l => f j ||| merge f l
lemma merge_iff (f : ℕ → ℕ) (l : List ℕ) (n : ℕ) : (merge f l).testBit n = true ↔ ∃ j ∈ l, (f j).testBit n = true := by
  induction l with
  | nil => simp [merge]
  | cons j l ih => simp [merge,Nat.testBit_or,ih]

def full := 2^lim - 1
def sf := full ^^^ (merge (fun i => mask ((i+2)^2)) (List.range 346))
lemma full_on (n : ℕ) (h : n < lim) : full.testBit n = true := by simp [full,Nat.testBit_two_pow_sub_one,h]
lemma sf_ok (n : ℕ) (h : n < lim) (hs : sf.testBit n = true) : Squarefree n := by
  have H : ¬∃ j ∈ List.range 346, (mask ((j+2)^2)).testBit n = true := by
    rw [← merge_iff]
    simp [sf,Nat.testBit_xor,full_on n h] at hs
    simpa using hs
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  by_cases h0 : n = 0
  · exact H ⟨0,by decide, mask_on 4 n (by decide) h (by simp [h0])⟩
  have hh := Nat.le_of_dvd (by omega : 0 < n) hd
  have hp2 := hp.two_le
  have e : p-2+2=p := by omega
  refine H ⟨p-2,List.mem_range.mpr ?_,?_⟩
  · unfold lim at h
    by_contra! he
    have ht : 348 ≤ p := by omega
    have := Nat.mul_le_mul ht ht
    omega
  · rw [e]; apply mask_on _ _ (by positivity) h; simpa [pow_two] using hd

def ps := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
def part (p : ℕ) := (sf <<< p) &&& (full ^^^ mask p)
def cover := (sf <<< 1) ||| merge part ps
lemma covered : cover &&& full = full - 3 := by decide +kernel
lemma base (n : ℕ) (hn : 1 < n) (hb : n < lim) : ∃ a b, Squarefree (a*b) ∧ a+b=n := by
  have e := congrArg (fun k : ℕ => k.testBit n) covered
  have rhs : full - 3 = (2^(lim-2)-1) <<< 2 := by decide +kernel
  simp [Nat.testBit_and,full_on n hb,rhs,Nat.testBit_shiftLeft,show 2≤n by omega,Nat.testBit_two_pow_sub_one,show n-2 < lim-2 by omega] at e
  simp only [cover,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,merge_iff] at e
  rcases e with ⟨h,he⟩|⟨p,hp,he⟩
  · exact ⟨1,n-1,by simpa using sf_ok _ (by omega) he,by omega⟩
  · have hall : ∀ j ∈ ps, Nat.Prime j := by decide +kernel
    have hp' := hall p hp
    simp [part,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftLeft,full_on n hb] at he
    obtain ⟨⟨hl,hf⟩,hcop⟩ := he
    have hc : p.Coprime n := hp'.coprime_iff_not_dvd.mpr fun h => by simpa [mask_on _ _ hp'.pos hb h] using hcop
    exact ⟨p,n-p,(Nat.squarefree_mul ((Nat.coprime_sub_self_right hl).mpr hc)).mpr ⟨hp'.squarefree,sf_ok _ (by omega) hf⟩,by omega⟩
end BitGuard

namespace Guard
open Finset

def vals (s : Finset ℕ) (n d : ℕ) : Finset ℕ := (Icc 1 n).filter fun x => d ∣ x ∧ ∀ p ∈ s, ¬ p ∣ x
lemma empty_vals (n d : ℕ) (hd : 0 < d) : (vals ∅ n d).card = n/d := by
  have h : vals ∅ n d = (Icc 1 (n/d)).image (d * ·) := by
    ext x
    simp only [vals,mem_filter,mem_Icc,Finset.notMem_empty,false_implies,implies_true,and_true,mem_image]
    constructor
    · rintro ⟨⟨hx,hn⟩,y,rfl⟩
      refine ⟨y, ⟨?_,(Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hn)⟩, rfl⟩
      by_contra! hy
      have : y=0 := by omega
      simp [this] at hx
    · rintro ⟨y,⟨hy, hn⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hy, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hn⟩, dvd_mul_right _ _⟩
  rw [h,Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),Nat.card_Icc,Nat.add_sub_cancel]
lemma vals_insert (s : Finset ℕ) (n d p : ℕ) (hp : p.Coprime d) :
    (vals (insert p s) n d).card + (vals s n (d*p)).card = (vals s n d).card := by
  have h : vals (insert p s) n d = (vals s n d).filter (fun x => ¬p ∣ x) := by
    ext x; simp [vals,and_assoc,and_comm,and_left_comm]
  have h' : vals s n (d*p) = (vals s n d).filter (fun x => p ∣ x) := by
    have e (x : ℕ) : d*p ∣ x ↔ d ∣ x ∧ p ∣ x := ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,fun h => hp.symm.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    ext x; simp [vals,e,and_assoc,and_comm,and_left_comm]
  rw [h,h',add_comm,Finset.card_filter_add_card_filter_not]

def den (s : Finset ℕ) : ℚ := ∏ p ∈ s, (1-1/(p:ℚ))
lemma est (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n d : ℕ) (hd : 0 < d) (hc : ∀ p ∈ s, Nat.Coprime p d) :
    |((vals s n d).card : ℚ) - n / (d:ℚ) * den s| ≤ 2 ^ s.card := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [empty_vals n d hd,den,prod_empty,mul_one,card_empty,pow_zero,abs_le]
    have h₁ : (n/d:ℕ)*(d:ℚ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
    have h₂ : (n:ℚ) < (d:ℚ) * ((n/d:ℕ)+1 : ℚ) := by exact_mod_cast Nat.lt_mul_div_succ n hd
    have hd' : (0:ℚ) < d := by exact_mod_cast hd
    constructor <;> field_simp <;> nlinarith
  | @insert p s hp ih =>
    have hp' := hs p (mem_insert_self ..)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs _ (mem_insert_of_mem hq)
    have hc' : ∀ q ∈ s, Nat.Coprime q d := fun q hq => hc _ (mem_insert_of_mem hq)
    have hi := ih hs' d hd hc'
    have hj := ih hs' (d*p) (Nat.mul_pos hd hp'.pos) (fun q hq => (hc' q hq).mul_right ((hs' q hq).coprime_iff_not_dvd.mpr (by simpa [Nat.prime_dvd_prime_iff_eq (hs' q hq) hp'] using (show q ≠ p from fun e => hp (e ▸ hq)))))
    have e := vals_insert s n d p (hc _ (mem_insert_self ..))
    rw [abs_le] at hi hj ⊢
    have en : den (insert p s) = (1-1/(p:ℚ))*den s := Finset.prod_insert hp
    rw [en,Finset.card_insert_of_notMem hp,pow_succ]
    push_cast at hj
    have e' : ((vals (insert p s) n d).card : ℚ) + (vals s n (d*p)).card = (vals s n d).card := by exact_mod_cast e
    have eq : n / (d:ℚ) * ((1 - 1/(p:ℚ))*den s) = n / (d:ℚ)*den s - n/((d:ℚ)*p)*den s := by ring
    rw [eq]; constructor <;> linarith [hi.1,hi.2,hj.1,hj.2]

def good (n : ℕ) := ∃ a b, Squarefree (a*b) ∧ a+b=n
def cand (n : ℕ) : Finset ℕ := (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ ¬p ∣ n)
lemma cop (x n : ℕ) : x.Coprime n ↔ ∀ p, Nat.Prime p → p ∣ x → ¬p ∣ n := by
  constructor
  · intro hc p hp hx hn
    have := Nat.dvd_gcd hx hn
    rw [hc.gcd_eq_one,Nat.dvd_one] at this
    exact hp.ne_one this
  · contrapose!
    intro h
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show x.gcd n ≠ 1 from h)
    exact ⟨p,hp,hpd.trans (Nat.gcd_dvd_left ..),hpd.trans (Nat.gcd_dvd_right ..)⟩
lemma mem_vals {n x : ℕ} (hn : n ≠ 0) : x ∈ vals n.primeFactors n 1 ↔ 1 ≤ x ∧ x ≤ n ∧ x.Coprime n := by
  simp [vals,and_assoc,cop,Nat.mem_primeFactors,hn]; tauto
lemma no_good (n : ℕ) (hn : 1 < n) (h : ¬ good n) :
    (vals n.primeFactors n 1).card ≤ 2 * ∑ p ∈ cand n, (vals n.primeFactors n (p^2)).card := by
  let B := (cand n).biUnion fun p => vals n.primeFactors n (p^2)
  have hb (x : ℕ) (hx : x ∈ vals n.primeFactors n 1) (hf : ¬Squarefree x) : x ∈ B := by
    obtain ⟨hpos,hle,hc⟩ := (mem_vals (by omega)).mp hx
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨p,hp,hpx⟩ := hf
    have hd : p ∣ x := dvd_trans (dvd_mul_right p p) hpx
    have hpn : ¬ p ∣ n := (cop x n).mp hc p hp hd
    refine mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd hpos hd).trans hle⟩,hp,hpn⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hx).1, by simpa [pow_two] using hpx,(mem_filter.mp hx).2.2⟩
  have H : vals n.primeFactors n 1 ⊆ B ∪ B.image (n-·) := by
    intro x hx
    obtain ⟨ha,hl,hc⟩ := (mem_vals (by omega)).mp hx
    have hlt : x < n := by
      by_contra! hh
      obtain rfl : x = n := by omega
      simp at hc
      omega
    by_cases hsf : Squarefree x
    · have hc' : x.Coprime (n-x) := (Nat.coprime_sub_self_right hl).mpr hc
      have hc'' : (n-x).Coprime n := (Nat.coprime_self_sub_left hl).mpr hc
      have hns : ¬Squarefree (n-x) := fun e => h ⟨x,n-x,(Nat.squarefree_mul hc').mpr ⟨hsf,e⟩,by omega⟩
      exact mem_union_right _ (mem_image.mpr ⟨n-x,hb _ ((mem_vals (by omega)).mpr ⟨by omega,by omega,hc''⟩) hns,by omega⟩)
    · exact mem_union_left _ (hb _ hx hsf)
  have e := (card_le_card H).trans (card_union_le ..)
  have f : B.card ≤ _ := card_biUnion_le
  have g : (B.image (n-·)).card ≤ B.card := card_image_le
  omega

def u (p : ℕ) : ℚ := 1/(p:ℚ)^2
def gap (s : Finset ℕ) : ℚ := 1/25 + (if 2 ∈ s then 1/4 else 0) + (if 3 ∈ s then 1/9 else 0)
lemma tel (t m : ℕ) (ht : 0 < t) : (∑ j ∈ range m, u (2*(t+j)+1)) ≤ 1/(4*(t:ℚ)) - 1/(4*(t+m:ℚ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ,← add_assoc]
    let x : ℚ := t+m
    have hx : 0 < x := by dsimp [x]; positivity
    have h1 : u (2*(t+m)+1) ≤ 1/(4*x)-1/(4*(x+1)) := by
      unfold u; push_cast; change 1/(2*x+1)^2 ≤ _
      field_simp; nlinarith
    dsimp [x] at h1; linarith
lemma tail (S : Finset ℕ) (t : ℕ) (ht : 0 < t) (H : ∀ p ∈ S, Nat.Prime p ∧ 2*t+1 < p) : S.sum u ≤ 1/(4*(t:ℚ)) := by
  let m := S.sup id + 1
  let a := fun j : ℕ => 2*(t+j)+1
  have hs : S ⊆ (range m).image a := by
    intro p hp
    obtain ⟨hpr,hl⟩ := H p hp
    have he := hpr.eq_two_or_odd.resolve_left (by omega : p ≠ 2)
    have hh : p ≤ S.sup id := le_sup (f:=id) hp
    refine mem_image.mpr ⟨p/2-t,mem_range.mpr (by dsimp [m]; omega),by dsimp [a]; omega⟩
  have e := Finset.sum_le_sum_of_subset_of_nonneg (f:=u) hs (by intros; unfold u; positivity)
  rw [sum_image (by intro x hx y hy h; dsimp [a] at h; omega)] at e
  have ht' := tel t m ht
  have hv : 0 ≤ 1/(4*(t+m:ℚ)) := by positivity
  exact e.trans (ht'.trans (by linarith))
lemma cnt (S : Finset ℕ) (t : ℕ) (H : ∀ p ∈ S, Nat.Prime p ∧ p ≤ 2*t+1) : S.card ≤ t+1 := by
  let a := fun i : ℕ => if i=0 then 2 else 2*i+1
  have h : S ⊆ (range (t+1)).image a := by
    intro p hp
    obtain ⟨hh,hl⟩ := H p hp
    rcases hh.eq_two_or_odd with rfl|hj
    · exact mem_image.mpr ⟨0,by simp,by simp [a]⟩
    · have := hh.two_le
      exact mem_image.mpr ⟨p/2,mem_range.mpr (by omega),by simp only [a,if_neg (show p/2 ≠ 0 by omega)]; omega⟩
  exact (card_le_card h).trans (card_image_le.trans (card_range _).le)
lemma mass (s S : Finset ℕ) (H : ∀ p ∈ S, Nat.Prime p ∧ p ∉ s) : S.sum u ≤ 1/2 - gap s := by
  let U := (range 102).filter fun p => Nat.Prime p ∧ (2 ∈ s → p ≠ 2) ∧ (3 ∈ s → p ≠ 3)
  have hsub : S.filter (· ≤ 101) ⊆ U := by
    intro p h
    obtain ⟨hp,hp'⟩ := mem_filter.mp h
    obtain ⟨hpr,hh⟩ := H _ hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,fun he e => hh (e ▸ he),fun he e => hh (e ▸ he)⟩
  have hsm := Finset.sum_le_sum_of_subset_of_nonneg (f:=u) hsub (by intros; unfold u; positivity)
  have hlg := tail (S.filter fun p => ¬p ≤ 101) 50 (by decide) (by intro p hp; obtain ⟨h1,h2⟩ := mem_filter.mp hp; exact ⟨(H _ h1).1,by omega⟩)
  have he : U.sum u + 1/(4*(50:ℚ)) ≤ 1/2 - gap s := by
    dsimp [U,gap]
    by_cases h2 : 2 ∈ s <;> by_cases h3 : 3 ∈ s <;> simp only [h2,h3,ite_true,ite_false,true_implies,false_implies,and_true,true_and] <;> decide +kernel
  have eq := Finset.sum_filter_add_sum_filter_not S (· ≤ 101) u
  linarith
lemma analytic (s S : Finset ℕ) (H : ∀ p ∈ S, Nat.Prime p ∧ p ∉ s) (N D E : ℚ) (hN : 0 ≤ N) (hD : 0 < D) (hD1 : D ≤ 1) (hE : 0 < E) (b : ℕ → ℚ)
    (hb : ∀ p ∈ S, b p ≤ N*D*u p + E) (hc : ∀ p ∈ S, b p ≤ N*u p)
    (hw : (1+5*gap s)/gap s^2 < N*D^2/E) : 2*S.sum b < N*D-E := by
  let g := gap s
  have hg : 0 < g := by dsimp [g,gap]; split <;> split <;> norm_num
  let t := ⌈1/(2*g*D)⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have ht' : 0 < (t:ℚ) := by exact_mod_cast ht
  have hlo : 1/(2*g*D) ≤ (t:ℚ) := Nat.le_ceil _
  have hhi : (t:ℚ) < 1/(2*g*D)+1 := Nat.ceil_lt_add_one (by positivity)
  let A := S.filter (· ≤ 2*t+1)
  let B := S.filter (fun p => ¬p ≤ 2*t+1)
  have e := Finset.sum_filter_add_sum_filter_not S (· ≤ 2*t+1) b
  change A.sum b + B.sum b = S.sum b at e
  have hA := Finset.sum_le_sum (s:=A) (fun p hp => hb p (mem_filter.mp hp).1)
  have hB := Finset.sum_le_sum (s:=B) (fun p hp => hc p (mem_filter.mp hp).1)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hA
  rw [← mul_sum] at hB
  have ca : (A.card:ℚ) ≤ (t:ℚ)+1 := by exact_mod_cast cnt A t (fun p h => ⟨(H _ (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have ua := mass s A (fun p h => H p (mem_filter.mp h).1)
  have ub := tail B t ht (fun p h => ⟨(H _ (mem_filter.mp h).1).1,lt_of_not_ge (mem_filter.mp h).2⟩)
  have bnd : S.sum b ≤ N*D*(1/2-g)+ (1/(2*g*D)+2)*E + N*(g*D/2) := by
    rw [← e]
    apply add_le_add (hA.trans (add_le_add (by gcongr) (mul_le_mul_of_nonneg_right (by linarith) hE.le))) (hB.trans (mul_le_mul_of_nonneg_left (ub.trans ?_) hN))
    apply (div_le_iff₀ (by positivity : 0 < 4*(t:ℚ))).mpr
    have h0 := (div_le_iff₀ (by positivity : 0 < 2*g*D)).mp hlo
    linarith
  change (1+5*g)/g^2 < N*D^2/E at hw
  have H1 := (div_lt_div_iff₀ (sq_pos_of_pos hg) hE).mp hw
  have qpos : 0 < g*D := by positivity
  by_contra! hx
  have z0 := mul_le_mul_of_nonneg_right hx qpos.le
  have zz := mul_le_mul_of_nonneg_right bnd qpos.le
  have he : (1/(2*g*D))*g*D*E = E/2 := by field_simp
  nlinarith only [z0,zz,he,H1,mul_nonneg (sub_nonneg.mpr hD1) (mul_nonneg hE.le hg.le)]

def weight (p : ℕ) : ℚ := p * ((1-1/(p:ℚ))^2/2)^3
def small : Finset ℕ := {2,3,5,7,11}
lemma outside (p : ℕ) (hp : p.Prime) (h : p ∉ small) : 1 ≤ weight p := by
  have hh : 13 ≤ p := by by_contra! he; interval_cases p <;> norm_num [small,Nat.prime_def_lt] at *
  have hp' : (13:ℚ) ≤ p := by exact_mod_cast hh
  have hn : (0:ℚ) < p := by linarith
  have h1 : (12:ℚ)/13 ≤ 1-1/(p:ℚ) := by field_simp; linarith
  unfold weight
  calc 1 ≤ (13:ℚ) * (((12/13)^2)/2)^3 := by norm_num
       _ ≤ _ := by gcongr
lemma weigh_prod (s : Finset ℕ) (n : ℕ) (h : (∏ p ∈ s,p) ≤ n) :
    (n:ℚ)^2 * ∏ p ∈ s, weight p ≤ ((n:ℚ) * den s ^ 2 / 2 ^ s.card)^3 := by
  have h₁ : (∏ p ∈ s,(p:ℚ)) ≤ n := by rw [← Nat.cast_prod]; exact_mod_cast h
  have eq : (∏ p ∈ s, weight p) = (∏ p ∈ s,(p:ℚ)) * (den s ^2/2^s.card)^3 := by
    unfold weight den
    rw [prod_mul_distrib, Finset.prod_pow,prod_div_distrib, Finset.prod_pow,prod_const]
  rw [eq]
  have hD : 0 ≤ den s ^2 / (2:ℚ)^s.card := by positivity
  calc (n:ℚ)^2 * ((∏ p ∈ s,(p:ℚ)) * (den s ^ 2 / 2 ^ s.card)^3) ≤ (n:ℚ)^2*(n*(den s ^2/2^s.card)^3) := by gcongr
       _ = _ := by ring
lemma weight_bound (n : ℕ) (hn : 120000 ≤ n) :
  let s := n.primeFactors
  (1 + 5*gap s) / gap s ^ 2 < (n:ℚ) * den s ^ 2 / 2 ^ s.card := by
  let s := n.primeFactors
  let v := s ∩ small
  have sub : v ⊆ s := inter_subset_left
  have hgate : gap v = gap s := by simp [gap,v,small]
  have hc : ∀ w ∈ small.powerset, ((1+5*gap w)/gap w^2)^3 < (120000:ℚ)^2 * ∏ p ∈ w, weight p := by decide +kernel
  have hw := hc v (mem_powerset.mpr inter_subset_right)
  have hp (p : ℕ) (h : p ∈ s) : 0 ≤ weight p := by
    have pp := (Nat.prime_of_mem_primeFactors h).two_le
    unfold weight; positivity
  have hh : (∏ p ∈ v, weight p) ≤ ∏ p ∈ s, weight p := by
    rw [← Finset.prod_sdiff sub]
    have h_le : 1 ≤ ∏ p ∈ s \ v, weight p := Finset.one_le_prod (fun p hp => outside p (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1) (fun h => (mem_sdiff.mp hp).2 (mem_inter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)))
    simpa using mul_le_mul_of_nonneg_right h_le (Finset.prod_nonneg (fun p h => hp _ (sub h)))
  have ht : (120000:ℚ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ ∏ p ∈ v, weight p := prod_nonneg (fun p h => hp _ (sub h))
  have hd := weigh_prod s n (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))
  rw [hgate] at hw
  change (1+5*gap s)/gap s^2 < _
  apply lt_of_not_ge
  intro h
  have he : ((n:ℚ) * den s ^ 2 / 2 ^ s.card)^3 ≤ ((1+5*gap s)/gap s^2)^3 := by gcongr
  have he' : (120000:ℚ)^2 * (∏ p ∈ v,weight p) ≤ (n:ℚ)^2*(∏ p ∈ s,weight p) := by gcongr
  linarith
lemma combine (n : ℕ) (hn : 120000 ≤ n) : good n := by
  by_contra h
  let s := n.primeFactors
  let b := fun p => ((vals s n (p^2)).card:ℚ)
  have hs : ∀ p ∈ s, p.Prime := fun _ => Nat.prime_of_mem_primeFactors
  have H : ∀ p ∈ cand n, Nat.Prime p ∧ p ∉ s := by
    intro p h
    exact ⟨(mem_filter.mp h).2.1,fun hp => (mem_filter.mp h).2.2 (Nat.dvd_of_mem_primeFactors hp)⟩
  have dpos : 0 < den s := by
    apply prod_pos
    intro p hp
    have h' : (1:ℚ) < p := by exact_mod_cast (hs p hp).one_lt
    apply sub_pos.mpr; exact (div_lt_one (by linarith)).mpr h'
  have dle : den s ≤ 1 := by
    apply prod_le_one <;> intro p hp
    · have h' : (1:ℚ) < p := by exact_mod_cast (hs p hp).one_lt
      have := (div_lt_one (by linarith : 0 < (p:ℚ))).mpr h'; linarith
    · have : 0 ≤ 1/(p:ℚ) := by positivity
      linarith
  have hb (p : ℕ) (hp : p ∈ cand n) : b p ≤ n * den s * u p + 2^s.card := by
    obtain ⟨h1,h2⟩ := H p hp
    have h3 : ∀ q ∈ s, Nat.Coprime q (p^2) := by
      intro q hq
      exact (((hs q hq).coprime_iff_not_dvd).mpr fun hd => h2 (((Nat.prime_dvd_prime_iff_eq (hs q hq) h1).mp hd) ▸ hq)).pow_right _
    have he := (abs_le.mp (est s hs n (p^2) (pow_pos h1.pos _) h3)).2
    push_cast at he
    dsimp [b,u]; simp only [div_eq_mul_inv] at he ⊢; linarith
  have hc (p : ℕ) (hp : p ∈ cand n) : b p ≤ n * u p := by
    have h1 := (H p hp).1
    have hpos : (0:ℚ) < p := by exact_mod_cast h1.pos
    have hh : vals s n (p^2) ⊆ vals ∅ n (p^2) := by intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1,by simp⟩
    have he := card_le_card hh
    rw [empty_vals _ _ (pow_pos h1.pos _)] at he
    have hh' := Nat.le_trans (Nat.mul_le_mul_right (p^2) he) (Nat.div_mul_le_self n (p^2))
    have hq : b p*(p:ℚ)^2 ≤ n := by dsimp [b]; exact_mod_cast hh'
    unfold u; rw [mul_one_div]; exact (le_div_iff₀ (by positivity : 0 < (p:ℚ)^2)).mpr hq
  have he := analytic s (cand n) H n (den s) (2^s.card) (by positivity) dpos dle (by positivity) b hb hc (weight_bound n hn)
  have hl := (abs_le.mp (est s hs n 1 (by decide) (by simp))).1
  simp only [Nat.cast_one,div_one] at hl
  have hu : ((vals s n 1).card:ℚ) ≤ 2 * ∑ p ∈ cand n,b p := by dsimp [b,s]; rw [← Nat.cast_sum]; exact_mod_cast no_good n (by omega) h
  linarith
end Guard

open OMA.S_oeis_a379260 Finset
namespace Encode

def halfP : ℕ → ℤ
  | 0 => 0
  | i+1 => 3 * halfP i + 1
lemma half_eq (i : ℕ) : 2 * halfP i + 1 = 3 ^ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ, ← ih, halfP]; ring
lemma half_ge (i : ℕ) : (i : ℤ) ≤ halfP i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [halfP, Nat.cast_succ]; omega

def dig (k : ℤ) (i : ℕ) : ℤ :=
  let r := ((k + halfP i) / (3 ^ i)) % 3
  if r = 2 then -1 else r
lemma dig_low (k d : ℤ) (hl : -1 ≤ d) (hu : d ≤ 1) : dig (3*k+d) 0 = d := by
  simp only [dig, halfP, pow_zero, add_zero, Int.ediv_one]
  split <;> omega
lemma dig_step (k d : ℤ) (hl : -1 ≤ d) (hu : d ≤ 1) (i : ℕ) :
    dig (3*k+d) (i+1) = dig k i := by
  have h : (3*k+d+halfP (i+1)) / (3^(i+1)) = (k + halfP i) / 3^i := by
    rw [pow_succ, mul_comm (3^i : ℤ), Int.ediv_mul_of_nonneg (by decide : (0:ℤ) ≤ 3)]
    congr 1
    rw [halfP]
    omega
  simp only [dig,h]
lemma digN (k i : ℕ) : dig k i = balancedTernaryDigit k i := by
  have hp : 0 < (3:ℕ)^i := by positivity
  have eh := half_eq i
  have e : (((3^i-1)/2 : ℕ) : ℤ) = halfP i := by
    rw [Int.natCast_ediv, Int.ofNat_sub (by omega : 1 ≤ (3:ℕ)^i)]
    push_cast
    omega
  unfold balancedTernaryDigit dig
  simp only
  rw [← e]
  have eq : (↑((k + (3 ^ i - 1) / 2) / 3 ^ i % 3) : ℤ) = (↑k + ↑((3 ^ i - 1) / 2 : ℕ)) / (3:ℤ)^i % 3 := by push_cast; rfl
  rw [← eq]
  norm_cast

def enc (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 3 * enc (fun i => f (i+1)) n + f 0
lemma dig_zero (i : ℕ) : dig 0 i = 0 := by
  have eh := half_eq i
  have hp : 0 < (3:ℤ)^i := by positivity
  simp [dig,Int.ediv_eq_zero_of_lt (show 0 ≤ halfP i by omega) (show halfP i < 3^i by omega)]
lemma dig_enc (n : ℕ) (f : ℕ → ℤ) (hb : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
    (ht : ∀ i, n ≤ i → f i = 0) (i : ℕ) : dig (enc f n) i = f i := by
  induction n generalizing f i with
  | zero => simpa [enc,dig_zero] using (ht i (Nat.zero_le i)).symm
  | succ n ih =>
    cases i with
    | zero => exact dig_low _ _ (hb 0).1 (hb 0).2
    | succ i => exact (dig_step _ _ (hb 0).1 (hb 0).2 _).trans (ih _ (fun j => hb _) (fun j hj => ht _ (by omega)) _)
lemma enc_neg (n : ℕ) (f : ℕ → ℤ) : enc (fun i => -f i) n = -enc f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [enc]; rw [ih (fun i => f (i+1))]; ring
lemma dig_gt (k i : ℕ) (h : k < i) : balancedTernaryDigit k i = 0 := by
  have b := half_ge i
  rw [← digN]
  have eh := half_eq i
  have hh : (↑k + halfP i) / (3:ℤ)^i = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp [dig,hh]
lemma realize (n : ℕ) (f : ℕ → ℤ) (hb : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (ht : ∀ i, n ≤ i → f i = 0) :
    ∃ k : ℕ, (∀ i, balancedTernaryDigit k i = f i) ∨ (∀ i, balancedTernaryDigit k i = -f i) := by
  by_cases h : 0 ≤ enc f n
  · exact ⟨(enc f n).toNat, Or.inl (fun i => by rw [← digN,Int.toNat_of_nonneg h,dig_enc n f hb ht])⟩
  · refine ⟨(-enc f n).toNat, Or.inr fun i => ?_⟩
    rw [← digN,Int.toNat_of_nonneg (by omega),← enc_neg]
    exact dig_enc n _ (fun j => by have := hb j; omega) (fun j hj => by simp [ht j hj]) i

def pol (P : ℕ → ℕ) (f : ℕ → ℤ) (d : ℤ) (n : ℕ) : ℕ := (Finset.range n).prod fun i => if f i = d then P i else 1
lemma pol_eq (P : ℕ → ℕ) (k n : ℕ) (f : ℕ → ℤ) (h : ∀ i, balancedTernaryDigit k i = f i) (ht : ∀ i, n ≤ i → f i = 0) (d : ℤ) (hd : d ≠ 0) :
    pol P (balancedTernaryDigit k) d (k+1) = pol P f d n := by
  unfold pol
  simp_rw [h]
  rcases le_total (k+1) n with hle|hle
  · apply Finset.prod_subset (Finset.range_mono hle)
    intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [← h, dig_gt _ _ (by omega), if_neg (Ne.symm hd)]
  · symm
    apply Finset.prod_subset (Finset.range_mono hle)
    intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [ht _ hi, if_neg (Ne.symm hd)]
lemma pf_prod (a N : ℕ) (ha : Squarefree a) (hn : a ≤ N) :
    (∏ i ∈ range N, if Nat.nth Nat.Prime i ∈ a.primeFactors then Nat.nth Nat.Prime i else 1) = a := by
  rw [← Finset.prod_filter]
  let S := (range N).filter fun i => Nat.nth Nat.Prime i ∈ a.primeFactors
  have he : S.image (Nat.nth Nat.Prime) = a.primeFactors := by
    ext p
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      have hp := Nat.prime_of_mem_primeFactors h
      have hh := Nat.dvd_of_mem_primeFactors h
      have ht : Nat.nth Nat.Prime p.primeCounting' = p := Nat.nth_count hp
      have hlt := Nat.add_two_le_nth_prime p.primeCounting'
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha.ne_zero) hh
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [ht]⟩,ht⟩
  calc _ = ∏ p ∈ S.image (Nat.nth Nat.Prime), p := by
            rw [Finset.prod_image]; intro i _ j _ e; simpa using congrArg Nat.primeCounting' e
       _ = a := he ▸ Nat.prod_primeFactors_of_squarefree ha
lemma via_digits (a b : ℕ) (hab : Squarefree (a*b)) : ∃ k, a379049 k = a+b := by
  obtain ⟨hc,ha,hb⟩ := Nat.squarefree_mul_iff.mp hab
  let P := Nat.nth Nat.Prime
  let f := fun i => if P i ∈ a.primeFactors then (1:ℤ) else if P i ∈ b.primeFactors then -1 else 0
  have disj (i) (h : P i ∈ b.primeFactors) (h' : P i ∈ a.primeFactors) : False := by
    have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h') (Nat.dvd_of_mem_primeFactors h)
    rw [hc.gcd_eq_one,Nat.dvd_one] at this
    exact (Nat.prime_of_mem_primeFactors h).ne_one this
  have hbnd (i) : -1 ≤ f i ∧ f i ≤ 1 := by by_cases h : P i ∈ a.primeFactors <;> by_cases h' : P i ∈ b.primeFactors <;> simp only [f,h,h',ite_true,ite_false] <;> decide
  have ht (i : ℕ) (hi : a+b ≤ i) : f i = 0 := by
    have e := Nat.add_two_le_nth_prime i
    change i+2 ≤ P i at e
    have h1 : P i ∉ a.primeFactors := fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha.ne_zero) (Nat.dvd_of_mem_primeFactors h); omega
    have h2 : P i ∉ b.primeFactors := fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb.ne_zero) (Nat.dvd_of_mem_primeFactors h); omega
    simp only [f,if_neg h1,if_neg h2]
  have hp (i) : f i = 1 ↔ P i ∈ a.primeFactors := by by_cases h : P i ∈ a.primeFactors <;> by_cases h' : P i ∈ b.primeFactors <;> simp only [f,h,h',ite_true,ite_false] <;> decide
  have h1 : pol P f 1 (a+b) = a := by simpa only [pol,hp,P] using pf_prod a (a+b) ha (by omega)
  have hh (i) : f i = -1 ↔ P i ∈ b.primeFactors := by
    by_cases h : P i ∈ a.primeFactors <;> by_cases h' : P i ∈ b.primeFactors
    · exact False.elim (disj i h' h)
    all_goals simp only [f,h,h',ite_true,ite_false] <;> decide
  have h2 : pol P f (-1) (a+b) = b := by simpa only [pol,hh,P] using pf_prod b (a+b) hb (by omega)
  obtain ⟨k,h|h⟩ := realize _ _ hbnd ht
  · refine ⟨k,?_⟩; change pol P _ _ _ + pol P _ _ _ = _
    rw [pol_eq _ _ _ _ h ht _ (by decide),pol_eq _ _ _ _ h ht _ (by decide),h1,h2]
  · refine ⟨k,?_⟩; change pol P _ _ _ + pol P _ _ _ = _
    have ht' (i) (hi : a+b ≤ i) : -(f i) = 0 := by simp [ht i hi]
    rw [pol_eq _ _ _ _ h ht' _ (by decide),pol_eq _ _ _ _ h ht' _ (by decide)]
    simpa only [pol,neg_eq_iff_eq_neg,neg_neg,add_comm a b] using congrArg₂ (·+·) h2 h1
end Encode

theorem OMA.solution : type_of% @OMA.S_oeis_a379260.main := by
  classical
  intro n hn
  obtain ⟨v,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  have h : Guard.good v := by
    by_cases hv : v < 120000
    · exact BitGuard.base v (by omega) hv
    · exact Guard.combine v (by omega)
  obtain ⟨a,b,hs,rfl⟩ := h
  obtain ⟨k,hk⟩ := Encode.via_digits a b hs
  have hex : ∃ j, (a379049 j : ℤ) = ↑(a+b) := ⟨k,by exact_mod_cast hk⟩
  exact ⟨Nat.find hex,Nat.find_spec hex,fun i hi => Nat.find_min' hex hi⟩