import OMAStatements.S_oeis_a230596
import Mathlib

/-!
For each odd prime p, the choices h=(p−1)/2 and x=h(h+1)/2 realize
all sufficiently large inputs with p dividing 8n−15 or 8n+17.
A finite sieve proves the exceptional set has natural density zero.
-/
namespace OMA.R_oeis_a230596_R2
open Finset Filter
open scoped Topology

/-- Both unsieved linear values are prime. -/
def H1 : Prop := ∀ n : ℕ, 100 ≤ n → (8*n-15).Prime → (8*n+17).Prime →
    ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2

/-- At least one unsieved linear value is a product of two large primes.
The other value is either prime or has the same type of factorization. -/
def H2 : Prop := ∀ n : ℕ, 100 ≤ n →
    let B := fun m : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n<a^2 ∧ n<b^2 ∧ m=a*b
    ((B (8*n-15) ∧ ((8*n+17).Prime ∨ B (8*n+17))) ∨
      ((8*n-15).Prime ∧ B (8*n+17))) →
    ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2


lemma prime_families {p n : ℕ} (hp : p.Prime) (ho : p ≠ 2) (bound : p^2 ≤ n)
    (hit : p ∣ 8*n-15 ∨ p ∣ 8*n+17) : ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2 := by
  obtain ⟨h, he⟩ := hp.odd_of_ne_two ho
  have h1 : 1 ≤ h := by have := hp.two_le; omega
  let x := h*(h+1)/2
  have hx : 2*x = h*(h+1) := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one h)
  have hxpos : 0 < x := by nlinarith
  have pform : 8*x+1=p^2 := by nlinarith
  have lo : 15 ≤ 8*n := by nlinarith
  have pp : p ∣ p^2 := dvd_pow_self p (by decide)
  have odd8 : ¬p ∣ 8 := by
    intro e
    have e' : p ∣ 2^3 := e
    exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow e'))
  rcases hit with plus | minus
  · have hsmall : x+2 ≤ n := by omega
    have eq : 8*(n-(x+2)) + p^2 = 8*n-15 := by omega
    rw [←eq, Nat.dvd_add_left pp] at plus
    obtain ⟨k,hk⟩ := (hp.dvd_mul.mp plus).resolve_left odd8
    have ns : n=x+2+p*k := by omega
    have big : h ≤ k := by
      by_contra! bad
      have := Nat.mul_le_mul_left p bad.le
      nlinarith
    refine ⟨x,h*k+1,(h+1)*k+1,p,h+2*x*k,hxpos,?_,?_,?_,?_,hp,ho,pform⟩
    · nlinarith [Nat.mul_le_mul_left h big]
    · nlinarith
    · nlinarith
    · have eqt : (h+2*x*k)*(h+2*x*k+1)=2*(x*(h*k+1)*((h+1)*k+1)) := by
        zify at hx ⊢
        linear_combination (2*(x:ℤ)*k^2-1)*hx
      rw [eqt, Nat.mul_div_cancel_left _ (by decide)]
  · have eq : 8*(n+2-x) + p^2 = 8*n+17 := by omega
    rw [←eq, Nat.dvd_add_left pp] at minus
    obtain ⟨k,hk⟩ := (hp.dvd_mul.mp minus).resolve_left odd8
    have ns : n+2=x+p*k := by omega
    have big : h+1 ≤ k := by
      by_contra! bad
      have := Nat.mul_le_mul_left p (show k ≤ h by omega)
      nlinarith
    have hy : 1 ≤ h*k := by nlinarith [Nat.mul_le_mul_left h big]
    have hz : 1 ≤ (h+1)*k := by nlinarith
    have ht : h+1 ≤ 2*x*k := by nlinarith [Nat.mul_le_mul_left (2*x) big]
    refine ⟨x,h*k-1,(h+1)*k-1,p,2*x*k-h-1,hxpos,?_,?_,?_,?_,hp,ho,pform⟩
    · have := Nat.mul_le_mul_left h big
      omega
    · apply Nat.sub_le_sub_right
      exact Nat.mul_le_mul_right k (by omega)
    · have lead : p*k=h*k+(h+1)*k := by rw [he]; ring
      omega
    · have eqt : (2*x*k-h-1)*(2*x*k-h-1+1)=2*(x*(h*k-1)*((h+1)*k-1)) := by
        zify [show h ≤ 2*x*k by omega, show 1 ≤ 2*x*k-h by omega,hy,hz] at hx ⊢
        linear_combination (2*(x:ℤ)*k^2-1)*hx
      rw [eqt, Nat.mul_div_cancel_left _ (by decide)]

/-- An unsieved value of either linear polynomial has at most two prime factors,
counted with multiplicity, once the input is at least 100. -/
lemma rough_semiprime {n m : ℕ} (hn : 100 ≤ n) (hm : 2 ≤ m) (bound : m ≤ 8*n+17)
    (rough : ∀ p : ℕ, p.Prime → p ∣ m → n < p^2) :
    m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n<a^2 ∧ n<b^2 ∧ m=a*b := by
  by_cases prime : m.Prime
  · exact Or.inl prime
  right
  obtain ⟨a,ha,ad⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have largeA := rough a ha ad
  obtain ⟨b,eq⟩ := ad
  have bp : 1 < b := by
    by_contra! low
    interval_cases b <;> simp_all
  have bd : b ∣ m := ⟨a,by simpa [mul_comm] using eq⟩
  by_cases primeB : b.Prime
  · exact ⟨a,b,ha,primeB,largeA,rough b primeB bd,eq⟩
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  have largeR := rough r hr (rd.trans bd)
  obtain ⟨s,es⟩ := rd
  have sp : 1 < s := by
    by_contra! low
    interval_cases s <;> simp_all
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (by omega : s≠1)
  have sd : s ∣ b := ⟨r,by simpa [mul_comm] using es⟩
  have largeQ := rough q hq (qd.trans (sd.trans bd))
  let v := min a (min r q)
  have va : v ≤ a := min_le_left ..
  have vr : v ≤ r := (min_le_right ..).trans (min_le_left ..)
  have vq : v ≤ q := (min_le_right ..).trans (min_le_right ..)
  have vn : n < v^2 := by
    dsimp [v]
    rcases le_total r q with h|h
    · rw [min_eq_left h]; rcases min_choice a r with e|e <;> rwa [e]
    · rw [min_eq_right h]; rcases min_choice a q with e|e <;> rwa [e]
  have v10 : 10 ≤ v := by
    by_contra! h
    have := Nat.pow_le_pow_left (show v≤9 by omega) 2
    omega
  have vm : v*(v*v) ≤ m := by
    rw [eq,es]
    exact Nat.mul_le_mul va (Nat.mul_le_mul vr (vq.trans (Nat.le_of_dvd (by omega) qd)))
  exfalso
  nlinarith [Nat.mul_le_mul_right (v*v) v10]

lemma small_inputs (n : ℕ) (lo : 0<n) (hi : n<100)
    (h : ¬(n=1 ∨ n=2 ∨ n=4 ∨ n=7)) : ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2 := by
  let table : List (ℕ × ℕ) := [
    (0,0), (0,0), (0,0), (3,1), (0,0), (3,1), (3,2), (0,0), (3,1), (3,3),
    (5,3), (3,3), (3,1), (3,6), (3,4), (3,5), (3,3), (3,1), (3,6), (3,3),
    (3,6), (3,2), (5,5), (3,1), (3,8), (5,3), (3,3), (3,5), (5,5), (3,9),
    (3,1), (5,11), (3,10), (3,11), (5,10), (3,4), (3,2), (5,5), (3,1), (3,3),
    (3,18), (3,7), (3,2), (7,16), (3,3), (3,15), (5,6), (3,1), (3,5), (3,9),
    (3,16), (3,17), (3,9), (3,6), (3,18), (3,3), (3,18), (3,1), (3,15), (3,19),
    (3,11), (3,3), (3,7), (3,2), (3,30), (3,21), (3,5), (5,9), (3,1), (3,23),
    (3,6), (3,2), (3,24), (13,26), (3,3), (3,8), (5,3), (3,25), (3,12), (3,33),
    (3,1), (3,3), (3,15), (3,27), (3,9), (3,15), (3,28), (3,29), (5,12), (3,10),
    (3,30), (3,42), (3,30), (3,1), (5,25), (3,6), (3,3), (7,34), (3,2), (3,5)]
  let witness (i : ℕ) :=
    let (p,y) := table[i]?.getD (0,0)
    let x := (p^2-1)/8
    let z := i-x-y
    (x,y,z,p,Nat.sqrt (8*x*y*z+1)/2)
  have cert : ∀ i : Fin 100, 0 < i.val → ¬(i.val=1 ∨ i.val=2 ∨ i.val=4 ∨ i.val=7) →
      let (x,y,z,p,t) := witness i.val
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=i.val ∧ x*y*z=t*(t+1)/2 ∧ p.Prime ∧ p≠2 ∧ 8*x+1=p^2 := by
    decide +kernel
  exact ⟨(witness n).1,(witness n).2.1,(witness n).2.2.1,
    (witness n).2.2.2.1,(witness n).2.2.2.2,cert ⟨n,hi⟩ lo h⟩



/-- Small exceptions, following the argument of A230596 reduction R1 by ellisjr. -/
lemma not_tri_of (v t : ℕ) (hv : v < 15)
    (hnot : v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 3 ∧ v ≠ 6 ∧ v ≠ 10) (h : v = t * (t + 1) / 2) : False := by
  have ht : t < 5 := by
    by_contra hc
    push Not at hc
    have h1 : 5 * 6 ≤ t * (t + 1) := Nat.mul_le_mul hc (by omega)
    have h2 : 5 * 6 / 2 ≤ t * (t + 1) / 2 := Nat.div_le_div_right h1
    omega
  interval_cases t <;> omega

lemma excl (n x y z p t : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 7) (hx : 0 < x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hs : x + y + z = n) (ht : x * y * z = t * (t + 1) / 2) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpx : 8 * x + 1 = p ^ 2) : False := by
  have hn7 : n ≤ 7 := by omega
  have hp7 : p ≤ 7 := by nlinarith
  have hx1 : x = 1 := by
    interval_cases p <;>
      first
      | (revert hp; norm_num; done)
      | (revert hp2; norm_num; done)
      | (norm_num at hpx; omega)
  subst hx1
  obtain rfl : z = n - 1 - y := by omega
  have hy : y ≤ 7 := by omega
  rcases hn with rfl | rfl | rfl | rfl <;> interval_cases y <;>
    first
    | omega
    | exact not_tri_of _ t (by norm_num) (by decide) ht




private lemma totient_sieve (s : Finset Nat.Primes) :
    let Q := ∏ p ∈ s, (p:ℕ)
    (Q.totient:ℝ) * (1 + ∑ p ∈ s, (1:ℝ)/(p:ℕ)) ≤ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    let Q := ∏ q ∈ s, (q:ℕ)
    change (Q.totient:ℝ) * (1 + ∑ q ∈ s, (1:ℝ)/(q:ℕ)) ≤ Q at ih
    have cop : (p:ℕ).Coprime Q := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes p.property q.property).mpr (fun e => h (Subtype.ext e ▸ hq))
    simp only [prod_insert h, sum_insert h]
    change (((p:ℕ)*Q).totient:ℝ) * _ ≤ (((p:ℕ)*Q:ℕ):ℝ)
    rw [Nat.totient_mul cop, Nat.totient_prime p.property]
    have po := p.property.two_le
    push_cast [Nat.one_le_of_lt po]
    have pq : (0:ℝ) < (p:ℕ) := by exact_mod_cast p.property.pos
    have g : 0 ≤ ((p:ℕ):ℝ)-1 := by
      have hreal : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast po
      linarith
    have rat : (((p:ℕ):ℝ)-1)*(1/(p:ℕ)) ≤ 1 := by
      field_simp
      linarith
    have T : (Q.totient:ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
    have i1 := mul_le_mul_of_nonneg_left ih g
    have i2 := mul_le_mul_of_nonneg_right rat (show 0 ≤ (Q.totient:ℝ) by positivity)
    nlinarith only [i1,i2,T]

lemma arbitrarily_sparse_units (d : ℕ) : ∃ Q : ℕ, 0 < Q ∧ d*Q.totient ≤ Q := by
  classical
  have ex : ∃ s : Finset Nat.Primes, (d:ℝ) < ∑ p ∈ s, (1:ℝ)/(p:ℕ) := by
    by_contra! all
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun i => by positivity) all)
  obtain ⟨s,hs⟩ := ex
  let Q := ∏ p ∈ s, (p:ℕ)
  refine ⟨Q, Finset.prod_pos (fun p _ => p.property.pos), ?_⟩
  have h := totient_sieve s
  change (Q.totient:ℝ) * _ ≤ Q at h
  have p0 : 0 ≤ (Q.totient:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ 1+∑ p ∈ s, (1:ℝ)/(p:ℕ) by linarith) p0
  exact_mod_cast (show (d:ℝ)*(Q.totient:ℝ) ≤ Q by linarith)

lemma sieve_count (E : ℕ → Prop) [DecidablePred E]
    (exclude : ∀ n p : ℕ, E n → p.Prime → p ∣ 8*n+17 → p^2 > n)
    (Q N : ℕ) (hQ : 0<Q) :
    ((range N).filter E).card ≤ Q^2 + Q.totient * ((8*N+17)/Q+1) := by
  classical
  let A := (range N).filter E
  let B := A.filter (fun n => n < Q^2)
  let C := A.filter (fun n => ¬n < Q^2)
  let D := (Ico 0 (0+(8*N+17))).filter Q.Coprime
  have small : B.card ≤ Q^2 := by
    exact (card_le_card (show B ⊆ range (Q^2) from fun n hn => mem_range.mpr (mem_filter.mp hn).2)).trans (by simp)
  have large : C.card ≤ D.card := by
    apply card_le_card_of_injOn (fun n => 8*n+17)
    · intro n hn
      obtain ⟨hA,hnQ⟩ := mem_filter.mp hn
      obtain ⟨hnN,he⟩ := mem_filter.mp hA
      have hnN' := mem_range.mp hnN
      change 8*n+17 ∈ D
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      by_contra bad
      obtain ⟨p,hp,hpq,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      have le := Nat.le_of_dvd hQ hpq
      have := Nat.pow_le_pow_left le 2
      have := exclude n p he hp hd
      omega
    · intro n _ m _ e
      dsimp at e
      omega
  have bound := Nat.Ico_filter_coprime_le 0 (8*N+17) hQ.ne'
  have split : B.card+C.card=A.card := card_filter_add_card_filter_not ..
  change A.card ≤ _
  change D.card ≤ _ at bound
  omega

lemma density_sieve (E : ℕ → Prop) [DecidablePred E]
    (exclude : ∀ n p : ℕ, E n → p.Prime → p ∣ 8*n+17 → p^2 > n)
    (d : ℕ) : ∀ᶠ N : ℕ in atTop, d*((range N).filter E).card ≤ N := by
  obtain ⟨Q,hQ,wheel⟩ := arbitrarily_sparse_units (32*d)
  filter_upwards [eventually_ge_atTop (2*d*Q^2 + Q + 17)] with N hn
  have big : Q*((8*N+17)/Q+1) ≤ 10*N := by
    have h := Nat.div_mul_le_self (8*N+17) Q
    rw [Nat.mul_add, mul_one, mul_comm Q]
    omega
  have mulb : 2*d*(Q.totient*((8*N+17)/Q+1)) ≤ N := by
    apply Nat.le_of_mul_le_mul_left (c:=Q) _ hQ
    calc Q*(2*d*(Q.totient*((8*N+17)/Q+1))) =
        (2*d*Q.totient)*(Q*((8*N+17)/Q+1)) := by ring
      _ ≤ (2*d*Q.totient)*(10*N) := Nat.mul_le_mul_left _ big
      _ ≤ Q*N := by nlinarith [Nat.mul_le_mul_right N wheel]
  have count := Nat.mul_le_mul_left d (sieve_count E exclude Q N hQ)
  rw [Nat.mul_add] at count
  nlinarith only [hn,mulb,count,Nat.zero_le Q]

/-- The proportion of inputs below N without a representation tends to zero. -/
theorem exceptional_density_zero :
    Tendsto (fun N : ℕ => (({n : ℕ | n<N ∧ ¬ (∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2)} : Set ℕ).ncard : ℝ) / (N:ℝ))
      atTop (𝓝 0) := by
  classical
  let E := fun n : ℕ => ¬ (∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2)
  have exclude (n p : ℕ) (hn : E n) (hp : p.Prime) (hd : p ∣ 8*n+17) : p^2>n := by
    by_contra! le
    exact hn (prime_families hp (by rintro rfl; omega) le (Or.inr hd))
  have cardEq (N : ℕ) : ({n : ℕ | n<N ∧ E n} : Set ℕ).ncard = ((range N).filter E).card := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext; simp
  change Tendsto (fun N : ℕ => (({n : ℕ | n<N ∧ E n} : Set ℕ).ncard : ℝ) / (N:ℝ)) _ _
  simp_rw [cardEq]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have dp : (0:ℝ)<d := lt_trans (one_div_pos.mpr hε) hd
  filter_upwards [density_sieve E exclude d, eventually_ge_atTop 1] with N hb hN
  have Np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have b : (d:ℝ)*((range N).filter E).card ≤ N := by exact_mod_cast hb
  have small : 1/(d:ℝ) < ε := by
    rw [div_lt_iff₀ dp]; have := (div_lt_iff₀ hε).mp hd; linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ small
  rw [div_le_div_iff₀ Np dp]
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230596.main := by
  intro primes semis
  ext n
  change (0<n ∧ ¬ (∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2)) ↔ _
  constructor
  · rintro ⟨pos,bad⟩
    by_contra notmem
    have hx : ¬(n=1 ∨ n=2 ∨ n=4 ∨ n=7) := by simpa using notmem
    have hn : 100 ≤ n := by
      by_contra! small
      exact bad (small_inputs n pos small hx)
    have rough (p : ℕ) (hp : p.Prime) (hd : p ∣ 8*n-15 ∨ p ∣ 8*n+17) : n<p^2 := by
      by_contra! le
      have odd : p ≠ 2 := by
        rintro rfl
        obtain h|h := hd <;> omega
      exact bad (prime_families hp odd le hd)
    have L := rough_semiprime (m:=8*n-15) hn (by omega) (by omega)
      (fun p h hd => rough p h (Or.inl hd))
    have R := rough_semiprime (m:=8*n+17) hn (by omega) (by omega)
      (fun p h hd => rough p h (Or.inr hd))
    obtain l|l := L
    · obtain r|r := R
      · exact bad (primes n hn l r)
      · exact bad (semis n hn (Or.inr ⟨l,r⟩))
    · exact bad (semis n hn (Or.inl ⟨l,R⟩))
  · intro mem
    have hn : n=1 ∨ n=2 ∨ n=4 ∨ n=7 := by simpa using mem
    refine ⟨by omega, ?_⟩
    rintro ⟨x,y,z,p,t,hx,hy,hz,hs,ht,hp,h2,eq⟩
    exact excl n x y z p t hn hx hy hz hs ht hp h2 eq

end OMA.R_oeis_a230596_R2
