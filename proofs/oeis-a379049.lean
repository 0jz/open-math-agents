import OMAStatements.S_oeis_a379049

open Finset OMA.S_oeis_a379049
namespace OMA.A379049

noncomputable abbrev pAt (k : ℕ) := Nat.nth Nat.Prime k
noncomputable abbrev ev (k n : ℕ) := g (n+1) k n

@[simp] theorem g_zero_input (f k : ℕ) : g f k 0 = (1,1) := by
  cases f <;> simp [g]

theorem stable (n k f f' : ℕ) (hf : n < f) (hf' : n < f') : g f k n = g f' k n := by
  induction n using Nat.strong_induction_on generalizing k f f' with
  | h n ih =>
    cases f with
    | zero => omega
    | succ f =>
      cases f' with
      | zero => omega
      | succ f' =>
        by_cases hn : n = 0
        · simp [hn]
        have h₁ : n / 3 < n := by omega
        have h₂ : (n + 1) / 3 < n := by omega
        simp only [g, if_neg hn]
        rw [ih _ h₁ (k+1) f f' (by omega) (by omega), ih _ h₂ (k+1) f f' (by omega) (by omega)]

theorem ev_step (k n : ℕ) (hn : n ≠ 0) :
    ev k n = (if n % 3 = 0 then ev (k+1) (n/3)
      else if n % 3 = 1 then ((ev (k+1) (n/3)).1 * pAt k, (ev (k+1) (n/3)).2)
      else ((ev (k+1) ((n+1)/3)).1, (ev (k+1) ((n+1)/3)).2 * pAt k)) := by
  have h₁ : n/3 < n := by omega
  have h₂ : (n+1)/3 < n := by omega
  conv_lhs => simp only [ev, g, if_neg hn]
  rw [stable _ (k+1) n (n/3+1) h₁ (by omega), stable _ (k+1) n ((n+1)/3+1) h₂ (by omega)]

theorem ev_three (k n : ℕ) : ev k (3*n) = ev (k+1) n := by
  by_cases hn : n = 0
  · simp [ev, hn]
  rw [ev_step _ _ (by omega), if_pos (by omega), show 3*n/3 = n by omega]

theorem ev_plus (k n : ℕ) : ev k (3*n+1) = ((ev (k+1) n).1 * pAt k, (ev (k+1) n).2) := by
  rw [ev_step _ _ (by omega), if_neg (by omega), if_pos (by omega), show (3*n+1)/3 = n by omega]

theorem ev_minus (k n : ℕ) (hn : n ≠ 0) : ev k (3*n-1) = ((ev (k+1) n).1, (ev (k+1) n).2 * pAt k) := by
  rw [ev_step _ _ (by omega), if_neg (by omega), if_neg (by omega), show (3*n-1+1)/3 = n by omega]

theorem prepend (k n x y : ℕ) (hg : ev (k+1) n = (x,y)) (u v : Bool) (huv : ¬ (u = true ∧ v = true)) :
    ∃ m, ev k m = (x * (if u then pAt k else 1), y * (if v then pAt k else 1)) ∨
      ev k m = (y * (if v then pAt k else 1), x * (if u then pAt k else 1)) := by
  cases u <;> cases v
  · exact ⟨3*n, Or.inl (by simp [ev_three, hg])⟩
  · by_cases hn : n = 0
    · subst n
      have he : (1,1) = (x,y) := by simpa [ev] using hg
      rcases Prod.mk.inj he with ⟨rfl,rfl⟩
      exact ⟨1, Or.inr (by simpa [ev] using ev_plus k 0)⟩
    · exact ⟨3*n-1, Or.inl (by simp [ev_minus, hn, hg])⟩
  · exact ⟨3*n+1, Or.inl (by simp [ev_plus, hg])⟩
  · exact False.elim (huv ⟨rfl,rfl⟩)

noncomputable def digitProd (P : ℕ → Bool) (k l : ℕ) : ℕ :=
  ∏ i ∈ Ico k (k+l), if P i then pAt i else 1

theorem digitProd_succ (P : ℕ → Bool) (k l : ℕ) :
    digitProd P k (l+1) = digitProd P (k+1) l * (if P k then pAt k else 1) := by
  unfold digitProd
  rw [show k+(l+1) = k+1+l by omega]
  have h : Ico k (k+1+l) = insert k (Ico (k+1) (k+1+l)) := by
    ext i
    simp only [mem_Ico,mem_insert]
    omega
  rw [h, prod_insert (by simp), mul_comm]

theorem encode (P Q : ℕ → Bool) (hd : ∀ i, ¬ (P i = true ∧ Q i = true)) (k l : ℕ) :
    ∃ n, ev k n = (digitProd P k l,digitProd Q k l) ∨
      ev k n = (digitProd Q k l,digitProd P k l) := by
  induction l generalizing k with
  | zero => exact ⟨0, Or.inl (by simp [digitProd, ev])⟩
  | succ l ih =>
    obtain ⟨n, hn | hn⟩ := ih (k+1)
    · simpa only [digitProd_succ] using prepend k n _ _ hn (P k) (Q k) (hd k)
    · simpa only [digitProd_succ, or_comm] using prepend k n _ _ hn (Q k) (P k) (fun h => hd k ⟨h.2,h.1⟩)

theorem prime_infinite : Set.Infinite {p : ℕ | Nat.Prime p} := by
  apply Set.infinite_of_not_bddAbove
  intro h
  obtain ⟨b, hb⟩ := h
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (b+1)
  have hle : p ≤ b := hb hp
  omega

theorem digitProd_factors (a l : ℕ) (ha : Squarefree a)
    (hl : ∀ p ∈ a.primeFactors, Nat.count Nat.Prime p < l) :
    digitProd (fun i => decide (pAt i ∈ a.primeFactors)) 0 l = a := by
  unfold digitProd
  simp only [zero_add, decide_eq_true_eq]
  rw [← prod_filter]
  have he : ((Ico 0 l).filter (fun i => pAt i ∈ a.primeFactors)).image pAt = a.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    · intro hp
      have hn := Nat.nth_count (Nat.prime_of_mem_primeFactors hp)
      refine mem_image.mpr ⟨Nat.count Nat.Prime p, mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,hl p hp⟩, ?_⟩, hn⟩
      change Nat.nth Nat.Prime (Nat.count Nat.Prime p) ∈ a.primeFactors
      rwa [hn]
  calc
    _ = ∏ p ∈ ((Ico 0 l).filter (fun i => pAt i ∈ a.primeFactors)).image pAt, id p := by
      symm
      exact Finset.prod_image (f := id) (fun i _ j _ hij => Nat.nth_injective prime_infinite hij)
    _ = a := by rw [he]; exact Nat.prod_primeFactors_of_squarefree ha

theorem realize {x y : ℕ} (hx : Squarefree x) (hy : Squarefree y) (hxy : Nat.Coprime x y) :
    ∃ n, a n = x+y := by
  let P := fun i => decide (pAt i ∈ x.primeFactors)
  let Q := fun i => decide (pAt i ∈ y.primeFactors)
  let l := ((x.primeFactors ∪ y.primeFactors).image (Nat.count Nat.Prime)).sup id + 1
  have hl (p : ℕ) (hp : p ∈ x.primeFactors ∪ y.primeFactors) : Nat.count Nat.Prime p < l := by
    have h := Finset.le_sup (f := id) (mem_image_of_mem (Nat.count Nat.Prime) hp)
    exact Nat.lt_succ_of_le h
  have hP : digitProd P 0 l = x := digitProd_factors x l hx fun p hp => hl p (mem_union_left _ hp)
  have hQ : digitProd Q 0 l = y := digitProd_factors y l hy fun p hp => hl p (mem_union_right _ hp)
  have hd : ∀ i, ¬ (P i = true ∧ Q i = true) := by
    intro i h
    have h₁ : pAt i ∈ x.primeFactors := of_decide_eq_true h.1
    have h₂ : pAt i ∈ y.primeFactors := of_decide_eq_true h.2
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_, Nat.prime_of_mem_primeFactors h₁,
      Nat.dvd_of_mem_primeFactors h₁, Nat.dvd_of_mem_primeFactors h₂⟩) hxy
  obtain ⟨n, hn | hn⟩ := encode P Q hd 0 l <;>
    exact ⟨n, by unfold a; change (ev 0 n).1 + (ev 0 n).2 = _; rw [hn,hP,hQ] <;> exact add_comm _ _⟩

def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => if n < d*d then true else (n % (d*d) != 0) && trial n (d+1) k

theorem trial_sound {n d k p : ℕ} (ht : trial n d k = true) (hd : d ≤ p) (hk : p < d+k) (hp : p*p ≤ n) : ¬ p*p ∣ n := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have hd' : d*d ≤ n := (Nat.mul_le_mul hd hd).trans hp
    simp only [trial, if_neg (not_lt_of_ge hd'), Bool.and_eq_true, bne_iff_ne] at ht
    by_cases h : p = d
    · subst p
      exact fun hh => ht.1 (Nat.mod_eq_zero_of_dvd hh)
    · exact ih ht.2 (by omega) (by omega)

theorem trial_sf {n : ℕ} (hn : 0 < n) (hm : n ≤ 32768) (ht : trial n 2 256 = true) : Squarefree n := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd => ?_
  have h := Nat.le_of_dvd hn hd
  have h' : p < 258 := by
    by_contra! hh
    have := Nat.mul_le_mul hh hh
    omega
  exact trial_sound ht hp.two_le h' h hd

def test (n : ℕ) : Bool := (List.range 24).any fun i =>
  let a := i + 1
  let b := n - a
  a < n && (a.gcd b == 1) && trial a 2 256 && trial b 2 256

def testBlock (start : ℕ) : Bool := (List.range 512).all fun i => if start+i < 2 then true else test (start+i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem testBlocks : ∀ j : Fin 40, testBlock (512 * j.val) = true := by decide +kernel

theorem small (n : ℕ) (hn : 1 < n) (hm : n < 20480) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree a ∧ Squarefree b ∧ Nat.Coprime a b ∧ a + b = n := by
  have hh := testBlocks ⟨n / 512, by omega⟩
  have ht := List.all_eq_true.mp hh (n % 512) (List.mem_range.mpr (by omega))
  have hsplit : 512 * (n / 512) + n % 512 = n := by omega
  rw [hsplit, if_neg (by omega)] at ht
  obtain ⟨i, hi, hh⟩ := List.any_eq_true.mp ht
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hla, hc⟩, ha⟩, hb⟩ := hh
  exact ⟨i+1, n-(i+1), by omega, by omega, trial_sf (by omega) (by omega) ha,
    trial_sf (by omega) (by omega) hb, hc, by omega⟩

def sift (s : Finset ℕ) (m : ℕ) : Finset ℕ := (Icc 1 m).filter fun a => ∀ p ∈ s, ¬ p ∣ a

theorem mem_sift {s : Finset ℕ} {m a : ℕ} : a ∈ sift s m ↔ 1 ≤ a ∧ a ≤ m ∧ ∀ p ∈ s, ¬ p ∣ a := by
  simp [sift, and_assoc]

theorem sift_dvd_card (s : Finset ℕ) (m q : ℕ) (hq : 0 < q)
    (h : ∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ q) :
    #((sift s m).filter (q ∣ ·)) = #(sift s (m / q)) := by
  symm
  refine Finset.card_bij (fun x _ => q * x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx1, hxm, hx⟩ := mem_sift.mp hx
    refine mem_filter.mpr ⟨mem_sift.mpr ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hq.ne' (by omega)), ?_, ?_⟩, dvd_mul_right _ _⟩
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq).mp hxm
    · intro p hp hh
      exact ((h p hp).1.dvd_mul.mp hh).elim (h p hp).2 (hx p hp)
  · intro x hx y hy he
    exact Nat.eq_of_mul_eq_mul_left hq he
  · intro y hy
    obtain ⟨hy, k, rfl⟩ := mem_filter.mp hy
    obtain ⟨h1, hm, hy⟩ := mem_sift.mp hy
    refine ⟨k, mem_sift.mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · by_contra! hh
      have : k = 0 := by omega
      simp_all
    · exact (Nat.le_div_iff_mul_le hq).mpr (by simpa [mul_comm] using hm)
    · intro p hp hd
      exact hy p hp (dvd_mul_of_dvd_right hd q)

theorem sift_insert (s : Finset ℕ) (m p : ℕ) (hp : Nat.Prime p) (hs : ∀ q ∈ s, Nat.Prime q)
    (hps : p ∉ s) : #(sift (insert p s) m) + #(sift s (m/p)) = #(sift s m) := by
  rw [← sift_dvd_card s m p hp.pos (fun q hq => ⟨hs q hq, fun h => hps ((hp.eq_one_or_self_of_dvd q h).resolve_left (hs q hq).ne_one ▸ hq)⟩)]
  have he : sift (insert p s) m = (sift s m).filter (fun a => ¬ p ∣ a) := by
    ext a
    simp only [mem_sift, mem_filter, mem_insert]
    aesop
  rw [he, add_comm]
  exact Finset.card_filter_add_card_filter_not _

def density (s : Finset ℕ) : ℚ := ∏ p ∈ s, (1-(p : ℚ)⁻¹)

theorem density_nonneg {s : Finset ℕ} (hs : ∀ p ∈ s, 1 ≤ p) : 0 ≤ density s := by
  apply prod_nonneg
  intro p hp
  have hh : (1:ℚ) ≤ p := by exact_mod_cast hs p hp
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hh)

def errU (s : Finset ℕ) : ℚ := if s = ∅ then 0 else (2:ℚ)^s.card / 2

def errL (s : Finset ℕ) : ℚ := if s = ∅ then 1 else (2:ℚ)^s.card / 2

theorem approx (s : Finset ℕ) (m : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (#(sift s m) : ℚ) ≤ density s * m + errU s ∧
    density s * ((m : ℚ)+1) ≤ #(sift s m) + errL s := by
  induction s using Finset.induction generalizing m with
  | empty => simp [sift, density, errU, errL, Nat.card_Icc]
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hd := density_nonneg (fun q hq => (hs' q hq).one_lt.le)
    have hcard := sift_insert s m p hp hs' hps
    have hcardQ : (#(sift (insert p s) m) : ℚ) + #(sift s (m/p)) = #(sift s m) := by exact_mod_cast hcard
    obtain ⟨hU,hL⟩ := ih m hs'
    obtain ⟨hU',hL'⟩ := ih (m/p) hs'
    have hpQ : (0:ℚ) < p := by exact_mod_cast hp.pos
    have hdiv : ((m/p:ℕ):ℚ) ≤ (m:ℚ)/p := (le_div_iff₀ hpQ).mpr (by exact_mod_cast Nat.div_mul_le_self m p)
    have hdiv' : (m:ℚ)/p ≤ ((m/p:ℕ):ℚ)+1 := (div_le_iff₀ hpQ).mpr (by
      have hh : m ≤ (m/p+1)*p := by simpa [mul_comm] using (Nat.lt_mul_div_succ m hp.pos).le
      exact_mod_cast hh)
    have hA := mul_le_mul_of_nonneg_left hdiv hd
    have hB := mul_le_mul_of_nonneg_left hdiv' hd
    have hC : 0 ≤ density s * (p:ℚ)⁻¹ := mul_nonneg hd (by positivity)
    have herr : errU (insert p s) = errU s + errL s ∧ errL (insert p s) = errU s + errL s := by
      by_cases he : s = ∅
      · simp [he, errU, errL]
      · simp [errU, errL, he, card_insert_of_notMem hps, pow_succ]
    rw [density, prod_insert hps, herr.1, herr.2]
    simp only [density] at hA hB hC hU hL hU' hL'
    rw [div_eq_mul_inv] at hA hB
    constructor <;> linarith only [hA,hB,hC,hcardQ,hU,hL,hU',hL']

theorem density_lower (s : Finset ℕ) (c : ℕ) (hc : 0 < c) (hs : ∀ p ∈ s, c+1 ≤ p) :
    (c:ℚ) / (s.card+c : ℕ) ≤ density s := by
  induction s using Finset.induction_on_max with
  | empty => simp [density, hc.ne']
  | insert p s hmax ih =>
    have hps : p ∉ s := fun hp => (lt_irrefl p) (hmax p hp)
    have hcard : s.card ≤ p-(c+1) := by
      simpa [Nat.card_Ico] using card_le_card (show s ⊆ Ico (c+1) p from
        fun q hq => mem_Ico.mpr ⟨hs q (mem_insert_of_mem hq), hmax q hq⟩)
    have hp := hs p (mem_insert_self _ _)
    have hbound : s.card+c+1 ≤ p := by omega
    have ih' := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hpos : (0:ℚ) < (s.card:ℚ)+c := by positivity
    have hpinv : (p:ℚ)⁻¹ ≤ ((s.card:ℚ)+c+1)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast hbound
    have hfac : ((s.card:ℚ)+c)/((s.card:ℚ)+c+1) ≤ 1-(p:ℚ)⁻¹ := by
      calc
        _ = 1-((s.card:ℚ)+c+1)⁻¹ := by field_simp; ring
        _ ≤ _ := by linarith
    have hn : 0 ≤ 1-(p:ℚ)⁻¹ := hfac.trans' (by positivity)
    rw [density, prod_insert hps, card_insert_of_notMem hps]
    push_cast at ih' ⊢
    change _ ≤ (1-(p:ℚ)⁻¹) * density s
    calc
      _ = (((s.card:ℚ)+c)/((s.card:ℚ)+c+1))*((c:ℚ)/((s.card:ℚ)+c)) := by field_simp; ring
      _ ≤ _ := mul_le_mul hfac ih' (by positivity) hn

def w (p : ℕ) : ℚ := (1:ℚ)/(p:ℚ)^2

theorem oddPrime {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 2) : p % 2 = 1 := by
  have hh : ¬ 2 ∣ p := fun hd => h ((hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
  rw [Nat.dvd_iff_mod_eq_zero] at hh
  omega

theorem primeCard (s : Finset ℕ) (L : ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p < 2*L+1) : s.card ≤ L := by
  have hL : s.card ≤ (range L).card := by
    refine card_le_card_of_injOn (fun p => if p = 2 then 0 else p/2) ?_ ?_
    · intro p hp
      obtain ⟨hp', hlt⟩ := hs p hp
      have htwo := hp'.two_le
      apply mem_range.mpr
      change (if p = 2 then 0 else p/2) < L
      split_ifs with hh
      · omega
      · have := oddPrime hp' hh
        omega
    · intro p hp q hq he
      obtain ⟨hp', _⟩ := hs p hp
      obtain ⟨hq', _⟩ := hs q hq
      have hp2 := hp'.two_le
      have hq2 := hq'.two_le
      by_cases h1 : p = 2 <;> by_cases h2 : q = 2 <;> simp [h1,h2] at he
      all_goals first | omega | have h3 := oddPrime hp' h1; have h4 := oddPrime hq' h2; omega
  simpa using hL

theorem telesc (L K : ℕ) (hL : 0 < L) (hLK : L ≤ K) :
    ∑ i ∈ Ico L K, w (2*i+1) ≤ 1/(4*(L:ℚ)) - 1/(4*(K:ℚ)) := by
  induction K, hLK using Nat.le_induction with
  | base => simp
  | succ K hLK ih =>
    have hK : (0:ℚ) < K := by exact_mod_cast (show 0 < K by omega)
    rw [sum_Ico_succ_top hLK]
    have hh : w (2*K+1) ≤ 1/(4*(K:ℚ)) - 1/(4*((K:ℚ)+1)) := by
      simp only [w, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
      nlinarith
    push_cast
    linarith

theorem tail (s : Finset ℕ) (L : ℕ) (hL : 0 < L)
    (hs : ∀ p ∈ s, p % 2 = 1 ∧ 2*L+1 ≤ p) : ∑ p ∈ s, w p ≤ 1/(4*(L:ℚ)) := by
  let K := s.sup id + L + 1
  have hLK : L ≤ K := by dsimp [K]; omega
  have hsub : s ⊆ (Ico L K).image (fun i => 2*i+1) := by
    intro p hp
    have hpk : p ≤ s.sup id := Finset.le_sup (f := id) hp
    have hh := hs p hp
    refine mem_image.mpr ⟨p/2, mem_Ico.mpr ⟨by omega, by dsimp [K]; omega⟩, by omega⟩
  calc
    _ ≤ ∑ p ∈ (Ico L K).image (fun i => 2*i+1), w p := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold w; positivity)
    _ = ∑ i ∈ Ico L K, w (2*i+1) := sum_image (by intro a ha b hb h; change 2*a+1 = 2*b+1 at h; omega)
    _ ≤ _ := (telesc L K hL hLK).trans (sub_le_self _ (by positivity))

def basePrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}

theorem mem_basePrimes {p : ℕ} (hp : Nat.Prime p) (h : p < 49) : p ∈ basePrimes := by
  interval_cases p <;> first | contradiction | norm_num [basePrimes] at hp ⊢

theorem numeric_primes : (∑ p ∈ basePrimes, w p) + 1/(4*(24:ℚ)) ≤ 23/50 := by
  norm_num [basePrimes, w, Finset.sum_insert]

theorem all_weights (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : ∑ p ∈ s, w p ≤ 23/50 := by
  let lo := s.filter (· < 49)
  let hi := s.filter (fun p => ¬ p < 49)
  have hlo : lo ⊆ basePrimes := fun p hp => mem_basePrimes (hs p (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have hhi : ∑ p ∈ hi, w p ≤ 1/(4*(24:ℚ)) := tail hi 24 (by decide) (by
    intro p hp
    have ⟨hm, hh⟩ := mem_filter.mp hp
    exact ⟨oddPrime (hs p hm) (by omega), by omega⟩)
  rw [← sum_filter_add_sum_filter_not s (· < 49)]
  exact (add_le_add (sum_le_sum_of_subset_of_nonneg hlo (fun _ _ _ => by unfold w; positivity)) hhi).trans numeric_primes

theorem weights_except (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) {q : ℕ} (hq : Nat.Prime q)
    (hqs : q ∉ s) : (∑ p ∈ s, w p) + w q ≤ 23/50 := by
  have h := all_weights (insert q s) (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hq
    · exact hs p hp)
  simpa [sum_insert hqs, add_comm] using h

theorem mem_candidates {n a : ℕ} (hn : 1 < n) :
    a ∈ sift n.primeFactors n ↔ 0 < a ∧ a < n ∧ Nat.Coprime n a := by
  rw [mem_sift]
  have he : (∀ p ∈ n.primeFactors, ¬ p ∣ a) ↔ Nat.Coprime n a := by
    constructor
    · intro h
      exact Nat.coprime_of_dvd fun p hp hd => h p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)
    · intro h p hp hpa
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, Nat.prime_of_mem_primeFactors hp,
        Nat.dvd_of_mem_primeFactors hp, hpa⟩) h
  rw [he]
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨by omega, lt_of_le_of_ne hb ?_, hc⟩
    intro heq
    subst a
    simp [show n ≠ 1 by omega] at hc
  · rintro ⟨ha,hb,hc⟩
    exact ⟨by omega,hb.le,hc⟩

theorem candidates_card {n : ℕ} (hn : 1 < n) : #(sift n.primeFactors n) = n.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  rw [mem_candidates hn, mem_filter, mem_range]
  constructor
  · exact fun h => ⟨h.2.1,h.2.2⟩
  · rintro ⟨h1,h2⟩
    refine ⟨?_,h1,h2⟩
    by_contra! hh
    have : a = 0 := by omega
    subst a
    simp [show n ≠ 1 by omega] at h2

def badPrimes (n : ℕ) : Finset ℕ := (range (n+1)).filter fun p => Nat.Prime p ∧ ¬ p ∣ n

theorem avoid_bad {n : ℕ} (hn : 1 < n) (hb :
    2 * ∑ p ∈ badPrimes n, #((sift n.primeFactors n).filter (fun a => p*p ∣ a)) < #(sift n.primeFactors n)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree a ∧ Squarefree b ∧ Nat.Coprime a b ∧ a + b = n := by
  let S := sift n.primeFactors n
  let B := (badPrimes n).biUnion fun p => S.filter (fun a => p*p ∣ a)
  let allBad := B ∪ B.image (n-·)
  have hB : B.card ≤ ∑ p ∈ badPrimes n, #(S.filter (fun a => p*p ∣ a)) := card_biUnion_le
  have hAB : allBad.card < S.card := calc
    _ ≤ B.card + (B.image (n-·)).card := card_union_le _ _
    _ ≤ 2*B.card := by have := card_image_le (s := B) (f := (n-·)); omega
    _ < _ := (Nat.mul_le_mul_left _ hB).trans_lt hb
  have hsf {a : ℕ} (ha : a ∈ S) (haB : a ∉ B) : Squarefree a := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpa => ?_
    have ⟨ha0, han, hc⟩ := mem_candidates hn |>.mp ha
    have hpd : p ∣ a := dvd_trans (dvd_mul_right _ _) hpa
    have hpnd : ¬ p ∣ n := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h,hpd⟩) hc
    have hpn := Nat.le_of_dvd ha0 hpd
    exact haB (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpnd⟩, mem_filter.mpr ⟨ha,hpa⟩⟩)
  obtain ⟨a,ha,haB⟩ := exists_mem_notMem_of_card_lt_card hAB
  have ⟨ha0, han, hc⟩ := mem_candidates hn |>.mp ha
  have hsum : a + (n-a) = n := by omega
  have hcop : Nat.Coprime a (n-a) := Nat.coprime_of_dvd fun p hp hd hh =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hsum ▸ dvd_add hd hh,hd⟩) hc
  have hbS : n-a ∈ S := (mem_candidates hn).mpr ⟨by omega, by omega, by
    rw [← hsum]
    simpa using hcop⟩
  refine ⟨a, n-a, ha0, by omega, hsf ha (fun h => haB (mem_union_left _ h)), hsf hbS ?_, hcop, hsum⟩
  intro hh
  exact haB (mem_union_right _ (mem_image.mpr ⟨n-a, hh, by omega⟩))

theorem sieve_bound (n L : ℕ) (hL : 0 < L) (R : ℚ) (hR : ∑ p ∈ badPrimes n, w p ≤ R) :
    (∑ p ∈ badPrimes n, (#((sift n.primeFactors n).filter (fun a => p*p ∣ a)) : ℚ)) ≤
    (density n.primeFactors * n)*R + (L:ℚ)*2^n.primeFactors.card/2 + n/(4*(L:ℚ)) := by
  let s := n.primeFactors
  let lo := (badPrimes n).filter (· < 2*L+1)
  let hi := (badPrimes n).filter (fun p => ¬ p < 2*L+1)
  let f := fun p => (#((sift s n).filter (fun a => p*p ∣ a)) : ℚ)
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hd := density_nonneg (fun p hp => (hs p hp).one_lt.le)
  have hpn : ∀ p ∈ badPrimes n, Nat.Prime p ∧ ¬ p ∣ n := fun p hp => (mem_filter.mp hp).2
  have hcount {p : ℕ} (hp : p ∈ badPrimes n) : f p = (#(sift s (n/(p*p))) : ℚ) ∧ ((n/(p*p):ℕ):ℚ) ≤ n*w p := by
    obtain ⟨hprime, hnd⟩ := hpn p hp
    have hpQ : (0:ℚ) < p := by exact_mod_cast hprime.pos
    constructor
    · dsimp [f]
      congr 1
      apply sift_dvd_card s n (p*p) (Nat.mul_pos hprime.pos hprime.pos)
      intro q hq
      refine ⟨hs q hq, fun hh => hnd ?_⟩
      have hqp : q ∣ p := ((hs q hq).dvd_mul.mp hh).elim id id
      have he := (hprime.eq_one_or_self_of_dvd q hqp).resolve_left (hs q hq).ne_one
      exact he ▸ Nat.dvd_of_mem_primeFactors hq
    · have hq : (0:ℚ) < (p:ℚ)^2 := by positivity
      have hh : (((n/(p*p):ℕ):ℚ)*(p:ℚ)^2) ≤ n := by
        rw [sq]
        exact_mod_cast Nat.div_mul_le_self n (p*p)
      unfold w
      rw [← div_eq_mul_one_div]
      exact (le_div_iff₀ hq).mpr hh
  have hlo : ∑ p ∈ lo, f p ≤ (density s*n)*(∑ p ∈ lo, w p) + (L:ℚ)*2^s.card/2 := by
    have hcl : (lo.card:ℚ) ≤ L := by
      exact_mod_cast primeCard lo L (fun p hp => ⟨(hpn p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
    calc
      _ ≤ ∑ p ∈ lo, ((density s*n)*w p + (2:ℚ)^s.card/2) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h1,h2⟩ := hcount (mem_filter.mp hp).1
        have hE : errU s ≤ (2:ℚ)^s.card/2 := by
          unfold errU
          split_ifs <;> first | exact le_rfl | positivity
        have h3 := mul_le_mul_of_nonneg_left h2 hd
        rw [h1]
        have h4 := (approx s (n/(p*p)) hs).1
        rw [mul_assoc]
        linarith only [h3,h4,hE]
      _ = (density s*n)*(∑ p ∈ lo, w p) + (lo.card:ℚ)*2^s.card/2 := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by gcongr
  have hhi : ∑ p ∈ hi, f p ≤ n/(4*(L:ℚ)) := by
    have htail := tail hi L hL (by
      intro p hp
      obtain ⟨hm,hge⟩ := mem_filter.mp hp
      exact ⟨oddPrime (hpn p hm).1 (by omega), by omega⟩)
    calc
      _ ≤ ∑ p ∈ hi, (n:ℚ)*w p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h1,h2⟩ := hcount (mem_filter.mp hp).1
        rw [h1]
        refine le_trans ?_ h2
        exact_mod_cast (show #(sift s (n/(p*p))) ≤ n/(p*p) from by
          unfold sift
          exact (card_filter_le _ _).trans (by simp [Nat.card_Icc]))
      _ = (n:ℚ)*(∑ p ∈ hi, w p) := by rw [mul_sum]
      _ ≤ _ := by rw [div_eq_mul_one_div]; gcongr
  have hlw : ∑ p ∈ lo, w p ≤ R :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold w; positivity)).trans hR
  change ∑ p ∈ badPrimes n, f p ≤ _
  rw [← sum_filter_add_sum_filter_not (badPrimes n) (· < 2*L+1) f]
  have hmul := mul_le_mul_of_nonneg_left hlw (show 0 ≤ density s * (n:ℚ) from mul_nonneg hd (by positivity))
  linarith only [hlo,hhi,hmul]

theorem budget (n c C l : ℕ) (hn : 1 < n) (hc : 0 < c) (hC : 0 < C) (hl : 0 < l)
    (R : ℚ) (hR : ∑ p ∈ badPrimes n, w p ≤ R) (hR' : 0 ≤ 1-2*R)
    (hnum : 1/(2*(l:ℚ)) + (l:ℚ)/C < (1-2*R)*c)
    (hmin : ∀ p ∈ n.primeFactors, c+1 ≤ p)
    (hthreshold : C*(n.primeFactors.card+c)^2*2^n.primeFactors.card ≤ n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree a ∧ Squarefree b ∧ Nat.Coprime a b ∧ a + b = n := by
  let k := n.primeFactors.card
  let L := l*(k+c)
  let d : ℚ := (k:ℚ)+c
  have hd : 0 < d := by dsimp [d]; positivity
  have hlQ : (0:ℚ) < l := by exact_mod_cast hl
  have hCQ : (0:ℚ) < C := by exact_mod_cast hC
  have hL : 0 < L := by dsimp [L]; positivity
  have hLQ : (L:ℚ) = (l:ℚ)*d := by simp [L, d]
  have hT : (C:ℚ)*d^2*2^k ≤ n := by dsimp [d, k]; exact_mod_cast hthreshold
  have hE : (L:ℚ)*2^k ≤ ((l:ℚ)/C)*((n:ℚ)/d) := by
    rw [hLQ, ← mul_div_assoc]
    apply (le_div_iff₀ hd).2
    have hh := mul_le_mul_of_nonneg_left hT (show 0 ≤ (l:ℚ)/C by positivity)
    convert hh using 1 <;> field_simp
  have ht : (n:ℚ)/(2*(L:ℚ)) = (1/(2*(l:ℚ)))*((n:ℚ)/d) := by
    rw [hLQ]
    field_simp
  have hD : (c:ℚ)/d ≤ density n.primeFactors := by
    simpa [d, k] using density_lower n.primeFactors c hc hmin
  have hDN := mul_le_mul_of_nonneg_right hD (show 0 ≤ (n:ℚ) by positivity)
  have hDN' := mul_le_mul_of_nonneg_left hDN hR'
  have hNQ : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh := mul_lt_mul_of_pos_right hnum (show 0 < (n:ℚ)/d by positivity)
  have hbudget : (L:ℚ)*2^k + (n:ℚ)/(2*(L:ℚ)) < (1-2*R)*(density n.primeFactors*n) := by
    rw [ht]
    rw [div_eq_mul_inv (c:ℚ) d] at hDN'
    rw [div_eq_mul_inv (n:ℚ) d] at hE hh ⊢
    linarith only [hE,hh,hDN']
  have hbound := sieve_bound n L hL R hR
  have hcast : (#(sift n.primeFactors n):ℚ) = density n.primeFactors*n := by
    rw [candidates_card hn, Nat.totient_eq_mul_prod_factors, density, mul_comm]
  apply avoid_bad hn
  have hfinal : 2 * (∑ p ∈ badPrimes n, (#((sift n.primeFactors n).filter (fun a => p*p ∣ a)) : ℚ)) < (#(sift n.primeFactors n):ℚ) := by
    rw [hcast]
    have he : (2:ℚ)*((n:ℚ)/(4*(L:ℚ))) = (n:ℚ)/(2*(L:ℚ)) := by ring
    change _ + (n:ℚ)/(2*(L:ℚ)) < _ at hbudget
    linarith only [hbound,hbudget,he]
  exact_mod_cast hfinal

theorem product_lower (T s : Finset ℕ) (M : ℕ) (hcard : T.card ≤ s.card)
    (hT : ∀ p ∈ T, p ≤ M) (hs : ∀ p ∈ s, p ∉ T → M ≤ p) :
    (∏ p ∈ T, p) * M^(s.card-T.card) ≤ ∏ p ∈ s, p := by
  have h1 : (∏ p ∈ T \ s, p) ≤ M^(T \ s).card := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => hT p (mem_sdiff.mp hp).1
  have h2 : M^(s \ T).card ≤ (∏ p ∈ s \ T, p) := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => hs p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have hT' : (∏ p ∈ T \ s, p) * (∏ p ∈ T ∩ s, p) = ∏ p ∈ T, p := by
    rw [← prod_union (by simp [disjoint_left]; aesop), sdiff_union_inter]
  have hs' : (∏ p ∈ s \ T, p) * (∏ p ∈ T ∩ s, p) = ∏ p ∈ s, p := by
    rw [inter_comm, ← prod_union (by simp [disjoint_left]; aesop), sdiff_union_inter]
  have hc : (T \ s).card + (s.card-T.card) = (s \ T).card := by
    have ha := card_sdiff_add_card_inter T s
    have hb := card_sdiff_add_card_inter s T
    rw [inter_comm s T] at hb
    omega
  rw [← hT', ← hs']
  calc
    _ = ((∏ p ∈ T \ s, p) * M^(s.card-T.card)) * (∏ p ∈ T ∩ s, p) := by ring
    _ ≤ _ := by
      gcongr
      calc
        _ ≤ M^(T \ s).card * M^(s.card-T.card) := Nat.mul_le_mul_right _ h1
        _ = M^(s \ T).card := by rw [← pow_add, hc]
        _ ≤ _ := h2

theorem grow (x d : ℕ) (hx : 3 ≤ x) : (x+d)^2 ≤ x^2 * 2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : (x+d+1)^2 ≤ (x+d)^2 * 2 := by
      have he : (3:ℤ) ≤ (x:ℤ)+(d:ℤ) := by exact_mod_cast (show 3 ≤ x+d by omega)
      have hz : ((x:ℤ)+d+1)^2 ≤ ((x:ℤ)+d)^2 * 2 := by nlinarith [sq_nonneg ((x:ℤ)+d-3)]
      exact_mod_cast hz
    calc
      _ ≤ (x+d)^2 * 2 := h
      _ ≤ x^2 * 2^d * 2 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ (2:ℕ), mul_assoc]

theorem threshold (n c C : ℕ) (T : Finset ℕ) (M : ℕ) (hn : 0 < n)
    (hM : 4 ≤ M) (hc : 3 ≤ T.card+c)
    (hT : ∀ p ∈ T, p ≤ M) (hs : ∀ p ∈ n.primeFactors, p ∉ T → M ≤ p)
    (hbig : C*(T.card+c)^2*2^T.card < ∏ p ∈ T, p)
    (hsmall : ∀ k < T.card, C*(k+c)^2*2^k ≤ n) :
    C*(n.primeFactors.card+c)^2*2^n.primeFactors.card ≤ n := by
  let s := n.primeFactors
  change C*(s.card+c)^2*2^s.card ≤ n
  by_cases h : s.card < T.card
  · exact hsmall _ h
  have hle : T.card ≤ s.card := by omega
  let d := s.card-T.card
  have he : s.card = T.card+d := by dsimp [d]; omega
  have ht := product_lower T s M hle hT hs
  calc
    _ = C*(T.card+c+d)^2*2^(T.card+d) := by rw [he]; ring_nf
    _ ≤ C*((T.card+c)^2*2^d)*2^(T.card+d) := by gcongr; exact grow _ _ hc
    _ = (C*(T.card+c)^2*2^T.card)*4^d := by
      rw [pow_add, show (4:ℕ)^d = 2^d*2^d by rw [← mul_pow]; rfl]
      ring
    _ ≤ (∏ p ∈ T, p)*M^d := by gcongr
    _ ≤ ∏ p ∈ s, p := ht
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)

theorem threshold_even (n : ℕ) (hn : 20480 ≤ n) :
    8*(n.primeFactors.card+1)^2*2^n.primeFactors.card ≤ n := by
  refine threshold n 1 8 {2,3,5,7,11,13} 13 (by omega) (by decide) (by decide) (by decide) ?_ (by decide) ?_
  · intro p hp ht
    by_contra! hh
    have hpr := Nat.prime_of_mem_primeFactors hp
    interval_cases p <;> contradiction
  · intro k hk
    have hh : k < 6 := by simpa using hk
    interval_cases k <;> omega

theorem threshold_odd3 (n : ℕ) (hn : 20480 ≤ n) (h2 : ¬ 2 ∣ n) :
    8*(n.primeFactors.card+2)^2*2^n.primeFactors.card ≤ n := by
  refine threshold n 2 8 {3,5,7,11,13} 13 (by omega) (by decide) (by decide) (by decide) ?_ (by decide) ?_
  · intro p hp ht
    by_contra! hh
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    interval_cases p <;> contradiction
  · intro k hk
    have hh : k < 5 := by simpa using hk
    interval_cases k <;> omega

theorem threshold_odd (n : ℕ) (hn : 20480 ≤ n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    20*(n.primeFactors.card+4)^2*2^n.primeFactors.card ≤ n := by
  refine threshold n 4 20 {5,7,11,13,17} 17 (by omega) (by decide) (by decide) (by decide) ?_ (by decide) ?_
  · intro p hp ht
    by_contra! hh
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    interval_cases p <;> contradiction
  · intro k hk
    have hh : k < 5 := by simpa using hk
    interval_cases k <;> omega

theorem decomposition (n : ℕ) (hn : 1 < n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree a ∧ Squarefree b ∧ Nat.Coprime a b ∧ a + b = n := by
  by_cases hm : n < 20480
  · exact small n hn hm
  have hb : ∀ p ∈ badPrimes n, Nat.Prime p := fun p hp => (mem_filter.mp hp).2.1
  by_cases h2 : 2 ∣ n
  · refine budget n 1 8 2 hn (by decide) (by decide) (by decide) (21/100) ?_ (by norm_num) (by norm_num) ?_ (threshold_even n (by omega))
    · have h := weights_except (badPrimes n) hb Nat.prime_two (fun h => (mem_filter.mp h).2.2 h2)
      rw [show w 2 = (1:ℚ)/4 by norm_num [w]] at h
      linarith only [h]
    · exact fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  by_cases h3 : 3 ∣ n
  · refine budget n 2 8 2 hn (by decide) (by decide) (by decide) (23/50-1/9) ?_ (by norm_num) (by norm_num) ?_ (threshold_odd3 n (by omega) h2)
    · have h := weights_except (badPrimes n) hb Nat.prime_three (fun h => (mem_filter.mp h).2.2 h3)
      rw [show w 3 = (1:ℚ)/9 by norm_num [w]] at h
      linarith only [h]
    · intro p hp
      have hpr := (Nat.prime_of_mem_primeFactors hp).two_le
      have hpd := Nat.dvd_of_mem_primeFactors hp
      by_contra! h
      interval_cases p <;> contradiction
  · refine budget n 4 20 3 hn (by decide) (by decide) (by decide) (23/50)
      (all_weights _ hb) (by norm_num) (by norm_num) ?_ (threshold_odd n (by omega) h2 h3)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    by_contra! h
    interval_cases p <;> contradiction

end OMA.A379049

theorem OMA.solution : type_of% @OMA.S_oeis_a379049.main := by
  intro m hm
  obtain ⟨x, y, _, _, hx, hy, hxy, hsum⟩ := OMA.A379049.decomposition m (by omega)
  rw [← hsum]
  exact OMA.A379049.realize hx hy hxy
