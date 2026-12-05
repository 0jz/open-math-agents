import OMAStatements.S_oeis_a065204

namespace OMA.S_oeis_a065204

noncomputable def pref (k : ℕ) := terms (k+2)
noncomputable def a (k : ℕ) := ekg (k+2)
lemma a0 : a 0 = 2 := rfl

lemma next_eq (k : ℕ) : a (k+1) = sInf {x : ℕ | 0 < x ∧ x ∉ pref k ∧ 1 < Nat.gcd x (a k)} := by
  change (terms (k+3)).headD 0 = _
  rw [terms]
  rfl

lemma prefix_succ (k : ℕ) : pref (k+1) = a (k+1) :: pref k := by
  change terms (k+3) = _
  rw [terms, next_eq]
  rfl

lemma mem_prefix (x k : ℕ) : x ∈ pref k ↔ x = 1 ∨ ∃ j ≤ k, a j = x := by
  induction k with
  | zero => simp [pref, terms, a0, eq_comm, or_comm]
  | succ k ih =>
    rw [prefix_succ, List.mem_cons, ih]
    constructor
    · rintro (h|h|⟨j,hj,he⟩)
      · exact Or.inr ⟨k+1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, he⟩
    · rintro (h|⟨j,hj,he⟩)
      · exact Or.inr (Or.inl h)
      · by_cases h : j = k+1
        · exact Or.inl (by simpa [h] using he.symm)
        · exact Or.inr (Or.inr ⟨j, by omega, he⟩)

lemma gcd_gt {q x y : ℕ} (hq : 1 < q) (hx : q ∣ x) (hy : q ∣ y) (hpos : 0 < x) : 1 < Nat.gcd x y := by
  by_contra! h
  have hh := Nat.dvd_gcd hx hy
  have hh' := Nat.gcd_pos_of_pos_left y hpos
  have he : Nat.gcd x y = 1 := by omega
  rw [he] at hh
  have := Nat.dvd_one.mp hh
  omega

lemma mul_candidate {k : ℕ} (h : 1 < a k) :
    {x : ℕ | 0 < x ∧ x ∉ pref k ∧ 1 < Nat.gcd x (a k)}.Nonempty := by
  let M := (pref k).sum + 1
  have hM : 0 < M := by dsimp [M]; omega
  have hpos := Nat.mul_pos hM (show 0 < a k by omega)
  refine ⟨M * a k, hpos, ?_, gcd_gt h (dvd_mul_left _ _) (dvd_refl _) hpos⟩
  intro hm
  have hl : M * a k ≤ (pref k).sum := List.le_sum_of_mem hm
  have hle := Nat.mul_le_mul_left M (show 1 ≤ a k by omega)
  dsimp [M] at *
  simp only [Nat.mul_one] at hle
  omega

lemma next_data (k : ℕ) : 1 < a k ∧ 0 < a (k+1) ∧ a (k+1) ∉ pref k ∧
    1 < Nat.gcd (a (k+1)) (a k) := by
  induction k with
  | zero =>
    have hk : 1 < a 0 := by rw [a0]; decide
    exact ⟨hk, next_eq 0 ▸ Nat.sInf_mem (mul_candidate hk)⟩
  | succ k ih =>
    have hh : 1 < a (k+1) := by
      have h1 : 1 ∈ pref k := (mem_prefix 1 k).2 (Or.inl rfl)
      have hn : a (k+1) ≠ 1 := by
        intro he
        exact ih.2.2.1 (by rw [he]; exact h1)
      have := ih.2.1
      omega
    exact ⟨hh, (next_eq (k+1)).symm ▸ Nat.sInf_mem (mul_candidate hh)⟩

lemma a_gt (k : ℕ) : 1 < a k := (next_data k).1

lemma greedy {k x : ℕ} (hx : 1 < x) (hu : ∀ j ≤ k, a j ≠ x)
    (hg : 1 < Nat.gcd x (a k)) : a (k+1) ≤ x := by
  rw [next_eq]
  exact Nat.sInf_le ⟨by omega, fun hm => by rcases (mem_prefix x k).1 hm with (rfl|⟨j,hj,he⟩); omega; exact hu j hj he, hg⟩

lemma earlier {k q x : ℕ} (hq : 1 < q) (hc : q ∣ a k) (hx : 1 < x)
    (hd : q ∣ x) (hlt : x < a (k+1)) : ∃ j ≤ k, a j = x := by
  by_contra! h
  exact (not_le_of_gt hlt) (greedy hx h (gcd_gt hq hd hc (by omega)))

lemma control (k : ℕ) : ∃ q, Nat.Prime q ∧ q ∣ a k ∧ q ∣ a (k+1) := by
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (next_data k).2.2.2)
  exact ⟨q, hq, hd.trans (Nat.gcd_dvd_right ..), hd.trans (Nat.gcd_dvd_left ..)⟩

lemma a_inj : Function.Injective a := by
  have h : ∀ {i j}, i < j → a i ≠ a j := by
    intro i j hij he
    cases j with
    | zero => omega
    | succ j => exact (next_data j).2.2.1 ((mem_prefix _ _).2 (Or.inr ⟨i, by omega, he⟩))
  intro i j he
  rcases lt_trichotomy i j with hh|hh|hh
  · exact (h hh he).elim
  · exact hh
  · exact (h hh he.symm).elim

lemma first_prime {p k : ℕ} (hp : p.Prime) (hn : ∀ j ≤ k, ¬p ∣ a j)
    (hd : p ∣ a (k+1)) : a (k+2) = p := by
  obtain ⟨q,hq,hqk,hqd⟩ := control k
  have hpq : p ≠ q := fun h => hn k le_rfl (h.symm ▸ hqk)
  have hdiv : p*q ∣ a (k+1) := by
    exact (hp.coprime_iff_not_dvd.mpr (fun h => hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm)).mul_dvd_of_dvd_of_dvd hd hqd
  have hpos := Nat.mul_pos hp.pos hq.pos
  have hle : a (k+1) ≤ p*q := greedy (by nlinarith [hp.two_le, hq.two_le])
    (fun j hj he => hn j hj (he ▸ dvd_mul_right p q))
    (gcd_gt hq.one_lt (dvd_mul_left q p) hqk hpos)
  have heq : a (k+1) = p*q := le_antisymm hle (Nat.le_of_dvd (by have := a_gt (k+1); omega) hdiv)
  have hle2 : a (k+2) ≤ p := greedy hp.one_lt (by
    intro j hj he
    by_cases hh : j ≤ k
    · exact hn j hh (he ▸ dvd_refl p)
    · have : j = k+1 := by omega
      subst j
      rw [heq] at he
      nlinarith [hp.two_le, hq.two_le]) (gcd_gt hp.one_lt (dvd_refl p) hd hp.pos)
  apply le_antisymm hle2
  by_contra! hlt
  obtain ⟨r,hr,hrs,hrt⟩ := control (k+1)
  rw [heq] at hrs
  rcases hr.dvd_mul.mp hrs with hrs|hrs
  · have he := (hp.dvd_iff_eq hr.ne_one).mp hrs
    rw [← he] at hrt
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (by have := a_gt (k+2); omega) hrt)
  · have he := (hq.dvd_iff_eq hr.ne_one).mp hrs
    rw [← he] at hrt
    obtain ⟨j,hj,h⟩ := earlier hq.one_lt hqk (a_gt (k+2)) hrt (by rw [heq]; nlinarith [hp.two_le, hq.two_le])
    have := a_inj h
    omega

lemma prime_succ {i : ℕ} (hp : (a i).Prime) : a (i+1) = 2*a i ∨ a (i+1) = 3*a i := by
  classical
  have hex : ∃ j, a i ∣ a j := ⟨i, dvd_refl _⟩
  let j := Nat.find hex
  have hd : a i ∣ a j := Nat.find_spec hex
  have hm : ∀ t < j, ¬a i ∣ a t := fun t ht => Nat.find_min hex ht
  have h2 : 2 ≤ a i := hp.two_le
  have hu : a (i+1) ≤ 3*a i := by
    by_cases h : ∀ t ≤ i, a t ≠ 3*a i
    · exact greedy (by omega) h (gcd_gt hp.one_lt (dvd_mul_left _ _) (dvd_refl _) (by omega))
    · push Not at h
      obtain ⟨t,ht,he⟩ := h
      have hjt : j ≤ t := Nat.find_min' hex (he ▸ dvd_mul_left _ _)
      have hti : t < i := by
        by_contra! hh
        have hti : t = i := by omega
        rw [hti] at he
        omega
      have hj : j ≠ 0 := by
        intro h0
        rw [h0,a0] at hd
        have hei : a i = 2 := ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm
        have := a_inj (hei.trans a0.symm)
        omega
      have hj' : a (j+1) = a i := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [hk] at hd ⊢
        exact first_prime hp (fun l hl => hm l (by omega)) hd
      have hji := a_inj hj'
      have hf : ∀ l ≤ i, a l ≠ 2*a i := by
        intro l hl hl'
        have hjl : j ≤ l := Nat.find_min' hex (hl' ▸ dvd_mul_left _ _)
        have hli : l < i := by
          by_contra! hh
          have hli : l = i := by omega
          rw [hli] at hl'
          omega
        have : t = l := by omega
        rw [← this] at hl'
        omega
      exact (greedy (by omega) hf (gcd_gt hp.one_lt (dvd_mul_left _ _) (dvd_refl _) (by omega))).trans (by omega)
  obtain ⟨q,hq,hqd,hqs⟩ := control i
  have hqeq := (hp.dvd_iff_eq hq.ne_one).mp hqd
  rw [← hqeq] at hqs
  obtain ⟨d,hd'⟩ := hqs
  have hdp : d ≠ 1 := by
    intro hh
    have := a_inj (show a (i+1) = a i by simpa [hh] using hd')
    omega
  have hg := a_gt (i+1)
  rw [hd'] at hu hg
  have hdp0 : d ≠ 0 := by rintro rfl; simp at hg
  have hdu : d ≤ 3 := Nat.le_of_mul_le_mul_left (by rwa [Nat.mul_comm 3] at hu) hp.pos
  interval_cases d <;> simp_all [Nat.mul_comm]

lemma a1 : a 1 = 4 := by
  have hu : a 1 ≤ 4 := greedy (k := 0) (by decide) (by
    intro j hj
    have : j = 0 := by omega
    rw [this,a0]
    decide) (by rw [a0]; decide)
  have hl := a_gt 1
  have hg := (next_data 0).2.2.2
  have hne : a 1 ≠ 2 := by intro he; have := a_inj (he.trans a0.symm); omega
  have hne3 : a 1 ≠ 3 := by rw [a0] at hg; intro he; rw [he] at hg; exact (by decide : ¬ 1 < Nat.gcd 3 2) hg
  omega

lemma a2 : a 2 = 6 := by
  have hu : a 2 ≤ 6 := greedy (k := 1) (by decide) (by
    intro j hj
    interval_cases j <;> simp [a0,a1]) (by rw [a1]; decide)
  have hl := a_gt 2
  have hg : 1 < Nat.gcd (a 2) 4 := by simpa only [a1] using (next_data 1).2.2.2
  have hne2 : a 2 ≠ 2 := by intro he; have := a_inj (he.trans a0.symm); omega
  have hne4 : a 2 ≠ 4 := by intro he; have := a_inj (he.trans a1.symm); omega
  have hne3 : a 2 ≠ 3 := by intro he; rw [he] at hg; exact (by decide : ¬ 1 < Nat.gcd 3 4) hg
  have hne5 : a 2 ≠ 5 := by intro he; rw [he] at hg; exact (by decide : ¬ 1 < Nat.gcd 5 4) hg
  omega

noncomputable def p (k : ℕ) := Nat.nth Nat.Prime k
noncomputable def P (k : ℕ) := primorial (p k)

lemma pp (k : ℕ) : (p k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
lemma pmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma ple {k q : ℕ} (hq : q.Prime) (h : p k < q) : p (k+1) ≤ q := by
  apply (Nat.isLeast_nth_of_infinite Nat.infinite_setOfPred_prime (k+1)).2
  exact ⟨hq, fun i hi => (pmono.monotone (show i ≤ k by omega)).trans_lt h⟩

lemma prec (k : ℕ) : P (k+1) = p (k+1) * P k := by
  unfold P
  have hle : p k ≤ p (k+1) := pmono.monotone (by omega)
  have he : p k + (p (k+1) - p k) = p (k+1) := by omega
  have hh := primorial_add (p k) (p (k+1)-p k)
  rw [he] at hh
  rw [hh]
  have hs : (Finset.Ico (p k + 1) (p (k+1) + 1)).filter Nat.Prime = {p (k+1)} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ha,hb⟩,hq⟩
      have := ple hq (show p k < q by omega)
      omega
    · rintro rfl
      exact ⟨⟨pmono (by omega), by omega⟩, pp _⟩
  rw [hs, Finset.prod_singleton, mul_comm]

lemma Pcard (k : ℕ) : (P k).primeFactors.card = k+1 := by
  rw [P, primeFactors_primorial, Nat.primesLE, Nat.primesBelow_card_eq_primeCounting']
  change Nat.count Nat.Prime (p k + 1) = k+1
  rw [Nat.count_succ, if_pos (pp k), p, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

lemma p5 : p 5 = 13 := by
  apply le_antisymm
  · exact ple (by decide : Nat.Prime 13) (by simp [p])
  · have hlt : p 4 < p 5 := pmono (by omega)
    have : p 4 = 11 := by simp [p]
    have hp := pp 5
    by_contra! h
    have : p 5 = 12 := by omega
    rw [this] at hp
    exact (by decide : ¬Nat.Prime 12) hp

lemma P0 : P 0 = 2 := by rw [P, show p 0 = 2 by simp [p]]; decide
lemma P1 : P 1 = 6 := by rw [P, show p 1 = 3 by simp [p]]; decide
lemma P2 : P 2 = 30 := by rw [P, show p 2 = 5 by simp [p]]; decide
lemma P3 : P 3 = 210 := by rw [P, show p 3 = 7 by simp [p]]; decide
lemma P4 : P 4 = 2310 := by rw [P, show p 4 = 11 by simp [p]]; decide
lemma P5 : P 5 = 30030 := by rw [P, p5]; decide

lemma Pfirst (k : ℕ) : P k = primorialFirst (k+1) := by
  induction k with
  | zero => simp [P0, primorialFirst]
  | succ k ih =>
    rw [prec, ih]
    change p (k+1) * (∏ i ∈ Finset.range (k+1), p i) = ∏ i ∈ Finset.range (k+1+1), p i
    conv_rhs => rw [Finset.prod_range_succ]
    exact mul_comm ..

lemma Pge (k : ℕ) : p k ≤ P k := le_primorial_self
lemma Ptwo (k : ℕ) : 2 ∣ P k := (Nat.prime_two.dvd_primorial_iff).mpr (pp k).two_le
lemma Pthree (k : ℕ) : 3 ∣ P (k+1) := by
  apply (Nat.prime_three.dvd_primorial_iff).mpr
  have h := pmono.monotone (show 1 ≤ k+1 by omega)
  simpa [p] using h

lemma p_bound (k : ℕ) (hk : 5 ≤ k) : p k ^ 4 ≤ P k := by
  induction k, hk using Nat.le_induction with
  | base => rw [p5, P5]; decide
  | succ k hk ih =>
    obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (p k) (pp k).ne_zero
    have hb : p (k+1) ≤ 2*p k := (ple hq hlt).trans hle
    have hbig : 16 ≤ p (k+1) := by
      have h0 := pmono (show 5 < k+1 by omega)
      rw [p5] at h0
      have hh := pp (k+1)
      by_contra! h
      have : p (k+1) = 14 ∨ p (k+1) = 15 := by omega
      rcases this with h|h
      · rw [h] at hh
        exact (by decide : ¬Nat.Prime 14) hh
      · rw [h] at hh
        exact (by decide : ¬Nat.Prime 15) hh
    have hp4 : p (k+1) ^ 4 ≤ (2 * p k) ^ 4 := Nat.pow_le_pow_left hb 4
    rw [prec]
    calc
      p (k+1) ^ 4 ≤ (2*p k)^4 := hp4
      _ = 16 * p k ^ 4 := by ring
      _ ≤ p (k+1) * P k := Nat.mul_le_mul hbig ih

lemma quotient_facts {y q : ℕ} (hy : 0 < y) (hq : q.Prime) (hd : q ∣ y) :
    0 < y/q ∧ y.primeFactors.card ≤ (y/q).primeFactors.card + 1 := by
  have he := Nat.div_mul_cancel hd
  have hpos : 0 < y/q := by
    rcases Nat.eq_zero_or_pos (y/q) with h|h
    · simp [h] at he
      omega
    · exact h
  have hh : y.primeFactors = (y/q).primeFactors ∪ {q} := by
    conv_lhs => rw [← he]
    rw [Nat.primeFactors_mul (Nat.ne_of_gt hpos) hq.ne_zero, hq.primeFactors]
  constructor
  · exact hpos
  · rw [hh]
    simpa using Finset.card_union_le (y/q).primeFactors ({q} : Finset ℕ)

lemma Pmin {k y : ℕ} (hy : 0 < y) (hc : k+1 ≤ y.primeFactors.card) : P k ≤ y := by
  induction k generalizing y with
  | zero =>
    have h0 : y.primeFactors.Nonempty := Finset.card_pos.mp hc
    obtain ⟨q,hq⟩ := h0
    rw [P0]
    exact (Nat.mem_primeFactors.mp hq).1.two_le.trans (Nat.le_of_dvd hy (Nat.mem_primeFactors.mp hq).2.1)
  | succ k ih =>
    have hs : ¬ y.primeFactors ⊆ (P k).primeFactors := by
      intro hh
      have hb := Finset.card_le_card hh
      rw [Pcard] at hb
      omega
    classical
    have hex : ∃ q ∈ y.primeFactors, q ∉ (P k).primeFactors := by
      by_contra! h
      exact hs (fun _ hq => h _ hq)
    obtain ⟨q,hq,hn⟩ := hex
    obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
    rw [P, primeFactors_primorial, Nat.mem_primesLE] at hn
    have hgt : p k < q := by by_contra! h; exact hn ⟨h,hq'⟩
    have hf := quotient_facts hy hq' hd
    have hr := ih hf.1 (by omega)
    calc
      P (k+1) = p (k+1) * P k := prec k
      _ ≤ q * (y/q) := Nat.mul_le_mul (ple hq' hgt) hr
      _ = y := (Nat.mul_comm ..).trans (Nat.div_mul_cancel hd)

lemma quot_min {y q k : ℕ} (hy : 0 < y) (hq : q.Prime) (hd : q ∣ y)
    (hc : k+2 ≤ y.primeFactors.card) : P k ≤ y/q := by
  have hf := quotient_facts hy hq hd
  exact Pmin hf.1 (by omega)

def ordinary (z : ℕ) : Prop := ∀ p : ℕ, p.Prime → z ≠ 2*p ∧ z ≠ 3*p

def eligible (x : ℕ) : Finset ℕ := ((Finset.range (x.sqrt+1)).filter fun q => q.Prime ∧ q*q < x ∧ ¬q ∣ x)

lemma eligible_small : (eligible 30).card = 0 ∧ (eligible 210).card = 2 ∧ (eligible 2310).card = 10 := by
  unfold eligible
  decide +kernel

lemma ordinary_of_card {y : ℕ} (h : 3 ≤ y.primeFactors.card) : ordinary y := by
  intro q hq
  have hlim {r : ℕ} (hr : r.Prime) : (r*q).primeFactors.card ≤ 2 := by
    rw [Nat.primeFactors_mul hr.ne_zero hq.ne_zero, hr.primeFactors, hq.primeFactors]
    simpa using Finset.card_union_le ({r} : Finset ℕ) ({q} : Finset ℕ)
  constructor
  · intro he
    rw [he] at h
    have := hlim Nat.prime_two
    omega
  · intro he
    rw [he] at h
    have := hlim Nat.prime_three
    omega

lemma fall {x i T : ℕ} (hu : ∀ j ≤ T, a j ≠ x) (hx : 1 < x) (hi : i < T)
    {q : ℕ} (hq : 1 < q) (hd : q ∣ x) (hi' : q ∣ a i) : a (i+1) < x := by
  by_contra! h
  have hl : x < a (i+1) := lt_of_le_of_ne h (Ne.symm (hu _ (by omega)))
  obtain ⟨j,hj,he⟩ := earlier hq hi' hx hd hl
  exact hu j (by omega) he

lemma above_run {x t : ℕ} (hx : 2 < x) (hu : ∀ j ≤ t, a j ≠ x) (ht : x < a t) :
    ∃ i < t, a i < x ∧ ∀ j, i < j → j ≤ t → x < a j := by
  induction t with
  | zero => rw [a0] at ht; omega
  | succ t ih =>
    by_cases h : a t < x
    · refine ⟨t, by omega, h, fun j hj hj' => ?_⟩
      have : j = t+1 := by omega
      rwa [this]
    · have ht' : x < a t := by have := hu t (by omega); omega
      obtain ⟨i,hi,hil,hist⟩ := ih (fun j hj => hu j (by omega)) ht'
      refine ⟨i, by omega, hil, fun j hj hj' => ?_⟩
      by_cases hle : j ≤ t
      · exact hist j hj hle
      · have : j = t+1 := by omega
        rwa [this]

lemma cross_cert {x t : ℕ} (hx : 2 < x) (h2 : 2 ∣ x) (h3 : 3 ∣ x)
    (hu : ∀ j ≤ t, a j ≠ x) (ht : x < a t) (ho : ordinary (a t)) :
    ∃ i < t, a i < x ∧ (∀ j, i < j → j ≤ t → x < a j) ∧ ∃ q ∈ eligible x, q ∣ a i := by
  obtain ⟨i,hit,hil,hupr⟩ := above_run hx hu ht
  have hib := hupr (i+1) (by omega) (by omega)
  have hin : ¬ (a i).Prime := by
    intro hp
    rcases prime_succ hp with h|h
    · by_cases he : t = i+1
      · exact (ho _ hp).1 (he ▸ h)
      · have hlt := fall hu (by omega) (show i+1<t by omega) (by decide : 1<2) h2
          (show 2 ∣ a (i+1) by rw [h]; exact dvd_mul_right ..)
        exact (not_lt_of_ge (hupr (i+1+1) (by omega) (by omega)).le) hlt
    · by_cases he : t = i+1
      · exact (ho _ hp).2 (he ▸ h)
      · have hlt := fall hu (by omega) (show i+1<t by omega) (by decide : 1<3) h3
          (show 3 ∣ a (i+1) by rw [h]; exact dvd_mul_right ..)
        exact (not_lt_of_ge (hupr (i+1+1) (by omega) (by omega)).le) hlt
  let q := (a i).minFac
  have hq : q.Prime := Nat.minFac_prime (ne_of_gt (a_gt i))
  have hqd : q ∣ a i := Nat.minFac_dvd _
  have hqs : q*q < x := by
    have hle : q*q ≤ a i := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < a i by have := a_gt i; omega) hin
    exact hle.trans_lt hil
  have hqn : ¬ q ∣ x := fun hd => (not_lt_of_ge hib.le) (fall hu (by omega) hit hq.one_lt hd hqd)
  have hsq : q ≤ x.sqrt := Nat.le_sqrt.mpr hqs.le
  exact ⟨i,hit,hil,hupr,q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq,hqs,hqn⟩,hqd⟩

lemma eligible_bound (x : ℕ) (h2 : 2 ∣ x) : (eligible x).card ≤ (x.sqrt+1)/2 := by
  rw [← Finset.card_range ((x.sqrt+1)/2)]
  apply Finset.card_le_card_of_injOn (fun q => q/2)
  · intro q hq
    obtain ⟨hb,hpq,_,hnq⟩ := Finset.mem_filter.mp hq
    have hb := Finset.mem_range.mp hb
    have ho := hpq.eq_two_or_odd.resolve_left (fun h => hnq (h.symm ▸ h2))
    apply Finset.mem_range.mpr
    change q/2 < (x.sqrt+1)/2
    omega
  · intro q hq r hr he
    change q/2 = r/2 at he
    have hqo := (Finset.mem_filter.mp hq).2.1.eq_two_or_odd.resolve_left (fun h => (Finset.mem_filter.mp hq).2.2.2 (h.symm ▸ h2))
    have hro := (Finset.mem_filter.mp hr).2.1.eq_two_or_odd.resolve_left (fun h => (Finset.mem_filter.mp hr).2.2.2 (h.symm ▸ h2))
    omega

lemma multiples_bound {L b q x k : ℕ} (hx : 6 < x) (h2 : 2 ∣ x) (h3 : 3 ∣ x)
    (hu : ∀ j ≤ k+1, a j ≠ x) (hq : q.Prime) (hc : q ∣ a k)
    (hb : 2 ≤ b) (hl : x < 2*q*b) (hh : 2*q*(b+L) ≤ a (k+1)) : L ≤ (eligible x).card := by
  classical
  have hcand (r : Fin L) : ∃ t ≤ k, a t = 2*q*(b+r) := by
    have hhi : 2*q*(b+r) < a (k+1) := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by have := r.isLt; omega) (by have := hq.two_le; omega)) hh
    have hlow : x < 2*q*(b+r) := hl.trans_le (Nat.mul_le_mul_left _ (by omega))
    exact earlier hq.one_lt hc (by omega) (by use 2*(b+r); ring) hhi
  choose t htk hte using hcand
  have htx (r : Fin L) : x < a (t r) := by
    rw [hte r]
    exact hl.trans_le (Nat.mul_le_mul_left _ (by omega))
  have hteven (r : Fin L) : 2 ∣ a (t r) := by rw [hte r]; use q*(b+r); ring
  have hto (r : Fin L) : ordinary (a (t r)) := by
    intro v hv
    constructor
    · intro he
      rw [hte r, mul_assoc] at he
      have he' := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) he
      have hp := Nat.prime_mul_iff.mp (he'.symm ▸ hv)
      rcases hp with h|h
      · have : 2 ≤ b + (r:ℕ) := by omega
        omega
      · exact hq.ne_one h.2
    · intro he
      have h := hteven r
      rw [he] at h
      have hv2 := ((Nat.prime_two.dvd_mul.mp h).resolve_left (by decide : ¬2 ∣ (3:ℕ)))
      have he' := (hv.dvd_iff_eq (by decide : (2:ℕ) ≠ 1)).mp hv2
      have := htx r
      omega
  have hcros (r : Fin L) := cross_cert (by omega : 2 < x) h2 h3
    (fun j hj => hu j (hj.trans (Nat.le_succ_of_le (htk r)))) (htx r) (hto r)
  choose i hit' hil hist v hvm hvd using hcros
  let f (r : Fin L) : ↥(eligible x) := ⟨v r,hvm r⟩
  have hf : Function.Injective f := by
    have hnot (r s : Fin L) (hts : t r < t s) (he : f r = f s) : False := by
      have hrfall := fall hu (by omega) (show t r < k+1 from Nat.lt_succ_of_le (htk r)) (by decide : 1<2) h2 (hteven r)
      have hi' : t r + 1 ≤ i s := by
        by_contra! hh
        have := hist s (t r+1) hh (by omega)
        omega
      have hv : v r = v s := congrArg Subtype.val he
      have hprime := (Finset.mem_filter.mp (hvm r)).2.1
      obtain ⟨j,hj,hej⟩ := earlier hprime.one_lt (hvd r) (a_gt (i s)) (hv.symm ▸ hvd s)
        ((hil s).trans (hist r (i r+1) (by omega) (by have := hit' r; omega)))
      have := a_inj hej
      have := hit' r
      omega
    intro r s he
    rcases lt_trichotomy (t r) (t s) with h|h|h
    · exact (hnot r s h he).elim
    · have hval : 2*q*(b+(r:ℕ)) = 2*q*(b+(s:ℕ)) := (hte r).symm.trans ((congrArg a h).trans (hte s))
      have hval' := Nat.eq_of_mul_eq_mul_left (by have := hq.two_le; omega : 0<2*q) hval
      exact Fin.ext (by omega)
    · exact (hnot s r h he.symm).elim
  simpa using Fintype.card_le_of_injective f hf

lemma block (k : ℕ) (hk : 2 ≤ k) : ∃ b L : ℕ, 2 ≤ b ∧ (eligible (P (k+1))).card < L ∧
    P (k+1) < 2*p (k+2)*b ∧ 2*(b+L) ≤ P k := by
  by_cases hsmall : k < 4
  · interval_cases k
    · rw [P3, P2, show p 4 = 11 by simp [p]]
      exact ⟨10, 3, by decide, by rw [eligible_small.2.1]; decide, by decide, by decide⟩
    · rw [P4, P3, p5]
      exact ⟨89, 11, by decide, by rw [eligible_small.2.2]; decide, by decide, by decide⟩
  let X := P (k+1)
  let M := p (k+1)
  let s := X.sqrt
  let L := (s+1)/2 + 1
  have hM : 13 ≤ M := by
    have h := pmono.monotone (show 5 ≤ k+1 by omega)
    rw [p5] at h
    exact h
  have hx : M^4 ≤ X := p_bound _ (by omega)
  have hrec : X = M * P k := prec k
  have hMs : M*M ≤ s := Nat.le_sqrt.mpr (by simpa [pow_succ, mul_assoc] using hx)
  have hs : 169 ≤ s := by nlinarith only [hM, hMs]
  have hss : s*s ≤ X := Nat.le_sqrt.mp (le_rfl : s ≤ X.sqrt)
  have hMP : M*s ≤ P k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < M by omega)
    calc
      M*(M*s) = (M*M)*s := by ring
      _ ≤ s*s := Nat.mul_le_mul_right _ hMs
      _ ≤ M*P k := hrec ▸ hss
  have hLL : (M+2)*L < P k := by
    have hL : 3*L < 2*s := by dsimp [L]; omega
    have h₁ : 2*((M+2)*L) ≤ M*(3*L) := by
      simpa only [mul_left_comm M 3 L, ← mul_assoc] using Nat.mul_le_mul_right L (show 2*(M+2) ≤ 3*M by omega)
    have h₂ : M*(3*L) < 2*(M*s) := by
      simpa only [mul_left_comm M 2 s] using Nat.mul_lt_mul_of_pos_left hL (show 0<M by omega)
    omega
  obtain ⟨R,hR⟩ := Ptwo k
  have hRL : 2*(L+1) ≤ (M+2)*L := by
    have hLpos : 0 < L := by dsimp [L]; omega
    exact (show 2*(L+1) ≤ 4*L by omega).trans (Nat.mul_le_mul_right L (by omega))
  let b := R-L
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hbr : 2*(b+L) = P k := by dsimp [b]; omega
  have hpr : M+2 ≤ p (k+2) := by
    have ho := (pp (k+1)).eq_two_or_odd.resolve_left (show M ≠ 2 by omega)
    have hlt : M < p (k+2) := pmono (by omega)
    have ho' := (pp (k+2)).eq_two_or_odd.resolve_left (by omega)
    change M % 2 = 1 at ho
    omega
  refine ⟨b,L,hb, Nat.lt_succ_of_le (eligible_bound X (Ptwo _)), ?_, hbr.le⟩
  have hLL' : (M+2)*L < 2*(b+L) := hbr ▸ hLL
  have hx' : X < 2*(M+2)*b := by rw [hrec, ← hbr]; nlinarith only [hLL']
  exact hx'.trans_le (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hpr))

lemma exclude_large (k j : ℕ) (hk : 1 ≤ k) (hc : (a j).primeFactors.card = k+2)
    (hu : ∀ r ≤ j, a r ≠ P (k+1)) : False := by
  have hx : 6 < P (k+1) := by
    have hp : 5 ≤ p (k+1) := by
      have := pmono.monotone (show 2 ≤ k+1 by omega)
      simpa [p] using this
    have hP : 2 ≤ P k := (pp k).two_le.trans (Pge k)
    rw [prec]
    exact (by decide : 6 < 5*2).trans_le (Nat.mul_le_mul hp hP)
  have hpos : 0 < a j := by have := a_gt j; omega
  have hgt : P (k+1) < a j := lt_of_le_of_ne (Pmin hpos hc.ge) (Ne.symm (hu j le_rfl))
  by_cases hs : k = 1
  · subst k
    have hcard : 3 ≤ (a j).primeFactors.card := hc.ge
    have hx2 : 2 < P 2 := (by decide : 2 < 6).trans (show 6 < P 2 from hx)
    obtain ⟨i,_,_,_,q,hq,_⟩ := cross_cert hx2 (Ptwo _) (Pthree 1) hu hgt (ordinary_of_card hcard)
    have hne := Finset.card_pos.mpr (show (eligible (P 2)).Nonempty from ⟨q,hq⟩)
    rw [P2, eligible_small.1] at hne
    omega
  have hj0 : j ≠ 0 := by intro h; rw [h,a0] at hgt; omega
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  subst j
  obtain ⟨q,hq,hql,hqy⟩ := control l
  have hqn : ¬q ∣ P (k+1) := by
    intro hd
    obtain ⟨r,hr,he⟩ := earlier hq.one_lt hql (by omega) hd hgt
    exact hu r (by omega) he
  have hqp : p (k+2) ≤ q := by
    apply ple hq
    by_contra! h
    exact hqn (hq.dvd_primorial_iff.mpr h)
  have hquot : P k ≤ a (l+1)/q := quot_min hpos hq hqy hc.ge
  obtain ⟨b,L,hb,hL,hbl,hbu⟩ := block k (by omega)
  have hbl' : P (k+1) < 2*q*b := hbl.trans_le (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hqp))
  have hbu' : 2*q*(b+L) ≤ a (l+1) := by
    calc
      2*q*(b+L) = 2*(b+L)*q := by ring
      _ ≤ (a (l+1)/q)*q := Nat.mul_le_mul_right q (hbu.trans hquot)
      _ = a (l+1) := Nat.div_mul_cancel hqy
  have := multiples_bound hx (Ptwo _) (Pthree k) hu hq hql hb hbl' hbu'
  omega

lemma first_a (k j : ℕ) (hc : (a j).primeFactors.card = k+1)
    (hf : ∀ r < j, (a r).primeFactors.card ≠ k+1) : a j = P k := by
  by_contra huj
  have hu (r : ℕ) (hr : r ≤ j) : a r ≠ P k := by
    intro he
    rcases lt_or_eq_of_le hr with h|rfl
    · exact hf r h (by rw [he, Pcard])
    · exact huj he
  cases k with
  | zero =>
    have h : 0 < j := by
      by_contra! hj
      exact hu 0 (by omega) (a0.trans P0.symm)
    exact hf 0 h (by rw [a0, Nat.prime_two.primeFactors]; decide)
  | succ k =>
    by_cases hk : k = 0
    · subst k
      have hj : j < 2 := by by_contra! h; exact hu 2 h (a2.trans P1.symm)
      interval_cases j
      · rw [a0, Nat.prime_two.primeFactors] at hc
        simp at hc
      · rw [a1] at hc
        change (2*2 : ℕ).primeFactors.card = 2 at hc
        rw [Nat.primeFactors_mul (by decide : (2:ℕ) ≠ 0) (by decide : (2:ℕ) ≠ 0)] at hc
        simp [Nat.prime_two.primeFactors] at hc
    · exact exclude_large k j (by omega) hc hu

end OMA.S_oeis_a065204

open OMA.S_oeis_a065204

theorem OMA.solution : type_of% @OMA.S_oeis_a065204.main := by
  intro n m hn hm hc hf
  have hm2 : 2 ≤ m := by
    by_contra! h
    have he : m = 1 := by omega
    subst m
    have h1 : ekg 1 = 1 := rfl
    simp [h1] at hc
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [hk] at hc hf ⊢
  let j := m-2
  have he : m = j+2 := by dsimp [j]; omega
  rw [he] at hc ⊢
  change (a j).primeFactors.card = k+1 at hc
  change a j = primorialFirst (k+1)
  rw [← Pfirst]
  exact first_a k j hc (fun r hr => hf (r+2) (by omega) (by omega))
