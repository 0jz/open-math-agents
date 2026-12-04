import OMAReductions.R_oeis_a208246_R1
import Mathlib

namespace OeisA208246R1H1

private def maskB : ℕ := 198950479374916195285335379774983716723120988104876
private def primB : ℕ := 962947420735983927056946215901134429196419130606213075415963491270

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 167 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 168).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 168).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 167) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 29928) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 167
  · have h := List.all_eq_true.mp isPrime_small_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 167 := by
        by_contra hgt
        have hnext : 173 ≤ n.minFac := by
          have hgap : (List.range 5).all (fun k => !decide (168 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 168) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 168 + (n.minFac - 168) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primB := primB_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primB := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primB_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 168 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)

private def IsPract (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

private lemma isPract_one : IsPract 1 := by
  refine ⟨by omega, fun k hk => ?_⟩
  simp only [Nat.divisors_one, Finset.sum_singleton] at hk
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma exists_digits_le (S p : ℕ) (hp : 2 ≤ p) (hstep : p ≤ S + 1) :
    ∀ e k : ℕ, k ≤ S * ∑ j ∈ Finset.range (e + 1), p ^ j →
      ∃ f : ℕ → ℕ, (∀ j ≤ e, f j ≤ S) ∧ ∑ j ∈ Finset.range (e + 1), f j * p ^ j = k
  | 0, k, hk => by
      simp at hk ⊢
      exact ⟨fun _ => k, hk, rfl⟩
  | e + 1, k, hk => by
      have hgeom : ∑ j ∈ Finset.range (e + 2), p ^ j = 1 + p * ∑ j ∈ Finset.range (e + 1), p ^ j := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
      rw [hgeom, mul_add, mul_one] at hk
      set M := S * ∑ j ∈ Finset.range (e + 1), p ^ j
      have hMul : S * (p * ∑ j ∈ Finset.range (e + 1), p ^ j) = p * M := by ring
      rw [hMul] at hk
      have hqr : ∃ q r : ℕ, q ≤ M ∧ r ≤ S ∧ r + p * q = k := by
        by_cases hle : k ≤ p * M
        · refine ⟨k / p, k % p, ?_, ?_, ?_⟩
          · exact Nat.div_le_of_le_mul hle
          · have := Nat.mod_lt k (show 0 < p by omega); omega
          · have := Nat.div_add_mod k p; omega
        · refine ⟨M, k - p * M, le_rfl, by omega, by omega⟩
      rcases hqr with ⟨q, r, hqM, hrS, hkr⟩
      obtain ⟨g, hgS, hgsum⟩ := exists_digits_le S p hp hstep e q hqM
      refine ⟨fun j => match j with | 0 => r | j' + 1 => g j', ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact hrS
        | succ j' => exact hgS j' (by omega)
      · rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
        have htail : ∑ x ∈ Finset.range (e + 1), g x * p ^ (x + 1) = p * q := by
          rw [← hgsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ']; ring
        rw [htail, hkr]

private lemma mul_pow_inj {a p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a p)
    {u1 u2 j1 j2 : ℕ} (hu1 : u1 ∣ a) (hu2 : u2 ∣ a) (heq : u1 * p ^ j1 = u2 * p ^ j2) :
    u1 = u2 ∧ j1 = j2 := by
  have hc1 : ¬ p ∣ u1 := fun h => hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_trans h hu1) dvd_rfl))
  have hc2 : ¬ p ∣ u2 := fun h => hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_trans h hu2) dvd_rfl))
  have hj : j1 = j2 := by
    rcases lt_trichotomy j1 j2 with hlt | he | hgt
    · exfalso
      have h1 : p ^ j1 * u1 = p ^ j1 * (u2 * p ^ (j2 - j1)) := by
        have : p ^ j2 = p ^ j1 * p ^ (j2 - j1) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        rw [this] at heq; linarith
      have h2 : u1 = u2 * p ^ (j2 - j1) := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j1) h1
      have h3 : p ∣ p ^ (j2 - j1) := dvd_pow_self p (by omega)
      exact hc1 (h2 ▸ dvd_mul_of_dvd_right h3 u2)
    · exact he
    · exfalso
      have h1 : p ^ j2 * (u1 * p ^ (j1 - j2)) = p ^ j2 * u2 := by
        have : p ^ j1 = p ^ j2 * p ^ (j1 - j2) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        rw [this] at heq; linarith
      have h2 : u1 * p ^ (j1 - j2) = u2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j2) h1
      have h3 : p ∣ p ^ (j1 - j2) := dvd_pow_self p (by omega)
      exact hc2 (h2 ▸ dvd_mul_of_dvd_right h3 u1)
  subst hj
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j1) heq, rfl⟩

private lemma divisors_mul_prime_pow_eq {a p e : ℕ} (ha : 0 < a) (hp : p.Prime) (hcop : Nat.Coprime a p) :
    (a * p ^ e).divisors = (a.divisors ×ˢ Finset.range (e + 1)).image (fun x => x.1 * p ^ x.2) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨hd, _⟩
    set u := Nat.gcd d a
    have hud : u ∣ d := Nat.gcd_dvd_left d a
    have hua : u ∣ a := Nat.gcd_dvd_right d a
    set v := d / u
    have huv : u * v = d := Nat.mul_div_cancel' hud
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_right d ha
    have hv_cop : Nat.Coprime v (a / u) := by
      have h := Nat.coprime_div_gcd_div_gcd hu_pos
      exact h
    have hv_dvd : v ∣ (a / u) * p ^ e := by
      have h1 : u * v ∣ u * ((a / u) * p ^ e) := by
        rw [huv, ← mul_assoc, Nat.mul_div_cancel' hua]; exact hd
      exact (mul_dvd_mul_iff_left (by omega)).mp h1
    have hv_pe : v ∣ p ^ e := hv_cop.dvd_of_dvd_mul_left hv_dvd
    obtain ⟨j, hje, hv_eq⟩ := (Nat.dvd_prime_pow hp).mp hv_pe
    exact ⟨u, j, ⟨⟨hua, by omega⟩, by omega⟩, hv_eq ▸ huv⟩
  · rintro ⟨u, j, ⟨⟨hua, _⟩, hje⟩, rfl⟩
    refine ⟨mul_dvd_mul hua (pow_dvd_pow p (by omega)), ?_⟩
    exact mul_ne_zero (by omega) (pow_ne_zero e hp.ne_zero)

private lemma sum_divisors_mul_prime_pow {a p e : ℕ} (ha : 0 < a) (hp : p.Prime) (hcop : Nat.Coprime a p) :
    ∑ d ∈ (a * p ^ e).divisors, d = (∑ u ∈ a.divisors, u) * ∑ j ∈ Finset.range (e + 1), p ^ j := by
  rw [divisors_mul_prime_pow_eq ha hp hcop, Finset.sum_image]
  · rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx hy
    obtain ⟨h1, h2⟩ := mul_pow_inj hp hcop hx.1.1 hy.1.1 hxy
    exact Prod.ext h1 h2

private lemma isPract_mul_prime_pow {a p e : ℕ} (ha : IsPract a) (hp : p.Prime) (hcop : Nat.Coprime a p)
    (hstep : p ≤ (∑ d ∈ a.divisors, d) + 1) : IsPract (a * p ^ e) := by
  classical
  refine ⟨Nat.mul_pos ha.1 (pow_pos hp.pos e), fun k hk => ?_⟩
  rw [sum_divisors_mul_prime_pow ha.1 hp hcop] at hk
  obtain ⟨f, hfS, hfsum⟩ := exists_digits_le (∑ d ∈ a.divisors, d) p hp.two_le hstep e k hk
  have hchoose : ∀ j : ℕ, ∃ s : Finset ℕ, s ⊆ a.divisors ∧ (j ≤ e → ∑ u ∈ s, u = f j) := by
    intro j
    by_cases hj : j ≤ e
    · obtain ⟨s, hs1, hs2⟩ := ha.2 (f j) (hfS j hj)
      exact ⟨s, hs1, fun _ => hs2⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hj⟩
  choose s hs_sub hs_sum using hchoose
  set T := ((Finset.range (e + 1)).sigma (fun j => s j)).image (fun x => x.2 * p ^ x.1)
  refine ⟨T, ?_, ?_⟩
  · intro d hd
    simp only [T, Finset.mem_image, Finset.mem_sigma, Finset.mem_range] at hd
    rcases hd with ⟨⟨j, u⟩, ⟨hj, hu⟩, rfl⟩
    rw [divisors_mul_prime_pow_eq ha.1 hp hcop]
    exact Finset.mem_image.mpr ⟨(u, j), Finset.mem_product.mpr ⟨hs_sub j hu, Finset.mem_range.mpr hj⟩, rfl⟩
  · rw [Finset.sum_image]
    · rw [Finset.sum_sigma, ← hfsum]
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only
      rw [← Finset.sum_mul, hs_sum j (by have := Finset.mem_range.mp hj; omega)]
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma] at hx hy
      have hx1 : x.2 ∣ a := (Nat.mem_divisors.mp (hs_sub x.1 hx.2)).1
      have hy1 : y.2 ∣ a := (Nat.mem_divisors.mp (hs_sub y.1 hy.2)).1
      obtain ⟨hu, hj⟩ := mul_pow_inj hp hcop hx1 hy1 hxy
      exact Sigma.ext hj (heq_of_eq hu)

private def stripPow : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, m, _ => (0, m, 1)
  | fuel + 1, m, p =>
      if p ≤ 1 then (0, m, 1)
      else if m % p == 0 then
        let res := stripPow fuel (m / p) p
        (res.1 + 1, res.2.1, 1 + p * res.2.2)
      else (0, m, 1)

private lemma stripPow_spec {p : ℕ} (hp : p.Prime) :
    ∀ fuel m, 0 < m → m < 2 ^ fuel →
      let res := stripPow fuel m p
      m = res.2.1 * p ^ res.1 ∧ ¬ p ∣ res.2.1 ∧ 0 < res.2.1 ∧
      res.2.2 = ∑ j ∈ Finset.range (res.1 + 1), p ^ j
  | 0, m, hm0, hm => by omega
  | fuel + 1, m, hm0, hm => by
      simp only [stripPow]
      have hp1 : ¬ p ≤ 1 := by have := hp.two_le; omega
      simp only [hp1, ↓reduceIte]
      split_ifs with hmod
      · simp only [beq_iff_eq] at hmod
        have hpd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
        have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpd
        have hqpos : 0 < m / p := by
          match h0 : m / p with
          | 0 => rw [h0, mul_zero] at hmul; omega
          | _ + 1 => exact Nat.succ_pos _
        have hqlt : m / p < 2 ^ fuel := by
          have hp2 := hp.two_le
          have : 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ hp2
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        obtain ⟨h1, h2, h3, h4⟩ := stripPow_spec hp fuel (m / p) hqpos hqlt
        refine ⟨?_, h2, h3, ?_⟩
        · dsimp only
          rw [pow_succ]
          calc m = p * (m / p) := hmul.symm
            _ = p * ((stripPow fuel (m / p) p).2.1 * p ^ (stripPow fuel (m / p) p).1) := by rw [← h1]
            _ = (stripPow fuel (m / p) p).2.1 * (p ^ (stripPow fuel (m / p) p).1 * p) := by ring
        · dsimp only
          rw [h4]
          symm
          rw [Finset.sum_range_succ', pow_zero, add_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ']
      · simp only [beq_iff_eq] at hmod
        refine ⟨by simp, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd), hm0, by simp⟩

private def isPractAux : ℕ → ℕ → ℕ → Bool
  | 0, m, _ => m == 1
  | fuel + 1, m, sig =>
      if m == 0 then false
      else if m == 1 then true
      else
        let p := m.minFac
        if p ≤ sig + 1 then
          let res := stripPow (fuel + 1) m p
          isPractAux fuel res.2.1 (sig * res.2.2)
        else false

private lemma isPractAux_spec :
    ∀ fuel m acc sig, 0 < m → m < 2 ^ fuel → IsPract acc → Nat.Coprime acc m →
      sig = ∑ d ∈ acc.divisors, d →
      isPractAux fuel m sig = true → IsPract (acc * m)
  | 0, m, acc, sig, hm0, hm, hacc, _, _, _ => by omega
  | fuel + 1, m, acc, sig, hm0, hm, hacc, hcop, hsig, haux => by
      simp only [isPractAux] at haux
      have hm_ne0 : (m == 0) = false := beq_false_of_ne (by omega)
      simp only [hm_ne0, Bool.false_eq_true, ↓reduceIte] at haux
      by_cases hm1 : m = 1
      · subst hm1; simpa using hacc
      · have hm_ne1 : (m == 1) = false := beq_false_of_ne hm1
        simp only [hm_ne1, Bool.false_eq_true, ↓reduceIte] at haux
        set p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hpd : p ∣ m := Nat.minFac_dvd m
        split_ifs at haux with hstep
        obtain ⟨hm_eq, hndvd, hr_pos, hsum_eq⟩ := stripPow_spec hp (fuel + 1) m hm0 hm
        set res := stripPow (fuel + 1) m p
        have hcop_p : Nat.Coprime acc p := hcop.coprime_dvd_right hpd
        have hacc' : IsPract (acc * p ^ res.1) := isPract_mul_prime_pow hacc hp hcop_p (hsig ▸ hstep)
        have hsig' : sig * res.2.2 = ∑ d ∈ (acc * p ^ res.1).divisors, d := by
          rw [sum_divisors_mul_prime_pow hacc.1 hp hcop_p, hsig, hsum_eq]
        have hcop_r1 : Nat.Coprime acc res.2.1 := hcop.coprime_dvd_right ⟨p ^ res.1, hm_eq⟩
        have hcop_r2 : Nat.Coprime (p ^ res.1) res.2.1 :=
          (hp.coprime_iff_not_dvd.mpr hndvd).pow_left res.1
        have hcop' : Nat.Coprime (acc * p ^ res.1) res.2.1 := hcop_r1.mul_left hcop_r2
        have hr_lt : res.2.1 < 2 ^ fuel := by
          have he_pos : 0 < res.1 := by
            by_contra he0; have : res.1 = 0 := by omega
            rw [this, pow_zero, mul_one] at hm_eq
            exact hndvd (hm_eq ▸ hpd)
          have hp2 : 2 ≤ p ^ res.1 := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
          have : 2 * res.2.1 ≤ res.2.1 * p ^ res.1 := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ hp2
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hfinal := isPractAux_spec fuel res.2.1 (acc * p ^ res.1) (sig * res.2.2) hr_pos hr_lt hacc' hcop' hsig' haux
        have heq_prod : acc * p ^ res.1 * res.2.1 = acc * m := by
          rw [hm_eq]; ring
        rwa [heq_prod] at hfinal

private def isPractFast (fuel m : ℕ) : Bool :=
  (0 < m) && isPractAux fuel m 1

private lemma isPractFast_spec (fuel m : ℕ) (hm : m < 2 ^ fuel) (h : isPractFast fuel m = true) : IsPract m := by
  simp only [isPractFast, Bool.and_eq_true, decide_eq_true_eq] at h
  have := isPractAux_spec fuel m 1 1 h.1 hm isPract_one (Nat.coprime_one_left m) (by simp) h.2
  simpa using this


private lemma isPractical_of_isPract {m : ℕ} (h : IsPract m) : OMA.S_oeis_a208246.IsPractical m := by
  refine ⟨h.1, fun k hk => ?_⟩
  have hsig : ArithmeticFunction.sigma 1 m = ∑ d ∈ m.divisors, d := by
    simp [ArithmeticFunction.sigma_apply]
  exact h.2 k (hsig ▸ hk)

private def wWords : Array ℕ := #[6065264277167933233775274834143621332101588762199616690102250139885131217659221395384167320104295764480325770586418150906786970551483984826365555352078641701705081253823518261144405177759859426416790264663139017470305263828336640, 7583986361151966997944637794044630441525740185427887721228824560743369031191208567264629402578597996579850587750411502052162696764896160569614357314750388105205717040788470940938663739944655430178862925626568820173734693222531080, 4550984073421433188910825883279220960425530648748521220171848078399180674951426985458701580249881572431929843606564744124517783970363717036571629025215983401255917938816770646093728116013718822493869000601484585003520849923342344, 6066374815009167322888872970864306138411978932022236062824528180921363375418753065090188763222203223622361862518670607162583556320774298965395722062709122837464512630122037702323499327384849474439641462791331350027391665122099212, 3033372888752425614886705961629153422152044727789826415420397126596904814564859150232357209878724684075606498732265070455094311101057065655499775272973262054022018480349052737503638350436218838521772886959635997564576036254973968, 6084882182520510824990372838003174641432800876667403797496620117253409694350039255750157417947559495148634680566053723607021229171231189818182549228402668523158443952061573006324542071304158545172442648192507987789838143318949896, 3035223363457132598322404674404771317514718897820145832691603016505128289442583276352952583321167721639087068133093390155975670709044091679359315133463217587428773101195981721465922918286746974273350895894661793839727274656579600, 3034484149541233137254864201306087248193319783126672761687847393691930371318186271732965484467806378341802677171779388948113091714239865500283827194909116220880483583875667002918372693744169048394416185301323015147779153746526216, 4549873806707601740892771370292447556085457556773983857536181956130160741373207091810287090128637911487347675617954448906852888785286921789941886033176871300012031869161719939539181102084315578561373682981363692701019853424066568, 3033002649248456584247199908150142807173150663207299496990848893029799231819072627889676027511971252316714426927563562178217877091089542773949030352140240340718797352227771844867012588679801580945648106319368857974347299813359632, 4549503838308961902472947220026247834035579868324365142855721714877913765096486861010751821916765040038896047123600418171620090052534670723448623692846618453853597572990424816595433651884041321093164925737720225634552238011678736, 6066004575461062230376316453164146923727667525077360183757161812564487715554996237632315766576633703989363873549311729224456670320102326175479233185849820991095536946645157953504007938055407228479201322278378373683368499326599176, 3034112825593841282590459847881485128691292014686041947912057878690316165654230194232976286248880591407843644453935715067517258409373368933267909560718874643317632912529711672812991159201505227839020831796240871700305516425150472, 3033372617669148187949271044040541499342731376131444316220285309865901185511959705468843557002291328564125972720742137456070356708887413035156053681439439162993881090468336713631484491729089880933400412419248977906652085806481420, 4550984254224514373393969692447742592774864098633632108758026427305209804483562646341047239589098522283573289687480907837576116243190484731760001398999734917460914404453985125956168705177824488779933284640921495901832856056430600, 12129788075217599061162088522892702317598415496454369018600317220487082385344101372819909592141189227624657479532320658236888709062694614443373886935831438209528595483660913560603709472652661038828686789439121670179979213769048072, 9100117401076955350573323272042126727686411521189443004286315713737875334545660566900888393598519949889307925526739311885062489923048280825956255040074087378435209818559672555679297663632326774704723196490917503207597489759764496, 10614397695103651633945998402394465041140112761264642566386065692931361130195023671280115145113124946668018914942249522245934993918906946414860649209847049446602436344129340746758382678589447809919633556761028257806921581822296072, 10622540795833865982192906292041665502853859987395924514376323564529988209199774729653725344385789307134216507131561000595204560826518148212340546685636707148339185063781419904509526157333609715644437562275814892727984082236047368, 7582876275175028907253787377030408607664695747688097831151633006512195603151898141492224202599124105139301824451978579143453677568233843941083084265738378111965175933390356078755017195011470932306980964922635825707366520188895244, 6066004846566402266364233000628654053168268500618958377184466364944271773062139208983784952682377661364103091994239992802371044948520699734373242046722935857822196693529221852339623144187336324857942817589674325811543670431809544, 3034113187089717538190844387547017472977973991781910789135857115299946170155382951129153301174983914957338570603246158684266929992620846314213021878657712558946753254519280892389743464118752944060691618079840124033284385991131148, 4549503657550005936093977281273163821204315396518723901879453050010340262702309655291630183634419410681113818887134448367108257697629678568076973576783561117174483972897600414976134570914539023219601434935295510291267495659683848, 4549875704444981992816855639374336699070474230127473282621037002311062609858774300342121378745330519701515771581004203701074268898579898189617717347037375366352191804875043981617869402387001586109180412600511438353659678452432904, 6065266446010653525638156534770098329821229529420327736583070956799978580745915362314667810541173567320444657331373642623253369000557046703643724695355647595057674950633488068758159279925795385980443514495343376432866234619740176, 13646289535405523246688886051096631151644661818088503914287992461353790241236168836687253278474515872650802630928114928951592396812136660927036288860061655674524094701833613429009347893604816389384503054779368096540304324518395920, 10614397604735204955282717525188467820375220626480367572147537634741267041734265688494492999184949224734954188237594894694912066178275963922709361365018092002487175612407940293611535044904378568542363379195160541081905276829859848, 3033002468511579318991394808892915215611701332777606211054188644816455848779402799834882018963391318337370777314716254845043329690059582989965401258024093934766999379308303183892313620046674464065654039853873600900837166152712200, 3034485053247778692072434411538498737333223091011850540605945354151588840378709061008522183166100229977111314938572316888906831063455121650861911664547827421246336103526128949176718240110985345118920856664678242695415939746299920, 4550984254158326546236745688098731913250456681479152095909138650011596914188201062462452767003392989913427496013235021344588157749630192207349589734880116982467000440529769349542341019117329929141193478281947477756715579830861832, 12129788075217599061163693788975938517849374876885006021709108338965922723660577667260741285789462440286300290282828904243891752412206093997820516815433691026119251584304223873791833347517263228621130682187721573656908501360869388, 3035593603005243077216050932104820560160824020071589982510582259851839994907072487699977476781372339371247314353640243696131225205737732893197261495000366417594456117945877288709689322022472641084783509368826385972446972493217800, 4557647029363497691552810771230855149787134625011570639621454564336751808137790652451746065111562679277274611906438609782911663978665428558072719800365797018854084823155657405138200792299284698602940491254489613597478727138230280, 12132009060531620560727609106829177936905449631975768689492391059295156448659150427428710698916858485837091460667847687586290961382045994481598150595847788045436363808026688455354718773143358471281477201752675407991735198337302540, 12130158405134150824449327645088052556407933378296658461647288546615119386783624214455507936058400669794242292489055745085251376383983862845720950326227426310550903633104420503278639022938074367189240368623830412807851671472373776, 6082661287574936004087170050004887490064132480481847466959231353011465461642817463669500912746163970326707276405553072915154324479563774751522549376489262659355406533345961749086441478882379683300587829836334179092075525070471176, 6074147856950232545001552096749228197086101284031161961469021248665380738911005589494601412931894622877037423821271762219767792380386135772670553953734364350310103197090728322905242525851303329159559320178362708142794079073239048, 3033372617647096351655189544239307619301072083887447510216715525043981865685262757252684769822584861335967126441916509291521982442556573629524827242703028969350071580234132646737677809912398244408049200593734258884720724705067016, 10614397604735204955282717290042068908823062122359106492177344350789504946612005771213305447094395400877607858153116383393903278110788329203391018774664642353764735126199654575555967932699746430965260099747283813808120202294001676, 3033002378121048485761300534411970078975105356857884300845396297347023163003493912533438511389312419958125040811197563939966867494351999686720066040454747798347255592298372731943141497179006026266695218155936986452881012319928332, 12130158314765704145786046689500132606951384430801340847647953869851142680889232502769592239737462833945781511449816334100739234283369182716353329479701677647378912313290370846834661759645327032537047042425907122153449064362983432, 6088213524982998274449029915504759412977231336578867354134243853330576672650161509231036142009001924396803099975846937001835752269644181652726178972912007759932145724048189477350465294392012983910095862332124083183360044678807572, 7582505674153137100087143642181387996375452392416024418504109976926471551014118139377269318132484219220157065592063447780013109312668089125351384760280255274724802681397938662042973725209523214274364268806322840839023643561345032, 4550614014654346671827078592647708090477209950877851998646722101943266018994523559375983399326619174818568854320219983350795520896958380070770552510498880365355378258016602816821746012677145261954465035906773118315607485350723592, 10614397604779330173387533266814031704999153015215142889879979492329949820367545959464431883286541688545324282653034606780143906569634962290541944055295190562764428625449313862974289334097541349745321335722406234997713284106354696, 6074148218424019259653391706235159999278189663656800163024652797548790704515971405851077335540649783551879156740333217569839066602752866552068176795963718295731615428611451555656362817236715404203347853309993085008316559255486484, 156898238477302342897457715638134000550387564554425348795146441250511395396916036583216003545597491351119456768311729690924048238987410949515962727233717911334013848960097061241800690149299105735781761040]
private def wVal (n : ℕ) : ℕ := (wWords[n / 64]! >>> (12 * (n % 64))) % 4096

private def okOne (n : ℕ) : Bool :=
  let q := wVal n
  let p := n - q
  (q < n) && (4 < q) && (isPrime_small p || isPractFast 12 p) &&
  isPractFast 12 (q - 4) && isPractFast 12 q && isPractFast 12 (q + 4)

private lemma c0 : (List.range 1500).all (fun j => okOne (9 + j)) = true := by decide +kernel
private lemma c1 : (List.range 1492).all (fun j => okOne (1509 + j)) = true := by decide +kernel

private lemma okAll (n : ℕ) (h1 : 8 < n) (h2 : n ≤ 3000) : okOne n = true := by
  by_cases h0 : n < 1509
  · have := List.all_eq_true.mp c0 (n - 9) (List.mem_range.mpr (by omega))
    rwa [show 9 + (n - 9) = n by omega] at this
  · have := List.all_eq_true.mp c1 (n - 1509) (List.mem_range.mpr (by omega))
    rwa [show 1509 + (n - 1509) = n by omega] at this


end OeisA208246R1H1

theorem OMA.solution : OMA.R_oeis_a208246_R1.H1 := by
  intro n h1 h2
  have h := OeisA208246R1H1.okAll n h1 h2
  simp only [OeisA208246R1H1.okOne, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hqn, hq4⟩, hp⟩, hqm⟩, hqq⟩, hqp⟩
  set q := OeisA208246R1H1.wVal n
  set p := n - q
  refine ⟨p, q, ?_,
    OeisA208246R1H1.isPractical_of_isPract (OeisA208246R1H1.isPractFast_spec 12 (q - 4) (by omega) hqm),
    OeisA208246R1H1.isPractical_of_isPract (OeisA208246R1H1.isPractFast_spec 12 q (by omega) hqq),
    OeisA208246R1H1.isPractical_of_isPract (OeisA208246R1H1.isPractFast_spec 12 (q + 4) (by omega) hqp),
    by omega⟩
  rcases hp with hpp | hpr
  · left; exact (OeisA208246R1H1.isPrime_small_iff p (by omega)).mp hpp
  · right; exact OeisA208246R1H1.isPractical_of_isPract (OeisA208246R1H1.isPractFast_spec 12 p (by omega) hpr)
