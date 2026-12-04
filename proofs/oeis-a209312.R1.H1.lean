import OMAReductions.R_oeis_a209312_R1
import Mathlib

namespace OeisA209312R1H1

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


private def wWords : Array ℕ := #[1516316430754750837265054640751812568491544637227020944182970383115416386510594577473398785285559789137597755209076301928839418700862893244687603429106350310653725555033746414192819445571561581742240126187292445236509475038298112, 379588232241920669073034674802511866116214406673631201742659383078514431534539837927699829792330886571402016555227355731878274490299924023057604978848055484440136401810315253541460356468990557105286278860093201288142850831159304, 15922151269343311412655679491004672506145041545555832386654999060180560881735074635472277814174161240231435438469372378083262461735448186350978676197450983687907501657943552513187280428689254041597907789336082385251273741061595152, 6064709414905326247803451080736375348576563756606931881713975468782573484621432438503823536641231961610318082313510746358506006264240779461214211734229514112219741465174945297991818880229437716685677764641300580680136959790800897, 4548948885611712325853985140628664858997615500984174676982549851939279806787942138682677063406262448388338201969429039290354175787613187292672073639210644852529598671092025935778078735008589591473922931224193849905111529278169092, 13645363665440910046077781552610499764240284166863661811799398775275926873862370183216187824628752017278971091773904031788818139414899963001981349057084119389081757205328902325533313738049363428594594138955428731863683733825634320, 6067300187859047793013491951786128314227304809912634665634259602796913195365364748200883119228553520337722543057598231423079819133049813222483978716255259213326220775276648673106626248594127345205203501069531609087784599773298694, 381809940503515593997132551750412949329406190174219057287849195539823716608798197025685210373253372625135934312659998368021453085252803325651746009204178372965506571306569922458014694483965156026948893788003492656546460119076872, 4552279505214914485229907765318153584790391769353966849757878655392280634931303525740356954482080862265110839627065769709595045152556873360609650393871137032483261772071783041030632535921016025970742130435813520963367830982721544, 3047253075526334340844126183064010854202626397832328473609041353749547591290211762712361964010885909933842082948158461699155300917407278218610014721472352602404174141462505535259968682353431596079825742254813416779355967549726738, 379217834571128812282422741801477952319004416485831269765240278481819063640829963043362465090500703750202298593776678124050470768576660615935947561293676726361887426037804335544245573611129473028833093792847550325122900435312660, 2280303975759464730965659579974912792893009832400211086121619379021179873163290516614070176818848906885503125644257654481692470474151812363340869162472687018336702512959934487184963455114343598335823460959235473389972740177412120, 3032448735793886326711986163494914107439905062292966523360583238810917727881917111037915067083103794957450498508482680277804125111412816414876092579949334276281674382504222033600010389945032417591469708860095946831637378863538188, 4548948885611747345208268256183012722734358203930118915490387643387243631849009620915555164532570010641462700835916553567773250145845294108423784346321165683103777546676097803656773282192199733817679520257733080188203395220267040, 4555611208974695862076853713277247200820495736653397874971666251917920120079769111415204276930170677334785594545174014009508417154551836497483338564051894146858040617731757934569553418083572422904199446478481633545952780387254288, 15161494840813820847707302115590381462495624407928016253079277687024434361163724675315384468778869065535126206060591318051254601002539891544605757478059414083497701721467663958928588972781564386091595300130073739409516734856880136, 13645734311580862949403067516073203702676682816760569396680602465862497932717827756022829958100315621746817243232548044486826653101526610724517274232430139197602681416474704958657513908832869061339943086788582973787479416546267152, 15919560767428782488588318341159336039659175652910946512760291718717174790731935034318949490971173463724246984139130068126998261647749673428148298833418067930288786069109045457398530096544942772864321167528339641655292791458111520, 764174833660128611981563873752495141500235293018452916694643500202366234764365254309349421190725424658652385685228762488920006846070317961416091372509114254708499935450345916242625792728073016794964548958529532553551916497616897, 15919469404929179600726907541041347832114681775131067485954669746919614299854922685685114556743012129605147621866384028831900400302849762861689798281131887848066446795172664380757700193201776803244121460811358737819479793234612240, 9099562267709037940549764423997293317895185916744905689726953811961878958567453378715647053338181994671644289406783777981977655249570772705939498632533153410931316337278527220180509920056267232694424164179780183662705135008620552, 15161495111935691676089788646064860521434708622555031295511963346060858731055598172307567569618358111884101982909539346778126903168709401980550765149477603233146289667776845205536782489116009498523316641669176819180800131108921368, 379588367794590758078346000479277337452159716045872563218007409164879958365904745918125545313387036491849930950570043227408010532695630564580581705233888788003436147621918133644944776786796263881395273820554053732160346504826888, 9111778545480532937076909154131622573492036570312447721130978820175856835080299493617053454217548042484781236530451340357837064599479934721528816963740488863425053922442555600270698659578185590873819405384988970805429029172232200, 758251227252808045622160845050351050195468549942233056841909761597310160072415133161544041694314196554449890109044968357793392067057119053673102426649975383726581201833030096873802416113444897483720325322264276675922612457594898, 2275307956184880684734742692189832301066073016003463631716942478696618789845834320207207262628565146771604744315631431079946081196996480813256244117410853018897310797810320145991936577707024348273342565871355145133623597582065696, 2369140044687821840114672880941023530914056160312979054798347696822052033946478328206069689021952692365545453374441643324680978745315368743921654957471738255626627236729962362705518569669757130174464906630133330361680118474088456, 12131823985892234099868933610473798981392786024526027112124182380824437305514090416613703657626524401350098614442152905017471321878647268638685766729544263059642519137189183046810259370368750145714695086976951552415699772784107528, 9097343631886350032815412520370244090349977918711708945027713160202550132972723135104342817390268690190722033572398281868977590109534232035775623329291512866146864864918615356874926237155680668824942726563499875464709033812824092, 4550058881308499954370577031340765566281651335034548488528559581208950995017896902408621869287492976869250262339899128185501177194135060941217160352183041085739348763402599503944233183307517939449482925029470358861411805722542096, 1516316701876686307463735309988871332702314480915481192016313801726852812446076835011640005287870984702457776867229342654272538743863920611982515241361231216708817767261056934759249663810304810858940340831707375220236973563551756, 379588367794623123695029925105961148561007888227852439994371637972111674076807867547351266736224838598025133968577299508225380350011176460389759945944789355365950163338494381126151175166262171191372467443819735238506265888997392, 11390415404069441462832946804120542064890360281686286511232843816490188457601492725709912315960100574974728480087172277780190331667362377360905666810660981998346993307605448717278375405245785854714436010209588014387662884882694168, 12140707972393150908747792590487433086333117363597056300010739949942910194437172873445128738327554481468036181732152708362449897949076125440523107382904073574876922708382060556366844318422692120824526285384635409450660040229879809, 40935628851909953835884826691495757527221582281803055046395194543230939242905942900974190589035467687936563477567200908474191445372980282533101981478938407712968923403928248191750866628252233429829601136421853435285931591861276692, 2274381679606386632141686652782997276897368199152914700518616442314335391382391392636570692531060247467208548834297164131997994384937283804653384480073690972716642906123855971321206544407531901556253501129911383728307688680988712, 6070631665830088378363587545921965533965034040448833748026437026891215762956294665506931423269755368485839346224871753943370503395014455589767986253179065506972232169042759438052412046478979613323347777263972564040940859364098064, 380143456000651684745229610651620693891809001008756171041990074890943095460568372900380317538056797097515629629387813128904548740127089271204539504514371565697409514713897473128605041699847786176925906852350436588124846327644168, 13650176824441864080788109128403961491017586030830208620681345576106039994714242576181991474491758461115431499275062046194481748607346742986281387175262857092575547457296798340971746373128229522724633529696726610788725854723801120, 7580840635478968285100870768347598069506148604641887414228752564062438497090988070541423510065979777859547607563850299971517565182027166663587116651960201101270686761419979018796780122648772700681535993061209168999641656842092556, 25017826609379619550373611480096806821808214357692220494815674138868652114679839139282829235652886581548210763227489770053500434801233383244891956845917666541264211183302344464971582581870004258306213116014576700937803129457479696, 9125102152836839417267931079512375803242542171131805528346817117491497573316168404199941996458753971494939070114338950433805501166109521532515353904910624033188624604983109118864391932982990793901587404371766942541310313581543488, 766394237482191920824290476644716079959363006811154537510140045321644063260141992061562540810303979134417611624614664066980968325178436470606011885402417270081667416518131140974913964596711404978735835548331668130937169168637953, 379588503347249955976125887201667262202565458201015685513742742323008556082546585482178756865729145383272514597658052960831031134831283589855240296715708146780533917973464265673112911419286104377765728772951321356596792168288264, 6857568820239506677596939379660584774848931914298847987985813544470283593791360769466150056853954480772517584904085071859359420815635091310543946789827654881235674266251779097965121877328936662822472972952588783217090694331039760, 21226020807766841449027467046725623038854548527584279941695739971230809668859713774929663690723194464341434884250811446125843383129192820780060584678770781376849163845521818856084654713484155888622881792161373526504692880425459730, 19797283940152704349899345160858362822048911098435448309900011472118547153869755794506986810201845559387795706163314303805820170949677281073434083189628009131004065780439565686351873153009675780113899536]
private def wVal (n : ℕ) : ℕ := (wWords[n / 64]! >>> (12 * (n % 64))) % 4096

private def okOne (n : ℕ) : Bool :=
  let p := wVal n
  (p < n) && isPractFast 12 p &&
  ((isPrime_small (n - p) && isPrime_small (n + p)) ||
   (isPractFast 13 (n - p) && isPractFast 13 (n + p)))

private lemma c0 : (List.range 1500).all (fun j => okOne (3 + j)) = true := by decide +kernel
private lemma c1 : (List.range 1498).all (fun j => okOne (1503 + j)) = true := by decide +kernel

private lemma okAll (n : ℕ) (h1 : 2 < n) (h2 : n ≤ 3000) : okOne n = true := by
  by_cases h0 : n < 1503
  · have := List.all_eq_true.mp c0 (n - 3) (List.mem_range.mpr (by omega))
    rwa [show 3 + (n - 3) = n by omega] at this
  · have := List.all_eq_true.mp c1 (n - 1503) (List.mem_range.mpr (by omega))
    rwa [show 1503 + (n - 1503) = n by omega] at this


end OeisA209312R1H1

theorem OMA.solution : OMA.R_oeis_a209312_R1.H1 := by
  intro n h1 h2
  have h := OeisA209312R1H1.okAll n h1 h2
  simp only [OeisA209312R1H1.okOne, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hpn, hpr⟩, hrhs⟩
  set p := OeisA209312R1H1.wVal n
  have hfin : {t : ℕ | OMA.S_oeis_a209312.P n t}.Finite := by
    refine (Set.finite_Iic n).subset fun a ha => ?_
    simp only [Set.mem_ofPred_eq, OMA.S_oeis_a209312.P] at ha
    simp only [Set.mem_Iic]; omega
  unfold OMA.S_oeis_a209312.a
  refine (Set.ncard_pos hfin).mpr ⟨p, OeisA209312R1H1.isPractFast_spec 12 p (by omega) hpr, hpn, ?_⟩
  rcases hrhs with ⟨h1p, h2p⟩ | ⟨h1r, h2r⟩
  · left; exact ⟨(OeisA209312R1H1.isPrime_small_iff _ (by omega)).mp h1p,
      (OeisA209312R1H1.isPrime_small_iff _ (by omega)).mp h2p⟩
  · right; exact ⟨OeisA209312R1H1.isPractFast_spec 13 _ (by omega) h1r,
      OeisA209312R1H1.isPractFast_spec 13 _ (by omega) h2r⟩
