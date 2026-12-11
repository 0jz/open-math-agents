import OMAReductions.R_mo_363012_R1

-- Step mo-363012.R1.H1: hypothesis H1 of reduction mo-363012.R1
-- Credit: @green-notes

open OMA.S_mo_363012

private def twinP (n : ℕ) : Prop := n.Prime ∧ (n + 2).Prime
private instance (n : ℕ) : Decidable (twinP n) := by unfold twinP; infer_instance

private lemma pi2_step (n : ℕ) : pi2 (n + 1) = pi2 n + if twinP (n + 1) then 1 else 0 := by
  unfold pi2
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : twinP (n + 1)
  · simp [twinP] at h
    simp [twinP, h, Finset.mem_filter]
  · change ¬ ((n + 1).Prime ∧ (n + 1 + 2).Prime) at h
    simp [twinP, h]

private def twins : List ℕ :=
  [3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311, 347]

private lemma twins_nodup : twins.Nodup := by decide

private lemma twins_ok_bool : twins.all (fun p => decide (p.Prime ∧ (p + 2).Prime)) = true := by
  decide +kernel

private lemma twins_ok : ∀ p ∈ twins, twinP p := by
  intro p hp
  have h := twins_ok_bool
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h p hp)

private def twBound (y : ℕ) : ℕ := twins.countP (fun p => decide (p ≤ y))

private lemma twBound_mono {a b : ℕ} (hab : a ≤ b) : twBound a ≤ twBound b := by
  unfold twBound
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  generalize twins = L
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons]
    by_cases ha : hd ≤ a <;> by_cases hb : hd ≤ b <;> simp [ha, hb] <;> omega

private lemma twBound_le_pi2 (y : ℕ) : twBound y ≤ pi2 y := by
  unfold twBound pi2
  have hsub : (twins.filter (fun p => decide (p ≤ y))).toFinset ⊆
      (Finset.range (y + 1)).filter (fun p => p.Prime ∧ (p + 2).Prime) := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp
    have ht := twins_ok p hp.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht.1, ht.2⟩
  have hcard := Finset.card_le_card hsub
  have hnodup : (twins.filter (fun p => decide (p ≤ y))).Nodup := twins_nodup.filter _
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  rw [← List.countP_eq_length_filter] at hcard
  exact hcard

private def s1 : ℕ := 4469269309980865699858008332735282042493121940197464459241187147907254676691182325600624766055634475896677286062162016951251294270648856648811216335361365
private def s2 : ℕ := 2681561585988519419914804999641169225495873164118478675544712288744352806014709395360374859633380685538006371637297210170750776562389313989286729801216819
private def s4 : ℕ := 788694584114270417622001470482696831028197989446611375160209496689515531180796880988345546950994319275884226952146238285514934283055680585084332294475535
private def s8 : ℕ := 52170458871371973150093482483291230068013096578180518979469110675960171323243373450590950576524916061050707619402669458574917831953099493954994743214335
private def s16 : ℕ := 204583791292591926691396081575382549208529011407180575518006033900266475884974090617542369930984076593222635430161375266700549045759594884514604711935
private def s32 : ℕ := 3121748549589153507255220667214744133005063442417264435278786581112765113115492710770662312255297115872319494912905282327171554901817584187867135
private def s64 : ℕ := 726838724295606890509921801691610055143498307623095356558689689527106077364635040561028680485123622079561121241075102686324128571457535
private def s128 : ℕ := 39402006196394479212279040100143613804963947181228130472524722419237033863644280909115546629308921431406146628878335
private def s256 : ℕ := 115792089237316195423570985008687907853269984665640564039457584007913129639935

private def laneStep (x s w : ℕ) : ℕ := (x &&& s) + ((x >>> w) &&& s)

private def pop512 (x : ℕ) : ℕ :=
  let x := laneStep x s1 1
  let x := laneStep x s2 2
  let x := laneStep x s4 4
  let x := laneStep x s8 8
  let x := laneStep x s16 16
  let x := laneStep x s32 32
  let x := laneStep x s64 64
  let x := laneStep x s128 128
  (laneStep x s256 256) &&& 511

private def bitCount (n w : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => bitCount k w + if w.testBit k then 1 else 0

private lemma bitCount_congr {n a b : ℕ} (h : ∀ i < n, a.testBit i = b.testBit i) :
    bitCount n a = bitCount n b := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [bitCount]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private lemma bitCount_mono {a b : ℕ} (hab : a ≤ b) (w : ℕ) :
    bitCount a w ≤ bitCount b w := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have := ih (by omega)
      simp only [bitCount]
      omega

private lemma bitCount_add (a b w : ℕ) :
    bitCount (a + b) w = bitCount a w + bitCount b (w >>> a) := by
  induction b with
  | zero => simp [bitCount]
  | succ b ih =>
    rw [← Nat.add_assoc, bitCount, ih, Nat.add_assoc]
    congr 1
    simp [bitCount, Nat.testBit_shiftRight]

private lemma bitCount_le (n w : ℕ) : bitCount n w ≤ n := by
  induction n with
  | zero => simp [bitCount]
  | succ k ih =>
    simp only [bitCount]
    split <;> omega

private lemma lt_pow_of_testBit_false {a n m : ℕ} (hn : n ≤ m)
    (h : ∀ i, n ≤ i → i < m → a.testBit i = false) : a % 2 ^ m < 2 ^ n := by
  induction m with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    exact Nat.mod_lt _ (by decide)
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact Nat.mod_lt _ (by positivity)
    · have hm : a.testBit m = false := h m (by omega) (by omega)
      have hdiv : (a / 2 ^ m) % 2 = 0 := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow] at hm
        omega
      have heq : a % 2 ^ (m + 1) = a % 2 ^ m := by
        rw [Nat.pow_succ, Nat.mod_mul, hdiv, mul_zero, add_zero]
      rw [heq]
      exact ih (by omega) (fun i hi1 hi2 => h i hi1 (by omega))

private lemma add_div_eq_of_mod_lt {a b M : ℕ} (hM : 0 < M) (hlt : a % M + b % M < M) :
    (a + b) / M = a / M + b / M := by
  have heq : a + b = (a % M + b % M) + M * (a / M + b / M) := by
    have ha := Nat.div_add_mod a M
    have hb := Nat.div_add_mod b M
    linarith
  rw [heq, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hlt, zero_add]

private lemma add_mod_eq_of_mod_lt {a b M : ℕ} (hlt : a % M + b % M < M) :
    (a + b) % M = a % M + b % M := by
  have heq : a + b = (a % M + b % M) + M * (a / M + b / M) := by
    have ha := Nat.div_add_mod a M
    have hb := Nat.div_add_mod b M
    linarith
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma mod_eq_of_testBit_lt {a b n : ℕ} (h : ∀ i < n, a.testBit i = b.testBit i) :
    a % 2 ^ n = b % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · simp [hi, h i hi]
  · simp [hi]

private lemma laneStep_spec {x s w k : ℕ} (hw : 0 < w)
    (hs : ∀ i, i < 512 → s.testBit i = decide ((i / w) % 2 = 0))
    (hk : (2 * k + 2) * w ≤ 512) :
    ((laneStep x s w) >>> (2 * k * w)) % 2 ^ (2 * w) =
      (x >>> (2 * k * w)) % 2 ^ w + (x >>> ((2 * k + 1) * w)) % 2 ^ w := by
  unfold laneStep
  set a := x &&& s
  set b := (x >>> w) &&& s
  set m := 2 * k * w
  have hm_div : (a + b) / 2 ^ m = a / 2 ^ m + b / 2 ^ m := by
    rcases k with _ | k'
    · simp [m]
    · apply add_div_eq_of_mod_lt (by positivity)
      have hm_eq : m = (2 * k' + 2) * w := by dsimp [m]; ring
      have hmw : m - w = (2 * k' + 1) * w := by
        rw [hm_eq, show 2 * k' + 2 = (2 * k' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
      have hodd : ∀ i, m - w ≤ i → i < m → s.testBit i = false := by
        intro i hi1 hi2
        have hi512 : i < 512 := by
          have : m ≤ (2 * (k' + 1) + 2) * w := by dsimp [m]; nlinarith
          omega
        rw [hs i hi512]
        have hidiv : i / w = 2 * k' + 1 :=
          Nat.div_eq_of_lt_le (by rw [← hmw]; exact hi1) (by rw [← hm_eq]; exact hi2)
        rw [hidiv]
        simp [Nat.add_mod]
      have ha_lt : a % 2 ^ m < 2 ^ (m - w) :=
        lt_pow_of_testBit_false (Nat.sub_le m w) (fun i hi1 hi2 => by
          simp [a, hodd i hi1 hi2])
      have hb_lt : b % 2 ^ m < 2 ^ (m - w) :=
        lt_pow_of_testBit_false (Nat.sub_le m w) (fun i hi1 hi2 => by
          simp [b, hodd i hi1 hi2])
      have hpow : 2 ^ (m - w) + 2 ^ (m - w) ≤ 2 ^ m := by
        have h1 : 2 ^ (m - w) + 2 ^ (m - w) = 2 ^ (m - w + 1) := by rw [Nat.pow_succ]; omega
        rw [h1]
        have hwle : w ≤ m := by rw [hm_eq]; nlinarith
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
  rw [Nat.shiftRight_eq_div_pow, hm_div]
  have hodd2 : ∀ i, w ≤ i → i < 2 * w → s.testBit (m + i) = false := by
    intro i hi1 hi2
    have hi512 : m + i < 512 := by
      have : m + 2 * w = (2 * k + 2) * w := by dsimp [m]; ring
      omega
    rw [hs (m + i) hi512]
    have h1 : (2 * k + 1) * w ≤ m + i := by dsimp [m]; nlinarith
    have h2 : m + i < (2 * k + 2) * w := by dsimp [m]; nlinarith
    have hidiv : (m + i) / w = 2 * k + 1 := Nat.div_eq_of_lt_le h1 h2
    rw [hidiv]
    simp [Nat.add_mod]
  have ha2 : (a / 2 ^ m) % 2 ^ (2 * w) < 2 ^ w :=
    lt_pow_of_testBit_false (by omega) (fun i hi1 hi2 => by
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      simp [a, hodd2 i hi1 hi2])
  have hb2 : (b / 2 ^ m) % 2 ^ (2 * w) < 2 ^ w :=
    lt_pow_of_testBit_false (by omega) (fun i hi1 hi2 => by
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      simp [b, hodd2 i hi1 hi2])
  have hsum_lt : (a / 2 ^ m) % 2 ^ (2 * w) + (b / 2 ^ m) % 2 ^ (2 * w) < 2 ^ (2 * w) := by
    have hp : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      have h1 : 2 ^ w + 2 ^ w = 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
      rw [h1]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [add_mod_eq_of_mod_lt hsum_lt]
  have ha_w : (a / 2 ^ m) % 2 ^ (2 * w) = (x >>> m) % 2 ^ w := by
    have hlt_w : (a / 2 ^ m) % 2 ^ (2 * w) = (a / 2 ^ m) % 2 ^ w := by
      have hd : 2 ^ w ∣ 2 ^ (2 * w) := Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd (a / 2 ^ m) hd, Nat.mod_eq_of_lt ha2]
    rw [hlt_w]
    apply mod_eq_of_testBit_lt
    intro i hi
    have hi512 : m + i < 512 := by
      have : m + 2 * w = (2 * k + 2) * w := by dsimp [m]; ring
      omega
    have heven : s.testBit (m + i) = true := by
      rw [hs (m + i) hi512]
      have hidiv : (m + i) / w = 2 * k :=
        Nat.div_eq_of_lt_le (by dsimp [m]; omega) (by dsimp [m]; nlinarith)
      simp [hidiv]
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    simp [a, heven]
  have hb_w : (b / 2 ^ m) % 2 ^ (2 * w) = (x >>> ((2 * k + 1) * w)) % 2 ^ w := by
    have hlt_w : (b / 2 ^ m) % 2 ^ (2 * w) = (b / 2 ^ m) % 2 ^ w := by
      have hd : 2 ^ w ∣ 2 ^ (2 * w) := Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd (b / 2 ^ m) hd, Nat.mod_eq_of_lt hb2]
    rw [hlt_w]
    apply mod_eq_of_testBit_lt
    intro i hi
    have hi512 : m + i < 512 := by
      have : m + 2 * w = (2 * k + 2) * w := by dsimp [m]; ring
      omega
    have heven : s.testBit (m + i) = true := by
      rw [hs (m + i) hi512]
      have hidiv : (m + i) / w = 2 * k :=
        Nat.div_eq_of_lt_le (by dsimp [m]; omega) (by dsimp [m]; nlinarith)
      simp [hidiv]
    have hmw : w + (m + i) = (2 * k + 1) * w + i := by dsimp [m]; ring
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    simp [b, Nat.testBit_shiftRight, heven, hmw]
  rw [ha_w, hb_w]

private lemma lane_inv {x x_in s w : ℕ} (hw : 0 < w)
    (hs : ∀ i, i < 512 → s.testBit i = decide ((i / w) % 2 = 0))
    (hin : ∀ k, (k + 1) * w ≤ 512 → (x_in >>> (k * w)) % 2 ^ w = bitCount w (x >>> (k * w))) :
    ∀ k, (k + 1) * (2 * w) ≤ 512 →
      ((laneStep x_in s w) >>> (k * (2 * w))) % 2 ^ (2 * w) = bitCount (2 * w) (x >>> (k * (2 * w))) := by
  intro k hk
  have hk2 : (2 * k + 2) * w ≤ 512 := by linarith
  have h1 : (2 * k + 1) * w ≤ 512 := by linarith
  have h2 : (2 * k + 1 + 1) * w ≤ 512 := by linarith
  have hkm : k * (2 * w) = 2 * k * w := by ring
  rw [hkm, laneStep_spec hw hs hk2, hin (2 * k) h1, hin (2 * k + 1) h2]
  rw [show 2 * w = w + w by omega, bitCount_add]
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  have heq : 2 * k * w + w = (2 * k + 1) * w := by ring
  rw [heq]

private lemma s1_spec : ∀ i, i < 512 → s1.testBit i = decide ((i / 1) % 2 = 0) := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 512, s1.testBit j.1 = decide ((j.1 / 1) % 2 = 0)) ⟨i, hi⟩
private lemma s2_spec : ∀ i, i < 512 → s2.testBit i = decide ((i / 2) % 2 = 0) := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 512, s2.testBit j.1 = decide ((j.1 / 2) % 2 = 0)) ⟨i, hi⟩
private lemma s4_spec : ∀ i, i < 512 → s4.testBit i = decide ((i / 4) % 2 = 0) := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 512, s4.testBit j.1 = decide ((j.1 / 4) % 2 = 0)) ⟨i, hi⟩
private lemma s8_spec : ∀ i, i < 512 → s8.testBit i = decide ((i / 8) % 2 = 0) := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 512, s8.testBit j.1 = decide ((j.1 / 8) % 2 = 0)) ⟨i, hi⟩
private lemma s16_spec : ∀ i, i < 512 → s16.testBit i = decide ((i / 16) % 2 = 0) := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 512, s16.testBit j.1 = decide ((j.1 / 16) % 2 = 0)) ⟨i, hi⟩
private lemma s32_spec : ∀ i, i < 512 → s32.testBit i = decide ((i / 32) % 2 = 0) := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 512, s32.testBit j.1 = decide ((j.1 / 32) % 2 = 0)) ⟨i, hi⟩
private lemma s64_spec : ∀ i, i < 512 → s64.testBit i = decide ((i / 64) % 2 = 0) := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 512, s64.testBit j.1 = decide ((j.1 / 64) % 2 = 0)) ⟨i, hi⟩
private lemma s128_spec : ∀ i, i < 512 → s128.testBit i = decide ((i / 128) % 2 = 0) := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 512, s128.testBit j.1 = decide ((j.1 / 128) % 2 = 0)) ⟨i, hi⟩
private lemma s256_spec : ∀ i, i < 512 → s256.testBit i = decide ((i / 256) % 2 = 0) := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 512, s256.testBit j.1 = decide ((j.1 / 256) % 2 = 0)) ⟨i, hi⟩

private lemma land_511_eq_mod (y : ℕ) : y &&& 511 = y % 2 ^ 9 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, Nat.testBit_mod_two_pow]
  by_cases hi : i < 9
  · have hb : (511 : ℕ).testBit i = true :=
      (by decide +kernel : ∀ j : Fin 9, (511 : ℕ).testBit j.1 = true) ⟨i, hi⟩
    simp [hi, hb]
  · have hb : (511 : ℕ).testBit i = false := by
      apply Nat.testBit_lt_two_pow
      calc 511 < 2 ^ 9 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [hi, hb]

private lemma pop512_eq_bitCount {x : ℕ} (hx : x < 2 ^ 390) :
    pop512 x = bitCount 390 x := by
  have h0 : ∀ k, (k + 1) * 1 ≤ 512 → (x >>> (k * 1)) % 2 ^ 1 = bitCount 1 (x >>> (k * 1)) := by
    intro k _
    simp only [bitCount, Nat.testBit, Nat.shiftRight_zero, Nat.pow_one, Nat.zero_add,
      Nat.land_comm 1, Nat.and_one_is_mod, Nat.mul_one]
    rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h]
  have h1 := lane_inv (by decide) s1_spec h0
  have h2 := lane_inv (by decide) s2_spec h1
  have h3 := lane_inv (by decide) s4_spec h2
  have h4 := lane_inv (by decide) s8_spec h3
  have h5 := lane_inv (by decide) s16_spec h4
  have h6 := lane_inv (by decide) s32_spec h5
  have h7 := lane_inv (by decide) s64_spec h6
  have h8 := lane_inv (by decide) s128_spec h7
  have h9 := lane_inv (by decide) s256_spec h8 0 (by decide)
  simp only [Nat.zero_mul, Nat.shiftRight_zero] at h9
  have hbc : bitCount 512 x = bitCount 390 x := by
    rw [show (512 : ℕ) = 390 + 122 by decide, bitCount_add]
    have hz : bitCount 122 (x >>> 390) = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
      clear hx h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
      induction 122 with
      | zero => rfl
      | succ n ih => simp [bitCount, ih]
    omega
  have hle : bitCount 390 x ≤ 390 := bitCount_le 390 x
  unfold pop512
  rw [land_511_eq_mod]
  have hd : 2 ^ 9 ∣ 2 ^ 512 := Nat.pow_dvd_pow 2 (by decide)
  rw [← Nat.mod_mod_of_dvd _ hd]
  change (laneStep (laneStep (laneStep (laneStep (laneStep (laneStep (laneStep (laneStep (laneStep x s1 1) s2 2) s4 4) s8 8) s16 16) s32 32) s64 64) s128 128) s256 256) % 2 ^ 512 % 2 ^ 9 = _
  rw [h9, hbc]
  exact Nat.mod_eq_of_lt (by omega)

private lemma testBit_two_pow_sub_one (n i : ℕ) : (2 ^ n - 1).testBit i = decide (i < n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hpow : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.pow_succ']
      omega
    rw [hpow]
    cases i with
    | zero => simp [Nat.testBit]
    | succ i =>
      rw [Nat.testBit_succ, show (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 by omega, ih]
      simp

private lemma land_mask_eq_mod (w hi : ℕ) : w &&& ((1 <<< hi) - 1) = w % 2 ^ hi := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, Nat.testBit_mod_two_pow, testBit_two_pow_sub_one, Bool.and_comm]

private lemma pop512_mask_eq_bitCount {w hi : ℕ} (hhi : hi ≤ 390) :
    pop512 (w &&& ((1 <<< hi) - 1)) = bitCount hi w := by
  rw [land_mask_eq_mod]
  have hlt : w % 2 ^ hi < 2 ^ 390 :=
    (Nat.mod_lt w (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hhi)
  rw [pop512_eq_bitCount hlt]
  have hsplit : 390 = hi + (390 - hi) := by omega
  rw [hsplit, bitCount_add]
  have h1 : bitCount hi (w % 2 ^ hi) = bitCount hi w :=
    bitCount_congr (fun i hlti => by simp [Nat.testBit_mod_two_pow, hlti])
  have h2 : bitCount (390 - hi) ((w % 2 ^ hi) >>> hi) = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.mod_lt w (by positivity))]
    clear h1 hlt hsplit
    induction 390 - hi with
    | zero => rfl
    | succ k ih => simp [bitCount, ih]
  rw [h1]
  change bitCount hi w + bitCount (390 - hi) ((w % 2 ^ hi) >>> hi) = bitCount hi w
  rw [h2, add_zero]

private def ok7 (n : ℕ) : Bool :=
  Nat.blt 0 (n % 2) && Nat.blt 0 (n % 3) && Nat.blt 0 ((n + 2) % 3) &&
  Nat.blt 0 (n % 5) && Nat.blt 0 ((n + 2) % 5) &&
  Nat.blt 0 (n % 7) && Nat.blt 0 ((n + 2) % 7)

private def ok11 (n : ℕ) : Bool :=
  ok7 n && Nat.blt 0 (n % 11) && Nat.blt 0 ((n + 2) % 11)

private def okp13 (n : ℕ) : Bool :=
  Nat.blt 0 (n % 13) && Nat.blt 0 ((n + 2) % 13)

private def okp17 (n : ℕ) : Bool :=
  Nat.blt 0 (n % 17) && Nat.blt 0 ((n + 2) % 17)

private lemma mod_eq_mod_of_dvd {a b M : ℕ} (hd : b ∣ M) : a % b = (a % M) % b :=
  (Nat.mod_mod_of_dvd a hd).symm

private lemma add2_mod_eq_of_dvd {a b M : ℕ} (hd : b ∣ M) : (a + 2) % b = (a % M + 2) % b := by
  rw [Nat.add_mod, Nat.add_mod (a % M), Nat.mod_mod_of_dvd a hd]

private lemma ok7_mod (n : ℕ) : ok7 n = ok7 (n % 210) := by
  unfold ok7
  rw [mod_eq_mod_of_dvd (by decide : 2 ∣ 210),
      mod_eq_mod_of_dvd (by decide : 3 ∣ 210),
      add2_mod_eq_of_dvd (by decide : 3 ∣ 210),
      mod_eq_mod_of_dvd (by decide : 5 ∣ 210),
      add2_mod_eq_of_dvd (by decide : 5 ∣ 210),
      mod_eq_mod_of_dvd (by decide : 7 ∣ 210),
      add2_mod_eq_of_dvd (by decide : 7 ∣ 210)]

private lemma ok11_mod (n : ℕ) : ok11 n = ok11 (n % 2310) := by
  unfold ok11
  have h7 : ok7 n = ok7 (n % 2310) := by
    rw [ok7_mod n, ok7_mod (n % 2310), Nat.mod_mod_of_dvd n (by decide : 210 ∣ 2310)]
  rw [h7,
      mod_eq_mod_of_dvd (by decide : 11 ∣ 2310),
      add2_mod_eq_of_dvd (by decide : 11 ∣ 2310)]

private lemma okp13_mod (n : ℕ) : okp13 n = okp13 (n % 13) := by
  unfold okp13
  rw [Nat.mod_mod, add2_mod_eq_of_dvd (by decide : 13 ∣ 13)]

private lemma okp17_mod (n : ℕ) : okp17 n = okp17 (n % 17) := by
  unfold okp17
  rw [Nat.mod_mod, add2_mod_eq_of_dvd (by decide : 17 ∣ 17)]

private lemma prime_mod_ne_zero {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q < p) :
    Nat.blt 0 (p % q) = true := by
  have hne : p % q ≠ 0 := by
    intro h
    have hd : q ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
    · exact hq.ne_one h1
    · omega
  simp [Nat.blt_eq, Nat.pos_of_ne_zero hne]

private lemma twin_ok7 {p : ℕ} (hp : 7 < p) (ht : twinP p) : ok7 p = true := by
  have h2 := prime_mod_ne_zero (by decide : Nat.Prime 2) ht.1 (by omega)
  have h3 := prime_mod_ne_zero (by decide : Nat.Prime 3) ht.1 (by omega)
  have h3' := prime_mod_ne_zero (by decide : Nat.Prime 3) ht.2 (by omega)
  have h5 := prime_mod_ne_zero (by decide : Nat.Prime 5) ht.1 (by omega)
  have h5' := prime_mod_ne_zero (by decide : Nat.Prime 5) ht.2 (by omega)
  have h7 := prime_mod_ne_zero (by decide : Nat.Prime 7) ht.1 (by omega)
  have h7' := prime_mod_ne_zero (by decide : Nat.Prime 7) ht.2 (by omega)
  unfold ok7
  simp [h2, h3, h3', h5, h5', h7, h7']

private lemma twin_ok11 {p : ℕ} (hp : 11 < p) (ht : twinP p) : ok11 p = true := by
  have h7 := twin_ok7 (by omega) ht
  have h11 := prime_mod_ne_zero (by decide : Nat.Prime 11) ht.1 (by omega)
  have h11' := prime_mod_ne_zero (by decide : Nat.Prime 11) ht.2 (by omega)
  unfold ok11
  simp [h7, h11, h11']

private lemma twin_okp13 {p : ℕ} (hp : 13 < p) (ht : twinP p) : okp13 p = true := by
  have h13 := prime_mod_ne_zero (by decide : Nat.Prime 13) ht.1 (by omega)
  have h13' := prime_mod_ne_zero (by decide : Nat.Prime 13) ht.2 (by omega)
  unfold okp13
  simp [h13, h13']

private lemma twin_okp17 {p : ℕ} (hp : 17 < p) (ht : twinP p) : okp17 p = true := by
  have h17 := prime_mod_ne_zero (by decide : Nat.Prime 17) ht.1 (by omega)
  have h17' := prime_mod_ne_zero (by decide : Nat.Prime 17) ht.2 (by omega)
  unfold okp17
  simp [h17, h17']

private def m7 : ℕ := 271170229173533074160921366708417164432363268249308306142318889215453462651155155706341922834432
private def m11 : ℕ := 302039896985956506451350216851350480690173456482539878308429854804237907674937171454531651875008571335978282998174463000037596994843037010256464579066039508232528780641074182295379353200667663048964897148408946959604933209768041990335674343851380489040249491261065842963359521146512435585671887059886746433553150908942913321254584728521815157021267522401281963518261410199575605561499325201532937312968488979670695719067413269408696266169987862389167437795647898692368261095226360408864403481307108147831157981855400349555772339526285793088564398442307305108596413321100854778370564357236429530166291998114583372095099090073935523260843448845385384232831301223029617561526759884931703574583546395295902345080328039760056116537152346052542700662615428771177321575444228402300077933676237475782953694204877370163200
private def m13 : ℕ := 15490346723193546631831674329818091985968065417709281714863542686238708528313943222966945925866542850132406086931134273534
private def m17 : ℕ := 165257687828472207563518497155402738031581524855605897350981107570391752245306709439777389841177154984387068450060866781182

private lemma m7_spec : ∀ i < 342, m7.testBit i = ok7 i := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 342, m7.testBit j.1 = ok7 j.1) ⟨i, hi⟩
private lemma m11_spec : ∀ i < 2700, m11.testBit i = ok11 i := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 2700, m11.testBit j.1 = ok11 j.1) ⟨i, hi⟩
private lemma m13_spec : ∀ i < 403, m13.testBit i = okp13 i := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 403, m13.testBit j.1 = okp13 j.1) ⟨i, hi⟩
private lemma m17_spec : ∀ i < 407, m17.testBit i = okp17 i := by
  intro i hi; exact (by decide +kernel : ∀ j : Fin 407, m17.testBit j.1 = okp17 j.1) ⟨i, hi⟩

private lemma pi2_add_le_bitCount (x w y : ℕ)
    (hw : ∀ i < y, twinP (x + 1 + i) → w.testBit i = true) :
    pi2 (x + y) ≤ pi2 x + bitCount y w := by
  induction y with
  | zero => simp [bitCount]
  | succ y ih =>
    have ih' := ih (fun i hi => hw i (by omega))
    rw [show x + (y + 1) = (x + y) + 1 by omega, pi2_step, bitCount]
    by_cases ht : twinP (x + y + 1)
    · have hw1 : w.testBit y = true := hw y (by omega) (by convert ht using 1; omega)
      rw [if_pos ht, if_pos hw1]
      omega
    · rw [if_neg ht]
      omega

private def mask132 : ℕ := (1 <<< 132) - 1
private def mask264 : ℕ := (1 <<< 264) - 1
private def mask342 : ℕ := (1 <<< 342) - 1
private def mask390 : ℕ := (1 <<< 390) - 1

private def t1 : List (ℕ × ℕ × ℕ) :=
  [(2,2,0),(3,4,1),(5,10,2),(11,16,3),(17,28,4),(29,40,5),(41,58,6),(59,70,7),(71,100,8),(101,106,9),(107,132,10)]
private def t2 : List (ℕ × ℕ × ℕ) :=
  [(133,136,10),(137,148,11),(149,178,12),(179,190,13),(191,196,14),(197,226,15),(227,238,16),(239,264,17)]
private def t3 : List (ℕ × ℕ × ℕ) :=
  [(265,268,17),(269,280,18),(281,310,19),(311,342,20)]
private def t4 : List (ℕ × ℕ × ℕ) :=
  [(343,346,20),(347,390,21)]

private def chkPairs (w : ℕ) (ps : List (ℕ × ℕ × ℕ)) : Bool :=
  ps.all fun p => Nat.ble (pop512 (w &&& ((1 <<< p.2.1) - 1))) (p.2.2 + 1)

private lemma pairs_tw_ok :
    (t1 ++ t2 ++ t3 ++ t4).all (fun p => Nat.ble p.2.2 (twBound p.1) && Nat.ble p.2.1 390) = true := by
  decide +kernel

private lemma chkPairs_bound {w y lo hi tv : ℕ} {ps : List (ℕ × ℕ × ℕ)}
    (hps : ∀ p ∈ ps, p.2.2 ≤ twBound p.1 ∧ p.2.1 ≤ 390)
    (hchk : chkPairs w ps = true)
    (hmem : (lo, hi, tv) ∈ ps) (hlo : lo ≤ y) (hhi : y ≤ hi) :
    bitCount y w ≤ pi2 y + 1 := by
  have h1 := hps (lo, hi, tv) hmem
  change tv ≤ twBound lo ∧ hi ≤ 390 at h1
  unfold chkPairs at hchk
  rw [List.all_eq_true] at hchk
  have h2 := hchk (lo, hi, tv) hmem
  change Nat.ble (pop512 (w &&& ((1 <<< hi) - 1))) (tv + 1) = true at h2
  rw [Nat.ble_eq, pop512_mask_eq_bitCount h1.2] at h2
  have hbm := bitCount_mono hhi w
  have htm := twBound_mono hlo
  have htp := twBound_le_pi2 y
  omega

private def allN (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allN k f && f k

private lemma allN_spec {n : ℕ} {f : ℕ → Bool} (h : allN n f = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [allN, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
    · exact h.2
    · exact ih h.1 k hlt

private lemma tier1_ok :
    allN 210 (fun r => chkPairs ((m7 >>> r) &&& mask132) t1) = true := by
  decide +kernel

private lemma tier2_ok :
    allN 2310 (fun r => chkPairs ((m11 >>> r) &&& mask264) t2) = true := by
  decide +kernel

private lemma tier3_ok :
    allN 2310 (fun r0 =>
      let w0 := (m11 >>> r0) &&& mask342
      chkPairs w0 t3 || allN 13 (fun k1 =>
        let r1 := r0 + k1 * 2310
        chkPairs (w0 &&& (m13 >>> (r1 % 13))) t3)) = true := by
  decide +kernel

private lemma tier4_ok :
    allN 2310 (fun r0 =>
      let w0 := (m11 >>> r0) &&& mask390
      chkPairs w0 t4 || allN 13 (fun k1 =>
        let r1 := r0 + k1 * 2310
        let w1 := w0 &&& (m13 >>> (r1 % 13))
        chkPairs w1 t4 || allN 17 (fun k2 =>
          let r2 := r1 + k2 * 30030
          chkPairs (w1 &&& (m17 >>> (r2 % 17))) t4))) = true := by
  decide +kernel

private def twinB (n : ℕ) : Bool := decide (n.Prime ∧ (n + 2).Prime)

private def pi2ListAux : ℕ → List ℕ × ℕ
  | 0 => ([0], 0)
  | n + 1 =>
    let p := pi2ListAux n
    let nxt := p.2 + if twinB (n + 1) then 1 else 0
    (p.1 ++ [nxt], nxt)

private def pi2List (n : ℕ) : List ℕ := (pi2ListAux n).1

private def checkFinite : Bool :=
  let tbl := pi2List 408
  (List.range 16).all fun dx =>
    let x := dx + 2
    (List.range 389).all fun dy =>
      let y := dy + 2
      Nat.ble tbl[x + y]! (tbl[x]! + tbl[y]! + 1)

private lemma pi2ListAux_snd (n : ℕ) : (pi2ListAux n).2 = pi2 n := by
  induction n with
  | zero => exact (by decide : 0 = pi2 0)
  | succ n ih =>
    simp only [pi2ListAux, ih, pi2_step, twinB, twinP, decide_eq_true_eq]

private lemma pi2ListAux_length (n : ℕ) : (pi2ListAux n).1.length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pi2ListAux, ih]

private lemma pi2List_length (n : ℕ) : (pi2List n).length = n + 1 := pi2ListAux_length n

private lemma pi2List_getElem_lt (n : ℕ) :
    ∀ i (hi : i ≤ n), (pi2List n)[i]'(by rw [pi2List_length]; omega) = pi2 i := by
  unfold pi2List
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    have h0 : pi2 0 = 0 := by decide
    simp [pi2ListAux, h0]
  | succ n ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · simp only [pi2ListAux]
      rw [List.getElem_append_right (by rw [pi2ListAux_length])]
      have hidx : n + 1 - (pi2ListAux n).1.length = 0 := by rw [pi2ListAux_length]; omega
      simp only [hidx, List.getElem_cons_zero]
      simp only [pi2ListAux_snd, pi2_step, twinB, twinP, decide_eq_true_eq]
    · simp only [pi2ListAux]
      rw [List.getElem_append_left (by rw [pi2ListAux_length]; omega)]
      exact ih i (by omega)

private lemma finite_ok : checkFinite = true := by
  decide +kernel

private lemma m7_shift_testBit {x y i : ℕ} (hy : y ≤ 132) (hi : i < y) :
    (((m7 >>> ((x + 1) % 210)) &&& mask132).testBit i) = ok7 (x + 1 + i) := by
  have hi132 : i < 132 := by omega
  have hm : mask132 = 2 ^ 132 - 1 := by simp [mask132, Nat.shiftLeft_eq]
  rw [Nat.testBit_land, hm, testBit_two_pow_sub_one, decide_eq_true hi132, Bool.and_true]
  rw [Nat.testBit_shiftRight]
  have hlt : (x + 1) % 210 + i < 342 := by
    have := Nat.mod_lt (x + 1) (by decide : 0 < 210)
    omega
  rw [m7_spec _ hlt, ok7_mod (x + 1 + i)]
  have heq : (x + 1 + i) % 210 = ((x + 1) % 210 + i) % 210 := by
    simp [Nat.add_mod]
  rw [ok7_mod ((x + 1) % 210 + i), heq]

private lemma m11_shift_testBit {x y M : ℕ} {mask : ℕ} (hm : mask = 2 ^ M - 1)
    (hM : M ≤ 390) (hy : y ≤ M) (i : ℕ) (hi : i < y) :
    (((m11 >>> ((x + 1) % 2310)) &&& mask).testBit i) = ok11 (x + 1 + i) := by
  have hiM : i < M := by omega
  rw [Nat.testBit_land, hm, testBit_two_pow_sub_one, decide_eq_true hiM, Bool.and_true]
  rw [Nat.testBit_shiftRight]
  have hlt : (x + 1) % 2310 + i < 2700 := by
    have := Nat.mod_lt (x + 1) (by decide : 0 < 2310)
    omega
  rw [m11_spec _ hlt, ok11_mod (x + 1 + i)]
  have heq : (x + 1 + i) % 2310 = ((x + 1) % 2310 + i) % 2310 := by
    simp [Nat.add_mod]
  rw [ok11_mod ((x + 1) % 2310 + i), heq]

private lemma m13_shift_testBit {x y i : ℕ} (hy : y ≤ 390) (hi : i < y) :
    ((m13 >>> (((x + 1) % 30030) % 13)).testBit i) = okp13 (x + 1 + i) := by
  rw [Nat.testBit_shiftRight]
  have hmod13 : ((x + 1) % 30030) % 13 = (x + 1) % 13 :=
    Nat.mod_mod_of_dvd (x + 1) (by decide : 13 ∣ 30030)
  rw [hmod13]
  have hlt : (x + 1) % 13 + i < 403 := by
    have := Nat.mod_lt (x + 1) (by decide : 0 < 13)
    omega
  rw [m13_spec _ hlt, okp13_mod (x + 1 + i)]
  have heq : (x + 1 + i) % 13 = ((x + 1) % 13 + i) % 13 := by
    simp [Nat.add_mod]
  rw [okp13_mod ((x + 1) % 13 + i), heq]

private lemma m17_shift_testBit {x y i : ℕ} (hy : y ≤ 390) (hi : i < y) :
    ((m17 >>> (((x + 1) % 510510) % 17)).testBit i) = okp17 (x + 1 + i) := by
  rw [Nat.testBit_shiftRight]
  have hmod17 : ((x + 1) % 510510) % 17 = (x + 1) % 17 :=
    Nat.mod_mod_of_dvd (x + 1) (by decide : 17 ∣ 510510)
  rw [hmod17]
  have hlt : (x + 1) % 17 + i < 407 := by
    have := Nat.mod_lt (x + 1) (by decide : 0 < 17)
    omega
  rw [m17_spec _ hlt, okp17_mod (x + 1 + i)]
  have heq : (x + 1 + i) % 17 = ((x + 1) % 17 + i) % 17 := by
    simp [Nat.add_mod]
  rw [okp17_mod ((x + 1) % 17 + i), heq]

private lemma all_tw_ok : ∀ p ∈ t1 ++ t2 ++ t3 ++ t4, p.2.2 ≤ twBound p.1 ∧ p.2.1 ≤ 390 := by
  intro p hp
  have h := pairs_tw_ok
  rw [List.all_eq_true] at h
  have hp' := h p hp
  simp only [Bool.and_eq_true, Nat.ble_eq] at hp'
  exact hp'

private lemma cover_t1 {y : ℕ} (hy1 : 2 ≤ y) (hy2 : y ≤ 132) :
    ∃ lo hi tv, (lo, hi, tv) ∈ t1 ∧ lo ≤ y ∧ y ≤ hi := by
  rcases (by omega : y ≤ 2 ∨ (3 ≤ y ∧ y ≤ 4) ∨ (5 ≤ y ∧ y ≤ 10) ∨ (11 ≤ y ∧ y ≤ 16) ∨
    (17 ≤ y ∧ y ≤ 28) ∨ (29 ≤ y ∧ y ≤ 40) ∨ (41 ≤ y ∧ y ≤ 58) ∨ (59 ≤ y ∧ y ≤ 70) ∨
    (71 ≤ y ∧ y ≤ 100) ∨ (101 ≤ y ∧ y ≤ 106) ∨ (107 ≤ y ∧ y ≤ 132)) with
    h | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨2, 2, 0, by simp [t1], hy1, h⟩
  · exact ⟨3, 4, 1, by simp [t1], h1, h2⟩
  · exact ⟨5, 10, 2, by simp [t1], h1, h2⟩
  · exact ⟨11, 16, 3, by simp [t1], h1, h2⟩
  · exact ⟨17, 28, 4, by simp [t1], h1, h2⟩
  · exact ⟨29, 40, 5, by simp [t1], h1, h2⟩
  · exact ⟨41, 58, 6, by simp [t1], h1, h2⟩
  · exact ⟨59, 70, 7, by simp [t1], h1, h2⟩
  · exact ⟨71, 100, 8, by simp [t1], h1, h2⟩
  · exact ⟨101, 106, 9, by simp [t1], h1, h2⟩
  · exact ⟨107, 132, 10, by simp [t1], h1, h2⟩

private lemma cover_t2 {y : ℕ} (hy1 : 133 ≤ y) (hy2 : y ≤ 264) :
    ∃ lo hi tv, (lo, hi, tv) ∈ t2 ∧ lo ≤ y ∧ y ≤ hi := by
  rcases (by omega : (133 ≤ y ∧ y ≤ 136) ∨ (137 ≤ y ∧ y ≤ 148) ∨ (149 ≤ y ∧ y ≤ 178) ∨
    (179 ≤ y ∧ y ≤ 190) ∨ (191 ≤ y ∧ y ≤ 196) ∨ (197 ≤ y ∧ y ≤ 226) ∨ (227 ≤ y ∧ y ≤ 238) ∨
    (239 ≤ y ∧ y ≤ 264)) with
    ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨133, 136, 10, by simp [t2], h1, h2⟩
  · exact ⟨137, 148, 11, by simp [t2], h1, h2⟩
  · exact ⟨149, 178, 12, by simp [t2], h1, h2⟩
  · exact ⟨179, 190, 13, by simp [t2], h1, h2⟩
  · exact ⟨191, 196, 14, by simp [t2], h1, h2⟩
  · exact ⟨197, 226, 15, by simp [t2], h1, h2⟩
  · exact ⟨227, 238, 16, by simp [t2], h1, h2⟩
  · exact ⟨239, 264, 17, by simp [t2], h1, h2⟩

private lemma cover_t3 {y : ℕ} (hy1 : 265 ≤ y) (hy2 : y ≤ 342) :
    ∃ lo hi tv, (lo, hi, tv) ∈ t3 ∧ lo ≤ y ∧ y ≤ hi := by
  rcases (by omega : (265 ≤ y ∧ y ≤ 268) ∨ (269 ≤ y ∧ y ≤ 280) ∨ (281 ≤ y ∧ y ≤ 310) ∨
    (311 ≤ y ∧ y ≤ 342)) with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨265, 268, 17, by simp [t3], h1, h2⟩
  · exact ⟨269, 280, 18, by simp [t3], h1, h2⟩
  · exact ⟨281, 310, 19, by simp [t3], h1, h2⟩
  · exact ⟨311, 342, 20, by simp [t3], h1, h2⟩

private lemma cover_t4 {y : ℕ} (hy1 : 343 ≤ y) (hy2 : y ≤ 390) :
    ∃ lo hi tv, (lo, hi, tv) ∈ t4 ∧ lo ≤ y ∧ y ≤ hi := by
  by_cases hy : y ≤ 346
  · exact ⟨343, 346, 20, by simp [t4], hy1, hy⟩
  · exact ⟨347, 390, 21, by simp [t4], by omega, hy2⟩

theorem OMA.solution : OMA.R_mo_363012_R1.H1 := by
  intro x y hx hy hy390
  by_cases hx18 : x < 18
  · have hfin := finite_ok
    unfold checkFinite at hfin
    rw [List.all_eq_true] at hfin
    have hx' := hfin (x - 2) (List.mem_range.mpr (by omega))
    dsimp only at hx'
    rw [List.all_eq_true] at hx'
    have hy' := hx' (y - 2) (List.mem_range.mpr (by omega))
    rw [Nat.ble_eq] at hy'
    have ex : x - 2 + 2 = x := by omega
    have ey : y - 2 + 2 = y := by omega
    rw [ex, ey] at hy'
    have hlen : (pi2List 408).length = 409 := pi2List_length 408
    have hxy : (pi2List 408)[x + y]! = pi2 (x + y) := by
      rw [getElem!_pos (c := pi2List 408) (x + y) (by omega)]
      exact pi2List_getElem_lt 408 (x + y) (by omega)
    have hxval : (pi2List 408)[x]! = pi2 x := by
      rw [getElem!_pos (c := pi2List 408) x (by omega)]
      exact pi2List_getElem_lt 408 x (by omega)
    have hyval : (pi2List 408)[y]! = pi2 y := by
      rw [getElem!_pos (c := pi2List 408) y (by omega)]
      exact pi2List_getElem_lt 408 y (by omega)
    omega
  have hxge : 18 ≤ x := by omega
  have hps1 : ∀ p ∈ t1, p.2.2 ≤ twBound p.1 ∧ p.2.1 ≤ 390 := fun p hp =>
    all_tw_ok p (by simp [hp])
  have hps2 : ∀ p ∈ t2, p.2.2 ≤ twBound p.1 ∧ p.2.1 ≤ 390 := fun p hp =>
    all_tw_ok p (by simp [hp])
  have hps3 : ∀ p ∈ t3, p.2.2 ≤ twBound p.1 ∧ p.2.1 ≤ 390 := fun p hp =>
    all_tw_ok p (by simp [hp])
  have hps4 : ∀ p ∈ t4, p.2.2 ≤ twBound p.1 ∧ p.2.1 ≤ 390 := fun p hp =>
    all_tw_ok p (by simp [hp])
  by_cases hy1 : y ≤ 132
  · have hpi := pi2_add_le_bitCount x ((m7 >>> ((x + 1) % 210)) &&& mask132) y (fun i hi ht => by
      rw [m7_shift_testBit hy1 hi]
      exact twin_ok7 (by omega) ht)
    have hr := allN_spec tier1_ok ((x + 1) % 210) (Nat.mod_lt _ (by decide))
    obtain ⟨lo, hi, tv, hmem, hlo, hhi⟩ := cover_t1 hy hy1
    have hbc := chkPairs_bound hps1 hr hmem hlo hhi
    omega
  by_cases hy2 : y ≤ 264
  · have hpi := pi2_add_le_bitCount x ((m11 >>> ((x + 1) % 2310)) &&& mask264) y (fun i hi ht => by
      rw [m11_shift_testBit (by simp [mask264, Nat.shiftLeft_eq]) (by decide) hy2 i hi]
      exact twin_ok11 (by omega) ht)
    have hr := allN_spec tier2_ok ((x + 1) % 2310) (Nat.mod_lt _ (by decide))
    obtain ⟨lo, hi, tv, hmem, hlo, hhi⟩ := cover_t2 (by omega) hy2
    have hbc := chkPairs_bound hps2 hr hmem hlo hhi
    omega
  by_cases hy3 : y ≤ 342
  · have hr0 := allN_spec tier3_ok ((x + 1) % 2310) (Nat.mod_lt _ (by decide))
    rw [Bool.or_eq_true] at hr0
    obtain ⟨lo, hi, tv, hmem, hlo, hhi⟩ := cover_t3 (by omega) hy3
    rcases hr0 with hc11 | hc13
    · have hpi := pi2_add_le_bitCount x ((m11 >>> ((x + 1) % 2310)) &&& mask342) y (fun i hi ht => by
        rw [m11_shift_testBit (by simp [mask342, Nat.shiftLeft_eq]) (by decide) hy3 i hi]
        exact twin_ok11 (by omega) ht)
      have hbc := chkPairs_bound hps3 hc11 hmem hlo hhi
      omega
    · let k1 := (x + 1) % 30030 / 2310
      have hk1 : k1 < 13 := by
        have hlt := Nat.mod_lt (x + 1) (by decide : 0 < 30030)
        omega
      have hr1 := allN_spec hc13 k1 hk1
      have hmod1 : (x + 1) % 30030 = (x + 1) % 2310 + k1 * 2310 := by
        have hd : (x + 1) % 30030 % 2310 = (x + 1) % 2310 := Nat.mod_mod_of_dvd _ (by decide : 2310 ∣ 30030)
        omega
      rw [← hmod1] at hr1
      have hpi := pi2_add_le_bitCount x (((m11 >>> ((x + 1) % 2310)) &&& mask342) &&& (m13 >>> (((x + 1) % 30030) % 13))) y (fun i hi ht => by
        rw [Nat.testBit_land, m11_shift_testBit (by simp [mask342, Nat.shiftLeft_eq]) (by decide) hy3 i hi,
            m13_shift_testBit (by omega) hi]
        simp [twin_ok11 (by omega) ht, twin_okp13 (by omega) ht])
      have hbc := chkPairs_bound hps3 hr1 hmem hlo hhi
      omega
  · have hr0 := allN_spec tier4_ok ((x + 1) % 2310) (Nat.mod_lt _ (by decide))
    rw [Bool.or_eq_true] at hr0
    obtain ⟨lo, hi, tv, hmem, hlo, hhi⟩ := cover_t4 (by omega) hy390
    rcases hr0 with hc11 | hc13
    · have hpi := pi2_add_le_bitCount x ((m11 >>> ((x + 1) % 2310)) &&& mask390) y (fun i hi ht => by
        rw [m11_shift_testBit (by simp [mask390, Nat.shiftLeft_eq]) (by decide) hy390 i hi]
        exact twin_ok11 (by omega) ht)
      have hbc := chkPairs_bound hps4 hc11 hmem hlo hhi
      omega
    · let k1 := (x + 1) % 30030 / 2310
      have hk1 : k1 < 13 := by
        have hlt := Nat.mod_lt (x + 1) (by decide : 0 < 30030)
        omega
      have hr1 := allN_spec hc13 k1 hk1
      have hmod1 : (x + 1) % 30030 = (x + 1) % 2310 + k1 * 2310 := by
        have hd : (x + 1) % 30030 % 2310 = (x + 1) % 2310 := Nat.mod_mod_of_dvd _ (by decide : 2310 ∣ 30030)
        omega
      rw [← hmod1, Bool.or_eq_true] at hr1
      rcases hr1 with hc13' | hc17
      · have hpi := pi2_add_le_bitCount x (((m11 >>> ((x + 1) % 2310)) &&& mask390) &&& (m13 >>> (((x + 1) % 30030) % 13))) y (fun i hi ht => by
          rw [Nat.testBit_land, m11_shift_testBit (by simp [mask390, Nat.shiftLeft_eq]) (by decide) hy390 i hi,
              m13_shift_testBit hy390 hi]
          simp [twin_ok11 (by omega) ht, twin_okp13 (by omega) ht])
        have hbc := chkPairs_bound hps4 hc13' hmem hlo hhi
        omega
      · let k2 := (x + 1) % 510510 / 30030
        have hk2 : k2 < 17 := by
          have hlt := Nat.mod_lt (x + 1) (by decide : 0 < 510510)
          omega
        have hr2 := allN_spec hc17 k2 hk2
        have hmod2 : (x + 1) % 510510 = (x + 1) % 30030 + k2 * 30030 := by
          have hd : (x + 1) % 510510 % 30030 = (x + 1) % 30030 := Nat.mod_mod_of_dvd _ (by decide : 30030 ∣ 510510)
          omega
        rw [← hmod2] at hr2
        have hpi := pi2_add_le_bitCount x ((((m11 >>> ((x + 1) % 2310)) &&& mask390) &&& (m13 >>> (((x + 1) % 30030) % 13))) &&&
          (m17 >>> (((x + 1) % 510510) % 17))) y (fun i hi ht => by
          rw [Nat.testBit_land, Nat.testBit_land,
              m11_shift_testBit (by simp [mask390, Nat.shiftLeft_eq]) (by decide) hy390 i hi,
              m13_shift_testBit hy390 hi, m17_shift_testBit hy390 hi]
          simp [twin_ok11 (by omega) ht, twin_okp13 (by omega) ht, twin_okp17 (by omega) ht])
        have hbc := chkPairs_bound hps4 hr2 hmem hlo hhi
        omega
