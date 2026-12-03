import OMAReductions.R_oeis_a330078_R1

-- Step oeis-a330078.R1.H1: hypothesis H1 of reduction oeis-a330078.R1
-- Credit: @green-notes

open OMA.S_oeis_a330078

private def divsUpTo (n : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, lo, hi => lo ++ hi.reverse
  | d + 1, lo, hi =>
    let k := d + 1
    if Nat.ble (k * k) n && Nat.beq (n % k) 0 then
      let q := n / k
      if Nat.beq k q then divsUpTo n d (k :: lo) hi
      else divsUpTo n d (k :: lo) (q :: hi)
    else divsUpTo n d lo hi

private def divsInv (n d : ℕ) (lo hi : List ℕ) : Prop :=
  lo.Pairwise (· < ·) ∧
  (∀ x ∈ lo, d < x ∧ x * x ≤ n ∧ x ∣ n) ∧
  hi.Pairwise (fun a b => b < a) ∧
  (∀ y ∈ hi, n < y * y ∧ y ∣ n ∧ y * (d + 1) ≤ n) ∧
  (∀ x, 1 ≤ x → x ∣ n → x ∈ lo ∨ x ∈ hi ∨ (x ≤ d ∧ x * x ≤ n) ∨ (n < x * x ∧ n / x ≤ d))

private lemma divsInv_step {n d : ℕ} (lo hi : List ℕ) (hn : 1 ≤ n) (hinv : divsInv n (d + 1) lo hi) :
    divsInv n d
      (if Nat.ble ((d + 1) * (d + 1)) n && Nat.beq (n % (d + 1)) 0 then (d + 1) :: lo else lo)
      (if Nat.ble ((d + 1) * (d + 1)) n && Nat.beq (n % (d + 1)) 0 then
        (if Nat.beq (d + 1) (n / (d + 1)) then hi else (n / (d + 1)) :: hi)
       else hi) := by
  rcases hinv with ⟨hlo_pw, hlo_b, hhi_pw, hhi_b, hcov⟩
  by_cases hcond : (d + 1) * (d + 1) ≤ n ∧ n % (d + 1) = 0
  · have hcond_b : (Nat.ble ((d + 1) * (d + 1)) n && Nat.beq (n % (d + 1)) 0) = true := by
      simp [Nat.ble_eq, hcond.1, hcond.2]
    rcases hcond with ⟨hsq, hmod⟩
    have hkdvd : d + 1 ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have hkq : (d + 1) * (n / (d + 1)) = n := Nat.mul_div_cancel' hkdvd
    have hqdvd : n / (d + 1) ∣ n := ⟨d + 1, by rw [mul_comm, hkq]⟩
    have hlo_new : ((d + 1) :: lo).Pairwise (· < ·) :=
      List.pairwise_cons.mpr ⟨fun x hx => (hlo_b x hx).1, hlo_pw⟩
    have hlo_b_new : ∀ x ∈ (d + 1) :: lo, d < x ∧ x * x ≤ n ∧ x ∣ n := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨Nat.lt_succ_self d, hsq, hkdvd⟩
      · have := hlo_b x hx'
        exact ⟨by omega, this.2⟩
    by_cases heq : d + 1 = n / (d + 1)
    · have heq_b : Nat.beq (d + 1) (n / (d + 1)) = true := Nat.beq_eq.mpr heq
      simp only [hcond_b, ↓reduceIte, heq_b]
      refine ⟨hlo_new, hlo_b_new, hhi_pw, ?_, ?_⟩
      · intro y hy
        have := hhi_b y hy
        exact ⟨this.1, this.2.1, by nlinarith⟩
      · intro x hx1 hxdvd
        rcases hcov x hx1 hxdvd with h | h | ⟨hxle, hxsq⟩ | ⟨hxsq, hdivle⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (Or.inl h)
        · rcases Nat.eq_or_lt_of_le hxle with rfl | hlt
          · exact Or.inl List.mem_cons_self
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, hxsq⟩))
        · rcases Nat.eq_or_lt_of_le hdivle with hdiv_eq | hdiv_lt
          · have hmul : (n / x) * x = n := Nat.div_mul_cancel hxdvd
            rw [hdiv_eq] at hmul
            have hx_eq : x = n / (d + 1) := by nlinarith
            rw [hx_eq, ← heq]
            exact Or.inl List.mem_cons_self
          · exact Or.inr (Or.inr (Or.inr ⟨hxsq, by omega⟩))
    · have heq_b : Nat.beq (d + 1) (n / (d + 1)) = false := by
        cases h : Nat.beq (d + 1) (n / (d + 1))
        · rfl
        · exact absurd (Nat.beq_eq.mp h) heq
      simp only [hcond_b, ↓reduceIte, heq_b, Bool.false_eq_true]
      have hq_gt : d + 1 < n / (d + 1) := by
        by_contra hle
        have : n / (d + 1) < d + 1 := by omega
        have : (d + 1) * (n / (d + 1)) < (d + 1) * (d + 1) :=
          Nat.mul_lt_mul_of_pos_left this (Nat.succ_pos d)
        omega
      have hq_sq : n < (n / (d + 1)) * (n / (d + 1)) := by nlinarith
      have hhi_new : ((n / (d + 1)) :: hi).Pairwise (fun a b => b < a) := by
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hhi_pw⟩
        have hyb := hhi_b y hy
        have : y * (d + 1) < (n / (d + 1)) * (d + 1) := by nlinarith
        exact Nat.lt_of_mul_lt_mul_right this
      refine ⟨hlo_new, hlo_b_new, hhi_new, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨hq_sq, hqdvd, by rw [mul_comm]; exact hkq.le⟩
        · have := hhi_b y hy'
          exact ⟨this.1, this.2.1, by nlinarith⟩
      · intro x hx1 hxdvd
        rcases hcov x hx1 hxdvd with h | h | ⟨hxle, hxsq⟩ | ⟨hxsq, hdivle⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
        · rcases Nat.eq_or_lt_of_le hxle with rfl | hlt
          · exact Or.inl List.mem_cons_self
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, hxsq⟩))
        · rcases Nat.eq_or_lt_of_le hdivle with hdiv_eq | hdiv_lt
          · have hmul : (n / x) * x = n := Nat.div_mul_cancel hxdvd
            rw [hdiv_eq] at hmul
            have hx_eq : x = n / (d + 1) := by nlinarith
            rw [hx_eq]
            exact Or.inr (Or.inl List.mem_cons_self)
          · exact Or.inr (Or.inr (Or.inr ⟨hxsq, by omega⟩))
  · have hcond_b : (Nat.ble ((d + 1) * (d + 1)) n && Nat.beq (n % (d + 1)) 0) = false := by
      by_contra h
      simp only [Bool.not_eq_false, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
      exact hcond h
    simp only [hcond_b, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hlo_pw, fun x hx => ⟨by have := (hlo_b x hx).1; omega, (hlo_b x hx).2⟩,
      hhi_pw, fun y hy => ⟨(hhi_b y hy).1, (hhi_b y hy).2.1, by have := (hhi_b y hy).2.2; nlinarith⟩, ?_⟩
    intro x hx1 hxdvd
    rcases hcov x hx1 hxdvd with h | h | ⟨hxle, hxsq⟩ | ⟨hxsq, hdivle⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hne : x ≠ d + 1 := by
        intro rfl
        exact hcond ⟨hxsq, Nat.mod_eq_zero_of_dvd hxdvd⟩
      exact Or.inr (Or.inr (Or.inl ⟨by omega, hxsq⟩))
    · have hne : n / x ≠ d + 1 := by
        intro hdiv_eq
        have hmul : (n / x) * x = n := Nat.div_mul_cancel hxdvd
        rw [hdiv_eq] at hmul
        have hkdvd : d + 1 ∣ n := ⟨x, hmul.symm⟩
        have hkx : d + 1 < x := by nlinarith
        have hksq : (d + 1) * (d + 1) ≤ n := by nlinarith
        exact hcond ⟨hksq, Nat.mod_eq_zero_of_dvd hkdvd⟩
      exact Or.inr (Or.inr (Or.inr ⟨hxsq, by omega⟩))

private lemma divsUpTo_spec {n d : ℕ} (lo hi : List ℕ) (hn : 1 ≤ n) (hinv : divsInv n d lo hi) :
    (divsUpTo n d lo hi).Pairwise (· < ·) ∧ (divsUpTo n d lo hi).toFinset = n.divisors := by
  induction d generalizing lo hi with
  | zero =>
    rcases hinv with ⟨hlo_pw, hlo_b, hhi_pw, hhi_b, hcov⟩
    simp only [divsUpTo]
    constructor
    · refine List.pairwise_append.mpr ⟨hlo_pw, List.pairwise_reverse.mpr (by simpa using hhi_pw), ?_⟩
      intro x hx y hy
      rw [List.mem_reverse] at hy
      have h1 := (hlo_b x hx).2.1
      have h2 := (hhi_b y hy).1
      nlinarith
    · ext x
      simp only [List.mem_toFinset, List.mem_append, List.mem_reverse, Nat.mem_divisors]
      constructor
      · rintro (hx | hx)
        · exact ⟨(hlo_b x hx).2.2, by omega⟩
        · exact ⟨(hhi_b x hx).2.1, by omega⟩
      · rintro ⟨hxdvd, _⟩
        have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hxdvd hn
        rcases hcov x hx1 hxdvd with h | h | ⟨hx0, _⟩ | ⟨hxsq, hdiv0⟩
        · exact Or.inl h
        · exact Or.inr h
        · omega
        · have hxle : x ≤ n := Nat.le_of_dvd hn hxdvd
          have hdiv1 : 1 ≤ n / x := Nat.div_pos hxle hx1
          omega
  | succ d ih =>
    have hstep := divsInv_step lo hi hn hinv
    have hres := ih _ _ hstep
    simp only [divsUpTo]
    split_ifs at hres ⊢ <;> exact hres

private lemma divsUpTo_bound_spec {n b : ℕ} (hn1 : 1 ≤ n) (hnb : n < (b + 1) * (b + 1)) :
    (divsUpTo n b [] []).Pairwise (· < ·) ∧ (divsUpTo n b [] []).toFinset = n.divisors := by
  refine divsUpTo_spec [] [] hn1 ?_
  refine ⟨List.Pairwise.nil, by simp, List.Pairwise.nil, by simp, ?_⟩
  intro x hx1 hxdvd
  by_cases hsq : x * x ≤ n
  · have hxle : x ≤ b := by nlinarith
    exact Or.inr (Or.inr (Or.inl ⟨hxle, hsq⟩))
  · have hmul : (n / x) * x = n := Nat.div_mul_cancel hxdvd
    have hlt : n / x < x := by nlinarith
    have hdivsq : (n / x) * (n / x) < n := by nlinarith
    have hdivle : n / x ≤ b := by nlinarith
    exact Or.inr (Or.inr (Or.inr ⟨by omega, hdivle⟩))

private def qSumAux (d : ℕ) : List ℕ → ℚ
  | [] => 0
  | e :: es => 1 / ((e : ℚ) - (d : ℚ)) + qSumAux d es

private def qSum : List ℕ → ℚ
  | [] => 0
  | d :: ds => qSumAux d ds + qSum ds

private lemma qSumAux_eq (d : ℕ) (es : List ℕ) (hes : es.Nodup) (hlt : ∀ e ∈ es, d < e) :
    qSumAux d es = ∑ e ∈ es.toFinset, 1 / ((e : ℚ) - (d : ℚ)) := by
  induction es with
  | nil => simp [qSumAux]
  | cons e es ih =>
    rcases List.nodup_cons.mp hes with ⟨hnin, hnd⟩
    rw [qSumAux, List.toFinset_cons, Finset.sum_insert (by simpa using hnin),
      ih hnd (fun y hy => hlt y (List.mem_cons_of_mem e hy))]

private lemma qSum_eq (ds : List ℕ) (hds : ds.Pairwise (· < ·)) :
    qSum ds = ∑ p ∈ (ds.toFinset ×ˢ ds.toFinset).filter (fun p => p.1 < p.2),
      1 / ((p.2 : ℚ) - (p.1 : ℚ)) := by
  induction ds with
  | nil => simp [qSum]
  | cons d ds ih =>
    rcases List.pairwise_cons.mp hds with ⟨hlt, hpw⟩
    have hnd : ds.Nodup := hpw.imp (fun h => h.ne)
    have hnin : d ∉ ds.toFinset := by
      simp only [List.mem_toFinset]
      intro hmem
      exact (hlt d hmem).ne rfl
    have hsplit : ((insert d ds.toFinset ×ˢ insert d ds.toFinset).filter (fun p : ℕ × ℕ => p.1 < p.2)) =
        (ds.toFinset.image (fun e => (d, e))) ∪
          ((ds.toFinset ×ˢ ds.toFinset).filter (fun p : ℕ × ℕ => p.1 < p.2)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨⟨rfl | ha, rfl | hb⟩, hab⟩
        · omega
        · exact Or.inl ⟨b, hb, rfl⟩
        · exact absurd (hlt a ha) (by omega)
        · exact Or.inr ⟨⟨ha, hb⟩, hab⟩
      · rintro (⟨e, he, h⟩ | ⟨⟨ha, hb⟩, hab⟩)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨⟨Or.inl rfl, Or.inr he⟩, hlt e he⟩
        · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab⟩
    have hdisj : Disjoint (ds.toFinset.image (fun e => (d, e)))
        ((ds.toFinset ×ˢ ds.toFinset).filter (fun p : ℕ × ℕ => p.1 < p.2)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at h1 h2
      rcases h1 with ⟨e, _, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact hnin (List.mem_toFinset.mpr h2.1.1)
    rw [qSum, List.toFinset_cons, hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2),
      qSumAux_eq d ds hnd hlt, ih hpw]

private def sumPairsAux (d thr : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | e :: es, acc =>
    let diff := e - d
    if Nat.ble thr diff then acc + (es.length + 1) * (10000 / diff + 1)
    else sumPairsAux d thr es (acc + 10000 / diff + 1)

private def sumPairs (thr : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | d :: ds, acc => sumPairs thr ds (sumPairsAux d thr ds acc)

private lemma sumPairsAux_shift (d thr : ℕ) (es : List ℕ) (acc : ℕ) :
    sumPairsAux d thr es acc = acc + sumPairsAux d thr es 0 := by
  induction es generalizing acc with
  | nil => simp [sumPairsAux]
  | cons e es ih =>
    simp only [sumPairsAux]
    split_ifs
    · omega
    · rw [ih (acc + 10000 / (e - d) + 1), ih (0 + 10000 / (e - d) + 1)]
      omega

private lemma sumPairs_shift (thr : ℕ) (ds : List ℕ) (acc : ℕ) :
    sumPairs thr ds acc = acc + sumPairs thr ds 0 := by
  induction ds generalizing acc with
  | nil => simp [sumPairs]
  | cons d ds ih =>
    simp only [sumPairs]
    rw [sumPairsAux_shift d thr ds acc, ih (acc + sumPairsAux d thr ds 0),
      ih (sumPairsAux d thr ds 0)]
    omega

private lemma bound_one (d e : ℕ) (hde : d < e) :
    (10000 : ℚ) * (1 / ((e : ℚ) - (d : ℚ))) ≤ ((10000 / (e - d) + 1 : ℕ) : ℚ) := by
  have hpos : 0 < e - d := by omega
  have hqpos : (0 : ℚ) < (e : ℚ) - (d : ℚ) := by
    have : (d : ℚ) < (e : ℚ) := Nat.cast_lt.mpr hde
    linarith
  have hsub : ((e - d : ℕ) : ℚ) = (e : ℚ) - (d : ℚ) := Nat.cast_sub hde.le
  rw [mul_one_div, div_le_iff₀ hqpos, ← hsub, mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ 10000 hpos).le

private lemma qSumAux_le (d thr : ℕ) (es : List ℕ)
    (hpw : es.Pairwise (· < ·)) (hlt : ∀ e ∈ es, d < e) :
    10000 * qSumAux d es ≤ (sumPairsAux d thr es 0 : ℚ) := by
  induction es with
  | nil => simp [qSumAux, sumPairsAux]
  | cons e es ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hes_gt, hpw_tl⟩
    have hde : d < e := hlt e List.mem_cons_self
    simp only [sumPairsAux]
    split_ifs with hthr
    · have htail_le : ∀ x ∈ e :: es,
          (10000 : ℚ) * (1 / ((x : ℚ) - (d : ℚ))) ≤ ((10000 / (e - d) + 1 : ℕ) : ℚ) := by
        intro x hx
        have hex : e ≤ x := by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_rfl
          · exact (hes_gt x hx').le
        have hxd : d < x := by omega
        have h1 : (1 : ℚ) / ((x : ℚ) - (d : ℚ)) ≤ 1 / ((e : ℚ) - (d : ℚ)) := by
          apply one_div_le_one_div_of_le
          · have : (d : ℚ) < (e : ℚ) := Nat.cast_lt.mpr hde; linarith
          · have : (e : ℚ) ≤ (x : ℚ) := Nat.cast_le.mpr hex; linarith
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (bound_one d e hde)
      have hsum_le : ∀ l : List ℕ, (∀ x ∈ l, d < x) →
          (∀ x ∈ l, (10000 : ℚ) * (1 / ((x : ℚ) - (d : ℚ))) ≤ ((10000 / (e - d) + 1 : ℕ) : ℚ)) →
          10000 * qSumAux d l ≤ (l.length : ℚ) * ((10000 / (e - d) + 1 : ℕ) : ℚ) := by
        intro l hl_gt hl
        induction l with
        | nil => simp [qSumAux]
        | cons y ys ihy =>
          simp only [qSumAux, mul_add, List.length_cons]
          have h1 := hl y List.mem_cons_self
          have h2 := ihy (fun z hz => hl_gt z (List.mem_cons_of_mem y hz))
            (fun z hz => hl z (List.mem_cons_of_mem y hz))
          push_cast at h1 h2 ⊢
          rw [add_mul, one_mul]
          linarith
      have hres := hsum_le (e :: es) hlt htail_le
      simp only [List.length_cons, zero_add] at hres ⊢
      push_cast at hres ⊢
      exact hres
    · have ih' := ih hpw_tl (fun x hx => hlt x (List.mem_cons_of_mem e hx))
      have hb := bound_one d e hde
      rw [sumPairsAux_shift]
      simp only [qSumAux, mul_add]
      push_cast at hb ⊢
      linarith

private lemma qSum_le (thr : ℕ) (ds : List ℕ) (hds : ds.Pairwise (· < ·)) :
    10000 * qSum ds ≤ (sumPairs thr ds 0 : ℚ) := by
  induction ds with
  | nil => simp [qSum, sumPairs]
  | cons d ds ih =>
    rcases List.pairwise_cons.mp hds with ⟨hlt, hpw⟩
    have h1 := qSumAux_le d thr ds hpw hlt
    have h2 := ih hpw
    simp only [qSum, sumPairs, mul_add]
    rw [sumPairs_shift, sumPairsAux_shift]
    push_cast
    linarith

private def checkOne (b n : ℕ) : Bool :=
  let ds := divsUpTo n b [] []
  let k := ds.length
  Nat.ble (sumPairs (16 * k) ds 0 + 1) (10000 * k)

private def checkRange (b : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | n, cnt + 1 => checkOne b n && checkRange b (n + 1) cnt

private lemma checkRange_sound {b n0 cnt : ℕ} (h : checkRange b n0 cnt = true) :
    ∀ n, n0 ≤ n → n < n0 + cnt → checkOne b n = true := by
  induction cnt generalizing n0 with
  | zero => intro n h1 h2; omega
  | succ cnt ih =>
    intro n h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih h.2 n (by omega) (by omega)

private lemma checkOne_sound {b n : ℕ} (hn1 : 1 ≤ n) (hnb : n < (b + 1) * (b + 1))
    (hok : checkOne b n = true) : H n < ((n.divisors.card : ℕ) : ℚ) := by
  simp only [checkOne, Nat.ble_eq] at hok
  obtain ⟨hpw, hfin⟩ := divsUpTo_bound_spec hn1 hnb
  set ds := divsUpTo n b [] []
  have hnd : ds.Nodup := hpw.imp (fun h => h.ne)
  have hcard : ds.length = n.divisors.card := by
    rw [← hfin, List.toFinset_card_of_nodup hnd]
  have hH : H n = qSum ds := by
    rw [H, ← hfin, qSum_eq ds hpw]
  have hle := qSum_le (16 * ds.length) ds hpw
  have hltq : (sumPairs (16 * ds.length) ds 0 : ℚ) < (10000 * ds.length : ℕ) :=
    Nat.cast_lt.mpr (by omega)
  rw [← hH, hcard] at hle
  push_cast [hcard] at hltq
  linarith


private lemma merge2 {P : ℕ → Prop} {a b c : ℕ}
    (h1 : ∀ n, a ≤ n → n < b → P n)
    (h2 : ∀ n, b ≤ n → n < c → P n) :
    ∀ n, a ≤ n → n < c → P n := by
  intro n hna hnc
  rcases lt_or_ge n b with hnb | hbn
  · exact h1 n hna hnb
  · exact h2 n hbn hnc

private lemma c00 : ∀ n, 5041 ≤ n → n < 5541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 74) (by omega) (by change n < 5625; omega) (checkRange_sound (b := 74) (n0 := 5041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c01 : ∀ n, 5541 ≤ n → n < 6041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 77) (by omega) (by change n < 6084; omega) (checkRange_sound (b := 77) (n0 := 5541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c02 : ∀ n, 6041 ≤ n → n < 6541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 80) (by omega) (by change n < 6561; omega) (checkRange_sound (b := 80) (n0 := 6041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c03 : ∀ n, 6541 ≤ n → n < 7041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 83) (by omega) (by change n < 7056; omega) (checkRange_sound (b := 83) (n0 := 6541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c04 : ∀ n, 7041 ≤ n → n < 7541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 86) (by omega) (by change n < 7569; omega) (checkRange_sound (b := 86) (n0 := 7041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c05 : ∀ n, 7541 ≤ n → n < 8041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 89) (by omega) (by change n < 8100; omega) (checkRange_sound (b := 89) (n0 := 7541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c06 : ∀ n, 8041 ≤ n → n < 8541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 92) (by omega) (by change n < 8649; omega) (checkRange_sound (b := 92) (n0 := 8041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c07 : ∀ n, 8541 ≤ n → n < 9041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 95) (by omega) (by change n < 9216; omega) (checkRange_sound (b := 95) (n0 := 8541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c08 : ∀ n, 9041 ≤ n → n < 9541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 97) (by omega) (by change n < 9604; omega) (checkRange_sound (b := 97) (n0 := 9041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c09 : ∀ n, 9541 ≤ n → n < 10041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 100) (by omega) (by change n < 10201; omega) (checkRange_sound (b := 100) (n0 := 9541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c10 : ∀ n, 10041 ≤ n → n < 10541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 102) (by omega) (by change n < 10609; omega) (checkRange_sound (b := 102) (n0 := 10041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c11 : ∀ n, 10541 ≤ n → n < 11041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 105) (by omega) (by change n < 11236; omega) (checkRange_sound (b := 105) (n0 := 10541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c12 : ∀ n, 11041 ≤ n → n < 11541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 107) (by omega) (by change n < 11664; omega) (checkRange_sound (b := 107) (n0 := 11041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c13 : ∀ n, 11541 ≤ n → n < 12041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 109) (by omega) (by change n < 12100; omega) (checkRange_sound (b := 109) (n0 := 11541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c14 : ∀ n, 12041 ≤ n → n < 12541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 111) (by omega) (by change n < 12544; omega) (checkRange_sound (b := 111) (n0 := 12041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c15 : ∀ n, 12541 ≤ n → n < 13041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 114) (by omega) (by change n < 13225; omega) (checkRange_sound (b := 114) (n0 := 12541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c16 : ∀ n, 13041 ≤ n → n < 13541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 116) (by omega) (by change n < 13689; omega) (checkRange_sound (b := 116) (n0 := 13041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c17 : ∀ n, 13541 ≤ n → n < 14041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 118) (by omega) (by change n < 14161; omega) (checkRange_sound (b := 118) (n0 := 13541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c18 : ∀ n, 14041 ≤ n → n < 14541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 120) (by omega) (by change n < 14641; omega) (checkRange_sound (b := 120) (n0 := 14041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c19 : ∀ n, 14541 ≤ n → n < 15041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 122) (by omega) (by change n < 15129; omega) (checkRange_sound (b := 122) (n0 := 14541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c20 : ∀ n, 15041 ≤ n → n < 15541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 124) (by omega) (by change n < 15625; omega) (checkRange_sound (b := 124) (n0 := 15041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c21 : ∀ n, 15541 ≤ n → n < 16041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 126) (by omega) (by change n < 16129; omega) (checkRange_sound (b := 126) (n0 := 15541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c22 : ∀ n, 16041 ≤ n → n < 16541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 128) (by omega) (by change n < 16641; omega) (checkRange_sound (b := 128) (n0 := 16041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c23 : ∀ n, 16541 ≤ n → n < 17041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 130) (by omega) (by change n < 17161; omega) (checkRange_sound (b := 130) (n0 := 16541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c24 : ∀ n, 17041 ≤ n → n < 17541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 132) (by omega) (by change n < 17689; omega) (checkRange_sound (b := 132) (n0 := 17041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c25 : ∀ n, 17541 ≤ n → n < 18041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 134) (by omega) (by change n < 18225; omega) (checkRange_sound (b := 134) (n0 := 17541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c26 : ∀ n, 18041 ≤ n → n < 18541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 136) (by omega) (by change n < 18769; omega) (checkRange_sound (b := 136) (n0 := 18041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c27 : ∀ n, 18541 ≤ n → n < 19041 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 137) (by omega) (by change n < 19044; omega) (checkRange_sound (b := 137) (n0 := 18541) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c28 : ∀ n, 19041 ≤ n → n < 19541 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 139) (by omega) (by change n < 19600; omega) (checkRange_sound (b := 139) (n0 := 19041) (cnt := 500) (by decide +kernel) n h1 h2)
private lemma c29 : ∀ n, 19541 ≤ n → n < 20001 → H n < ((n.divisors.card : ℕ) : ℚ) :=
  fun n h1 h2 => checkOne_sound (b := 141) (by omega) (by change n < 20164; omega) (checkRange_sound (b := 141) (n0 := 19541) (cnt := 460) (by decide +kernel) n h1 h2)
private lemma m0_00 : ∀ n, 5041 ≤ n → n < 6041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c00 c01
private lemma m0_01 : ∀ n, 6041 ≤ n → n < 7041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c02 c03
private lemma m0_02 : ∀ n, 7041 ≤ n → n < 8041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c04 c05
private lemma m0_03 : ∀ n, 8041 ≤ n → n < 9041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c06 c07
private lemma m0_04 : ∀ n, 9041 ≤ n → n < 10041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c08 c09
private lemma m0_05 : ∀ n, 10041 ≤ n → n < 11041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c10 c11
private lemma m0_06 : ∀ n, 11041 ≤ n → n < 12041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c12 c13
private lemma m0_07 : ∀ n, 12041 ≤ n → n < 13041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c14 c15
private lemma m0_08 : ∀ n, 13041 ≤ n → n < 14041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c16 c17
private lemma m0_09 : ∀ n, 14041 ≤ n → n < 15041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c18 c19
private lemma m0_10 : ∀ n, 15041 ≤ n → n < 16041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c20 c21
private lemma m0_11 : ∀ n, 16041 ≤ n → n < 17041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c22 c23
private lemma m0_12 : ∀ n, 17041 ≤ n → n < 18041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c24 c25
private lemma m0_13 : ∀ n, 18041 ≤ n → n < 19041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c26 c27
private lemma m0_14 : ∀ n, 19041 ≤ n → n < 20001 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 c28 c29
private lemma m1_00 : ∀ n, 5041 ≤ n → n < 7041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m0_00 m0_01
private lemma m1_01 : ∀ n, 7041 ≤ n → n < 9041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m0_02 m0_03
private lemma m1_02 : ∀ n, 9041 ≤ n → n < 11041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m0_04 m0_05
private lemma m1_03 : ∀ n, 11041 ≤ n → n < 13041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m0_06 m0_07
private lemma m1_04 : ∀ n, 13041 ≤ n → n < 15041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m0_08 m0_09
private lemma m1_05 : ∀ n, 15041 ≤ n → n < 17041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m0_10 m0_11
private lemma m1_06 : ∀ n, 17041 ≤ n → n < 19041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m0_12 m0_13
private lemma m2_00 : ∀ n, 5041 ≤ n → n < 9041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m1_00 m1_01
private lemma m2_01 : ∀ n, 9041 ≤ n → n < 13041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m1_02 m1_03
private lemma m2_02 : ∀ n, 13041 ≤ n → n < 17041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m1_04 m1_05
private lemma m2_03 : ∀ n, 17041 ≤ n → n < 20001 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m1_06 m0_14
private lemma m3_00 : ∀ n, 5041 ≤ n → n < 13041 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m2_00 m2_01
private lemma m3_01 : ∀ n, 13041 ≤ n → n < 20001 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m2_02 m2_03
private lemma m4_00 : ∀ n, 5041 ≤ n → n < 20001 → H n < ((n.divisors.card : ℕ) : ℚ) := merge2 m3_00 m3_01

theorem OMA.solution : OMA.R_oeis_a330078_R1.H1 := by
  intro n hn1 hn2
  exact m4_00 n (by omega) (by omega)
