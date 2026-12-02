import OMAStatements.S_mo_212062

open Filter

private def fac (k : ℕ) : ℕ := ∏ j ∈ Finset.Icc 1 k, j

private def delta (i : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (i + 2), if 2 ^ k ∣ (i + 1) then fac k else 0

private def mySeq (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, delta i

private lemma pow_two_gt_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private lemma fac_mono {a b : ℕ} (h : a ≤ b) : fac a ≤ fac b :=
  Finset.prod_le_prod_of_subset_of_one_le' (Finset.Icc_subset_Icc_right h)
    (fun _ hj _ => (Finset.mem_Icc.mp hj).1)

private lemma dvd_fac {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) : p ∣ fac k :=
  Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hp, hpk⟩)

private lemma pow_le_fac_two_mul (m : ℕ) : m ^ m ≤ fac (2 * m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [fac]
  · unfold fac
    have hsub : Finset.Ico (m + 1) (2 * m + 1) ⊆ Finset.Icc 1 (2 * m) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_Icc]
      omega
    have h1 : m ^ m = ∏ _j ∈ Finset.Ico (m + 1) (2 * m + 1), m := by
      rw [Finset.prod_const, Nat.card_Ico]
      congr 1
      omega
    rw [h1]
    calc ∏ _j ∈ Finset.Ico (m + 1) (2 * m + 1), m
        ≤ ∏ j ∈ Finset.Ico (m + 1) (2 * m + 1), j :=
          Finset.prod_le_prod' fun j hj => by rw [Finset.mem_Ico] at hj; omega
      _ ≤ ∏ j ∈ Finset.Icc 1 (2 * m), j :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub fun _ hj _ => (Finset.mem_Icc.mp hj).1

private lemma fac_le_pow (k : ℕ) : fac k ≤ k ^ k := by
  unfold fac
  have hcard : (Finset.Icc 1 k).card = k := by simp
  calc ∏ j ∈ Finset.Icc 1 k, j
      ≤ ∏ _j ∈ Finset.Icc 1 k, k :=
        Finset.prod_le_prod' fun _ hj => (Finset.mem_Icc.mp hj).2
    _ = k ^ k := by rw [Finset.prod_const, hcard]

private lemma exists_pow_two_between {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  let S := (Finset.range (n + 1)).filter (fun k => 2 ^ k ≤ n)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hn⟩⟩
  refine ⟨S.max' hS, (Finset.mem_filter.mp (S.max'_mem hS)).2, ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have hk1 : S.max' hS + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := pow_two_gt_self (S.max' hS + 1); omega), hle⟩
  have := S.le_max' (S.max' hS + 1) hk1
  omega

private lemma sum_range_split (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.range b, f i = ∑ i ∈ Finset.range a, f i + ∑ i ∈ Finset.Ico a b, f i := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_range_succ, ih (by omega), add_assoc]
      congr 1
      have hsub : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp), add_comm]

private lemma sum_modEq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ) (p : ℕ)
    (h : ∀ x ∈ s, f x ≡ g x [MOD p]) :
    ∑ x ∈ s, f x ≡ ∑ x ∈ s, g x [MOD p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma pow_step_nat (K : ℕ) (hK : 1 ≤ K) :
    (K + 3) ^ (K + 3) ≤ ((K + 2) ^ (K + 2)) ^ 2 := by
  have h1 : 2 * (K + 3) ≤ (K + 2) ^ 2 := by nlinarith
  have h2 : K + 3 ≤ 2 ^ (K + 2) := by
    clear h1
    induction K with
    | zero => omega
    | succ K ih =>
      by_cases hK0 : K = 0
      · subst hK0; norm_num
      · have := ih (Nat.pos_of_ne_zero hK0); rw [pow_succ]; omega
  calc (K + 3) ^ (K + 3)
      = (K + 3) * (K + 3) ^ (K + 2) := by rw [pow_succ']
    _ ≤ 2 ^ (K + 2) * (K + 3) ^ (K + 2) := Nat.mul_le_mul_right _ h2
    _ = (2 * (K + 3)) ^ (K + 2) := by rw [Nat.mul_pow]
    _ ≤ ((K + 2) ^ 2) ^ (K + 2) := Nat.pow_le_pow_left h1 _
    _ = ((K + 2) ^ (K + 2)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]

private lemma exp_dom_lemma (c : ℝ) (hc : 1 < c) :
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K → ((K + 2 : ℝ) ^ (K + 2)) ≤ c ^ (2 ^ K) := by
  have hm_all : ∀ m : ℕ, m * (2 * m + 12) ^ 2 ≤ 2 ^ (10 + 2 * m) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hmul : 2 ^ (10 + 2 * (m + 1)) = 4 * 2 ^ (10 + 2 * m) := by
          rw [show 10 + 2 * (m + 1) = (10 + 2 * m) + 2 by omega, pow_add]; ring
        rw [hmul]
        have hstep : (m + 1) * (2 * (m + 1) + 12) ^ 2 ≤ 4 * (m * (2 * m + 12) ^ 2) := by nlinarith
        nlinarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 : ℝ) hc
  let K0 := 10 + 2 * m
  have hm_bound' : m * (K0 + 2) ^ 2 ≤ 2 ^ K0 := by
    convert hm_all m using 2
    dsimp [K0]
    ring
  refine ⟨K0, by omega, fun K hK => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hK
  induction d with
  | zero =>
    simp only [Nat.zero_add]
    have hK2 : (K0 + 2 : ℕ) ≤ 2 ^ (K0 + 2) := (pow_two_gt_self (K0 + 2)).le
    have hpow1 : (K0 + 2 : ℝ) ^ (K0 + 2) ≤ (2 : ℝ) ^ ((K0 + 2) ^ 2) := by
      exact_mod_cast (show (K0 + 2) ^ (K0 + 2) ≤ 2 ^ ((K0 + 2) ^ 2) by
        calc (K0 + 2) ^ (K0 + 2)
            ≤ (2 ^ (K0 + 2)) ^ (K0 + 2) := Nat.pow_le_pow_left hK2 _
          _ = 2 ^ ((K0 + 2) ^ 2) := by rw [← pow_mul, sq])
    have hpow2 : (2 : ℝ) ^ ((K0 + 2) ^ 2) ≤ c ^ (m * (K0 + 2) ^ 2) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) hm.le ((K0 + 2) ^ 2)
    exact hpow1.trans (hpow2.trans (pow_le_pow_right₀ hc.le hm_bound'))
  | succ d ih =>
    have hstep_nat := pow_step_nat (d + K0) (by omega)
    have hstep : (((d + 1 + K0 : ℕ) : ℝ) + 2) ^ (d + 1 + K0 + 2) ≤
        ((((d + K0 : ℕ) : ℝ) + 2) ^ (d + K0 + 2)) ^ 2 := by
      have hcast : (((d + K0 + 3 : ℕ) : ℝ)) ^ (d + K0 + 3) ≤
          ((((d + K0 + 2 : ℕ) : ℝ)) ^ (d + K0 + 2)) ^ 2 := by exact_mod_cast hstep_nat
      have hpow_eq : d + 1 + K0 + 2 = d + K0 + 3 := by omega
      rw [hpow_eq]
      convert hcast using 3 <;> push_cast <;> ring
    have hsq : ((((d + K0 : ℕ) : ℝ) + 2) ^ (d + K0 + 2)) ^ 2 ≤ (c ^ (2 ^ (d + K0))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (ih (by omega)) 2
    have hpow : (c ^ (2 ^ (d + K0))) ^ 2 = c ^ (2 ^ (d + 1 + K0)) := by
      rw [← pow_mul]; congr 1; rw [show d + 1 + K0 = (d + K0) + 1 by omega, pow_succ]
    exact hstep.trans (hsq.trans_eq hpow)

theorem OMA.solution : type_of% @OMA.S_mo_212062.main := by
  refine ⟨mySeq, ?_, ?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n => ?_
    simp only [mySeq, Finset.sum_range_succ, delta]
    omega
  · intro d
    rcases eq_or_ne d 0 with rfl | hd
    · rw [eventually_atTop]
      refine ⟨2, fun n hn => ?_⟩
      have hge : n ≤ mySeq n := by
        unfold mySeq
        calc n = ∑ _i ∈ Finset.range n, 1 := by simp
          _ ≤ ∑ i ∈ Finset.range n, delta i :=
            Finset.sum_le_sum fun i _ => by unfold delta; omega
      simp only [pow_zero]
      omega
    let K := max (2 * d + 4) (2 ^ (2 * d + 3))
    rw [eventually_atTop]
    refine ⟨2 ^ K, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hn
    obtain ⟨k, hk_le, hk_gt⟩ := exists_pow_two_between hn1
    have hKk : K ≤ k := by
      by_contra hlt
      have : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (not_le.mp hlt)
      omega
    have hk_range : k ∈ Finset.range (2 ^ k - 1 + 2) := by
      rw [Finset.mem_range]
      have := pow_two_gt_self k
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hk_dvd : 2 ^ k ∣ (2 ^ k - 1 + 1) := by
      rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))]
    have hterm : fac k ≤ delta (2 ^ k - 1) := by
      unfold delta
      have hle := Finset.single_le_sum (f := fun j => if 2 ^ j ∣ (2 ^ k - 1 + 1) then fac j else 0)
        (fun _ _ => Nat.zero_le _) hk_range
      rw [if_pos hk_dvd] at hle
      omega
    have hseq_ge : fac k ≤ mySeq n := by
      unfold mySeq
      exact hterm.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by have := Nat.one_le_pow k 2 (by norm_num); omega)))
    let m := k / 2
    have hm1 : 2 ^ (2 * d + 2) ≤ m := by
      have : 2 ^ (2 * d + 3) ≤ k := le_trans (le_max_right _ _) hKk
      rw [show 2 * d + 3 = (2 * d + 2) + 1 by omega, pow_succ] at this
      omega
    have hfac_m : (2 ^ (2 * d + 2)) ^ m ≤ fac k :=
      (Nat.pow_le_pow_left hm1 _).trans ((pow_le_fac_two_mul m).trans (fac_mono (by omega)))
    have hk_ge : 2 * d + 4 ≤ k := le_trans (le_max_left _ _) hKk
    obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
    have hexp : d * (k1 + 2) < (2 * d + 2) * m := by
      have h2m : k1 ≤ 2 * m := by omega
      have hdk : 2 * d + 2 ≤ k1 := by omega
      have h1 : d * (k1 + 2) < (d + 1) * k1 := by nlinarith
      exact lt_of_lt_of_le h1 (by nlinarith)
    have hpow_gt : n ^ d < (2 ^ (2 * d + 2)) ^ m := by
      calc n ^ d
          < (2 ^ (k1 + 2)) ^ d := Nat.pow_lt_pow_left hk_gt hd
        _ = 2 ^ (d * (k1 + 2)) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ ((2 * d + 2) * m) := Nat.pow_lt_pow_right (by norm_num) hexp
        _ = (2 ^ (2 * d + 2)) ^ m := by rw [← pow_mul]
    exact lt_of_lt_of_le (lt_of_lt_of_le hpow_gt hfac_m) hseq_ge
  · intro ε hε
    let c : ℝ := 1 + ε / 2
    have hc : 1 < c := by dsimp [c]; linarith
    obtain ⟨K0, hK0, hdom⟩ := exp_dom_lemma c hc
    let B : ℕ := ∑ i ∈ Finset.range (2 ^ K0), delta i
    have hdelta_bound : ∀ i : ℕ, 2 ^ K0 ≤ i + 1 → (delta i : ℝ) ≤ c ^ (i + 1) := by
      intro i hi
      obtain ⟨K, hK_le, hK_gt⟩ := exists_pow_two_between (by omega : 1 ≤ i + 1)
      have hKK0 : K0 ≤ K := by
        by_contra hlt
        have : 2 ^ (K + 1) ≤ 2 ^ K0 := Nat.pow_le_pow_right (by norm_num) (not_le.mp hlt)
        omega
      have hsum_le : delta i ≤ (K + 2) ^ (K + 2) := by
        have hsub : ∀ k ∈ Finset.range (i + 2),
            (if 2 ^ k ∣ (i + 1) then fac k else 0) ≤
              if k ≤ K then fac K else 0 := by
          intro k _
          split_ifs with hdvd hk
          · exact fac_mono hk
          · exfalso
            have hle : 2 ^ k ≤ i + 1 := Nat.le_of_dvd (by omega) hdvd
            have : 2 ^ (K + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_le.mp hk)
            omega
          · exact Nat.zero_le _
          · exact Nat.zero_le _
        have hsum1 : (∑ k ∈ Finset.range (i + 2), if 2 ^ k ∣ (i + 1) then fac k else 0) ≤
            ∑ _k ∈ Finset.range (K + 1), fac K := by
          calc (∑ k ∈ Finset.range (i + 2), if 2 ^ k ∣ (i + 1) then fac k else 0)
              ≤ ∑ k ∈ Finset.range (i + 2), (if k ≤ K then fac K else 0) :=
                Finset.sum_le_sum hsub
            _ ≤ ∑ k ∈ Finset.range (max (i + 2) (K + 1)), (if k ≤ K then fac K else 0) :=
                Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
            _ = ∑ _k ∈ Finset.range (K + 1), fac K := by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        have hsum2 : ∑ _k ∈ Finset.range (K + 1), fac K = (K + 1) * fac K := by
          simp [Finset.sum_const]
        have hfacK : fac K ≤ K ^ K := fac_le_pow K
        have hpowK : 1 + (K + 1) * K ^ K ≤ (K + 2) ^ (K + 2) := by
          set A := (K + 2) ^ K
          have hA : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
          have h1 : K ^ K ≤ A := Nat.pow_le_pow_left (by omega) K
          calc 1 + (K + 1) * K ^ K
              ≤ 1 + (K + 1) * A := by nlinarith
            _ ≤ A + (K + 1) * A := by omega
            _ = 1 * ((K + 2) * A) := by ring
            _ ≤ (K + 2) * ((K + 2) * A) := Nat.mul_le_mul_right _ (by omega)
            _ = (K + 2) * (K + 2) * A := by ring
            _ = (K + 2) ^ (K + 2) := by rw [pow_add, pow_two]; ring
        calc delta i
            = 1 + ∑ k ∈ Finset.range (i + 2), if 2 ^ k ∣ (i + 1) then fac k else 0 := rfl
          _ ≤ 1 + (K + 1) * fac K := by omega
          _ ≤ 1 + (K + 1) * K ^ K := by nlinarith
          _ ≤ (K + 2) ^ (K + 2) := hpowK
      have hcast : (delta i : ℝ) ≤ (K + 2 : ℝ) ^ (K + 2) := by exact_mod_cast hsum_le
      exact hcast.trans ((hdom K hKK0).trans (pow_le_pow_right₀ hc.le hK_le))
    have hseq_bound : ∀ n : ℕ, (mySeq n : ℝ) ≤ (B : ℝ) + (n : ℝ) * c ^ n := by
      intro n
      by_cases hn : n ≤ 2 ^ K0
      · have hle : mySeq n ≤ B := Finset.sum_le_sum_of_subset (Finset.range_mono hn)
        have h1 : (mySeq n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hle
        have h2 : 0 ≤ (n : ℝ) * c ^ n := by positivity
        linarith
      · have hn_gt : 2 ^ K0 < n := not_le.mp hn
        have hsplit : mySeq n = B + ∑ i ∈ Finset.Ico (2 ^ K0) n, delta i :=
          sum_range_split delta hn_gt.le
        have hsum_ico : (∑ i ∈ Finset.Ico (2 ^ K0) n, (delta i : ℝ)) ≤ (n : ℝ) * c ^ n := by
          have hle_each : ∀ i ∈ Finset.Ico (2 ^ K0) n, (delta i : ℝ) ≤ c ^ n := fun i hi => by
            rw [Finset.mem_Ico] at hi
            exact (hdelta_bound i (by omega)).trans (pow_le_pow_right₀ hc.le (by omega))
          calc (∑ i ∈ Finset.Ico (2 ^ K0) n, (delta i : ℝ))
              ≤ ∑ _i ∈ Finset.Ico (2 ^ K0) n, c ^ n := Finset.sum_le_sum hle_each
            _ = ((Finset.Ico (2 ^ K0) n).card : ℝ) * c ^ n := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) * c ^ n := by
                gcongr
                exact_mod_cast (calc (Finset.Ico (2 ^ K0) n).card
                    ≤ (Finset.range n).card :=
                      Finset.card_le_card fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
                  _ = n := Finset.card_range n)
        calc (mySeq n : ℝ)
            = (B : ℝ) + ∑ i ∈ Finset.Ico (2 ^ K0) n, (delta i : ℝ) := by
              rw [hsplit]; push_cast; rfl
          _ ≤ (B : ℝ) + (n : ℝ) * c ^ n := by linarith [hsum_ico]
    let δ : ℝ := ε / (2 + ε)
    have hδpos : 0 < δ := div_pos hε (by linarith)
    have hmul_c : c * (1 + δ) = 1 + ε := by dsimp [c, δ]; field_simp; ring
    have hquad : ∀ n : ℕ, 1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h3 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 3 := by
          by_cases hn0 : n = 0
          · subst hn0; simp
          · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
            positivity
        have hmul : (1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2) * (1 + δ) ≤
            (1 + δ) ^ (n + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right ih (by linarith)
        push_cast
        nlinarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((4 + 4 * (B : ℝ)) / δ ^ 2 + 4)
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hnR : (4 + 4 * (B : ℝ)) / δ ^ 2 + 4 < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have hn4 : (4 : ℝ) ≤ n := by
      have : (0 : ℝ) ≤ (4 + 4 * (B : ℝ)) / δ ^ 2 := by positivity
      linarith
    have hBn : (B : ℝ) + n < (1 + δ) ^ n := by
      have h2 : (4 + 4 * (B : ℝ)) ≤ (n : ℝ) * δ ^ 2 := by
        rw [← div_le_iff₀ (sq_pos_of_pos hδpos)]; linarith
      have h3 : (1 + (B : ℝ)) * n ≤ (n : ℝ) ^ 2 * δ ^ 2 / 4 := by nlinarith
      have h4 : (n : ℝ) ^ 2 * δ ^ 2 / 4 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 := by
        have : (n : ℝ) ^ 2 / 4 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith
        nlinarith [sq_pos_of_pos hδpos]
      have hn1 : (1 : ℝ) ≤ n := by linarith
      have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
      have h1 : (B : ℝ) + n < ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 := by nlinarith
      have hq := hquad n
      have : 0 ≤ 1 + (n : ℝ) * δ := by positivity
      linarith
    have hc1 : 1 ≤ c ^ n := one_le_pow₀ (by linarith)
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    calc (mySeq n : ℝ)
        ≤ (B : ℝ) + (n : ℝ) * c ^ n := hseq_bound n
      _ ≤ ((B : ℝ) + n) * c ^ n := by nlinarith
      _ < (1 + δ) ^ n * c ^ n := mul_lt_mul_of_pos_right hBn (pow_pos (by linarith) n)
      _ = (c * (1 + δ)) ^ n := by rw [← mul_pow, mul_comm]
      _ = (1 + ε) ^ n := by rw [hmul_c]
  · refine ⟨2, fun p hp2 _ => ?_⟩
    refine ⟨p * 2 ^ p, Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num)), fun n => ?_⟩
    let dmod : ℕ → ℕ := fun i => 1 + ∑ k ∈ Finset.range p, if 2 ^ k ∣ (i + 1) then fac k else 0
    have hd_mod : ∀ i : ℕ, delta i ≡ dmod i [MOD p] := by
      intro i
      by_cases hpi : p ≤ i + 2
      · have hsplit := sum_range_split (fun k => if 2 ^ k ∣ (i + 1) then fac k else 0) hpi
        have hdvd : p ∣ ∑ k ∈ Finset.Ico p (i + 2), if 2 ^ k ∣ (i + 1) then fac k else 0 := by
          refine Finset.dvd_sum fun k hk => ?_
          split_ifs
          · exact dvd_fac (by omega) (Finset.mem_Ico.mp hk).1
          · exact dvd_zero p
        obtain ⟨q, hq⟩ := hdvd
        unfold delta
        rw [hsplit, Nat.ModEq, ← add_assoc, hq, Nat.add_mul_mod_self_left]
      · have hip : i + 2 ≤ p := le_of_not_ge hpi
        have hsplit := sum_range_split (fun k => if 2 ^ k ∣ (i + 1) then fac k else 0) hip
        have hzero : ∑ k ∈ Finset.Ico (i + 2) p, (if 2 ^ k ∣ (i + 1) then fac k else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 : i + 2 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk2 : ¬ 2 ^ k ∣ (i + 1) := fun hdvd => by
            have := Nat.le_of_dvd (by omega) hdvd
            have := pow_two_gt_self k
            omega
          simp [hk2]
        have heq : delta i = dmod i := by
          unfold delta
          dsimp [dmod]
          rw [hsplit, hzero, add_zero]
        rw [heq]
    have hdmod_per : ∀ i : ℕ, dmod (i + 2 ^ p) = dmod i := by
      intro i
      dsimp [dmod]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hpow : 2 ^ k ∣ 2 ^ p := Nat.pow_dvd_pow 2 (Finset.mem_range.mp hk).le
      have hiff : 2 ^ k ∣ (i + 2 ^ p + 1) ↔ 2 ^ k ∣ (i + 1) := by
        rw [show i + 2 ^ p + 1 = (i + 1) + 2 ^ p by omega]
        exact Nat.dvd_add_left hpow
      simp only [hiff]
    have hdelta_per : ∀ q i : ℕ, delta (i + q * 2 ^ p) ≡ delta i [MOD p] := by
      intro q
      induction q with
      | zero => intro i; simp [Nat.ModEq]
      | succ q ih =>
        intro i
        rw [show i + (q + 1) * 2 ^ p = (i + q * 2 ^ p) + 2 ^ p by ring]
        have h1 := hd_mod ((i + q * 2 ^ p) + 2 ^ p)
        rw [hdmod_per] at h1
        exact (h1.trans (hd_mod _).symm).trans (ih i)
    have hsum_per : ∀ q : ℕ,
        (∑ j ∈ Finset.range (q * 2 ^ p), delta (n + j)) ≡
          q * ∑ r ∈ Finset.range (2 ^ p), delta (n + r) [MOD p] := by
      intro q
      induction q with
      | zero => simp [Nat.ModEq]
      | succ q ih =>
        rw [show (q + 1) * 2 ^ p = q * 2 ^ p + 2 ^ p by ring, Finset.sum_range_add]
        have hblock : (∑ r ∈ Finset.range (2 ^ p), delta (n + (q * 2 ^ p + r))) ≡
            ∑ r ∈ Finset.range (2 ^ p), delta (n + r) [MOD p] := by
          refine sum_modEq _ _ _ p fun r _ => ?_
          rw [show n + (q * 2 ^ p + r) = (n + r) + q * 2 ^ p by ring]
          exact hdelta_per q (n + r)
        have hmul : (q + 1) * ∑ r ∈ Finset.range (2 ^ p), delta (n + r) =
            q * (∑ r ∈ Finset.range (2 ^ p), delta (n + r)) +
              ∑ r ∈ Finset.range (2 ^ p), delta (n + r) := by ring
        rw [hmul]
        exact ih.add hblock
    have hseq_split : mySeq (n + p * 2 ^ p) =
        mySeq n + ∑ j ∈ Finset.range (p * 2 ^ p), delta (n + j) :=
      Finset.sum_range_add delta n (p * 2 ^ p)
    rw [hseq_split]
    have hp0 : p * ∑ r ∈ Finset.range (2 ^ p), delta (n + r) ≡ 0 [MOD p] := by
      rw [Nat.ModEq, Nat.mul_mod_right, Nat.zero_mod]
    simpa using (Nat.ModEq.refl (mySeq n)).add ((hsum_per p).trans hp0)
