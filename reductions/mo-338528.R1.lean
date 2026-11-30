import OMAStatements.S_mo_338528

/-!
MathOverflow 338528, the greedy no-three-in-line sequence A236266.
The upper bound of two occurrences is recorded by Alois P. Heinz in OEIS A236266.
The same reasoning applies to all rational slopes, so the graph eventually
leaves each fixed-width strip having rational slope. Double counting the horizontal
and slope-1/2 intercepts also gives infinitely many i with 5i ≤ 8u(i) + 4.
The two residuals ask for a first visit to every row and a return after its first visit.
The complete conjecture remains open.

Sources: https://mathoverflow.net/questions/338528 and https://oeis.org/A236266.
The auxiliary growth estimate is an independent double-counting argument.
-/

namespace ParallelMO338528

open OMA.S_mo_338528

private def bad (n j i m : ℕ) : Prop :=
  ((u j : ℤ) - u i) * ((n : ℤ) - j) = ((m : ℤ) - u j) * ((j : ℤ) - i)

private def admissible (n : ℕ) := {m : ℕ | ∀ j < n, ∀ i < j, ¬ bad n j i m}

private theorem u_eq (n : ℕ) : u n = sInf (admissible n) := by rw [u]; rfl

private noncomputable def blockedHeight (n : ℕ) (p : Σ _ : ℕ, ℕ) : ℕ :=
  by
    classical
    exact if h : ∃ m, bad n p.1 p.2 m then h.choose else 0

private def earlierPairs (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range n).sigma fun j => Finset.range j

private theorem blocked_of_bad {n j i m : ℕ} (hj : j < n) (hi : i < j) (h : bad n j i m) :
    m ∈ (earlierPairs n).image (blockedHeight n) := by
  have hex : ∃ t, bad n j i t := ⟨m, h⟩
  refine Finset.mem_image.mpr ⟨⟨j, i⟩, ?_, ?_⟩
  · simpa [earlierPairs] using And.intro hj hi
  · simp only [blockedHeight, dif_pos hex]
    have h' := hex.choose_spec
    have hd : (j : ℤ) - i ≠ 0 := sub_ne_zero_of_ne (by exact_mod_cast hi.ne')
    have hx : (hex.choose : ℤ) - u j = (m : ℤ) - u j :=
      mul_right_cancel₀ hd (h'.symm.trans h)
    omega

private theorem admissible_of_not_blocked {n m : ℕ}
    (h : m ∉ (earlierPairs n).image (blockedHeight n)) : m ∈ admissible n :=
  fun _ hj _ hi hm => h (blocked_of_bad hj hi hm)

private theorem noThree (n j i : ℕ) (hj : j < n) (hi : i < j) : ¬ bad n j i (u n) := by
  obtain ⟨m, hm⟩ := ((Finset.finite_toSet ((earlierPairs n).image (blockedHeight n)))).exists_notMem
  have hs : sInf (admissible n) ∈ admissible n :=
    Nat.sInf_mem ⟨m, admissible_of_not_blocked hm⟩
  rw [u_eq]
  exact hs j hj i hi

/-- The n-th entry is at most the number of pairs of earlier entries. -/
theorem quadratic_upper_bound (n : ℕ) : u n ≤ n.choose 2 := by
  have sub : Finset.range (u n) ⊆ (earlierPairs n).image (blockedHeight n) := by
    intro m hm
    by_contra h
    have upper := Nat.sInf_le (admissible_of_not_blocked h)
    rw [← u_eq] at upper
    exact (Finset.mem_range.mp hm).not_ge upper
  calc
    u n = (Finset.range (u n)).card := (Finset.card_range _).symm
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ (earlierPairs n).card := Finset.card_image_le
    _ = n.choose 2 := by simp [earlierPairs, Finset.card_sigma, Finset.sum_range_id, Nat.choose_two_right]

private theorem small_of_no_three (s : Set ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k → False) :
    s.Finite ∧ s.ncard ≤ 2 := by
  classical
  by_cases hs : s.Nonempty
  · let i := sInf s
    have hi : i ∈ s := Nat.sInf_mem hs
    let rest := s \ {i}
    by_cases hr : rest.Nonempty
    · let j := sInf rest
      have hj : j ∈ rest := Nat.sInf_mem hr
      have hij : i < j := lt_of_le_of_ne (Nat.sInf_le hj.1) (Ne.symm hj.2)
      have sub : s ⊆ {i, j} := by
        intro k hk
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        by_contra! hne
        have hkr : k ∈ rest := ⟨hk, hne.1⟩
        exact h i hi j hj.1 k hk hij (lt_of_le_of_ne (Nat.sInf_le hkr) hne.2.symm)
      exact ⟨(Set.toFinite _).subset sub,
        (Set.ncard_le_ncard sub).trans (by simp [Set.ncard_pair hij.ne])⟩
    · have sub : s ⊆ {i} := by
        intro k hk
        by_contra hn
        exact hr ⟨k, hk, hn⟩
      exact ⟨(Set.finite_singleton i).subset sub, (Set.ncard_le_ncard sub).trans (by simp)⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]

/-- Every nonvertical integral affine line meets the graph at most twice. -/
theorem line_fibers (a b c : ℤ) (ha : a ≠ 0) :
    {n : ℕ | a * u n - b * n = c}.Finite ∧
      {n : ℕ | a * u n - b * n = c}.ncard ≤ 2 := by
  apply small_of_no_three
  intro i hi j hj n hn hij hjn
  apply noThree n j i hjn hij
  change a * u i - b * i = c at hi
  change a * u j - b * j = c at hj
  change a * u n - b * n = c at hn
  unfold bad
  apply mul_left_cancel₀ ha
  linear_combination ((n : ℤ) - j) * (hj - hi) - ((j : ℤ) - i) * (hn - hj)

/-- Any finite collection of integral intercepts contains at most two indices per intercept. -/
theorem intercept_count (a b : ℤ) (ha : a ≠ 0) (offsets : Finset ℤ) :
    let f (n : ℕ) := a * u n - b * n
    (f ⁻¹' (offsets : Set ℤ)).ncard ≤ 2 * offsets.card := by
  classical
  let f (n : ℕ) : ℤ := a * u n - b * n
  have hf : (f ⁻¹' (offsets : Set ℤ)).Finite :=
    offsets.finite_toSet.preimage' fun c _ => (line_fibers a b c ha).1
  change (f ⁻¹' (offsets : Set ℤ)).ncard ≤ _
  rw [Set.ncard_eq_toFinset_card _ hf]
  apply Finset.card_le_mul_card_image_of_maps_to (f := f)
  · intro n hn
    exact hf.mem_toFinset.mp hn
  · intro c _
    rw [← Set.ncard_coe_finset]
    have sub : ((hf.toFinset.filter fun n => f n = c) : Set ℕ) ⊆ {n | f n = c} :=
      fun n hn => (Finset.mem_filter.mp hn).2
    exact (Set.ncard_le_ncard sub (line_fibers a b c ha).1).trans (line_fibers a b c ha).2

/-- In particular, each nonnegative value occurs at most twice. -/
theorem at_most_twice (v : ℕ) : {n : ℕ | u n = v}.Finite ∧ {n : ℕ | u n = v}.ncard ≤ 2 := by
  simpa using line_fibers 1 0 v one_ne_zero

/-- The sequence eventually leaves every fixed-width strip of rational slope. -/
theorem escapes_rational_strip (a b : ℤ) (ha : a ≠ 0) :
    Filter.Tendsto (fun n : ℕ => |a * u n - b * n|) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro C
  let f (n : ℕ) : ℤ := a * u n - b * n
  have finite : (f ⁻¹' Set.Icc (-C) C).Finite :=
    (Set.finite_Icc _ _).preimage' fun c _ => (line_fibers a b c ha).1
  obtain ⟨N, hN⟩ := finite.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra! hC
  have hmem : n ∈ f ⁻¹' Set.Icc (-C) C := by
    change -C ≤ f n ∧ f n ≤ C
    exact ⟨(abs_lt.mp hC).1.le, (abs_lt.mp hC).2.le⟩
  have := hN hmem
  omega

private theorem large_entry_in_prefix (k : ℕ) : ∃ i ≤ 2*k, k ≤ u i := by
  classical
  by_contra! h
  have sub : ∀ i ∈ Finset.range (2*k + 1), u i ∈ Finset.range k := by
    intro i hi
    exact Finset.mem_range.mpr (h i (by have := Finset.mem_range.mp hi; omega))
  have count := Finset.card_le_mul_card_image_of_maps_to sub 2 (fun c _ => by
    rw [← Set.ncard_coe_finset]
    have subset : (((Finset.range (2*k + 1)).filter (fun n => u n = c)) : Set ℕ) ⊆
        {n | u n = c} := fun _ hn => (Finset.mem_filter.mp hn).2
    exact (Set.ncard_le_ncard subset (at_most_twice c).1).trans (at_most_twice c).2)
  simp at count

/-- The graph rises arbitrarily far above the half-slope line on every tail. -/
theorem unbounded_above_half_slope (B N : ℕ) : ∃ n ≥ N, n + B < 2 * u n := by
  classical
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp (escapes_rational_strip 2 1 (by decide))) ((B : ℤ) + 1)
  let L := max N K
  let H := (Finset.range L).sup u
  obtain ⟨n, hn, hhigh⟩ := large_entry_in_prefix (H + 1)
  have hlate : L ≤ n := by
    by_contra! h
    have hle : u n ≤ H := Finset.le_sup (f := u) (Finset.mem_range.mpr h)
    omega
  have hpos : (0 : ℤ) ≤ 2 * u n - n := by omega
  have habs := hK n ((le_max_right N K).trans hlate)
  simp only [one_mul, abs_of_nonneg hpos] at habs
  exact ⟨n, (le_max_left N K).trans hlate, by omega⟩

end ParallelMO338528


namespace ParallelMO338528

open OMA.S_mo_338528 Finset

private theorem twice_fiber_sum_lower (k : ℕ) (f : ℕ → ℕ)
    (hf : ∀ c, ((range (2*k)).filter fun i => f i = c).card ≤ 2) :
    k*k ≤ k + ∑ i ∈ range (2*k), f i := by
  let S := range (2*k)
  have level (r : ℕ) : 2*k ≤ (S.filter (fun i => r < f i)).card + 2*(r+1) := by
    have mapsto : ∀ i ∈ S.filter (fun i => f i ≤ r), f i ∈ range (r+1) := by
      intro i hi
      exact mem_range.mpr (by have := (mem_filter.mp hi).2; omega)
    have low := card_le_mul_card_image_of_maps_to mapsto 2 (fun c _ => by
      apply le_trans _ (hf c)
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩)
    have partition := card_filter_add_card_filter_not (s := S) (fun i => f i ≤ r)
    simp only [not_le, S, card_range] at partition low ⊢
    omega
  have counted := sum_le_sum (s := range k) (fun r _ => level r)
  have cap : (∑ r ∈ range k, (S.filter (fun i => r < f i)).card) ≤ ∑ i ∈ S, f i := by
    calc
      _ = ∑ r ∈ range k, ∑ i ∈ S, if r < f i then 1 else 0 := by simp
      _ = ∑ i ∈ S, ∑ r ∈ range k, if r < f i then 1 else 0 := sum_comm
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        simpa using (card_le_card (show ((range k).filter fun r => r < f i) ⊆ range (f i) from
          fun r hr => mem_range.mpr (mem_filter.mp hr).2))
  have arith : 2 * (∑ r ∈ range k, r) + k = k*k := by
    have h := sum_range_id_mul_two k
    cases k with
    | zero => simp
    | succ k => simp at h ⊢; nlinarith
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul, mul_one] at counted
  change k*k ≤ k + ∑ i ∈ S, f i
  nlinarith

/-- The maximum half-slope intercept on the first 2k indices grows at least as k/2 - 1. -/
theorem prefix_half_slope (k : ℕ) (hk : 0 < k) :
    ∃ i < 2*k, i + i + k ≤ 4*u i + 2 := by
  classical
  let s := range (2*k)
  let f (i : ℕ) := (2 : ℤ) * u i - i
  have nonempty : s.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image f nonempty
  let M := f j
  let g (i : ℕ) := (M - f i).toNat
  have hg (i : ℕ) (hi : i ∈ s) : (g i : ℤ) = M - f i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hmax _ hi))
  have hU := twice_fiber_sum_lower k u (fun c => by
    rw [← Set.ncard_coe_finset]
    have sub : (((range (2*k)).filter fun i => u i = c) : Set ℕ) ⊆ {i | u i = c} :=
      fun _ hi => (mem_filter.mp hi).2
    exact (Set.ncard_le_ncard sub (at_most_twice c).1).trans (at_most_twice c).2)
  have hG := twice_fiber_sum_lower k g (fun c => by
    rw [← Set.ncard_coe_finset]
    have sub : (((range (2*k)).filter fun i => g i = c) : Set ℕ) ⊆ {i | f i = M-c} := by
      intro i hi
      have hm := mem_filter.mp hi
      have eq := hg i hm.1
      rw [hm.2] at eq
      change f i = M - (c : ℤ)
      linarith only [eq]
    exact (Set.ncard_le_ncard sub (by simpa [f] using (line_fibers 2 1 (M-c) (by decide)).1)).trans
      (by simpa [f] using (line_fibers 2 1 (M-c) (by decide)).2))
  have idsum : 2 * (∑ i ∈ s, (i : ℤ)) = (2*(k:ℤ)) * (2*k-1) := by
    have h := sum_range_id_mul_two (2*k)
    have ht : 0 < 2*k := by omega
    have h' := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2*k)] at h'
    dsimp [s]
    linarith only [h']
  have relation : (∑ i ∈ s, (g i : ℤ)) + 2*(∑ i ∈ s, (u i : ℤ)) =
      (2*(k:ℤ))*M + ∑ i ∈ s, (i : ℤ) := by
    calc
      _ = ∑ i ∈ s, ((g i : ℤ) + 2 * u i) := by rw [sum_add_distrib, mul_sum]
      _ = ∑ i ∈ s, (M + i) := by
        apply sum_congr rfl
        intro i hi
        rw [hg _ hi]
        unfold f
        ring
      _ = _ := by simp [sum_add_distrib, s]
  have hUi : (k:ℤ)*k ≤ k + ∑ i ∈ s, (u i : ℤ) := by exact_mod_cast hU
  have hGi : (k:ℤ)*k ≤ k + ∑ i ∈ s, (g i : ℤ) := by exact_mod_cast hG
  have Mbound : (k:ℤ) ≤ 2*M + 2 := by
    by_contra! h
    have hkz : (0:ℤ) < k := by exact_mod_cast hk
    nlinarith [mul_pos hkz (sub_pos.mpr h)]
  refine ⟨j, mem_range.mp hj, ?_⟩
  dsimp [M, f] at Mbound
  omega

/-- On every tail a term reaches the line of slope 5/8 up to an absolute additive constant. -/
theorem infinitely_often_five_eighths (N : ℕ) : ∃ i ≥ N, 5*i ≤ 8*u i + 4 := by
  classical
  let H := (range N).sup u
  let k := 4*H+3
  obtain ⟨i, hi, h⟩ := prefix_half_slope k (by dsimp [k]; omega)
  have hlate : N ≤ i := by
    by_contra! hsmall
    have hle : u i ≤ H := le_sup (f := u) (mem_range.mpr hsmall)
    dsimp [k] at h
    omega
  exact ⟨i, hlate, by omega⟩

end ParallelMO338528

namespace OMA.R_mo_338528_R1

open OMA.S_mo_338528

/-- Every horizontal row receives a first point. -/
def H1 : Prop := ∀ v : ℕ, ∃ i, u i = v

/-- A row with a first point eventually receives a second point. -/
def H2 : Prop := ∀ v i : ℕ, u i = v → (∀ k < i, u k ≠ v) → ∃ j > i, u j = v

theorem necessary (h : type_of% @OMA.S_mo_338528.main) : H1 ∧ H2 := by
  constructor
  · intro v
    have hn : 0 < {i : ℕ | u i = v}.ncard := by rw [h]; decide
    exact (Set.ncard_pos (ParallelMO338528.at_most_twice v).1).mp hn
  · intro v i hi hfirst
    have hn : 1 < {i : ℕ | u i = v}.ncard := by rw [h]; decide
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (ParallelMO338528.at_most_twice v).1).mp hn
    change u a = v at ha
    change u b = v at hb
    by_cases he : a = i
    · refine ⟨b, ?_, hb⟩
      have : ¬ b < i := fun hlt => hfirst b hlt hb
      omega
    · refine ⟨a, ?_, ha⟩
      have : ¬ a < i := fun hlt => hfirst a hlt ha
      omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_338528.main := by
  classical
  intro hfirst hreturn v
  obtain ⟨finite, upper⟩ := ParallelMO338528.at_most_twice v
  let row := {i : ℕ | u i = v}
  have nonempty : row.Nonempty := hfirst v
  let i := sInf row
  have hi : i ∈ row := Nat.sInf_mem nonempty
  obtain ⟨j, hij, hj⟩ := hreturn v i hi (by
    intro k hk h
    have : i ≤ k := Nat.sInf_le (show k ∈ row from h)
    omega)
  have lower : 1 < row.ncard := (Set.one_lt_ncard finite).mpr ⟨i, hi, j, hj, hij.ne⟩
  change row.ncard ≤ 2 at upper
  change row.ncard = 2
  omega

end OMA.R_mo_338528_R1
