import OMAStatements.S_mo_342879
import Mathlib

namespace OMA.W258

open OMA.S_mo_342879 Filter Topology

theorem zero_mem {X : Type} {L : Set (X → ℝ)} (hL : IsFunLambda L) : (0 : X → ℝ) ∈ L := by
  have h := hL.smul_mem 0 _ hL.one_mem
  rwa [zero_smul] at h

theorem part1 {X : Type} {L : Set (X → ℝ)} (hL : IsFunLambda L) :
    ∅ ∈ indSets L ∧ (∀ A ∈ indSets L, Aᶜ ∈ indSets L) ∧
      ∀ A : ℕ → Set X, (∀ n, A n ∈ indSets L) → Pairwise (fun i j => Disjoint (A i) (A j)) →
        (⋃ n, A n) ∈ indSets L := by
  refine ⟨?_, ?_, ?_⟩
  · show (∅ : Set X).indicator (fun _ => (1 : ℝ)) ∈ L
    rw [Set.indicator_empty]; exact zero_mem hL
  · intro A hA
    show Aᶜ.indicator (fun _ => (1 : ℝ)) ∈ L
    have h := hL.add_mem _ hL.one_mem _ (hL.smul_mem (-1) _ hA)
    convert h using 1
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  · intro A hA hdisj
    let B : ℕ → Set X := fun n => ⋃ i ∈ Finset.range n, A i
    have hBmem : ∀ n x, x ∈ B n ↔ ∃ i, i < n ∧ x ∈ A i := by
      intro n x
      simp only [B, Set.mem_iUnion, Finset.mem_range, exists_prop]
    have hB : ∀ n, (B n).indicator (fun _ => (1 : ℝ)) ∈ L := by
      intro n
      induction n with
      | zero =>
        have : B 0 = ∅ := by
          ext x; rw [hBmem]; simp
        rw [this, Set.indicator_empty]; exact zero_mem hL
      | succ n ih =>
        have hBn : B (n + 1) = B n ∪ A n := by
          ext x
          rw [Set.mem_union, hBmem, hBmem]
          constructor
          · rintro ⟨i, hi, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
            · exact Or.inl ⟨i, h, hx⟩
            · exact Or.inr (h ▸ hx)
          · rintro (⟨i, hi, hx⟩ | hx)
            · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
            · exact ⟨n, Nat.lt_succ_self n, hx⟩
        have hd : Disjoint (B n) (A n) := by
          rw [Set.disjoint_left]
          intro x hx hxn
          obtain ⟨i, hi, hxi⟩ := (hBmem n x).1 hx
          exact Set.disjoint_left.1 (hdisj (Nat.ne_of_lt hi)) hxi hxn
        rw [hBn, Set.indicator_union_of_disjoint hd]
        exact hL.add_mem _ ih _ (hA n)
    refine hL.mono_lim (fun n => (B n).indicator (fun _ => (1 : ℝ))) _ hB ?_ ?_ ?_ ?_
    · intro n x; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · intro x n m hnm
      show (B n).indicator (fun _ => (1 : ℝ)) x ≤ (B m).indicator (fun _ => (1 : ℝ)) x
      apply Set.indicator_le_indicator_of_subset _ (fun _ => zero_le_one)
      intro y hy
      obtain ⟨i, hi, hy⟩ := (hBmem n y).1 hy
      exact (hBmem m y).2 ⟨i, lt_of_lt_of_le hi hnm, hy⟩
    · intro x
      by_cases hx : x ∈ ⋃ n, A n
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop k] with n hn
        have : x ∈ B n := (hBmem n x).2 ⟨k, hn, hk⟩
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem this]
      · apply tendsto_const_nhds.congr'
        filter_upwards with n
        have : x ∉ B n := by
          intro h; apply hx
          obtain ⟨i, _, h⟩ := (hBmem n x).1 h
          exact Set.mem_iUnion.2 ⟨i, h⟩
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem this]
    · exact ⟨1, fun x => by by_cases hx : x ∈ ⋃ n, A n <;> simp [hx]⟩

theorem part3 (X : Type) (M : MeasurableSpace X) :
    let L : Set (X → ℝ) := {f | IsBdd f ∧ @Measurable X ℝ M _ f}
    IsFunLambda L ∧ (∀ f ∈ L, ∀ g ∈ L, f * g ∈ L) ∧
      ∀ A, A ∈ indSets L ↔ @MeasurableSet X M A := by
  intro L
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun f hf => hf.1
  · exact ⟨⟨1, fun x => by simp⟩, measurable_const⟩
  · rintro f ⟨⟨C, hC⟩, hf⟩ g ⟨⟨D, hD⟩, hg⟩
    refine ⟨⟨C + D, fun x => ?_⟩, hf.add hg⟩
    have h1 := abs_le.1 (hC x)
    have h2 := abs_le.1 (hD x)
    rw [Pi.add_apply]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rintro c f ⟨⟨C, hC⟩, hf⟩
    refine ⟨⟨|c| * C, fun x => ?_⟩, hf.const_smul c⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)
  · intro f g hf _ _ hlim hg
    exact ⟨hg, measurable_of_tendsto_metrizable (fun n => (hf n).2) (tendsto_pi_nhds.2 hlim)⟩
  · rintro f ⟨⟨C, hC⟩, hf⟩ g ⟨⟨D, hD⟩, hg⟩
    refine ⟨⟨C * D, fun x => ?_⟩, hf.mul hg⟩
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))
  · intro A
    constructor
    · rintro ⟨_, hA⟩
      exact (measurable_indicator_const_iff (1 : ℝ)).1 hA
    · intro hA
      exact ⟨⟨1, fun x => by by_cases hx : x ∈ A <;> simp [hx]⟩,
        (measurable_indicator_const_iff (1 : ℝ)).2 hA⟩

theorem simple_mem {X : Type} [MeasurableSpace X] {L : Set (X → ℝ)} (hL : IsFunLambda L)
    (hM : ∀ A, MeasurableSet A → A ∈ indSets L) (φ : MeasureTheory.SimpleFunc X ℝ) :
    (⇑φ) ∈ L := by
  induction φ using MeasureTheory.SimpleFunc.induction with
  | const c hs =>
    rename_i s
    have h := hL.smul_mem c _ (hM s hs)
    convert h using 1
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  | add hd hf hg =>
    rw [MeasureTheory.SimpleFunc.coe_add]; exact hL.add_mem _ hf _ hg

theorem bdd_meas_mem {X : Type} [MeasurableSpace X] {L : Set (X → ℝ)} (hL : IsFunLambda L)
    (hM : ∀ A, MeasurableSet A → A ∈ indSets L) (f : X → ℝ) (hb : IsBdd f)
    (hf : Measurable f) : f ∈ L := by
  obtain ⟨C, hC⟩ := hb
  let g : X → ℝ := fun x => f x + C
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    have := abs_le.1 (hC x)
    simp only [g]; linarith
  let F : X → ENNReal := fun x => ENNReal.ofReal (g x)
  have hF : Measurable F := (hf.add_const C).ennreal_ofReal
  have hgL : g ∈ L := by
    refine hL.mono_lim (fun n x => (MeasureTheory.SimpleFunc.eapprox F n x).toReal) g ?_ ?_ ?_ ?_ ?_
    · intro n
      exact simple_mem hL hM ((MeasureTheory.SimpleFunc.eapprox F n).map ENNReal.toReal)
    · intro n x; exact ENNReal.toReal_nonneg
    · intro x n m hnm
      exact ENNReal.toReal_mono (MeasureTheory.SimpleFunc.eapprox_lt_top F m x).ne
        (MeasureTheory.SimpleFunc.monotone_eapprox F hnm x)
    · intro x
      have h1 : Tendsto (fun n => MeasureTheory.SimpleFunc.eapprox F n x) atTop (𝓝 (F x)) := by
        rw [← MeasureTheory.SimpleFunc.iSup_eapprox_apply hF x]
        exact tendsto_atTop_iSup (fun n m hnm => MeasureTheory.SimpleFunc.monotone_eapprox F hnm x)
      have h2 := (ENNReal.tendsto_toReal (ENNReal.ofReal_ne_top (r := g x))).comp h1
      have h3 : (F x).toReal = g x := ENNReal.toReal_ofReal (hg0 x)
      rw [← h3]
      exact h2
    · refine ⟨C + |C|, fun x => ?_⟩
      have h1 := abs_le.1 (hC x)
      have h2 := le_abs_self C
      have h3 := neg_abs_le C
      simp only [g]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have h := hL.add_mem _ hgL _ (hL.smul_mem (-C) _ hL.one_mem)
  convert h using 1
  funext x; simp [g]

theorem abs_mem {X : Type} {L : Set (X → ℝ)} (hL : IsFunLambda L)
    (hmul : ∀ f ∈ L, ∀ g ∈ L, f * g ∈ L)
    (y : X → ℝ) (hy : y ∈ L) (hy1 : ∀ x, |y x| ≤ 1) : (fun x => |y x|) ∈ L := by
  let Q : ℕ → X → ℝ := fun n =>
    Nat.rec (0 : X → ℝ) (fun _ q => q + (1 / 2 : ℝ) • (y * y + (-1 : ℝ) • (q * q))) n
  have hQ0 : Q 0 = 0 := rfl
  have hQs : ∀ n, Q (n + 1) = Q n + (1 / 2 : ℝ) • (y * y + (-1 : ℝ) • (Q n * Q n)) :=
    fun n => rfl
  have hQL : ∀ n, Q n ∈ L := by
    intro n
    induction n with
    | zero => rw [hQ0]; exact zero_mem hL
    | succ n ih =>
      rw [hQs]
      exact hL.add_mem _ ih _ (hL.smul_mem _ _ (hL.add_mem _ (hmul _ hy _ hy) _
        (hL.smul_mem _ _ (hmul _ ih _ ih))))
  have hQx : ∀ n x, Q (n + 1) x = Q n x + (|y x| ^ 2 - Q n x ^ 2) / 2 := by
    intro n x
    rw [hQs, sq_abs]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have hbound : ∀ n x, 0 ≤ Q n x ∧ Q n x ≤ |y x| := by
    intro n x
    induction n with
    | zero => rw [hQ0]; exact ⟨le_refl _, abs_nonneg _⟩
    | succ n ih =>
      rw [hQx]
      have h1 := hy1 x
      have h3 := abs_nonneg (y x)
      constructor
      · nlinarith [ih.1, ih.2, mul_nonneg (sub_nonneg.2 ih.2) (add_nonneg h3 ih.1)]
      · nlinarith [ih.1, ih.2, mul_nonneg (sub_nonneg.2 ih.2)
          (by linarith : (0 : ℝ) ≤ 2 - |y x| - Q n x)]
  have hmono : ∀ x, Monotone fun n => Q n x := by
    intro x
    apply monotone_nat_of_le_succ
    intro n
    show Q n x ≤ Q (n + 1) x
    rw [hQx]
    have := hbound n x
    nlinarith [mul_nonneg (sub_nonneg.2 this.2) (add_nonneg (abs_nonneg (y x)) this.1)]
  refine hL.mono_lim Q _ hQL (fun n x => (hbound n x).1) hmono ?_
    ⟨1, fun x => by rw [abs_abs]; exact hy1 x⟩
  intro x
  have hbdd : BddAbove (Set.range fun n => Q n x) :=
    ⟨|y x|, by rintro _ ⟨n, rfl⟩; exact (hbound n x).2⟩
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun n => Q n x) atTop (𝓝 l) :=
    ⟨_, tendsto_atTop_ciSup (hmono x) hbdd⟩
  have hl2 : Tendsto (fun n => Q (n + 1) x) atTop (𝓝 l) := hl.comp (tendsto_add_atTop_nat 1)
  have hl3 : Tendsto (fun n => Q (n + 1) x) atTop (𝓝 (l + (|y x| ^ 2 - l ^ 2) / 2)) := by
    simp only [hQx]
    exact hl.add (((tendsto_const_nhds.sub (hl.pow 2))).div_const 2)
  have heq := tendsto_nhds_unique hl2 hl3
  have hl0 : 0 ≤ l := ge_of_tendsto' hl (fun n => (hbound n x).1)
  have hfin : l = |y x| := by
    have h4 : l ^ 2 = |y x| ^ 2 := by linarith
    exact (sq_eq_sq₀ hl0 (abs_nonneg _)).1 h4
  rw [← hfin]; exact hl

theorem ioi_mem {X : Type} {L : Set (X → ℝ)} (hL : IsFunLambda L)
    (hmul : ∀ f ∈ L, ∀ g ∈ L, f * g ∈ L)
    (f : X → ℝ) (hf : f ∈ L) (a : ℝ) : {x | a < f x} ∈ indSets L := by
  obtain ⟨C0, hC0⟩ := hL.bdd f hf
  have hCpos : 0 < |C0| + |a| + 1 := by positivity
  generalize hCdef : |C0| + |a| + 1 = C at hCpos
  let y : X → ℝ := (1 / C) • (f + (-a) • (fun _ => (1 : ℝ)))
  have hyL : y ∈ L := hL.smul_mem _ _ (hL.add_mem _ hf _ (hL.smul_mem _ _ hL.one_mem))
  have hyx : ∀ x, y x = (f x - a) / C := by
    intro x
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hy1 : ∀ x, |y x| ≤ 1 := by
    intro x
    rw [hyx, abs_div, abs_of_pos hCpos, div_le_one hCpos]
    have h1 := abs_le.1 (hC0 x)
    have h2 := le_abs_self C0
    have h3 := le_abs_self a
    have h4 := neg_abs_le a
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have habs := abs_mem hL hmul y hyL hy1
  let t : X → ℝ := (1 / 2 : ℝ) • (y + fun x => |y x|)
  have htL : t ∈ L := hL.smul_mem _ _ (hL.add_mem _ hyL _ habs)
  have htx : ∀ x, t x = (y x + |y x|) / 2 := by
    intro x
    simp only [t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have ht0 : ∀ x, 0 ≤ t x := by
    intro x; rw [htx]; have := neg_abs_le (y x); linarith
  have ht1 : ∀ x, t x ≤ 1 := by
    intro x; rw [htx]; have := le_abs_self (y x); have := hy1 x; linarith
  have hypos : ∀ x, 0 < y x ↔ a < f x := by
    intro x; rw [hyx, div_pos_iff_of_pos_right hCpos, sub_pos]
  have htpos : ∀ x, a < f x → 0 < t x := by
    intro x hx
    have h := (hypos x).2 hx
    rw [htx, abs_of_pos h]; linarith
  have htzero : ∀ x, ¬ a < f x → t x = 0 := by
    intro x hx
    have h : y x ≤ 0 := not_lt.1 (fun h => hx ((hypos x).1 h))
    rw [htx, abs_of_nonpos h]; ring
  let W : ℕ → X → ℝ := fun n => ((fun _ => (1 : ℝ)) + (-1 : ℝ) • t) ^ n
  have hbase : ((fun _ => (1 : ℝ)) + (-1 : ℝ) • t) ∈ L :=
    hL.add_mem _ hL.one_mem _ (hL.smul_mem _ _ htL)
  have hWL : ∀ n, W n ∈ L := by
    intro n
    induction n with
    | zero =>
      have : W 0 = fun _ => 1 := by funext x; simp [W]
      rw [this]; exact hL.one_mem
    | succ n ih =>
      have : W (n + 1) = W n * ((fun _ => (1 : ℝ)) + (-1 : ℝ) • t) := pow_succ _ _
      rw [this]; exact hmul _ ih _ hbase
  have hWx : ∀ n x, W n x = (1 - t x) ^ n := by
    intro n x
    simp only [W, Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let P : ℕ → X → ℝ := fun n => (fun _ => (1 : ℝ)) + (-1 : ℝ) • W n
  have hPL : ∀ n, P n ∈ L := fun n => hL.add_mem _ hL.one_mem _ (hL.smul_mem _ _ (hWL n))
  have hPx : ∀ n x, P n x = 1 - (1 - t x) ^ n := by
    intro n x
    simp only [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hWx]
    ring
  show ({x | a < f x} : Set X).indicator (fun _ => (1 : ℝ)) ∈ L
  refine hL.mono_lim P _ hPL ?_ ?_ ?_ ?_
  · intro n x
    rw [hPx]
    have : (1 - t x) ^ n ≤ 1 := pow_le_one₀ (by linarith [ht1 x]) (by linarith [ht0 x])
    linarith
  · intro x n m hnm
    show P n x ≤ P m x
    rw [hPx, hPx]
    have : (1 - t x) ^ m ≤ (1 - t x) ^ n :=
      pow_le_pow_of_le_one (by linarith [ht1 x]) (by linarith [ht0 x]) hnm
    linarith
  · intro x
    by_cases hx : a < f x
    · have hmem : x ∈ ({x | a < f x} : Set X) := hx
      rw [Set.indicator_of_mem hmem]
      have h1 : Tendsto (fun n : ℕ => (1 - t x) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [ht1 x]) (by linarith [htpos x hx])
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      simp only [sub_zero] at h2
      simpa only [hPx] using h2
    · have hmem : x ∉ ({x | a < f x} : Set X) := hx
      rw [Set.indicator_of_notMem hmem]
      apply tendsto_const_nhds.congr'
      filter_upwards with n
      rw [hPx, htzero x hx]; simp
  · exact ⟨1, fun x => by by_cases hx : x ∈ ({x | a < f x} : Set X) <;> simp [hx]⟩

theorem part2 {X : Type} {L : Set (X → ℝ)} (hL : IsFunLambda L)
    (hmul : ∀ f ∈ L, ∀ g ∈ L, f * g ∈ L) :
    ∃ M : MeasurableSpace X, (∀ A, @MeasurableSet X M A ↔ A ∈ indSets L) ∧
      ∀ f : X → ℝ, f ∈ L ↔ IsBdd f ∧ @Measurable X ℝ M _ f := by
  obtain ⟨h1, h2, h3⟩ := part1 hL
  let d : MeasurableSpace.DynkinSystem X :=
    { Has := fun A => A ∈ indSets L
      has_empty := h1
      has_compl := fun {A} hA => h2 A hA
      has_iUnion_nat := fun {A} hd hA => h3 A hA hd }
  have hinter : ∀ s₁ s₂ : Set X, d.Has s₁ → d.Has s₂ → d.Has (s₁ ∩ s₂) := by
    intro s t hs ht
    have h := hmul _ hs _ ht
    show (s ∩ t).indicator (fun _ => (1 : ℝ)) ∈ L
    convert h using 1
    funext x
    by_cases hx : x ∈ s <;> by_cases hx' : x ∈ t <;> simp [hx, hx']
  refine ⟨d.toMeasurableSpace hinter, fun A => Iff.rfl, ?_⟩
  letI : MeasurableSpace X := d.toMeasurableSpace hinter
  intro f
  constructor
  · intro hf
    refine ⟨hL.bdd f hf, measurable_of_Ioi fun a => ?_⟩
    exact ioi_mem hL hmul f hf a
  · rintro ⟨hb, hm⟩
    exact bdd_meas_mem hL (fun A hA => hA) f hb hm

end OMA.W258

theorem OMA.solution : type_of% @OMA.S_mo_342879.main :=
  ⟨fun _ _ hL => ⟨OMA.W258.part1 hL, fun hmul => OMA.W258.part2 hL hmul⟩,
    fun X M => OMA.W258.part3 X M⟩
