import OMAStatements.S_mo_154427

open scoped BigOperators
open Metric Set
open OMA.S_mo_154427
universe u v

namespace OMA.Entropy

noncomputable abbrev rad (j : ℕ) : NNReal := 1 / (2 : NNReal) ^ j

lemma coverAt {X : Type u} [MetricSpace X] {r : NNReal} {S T : Set X}
    (h : IsCover r S T) (x : X) (hx : x ∈ S) : ∃ y ∈ T, dist x y ≤ (r : ℝ) := by
  simpa [edist_dist] using h hx

lemma coverOf {X : Type u} [MetricSpace X] {r : NNReal} {S T : Set X}
    (h : ∀ x ∈ S, ∃ y ∈ T, dist x y ≤ (r : ℝ)) : IsCover r S T := by
  intro x hx
  simpa [edist_dist] using h x hx

lemma castN (n : ℕ) : (((n : ℕ) : ENat) : ENNReal) = (n : ENNReal) := by simp

lemma logNatPow (k n : ℕ) (hk : 0 < k) :
    ENNReal.log (((k ^ n : ℕ) : ENat) : ENNReal) = ((n : ℝ) * Real.log k : ℝ) := by
  have h1 : 0 < ((k : ℝ) ^ n) := pow_pos (by exact_mod_cast hk) _
  have h2 : (((k ^ n : ℕ) : ENat) : ENNReal) = ENNReal.ofReal ((k : ℝ) ^ n) := by
    push_cast
    simp [ENNReal.ofReal_pow]
  rw [h2, ENNReal.log_ofReal_of_pos h1, Real.log_pow]

lemma findPack {X : Type u} [MetricSpace X] (r : NNReal) (n : ℕ)
    (hn : (n : ENat) ≤ coveringNumber r (univ : Set X)) :
    ∃ p : Fin n → X, ∀ i j, i ≠ j → (r : ℝ) < dist (p i) (p j) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (le_trans (by exact_mod_cast Nat.le_succ n) hn)
    have hnot : ¬ IsCover r univ (range p) := by
      intro hc
      have h := hc.coveringNumber_le_encard (subset_univ _)
      have ha : (range p).encard ≤ (n : ENat) := by
        calc
          (range p).encard = (p '' univ).encard := by rw [image_univ]
          _ ≤ (univ : Set (Fin n)).encard := encard_image_le _ _
          _ = _ := by simp [ENat.card_eq_coe_fintype_card]
      have hh := hn.trans (h.trans ha)
      exact (Nat.not_succ_le_self n) (by exact_mod_cast hh)
    have hx : ∃ x, ∀ i, (r : ℝ) < dist x (p i) := by
      by_contra! hh
      apply hnot
      apply coverOf
      intro x _
      obtain ⟨i, hi⟩ := hh x
      exact ⟨p i, mem_range_self _, hi⟩
    obtain ⟨x, hx⟩ := hx
    refine ⟨Fin.cons x p, ?_⟩
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
      simpa using hx j
    · refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
      · simpa [dist_comm] using hx i
      · exact hp i j (fun e => h (congrArg Fin.succ e))

lemma finiteMargin {ι : Type v} [Fintype ι] (a b : ℝ) (hab : a < b)
    (d : ι → ℝ) (hd : ∀ i, a < d i) : ∃ t, a < t ∧ t ≤ b ∧ ∀ i, t ≤ d i := by
  classical
  have h (s : Finset ι) : ∃ t, a < t ∧ t ≤ b ∧ ∀ i ∈ s, t ≤ d i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨b, hab, le_rfl, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨t, ht, htb, hts⟩ := ih
      refine ⟨min t (d i), lt_min ht (hd i), (min_le_left ..).trans htb, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right ..
      · exact (min_le_left ..).trans (hts j hj)
  simpa using h Finset.univ

lemma encodePack {X : Type u} [MetricSpace X] {n : ℕ} {r : NNReal}
    (hr : (r : ℝ) < 2) (p : Fin n → X)
    (hp : ∀ i j, i ≠ j → (r : ℝ) < dist (p i) (p j)) :
    ∃ f : (Fin n → Bool) → BoundedContinuousFunction X ℝ,
      (∀ b, f b ∈ lipschitzClass X) ∧ ∀ b c, b ≠ c → (r : ℝ) < dist (f b) (f c) := by
  classical
  have hpI : Function.Injective p := by
    intro i j e
    by_contra h
    have hh := hp i j h
    rw [e, dist_self] at hh
    exact (not_lt_of_ge r.coe_nonneg) hh
  let d (ij : Fin n × Fin n) := if ij.1 = ij.2 then (2 : ℝ) else dist (p ij.1) (p ij.2)
  have hd : ∀ ij, (r : ℝ) < d ij := by
    intro ij
    dsimp [d]
    split_ifs with h
    · exact hr
    · exact hp _ _ h
  obtain ⟨t, ht, ht2, htd⟩ := finiteMargin (r : ℝ) 2 hr d hd
  have ht0 : 0 ≤ t := r.coe_nonneg.trans ht.le
  have hd' (i j : Fin n) (h : i ≠ j) : t ≤ dist (p i) (p j) := by
    simpa [d, h] using htd (i,j)
  let val (b : Fin n → Bool) (i : Fin n) : ℝ := if b i then t / 2 else -(t / 2)
  have hval (b : Fin n → Bool) (i : Fin n) : val b i ∈ Icc (-1 : ℝ) 1 := by
    simp only [val, mem_Icc]
    split <;> constructor <;> linarith
  have ext (b : Fin n → Bool) : ∃ f : BoundedContinuousFunction X ℝ,
      f ∈ lipschitzClass X ∧ ∀ i, f (p i) = val b i := by
    let v (x : X) := if h : x ∈ range p then val b (Classical.choose h) else 0
    have hv (i : Fin n) : v (p i) = val b i := by
      have h : p i ∈ range p := mem_range_self i
      dsimp only [v]
      rw [dif_pos h, hpI (Classical.choose_spec h)]
    have hL : LipschitzOnWith 1 v (range p) := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [hv, hv, NNReal.coe_one, one_mul]
      by_cases h : i = j
      · subst j; simp
      · apply le_trans _ (hd' i j h)
        rw [Real.dist_eq, abs_le]
        simp only [val]
        split <;> split <;> constructor <;> linarith
    obtain ⟨g, hg, hvg⟩ := hL.extend_real
    let w : X → ℝ := fun x => min (max (g x) (-1)) 1
    have hw : LipschitzWith 1 w := (hg.max_const _).min_const _
    have hwI (x : X) : w x ∈ Icc (-1 : ℝ) 1 :=
      ⟨le_min (le_max_right ..) (by norm_num), min_le_right ..⟩
    let f := BoundedContinuousFunction.mkOfBound ⟨w, hw.continuous⟩ 2 (fun x y => by
      change dist (w x) (w y) ≤ 2
      have hx := hwI x
      have hy := hwI y
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩)
    refine ⟨f, ⟨hw, hwI⟩, fun i => ?_⟩
    change w (p i) = val b i
    have he : g (p i) = val b i := (hvg (mem_range_self i)).symm.trans (hv i)
    simp only [w, he, max_eq_left (hval b i).1, min_eq_left (hval b i).2]
  choose f hf hfp using ext
  refine ⟨f, hf, ?_⟩
  intro b c hbc
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ c i := by
    by_contra! h; exact hbc (funext h)
  have he : dist (f b (p i)) (f c (p i)) = t := by
    rw [hfp, hfp, Real.dist_eq]
    cases hb : b i <;> cases hc : c i <;> simp_all [val, abs_of_nonneg]
    rw [abs_of_nonpos (by linarith)]
    ring
  exact ht.trans_le (he ▸ BoundedContinuousFunction.dist_coe_le_dist (p i))

lemma packBound {X : Type u} [MetricSpace X] (ε : NNReal) {n : ℕ}
    (f : (Fin n → Bool) → BoundedContinuousFunction X ℝ)
    (hf : ∀ b, f b ∈ lipschitzClass X)
    (hsep : ∀ b c, b ≠ c → ((2 * ε : NNReal) : ℝ) < dist (f b) (f c)) :
    ((2 ^ n : ℕ) : ENat) ≤ coveringNumber ε (lipschitzClass X) := by
  have hi : Function.Injective f := by
    intro b c he
    by_contra h
    have hh := hsep b c h
    rw [he, dist_self] at hh
    exact (not_lt_of_ge (NNReal.coe_nonneg _)) hh
  have hs : IsSeparated (↑(2 * ε : NNReal)) (range f) := by
    rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ h
    have hh := hsep b c (fun e => h (congrArg f e))
    change (↑(2 * ε : NNReal) : ENNReal) < edist (f b) (f c)
    rw [edist_nndist, ENNReal.coe_lt_coe]
    exact NNReal.coe_lt_coe.mp hh
  have h := (hs.encard_le_packingNumber (show range f ⊆ lipschitzClass X by rintro _ ⟨b,rfl⟩; exact hf b)).trans
    ((packingNumber_two_mul_le_externalCoveringNumber ε _).trans (externalCoveringNumber_le_coveringNumber ε _))
  have hb := hi.encard_range.trans h
  rw [ENat.card_eq_coe_fintype_card] at hb
  simpa using hb

lemma lower {X : Type u} [MetricSpace X] (ε : NNReal) (hε : ε < 1) :
    ((ENNReal.ofReal (Real.log 2) * (coveringNumber (2 * ε) (univ : Set X) : ENNReal) : ENNReal) : EReal) ≤
      ENNReal.log (coveringNumber ε (lipschitzClass X) : ENNReal) := by
  let N := coveringNumber (2 * ε) (univ : Set X)
  let F := coveringNumber ε (lipschitzClass X)
  have hl (n : ℕ) (hn : (n : ENat) ≤ N) : ((2^n : ℕ) : ENat) ≤ F := by
    obtain ⟨p, hp⟩ := findPack (2 * ε) n hn
    have hr : ((2 * ε : NNReal) : ℝ) < 2 := by
      have hh : (ε : ℝ) < 1 := by exact_mod_cast hε
      push_cast
      linarith
    obtain ⟨f, hf, hsep⟩ := encodePack hr p hp
    exact packBound ε f hf hsep
  change ((ENNReal.ofReal (Real.log 2) * (N : ENNReal) : ENNReal) : EReal) ≤ ENNReal.log (F : ENNReal)
  by_cases hN : N = ⊤
  · have hF : F = ⊤ := ENat.eq_top_iff_forall_ge.mpr (fun n => by
      have hpow : n ≤ 2 ^ n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ]
          have : 0 < (2 : ℕ)^n := by positivity
          omega
      exact (show (n : ENat) ≤ ((2^n : ℕ) : ENat) by exact_mod_cast hpow).trans (hl n (by rw [hN]; exact le_top)))
    simp [hF]
  · let n := N.toNat
    have hn : (n : ENat) = N := ENat.natCast_toNat hN
    have h := hl n hn.le
    have h' : (((2 ^ n : ℕ) : ENat) : ENNReal) ≤ (F : ENNReal) := by exact_mod_cast h
    apply le_trans _ (ENNReal.log_monotone h')
    rw [← hn, logNatPow 2 n (by norm_num)]
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [castN, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hl2, EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity), mul_comm]
    norm_num only [Nat.cast_ofNat, le_refl]

lemma radPos (j : ℕ) : (0 : ℝ) < (rad j : ℝ) := by
  push_cast
  positivity

lemma radStep (j : ℕ) : (rad j : ℝ) = 2 * (rad (j+1) : ℝ) := by
  push_cast
  rw [pow_succ]
  ring

lemma sameDigits {a b : ℝ} (h : |a-b| ≤ 6)
    (he : ⌊a⌋ % 8 = ⌊b⌋ % 8) : |a-b| ≤ 1 := by
  have ha := Int.floor_le a
  have hb := Int.floor_le b
  have ha' := Int.lt_floor_add_one a
  have hb' := Int.lt_floor_add_one b
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hl' : ⌊a⌋ - ⌊b⌋ > -7 := by
    exact_mod_cast (show (⌊a⌋ : ℝ) - (⌊b⌋ : ℝ) > -7 by linarith)
  have hu' : ⌊a⌋ - ⌊b⌋ < 7 := by
    exact_mod_cast (show (⌊a⌋ : ℝ) - (⌊b⌋ : ℝ) < 7 by linarith)
  have he' : ⌊a⌋ = ⌊b⌋ := by omega
  rw [he'] at ha ha'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma localDiff {X : Type u} [MetricSpace X]
    {f g : BoundedContinuousFunction X ℝ}
    (hf : f ∈ lipschitzClass X) (hg : g ∈ lipschitzClass X) (x y : X) :
    |f x - g x| ≤ 2 * dist x y + |f y - g y| := by
  have h₁ := hf.1.dist_le_mul x y
  have h₂ := hg.1.dist_le_mul y x
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h₁ h₂
  rw [dist_comm y x] at h₂
  calc
    |f x - g x| = |(f x - f y) + (f y - g y) + (g y - g x)| := by ring_nf
    _ ≤ |f x - f y| + |f y - g y| + |g y - g x| := (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ _ := by linarith

lemma codeCover {X : Type u} [MetricSpace X] {ε : NNReal} (J : ℕ)
    (hε : 3 * (rad J : ℝ) ≤ (ε : ℝ))
    (T : ℕ → Set X) (hT : ∀ j ≤ J, IsCover (rad j) univ (T j))
    [∀ j : Fin (J+1), Fintype (T j)] :
    coveringNumber ε (lipschitzClass X) ≤
      ((8 ^ ∑ j : Fin (J+1), Fintype.card (T j) : ℕ) : ENat) := by
  classical
  let I := Σ j : Fin (J+1), T j
  let code (f : BoundedContinuousFunction X ℝ) (i : I) : Fin 8 :=
    ⟨(⌊f i.2 / (rad i.1 : ℝ)⌋ % 8).toNat, by omega⟩
  have bound {f g : BoundedContinuousFunction X ℝ}
      (hf : f ∈ lipschitzClass X) (hg : g ∈ lipschitzClass X) (he : code f = code g) :
      dist f g ≤ (ε : ℝ) := by
    have sep (j : ℕ) (hj : j ≤ J) (x : T j) : |f x - g x| ≤ (rad j : ℝ) := by
      induction j with
      | zero =>
        have hfx := hf.2 x
        have hgx := hg.2 x
        have hc : (⌊f x / (rad 0 : ℝ)⌋ % 8).toNat = (⌊g x / (rad 0 : ℝ)⌋ % 8).toNat :=
          congrArg Fin.val (congrFun he ⟨⟨0, by omega⟩, x⟩)
        have hd : ⌊f x / (rad 0 : ℝ)⌋ % 8 = ⌊g x / (rad 0 : ℝ)⌋ % 8 := by omega
        have ha : |f x - g x| ≤ 6 := abs_le.mpr ⟨by linarith [hfx.1,hgx.2], by linarith [hfx.2,hgx.1]⟩
        simpa using sameDigits (a := f x / (rad 0 : ℝ)) (b := g x / (rad 0 : ℝ)) (by simpa using ha) hd
      | succ j ih =>
        obtain ⟨y, hy, hxy⟩ := coverAt (hT j (by omega)) (x : X) (mem_univ _)
        have h₁ := localDiff hf hg (x : X) y
        have h₂ := ih (by omega) ⟨y,hy⟩
        have ha : |f x - g x| ≤ 6 * (rad (j+1) : ℝ) := by
          change |f y - g y| ≤ (rad j : ℝ) at h₂
          rw [radStep j] at hxy h₂
          linarith
        have hd : ⌊f x / (rad (j+1) : ℝ)⌋ % 8 = ⌊g x / (rad (j+1) : ℝ)⌋ % 8 := by
          have hc : (⌊f x / (rad (j+1) : ℝ)⌋ % 8).toNat = (⌊g x / (rad (j+1) : ℝ)⌋ % 8).toNat :=
            congrArg Fin.val (congrFun he ⟨⟨j+1, by omega⟩, x⟩)
          omega
        have hr := radPos (j+1)
        have hq : |f x / (rad (j+1) : ℝ) - g x / (rad (j+1) : ℝ)| ≤ 6 := by
          rwa [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
        have hq' := sameDigits hq hd
        rwa [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul] at hq'
    apply (BoundedContinuousFunction.dist_le ε.coe_nonneg).2
    intro x
    obtain ⟨y, hy, hxy⟩ := coverAt (hT J le_rfl) x (mem_univ _)
    have h₁ := localDiff hf hg x y
    have h₂ := sep J le_rfl ⟨y,hy⟩
    change |f y - g y| ≤ (rad J : ℝ) at h₂
    rw [Real.dist_eq]
    linarith
  let F := lipschitzClass X
  let c : F → I → Fin 8 := fun f => code f
  let rep (z : range c) : F := Classical.choose z.property
  have hrep (z : range c) : c (rep z) = z := Classical.choose_spec z.property
  let p : range c → BoundedContinuousFunction X ℝ := fun z => rep z
  have hs : range p ⊆ F := by rintro _ ⟨z,rfl⟩; exact (rep z).property
  have hc : IsCover ε F (range p) := by
    apply coverOf
    intro f hf
    let z : range c := ⟨c ⟨f,hf⟩, mem_range_self (⟨f,hf⟩ : F)⟩
    exact ⟨p z, mem_range_self _, bound hf (rep z).property (hrep z).symm⟩
  calc
    coveringNumber ε F ≤ (range p).encard := hc.coveringNumber_le_encard hs
    _ = (p '' univ).encard := by rw [image_univ]
    _ ≤ (univ : Set (range c)).encard := encard_image_le _ _
    _ = (range c).encard := by rw [encard_univ, ENat.card_coe_set_eq]
    _ ≤ ENat.card (I → Fin 8) := encard_le_card
    _ = _ := by simp [I, ENat.card_eq_coe_fintype_card, Fintype.card_sigma]

lemma radiusCeil (ε : NNReal) (hε : 0 < ε) :
    3 * (rad ⌈Real.logb 2 (4 / (ε : ℝ))⌉₊ : ℝ) ≤ (ε : ℝ) := by
  let J := ⌈Real.logb 2 (4 / (ε : ℝ))⌉₊
  have hpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hp : 4 / (ε : ℝ) ≤ (2 : ℝ) ^ J := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp (Nat.le_ceil _)
  change 3 * (rad J : ℝ) ≤ (ε : ℝ)
  push_cast
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hpos] at hp
  linarith [mul_comm ((2 : ℝ)^J) (ε : ℝ)]

lemma upper {X : Type u} [MetricSpace X] {ε : NNReal} (J : ℕ)
    (hε : 3 * (rad J : ℝ) ≤ (ε : ℝ)) :
    ENNReal.log (coveringNumber ε (lipschitzClass X) : ENNReal) ≤
      ((ENNReal.ofReal 3 * ∑ j ∈ Finset.range (J+1), (coveringNumber (rad j) (univ : Set X) : ENNReal) : ENNReal) : EReal) := by
  classical
  let S : ENNReal := ∑ j ∈ Finset.range (J+1), (coveringNumber (rad j) (univ : Set X) : ENNReal)
  change _ ≤ ((ENNReal.ofReal 3 * S : ENNReal) : EReal)
  by_cases h : ∃ j ≤ J, coveringNumber (rad j) (univ : Set X) = ⊤
  · obtain ⟨j, hj, hj'⟩ := h
    have hv : (coveringNumber (rad j) (univ : Set X) : ENNReal) ≤ S :=
      Finset.single_le_sum (f := fun k => (coveringNumber (rad k) (univ : Set X) : ENNReal))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    rw [hj'] at hv
    have he : S = ⊤ := top_unique (by simpa using hv)
    rw [he, ENNReal.mul_top (by norm_num), EReal.coe_ennreal_top]
    exact le_top
  · push Not at h
    let T (j : ℕ) : Set X := minimalCover (rad j) (univ : Set X)
    have ht (j : ℕ) (hj : j ≤ J) : IsCover (rad j) univ (T j) := isCover_minimalCover (h j hj)
    letI (j : Fin (J+1)) : Fintype (T j) := (finite_minimalCover (ε := rad j) (A := (univ : Set X))).fintype
    let n := ∑ j : Fin (J+1), Fintype.card (T j)
    have hn : S = (n : ENNReal) := by
      dsimp [S, n]
      rw [← Fin.sum_univ_eq_sum_range]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      rw [← encard_minimalCover (h j (Nat.le_of_lt_succ j.isLt))]
      change ((T j).encard : ENNReal) = (Fintype.card (T j) : ENNReal)
      rw [← Set.coe_fintypeCard, castN]
    have hlog := ENNReal.log_monotone (show (coveringNumber ε (lipschitzClass X) : ENNReal) ≤ ((8 ^ n : ℕ) : ENat) by
      exact_mod_cast codeCover J hε T ht)
    rw [logNatPow 8 n (by norm_num)] at hlog
    have hb : Real.log 8 ≤ 3 := by
      have he : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
      rw [he, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      have hh := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
      linarith
    refine hlog.trans ?_
    rw [hn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num), EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity)]
    apply EReal.coe_le_coe_iff.mpr
    change (n : ℝ) * Real.log 8 ≤ 3 * n
    rw [mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)

lemma smallCover {X : Type u} [MetricSpace X] {r : NNReal} {s : Set X} {m : ℕ}
    (h : externalCoveringNumber r s ≤ (m : ENat)) :
    ∃ t : Finset X, IsCover r s (t : Set X) ∧ t.card ≤ m := by
  classical
  have hae : ∃ T : Set X, IsCover r s T ∧ T.encard ≤ (m : ENat) := by
    by_contra! hn
    have hh : ((m+1 : ℕ) : ENat) ≤ externalCoveringNumber r s := by
      unfold externalCoveringNumber
      refine le_iInf fun T => le_iInf fun hT => ?_
      have ht := hn T hT
      by_cases he : T.encard = ⊤
      · rw [he]; exact le_top
      · rw [← ENat.natCast_toNat he] at ht ⊢
        exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast ht : m < T.encard.toNat))
    have hh' : m+1 ≤ m := by exact_mod_cast hh.trans h
    omega
  obtain ⟨T,hT,hTc⟩ := hae
  have hf : T.Finite := Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top (by simp) hTc)
  refine ⟨hf.toFinset, ?_, ?_⟩
  · simpa using hT
  · rw [hf.encard_eq_coe_toFinset_card] at hTc
    exact_mod_cast hTc

lemma dyadicNet {X : Type u} [MetricSpace X] (hd : ediam (univ : Set X) = 1)
    {m : ℕ} (hm : HasDoublingBound X m) (j : ℕ) :
    ∃ t : Finset X, IsCover (rad j) univ (t : Set X) ∧ t.card ≤ m^j := by
  classical
  have hne : (univ : Set X).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, ediam_empty] at hd
    norm_num at hd
  induction j with
  | zero =>
    obtain ⟨x,_⟩ := hne
    refine ⟨{x}, coverOf ?_, by simp⟩
    intro y _
    refine ⟨x, by simp, ?_⟩
    have he := edist_le_ediam_of_mem (mem_univ y) (mem_univ x)
    rw [hd, edist_dist] at he
    simpa using he
  | succ j ih =>
    obtain ⟨t, ht, htcard⟩ := ih
    have hh (x : X) := smallCover (hm x (rad j) (by dsimp [rad]; positivity))
    choose T hT hc using hh
    have hre : rad j / 2 = rad (j+1) := by
      dsimp [rad]; rw [pow_succ]; ring
    refine ⟨t.biUnion T, coverOf ?_, ?_⟩
    · intro x _
      obtain ⟨y, hy, hxy⟩ := coverAt ht x (mem_univ _)
      obtain ⟨z, hz, hxz⟩ := coverAt (hT y) x (mem_closedBall.mpr hxy)
      refine ⟨z, Finset.mem_biUnion.mpr ⟨y,hy,hz⟩, ?_⟩
      rwa [hre] at hxz
    · calc
        (t.biUnion T).card ≤ ∑ x ∈ t, (T x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ t, m := Finset.sum_le_sum (fun x _ => hc x)
        _ = t.card * m := by simp
        _ ≤ m ^ (j+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ htcard

lemma twoLe {X : Type u} [MetricSpace X] (hd : ediam (univ : Set X) = 1)
    {m : ℕ} (hm : HasDoublingBound X m) : 2 ≤ m := by
  by_contra! h
  obtain ⟨t, ht, hc⟩ := dyadicNet hd hm 2
  have ht1 : t.card ≤ 1 := hc.trans (by interval_cases m <;> norm_num)
  have hb : ∀ x y : X, edist x y ≤ (1/2 : ENNReal) := by
    intro x y
    obtain ⟨a, ha, hxa⟩ := coverAt ht x (mem_univ _)
    obtain ⟨b, hb, hyb⟩ := coverAt ht y (mem_univ _)
    have he : a = b := Finset.card_le_one.mp ht1 a ha b hb
    subst b
    have hxy := dist_triangle_right x y a
    have hq : (rad 2 : ℝ) = 1/4 := by norm_num [rad]
    rw [hq] at hxa hyb
    have hh : ENNReal.ofReal (1/2 : ℝ) = 1/2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [edist_dist, ← hh]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hh := (ediam_le_iff.mpr (fun x _ y _ => hb x y) : ediam (univ : Set X) ≤ 1/2)
  rw [hd] at hh
  norm_num at hh

lemma geometric (m : ℕ) (hm : 2 ≤ m) (J : ℕ) :
    (∑ j ∈ Finset.range (J+1), (m : ℝ)^j) ≤ 2 * (m : ℝ)^J := by
  induction J with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h := mul_le_mul_of_nonneg_left hm' (show 0 ≤ (m : ℝ)^j by positivity)
    linarith

lemma scaleBound (ε : NNReal) (hε : 0 < ε) (hε1 : ε < 1) (m : ℕ) (hm : 2 ≤ m) :
    6 * (m : ℝ) ^ ⌈Real.logb 2 (4 / (ε : ℝ))⌉₊ ≤
      Real.rpow (64 / (ε : ℝ)) (Real.logb 2 (m : ℝ)) := by
  let L := Real.logb 2 (4 / (ε : ℝ))
  let J := ⌈L⌉₊
  let D := Real.logb 2 (m : ℝ)
  change 6 * (m : ℝ)^J ≤ (64 / (ε : ℝ)) ^ D
  have hp : (0 : ℝ) < ε := by exact_mod_cast hε
  have hlt : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hp]; linarith)
  have hJ : (J : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL).le
  have hE : (2 : ℝ)^J ≤ 8 / (ε : ℝ) := by
    rw [← Real.rpow_natCast]
    calc
      (2 : ℝ) ^ (J : ℝ) ≤ (2 : ℝ) ^ (L+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ
      _ = _ := by
        rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
        dsimp [L]
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        ring
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : 1 ≤ D := (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr (by simpa using hm')
  have he : (m : ℝ)^J ≤ (8 / (ε : ℝ)) ^ D := by
    calc
      (m : ℝ)^J = ((2 : ℝ) ^ D)^J := by
        dsimp [D]
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ = ((2 : ℝ)^J) ^ D := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hE (by linarith)
  have h8 : 6 ≤ (8 : ℝ) ^ D := by
    calc
      (6 : ℝ) ≤ (8 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hD
  have hbase : 64 / (ε : ℝ) = 8 * (8 / (ε : ℝ)) := by ring
  rw [hbase, Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul h8 he (by positivity) (by positivity)

lemma doubling {X : Type u} [MetricSpace X] (hd : ediam (univ : Set X) = 1)
    (ε : NNReal) (hε : 0 < ε) (hε1 : ε < 1) (m : ℕ) (hm : HasDoublingBound X m) :
    ENNReal.log (coveringNumber ε (lipschitzClass X) : ENNReal) ≤
      (Real.rpow (64 / (ε : ℝ)) (Real.logb 2 (m : ℝ)) : EReal) := by
  let J := ⌈Real.logb 2 (4 / (ε : ℝ))⌉₊
  let S : ℝ := ∑ j ∈ Finset.range (J+1), (m : ℝ)^j
  have hs : (∑ j ∈ Finset.range (J+1), (coveringNumber (rad j) (univ : Set X) : ENNReal)) ≤ ENNReal.ofReal S := by
    dsimp [S]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨t, ht, hc⟩ := dyadicNet hd hm j
    have hh := ht.coveringNumber_le_encard (subset_univ _)
    rw [Set.encard_coe_eq_coe_finsetCard] at hh
    have h' : coveringNumber (rad j) (univ : Set X) ≤ ((m^j : ℕ) : ENat) := hh.trans (by exact_mod_cast hc)
    rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
    exact_mod_cast h'
  have hh := upper (X := X) J (radiusCeil ε hε)
  refine hh.trans ((EReal.coe_ennreal_le_coe_ennreal_iff.mpr (mul_le_mul_of_nonneg_left hs (by positivity))).trans ?_)
  rw [← ENNReal.ofReal_mul (by norm_num), EReal.coe_ennreal_ofReal,
    max_eq_left (by dsimp [S]; positivity)]
  have hb : 3 * S ≤ 6 * (m : ℝ)^J := by
    dsimp only [S]
    linarith [geometric m (twoLe hd hm) J]
  exact EReal.coe_le_coe_iff.mpr (hb.trans (scaleBound ε hε hε1 m (twoLe hd hm)))

end OMA.Entropy

open OMA.Entropy

theorem OMA.solution : type_of% @OMA.S_mo_154427.main := by
  refine ⟨3, 64, by norm_num, by norm_num, ?_⟩
  intro X _ hd ε hε hε1
  dsimp only
  refine ⟨lower ε hε1, upper _ (radiusCeil ε hε), ?_⟩
  intro m hm
  exact doubling hd ε hε hε1 m hm.1