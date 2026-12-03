import OMAStatements.S_mo_448683
import Mathlib

namespace OMA.W289b

open Finset

theorem count (U L T : Finset ℕ) (m : ℕ) (hLT : L ⊆ T) (g : Finset ℕ → Finset ℕ)
    (𝒜 : Finset (Finset ℕ)) (h𝒜 : ∀ A ∈ 𝒜, A ∈ powersetCard m U ∧ A ∩ T = g (A ∩ L)) :
    𝒜.card ≤ 2 ^ L.card * (U \ T).card.choose ((U \ T).card / 2) := by
  classical
  calc 𝒜.card ≤ (L.powerset.sigma fun S => powersetCard (m - (g S).card) (U \ T)).card := by
        apply card_le_card_of_injOn (fun A => (⟨A ∩ L, A \ T⟩ : Σ _ : Finset ℕ, Finset ℕ))
        · intro A hA
          obtain ⟨h1, h2⟩ := h𝒜 A hA
          rw [mem_powersetCard] at h1
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powerset, mem_powersetCard]
          refine ⟨inter_subset_right, sdiff_subset_sdiff h1.1 le_rfl, ?_⟩
          have := card_sdiff_add_card_inter A T
          rw [← h2]; omega
        · intro A hA A' hA' heq
          simp only [Sigma.mk.injEq, heq_eq_eq] at heq
          obtain ⟨e1, e2⟩ := heq
          have k1 := (h𝒜 A hA).2
          have k2 := (h𝒜 A' hA').2
          have key : ∀ X : Finset ℕ, X = (X ∩ T) ∪ (X \ T) := fun X => by
            ext x; by_cases hx : x ∈ T <;> simp [hx]
          rw [key A, key A', k1, k2, e1, e2]
    _ = ∑ S ∈ L.powerset, (U \ T).card.choose (m - (g S).card) := by
        rw [card_sigma]; simp [card_powersetCard]
    _ ≤ ∑ S ∈ L.powerset, (U \ T).card.choose ((U \ T).card / 2) :=
        sum_le_sum fun _ _ => Nat.choose_le_middle _ _
    _ = _ := by simp [card_powerset]

theorem cb3 (j : ℕ) (hj : 1 ≤ j) : ∀ k, 3 ^ k * j.centralBinom ≤ (j + k).centralBinom := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ (j + k)
    have h2 : 3 * (j + k).centralBinom ≤ (j + k + 1).centralBinom := by
      have hp : 0 < j + k + 1 := by omega
      have hc := (j + k).centralBinom.zero_le
      refine Nat.le_of_mul_le_mul_left ?_ hp
      calc (j + k + 1) * (3 * (j + k).centralBinom) ≤ 2 * (2 * (j + k) + 1) * (j + k).centralBinom := by
            nlinarith
        _ = _ := h.symm
    calc 3 ^ (k + 1) * j.centralBinom = 3 * (3 ^ k * j.centralBinom) := by ring
      _ ≤ 3 * (j + k).centralBinom := by omega
      _ ≤ _ := by rw [← add_assoc]; exact h2

theorem cbk (m k : ℕ) (hk : k ≤ m) : 2 * 3 ^ k * (m - k).centralBinom ≤ 3 * m.centralBinom := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · have := cb3 1 le_rfl (k - 1)
      rw [show 1 + (k - 1) = k by omega] at this
      simp only [Nat.sub_self, Nat.centralBinom_zero, mul_one]
      have e : (1 : ℕ).centralBinom = 2 := by decide
      rw [e] at this
      have : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
      nlinarith
  · have := cb3 (m - k) (by omega) k
    rw [show m - k + k = m by omega] at this
    nlinarith

def Lset (s m : ℕ) : Finset ℕ := (range (2 * m)).filter (fun i => i < s - i ∧ s - i < 2 * m)

def Tset (s m : ℕ) : Finset ℕ := Lset s m ∪ (Lset s m).image (fun i => s - i)

theorem Tsub (s m : ℕ) : Tset s m ⊆ range (2 * m) := by
  intro x hx
  simp only [Tset, Lset, mem_union, mem_filter, mem_image, mem_range] at hx ⊢
  rcases hx with h | ⟨i, h, rfl⟩ <;> omega

theorem Tcard (s m : ℕ) : (Tset s m).card = 2 * (Lset s m).card := by
  unfold Tset
  rw [card_union_of_disjoint, card_image_of_injOn]
  · ring
  · intro i hi j hj e
    simp only [Lset, coe_filter, Set.mem_ofPred_eq, mem_range] at hi hj
    simp only at e
    omega
  · rw [disjoint_left]
    intro x hx hx'
    simp only [Lset, mem_filter, mem_image, mem_range] at hx hx'
    obtain ⟨i, hi, rfl⟩ := hx'
    omega

theorem Lle (s m : ℕ) : (Lset s m).card ≤ m := by
  have h1 := card_le_card (Tsub s m)
  rw [Tcard, card_range] at h1
  omega

def exc (A B : Finset ℕ) : Finset ℕ :=
  ((image₂ Nat.add A A ∪ image₂ Nat.add B B) \ image₂ Nat.add A B) ∪
    (image₂ Nat.add A B \ (image₂ Nat.add A A ∪ image₂ Nat.add B B))

theorem mono_or_split (m s : ℕ) (A : Finset ℕ) (hA : A ⊆ range (2 * m))
    (h : s ∈ exc A (range (2 * m) \ A)) :
    A ∩ Tset s m = (A ∩ Lset s m) ∪ (A ∩ Lset s m).image (fun i => s - i) ∨
    A ∩ Tset s m = (A ∩ Lset s m) ∪ (Lset s m \ (A ∩ Lset s m)).image (fun i => s - i) := by
  simp only [exc, mem_union, mem_sdiff] at h
  rcases h with ⟨_, hm⟩ | ⟨_, hs⟩
  · left
    have hiff : ∀ i ∈ Lset s m, (i ∈ A ↔ s - i ∈ A) := by
      intro i hi
      simp only [Lset, mem_filter, mem_range] at hi
      constructor
      · intro hiA
        by_contra hn
        exact hm (mem_image₂.mpr ⟨i, hiA, s - i, by simp [hn]; omega, by simp; omega⟩)
      · intro hiA
        by_contra hn
        exact hm (mem_image₂.mpr ⟨s - i, hiA, i, by simp [hn]; omega, by simp; omega⟩)
    ext x
    simp only [Tset, mem_inter, mem_union, mem_image]
    constructor
    · rintro ⟨hx, hx' | ⟨i, hi, rfl⟩⟩
      · exact Or.inl ⟨hx, hx'⟩
      · exact Or.inr ⟨i, ⟨(hiff i hi).mpr hx, hi⟩, rfl⟩
    · rintro (⟨hx, hx'⟩ | ⟨i, ⟨hiA, hi⟩, rfl⟩)
      · exact ⟨hx, Or.inl hx'⟩
      · exact ⟨(hiff i hi).mp hiA, Or.inr ⟨i, hi, rfl⟩⟩
  · right
    have hiff : ∀ i ∈ Lset s m, (i ∈ A ↔ s - i ∉ A) := by
      intro i hi
      simp only [Lset, mem_filter, mem_range] at hi
      constructor
      · intro hiA hn
        exact hs (Or.inl (mem_image₂.mpr ⟨i, hiA, s - i, hn, by simp; omega⟩))
      · intro hn
        by_contra hiA
        exact hs (Or.inr (mem_image₂.mpr ⟨i, by simp [hiA]; omega, s - i, by simp [hn]; omega,
          by simp; omega⟩))
    ext x
    simp only [Tset, mem_inter, mem_union, mem_image, mem_sdiff]
    constructor
    · rintro ⟨hx, hx' | ⟨i, hi, rfl⟩⟩
      · exact Or.inl ⟨hx, hx'⟩
      · exact Or.inr ⟨i, ⟨hi, fun h => (hiff i hi).mp h.1 hx⟩, rfl⟩
    · rintro (⟨hx, hx'⟩ | ⟨i, ⟨hi, hn⟩, rfl⟩)
      · exact ⟨hx, Or.inl hx'⟩
      · refine ⟨?_, Or.inr ⟨i, hi, rfl⟩⟩
        by_contra h'
        exact hn ⟨(hiff i hi).mpr h', hi⟩

theorem bad_card (m s : ℕ) :
    (((range (2 * m)).powersetCard m).filter (fun A => s ∈ exc A (range (2 * m) \ A))).card ≤
      2 * (2 ^ (Lset s m).card * (m - (Lset s m).card).centralBinom) := by
  set F := ((range (2 * m)).powersetCard m).filter (fun A => s ∈ exc A (range (2 * m) \ A))
  have hUT : (range (2 * m) \ Tset s m).card = 2 * (m - (Lset s m).card) := by
    have := card_sdiff_add_card_inter (range (2 * m)) (Tset s m)
    rw [inter_eq_right.mpr (Tsub s m), Tcard, card_range] at this
    have := Lle s m
    omega
  have hc : ∀ g : Finset ℕ → Finset ℕ,
      (F.filter (fun A => A ∩ Tset s m = g (A ∩ Lset s m))).card ≤
        2 ^ (Lset s m).card * (m - (Lset s m).card).centralBinom := by
    intro g
    have := count (range (2 * m)) (Lset s m) (Tset s m) m subset_union_left g
      (F.filter (fun A => A ∩ Tset s m = g (A ∩ Lset s m)))
      (fun A hA => ⟨(mem_filter.mp (mem_filter.mp hA).1).1, (mem_filter.mp hA).2⟩)
    rw [hUT, Nat.mul_div_cancel_left _ (by norm_num)] at this
    exact this
  have hsub : F ⊆ F.filter (fun A => A ∩ Tset s m = (fun S => S ∪ S.image (fun i => s - i)) (A ∩ Lset s m)) ∪
      F.filter (fun A => A ∩ Tset s m = (fun S => S ∪ (Lset s m \ S).image (fun i => s - i)) (A ∩ Lset s m)) := by
    intro A hA
    have hA' := hA
    simp only [F, mem_filter, mem_powersetCard] at hA'
    rcases mono_or_split m s A hA'.1.1 hA'.2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hA, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hA, h⟩)
  calc F.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by
        have h1 := hc (fun S => S ∪ S.image (fun i => s - i))
        have h2 := hc (fun S => S ∪ (Lset s m \ S).image (fun i => s - i))
        simp only at h1 h2 ⊢
        omega

theorem Llow1 (m s : ℕ) (hs : s < 2 * m) : (s + 1) / 2 ≤ (Lset s m).card := by
  have : range ((s + 1) / 2) ⊆ Lset s m := by
    intro i hi
    simp only [Lset, mem_range, mem_filter] at hi ⊢
    omega
  simpa using card_le_card this

theorem Llow2 (m t : ℕ) (ht : t < 2 * m) : (2 * m - 1 - t) / 2 ≤ (Lset (2 * m + t) m).card := by
  have : (range ((2 * m - 1 - t) / 2)).image (fun i => t + 1 + i) ⊆ Lset (2 * m + t) m := by
    intro i hi
    simp only [Lset, mem_range, mem_filter, mem_image] at hi ⊢
    omega
  have h2 := card_le_card this
  rwa [card_image_of_injective _ (add_right_injective _), card_range] at h2

theorem geo2 (M : ℕ) : ∑ u ∈ range (2 * M), ((2 : ℝ) / 3) ^ (u / 2) ≤ 6 := by
  have e : ∀ M, ∑ u ∈ range (2 * M), ((2 : ℝ) / 3) ^ (u / 2) = 2 * ∑ v ∈ range M, ((2 : ℝ) / 3) ^ v := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, show (2 * M + 1) / 2 = M by omega, show (2 * M) / 2 = M by omega]
      ring
  rw [e]
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := M) (x := (2 : ℝ) / 3) (by norm_num) (by norm_num)
  rw [← range_eq_Ico] at this
  norm_num at this
  linarith

theorem bad_real (m s : ℕ) :
    ((((range (2 * m)).powersetCard m).filter (fun A => s ∈ exc A (range (2 * m) \ A))).card : ℝ) ≤
      3 * m.centralBinom * ((2 : ℝ) / 3) ^ (Lset s m).card := by
  have h1 := bad_card m s
  have h2 := cbk m _ (Lle s m)
  set k := (Lset s m).card
  have h1' : ((((range (2 * m)).powersetCard m).filter (fun A => s ∈ exc A (range (2 * m) \ A))).card : ℝ)
      ≤ 2 * (2 ^ k * ((m - k).centralBinom : ℝ)) := by exact_mod_cast h1
  have h2' : 2 * (3 : ℝ) ^ k * ((m - k).centralBinom : ℝ) ≤ 3 * m.centralBinom := by exact_mod_cast h2
  have hp : (0 : ℝ) < 3 ^ k := by positivity
  rw [div_pow]
  rw [show 3 * (m.centralBinom : ℝ) * (2 ^ k / 3 ^ k) = 2 ^ k * (3 * m.centralBinom) / 3 ^ k by ring]
  rw [le_div_iff₀ hp]
  have h22 : (0:ℝ) ≤ 2 ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2' h22]

theorem bound (m : ℕ) :
    (∑ A ∈ (range (2 * m)).powersetCard m, ((exc A (range (2 * m) \ A)).card : ℝ)) ≤
      36 * m.centralBinom := by
  set F := (range (2 * m)).powersetCard m
  have key : ∀ X Y : Finset ℕ, X ⊆ range (2 * m) → Y ⊆ range (2 * m) →
      image₂ Nat.add X Y ⊆ range (4 * m) := by
    intro X Y hX hY x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_image₂.mp hx
    have := mem_range.mp (hX ha); have := mem_range.mp (hY hb)
    simp only [mem_range, Nat.add_eq]; omega
  have hsub : ∀ A ∈ F, exc A (range (2 * m) \ A) ⊆ range (4 * m) := by
    intro A hA
    simp only [F, mem_powersetCard] at hA
    have hB : range (2 * m) \ A ⊆ range (2 * m) := sdiff_subset
    have h3 : image₂ Nat.add A A ∪ image₂ Nat.add (range (2 * m) \ A) (range (2 * m) \ A) ⊆ range (4 * m) :=
      union_subset (key _ _ hA.1 hA.1) (key _ _ hB hB)
    exact union_subset (sdiff_subset.trans h3) (sdiff_subset.trans (key _ _ hA.1 hB))
  have step1 : (∑ A ∈ F, ((exc A (range (2 * m) \ A)).card : ℝ)) =
      ∑ s ∈ range (4 * m), ((F.filter (fun A => s ∈ exc A (range (2 * m) \ A))).card : ℝ) := by
    have : ∀ A ∈ F, ((exc A (range (2 * m) \ A)).card : ℝ) =
        ∑ s ∈ range (4 * m), if s ∈ exc A (range (2 * m) \ A) then (1 : ℝ) else 0 := by
      intro A hA
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hsub A hA)]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_boole]
  rw [step1]
  calc ∑ s ∈ range (4 * m), ((F.filter (fun A => s ∈ exc A (range (2 * m) \ A))).card : ℝ)
      ≤ ∑ s ∈ range (4 * m), 3 * m.centralBinom * ((2 : ℝ) / 3) ^ (Lset s m).card :=
        sum_le_sum fun s _ => bad_real m s
    _ = 3 * m.centralBinom * ∑ s ∈ range (2 * m + 2 * m), ((2 : ℝ) / 3) ^ (Lset s m).card := by
        rw [mul_sum, show 4 * m = 2 * m + 2 * m by ring]
    _ ≤ 3 * m.centralBinom * 12 := by
        gcongr
        rw [sum_range_add]
        have hA : ∑ s ∈ range (2 * m), ((2 : ℝ) / 3) ^ (Lset s m).card ≤
            ∑ u ∈ range (2 * m), ((2 : ℝ) / 3) ^ (u / 2) := by
          refine sum_le_sum fun s hs => ?_
          rw [mem_range] at hs
          have := Llow1 m s hs
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hB : ∑ t ∈ range (2 * m), ((2 : ℝ) / 3) ^ (Lset (2 * m + t) m).card ≤
            ∑ u ∈ range (2 * m), ((2 : ℝ) / 3) ^ (u / 2) := by
          rw [← sum_range_reflect (fun u => ((2 : ℝ) / 3) ^ (u / 2))]
          refine sum_le_sum fun t ht => ?_
          rw [mem_range] at ht
          have := Llow2 m t ht
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [geo2 m]
    _ = 36 * m.centralBinom := by ring

theorem expected_le (m : ℕ) : OMA.S_mo_448683.expected m ≤ 36 := by
  unfold OMA.S_mo_448683.expected
  have e : ∀ A B : Finset ℕ, OMA.S_mo_448683.exceptional A B = exc A B := fun _ _ => rfl
  simp only [e]
  rw [card_powersetCard, card_range]
  have hc : ((2 * m).choose m : ℝ) = m.centralBinom := by rw [Nat.centralBinom_eq_two_mul_choose]
  rw [hc, div_le_iff₀ (by exact_mod_cast m.centralBinom_pos)]
  exact bound m

theorem expected_nonneg (m : ℕ) : 0 ≤ OMA.S_mo_448683.expected m := by
  unfold OMA.S_mo_448683.expected
  positivity

end OMA.W289b

theorem OMA.solution : type_of% @OMA.S_mo_448683.main := by
  refine Asymptotics.IsBigO.of_bound 36 (Filter.Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (OMA.W289b.expected_nonneg _)]
  simpa using OMA.W289b.expected_le (n + 1)
