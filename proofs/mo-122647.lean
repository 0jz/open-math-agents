import OMAStatements.S_mo_122647
import Mathlib

namespace OMA.W261c

open OMA.S_mo_122647 Filter Topology

/-- the fifteen 2-subsets of `Fin 6` -/
def pr : Fin 15 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

def fam (i : Fin 15) : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | x (pr i).1 = 0 ∧ x (pr i).2 = 0 ∧ ∑ j, x j = 1}

theorem fam_convex (i : Fin 15) : Convex ℝ (fam i) := by
  intro x hx y hy s t _ _ hst
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · simp [hx1, hy1]
  · simp [hx2, hy2]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx3, hy3]
    linarith

theorem single_mem (c : Fin 6) (i : Fin 15) (h1 : c ≠ (pr i).1) (h2 : c ≠ (pr i).2) :
    (EuclideanSpace.single c (1 : ℝ)) ∈ fam i := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Ne.symm h1]
  · simp [Ne.symm h2]
  · simp

theorem comb1 : ∀ i j : Fin 15, j ≠ i →
    ((pr i).1 ≠ (pr j).1 ∧ (pr i).1 ≠ (pr j).2) ∨ ((pr i).2 ≠ (pr j).1 ∧ (pr i).2 ≠ (pr j).2) := by
  decide

theorem comb2 : ∀ a b : Fin 6, ∃ i : Fin 15,
    (a = (pr i).1 ∨ a = (pr i).2) ∧ (b = (pr i).1 ∨ b = (pr i).2) := by
  decide

theorem pierce_of_ne (s : Finset (Fin 15)) (i : Fin 15) (hi : i ∉ s) : Pierceable 2 fam s := by
  classical
  refine ⟨{EuclideanSpace.single (pr i).1 (1 : ℝ), EuclideanSpace.single (pr i).2 (1 : ℝ)},
    Finset.card_le_two, ?_⟩
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  rcases comb1 i j hji with h | h
  · exact ⟨_, by simp, single_mem _ _ h.1 h.2⟩
  · exact ⟨_, by simp, single_mem _ _ h.1 h.2⟩

theorem exists_coord (x : EuclideanSpace ℝ (Fin 6)) :
    ∃ c : Fin 6, ∀ i : Fin 15, x ∈ fam i → c ≠ (pr i).1 ∧ c ≠ (pr i).2 := by
  by_cases h : ∃ c, x c ≠ 0
  · obtain ⟨c, hc⟩ := h
    refine ⟨c, fun i hi => ⟨?_, ?_⟩⟩
    · rintro rfl; exact hc hi.1
    · rintro rfl; exact hc hi.2.1
  · push Not at h
    refine ⟨0, fun i hi => ?_⟩
    exfalso
    have := hi.2.2
    simp [h] at this

theorem not_pierce : ¬ Pierceable 2 fam (Finset.univ : Finset (Fin 15)) := by
  classical
  rintro ⟨P, hP, hpierce⟩
  have key : ∃ a b : Fin 6, ∀ i : Fin 15,
      (a ≠ (pr i).1 ∧ a ≠ (pr i).2) ∨ (b ≠ (pr i).1 ∧ b ≠ (pr i).2) := by
    choose cc hcc using exists_coord
    rcases Nat.lt_or_ge P.card 2 with hlt | hge
    · rcases Nat.lt_or_ge P.card 1 with h0 | h1
      · have : P = ∅ := Finset.card_eq_zero.mp (by omega)
        subst this
        obtain ⟨p, hp, _⟩ := hpierce 0 (Finset.mem_univ _)
        simp at hp
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp (by omega : P.card = 1)
        refine ⟨cc p, cc p, fun i => ?_⟩
        obtain ⟨q, hq, hqi⟩ := hpierce i (Finset.mem_univ _)
        rw [Finset.mem_singleton] at hq
        subst hq
        exact Or.inl (hcc q i hqi)
    · obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp (by omega : P.card = 2)
      refine ⟨cc p, cc q, fun i => ?_⟩
      obtain ⟨u, hu, hui⟩ := hpierce i (Finset.mem_univ _)
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Or.inl (hcc _ i hui)
      · exact Or.inr (hcc _ i hui)
  obtain ⟨a, b, hab⟩ := key
  obtain ⟨i, h1, h2⟩ := comb2 a b
  rcases hab i with h | h
  · rcases h1 with h1 | h1
    · exact h.1 h1
    · exact h.2 h1
  · rcases h2 with h2 | h2
    · exact h.1 h2
    · exact h.2 h2

theorem bound (β : ℝ → ℕ → ℕ → ℝ)
    (h : ∀ k d : ℕ, 2 ≤ k → 1 ≤ d →
      Tendsto (fun α => β α k d) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        (0 < β α k d ∧ β α k d ≤ 1) ∧
        ∀ n : ℕ, k * (d + 1) ≤ n →
          ∀ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), (∀ i, Convex ℝ (C i)) →
            α * (n.choose (k * (d + 1)) : ℝ) ≤ (goodSubfamilies k (k * (d + 1)) C).card →
            ∃ s : Finset (Fin n), β α k d * (n : ℝ) ≤ s.card ∧ Pierceable k C s) :
    False := by
  classical
  obtain ⟨hlim, hall⟩ := h 2 6 le_rfl (by norm_num)
  have hb : ∀ α : ℝ, 0 < α → α ≤ 1 → β α 2 6 ≤ 14 / 15 := by
    intro α h0 h1
    have hgood : goodSubfamilies 2 (2 * (6 + 1)) fam =
        (Finset.univ : Finset (Fin 15)).powersetCard 14 := by
      unfold goodSubfamilies
      apply Finset.filter_true_of_mem
      intro s hs
      rw [Finset.mem_powersetCard] at hs
      have : ∃ i, i ∉ s := by
        by_contra hcon
        push Not at hcon
        have : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hcon
        rw [this] at hs
        simp at hs
      obtain ⟨i, hi⟩ := this
      exact pierce_of_ne s i hi
    obtain ⟨s, hs, hp⟩ := (hall α h0 h1).2 15 (by norm_num) fam fam_convex (by
      rw [hgood, Finset.card_powersetCard]
      simp only [Finset.card_univ, Fintype.card_fin]
      have e1 : Nat.choose 15 (2 * (6 + 1)) = 15 := by decide
      have e2 : Nat.choose 15 14 = 15 := by decide
      rw [e1]
      push_cast
      nlinarith)
    have hne : s ≠ Finset.univ := by
      rintro rfl; exact not_pierce hp
    have hcard : s.card < 15 := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
      simpa using this
    have hc : (s.card : ℝ) ≤ 14 := by exact_mod_cast Nat.lt_succ_iff.mp hcard
    push_cast at hs
    linarith
  have hev : ∀ᶠ α in 𝓝[<] (1 : ℝ), β α 2 6 ≤ 14 / 15 := by
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with α hα
    exact hb α hα.1 hα.2.le
  have := le_of_tendsto hlim hev
  norm_num at this

end OMA.W261c

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_122647.main) := by
  rintro ⟨β, h⟩
  exact OMA.W261c.bound β h
