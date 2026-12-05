import OMAStatements.S_mo_240470
import Mathlib

-- Orbit-stabilizer in Nat.card form.
lemma OMA.orbstab {G X : Type*} [Group G] [MulAction G X] (b : X) :
    Nat.card (MulAction.orbit G b) * Nat.card (MulAction.stabilizer G b) = Nat.card G := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G b)

-- A finite abelian group acting faithfully on X and fixing T pointwise has order at most
-- 2 ^ (|X| - |T|): split off one nontrivial orbit at a time (its stabilizer fixes the whole orbit).
lemma OMA.abel_bound (X : Type) [Fintype X] [DecidableEq X] :
    ∀ (k : ℕ) (G : Type) [Group G] [Finite G] [MulAction G X],
      (∀ g h : G, g * h = h * g) → (∀ g : G, (∀ x : X, g • x = x) → g = 1) →
      ∀ T : Finset X, (∀ (g : G), ∀ t ∈ T, g • t = t) → Fintype.card X - T.card < k →
      Nat.card G ≤ 2 ^ (Fintype.card X - T.card) := by
  intro k
  induction k with
  | zero =>
    intro G _ _ _ _ _ T _ hk
    omega
  | succ k ih =>
    intro G _ _ _ hcomm hfaith T hT hk
    by_cases htriv : ∀ g : G, g = 1
    · have hsub : Subsingleton G := ⟨fun a b => (htriv a).trans (htriv b).symm⟩
      rw [Nat.card_unique]
      exact Nat.one_le_two_pow
    · push Not at htriv
      obtain ⟨g, hg⟩ := htriv
      have hx : ∃ x : X, g • x ≠ x := by
        by_contra hcon
        push Not at hcon
        exact hg (hfaith g hcon)
      obtain ⟨x, hx⟩ := hx
      classical
      let O : Finset X := (MulAction.orbit G x).toFinset
      have hOcard : Nat.card (MulAction.orbit G x) = O.card := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]
      have hdisj : Disjoint T O := by
        rw [Finset.disjoint_left]
        intro y hyT hyO
        rw [Set.mem_toFinset] at hyO
        obtain ⟨c, rfl⟩ := hyO
        have h1 := hT c⁻¹ _ hyT
        rw [inv_smul_smul] at h1
        apply hx
        have h2 := hT g _ hyT
        rw [← h1] at h2
        exact h2
      have hxO : x ∈ O := by
        rw [Set.mem_toFinset]
        exact MulAction.mem_orbit_self x
      have hOpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨x, hxO⟩
      have hle : (T ∪ O).card ≤ Fintype.card X := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj] at hle
      have hstab := ih (MulAction.stabilizer G x) (fun a b => Subtype.ext (hcomm a b))
        (fun a ha => Subtype.ext (hfaith a ha)) (T ∪ O) ?_ ?_
      · rw [Finset.card_union_of_disjoint hdisj] at hstab
        rw [← OMA.orbstab (G := G) x, hOcard]
        calc O.card * Nat.card (MulAction.stabilizer G x)
            ≤ 2 ^ O.card * 2 ^ (Fintype.card X - (T.card + O.card)) :=
              Nat.mul_le_mul (Nat.lt_two_pow_self).le hstab
          _ = 2 ^ (Fintype.card X - T.card) := by
              rw [← pow_add]
              congr 1
              omega
      · intro a t ht
        rw [Finset.mem_union] at ht
        rcases ht with ht | ht
        · exact hT a t ht
        · rw [Set.mem_toFinset] at ht
          obtain ⟨c, rfl⟩ := ht
          show (a : G) • (c • x) = c • x
          rw [smul_smul, hcomm, ← smul_smul]
          congr 1
          exact a.2
      · rw [Finset.card_union_of_disjoint hdisj]
        omega

theorem OMA.solution : type_of% @OMA.S_mo_240470.main := by
  intro m n hmn G hG
  let a : Fin m ↪ Fin n := Fin.castLEEmb hmn.le
  let f : Fin m → Fin n := a
  have h1 := OMA.orbstab (G := G) f
  have h2 : Nat.card (MulAction.orbit G f) ≤ n ^ m := by
    calc Nat.card (MulAction.orbit G f) ≤ Nat.card (Fin m → Fin n) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = n ^ m := by simp
  have hst : ∀ (g : MulAction.stabilizer G f) (i : Fin m), g.1.1 (a i) = a i := by
    intro g i
    exact congrFun (MulAction.mem_stabilizer_iff.mp g.2) i
  have h3 : Nat.card (MulAction.stabilizer G f) ≤ 2 ^ (n - m) := by
    have h4 := OMA.abel_bound (Fin n) (n + 1) (MulAction.stabilizer G f)
      (fun g h => Subtype.ext (hG a g.1 h.1 (hst g) (hst h)))
      (fun g hg => Subtype.ext (Subtype.ext (Equiv.ext hg)))
      (Finset.univ.map a) ?_ ?_
    · simpa using h4
    · intro g t ht
      rw [Finset.mem_map] at ht
      obtain ⟨i, _, rfl⟩ := ht
      exact hst g i
    · simp
  rw [← h1]
  exact Nat.mul_le_mul h2 h3
