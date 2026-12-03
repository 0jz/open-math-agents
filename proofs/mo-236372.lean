import OMAStatements.S_mo_236372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236372.main := by
  intro G _ _ a b k hk ha hb hgen
  have hA : Subgroup.closure ({Abelianization.of a, Abelianization.of b} : Set (Abelianization G)) = ⊤ := by
    have h := congrArg (Subgroup.map (Abelianization.of (G := G))) hgen
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 (QuotientGroup.mk_surjective)] at h
    rw [← h]
    congr 1
    simp [Set.image_pair]
  have ha' : (Abelianization.of a) ^ 2 = 1 := by
    rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  have hb' : (Abelianization.of b) ^ (2 ^ k) = 1 := by
    rw [← map_pow, ← hb, pow_orderOf_eq_one, map_one]
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk
    · omega
  have ha'' : (Abelianization.of a) ^ (2 ^ k) = 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ', pow_mul, ha', one_pow]
  have hrep : ∀ x : Abelianization G, ∃ m n : ℤ,
      (Abelianization.of a) ^ m * (Abelianization.of b) ^ n = x := by
    intro x
    have hx : x ∈ Subgroup.closure
        ({Abelianization.of a, Abelianization.of b} : Set (Abelianization G)) := by
      rw [hA]; trivial
    exact Subgroup.mem_closure_pair.1 hx
  have hexp : ∀ x : Abelianization G, x ^ (2 ^ k) = 1 := by
    intro x
    obtain ⟨m, n, rfl⟩ := hrep x
    rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm m, mul_comm n,
      zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ha'', hb']
    simp
  refine ⟨?_, hexp⟩
  have hp : IsPGroup 2 (Abelianization G) := fun x => ⟨k, hexp x⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hp
  have hsurj : Function.Surjective
      (fun p : Subgroup.zpowers (Abelianization.of a) × Subgroup.zpowers (Abelianization.of b) =>
        (p.1 : Abelianization G) * (p.2 : Abelianization G)) := by
    intro x
    obtain ⟨m, n, rfl⟩ := hrep x
    exact ⟨(⟨_, m, rfl⟩, ⟨_, n, rfl⟩), rfl⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers] at hle
  have h1 : orderOf (Abelianization.of a) ≤ 2 :=
    Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one ha')
  have h2 : orderOf (Abelianization.of b) ≤ 2 ^ k :=
    Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one hb')
  have h3 : 2 ^ n ≤ 2 ^ (k + 1) := by
    rw [← hn, pow_succ']
    exact hle.trans (Nat.mul_le_mul h1 h2)
  rw [hn]
  exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).1 h3)
