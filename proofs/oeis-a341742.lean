import OMAStatements.S_oeis_a341742

namespace OMA.S_oeis_a341742

lemma square_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rw [pow_two, Nat.mul_mod]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

lemma child_inverse {b : Bool} {m n : ℕ} (hm : 0 < m)
    (h : child b m = some n) :
    1 < n ∧ orbitMap n = m ∧ (b = true ↔ n % 2 = 0) := by
  cases b with
  | true =>
    change some (2 * m) = some n at h
    have hn := Option.some.inj h
    subst n
    have he : (2 * m) % 2 = 0 := by omega
    refine ⟨by omega, ?_, by simp [he]⟩
    rw [orbitMap, if_pos he]
    omega
  | false =>
    by_cases he : m % 2 = 0
    · by_cases hp : Nat.Prime (m + 1)
      · simp [child, he, hp] at h
      · simp only [child, if_pos he, if_neg hp] at h
        have hn := Option.some.inj h
        subst n
        have ho : (m + 1) % 2 ≠ 0 := by omega
        refine ⟨by omega, ?_, by simp [ho]⟩
        rw [orbitMap, if_neg ho, if_neg hp]
        omega
    · let p := Nat.sqrt (m + 2)
      simp only [child, if_neg he] at h
      change (if p ^ 2 = m + 2 ∧ Nat.Prime p then some p else none) = some n at h
      by_cases hp : p ^ 2 = m + 2 ∧ Nat.Prime p
      · rw [if_pos hp] at h
        have hn := Option.some.inj h
        subst n
        have hs := square_mod_two p
        have hsq := hp.1
        have ho : p % 2 ≠ 0 := by omega
        refine ⟨hp.2.one_lt, ?_, by simp [ho]⟩
        rw [orbitMap, if_neg ho, if_pos hp.2]
        omega
      · rw [if_neg hp] at h
        cases h

lemma parent_child {n : ℕ} (hn : 1 < n) :
    0 < orbitMap n ∧ ∃ b : Bool, child b (orbitMap n) = some n := by
  by_cases he : n % 2 = 0
  · rw [orbitMap, if_pos he]
    refine ⟨by omega, true, ?_⟩
    change some (2 * (n / 2)) = some n
    congr 1
    omega
  · by_cases hp : Nat.Prime n
    · rw [orbitMap, if_neg he, if_pos hp]
      have hs := square_mod_two n
      have hsq : 4 ≤ n ^ 2 := by
        simpa only [pow_two] using
          Nat.mul_le_mul (show 2 ≤ n by omega) (show 2 ≤ n by omega)
      have hsum : n ^ 2 - 2 + 2 = n ^ 2 := by omega
      have ho : (n ^ 2 - 2) % 2 ≠ 0 := by omega
      refine ⟨by omega, false, ?_⟩
      simp [child, ho, hsum, Nat.sqrt_eq', hp]
    · rw [orbitMap, if_neg he, if_neg hp]
      have he' : (n - 1) % 2 = 0 := by omega
      have hsum : n - 1 + 1 = n := by omega
      exact ⟨by omega, false, by simp [child, he', hsum, hp]⟩

lemma pathEnd_snoc (p : List Bool) (b : Bool) :
    pathEnd (p ++ [b]) = (pathEnd p).bind (child b) := by
  simp only [pathEnd, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma pathEnd_snoc_inv {p : List Bool} {b : Bool} {n : ℕ}
    (h : pathEnd (p ++ [b]) = some n) :
    ∃ m, pathEnd p = some m ∧ child b m = some n := by
  rw [pathEnd_snoc] at h
  cases hm : pathEnd p with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    exact ⟨m, rfl, h⟩

lemma pathEnd_pos {p : List Bool} {n : ℕ} (h : pathEnd p = some n) : 0 < n := by
  induction p using List.reverseRecOn generalizing n with
  | nil =>
    change some 1 = some n at h
    have hn := Option.some.inj h
    omega
  | append_singleton p b ih =>
    obtain ⟨m, hm, hb⟩ := pathEnd_snoc_inv h
    exact lt_trans Nat.zero_lt_one (child_inverse (ih hm) hb).1

lemma pathEnd_prev {p : List Bool} {b : Bool} {n : ℕ}
    (h : pathEnd (p ++ [b]) = some n) :
    1 < n ∧ pathEnd p = some (orbitMap n) ∧ (b = true ↔ n % 2 = 0) := by
  obtain ⟨m, hm, hb⟩ := pathEnd_snoc_inv h
  obtain ⟨hn, he, hd⟩ := child_inverse (pathEnd_pos hm) hb
  exact ⟨hn, he.symm ▸ hm, hd⟩

lemma path_unique {p q : List Bool} {n : ℕ}
    (hp : pathEnd p = some n) (hq : pathEnd q = some n) : p = q := by
  induction p using List.reverseRecOn generalizing q n with
  | nil =>
    change some 1 = some n at hp
    have hn := Option.some.inj hp
    subst n
    induction q using List.reverseRecOn with
    | nil => rfl
    | append_singleton q c ih =>
      have h := (pathEnd_prev hq).1
      omega
  | append_singleton p b ih =>
    obtain ⟨hn, hp', hb⟩ := pathEnd_prev hp
    induction q using List.reverseRecOn with
    | nil =>
      change some 1 = some n at hq
      have h := Option.some.inj hq
      omega
    | append_singleton q c _ =>
      obtain ⟨_, hq', hc⟩ := pathEnd_prev hq
      have hbc : b = c := by
        have he : (b = true) ↔ (c = true) := hb.trans hc.symm
        cases b <;> cases c <;> simp_all
      rw [ih hp' hq', hbc]

lemma path_exists (k n : ℕ) (hn : 0 < n)
    (h : Nat.iterate orbitMap k n = 1) : ∃ p : List Bool, pathEnd p = some n := by
  induction k generalizing n with
  | zero =>
    change n = 1 at h
    subst n
    exact ⟨[], rfl⟩
  | succ k ih =>
    by_cases h1 : n = 1
    · subst n
      exact ⟨[], rfl⟩
    · change Nat.iterate orbitMap k (orbitMap n) = 1 at h
      obtain ⟨hm, b, hb⟩ := parent_child (show 1 < n by omega)
      obtain ⟨p, hp⟩ := ih (orbitMap n) hm h
      refine ⟨p ++ [b], ?_⟩
      rw [pathEnd_snoc, hp]
      exact hb

end OMA.S_oeis_a341742

open OMA.S_oeis_a341742

theorem OMA.solution : type_of% @OMA.S_oeis_a341742.main := by
  intro _ h n hn
  obtain ⟨k, hk⟩ := h n hn
  obtain ⟨p, hp⟩ := path_exists k n hn hk
  exact ⟨p, hp, fun q hq => path_unique hq hp⟩
