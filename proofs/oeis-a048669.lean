import OMAStatements.S_oeis_a048669

theorem OMA.solution : type_of% @OMA.S_oeis_a048669.main := by
  have hex : ∀ n : {n : ℕ // 1 ≤ n},
      ∃ l : ℕ, OMA.S_oeis_a048669.HasCoprimeInEveryInterval n.1 l := by
    intro ⟨n, hn⟩
    refine ⟨n, fun i => ?_⟩
    have hnZ : (0 : ℤ) < (n : ℤ) := by omega
    set r : ℤ := (1 - i) % (n : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hnZ.ne'
    have hrlt : r < (n : ℤ) := Int.emod_lt_of_pos _ hnZ
    refine ⟨r.toNat, by omega, ?_⟩
    have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hmod : (i + (r.toNat : ℤ)) % (n : ℤ) = 1 % (n : ℤ) := by
      rw [hr_cast]
      have hdiv := Int.emod_add_mul_ediv (1 - i) (n : ℤ)
      have h1 : i + r = 1 - (n : ℤ) * ((1 - i) / (n : ℤ)) := by linarith
      rw [h1, sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set d := Nat.gcd (Int.natAbs (i + (r.toNat : ℤ))) n
    have hd1 : d ∣ Int.natAbs (i + (r.toNat : ℤ)) := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ n := Nat.gcd_dvd_right _ _
    have hd1Z : (d : ℤ) ∣ i + (r.toNat : ℤ) := Int.natCast_dvd.mpr hd1
    have hd2Z : (d : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hd2
    have hd_one : (d : ℤ) ∣ 1 := by
      have hdiv := Int.emod_add_mul_ediv (1 - i) (n : ℤ)
      have h1 : (1 : ℤ) = (i + (r.toNat : ℤ)) + (n : ℤ) * ((1 - i) / (n : ℤ)) := by
        rw [hr_cast]; linarith
      rw [h1]
      exact dvd_add hd1Z (dvd_mul_of_dvd_left hd2Z _)
    exact hne (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd_one))
  classical
  refine ⟨fun n => Nat.find (hex n), fun n => ⟨Nat.find_spec (hex n), fun m hm => Nat.find_min (hex n) hm⟩, ?_⟩
  intro g hg
  funext n
  have h1 : Nat.find (hex n) ≤ g n := Nat.find_min' (hex n) (hg n).1
  have h2 : g n ≤ Nat.find (hex n) := by
    by_contra hlt
    push Not at hlt
    exact (hg n).2 (Nat.find (hex n)) hlt (Nat.find_spec (hex n))
  exact le_antisymm h2 h1
