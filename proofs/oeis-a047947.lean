import OMAStatements.S_oeis_a047947

namespace OMA.SolA047947

open OMA.S_oeis_a047947

lemma lower (n k : ℕ) (hk : n * (n + 1).factorial < k) : n + 1 ≤ widthMaximum k := by
  set P := (n + 1).factorial with hP
  have hPpos : 0 < P := Nat.factorial_pos _
  let S : Finset ℕ := (Finset.range (n + 1)).image (fun i => i * P)
  have hinj : Function.Injective (fun i => i * P) := fun a b h =>
    Nat.eq_of_mul_eq_mul_right hPpos h
  have hcard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  unfold widthMaximum
  refine le_trans (le_of_eq hcard.symm) (Finset.le_sup ?_)
  classical
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hi ⊢
    have : i * P ≤ n * P := Nat.mul_le_mul_right _ (by omega)
    omega
  · exact Finset.mem_image.2 ⟨0, by simp, by simp⟩
  · intro p hp
    by_cases hpn : p ≤ n + 1
    · refine ⟨1, hp.one_lt, ?_⟩
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      have hdvd : p ∣ P := Nat.dvd_factorial hp.pos hpn
      rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd i)]
      omega
    · push Not at hpn
      by_contra hcon
      push Not at hcon
      have hsub : Finset.range p ⊆ S.image (· % p) := by
        intro r hr
        obtain ⟨a, ha, har⟩ := hcon r (Finset.mem_range.1 hr)
        exact Finset.mem_image.2 ⟨a, ha, har⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_range] at h1
      have h2 := Finset.card_image_le (s := S) (f := (· % p))
      omega

lemma fin (n : ℕ) : (widthsWithMaximum n).Finite := by
  apply (Set.finite_Iic (n * (n + 1).factorial)).subset
  intro k hk
  obtain ⟨_, hkn⟩ := hk
  simp only [Set.mem_Iic]
  by_contra hlt
  push Not at hlt
  have := lower n k hlt
  omega

theorem main' : ∃! a : {n : ℕ // 0 < n} → ℕ,
    ∀ n, ∃ h : (widthsWithMaximum n.1).Finite, a n = h.toFinset.card := by
  refine ⟨fun n => (fin n.1).toFinset.card, fun n => ⟨fin n.1, rfl⟩, ?_⟩
  intro b hb
  funext n
  obtain ⟨h, hn⟩ := hb n
  exact hn

end OMA.SolA047947

theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := OMA.SolA047947.main'
