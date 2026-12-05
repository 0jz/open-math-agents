import OMAStatements.S_oeis_a293858

namespace OMA.S_oeis_a293858

lemma stop_spec {n : ℕ}
    (hex : ∃ p, p ≤ n / 2 ∧ Nat.Prime p ∧ Nat.Prime (n - p)) :
    stoppingPrime n ≤ n / 2 ∧ Nat.Prime (stoppingPrime n) ∧
      Nat.Prime (n - stoppingPrime n) ∧
      ∀ p, p ≤ n / 2 → Nat.Prime p → Nat.Prime (n - p) → p ≤ stoppingPrime n := by
  let s := (Nat.primesBelow (n / 2 + 1)).filter (fun p => Nat.Prime (n - p))
  have hs (p : ℕ) : p ∈ s ↔ p ≤ n / 2 ∧ Nat.Prime p ∧ Nat.Prime (n - p) := by
    simp [s, Finset.mem_filter, Nat.mem_primesBelow, and_assoc]
  have hne : s.Nonempty := by
    obtain ⟨p, hp⟩ := hex
    exact ⟨p, (hs p).2 hp⟩
  have hmem : stoppingPrime n ∈ s := by
    simpa only [stoppingPrime, s, Set.image_id, Finset.mem_coe] using
      (Finset.sup_mem_of_nonempty (f := id) hne)
  obtain ⟨hle, hp, hc⟩ := (hs _).1 hmem
  refine ⟨hle, hp, hc, fun p hle' hp' hc' => ?_⟩
  exact Finset.le_sup (f := id) ((hs p).2 ⟨hle', hp', hc'⟩)

def skippedPrimes (n q : ℕ) : Finset ℕ :=
  Nat.primesBelow (n / 2) \ Nat.primesLE q

lemma mem_skippedPrimes {n q p : ℕ} :
    p ∈ skippedPrimes n q ↔ q < p ∧ p < n / 2 ∧ Nat.Prime p := by
  simp only [skippedPrimes, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hlt, hp⟩, h⟩
    exact ⟨lt_of_not_ge (fun hle => h ⟨hle, hp⟩), hlt, hp⟩
  · rintro ⟨hgt, hlt, hp⟩
    exact ⟨⟨hlt, hp⟩, fun h => (not_le_of_gt hgt) h.1⟩

lemma descent_iff_card {n L : ℕ} (hmid : n - n / 2 = n / 2)
    (hq : stoppingPrime n ≤ n / 2) (hp : Nat.Prime (stoppingPrime n))
    (hc : Nat.Prime (n - stoppingPrime n))
    (hmax : ∀ p, p ≤ n / 2 → Nat.Prime p → Nat.Prime (n - p) → p ≤ stoppingPrime n) :
    HasDescent n L ↔ L = (skippedPrimes n (stoppingPrime n)).card := by
  constructor
  · rintro ⟨q, P, hle, hprime, hcomp, hanti, hlist, hall⟩
    have hq' : q = stoppingPrime n := by
      apply le_antisymm (hmax q hle hprime hcomp)
      apply le_of_not_gt
      intro hlt
      obtain ⟨i, hi⟩ := hall _ hlt hq hp
      exact (hlist i).2.2.2 (hi ▸ hc)
    subst q
    have himg : Finset.univ.image P = skippedPrimes n (stoppingPrime n) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_skippedPrimes]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(hlist i).1, (hlist i).2.1, (hlist i).2.2.1⟩
      · rintro ⟨hgt, hlt, hp'⟩
        exact hall p hgt hlt.le hp'
    rw [← himg, Finset.card_image_of_injective _ hanti.injective, Finset.card_univ, Fintype.card_fin]
  · intro hL
    let e := (skippedPrimes n (stoppingPrime n)).orderIsoOfFin hL.symm
    let P (i : Fin L) : ℕ := (e i.rev).1
    refine ⟨stoppingPrime n, P, hq, hp, hc, ?_, ?_, ?_⟩
    · intro i j hij
      exact e.strictMono (Fin.rev_lt_rev.mpr hij)
    · intro i
      obtain ⟨hgt, hlt, hp'⟩ := mem_skippedPrimes.mp (e i.rev).2
      exact ⟨hgt, hlt, hp', fun hc' => (not_le_of_gt hgt) (hmax _ hlt.le hp' hc')⟩
    · intro p hgt hle hp'
      have hlt : p < n / 2 := by
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact hlt
        · exact False.elim ((not_le_of_gt hgt) (hmax _ le_rfl hp' (hmid.symm ▸ hp')))
      let x : skippedPrimes n (stoppingPrime n) := ⟨p, mem_skippedPrimes.mpr ⟨hgt, hlt, hp'⟩⟩
      refine ⟨(e.symm x).rev, ?_⟩
      simp [P, x]

lemma skipped_card {n : ℕ} (hmid : n - n / 2 = n / 2)
    (hq : stoppingPrime n ≤ n / 2) (hp : Nat.Prime (stoppingPrime n))
    (hc : Nat.Prime (n - stoppingPrime n))
    (hmax : ∀ p, p ≤ n / 2 → Nat.Prime p → Nat.Prime (n - p) → p ≤ stoppingPrime n) :
    (skippedPrimes n (stoppingPrime n)).card = skipCount n := by
  unfold skipCount
  by_cases hm : Nat.Prime (n / 2)
  · rw [if_pos hm, Finset.card_eq_zero]
    have hle := hmax (n / 2) le_rfl hm (hmid.symm ▸ hm)
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨hgt, hlt, _⟩ := mem_skippedPrimes.mp h
    omega
  · rw [if_neg hm]
    have hlt : stoppingPrime n < n / 2 :=
      lt_of_le_of_ne hq (fun h => hm (h ▸ hp))
    have hq2 : stoppingPrime n ≠ 2 := by
      intro h
      rw [h] at hc
      rcases hc.eq_two_or_odd with h2 | hodd
      · exact hm ((show 2 = n / 2 by omega) ▸ Nat.prime_two)
      · omega
    have hodd := hp.eq_two_or_odd.resolve_left hq2
    have hnext : ¬ Nat.Prime (stoppingPrime n + 1) := by
      intro h
      have hlo := hp.two_le
      rcases h.eq_two_or_odd with h | h <;> omega
    have hsub : Nat.primesLE (stoppingPrime n) ⊆ Nat.primesBelow (n / 2) := by
      intro p h
      obtain ⟨hle, hp'⟩ := Nat.mem_primesLE.mp h
      exact Nat.mem_primesBelow.mpr ⟨hle.trans_lt hlt, hp'⟩
    have hsame : Nat.primesLE (stoppingPrime n + 1) = Nat.primesLE (stoppingPrime n) := by
      rw [Nat.primesLE_succ, if_neg hnext]
    rw [skippedPrimes, Finset.card_sdiff_of_subset hsub, Nat.primesBelow_eq_primesLE_sub_one]
    simp only [← Nat.primesLE_card_eq_primeCounting, hsame]

end OMA.S_oeis_a293858

open OMA.S_oeis_a293858

theorem OMA.solution : type_of% @OMA.S_oeis_a293858.main := by
  intro goldbach
  have hd (n : ℕ) (he : Even n) (hn : 2 < n) (L : ℕ) :
      HasDescent n L ↔ L = skipCount n := by
    have hmid : n - n / 2 = n / 2 := by
      obtain ⟨k, hk⟩ := he
      omega
    have hex : ∃ p, p ≤ n / 2 ∧ Nat.Prime p ∧ Nat.Prime (n - p) := by
      obtain ⟨a, b, ha, hb, hab⟩ := goldbach n he hn
      rcases le_total a b with h | h
      · exact ⟨a, by omega, ha, (show b = n - a by omega) ▸ hb⟩
      · exact ⟨b, by omega, hb, (show a = n - b by omega) ▸ ha⟩
    obtain ⟨hq, hp, hc, hmax⟩ := stop_spec hex
    rw [descent_iff_card hmid hq hp hc hmax, skipped_card hmid hq hp hc hmax]
  refine ⟨hd, ?_⟩
  intro n
  constructor
  · rintro ⟨he, hn, hpos, hrec⟩
    refine ⟨he, hn, skipCount n, (hd n he hn _).2 rfl, hpos, ?_⟩
    intro k hk hk2 hkn K hK
    rw [(hd k hk hk2 K).1 hK]
    exact hrec k hk hk2 hkn
  · rintro ⟨he, hn, L, hL, hpos, hrec⟩
    obtain rfl := (hd n he hn L).1 hL
    refine ⟨he, hn, hpos, fun k hk hk2 hkn => ?_⟩
    exact hrec k hk hk2 hkn _ ((hd k hk hk2 _).2 rfl)
