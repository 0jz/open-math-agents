import OMAStatements.S_mo_215361
import Mathlib

namespace OMA.P279

theorem disj_sum {d K : ℕ} (F : Fin K → Finset (Fin d))
    (hF : ∀ i j : Fin K, i < j → Disjoint (F i) (F j)) (x : ℝ)
    (h : ∀ i, x ≤ ((F i).card : ℝ)) : (K : ℝ) * x ≤ d := by
  have hc : (Finset.univ.biUnion F).card = ∑ i, (F i).card := by
    apply Finset.card_biUnion
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact hF i j h1
    · exact (hF j i h1).symm
  have hle : (Finset.univ.biUnion F).card ≤ d := by
    calc (Finset.univ.biUnion F).card ≤ (Finset.univ : Finset (Fin d)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = d := by simp
  rw [hc] at hle
  have : ((∑ i, (F i).card : ℕ) : ℝ) ≤ d := by exact_mod_cast hle
  push_cast at this
  calc (K : ℝ) * x = ∑ _i : Fin K, x := by simp
    _ ≤ ∑ i, ((F i).card : ℝ) := Finset.sum_le_sum (fun i _ => h i)
    _ ≤ d := this

end OMA.P279

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215361.main) := by
  rintro ⟨β, hβ0, _, C, L, h⟩
  obtain ⟨K, hK⟩ := exists_nat_gt ((C : ℝ) / β)
  have hKβ : (C : ℝ) < K * β := by rwa [div_lt_iff₀ hβ0] at hK
  set ℓ := max L (max K 1) with hℓ
  have hLℓ : L ≤ ℓ := le_max_left _ _
  have hKℓ : K ≤ ℓ := le_trans (le_max_left _ _) (le_max_right _ _)
  have h1ℓ : 1 ≤ ℓ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast h1ℓ
  obtain ⟨d, hd, S, _, hS⟩ := h ℓ hLℓ
  have hdC : (d : ℝ) ≤ C * ℓ := by exact_mod_cast hd
  have hbig : (C : ℝ) * ℓ < K * (β * ℓ) := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hKβ hℓpos
  choose A B c hA hB _ hAc hBc _ hAd hBd using hS
  let U : ℕ → Finset (Fin d) := fun n =>
    (Finset.univ.filter (fun j : Fin (ℓ ^ 2) => j.val < n)).biUnion S
  have memU : ∀ n x, x ∈ U n ↔ ∃ j : Fin (ℓ ^ 2), j.val < n ∧ x ∈ S j := by
    intro n x; simp [U]
  have Umono : ∀ a b, a ≤ b → U a ⊆ U b := by
    intro a b hab x hx
    rw [memU] at hx ⊢
    obtain ⟨j, hj, hx⟩ := hx
    exact ⟨j, lt_of_lt_of_le hj hab, hx⟩
  -- window lemma
  have window : ∀ a, a + K ≤ ℓ ^ 2 → β * ℓ ≤ ((U (a + K) \ U a).card : ℝ) := by
    intro a ha
    by_contra hlt0
    have hlt := lt_of_not_ge hlt0
    have hc : ∀ t : Fin (ℓ ^ 2), a ≤ t.val → t.val < a + K → c t < a := by
      intro t hat hta
      by_contra hca0
      have hca := le_of_not_gt hca0
      have hsub : A t ⊆ U (a + K) \ U a := by
        intro x hx
        rw [Finset.mem_sdiff, memU, memU]
        refine ⟨⟨t, hta, hA t hx⟩, ?_⟩
        rintro ⟨j, hj, hxj⟩
        exact Finset.disjoint_left.mp (hAd t j (lt_of_lt_of_le hj hca)) hxj hx
      have := Finset.card_le_card hsub
      have : ((A t).card : ℝ) ≤ ((U (a + K) \ U a).card : ℝ) := by exact_mod_cast this
      linarith [hAc t]
    let tt : Fin K → Fin (ℓ ^ 2) := fun i => ⟨a + i.val, by omega⟩
    have hdis := OMA.P279.disj_sum (fun i => B (tt i)) (by
      intro i j hij
      have hcj := hc (tt j) (by simp [tt]) (by simp [tt])
      have hd' := hBd (tt j) (tt i) (le_trans hcj.le (Nat.le_add_right a i.val))
        (by simp only [tt, Fin.mk_lt_mk]; exact Nat.add_lt_add_left hij a)
      exact Disjoint.mono_left (hB (tt i)) hd') (β * ℓ) (fun i => hBc (tt i))
    linarith
  have hdis := OMA.P279.disj_sum (fun i : Fin K => U ((i.val + 1) * K) \ U (i.val * K)) (by
      intro i j hij
      apply Finset.disjoint_left.mpr
      intro x hx1 hx2
      rw [Finset.mem_sdiff] at hx1 hx2
      apply hx2.2
      apply Umono ((i.val + 1) * K) (j.val * K) _ hx1.1
      exact Nat.mul_le_mul_right K hij) (β * ℓ) (by
      intro i
      have hiK : i.val + 1 ≤ K := i.isLt
      have := window (i.val * K) (by
        have : (i.val + 1) * K ≤ ℓ ^ 2 := by
          calc (i.val + 1) * K ≤ K * K := Nat.mul_le_mul_right K hiK
            _ ≤ ℓ * ℓ := Nat.mul_le_mul hKℓ hKℓ
            _ = ℓ ^ 2 := (sq ℓ).symm
        nlinarith)
      have e : i.val * K + K = (i.val + 1) * K := by ring
      rw [e] at this
      exact this)
  linarith

