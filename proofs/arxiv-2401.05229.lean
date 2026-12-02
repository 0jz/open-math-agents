import OMAStatements.S_arxiv_2401_05229
import Mathlib

namespace OMA.S_arxiv_2401_05229

private lemma derivedSeries_le_lowerCentralSeries (G : Type) [Group G] :
    ∀ j : ℕ, derivedSeries G j ≤ (⊤ : Subgroup G).lowerCentralSeries j := by
  intro j
  induction j with
  | zero =>
    simp [derivedSeries, Subgroup.lowerCentralSeries]
  | succ j ih =>
    rw [derivedSeries_succ, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mono ih le_top

private lemma map_lowerCentralSeries {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) :
    ∀ j : ℕ, ((⊤ : Subgroup G).lowerCentralSeries j).map f = (⊤ : Subgroup H).lowerCentralSeries j := by
  intro j
  induction j with
  | zero =>
    simp [Subgroup.lowerCentralSeries, Subgroup.map_top_of_surjective f hf]
  | succ j ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.map_commutator, ih, Subgroup.map_top_of_surjective f hf]

private theorem w_main : ∀ (π : Type) [Group π] (O : Subgroup π) [O.Normal],
    (∃ j : ℕ, (⊤ : Subgroup (OAb π O)).lowerCentralSeries j = ⊥) →
    orbitDepth π O ≤ nilClass (OAb π O) + 1 ∧ derivedLength (OAb π O) ≤ nilClass (OAb π O) := by
  intro π _ O _ ⟨j₀, hj₀⟩
  let K : Subgroup π := O ⊓ (⊤ : Subgroup π).lowerCentralSeries 1
  let G := OAb π O
  have hS_ne : {j : ℕ | 1 ≤ j ∧ (⊤ : Subgroup G).lowerCentralSeries j = ⊥}.Nonempty := by
    cases j₀ with
    | zero =>
      refine ⟨1, le_rfl, ?_⟩
      have h1 : (⊤ : Subgroup G).lowerCentralSeries 1 = ⁅(⊤ : Subgroup G).lowerCentralSeries 0, ⊤⁆ :=
        Subgroup.lowerCentralSeries_succ ⊤ 0
      rw [h1, hj₀]
      simp
    | succ m =>
      exact ⟨m + 1, Nat.succ_pos m, hj₀⟩
  have hmem : nilClass G ∈ {j : ℕ | 1 ≤ j ∧ (⊤ : Subgroup G).lowerCentralSeries j = ⊥} :=
    Nat.sInf_mem hS_ne
  obtain ⟨hn_pos, hn_bot⟩ := hmem
  constructor
  · apply Nat.sInf_le
    refine ⟨by omega, ?_⟩
    let q : π →* G := QuotientGroup.mk' K
    have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective K
    have hmap : ((⊤ : Subgroup π).lowerCentralSeries (nilClass G)).map q = ⊥ := by
      rw [map_lowerCentralSeries q hq_surj, hn_bot]
    have hle_ker : (⊤ : Subgroup π).lowerCentralSeries (nilClass G) ≤ q.ker := by
      intro x hx
      rw [MonoidHom.mem_ker]
      have hqx : q x ∈ ((⊤ : Subgroup π).lowerCentralSeries (nilClass G)).map q := ⟨x, hx, rfl⟩
      rw [hmap, Subgroup.mem_bot] at hqx
      exact hqx
    have hker : q.ker = K := QuotientGroup.ker_mk' K
    have hle_O : (⊤ : Subgroup π).lowerCentralSeries (nilClass G) ≤ O := by
      rw [hker] at hle_ker
      exact hle_ker.trans inf_le_left
    have hsucc_le : (⊤ : Subgroup π).lowerCentralSeries (nilClass G + 1) ≤ ⁅O, ⊤⁆ := by
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mono hle_O le_rfl
    exact inf_le_right.trans hsucc_le
  · apply Nat.sInf_le
    refine ⟨hn_pos, ?_⟩
    apply le_antisymm _ bot_le
    exact (derivedSeries_le_lowerCentralSeries G (nilClass G)).trans hn_bot.le

end OMA.S_arxiv_2401_05229

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_05229.main := OMA.S_arxiv_2401_05229.w_main
