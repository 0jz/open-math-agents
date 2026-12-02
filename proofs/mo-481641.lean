import OMAStatements.S_mo_481641
import Mathlib

namespace OMA.S_mo_481641

private lemma sum_sq_bary_sub {k : ℕ} {F G : Finset (Fin (k + 1))}
    (hF : F.Nonempty) (hFG : F ⊆ G) :
    (∑ i : Fin (k + 1), (bary F i - bary G i) ^ 2) =
      1 / (F.card : ℝ) - 1 / (G.card : ℝ) := by
  have hG : G.Nonempty := hF.mono hFG
  have ha : (0 : ℝ) < F.card := Nat.cast_pos.2 hF.card_pos
  have hb : (0 : ℝ) < G.card := Nat.cast_pos.2 hG.card_pos
  have hsum_G :
      (∑ i : Fin (k + 1), (bary F i - bary G i) ^ 2) =
        ∑ i ∈ G, (bary F i - bary G i) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ G) (fun i _ hi => ?_)).symm
    have hiF : i ∉ F := fun h => hi (hFG h)
    simp [bary, hi, hiF]
  rw [hsum_G, ← Finset.sum_sdiff hFG]
  have h1 : (∑ i ∈ F, (bary F i - bary G i) ^ 2) =
      (F.card : ℝ) * (1 / (F.card : ℝ) - 1 / (G.card : ℝ)) ^ 2 := by
    have hconst : ∀ i ∈ F, (bary F i - bary G i) ^ 2 =
        (1 / (F.card : ℝ) - 1 / (G.card : ℝ)) ^ 2 := by
      intro i hi
      simp [bary, hi, hFG hi]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have h2 : (∑ i ∈ G \ F, (bary F i - bary G i) ^ 2) =
      ((G.card : ℝ) - (F.card : ℝ)) * (1 / (G.card : ℝ)) ^ 2 := by
    have hconst : ∀ i ∈ G \ F, (bary F i - bary G i) ^ 2 = (1 / (G.card : ℝ)) ^ 2 := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      simp [bary, hi.1, hi.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hFG, Nat.cast_sub (Finset.card_le_card hFG)]
  rw [h1, h2]
  field_simp [ha.ne', hb.ne']
  ring

private lemma edgeLen_eq_sqrt {k : ℕ} {F G : Finset (Fin (k + 1))}
    (hF : F.Nonempty) (hFG : F ⊆ G) :
    edgeLen F G = Real.sqrt (1 / (F.card : ℝ) - 1 / (G.card : ℝ)) := by
  rw [edgeLen, sum_sq_bary_sub hF hFG]

private theorem w_main : ∀ k : ℕ, 1 ≤ k →
    (∀ F G : Finset (Fin (k + 1)), F.Nonempty → F ⊂ G →
      1 / Real.sqrt ((k : ℝ) * (k + 1)) ≤ edgeLen F G ∧
        edgeLen F G ≤ Real.sqrt ((k : ℝ) / (k + 1))) ∧
    (∃ F G : Finset (Fin (k + 1)), F.Nonempty ∧ F ⊂ G ∧
      edgeLen F G = Real.sqrt ((k : ℝ) / (k + 1))) ∧
    (∃ F G : Finset (Fin (k + 1)), F.Nonempty ∧ F ⊂ G ∧
      edgeLen F G = 1 / Real.sqrt ((k : ℝ) * (k + 1))) := by
  intro k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro F G hF hFG
    rw [edgeLen_eq_sqrt hF hFG.subset]
    have ha_pos : 1 ≤ F.card := hF.card_pos
    have hab : F.card < G.card := Finset.card_lt_card hFG
    have hb_le : G.card ≤ k + 1 := by
      simpa using Finset.card_le_univ G
    have ha_le : F.card ≤ k := by omega
    have ha_r : (1 : ℝ) ≤ F.card := by exact_mod_cast ha_pos
    have ha_le_r : (F.card : ℝ) ≤ k := by exact_mod_cast ha_le
    have hb_le_r : (G.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hb_le
    have hab_r : (F.card : ℝ) + 1 ≤ G.card := by exact_mod_cast hab
    have ha_pos_r : (0 : ℝ) < F.card := by linarith
    have hb_pos_r : (0 : ℝ) < G.card := by linarith
    constructor
    · have hlow : 1 / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 / (F.card : ℝ) - 1 / (G.card : ℝ) := by
        rw [div_sub_div _ _ ha_pos_r.ne' hb_pos_r.ne', one_mul, mul_one,
          div_le_div_iff₀ (mul_pos hk_pos hk1_pos) (mul_pos ha_pos_r hb_pos_r)]
        have hmul : (F.card : ℝ) * (G.card : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) :=
          mul_le_mul ha_le_r hb_le_r hb_pos_r.le hk_pos.le
        nlinarith [mul_pos hk_pos hk1_pos]
      have hsq : Real.sqrt (1 / ((k : ℝ) * ((k : ℝ) + 1))) =
          1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [← hsq]
      exact Real.sqrt_le_sqrt hlow
    · have hhigh : 1 / (F.card : ℝ) - 1 / (G.card : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by
        have h1 : 1 / (F.card : ℝ) ≤ 1 := by rw [div_le_one ha_pos_r]; linarith
        have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / (G.card : ℝ) := by
          rw [div_le_div_iff₀ hk1_pos hb_pos_r]; linarith
        have h3 : (1 : ℝ) - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
          field_simp [hk1_pos.ne']
          ring
        linarith
      exact Real.sqrt_le_sqrt hhigh
  · refine ⟨{0}, Finset.univ, Finset.singleton_nonempty 0, ?_, ?_⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hcard := congrArg Finset.card heq
      simp at hcard
      omega
    · rw [edgeLen_eq_sqrt (Finset.singleton_nonempty 0) (Finset.subset_univ _)]
      simp only [Finset.card_singleton, Nat.cast_one, Finset.card_univ, Fintype.card_fin,
        Nat.cast_add]
      congr 1
      field_simp [hk1_pos.ne']
      ring
  · let F : Finset (Fin (k + 1)) := Finset.univ.erase 0
    have hcardF : F.card = k := by
      simp [F]
    have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
    have hFss : F ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hmem : (0 : Fin (k + 1)) ∈ F := by rw [heq]; exact Finset.mem_univ 0
      simp [F] at hmem
    refine ⟨F, Finset.univ, hFne, hFss, ?_⟩
    rw [edgeLen_eq_sqrt hFne hFss.subset, hcardF]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have heq : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp [hk_pos.ne', hk1_pos.ne']
      ring
    rw [heq, Real.sqrt_div zero_le_one, Real.sqrt_one]

end OMA.S_mo_481641

theorem OMA.solution : type_of% @OMA.S_mo_481641.main := OMA.S_mo_481641.w_main
