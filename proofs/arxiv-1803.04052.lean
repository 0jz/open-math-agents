import OMAStatements.S_arxiv_1803_04052
import Mathlib

namespace OMA.S_arxiv_1803_04052

private lemma card_strictMono (n k : ℕ) :
    (Finset.univ.filter (fun p : Fin k → Fin n => StrictMono p)).card = n.choose k := by
  have h1 : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card =
      (Finset.univ.filter (fun p : Fin k → Fin n => StrictMono p)).card := by
    refine Finset.card_bij
      (fun s hs => ((s.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2 : Fin k ↪o Fin n) : Fin k → Fin n))
      ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (s.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2).strictMono
    · intro s1 hs1 s2 hs2 heq
      have himg1 : Finset.univ.image (s1.orderEmbOfFin (Finset.mem_powersetCard.mp hs1).2) = s1 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hr := Finset.range_orderEmbOfFin s1 (Finset.mem_powersetCard.mp hs1).2
        exact ⟨fun ⟨i, hi⟩ => hi ▸ Finset.orderEmbOfFin_mem s1 _ i,
          fun hx => Set.mem_range.mp (hr.symm ▸ hx)⟩
      have himg2 : Finset.univ.image (s2.orderEmbOfFin (Finset.mem_powersetCard.mp hs2).2) = s2 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hr := Finset.range_orderEmbOfFin s2 (Finset.mem_powersetCard.mp hs2).2
        exact ⟨fun ⟨i, hi⟩ => hi ▸ Finset.orderEmbOfFin_mem s2 _ i,
          fun hx => Set.mem_range.mp (hr.symm ▸ hx)⟩
      rw [← himg1, ← himg2]
      exact congrArg (Finset.image · Finset.univ) heq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let s : Finset (Fin n) := Finset.univ.image p
      have hscard : s.card = k := by
        rw [Finset.card_image_of_injective _ hp.injective, Finset.card_fin]
      refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hscard⟩, ?_⟩
      have hrange : Set.range (s.orderEmbOfFin hscard) = Set.range p := by
        rw [Finset.range_orderEmbOfFin]
        ext x
        simp [s]
      exact StrictMono.range_inj (s.orderEmbOfFin hscard).strictMono hp |>.mp hrange
  rw [← h1, Finset.card_powersetCard, Finset.card_fin]

private lemma card_Y_eq {a n k : ℕ} (p1 p2 : Fin k → Fin n) (hp2 : Function.Injective p2)
    (X : Fin n → Fin a) :
    (Finset.univ.filter (fun Y : Fin n → Fin a => ∀ l, X (p1 l) = Y (p2 l))).card =
      a ^ (n - k) := by
  classical
  let R : Finset (Fin n) := Finset.univ.image p2
  have hRcard : R.card = k := by
    rw [Finset.card_image_of_injective _ hp2, Finset.card_fin]
  have hcomp_card : Fintype.card {j : Fin n // j ∉ R} = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hRcard, Fintype.card_fin]
  have hequiv : {Y : Fin n → Fin a // ∀ l, X (p1 l) = Y (p2 l)} ≃ ({j : Fin n // j ∉ R} → Fin a) :=
    { toFun := fun Y j => Y.1 j.1
      invFun := fun g =>
        ⟨fun j =>
          if h : j ∈ R then
            X (p1 (Classical.choose (Finset.mem_image.mp h)))
          else
            g ⟨j, h⟩,
         fun l => by
           dsimp only
           have hl : p2 l ∈ R := Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
           rw [dif_pos hl]
           have hch := (Classical.choose_spec (Finset.mem_image.mp hl)).2
           rw [hp2 hch]⟩
      left_inv := fun Y => by
        ext j
        dsimp only
        by_cases h : j ∈ R
        · rw [dif_pos h]
          have hch := (Classical.choose_spec (Finset.mem_image.mp h)).2
          have hY := Y.2 (Classical.choose (Finset.mem_image.mp h))
          rw [hch] at hY
          exact congrArg Fin.val hY
        · rw [dif_neg h]
      right_inv := fun g => by
        ext j
        dsimp only
        rw [dif_neg j.2] }
  have hcard1 : (Finset.univ.filter (fun Y : Fin n → Fin a => ∀ l, X (p1 l) = Y (p2 l))).card =
      Fintype.card {Y : Fin n → Fin a // ∀ l, X (p1 l) = Y (p2 l)} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr hequiv, Fintype.card_fun, Fintype.card_fin, hcomp_card]

private lemma part1 : ∀ a n k : ℕ, 1 ≤ a → 1 ≤ k → k ≤ n →
    ∑ X : Fin n → Fin a, ∑ Y : Fin n → Fin a, steeleT k X Y =
      n.choose k ^ 2 * a ^ (2 * n - k) := by
  intro a n k _ _ hkn
  classical
  simp only [steeleT, Finset.card_filter]
  calc ∑ X : Fin n → Fin a, ∑ Y : Fin n → Fin a,
        ∑ p : (Fin k → Fin n) × (Fin k → Fin n),
          (if StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ l, X (p.1 l) = Y (p.2 l) then (1 : ℕ) else 0)
      = ∑ X : Fin n → Fin a,
          ∑ p : (Fin k → Fin n) × (Fin k → Fin n),
            ∑ Y : Fin n → Fin a,
              (if StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ l, X (p.1 l) = Y (p.2 l) then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun X _ => Finset.sum_comm
    _ = ∑ p : (Fin k → Fin n) × (Fin k → Fin n),
          ∑ X : Fin n → Fin a,
            ∑ Y : Fin n → Fin a,
              (if StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ l, X (p.1 l) = Y (p.2 l) then (1 : ℕ) else 0) :=
        Finset.sum_comm
    _ = ∑ p : (Fin k → Fin n) × (Fin k → Fin n),
          if StrictMono p.1 ∧ StrictMono p.2 then a ^ (2 * n - k) else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · have hX : ∀ X : Fin n → Fin a,
              (∑ Y : Fin n → Fin a,
                (if StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ l, X (p.1 l) = Y (p.2 l) then (1 : ℕ) else 0)) =
                a ^ (n - k) := by
            intro X
            simp only [hp.1, hp.2, true_and, ← Finset.card_filter]
            exact card_Y_eq p.1 p.2 hp.2.injective X
          simp_rw [hX, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            smul_eq_mul, ← pow_add]
          congr 1
          omega
        · have hzero : ∀ X Y : Fin n → Fin a,
              (if StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ l, X (p.1 l) = Y (p.2 l) then (1 : ℕ) else 0) = 0 := by
            intro X Y
            rw [if_neg]
            intro h
            exact hp ⟨h.1, h.2.1⟩
          simp [hzero]
    _ = ((Finset.univ.filter (fun p : Fin k → Fin n => StrictMono p)) ×ˢ
         (Finset.univ.filter (fun p : Fin k → Fin n => StrictMono p))).card * a ^ (2 * n - k) := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 2
        ext ⟨p1, p2⟩
        simp
    _ = n.choose k ^ 2 * a ^ (2 * n - k) := by
        rw [Finset.card_product, card_strictMono, sq]

private lemma part2 : ∀ a α : ℝ, 0 < a → 1 < α → α < 2 →
    Filter.Tendsto
      (fun n : ℕ => (1 + 1 / Real.sqrt (a * (n : ℝ) ^ α)) ^
        (2 * (n : ℝ) / (1 + Real.sqrt (a * (n : ℝ) ^ α))))
      Filter.atTop (nhds 1) := by
  intro a α ha hα1 hα2
  let g : ℕ → ℝ := fun n =>
    (2 * (n : ℝ) / (1 + Real.sqrt (a * (n : ℝ) ^ α))) *
      Real.log (1 + 1 / Real.sqrt (a * (n : ℝ) ^ α))
  have hg_tend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hupper_tend : Filter.Tendsto (fun n : ℕ => (2 / a) * (n : ℝ) ^ (-(α - 1)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-(α - 1))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h2 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (-(α - 1)))) Filter.atTop (nhds 0) :=
        h1.comp tendsto_natCast_atTop_atTop
      simpa using h2.const_mul (2 / a)
    refine squeeze_zero' ?_ ?_ hupper_tend
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hu : 0 < Real.sqrt (a * (n : ℝ) ^ α) :=
        Real.sqrt_pos.mpr (mul_pos ha (Real.rpow_pos_of_pos hnpos α))
      have hlog : 0 ≤ Real.log (1 + 1 / Real.sqrt (a * (n : ℝ) ^ α)) :=
        Real.log_nonneg (by linarith [div_pos one_pos hu])
      exact mul_nonneg (by positivity) hlog
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      set u := Real.sqrt (a * (n : ℝ) ^ α)
      have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos ha (Real.rpow_pos_of_pos hnpos α))
      have hu2 : u ^ 2 = a * (n : ℝ) ^ α := Real.sq_sqrt (mul_pos ha (Real.rpow_pos_of_pos hnpos α)).le
      have hlog : Real.log (1 + 1 / u) ≤ 1 / u := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / u)
        linarith
      calc (2 * (n : ℝ) / (1 + u)) * Real.log (1 + 1 / u)
          ≤ (2 * (n : ℝ) / (1 + u)) * (1 / u) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ ≤ (2 * (n : ℝ) / u) * (1 / u) := by
            have hdiv : 2 * (n : ℝ) / (1 + u) ≤ 2 * (n : ℝ) / u :=
              div_le_div_of_nonneg_left (by positivity) hu (by linarith)
            exact mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = 2 * (n : ℝ) / u ^ 2 := by ring
        _ = 2 * (n : ℝ) / (a * (n : ℝ) ^ α) := by rw [hu2]
        _ = (2 / a) * (n : ℝ) ^ (-(α - 1)) := by
            have hrpow : (n : ℝ) / (n : ℝ) ^ α = (n : ℝ) ^ (-(α - 1)) := by
              calc (n : ℝ) / (n : ℝ) ^ α
                  = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ α := by rw [Real.rpow_one]
                _ = (n : ℝ) ^ (1 - α) := (Real.rpow_sub hnpos 1 α).symm
                _ = (n : ℝ) ^ (-(α - 1)) := by congr 1; ring
            calc 2 * (n : ℝ) / (a * (n : ℝ) ^ α)
                = (2 / a) * ((n : ℝ) / (n : ℝ) ^ α) := by ring
              _ = (2 / a) * (n : ℝ) ^ (-(α - 1)) := by rw [hrpow]
  have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (g n)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hg_tend
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < Real.sqrt (a * (n : ℝ) ^ α) :=
    Real.sqrt_pos.mpr (mul_pos ha (Real.rpow_pos_of_pos hnpos α))
  have hbase : 0 < 1 + 1 / Real.sqrt (a * (n : ℝ) ^ α) := by positivity
  rw [Real.rpow_def_of_pos hbase]
  dsimp [g]
  ring_nf

private lemma main_proof :
    (∀ a n k : ℕ, 1 ≤ a → 1 ≤ k → k ≤ n →
      ∑ X : Fin n → Fin a, ∑ Y : Fin n → Fin a, steeleT k X Y =
        n.choose k ^ 2 * a ^ (2 * n - k)) ∧
    (∀ a α : ℝ, 0 < a → 1 < α → α < 2 →
      Filter.Tendsto
        (fun n : ℕ => (1 + 1 / Real.sqrt (a * (n : ℝ) ^ α)) ^
          (2 * (n : ℝ) / (1 + Real.sqrt (a * (n : ℝ) ^ α))))
        Filter.atTop (nhds 1)) :=
  ⟨part1, part2⟩

end OMA.S_arxiv_1803_04052

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_04052.main := OMA.S_arxiv_1803_04052.main_proof
