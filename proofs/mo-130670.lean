import OMAStatements.S_mo_130670

open scoped BigOperators
open OMA.S_mo_130670

lemma oma_pos_den {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (p : EuclideanSpace ℝ (Fin n)) (hp : p ≠ 0) :
    0 < ‖(WithLp.toLp 2 (A.mulVec p.ofLp) : EuclideanSpace ℝ (Fin n))‖ := by
  have hv : p.ofLp ≠ 0 := by
    intro h
    apply hp
    exact (WithLp.equiv 2 _).injective h
  apply norm_pos_iff.mpr
  intro h
  have hz : A.mulVec p.ofLp = 0 := congrArg WithLp.ofLp h
  have hpos := hA.dotProduct_mulVec_pos hv
  rw [hz, dotProduct_zero] at hpos
  exact (lt_irrefl _ hpos)

lemma oma_event {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (P : Ω → Prop) [DecidablePred P] :
    (μ.toOuterMeasure {ω | P ω}).toReal = ∑ ω, if P ω then (μ ω).toReal else 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases h : P ω <;> simp [Set.indicator, h]
  · intro ω _
    by_cases h : P ω <;> simp [Set.indicator, h, μ.apply_ne_top]

lemma oma_mass {Ω : Type*} [Fintype Ω] (μ : PMF Ω) : ∑ ω, (μ ω).toReal = 1 := by
  have h : ∑ ω, μ ω = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  simpa only [ENNReal.toReal_sum (fun ω _ => μ.apply_ne_top ω), ENNReal.toReal_one] using
    congrArg ENNReal.toReal h

lemma oma_norm_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ i, (v i)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

lemma oma_center_entry (a b v : ℝ) (h : b = 0 ∨ b = -a ∨ b = 2 * a) :
    |(b - a) * v + (a * v) / 2| ≤ 3 * |a * v| / 2 := by
  have aux (c : ℝ) (hc : |c| ≤ 3 / 2) : |c * (a * v)| ≤ 3 * |a * v| / 2 := by
    rw [abs_mul]
    calc
      |c| * |a * v| ≤ (3 / 2) * |a * v| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ = _ := by ring
  rcases h with rfl | rfl | rfl
  · convert aux (-1 / 2) (by norm_num) using 2; ring
  · convert aux (-3 / 2) (by norm_num) using 2; ring
  · convert aux (3 / 2) (by norm_num) using 2; ring

lemma oma_center_row {I : Type*} [Fintype I] (y z : I → ℝ)
    (h : ∀ j, |y j + z j / 2| ≤ 3 * |z j| / 2) :
    |∑ j, y j| ≤ (3 * (∑ j, |z j|) + |∑ j, z j|) / 2 := by
  have hc : |(∑ j, y j) + (∑ j, z j) / 2| ≤ 3 * (∑ j, |z j|) / 2 := by
    rw [Finset.sum_div Finset.univ z, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h j)
  calc
    |∑ j, y j| = |((∑ j, y j) + (∑ j, z j) / 2) - (∑ j, z j) / 2| := by ring_nf
    _ ≤ |(∑ j, y j) + (∑ j, z j) / 2| + |(∑ j, z j) / 2| := abs_sub _ _
    _ ≤ _ := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

lemma oma_sharp {n β : ℕ} (A D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hc : Set.ncard {e : Fin n × Fin n | D e.1 e.2 ≠ A e.1 e.2} ≤ β)
    (hr : ∀ i j, D i j ≠ A i j → D i j = 0 ∨ D i j = -A i j ∨ D i j = 2 * A i j) :
    ‖(WithLp.toLp 2 ((D - A).mulVec v) : EuclideanSpace ℝ (Fin n))‖ ≤
      corruptionNumeratorBound (fun i j => A i j * v j) β := by
  classical
  let S := Finset.univ.filter (fun e : Fin n × Fin n => D e.1 e.2 ≠ A e.1 e.2)
  have hm (i j : Fin n) : (i, j) ∈ S ↔ D i j ≠ A i j := by simp [S]
  have hS : S.card ≤ β := by
    rw [← Set.ncard_coe_finset]
    convert hc using 2
    ext e
    exact hm e.1 e.2
  let R (T : Finset (Fin n × Fin n)) (i : Fin n) : ℝ :=
    (3 * (∑ j, if (i,j) ∈ T then |A i j * v j| else 0) +
      |∑ j, if (i,j) ∈ T then A i j * v j else 0|) / 2
  have hrow (i : Fin n) : |(D - A).mulVec v i| ≤ R S i := by
    let z (j : Fin n) := if (i,j) ∈ S then A i j * v j else 0
    have hh (j : Fin n) : |(D i j - A i j) * v j + z j / 2| ≤ 3 * |z j| / 2 := by
      by_cases h : (i,j) ∈ S
      · simpa [z, h] using oma_center_entry (A i j) (D i j) (v j) (hr i j ((hm i j).mp h))
      · have he : D i j = A i j := by by_contra hn; exact h ((hm i j).mpr hn)
        simp [z, h, he]
    have hz (j : Fin n) : |z j| = if (i,j) ∈ S then |A i j * v j| else 0 := by
      by_cases h : (i,j) ∈ S <;> simp [z, h]
    simpa only [Matrix.mulVec, dotProduct, Matrix.sub_apply, R, hz] using
      oma_center_row (fun j => (D i j - A i j) * v j) z hh
  let F (T : Finset (Fin n × Fin n)) := ∑ i, (R T i)^2
  change _ ≤ Real.sqrt (sSup {r | ∃ T : Finset (Fin n × Fin n), T.card ≤ β ∧ r = F T})
  have hb : BddAbove {r | ∃ T : Finset (Fin n × Fin n), T.card ≤ β ∧ r = F T} :=
    ((Set.finite_range F).subset (by rintro r ⟨T, _, rfl⟩; exact ⟨T, rfl⟩)).bddAbove
  have hsq : ‖(WithLp.toLp 2 ((D - A).mulVec v) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ F S := by
    rw [oma_norm_sq]
    apply Finset.sum_le_sum
    intro i _
    rw [← sq_abs ((D - A).mulVec v i)]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hrow i))).mpr (hrow i)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    Real.sqrt_le_sqrt (hsq.trans (le_csSup hb ⟨S, hS, rfl⟩))

lemma oma_weighted {Ω I : Type*} [Fintype Ω] (w : Ω → ℝ) (s : Finset I)
    (f : I → ℝ) (P : Ω → I → Prop) [∀ ω i, Decidable (P ω i)] (q : ℝ)
    (h : ∀ i ∈ s, (∑ ω, if P ω i then w ω else 0) = q) :
    (∑ ω, w ω * ∑ i ∈ s, if P ω i then f i else 0) = q * ∑ i ∈ s, f i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← h i hi, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hh : P ω i <;> simp [hh]

lemma oma_marginal {Ω : Type*} [Fintype Ω] {n β : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (μ : PMF Ω) (E : Ω → Finset (Fin n × Fin n)) (q : ℝ)
    (hβ : β < nonzeroEntryCount A)
    (hq : ∀ e : Fin n × Fin n, (∑ ω, if e ∈ E ω then (μ ω).toReal else 0) = q)
    (hc : ∀ ω, Set.ncard {e : Fin n × Fin n | A e.1 e.2 ≠ 0 ∧ e ∈ E ω} ≤ β) :
    q ≤ (β : ℝ) / (nonzeroEntryCount A : ℝ) := by
  classical
  let S := Finset.univ.filter (fun e : Fin n × Fin n => A e.1 e.2 ≠ 0)
  have hS : S.card = nonzeroEntryCount A := by
    rw [← Set.ncard_coe_finset, nonzeroEntryCount]
    congr 1
    ext e
    simp [S]
  have hcard (ω : Ω) : (∑ e ∈ S, if e ∈ E ω then (1 : ℝ) else 0) ≤ β := by
    rw [Finset.sum_boole]
    have he : ((S.filter fun e => e ∈ E ω) : Set (Fin n × Fin n)) =
        {e | A e.1 e.2 ≠ 0 ∧ e ∈ E ω} := by
      ext e
      simp [S]
    have hh := hc ω
    rw [← he, Set.ncard_coe_finset] at hh
    exact_mod_cast hh
  have hm : (0 : ℝ) < nonzeroEntryCount A := by exact_mod_cast (Nat.zero_le β).trans_lt hβ
  apply (le_div_iff₀ hm).mpr
  calc
    q * (nonzeroEntryCount A : ℝ) = q * ∑ e ∈ S, (1 : ℝ) := by simp [hS]
    _ = ∑ ω, (μ ω).toReal * ∑ e ∈ S, if e ∈ E ω then (1 : ℝ) else 0 :=
      (oma_weighted (fun ω => (μ ω).toReal) S (fun _ => 1) (fun ω e => e ∈ E ω) q
        (fun e _ => hq e)).symm
    _ ≤ ∑ ω, (μ ω).toReal * β := by
      exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hcard ω) ENNReal.toReal_nonneg
    _ = β := by rw [← Finset.sum_mul, oma_mass, one_mul]

lemma oma_entry_abs (a b v : ℝ) (h : b = 0 ∨ b = -a ∨ b = 2 * a) :
    |(b - a) * v| ≤ 2 * |a * v| := by
  have aux (c : ℝ) (hc : |c| ≤ 2) : |c * (a * v)| ≤ 2 * |a * v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  rcases h with rfl | rfl | rfl
  · convert aux (-1) (by norm_num) using 2; ring
  · convert aux (-2) (by norm_num) using 2; ring
  · convert aux 1 (by norm_num) using 2; ring

lemma oma_tail {Ω : Type*} [Fintype Ω] {n β : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (μ : PMF Ω) (B : Ω → Matrix (Fin n) (Fin n) ℝ)
    (E : Ω → Finset (Fin n × Fin n))
    (hβ : β < nonzeroEntryCount A)
    (hcard : ∀ ω, Set.ncard {e : Fin n × Fin n | B ω e.1 e.2 ≠ A e.1 e.2} ≤ β)
    (hu : ∀ ω i j, (i,j) ∉ E ω → B ω i j = A i j)
    (hr : ∀ ω i j, (i,j) ∈ E ω → B ω i j = 0 ∨ B ω i j = -A i j ∨ B ω i j = 2 * A i j)
    (hq : ∃ q : ℝ, ∀ e : Fin n × Fin n, (μ.toOuterMeasure {ω | e ∈ E ω}).toReal = q)
    (d t : ℝ) (hd : 0 < d) (ht : 0 < t) :
    (μ.toOuterMeasure {ω | t ≤ ‖(WithLp.toLp 2 ((B ω - A).mulVec v) :
      EuclideanSpace ℝ (Fin n))‖ / d}).toReal ≤
      min 1 ((4 * (β : ℝ) * (∑ i : Fin n, (∑ j : Fin n, |A i j * v j|)^2)) /
        ((nonzeroEntryCount A : ℝ) * d^2 * t^2)) := by
  classical
  obtain ⟨q, hq⟩ := hq
  have hq' (e : Fin n × Fin n) : (∑ ω, if e ∈ E ω then (μ ω).toReal else 0) = q :=
    (oma_event μ (fun ω => e ∈ E ω)).symm.trans (hq e)
  have hcount (ω : Ω) : Set.ncard {e : Fin n × Fin n | A e.1 e.2 ≠ 0 ∧ e ∈ E ω} ≤ β := by
    refine (Set.ncard_le_ncard ?_).trans (hcard ω)
    intro e he
    obtain ⟨ha, hs⟩ := he
    change B ω e.1 e.2 ≠ A e.1 e.2
    intro hb
    rcases hr ω e.1 e.2 hs with h | h | h <;> apply ha <;> linarith
  have hqle := oma_marginal A μ E q hβ hq' hcount
  let N (ω : Ω) := ‖(WithLp.toLp 2 ((B ω - A).mulVec v) : EuclideanSpace ℝ (Fin n))‖
  let w (ω : Ω) := (μ ω).toReal
  let L (i : Fin n) := ∑ j, |A i j * v j|
  let V (ω : Ω) (i : Fin n) := ∑ j, if (i,j) ∈ E ω then |A i j * v j| else 0
  let K := ∑ i, (L i)^2
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hV (i : Fin n) : (∑ ω, w ω * V ω i) = q * L i :=
    oma_weighted w Finset.univ (fun j => |A i j * v j|) (fun ω j => (i,j) ∈ E ω) q
      (fun j _ => hq' (i,j))
  have hN (ω : Ω) : (N ω)^2 ≤ ∑ i, (4 * L i) * V ω i := by
    dsimp only [N]
    rw [oma_norm_sq]
    apply Finset.sum_le_sum
    intro i _
    have hrow : |(B ω - A).mulVec v i| ≤ 2 * V ω i := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [Matrix.sub_apply]
      by_cases h : (i,j) ∈ E ω
      · simpa [h] using oma_entry_abs (A i j) (B ω i j) (v j) (hr ω i j h)
      · simp [h, hu ω i j h]
    have hVL : V ω i ≤ L i := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : (i,j) ∈ E ω
      · rw [if_pos h]
      · rw [if_neg h]
        exact abs_nonneg _
    have hV0 : 0 ≤ V ω i := by
      apply Finset.sum_nonneg
      intro j _
      by_cases h : (i,j) ∈ E ω
      · rw [if_pos h]
        exact abs_nonneg _
      · rw [if_neg h]
    rw [← sq_abs ((B ω - A).mulVec v i)]
    calc
      _ ≤ (2 * V ω i)^2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hrow
      _ = (4 * V ω i) * V ω i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVL (by norm_num)) hV0
  have hExp : ∑ ω, w ω * (N ω)^2 ≤ 4 * q * K := by
    calc
      _ ≤ ∑ ω, w ω * ∑ i, (4 * L i) * V ω i :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hN ω) ENNReal.toReal_nonneg
      _ = ∑ i, (4 * L i) * ∑ ω, w ω * V ω i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro ω _
        ring
      _ = _ := by
        dsimp only [K]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hV]
        ring
  let P (ω : Ω) := t ≤ N ω / d
  change (μ.toOuterMeasure {ω | P ω}).toReal ≤ _
  rw [oma_event μ P]
  apply le_min
  · rw [← oma_mass μ]
    apply Finset.sum_le_sum
    intro ω _
    by_cases h : P ω <;> simp [h, ENNReal.toReal_nonneg]
  · have hd' : 0 < (t * d)^2 := by positivity
    have hm : (0 : ℝ) < nonzeroEntryCount A := by exact_mod_cast (Nat.zero_le β).trans_lt hβ
    calc
      (∑ ω, if P ω then w ω else 0) ≤ (4 * q * K) / (t * d)^2 := by
        apply (le_div_iff₀ hd').mpr
        rw [Finset.sum_mul]
        refine le_trans (Finset.sum_le_sum fun ω _ => ?_) hExp
        by_cases h : P ω
        · have hh : t * d ≤ N ω := (le_div_iff₀ hd).mp h
          rw [if_pos h]
          exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hh)
            ENNReal.toReal_nonneg
        · rw [if_neg h, zero_mul]
          exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      _ ≤ (4 * ((β : ℝ) / (nonzeroEntryCount A : ℝ)) * K) / (t * d)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqle (by norm_num)) hK) hd'.le
      _ = _ := by
        change _ = (4 * (β : ℝ) * K) / ((nonzeroEntryCount A : ℝ) * d^2 * t^2)
        field_simp

theorem OMA.solution : type_of% @OMA.S_mo_130670.main := by
  intro Ω inst n β hn A hA hβ hsparse p hp μ B E hcard hunchanged hreplace huniform
  dsimp only
  have hd := oma_pos_den A hA p hp
  constructor
  · intro ω
    apply div_le_div_of_nonneg_right _ hd.le
    apply oma_sharp A (B ω) p.ofLp (hcard ω)
    intro i j hij
    exact hreplace ω i j (by by_contra h; exact hij (hunchanged ω i j h))
  · intro t ht
    exact oma_tail A p.ofLp μ B E hβ hcard hunchanged hreplace huniform _ t hd ht
