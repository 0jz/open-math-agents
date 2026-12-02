import OMAStatements.S_mo_179089

open Matrix
open scoped BigOperators

namespace OMA.S_mo_179089

lemma generalized {m n : ℕ} (T : Matrix (Fin n) (Fin m) ℝ) :
    ∃ S : Matrix (Fin m) (Fin n) ℝ, (T * S) * T = T := by
  let f := Matrix.toLin' T
  obtain ⟨P, hP⟩ := f.ker.exists_isCompl
  let e := f.kerComplementEquivRange hP.symm
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (P.subtype.comp e.symm.toLinearMap)
  have hf (x : Fin m → ℝ) : f (g (f x)) = f x := by
    let y : f.range := ⟨f x, LinearMap.mem_range_self f x⟩
    have hgy : g (f x) = (e.symm y : P) := congrArg (fun u => u y) hg
    rw [hgy]
    exact congrArg Subtype.val (e.apply_symm_apply y)
  refine ⟨LinearMap.toMatrix' g, Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro x
  simp only [Matrix.toLin'_mul, LinearMap.comp_apply]
  change f (Matrix.toLin' (LinearMap.toMatrix' g) (f x)) = f x
  rw [show Matrix.toLin' (LinearMap.toMatrix' g) = g from Matrix.toLin'.apply_symm_apply g]
  exact hf x

lemma kernel_mat {m n : ℕ} (T : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin m) (Fin n) ℝ) (h : (T * S) * T = T) :
    (Matrix.toLin' (1 - S * T)).range = (Matrix.toLin' T).ker := by
  have hz : T * (1 - S * T) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h, sub_self]
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.toLin'_apply]
  constructor
  · rintro ⟨y, rfl⟩
    rw [Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]
  · intro hx
    exact ⟨x, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_zero, sub_zero]⟩

lemma row_bounds {ι : Type} [Fintype ι] (a b : ι → ℝ)
    (hz : ∀ i, a i = 0 → b i ≤ 0)
    (hp : ∀ i j, 0 < a i → a j < 0 → -a j * b i + a i * b j ≤ 0) :
    ∃ t : ℝ, t • a + b ≤ 0 := by
  classical
  let s := Finset.univ.filter (fun i => a i < 0)
  let u := Finset.univ.filter (fun i => 0 < a i)
  let v := fun i => -b i / a i
  have hs (i : ι) : i ∈ s ↔ a i < 0 := by simp [s]
  have hu (i : ι) : i ∈ u ↔ 0 < a i := by simp [u]
  have hv : ∀ i ∈ u, ∀ j ∈ s, v j ≤ v i := by
    intro i hi j hj
    have hI := (hu i).1 hi
    have hJ := (hs j).1 hj
    have h := hp i j hI hJ
    dsimp [v]
    rw [le_div_iff₀ hI, div_mul_eq_mul_div, div_le_iff_of_neg hJ]
    nlinarith only [h]
  suffices ht : ∃ t, (∀ j ∈ s, v j ≤ t) ∧ (∀ i ∈ u, t ≤ v i) by
    obtain ⟨t, ht₁, ht₂⟩ := ht
    refine ⟨t, fun i => ?_⟩
    change t * a i + b i ≤ 0
    rcases lt_trichotomy (a i) 0 with hn | he | hp'
    · have h := (div_le_iff_of_neg hn).1 (ht₁ i ((hs i).2 hn))
      linarith
    · simpa [he] using hz i he
    · have h := (le_div_iff₀ hp').1 (ht₂ i ((hu i).2 hp'))
      linarith
  by_cases hs' : s.Nonempty
  · obtain ⟨j, hj, hmax⟩ := s.exists_max_image v hs'
    exact ⟨v j, hmax, fun i hi => hv i hi j hj⟩
  · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs'
    by_cases hu' : u.Nonempty
    · obtain ⟨i, hi, hmin⟩ := u.exists_min_image v hu'
      exact ⟨v i, by simp [hs0], hmin⟩
    · have hu0 : u = ∅ := Finset.not_nonempty_iff_eq_empty.1 hu'
      exact ⟨0, by simp [hs0, hu0]⟩

-- One Fourier–Motzkin step: keep zero rows and combine opposite-sign pairs.
noncomputable def stepMatrix {ι : Type} (a : ι → ℝ) : Matrix (ι ⊕ (ι × ι)) ι ℝ := by
  classical
  exact Matrix.of fun r x =>
    match r with
    | Sum.inl i => if i = x then (if a i = 0 then 1 else 0) else 0
    | Sum.inr (i,j) => (if i = x then (if 0 < a i then max (-a j) 0 else 0) else 0) +
        (if j = x then (if a j < 0 then max (a i) 0 else 0) else 0)

lemma step_left {ι : Type} [Fintype ι] (a b : ι → ℝ) (i : ι) :
    (stepMatrix a *ᵥ b) (Sum.inl i) = (if a i = 0 then 1 else 0) * b i := by
  classical
  simp [Matrix.mulVec, dotProduct, stepMatrix, ite_mul]

lemma step_right {ι : Type} [Fintype ι] (a b : ι → ℝ) (i j : ι) :
    (stepMatrix a *ᵥ b) (Sum.inr (i,j)) =
      (if 0 < a i then max (-a j) 0 else 0) * b i +
      (if a j < 0 then max (a i) 0 else 0) * b j := by
  classical
  simp [Matrix.mulVec, dotProduct, stepMatrix, add_mul, ite_mul, Finset.sum_add_distrib]

lemma step_ann {ι : Type} [Fintype ι] (a : ι → ℝ) : stepMatrix a *ᵥ a = 0 := by
  classical
  funext r
  rcases r with i | ⟨i,j⟩
  · rw [step_left]
    change _ = (0 : ℝ)
    split_ifs with h <;> simp [h]
  · rw [step_right]
    change _ = (0 : ℝ)
    by_cases hi : 0 < a i <;> by_cases hj : a j < 0
    · simp [hi, hj, max_eq_left (neg_nonneg.mpr hj.le), max_eq_left hi.le]
      ring
    · simp [hi, hj, max_eq_right (neg_nonpos.mpr (le_of_not_gt hj))]
    · simp [hi, hj, max_eq_right (le_of_not_gt hi)]
    · simp [hi, hj]

lemma step_nonneg {ι : Type} (a : ι → ℝ) (i : ι ⊕ (ι × ι)) (j : ι) :
    0 ≤ stepMatrix a i j := by
  classical
  rcases i with i | ⟨i,k⟩ <;> simp only [stepMatrix, Matrix.of_apply] <;>
    split_ifs <;> positivity

lemma step_feasible {ι : Type} [Fintype ι] (a b : ι → ℝ) :
    (∃ t : ℝ, t • a + b ≤ 0) ↔ stepMatrix a *ᵥ b ≤ 0 := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    have h : stepMatrix a *ᵥ (t • a + b) ≤ 0 := fun i =>
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (step_nonneg a i j) (ht j)
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, step_ann, smul_zero, zero_add] using h
  · intro hb
    apply row_bounds a b
    · intro i hi
      have h : (stepMatrix a *ᵥ b) (Sum.inl i) ≤ (0 : ℝ) := hb _
      simpa only [step_left, hi, if_true, one_mul] using h
    · intro i j hi hj
      have h : (stepMatrix a *ᵥ b) (Sum.inr (i,j)) ≤ (0 : ℝ) := hb _
      simpa only [step_right, hi, hj, if_true, max_eq_left (neg_nonneg.mpr hj.le),
        max_eq_left hi.le] using h

lemma mulVec_nonneg' {ι κ : Type} [Fintype κ] {M : Matrix ι κ ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {v : κ → ℝ} (hv : 0 ≤ v) : 0 ≤ M *ᵥ v :=
  fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (hv j)

lemma step_coeff {ι : Type} [Fintype ι] (a l : ι → ℝ) (s : ℝ) (x : ι) :
    ((stepMatrix a)ᵀ *ᵥ Sum.elim l (fun ij : ι × ι => l ij.1 * l ij.2 / s)) x =
      (if a x = 0 then 1 else 0) * l x +
        ((if 0 < a x then (l x / s) * (∑ j, l j * max (-a j) 0) else 0) +
         (if a x < 0 then (l x / s) * (∑ i, l i * max (a i) 0) else 0)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
    stepMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, add_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs with hx
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    · simp
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs with hx
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    · simp

lemma step_gen {ι : Type} [Fintype ι] (a l : ι → ℝ) :
    (0 ≤ l ∧ l ⬝ᵥ a = 0) ↔ ∃ c, 0 ≤ c ∧ (stepMatrix a)ᵀ *ᵥ c = l := by
  classical
  constructor
  · rintro ⟨hl, ha⟩
    let s := ∑ i, l i * max (a i) 0
    let t := ∑ i, l i * max (-a i) 0
    have hnn : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (le_max_right _ _)
    have hst : s = t := by
      apply sub_eq_zero.mp
      calc
        s - t = ∑ i, (l i * max (a i) 0 - l i * max (-a i) 0) := by
          simp [s, t, Finset.sum_sub_distrib]
        _ = l ⬝ᵥ a := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : 0 ≤ a i
          · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
          · simp [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
        _ = 0 := ha
    let c := Sum.elim l (fun ij : ι × ι => l ij.1 * l ij.2 / s)
    refine ⟨c, ?_, ?_⟩
    · rintro (i | ⟨i,j⟩)
      · exact hl i
      · exact div_nonneg (mul_nonneg (hl i) (hl j)) hnn
    · funext x
      change ((stepMatrix a)ᵀ *ᵥ Sum.elim l (fun ij : ι × ι => l ij.1 * l ij.2 / s)) x = l x
      rw [step_coeff]
      change (if a x = 0 then 1 else 0) * l x +
        ((if 0 < a x then l x / s * t else 0) + (if a x < 0 then l x / s * s else 0)) = l x
      rw [← hst]
      by_cases hs : s = 0
      · have hpos : ∀ i, l i * max (a i) 0 = 0 := fun i =>
          congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
            (fun i => mul_nonneg (hl i) (le_max_right _ _))).mp hs) i
        have hneg : ∀ i, l i * max (-a i) 0 = 0 := fun i =>
          congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
            (fun i => mul_nonneg (hl i) (le_max_right _ _))).mp (hst.symm.trans hs)) i
        rcases lt_trichotomy (a x) 0 with h | h | h
        · have hx := (mul_eq_zero.mp (hneg x)).resolve_right
            (by rw [max_eq_left (neg_nonneg.mpr h.le)]; exact (neg_pos.mpr h).ne')
          simp [hx]
        · simp [h]
        · have hx := (mul_eq_zero.mp (hpos x)).resolve_right (by rw [max_eq_left h.le]; exact h.ne')
          simp [hx]
      · rw [div_mul_cancel₀ _ hs]
        rcases lt_trichotomy (a x) 0 with h | h | h
        · simp [h, h.ne, not_lt_of_ge h.le]
        · simp [h]
        · simp [h, h.ne', not_lt_of_ge h.le]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨mulVec_nonneg' (fun i j => step_nonneg a j i) hc, ?_⟩
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, step_ann, dotProduct_zero]

-- Iteration gives both feasibility and all nonnegative annihilating multipliers.
lemma eliminate (k : ℕ) {ι : Type} [Fintype ι] (B : Matrix ι (Fin k) ℝ) :
    ∃ (r : ℕ) (L : Matrix (Fin r) ι ℝ),
      (∀ l, (0 ≤ l ∧ l ᵥ* B = 0) ↔ ∃ c, 0 ≤ c ∧ Lᵀ *ᵥ c = l) ∧
      (∀ b, (∃ w, B *ᵥ w + b ≤ 0) ↔ L *ᵥ b ≤ 0) := by
  classical
  induction k generalizing ι with
  | zero =>
    let e := Fintype.equivFin ι
    let L : Matrix (Fin (Fintype.card ι)) ι ℝ := Matrix.of fun i j => if e.symm i = j then 1 else 0
    have he (i : Fin (Fintype.card ι)) (j : ι) : e.symm i = j ↔ i = e j := e.symm_apply_eq
    have ht (c : Fin (Fintype.card ι) → ℝ) (j : ι) : (Lᵀ *ᵥ c) j = c (e j) := by
      simp [Matrix.mulVec, dotProduct, L, he, ite_mul]
    have hv (b : ι → ℝ) (i : Fin (Fintype.card ι)) : (L *ᵥ b) i = b (e.symm i) := by
      simp [Matrix.mulVec, dotProduct, L, ite_mul]
    refine ⟨Fintype.card ι, L, ?_, ?_⟩
    · intro l
      constructor
      · rintro ⟨hl, _⟩
        refine ⟨fun i => l (e.symm i), fun i => hl _, funext fun j => ?_⟩
        rw [ht, e.symm_apply_apply]
      · rintro ⟨c, hc, rfl⟩
        refine ⟨fun j => ?_, funext fun j => Fin.elim0 j⟩
        change 0 ≤ (Lᵀ *ᵥ c) j
        rw [ht]
        exact hc _
    · intro b
      have hw (w : Fin 0 → ℝ) : B *ᵥ w = 0 := by
        funext i
        simp [Matrix.mulVec, dotProduct]
      simp only [hw, zero_add, exists_const]
      constructor
      · intro hb i
        change (L *ᵥ b) i ≤ (0 : ℝ)
        rw [hv]
        exact hb (e.symm i)
      · intro h j
        have hj : (L *ᵥ b) (e j) ≤ (0 : ℝ) := h (e j)
        rw [hv, e.symm_apply_apply] at hj
        exact hj
  | succ k ih =>
    let a : ι → ℝ := B.col 0
    let B' : Matrix ι (Fin k) ℝ := Matrix.of fun i j => B i j.succ
    let D := stepMatrix a
    obtain ⟨r, L, hgen, hfeas⟩ := ih (D * B')
    have hsplit (v : Fin (k + 1) → ℝ) :
        B *ᵥ v = v 0 • a + B' *ᵥ (fun j => v j.succ) := by
      funext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, a, B', Matrix.col, mul_comm]
    have hsplit' (l : ι → ℝ) : l ᵥ* B = 0 ↔ l ⬝ᵥ a = 0 ∧ l ᵥ* B' = 0 := by
      constructor
      · intro h
        exact ⟨congrFun h 0, funext fun j => congrFun h j.succ⟩
      · rintro ⟨h₀, h₁⟩
        funext j
        exact Fin.cases h₀ (fun i => congrFun h₁ i) j
    have hcancel (c) : (Dᵀ *ᵥ c) ᵥ* B' = c ᵥ* (D * B') := by
      rw [Matrix.mulVec_transpose, Matrix.vecMul_vecMul]
    have hcomp (d) : (L * D)ᵀ *ᵥ d = Dᵀ *ᵥ (Lᵀ *ᵥ d) := by
      rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
    refine ⟨r, L * D, ?_, ?_⟩
    · intro l
      rw [hsplit']
      constructor
      · rintro ⟨hl, ha, hB⟩
        obtain ⟨c, hc, hcl⟩ := (step_gen a l).mp ⟨hl, ha⟩
        change Dᵀ *ᵥ c = l at hcl
        have hcB : c ᵥ* (D * B') = 0 := by rwa [← hcancel, hcl]
        obtain ⟨d, hd, hdc⟩ := (hgen c).mp ⟨hc, hcB⟩
        exact ⟨d, hd, by rw [hcomp, hdc, hcl]⟩
      · rintro ⟨d, hd, rfl⟩
        have hc := (hgen (Lᵀ *ᵥ d)).mpr ⟨d, hd, rfl⟩
        rw [hcomp]
        have hl := (step_gen a (Dᵀ *ᵥ (Lᵀ *ᵥ d))).mpr ⟨_, hc.1, rfl⟩
        exact ⟨hl.1, hl.2, (hcancel _).trans hc.2⟩
    · intro b
      have hadd (w : Fin k → ℝ) :
          D *ᵥ (B' *ᵥ w + b) = (D * B') *ᵥ w + D *ᵥ b := by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
      rw [← Matrix.mulVec_mulVec, ← hfeas (D *ᵥ b)]
      constructor
      · rintro ⟨v, hv⟩
        rw [hsplit, add_assoc] at hv
        refine ⟨fun j => v j.succ, ?_⟩
        rw [← hadd]
        exact (step_feasible a _).mp ⟨v 0, hv⟩
      · rintro ⟨w, hw⟩
        rw [← hadd] at hw
        obtain ⟨t, ht⟩ := (step_feasible a _).mpr hw
        refine ⟨Fin.cons t w, ?_⟩
        simpa only [hsplit, Fin.cons_zero, Fin.cons_succ, add_assoc] using ht

lemma stack_le {ι κ κ' : Type} [Fintype ι] (X : Matrix κ ι ℝ) (Y : Matrix κ' ι ℝ) (z : ι → ℝ) :
    Matrix.fromRows X Y *ᵥ z ≤ 0 ↔ X *ᵥ z ≤ 0 ∧ Y *ᵥ z ≤ 0 := by
  constructor
  · intro h
    exact ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  · rintro ⟨h₁, h₂⟩ (i | i)
    · exact h₁ i
    · exact h₂ i

end OMA.S_mo_179089

open OMA.S_mo_179089

theorem OMA.solution : type_of% @OMA.S_mo_179089.main := by
  classical
  intro m n p q _ C A R T hC
  obtain ⟨hA, hR⟩ := hC
  obtain ⟨S, hS⟩ := generalized T
  let N : Matrix (Fin m) (Fin m) ℝ := 1 - S * T
  obtain ⟨r, L, hgen, hfeas⟩ := eliminate m (A * N)
  refine ⟨S, m, r, N, L, hS, kernel_mat T S hS, ?_, ?_⟩
  · ext l
    exact hgen l
  let E : Matrix (Fin n) (Fin n) ℝ := 1 - T * S
  let X := (L * A) * S
  change IsDDPair (Set.image T.mulVec C) (Matrix.fromRows X (Matrix.fromRows E (-E))) (T * R)
  have hE (z : Fin n → ℝ) : E *ᵥ z = z - T *ᵥ (S *ᵥ z) := by
    change (1 - T * S) *ᵥ z = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hN (x : Fin m → ℝ) : N *ᵥ x = x - S *ᵥ (T *ᵥ x) := by
    change (1 - S * T) *ᵥ x = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hTN : T * N = 0 := by
    change T * (1 - S * T) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hS, sub_self]
  have hX (z : Fin n → ℝ) : X *ᵥ z = L *ᵥ (A *ᵥ (S *ᵥ z)) := by
    simp [X, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hadd (z : Fin n → ℝ) (w : Fin m → ℝ) :
      A *ᵥ (S *ᵥ z + N *ᵥ w) = (A * N) *ᵥ w + A *ᵥ (S *ᵥ z) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec w, add_comm]
  constructor
  · ext z
    change z ∈ Set.image T.mulVec C ↔ Matrix.fromRows X (Matrix.fromRows E (-E)) *ᵥ z ≤ 0
    rw [stack_le, stack_le, Matrix.neg_mulVec, neg_nonpos, hX, ← hfeas]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hA] at hx
      change A *ᵥ x ≤ 0 at hx
      have hz : E *ᵥ (T *ᵥ x) = 0 := by
        rw [hE, Matrix.mulVec_mulVec (T *ᵥ x), Matrix.mulVec_mulVec x, hS, sub_self]
      refine ⟨⟨x, ?_⟩, le_of_eq hz, le_of_eq hz.symm⟩
      rw [← hadd, hN, show S *ᵥ (T *ᵥ x) + (x - S *ᵥ (T *ᵥ x)) = x by abel]
      exact hx
    · rintro ⟨⟨w, hw⟩, h₁, h₂⟩
      have hfix : T *ᵥ (S *ᵥ z) = z := (sub_eq_zero.mp (by rw [← hE]; exact le_antisymm h₁ h₂)).symm
      refine ⟨S *ᵥ z + N *ᵥ w, ?_, ?_⟩
      · rw [hA]
        change A *ᵥ (S *ᵥ z + N *ᵥ w) ≤ 0
        rwa [hadd]
      · rw [Matrix.mulVec_add, hfix, Matrix.mulVec_mulVec, hTN, Matrix.zero_mulVec, add_zero]
  · rw [hR, Set.image_image]
    congr 1
    funext y
    exact Matrix.mulVec_mulVec y T R