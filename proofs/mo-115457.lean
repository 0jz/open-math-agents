import OMAStatements.S_mo_115457

open Finset OMA.S_mo_115457
open scoped BigOperators Classical

namespace OMA.CutDiscrepancy

noncomputable def signedSum {α : Type*} (w : α → ℝ) (A U : Finset α) : ℝ :=
  ∑ i ∈ A, if i ∈ U then w i else -w i

lemma moments {α : Type*} (w : α → ℝ) (A : Finset α)
    (hw : ∀ i ∈ A, (w i)^2 = 1) :
    (∑ U ∈ A.powerset, (signedSum w A U)^2) = (2 : ℝ)^A.card * A.card ∧
    (∑ U ∈ A.powerset, (signedSum w A U)^4) ≤ (2 : ℝ)^A.card * (3 * (A.card : ℝ)^2) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [signedSum]
  | @insert a A ha ih =>
    have hwa := hw a (mem_insert_self a A)
    obtain ⟨h2, h4⟩ := ih (fun i hi => hw i (mem_insert_of_mem hi))
    have hm (k : ℕ) : (∑ U ∈ (insert a A).powerset, (signedSum w (insert a A) U)^k) =
        ∑ U ∈ A.powerset, ((signedSum w A U - w a)^k + (signedSum w A U + w a)^k) := by
      rw [sum_powerset_insert ha, ← sum_add_distrib]
      apply sum_congr rfl
      intro U hU
      have hna : a ∉ U := fun h => ha (mem_powerset.mp hU h)
      have heq : signedSum w A (insert a U) = signedSum w A U := by
        unfold signedSum
        apply sum_congr rfl
        intro i hi
        have hia : i ≠ a := fun e => ha (e ▸ hi)
        simp [hia]
      simp only [signedSum, sum_insert ha, if_neg hna, mem_insert_self, if_true]
      change (-w a + signedSum w A U)^k + (w a + signedSum w A (insert a U))^k = _
      rw [heq, sub_eq_neg_add, add_comm (w a)]
      rfl
    have hs (x : ℝ) : (x - w a)^2 + (x + w a)^2 = 2 * x^2 + 2 := by
      calc
        _ = 2 * x^2 + 2 * (w a)^2 := by ring
        _ = _ := by rw [hwa]; ring
    have hf (x : ℝ) : (x - w a)^4 + (x + w a)^4 = 2 * x^4 + 12 * x^2 + 2 := by
      calc
        _ = 2 * x^4 + 12 * x^2 * (w a)^2 + 2 * ((w a)^2)^2 := by ring
        _ = _ := by rw [hwa]; ring
    constructor
    · rw [hm, card_insert_of_notMem ha, pow_succ, Nat.cast_succ]
      simp only [hs, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_powerset,
        Nat.cast_pow, Nat.cast_ofNat, h2]
      ring
    · rw [hm, card_insert_of_notMem ha, pow_succ, Nat.cast_succ]
      simp only [hf, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_powerset,
        Nat.cast_pow, Nat.cast_ofNat, h2]
      calc
        _ ≤ 2 * (2^A.card * (3 * (A.card : ℝ)^2)) + 12 * (2^A.card * A.card) + 2^A.card * 2 := by
          gcongr
        _ ≤ _ := by
          have hp : 0 ≤ (2 : ℝ)^A.card := by positivity
          nlinarith

lemma absMoment {α : Type*} (w : α → ℝ) (A : Finset α)
    (hw : ∀ i ∈ A, (w i)^2 = 1) :
    (2 : ℝ)^A.card * (Real.sqrt (A.card : ℝ) / 2) ≤
      ∑ U ∈ A.powerset, |signedSum w A U| := by
  classical
  by_cases hz : A.card = 0
  · simp [hz]; positivity
  obtain ⟨h2, h4⟩ := moments w A hw
  let r : ℝ := Real.sqrt (A.card : ℝ)
  have hr : r^2 = (A.card : ℝ) := Real.sq_sqrt (by positivity)
  have hp : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hz)
  change (2 : ℝ)^A.card * (r / 2) ≤ _
  have hpoint (x : ℝ) : 3*(2*r)^2*x^2 - x^4 ≤ 2*(2*r)^3*|x| := by
    have hfour : |x|^4 = x^4 := calc
      _ = (|x|^2)^2 := by ring
      _ = (x^2)^2 := by rw [sq_abs]
      _ = _ := by ring
    apply sub_nonneg.mp
    calc
      _ = |x| * (|x|-2*r)^2 * (|x|+4*r) := by rw [← sq_abs x, ← hfour]; ring
      _ ≥ 0 := by positivity
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2*(2*r)^3 by positivity)).mp
  calc
    _ = (2 : ℝ)^A.card * (8*r^4) := by ring
    _ ≤ (2 : ℝ)^A.card * (9*r^4) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    _ = 3*(2*r)^2*(∑ U ∈ A.powerset, (signedSum w A U)^2) - (2 : ℝ)^A.card * (3 * (A.card : ℝ)^2) := by
      rw [h2, ← hr]; ring
    _ ≤ 3*(2*r)^2*(∑ U ∈ A.powerset, (signedSum w A U)^2) - (∑ U ∈ A.powerset, (signedSum w A U)^4) := sub_le_sub_left h4 _
    _ ≤ _ := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_le_sum (fun U _ => hpoint (signedSum w A U))

noncomputable def weight {α : Type*} (G : SimpleGraph α) (i j : α) : ℝ :=
  if G.Adj i j then 1 else -1

noncomputable def rect {α : Type*} (G : SimpleGraph α) (S T : Finset α) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, weight G i j

lemma rect_count {α : Type*} (G : SimpleGraph α) (S T : Finset α) :
    rect G S T = 2 * ((Rel.interedges G.Adj S T).card : ℝ) - (S.card : ℝ) * T.card := by
  classical
  unfold rect
  rw [← sum_product (f := fun p : α × α => weight G p.1 p.2)]
  calc
    _ = ∑ p ∈ S ×ˢ T, (2 * (if G.Adj p.1 p.2 then (1 : ℝ) else 0) - 1) := by
      apply sum_congr rfl
      intro p hp
      by_cases h : G.Adj p.1 p.2 <;> norm_num [weight, h]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
      simp [Rel.interedges, card_product, Nat.cast_mul]

lemma rect_symm {α : Type*} (G : SimpleGraph α) (S T : Finset α) : rect G S T = rect G T S := by
  unfold rect
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  simp [weight, G.adj_comm]

lemma rect_union {α : Type*} [DecidableEq α] (G : SimpleGraph α) (S T U : Finset α) (h : Disjoint T U) :
    rect G S (T ∪ U) = rect G S T + rect G S U := by
  simp [rect, sum_union h, sum_add_distrib]

lemma cutFormula {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (S T : Finset α) (h : Disjoint S T) :
    2 * rect G S T = rect G S Sᶜ + rect G T Tᶜ - rect G (S ∪ T) (S ∪ T)ᶜ := by
  classical
  let U := (S ∪ T)ᶜ
  have hs : Disjoint S U := by
    simp only [U, Finset.disjoint_left, mem_compl, mem_union]
    exact fun _ hx hy => hy (Or.inl hx)
  have ht : Disjoint T U := by
    simp only [U, Finset.disjoint_left, mem_compl, mem_union]
    exact fun _ hx hy => hy (Or.inr hx)
  have hsu : Sᶜ = T ∪ U := by
    ext x
    have hx : x ∈ S → x ∉ T := fun hx hy => Finset.disjoint_left.mp h hx hy
    simp [U]
    tauto
  have htu : Tᶜ = S ∪ U := by
    ext x
    have hx : x ∈ S → x ∉ T := fun hx hy => Finset.disjoint_left.mp h hx hy
    simp [U]
    tauto
  change _ = _ + _ - rect G (S ∪ T) U
  calc
    _ = (rect G S T + rect G S U) + (rect G T S + rect G T U) - (rect G U S + rect G U T) := by
      rw [← rect_symm G T S, ← rect_symm G U S, ← rect_symm G U T]
      ring
    _ = _ := by
      rw [rect_symm G (S ∪ T) U, rect_union G U S T h, hsu, htu,
        rect_union G S T U ht, rect_union G T S U hs]

lemma rect_bound {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (K : ℝ)
    (h : ∀ S : Finset α, |(Rel.interedges G.Adj S Sᶜ).card - (S.card : ℝ) * (Sᶜ).card / 2| ≤ K)
    (S T : Finset α) (hst : Disjoint S T) : |rect G S T| ≤ 3*K := by
  have hb (S : Finset α) : |rect G S Sᶜ| ≤ 2*K := by
    have he : rect G S Sᶜ = 2 * ((Rel.interedges G.Adj S Sᶜ).card - (S.card : ℝ) * (Sᶜ).card / 2) := by
      rw [rect_count]; ring
    rw [he, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact mul_le_mul_of_nonneg_left (h S) (by norm_num)
  have h₁ := abs_le.mp (hb S)
  have h₂ := abs_le.mp (hb T)
  have h₃ := abs_le.mp (hb (S ∪ T))
  have he := cutFormula G S T hst
  exact abs_le.mpr ⟨by linarith only [he, h₁.1, h₂.1, h₃.2], by linarith only [he, h₁.2, h₂.2, h₃.1]⟩

lemma signedSum_eq {α : Type*} (w : α → ℝ) (A U : Finset α) (hU : U ⊆ A) :
    signedSum w A U = (∑ i ∈ U, w i) - ∑ i ∈ A \ U, w i := by
  classical
  have hdis : Disjoint U (A \ U) := disjoint_sdiff
  have hun : U ∪ (A \ U) = A := union_sdiff_of_subset hU
  unfold signedSum
  nth_rw 1 [← hun]
  rw [sum_union hdis]
  have hpos : (∑ i ∈ U, if i ∈ U then w i else -w i) = ∑ i ∈ U, w i :=
    sum_congr rfl (fun i hi => if_pos hi)
  have hneg : (∑ i ∈ A \ U, if i ∈ U then w i else -w i) = ∑ i ∈ A \ U, -w i :=
    sum_congr rfl (fun i hi => if_neg (mem_sdiff.mp hi).2)
  rw [hpos, hneg, sum_neg_distrib, sub_eq_add_neg]

lemma sum_signed_rows {α : Type*} (G : SimpleGraph α) (A U T : Finset α) (hU : U ⊆ A) :
    (∑ j ∈ T, signedSum (fun i => weight G i j) A U) = rect G U T - rect G (A \ U) T := by
  classical
  simp only [signedSum_eq _ _ _ hU, sum_sub_distrib]
  unfold rect
  rw [sum_comm (s := T) (t := U), sum_comm (s := T) (t := A \ U)]

lemma signedAbs_bound {α : Type*} (G : SimpleGraph α) (A B U : Finset α) (hU : U ⊆ A) (M : ℝ)
    (h : ∀ S ⊆ A, ∀ T ⊆ B, |rect G S T| ≤ M) :
    (∑ j ∈ B, |signedSum (fun i => weight G i j) A U|) ≤ 4*M := by
  classical
  let f : α → ℝ := fun j => signedSum (fun i => weight G i j) A U
  let P := B.filter fun j => 0 ≤ f j
  have hp : P ⊆ B := filter_subset _ _
  have hs : A \ U ⊆ A := sdiff_subset
  have ht : B \ P ⊆ B := sdiff_subset
  change (∑ j ∈ B, |f j|) ≤ _
  calc
    _ = signedSum f B P := by
      unfold signedSum
      apply sum_congr rfl
      intro j hj
      by_cases hj' : 0 ≤ f j
      · simp [P, hj, hj', abs_of_nonneg hj']
      · simp [P, hj', abs_of_neg (lt_of_not_ge hj')]
    _ = (∑ j ∈ P, f j) - ∑ j ∈ B \ P, f j := signedSum_eq _ _ _ hp
    _ = (rect G U P - rect G (A \ U) P) - (rect G U (B \ P) - rect G (A \ U) (B \ P)) := by
      dsimp only [f]
      rw [sum_signed_rows G A U P hU, sum_signed_rows G A U (B \ P) hU]
    _ ≤ _ := by
      have h₁ := (abs_le.mp (h U hU P hp)).2
      have h₂ := (abs_le.mp (h (A \ U) hs P hp)).1
      have h₃ := (abs_le.mp (h U hU (B \ P) ht)).1
      have h₄ := (abs_le.mp (h (A \ U) hs (B \ P) ht)).2
      linarith only [h₁, h₂, h₃, h₄]

lemma matrix_bound {α : Type*} (G : SimpleGraph α) (A B : Finset α) (M : ℝ)
    (h : ∀ S ⊆ A, ∀ T ⊆ B, |rect G S T| ≤ M) :
    (B.card : ℝ) * (Real.sqrt (A.card : ℝ)/2) ≤ 4*M := by
  classical
  let f (U : Finset α) (j : α) := |signedSum (fun i => weight G i j) A U|
  have hw (i j : α) : (weight G i j)^2 = 1 := by
    unfold weight
    split <;> norm_num
  have hlow : (2 : ℝ)^A.card * ((B.card : ℝ) * (Real.sqrt (A.card : ℝ)/2)) ≤
      ∑ U ∈ A.powerset, ∑ j ∈ B, f U j := by
    rw [sum_comm]
    calc
      _ = ∑ j ∈ B, (2 : ℝ)^A.card * (Real.sqrt (A.card : ℝ)/2) := by
        rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum (fun j _ => absMoment (fun i => weight G i j) A (fun i _ => hw i j))
  have hup : (∑ U ∈ A.powerset, ∑ j ∈ B, f U j) ≤ ∑ _U ∈ A.powerset, 4*M :=
    sum_le_sum (fun U hU => signedAbs_bound G A B U (mem_powerset.mp hU) M h)
  rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat] at hup
  exact (mul_le_mul_iff_of_pos_left (show 0 < (2 : ℝ)^A.card by positivity)).mp (hlow.trans hup)

lemma arithmetic (n a b : ℕ) (hn : 2 ≤ n) (ha : a = n/2) (hb : b = n-a)
    (hup : (b : ℝ) * (Real.sqrt (a : ℝ)/2) ≤ 4 * (3 * ((1/384) * ((n : ℝ) * Real.sqrt (n : ℝ))))) : False := by
  have hA : n ≤ 4 * a := by omega
  have hB : n ≤ 4 * b := by omega
  have hAr : (n : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast hA
  have hBr : (n : ℝ) ≤ 4 * (b : ℝ) := by exact_mod_cast hB
  have hsq : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt (a : ℝ) := by
    have he := Real.sqrt_le_sqrt hAr
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), h4] at he
    linarith only [he]
  have hlow : (n : ℝ) * Real.sqrt (n : ℝ) / 16 ≤ (b : ℝ) * (Real.sqrt (a : ℝ)/2) := by
    have hc : (n : ℝ) / 4 ≤ (b : ℝ) := by linarith only [hBr]
    calc
      _ = ((n : ℝ)/4) * ((Real.sqrt (n : ℝ)/2)/2) := by ring
      _ ≤ _ := mul_le_mul hc (div_le_div_of_nonneg_right hsq (by norm_num)) (by positivity) (by positivity)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hprod : 0 < (n : ℝ) * Real.sqrt (n : ℝ) := mul_pos hn' (Real.sqrt_pos.2 hn')
  have hfinal := hlow.trans hup
  nlinarith only [hfinal, hprod]

lemma impossible_bound (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (h : cutDisc G ≤ (1/384 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ))) : False := by
  classical
  let K : ℝ := (1/384) * ((n : ℝ) * Real.sqrt (n : ℝ))
  have hK (S : Finset (Fin n)) :
      |(Rel.interedges G.Adj S Sᶜ).card - (S.card : ℝ) * (Sᶜ).card / 2| ≤ K := by
    have hs : |(cutEdges G S : ℝ) - (S.card : ℝ) * (Sᶜ.card : ℝ) / 2| ≤ cutDisc G := by
      unfold cutDisc
      exact Finset.le_sup' (fun T : Finset (Fin n) =>
        |(cutEdges G T : ℝ) - (T.card : ℝ) * (Tᶜ.card : ℝ) / 2|) (mem_univ S)
    exact hs.trans h
  obtain ⟨A, _, hAc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := n/2)
    (by simpa using (Nat.div_le_self n 2) : n/2 ≤ (univ : Finset (Fin n)).card)
  let B := Aᶜ
  have hBc : B.card = n - A.card := by simp [B, card_compl]
  have hd : Disjoint A B := by
    change Disjoint A Aᶜ
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_compl.mp hj) hi
  have hup := matrix_bound G A B (3*K) (fun S hs T ht => rect_bound G K hK S T (hd.mono hs ht))
  exact arithmetic n A.card B.card hn hAc hBc hup

end OMA.CutDiscrepancy

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115457.main) := by
  classical
  rintro ⟨n, hn, G, hG⟩
  obtain ⟨K, hK⟩ := hG (1/384) (by norm_num)
  have hkn (k : ℕ) : k ≤ n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hh : n k < n (k+1) := hn (by omega : k < k+1)
      omega
  have hk : 2 ≤ n (K+2) := by have := hkn (K+2); omega
  have hp : 0 < (n (K+2) : ℝ) := by exact_mod_cast (show 0 < n (K+2) by omega)
  have he : (n (K+2) : ℝ) ^ ((3 : ℝ) / 2) =
      (n (K+2) : ℝ) * Real.sqrt (n (K+2) : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1/2 by norm_num, Real.rpow_add hp,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hb := hK (K+2) (by omega)
  rw [he] at hb
  exact OMA.CutDiscrepancy.impossible_bound _ hk _ hb
