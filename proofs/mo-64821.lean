import OMAStatements.S_mo_64821
import Mathlib

namespace OMA.W231

noncomputable def sg (a : ZMod 2) : ℝ := (-1 : ℝ) ^ a.val

theorem sg_zero : sg 0 = 1 := by simp [sg]

theorem sg_one : sg 1 = -1 := by
  have : (1 : ZMod 2).val = 1 := rfl
  simp [sg, this]

theorem zcases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem one_add_one_z : (1 : ZMod 2) + 1 = 0 := by decide

theorem sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  rcases zcases a with rfl | rfl <;> rcases zcases b with rfl | rfl <;>
    simp [sg_zero, sg_one, one_add_one_z]

theorem sg_add_one (a : ZMod 2) : sg (a + 1) = - sg a := by
  rw [sg_add, sg_one]; ring

theorem sg_le_one (a : ZMod 2) : sg a ≤ 1 := by
  rcases zcases a with rfl | rfl <;> simp [sg_zero, sg_one]

theorem flip {n k : ℕ} (y : Fin k → Fin n → ZMod 2) (x : Fin n → ZMod 2)
    (hy : ∀ S : Finset (Fin k), S.Nonempty → ∑ i ∈ S, y i ≠ 0) :
    ∑ f : (Fin n → ZMod 2) → ZMod 2, sg (OMA.S_mo_64821.iterDeriv f y x) = 0 := by
  have key : ∀ f : (Fin n → ZMod 2) → ZMod 2,
      OMA.S_mo_64821.iterDeriv (f + Pi.single x 1) y x = OMA.S_mo_64821.iterDeriv f y x + 1 := by
    intro f
    simp only [OMA.S_mo_64821.iterDeriv, Pi.add_apply, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      rw [Pi.single_apply, if_neg]
      intro h
      exact hy S (Finset.nonempty_iff_ne_empty.mpr hS) (by simpa using h)
    · simp
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single x (1 : ZMod 2)))
    (fun f : (Fin n → ZMod 2) → ZMod 2 => sg (OMA.S_mo_64821.iterDeriv f y x))
  simp only [Equiv.coe_addRight, key, sg_add_one, Finset.sum_neg_distrib] at h
  linarith

theorem count {n k : ℕ} (S : Finset (Fin k)) (hS : S.Nonempty) :
    (∑ y : Fin k → Fin n → ZMod 2, (if ∑ i ∈ S, y i = 0 then (1 : ℝ) else 0)) * (2 : ℝ) ^ n
      = ((2 : ℝ) ^ n) ^ k := by
  obtain ⟨i0, hi0⟩ := hS
  have shift : ∀ u : Fin n → ZMod 2,
      (∑ y : Fin k → Fin n → ZMod 2, (if ∑ i ∈ S, y i = 0 then (1 : ℝ) else 0)) =
      ∑ y : Fin k → Fin n → ZMod 2, (if ∑ i ∈ S, y i + u = 0 then (1 : ℝ) else 0) := by
    intro u
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i0 u))]
    apply Finset.sum_congr rfl
    intro y _
    simp [Finset.sum_add_distrib, Finset.sum_pi_single', hi0]
  have hcardV : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
    simp [ZMod.card]
  calc (∑ y : Fin k → Fin n → ZMod 2, (if ∑ i ∈ S, y i = 0 then (1 : ℝ) else 0)) * (2 : ℝ) ^ n
      = ∑ u : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2,
          (if ∑ i ∈ S, y i = 0 then (1 : ℝ) else 0) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardV, mul_comm]
    _ = ∑ u : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2,
          (if ∑ i ∈ S, y i + u = 0 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun u _ => shift u)
    _ = ∑ y : Fin k → Fin n → ZMod 2, ∑ u : Fin n → ZMod 2,
          (if ∑ i ∈ S, y i + u = 0 then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ y : Fin k → Fin n → ZMod 2, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_eq_single (-(∑ i ∈ S, y i))]
        · simp
        · intro u _ hu
          rw [if_neg]
          intro h
          exact hu (eq_neg_of_add_eq_zero_right h)
        · simp
    _ = ((2 : ℝ) ^ n) ^ k := by
        simp [ZMod.card]

def hh {n k : ℕ} (i0 : Fin k) (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin k → Fin n → ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin k) => i0 ∉ S)), f (x + ∑ i ∈ S, y i)

theorem A1 {n k : ℕ} (i0 : Fin k) (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin k → Fin n → ZMod 2)
    (x : Fin n → ZMod 2) :
    OMA.S_mo_64821.iterDeriv f y x = hh i0 f y x + hh i0 f y (x + y i0) := by
  unfold OMA.S_mo_64821.iterDeriv hh
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin k) => i0 ∉ S)]
  congr 1
  symm
  apply Finset.sum_nbij' (fun S => insert i0 S) (fun S => S.erase i0)
  · intro S hS; simp
  · intro S hS; simp
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.erase_insert hS
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
    exact Finset.insert_erase hS
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.sum_insert hS, add_assoc]

theorem A2 {n k : ℕ} (i0 : Fin k) (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin k → Fin n → ZMod 2)
    (u : Fin n → ZMod 2) : hh i0 f (y + Pi.single i0 u) = hh i0 f y := by
  funext x
  unfold hh
  apply Finset.sum_congr rfl
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  simp [Finset.sum_add_distrib, Finset.sum_pi_single', hS]

theorem nonneg {n k : ℕ} (i0 : Fin k) (f : (Fin n → ZMod 2) → ZMod 2) :
    0 ≤ ∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2,
      sg (OMA.S_mo_64821.iterDeriv f y x) := by
  have hcardV : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
    simp [ZMod.card]
  have e : (2 : ℝ) ^ n * ∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2,
      sg (OMA.S_mo_64821.iterDeriv f y x) =
      ∑ y : Fin k → Fin n → ZMod 2, (∑ x : Fin n → ZMod 2, sg (hh i0 f y x)) ^ 2 := by
    calc (2 : ℝ) ^ n * ∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2,
          sg (OMA.S_mo_64821.iterDeriv f y x)
        = ∑ u : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2,
          sg (OMA.S_mo_64821.iterDeriv f y x) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardV]
      _ = ∑ u : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2,
          sg (hh i0 f y x) * sg (hh i0 f y ((x + y i0) + u)) := by
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro x _
          rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i0 u))]
          apply Finset.sum_congr rfl; intro y _
          simp only [Equiv.coe_addRight]
          rw [A1 i0, A2, sg_add]
          simp [add_assoc]
      _ = ∑ u : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2, ∑ x : Fin n → ZMod 2,
          sg (hh i0 f y x) * sg (hh i0 f y ((x + y i0) + u)) :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = ∑ y : Fin k → Fin n → ZMod 2, ∑ u : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2,
          sg (hh i0 f y x) * sg (hh i0 f y ((x + y i0) + u)) := Finset.sum_comm
      _ = ∑ y : Fin k → Fin n → ZMod 2, ∑ x : Fin n → ZMod 2, ∑ u : Fin n → ZMod 2,
          sg (hh i0 f y x) * sg (hh i0 f y ((x + y i0) + u)) :=
          Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
      _ = ∑ y : Fin k → Fin n → ZMod 2, (∑ x : Fin n → ZMod 2, sg (hh i0 f y x)) ^ 2 := by
          apply Finset.sum_congr rfl; intro y _
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _
          rw [← Finset.mul_sum]
          congr 1
          exact Equiv.sum_comp (Equiv.addLeft (x + y i0)) (fun v => sg (hh i0 f y v))
  have h2 : 0 ≤ (2 : ℝ) ^ n * ∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2,
      sg (OMA.S_mo_64821.iterDeriv f y x) := by
    rw [e]; exact Finset.sum_nonneg (fun y _ => sq_nonneg _)
  exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h2

theorem total {n k : ℕ} :
    ∑ f : (Fin n → ZMod 2) → ZMod 2, ∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2,
      sg (OMA.S_mo_64821.iterDeriv f y x) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ k := by
  have hcardV : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
    simp [ZMod.card]
  have hcardF : (Fintype.card ((Fin n → ZMod 2) → ZMod 2) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    simp [ZMod.card]
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hC : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  have pt : ∀ (x : Fin n → ZMod 2) (y : Fin k → Fin n → ZMod 2),
      ∑ f : (Fin n → ZMod 2) → ZMod 2, sg (OMA.S_mo_64821.iterDeriv f y x) ≤
      ∑ S : Finset (Fin k), (if S.Nonempty then
        (if ∑ i ∈ S, y i = 0 then (2 : ℝ) ^ (2 ^ n) else 0) else 0) := by
    intro x y
    have hnn : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))), (0 : ℝ) ≤ (if S.Nonempty then
        (if ∑ i ∈ S, y i = 0 then (2 : ℝ) ^ (2 ^ n) else 0) else 0) := by
      intro S _
      split_ifs <;> positivity
    by_cases hgood : ∀ S : Finset (Fin k), S.Nonempty → ∑ i ∈ S, y i ≠ 0
    · rw [flip y x hgood]
      exact Finset.sum_nonneg hnn
    · push Not at hgood
      obtain ⟨S, hS, hS0⟩ := hgood
      calc ∑ f : (Fin n → ZMod 2) → ZMod 2, sg (OMA.S_mo_64821.iterDeriv f y x)
          ≤ ∑ f : (Fin n → ZMod 2) → ZMod 2, (1 : ℝ) :=
            Finset.sum_le_sum (fun f _ => sg_le_one _)
        _ = (2 : ℝ) ^ (2 ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardF, mul_one]
        _ = (if S.Nonempty then
              (if ∑ i ∈ S, y i = 0 then (2 : ℝ) ^ (2 ^ n) else 0) else 0) := by
            rw [if_pos hS, if_pos hS0]
        _ ≤ _ := Finset.single_le_sum hnn (Finset.mem_univ S)
  have perS : ∀ S : Finset (Fin k), ∑ y : Fin k → Fin n → ZMod 2, (if S.Nonempty then
        (if ∑ i ∈ S, y i = 0 then (2 : ℝ) ^ (2 ^ n) else 0) else 0) ≤
        (2 : ℝ) ^ (2 ^ n) * (((2 : ℝ) ^ n) ^ k / (2 : ℝ) ^ n) := by
    intro S
    by_cases hS : S.Nonempty
    · simp only [if_pos hS]
      have hc := count (n := n) S hS
      have : ∑ y : Fin k → Fin n → ZMod 2, (if ∑ i ∈ S, y i = 0 then (2 : ℝ) ^ (2 ^ n) else 0)
          = (2 : ℝ) ^ (2 ^ n) * ∑ y : Fin k → Fin n → ZMod 2,
            (if ∑ i ∈ S, y i = 0 then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        split_ifs <;> simp
      rw [this, ← hc, mul_div_cancel_right₀ _ hN.ne']
    · simp only [if_neg hS, Finset.sum_const_zero]
      positivity
  calc ∑ f : (Fin n → ZMod 2) → ZMod 2, ∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2,
        sg (OMA.S_mo_64821.iterDeriv f y x)
      = ∑ x : Fin n → ZMod 2, ∑ f : (Fin n → ZMod 2) → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2,
        sg (OMA.S_mo_64821.iterDeriv f y x) := Finset.sum_comm
    _ = ∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2, ∑ f : (Fin n → ZMod 2) → ZMod 2,
        sg (OMA.S_mo_64821.iterDeriv f y x) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ ≤ ∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2, ∑ S : Finset (Fin k),
        (if S.Nonempty then (if ∑ i ∈ S, y i = 0 then (2 : ℝ) ^ (2 ^ n) else 0) else 0) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => pt x y))
    _ = ∑ x : Fin n → ZMod 2, ∑ S : Finset (Fin k), ∑ y : Fin k → Fin n → ZMod 2,
        (if S.Nonempty then (if ∑ i ∈ S, y i = 0 then (2 : ℝ) ^ (2 ^ n) else 0) else 0) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ ≤ ∑ x : Fin n → ZMod 2, ∑ S : Finset (Fin k),
        (2 : ℝ) ^ (2 ^ n) * (((2 : ℝ) ^ n) ^ k / (2 : ℝ) ^ n) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun S _ => perS S))
    _ = (2 : ℝ) ^ k * (2 : ℝ) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ k := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardV, Fintype.card_finset,
          Fintype.card_fin]
        push_cast
        field_simp

theorem bound {n k : ℕ} (hk : 1 ≤ k) :
    0 ≤ OMA.S_mo_64821.expectedGowers n k ∧
    OMA.S_mo_64821.expectedGowers n k ≤ ((2 : ℝ) ^ k / (2 : ℝ) ^ n) ^ ((1 : ℝ) / 2 ^ k) := by
  have hcardF : (Fintype.card ((Fin n → ZMod 2) → ZMod 2) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    simp [ZMod.card]
  have hC : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hg0 : ∀ f, 0 ≤ OMA.S_mo_64821.gowersPow n k f := by
    intro f
    unfold OMA.S_mo_64821.gowersPow
    exact div_nonneg (nonneg (⟨0, hk⟩ : Fin k) f) (by positivity)
  have hexp : OMA.S_mo_64821.expectedGowers n k =
      ∑ f : (Fin n → ZMod 2) → ZMod 2, (1 / (2 : ℝ) ^ (2 ^ n)) *
        (OMA.S_mo_64821.gowersPow n k f) ^ ((1 : ℝ) / 2 ^ k) := by
    unfold OMA.S_mo_64821.expectedGowers OMA.S_mo_64821.gowers
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f _
    ring
  constructor
  · rw [hexp]
    exact Finset.sum_nonneg (fun f _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hg0 f) _))
  · have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hJ := Real.arith_mean_le_rpow_mean (Finset.univ : Finset ((Fin n → ZMod 2) → ZMod 2))
      (fun _ => 1 / (2 : ℝ) ^ (2 ^ n))
      (fun f => (OMA.S_mo_64821.gowersPow n k f) ^ ((1 : ℝ) / 2 ^ k))
      (fun f _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardF]; field_simp)
      (fun f _ => Real.rpow_nonneg (hg0 f) _) hp
    have hpow : ∀ f, ((OMA.S_mo_64821.gowersPow n k f) ^ ((1 : ℝ) / 2 ^ k)) ^ ((2 : ℝ) ^ k) =
        OMA.S_mo_64821.gowersPow n k f := by
      intro f
      rw [← Real.rpow_mul (hg0 f)]
      have : (1 : ℝ) / 2 ^ k * 2 ^ k = 1 := by field_simp
      rw [this, Real.rpow_one]
    simp only [hpow] at hJ
    rw [hexp]
    refine le_trans hJ ?_
    apply Real.rpow_le_rpow
    · exact Finset.sum_nonneg (fun f _ => mul_nonneg (by positivity) (hg0 f))
    · rw [← Finset.mul_sum]
      have ht := total (n := n) (k := k)
      have hsum : ∑ f : (Fin n → ZMod 2) → ZMod 2, OMA.S_mo_64821.gowersPow n k f =
          (∑ f : (Fin n → ZMod 2) → ZMod 2, ∑ x : Fin n → ZMod 2,
            ∑ y : Fin k → Fin n → ZMod 2, sg (OMA.S_mo_64821.iterDeriv f y x)) /
            2 ^ (n * (k + 1)) := by
        rw [Finset.sum_div]
        rfl
      rw [hsum, pow_mul, pow_succ]
      rw [one_div, inv_mul_le_iff₀ hC, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := ht
        _ = _ := by field_simp
    · positivity

theorem aux64821 : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
    Filter.Tendsto (fun n : ℕ => OMA.S_mo_64821.expectedGowers n k) Filter.atTop (nhds 0) := by
  intro k hk _
  have h1 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ k / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h2 := h0.const_mul ((2 : ℝ) ^ k)
    rw [mul_zero] at h2
    refine h2.congr (fun n => ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
  have h3 := h1.rpow_const (p := (1 : ℝ) / 2 ^ k) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at h3
  exact squeeze_zero (fun n => (bound hk).1) (fun n => (bound hk).2) h3

end OMA.W231

theorem OMA.solution : type_of% @OMA.S_mo_64821.main := OMA.W231.aux64821
