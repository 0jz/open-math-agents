import OMAStatements.S_mo_459063
import Mathlib

namespace Aux459063

open OMA.S_mo_459063

lemma common_root : ∀ (n i j x y : ℕ), i + j ≤ n → 0 < i → 0 < j → 0 < x → 0 < y →
    x ^ i = y ^ j → ∃ t u v, x = t ^ u ∧ y = t ^ v := by
  intro n
  induction n with
  | zero => intro i j x y h hi hj; omega
  | succ n ih =>
    have key : ∀ i j x y : ℕ, i + j ≤ n + 1 → 0 < i → 0 < j → 0 < x → 0 < y → i ≤ j →
        x ^ i = y ^ j → ∃ t u v, x = t ^ u ∧ y = t ^ v := by
      intro i j x y h hi hj hx hy hij hxy
      have h1 : y ^ i ∣ x ^ i := by rw [hxy]; exact Nat.pow_dvd_pow y hij
      have h2 : y ∣ x := (Nat.pow_dvd_pow_iff (by omega)).mp h1
      obtain ⟨q, rfl⟩ := h2
      rcases Nat.eq_or_lt_of_le hij with heq | hlt
      · rw [← heq] at hxy
        have h3 : y * q = y := Nat.pow_left_injective (by omega) hxy
        exact ⟨y, 1, 1, by rw [pow_one, h3], by rw [pow_one]⟩
      · have hq : q ^ i = y ^ (j - i) := by
          have h4 : y ^ i * q ^ i = y ^ i * y ^ (j - i) := by
            rw [← mul_pow, hxy, ← pow_add]
            congr 1
            omega
          exact Nat.eq_of_mul_eq_mul_left (by positivity) h4
        have hq0 : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | h
          · simp at hx
          · exact h
        obtain ⟨t, u, v, hqt, hyt⟩ := ih i (j - i) q y (by omega) hi (by omega) hq0 hy hq
        refine ⟨t, v + u, v, ?_, hyt⟩
        rw [pow_add, ← hqt, ← hyt]
    intro i j x y h hi hj hx hy hxy
    rcases le_total i j with hij | hij
    · exact key i j x y h hi hj hx hy hij hxy
    · obtain ⟨t, u, v, h1, h2⟩ := key j i y x (by omega) hj hi hy hx hij hxy.symm
      exact ⟨t, v, u, h2, h1⟩

lemma prim_root {b t u : ℕ} (hb : IsPrimitiveBase b) (h : b = t ^ u) : b = t := by
  have hb2 := hb.1
  have ht : 2 ≤ t := by
    by_contra hlt
    have h01 : t = 0 ∨ t = 1 := by omega
    rcases h01 with rfl | rfl
    · rcases Nat.eq_zero_or_pos u with rfl | hu
      · simp at h; omega
      · rw [zero_pow (by omega)] at h; omega
    · simp at h; omega
  have hu : u = 1 := by
    by_contra hne
    rcases Nat.lt_or_ge u 2 with h2 | h2
    · have hu0 : u = 0 := by omega
      subst hu0
      simp at h
      omega
    · exact hb.2 t u ht h2 h.symm
  subst hu
  simpa using h

lemma prim_eq {b c i j : ℕ} (hb : IsPrimitiveBase b) (hc : IsPrimitiveBase c) (hi : 0 < i)
    (hj : 0 < j) (h : b ^ i = c ^ j) : b = c := by
  have hb2 := hb.1
  have hc2 := hc.1
  obtain ⟨t, u, v, hbt, hct⟩ :=
    common_root (i + j) i j b c le_rfl hi hj (by omega) (by omega) h
  exact (prim_root hb hbt).trans (prim_root hc hct).symm

lemma exists_base : ∀ d : ℕ, 2 ≤ d →
    ∃ b j, IsPrimitiveBase b ∧ 0 < j ∧ b ≤ d ∧ d = b ^ j := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    by_cases hp : IsPrimitiveBase d
    · exact ⟨d, 1, hp, one_pos, le_rfl, (pow_one d).symm⟩
    · have hex : ∃ a k, 2 ≤ a ∧ 2 ≤ k ∧ a ^ k = d := by
        unfold IsPrimitiveBase at hp
        push_neg at hp
        exact hp hd
      obtain ⟨a, k, ha, hk, hak⟩ := hex
      have hlt : a < a ^ k := by
        calc a = a ^ 1 := (pow_one a).symm
          _ < a ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      obtain ⟨b, j, hb, hj, hba, haj⟩ := ih a (by omega) ha
      refine ⟨b, j * k, hb, Nat.mul_pos hj (by omega), by omega, ?_⟩
      rw [pow_mul, ← haj, hak]

lemma prod_map_pow_eq (a : ℕ) (s : Multiset ℕ) :
    (s.map (fun j => a ^ j)).prod = a ^ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih => simp [pow_add, ih]

lemma prod_formula (m : ℕ) [Fintype (Base m)] (P : Base m → Multiset ℕ) :
    (∑ b : Base m, (P b).map (fun j => b.val.val ^ j)).prod =
      ∏ b : Base m, b.val.val ^ (P b).sum := by
  rw [Multiset.prod_sum]
  exact Finset.prod_congr rfl fun b _ => prod_map_pow_eq _ _

lemma parts_eq (m : ℕ) [Fintype (Base m)] (P Q : Base m → Multiset ℕ)
    (hP : ∀ b, ∀ i ∈ P b, 0 < i) (hQ : ∀ b, ∀ i ∈ Q b, 0 < i)
    (h : ∑ b : Base m, (P b).map (fun j => b.val.val ^ j) =
      ∑ b : Base m, (Q b).map (fun j => b.val.val ^ j)) :
    P = Q := by
  classical
  have key : ∀ (R : Base m → Multiset ℕ), (∀ b, ∀ i ∈ R b, 0 < i) →
      ∀ (c : Base m) (j : ℕ), 0 < j →
      Multiset.count (c.val.val ^ j) (∑ b : Base m, (R b).map (fun j => b.val.val ^ j)) =
        Multiset.count j (R c) := by
    intro R hR c j hj
    rw [Multiset.count_sum', Finset.sum_eq_single c]
    · exact Multiset.count_map_eq_count' _ _ (Nat.pow_right_injective c.property.1) j
    · intro b _ hbc
      apply Multiset.count_eq_zero_of_notMem
      intro hmem
      rw [Multiset.mem_map] at hmem
      obtain ⟨i, hi, hij⟩ := hmem
      apply hbc
      apply Subtype.ext
      apply Fin.ext
      exact prim_eq b.property c.property (hR b i hi) hj hij
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  funext c
  ext j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hp0 : Multiset.count 0 (P c) = 0 :=
      Multiset.count_eq_zero_of_notMem (fun h0 => absurd (hP c 0 h0) (lt_irrefl 0))
    have hq0 : Multiset.count 0 (Q c) = 0 :=
      Multiset.count_eq_zero_of_notMem (fun h0 => absurd (hQ c 0 h0) (lt_irrefl 0))
    rw [hp0, hq0]
  · rw [← key P hP c j hj, ← key Q hQ c j hj, h]

lemma exists_parts (m : ℕ) (hm : 1 ≤ m) [Fintype (Base m)] (s : Multiset ℕ)
    (hs : ∀ d ∈ s, 2 ≤ d) (hprod : s.prod = m) :
    ∃ P : Base m → Multiset ℕ, (∀ b, ∀ i ∈ P b, 0 < i) ∧
      ∑ b : Base m, (P b).map (fun j => b.val.val ^ j) = s := by
  classical
  refine ⟨fun b => (s.filter (fun d => b.val.val ^ Nat.log b.val.val d = d)).map
    (Nat.log b.val.val), fun b i hi => ?_, ?_⟩
  · simp only [Multiset.mem_map, Multiset.mem_filter] at hi
    obtain ⟨d, ⟨hd, hpow⟩, rfl⟩ := hi
    by_contra h0
    have h00 : Nat.log b.val.val d = 0 := by omega
    have hd2 := hs d hd
    rw [h00, pow_zero] at hpow
    omega
  · have hmap : ∀ b : Base m,
        ((s.filter (fun d => b.val.val ^ Nat.log b.val.val d = d)).map
          (Nat.log b.val.val)).map (fun j => b.val.val ^ j) =
        s.filter (fun d => b.val.val ^ Nat.log b.val.val d = d) := by
      intro b
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (s.filter _)]
      apply Multiset.map_congr rfl
      intro d hd
      exact (Multiset.mem_filter.mp hd).2
    simp only [hmap]
    ext d
    rw [Multiset.count_sum']
    simp only [Multiset.count_filter]
    by_cases hd : d ∈ s
    · have hd2 := hs d hd
      have hdm : d ≤ m := Nat.le_of_dvd (by omega) (hprod ▸ Multiset.dvd_prod hd)
      obtain ⟨b0, j, hb0, hj, hb0d, hdj⟩ := exists_base d hd2
      obtain ⟨c, hc⟩ : ∃ c : Base m, c.val.val = b0 := ⟨⟨⟨b0, by omega⟩, hb0⟩, rfl⟩
      rw [Finset.sum_eq_single c]
      · rw [if_pos]
        rw [hc, hdj, Nat.log_pow hb0.1]
      · intro b _ hbc
        rw [if_neg]
        intro hb
        apply hbc
        apply Subtype.ext
        apply Fin.ext
        rw [hc]
        have hlog : 0 < Nat.log b.val.val d := by
          by_contra h0
          have h00 : Nat.log b.val.val d = 0 := by omega
          rw [h00, pow_zero] at hb
          omega
        exact prim_eq b.property hb0 hlog hj (hb.trans hdj)
      · intro hc'
        exact absurd (Finset.mem_univ c) hc'
    · rw [Multiset.count_eq_zero_of_notMem hd]
      simp

end Aux459063

open Aux459063 OMA.S_mo_459063

theorem OMA.solution : type_of% @OMA.S_mo_459063.main := by
  classical
  intro m hm
  have hmem : ∀ x : (Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val),
      (∀ d ∈ ∑ b : Base m, ((x.2 b).parts.map (fun j => b.val.val ^ j)), 2 ≤ d) ∧
      (∑ b : Base m, ((x.2 b).parts.map (fun j => b.val.val ^ j))).prod = m := by
    intro x
    constructor
    · intro d hd
      rw [Multiset.mem_sum] at hd
      obtain ⟨b, _, hd⟩ := hd
      rw [Multiset.mem_map] at hd
      obtain ⟨j, hj, rfl⟩ := hd
      have hj0 := (x.2 b).parts_pos hj
      have hb2 := b.property.1
      calc 2 ≤ b.val.val := hb2
        _ = b.val.val ^ 1 := (pow_one _).symm
        _ ≤ b.val.val ^ j := Nat.pow_le_pow_right (by omega) hj0
    · rw [prod_formula m (fun b => (x.2 b).parts)]
      have h := x.1.property
      have h2 : ∀ b : Base m, (x.2 b).parts.sum = (x.1.val b).val :=
        fun b => (x.2 b).parts_sum
      simp only [h2]
      exact h
  let F : (Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val) → Factorizations m :=
    fun x => ⟨∑ b : Base m, ((x.2 b).parts.map (fun j => b.val.val ^ j)), hmem x⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨e, l⟩ ⟨e', l'⟩ h
      have h1 : (∑ b : Base m, ((l b).parts.map (fun j => b.val.val ^ j))) =
          ∑ b : Base m, ((l' b).parts.map (fun j => b.val.val ^ j)) :=
        congrArg Subtype.val h
      have h2 := parts_eq m (fun b => (l b).parts) (fun b => (l' b).parts)
        (fun b i hi => (l b).parts_pos hi) (fun b i hi => (l' b).parts_pos hi) h1
      have h3 : ∀ b, (l b).parts = (l' b).parts := fun b => congrFun h2 b
      have he : e = e' := by
        apply Subtype.ext
        funext b
        apply Fin.ext
        exact ((l b).parts_sum.symm.trans (congrArg Multiset.sum (h3 b))).trans (l' b).parts_sum
      subst he
      congr 1
      funext b
      exact Nat.Partition.ext (h3 b)
    · rintro ⟨s, hs, hprod⟩
      obtain ⟨P, hP, hsum⟩ := exists_parts m hm s hs hprod
      have hpr : ∏ b : Base m, b.val.val ^ (P b).sum = m := by
        rw [← prod_formula, hsum, hprod]
      have hbound : ∀ b : Base m, (P b).sum < m + 1 := by
        intro b
        have hdvd : b.val.val ^ (P b).sum ∣ ∏ b : Base m, b.val.val ^ (P b).sum :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
        rw [hpr] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        have hlt := Nat.lt_pow_self (n := (P b).sum) b.property.1
        omega
      refine ⟨⟨⟨fun b => ⟨(P b).sum, hbound b⟩, hpr⟩,
        fun b => ⟨P b, fun hi => hP b _ hi, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      exact hsum
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Nat.card_eq_fintype_card]
