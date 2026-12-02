import OMAStatements.S_mo_314446
namespace OMA.P_mo_314446
open CategoryTheory groupCohomology
abbrev G := Equiv.Perm (Fin 3)
abbrev H := Multiplicative (ZMod 3)
def dZ {M : Type} [Group M] (n : ℕ) (f : (Fin n → M) → ℤ) : (Fin (n + 1) → M) → ℤ :=
  fun g => f (fun i => g i.succ) + ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) * f (Fin.contractNth j (· * ·) g)
lemma d_trivial_G_apply {n : ℕ} (f : (Fin n → G) → ℤ) (g : Fin (n + 1) → G) : (inhomogeneousCochains.d (Rep.trivial ℤ G ℤ) n f) g = dZ n f g := by rw [inhomogeneousCochains.d_hom_apply]; rfl
lemma dZ_comp_finCongr {M : Type} [Group M] {m n : ℕ} (h : m = n) (f : (Fin n → M) → ℤ) (v : Fin (m + 1) → M) : dZ m (fun w => f (w ∘ finCongr h.symm)) v = dZ n f (v ∘ finCongr (by omega)) := by subst h; rfl
def u2 : (Fin 2 → H) → ℤ := fun v => ((v 0).toAdd.val + (v 1).toAdd.val) / 3
lemma u2_cocycle : dZ 2 u2 = 0 := by ext v; simp only [dZ, u2, Pi.zero_apply]; revert v; decide
def cup {M : Type} {p q : ℕ} (f : (Fin p → M) → ℤ) (g : (Fin q → M) → ℤ) : (Fin (p + q) → M) → ℤ := fun v => f (fun i => v (Fin.castAdd q i)) * g (fun j => v (Fin.natAdd p j))
lemma dZ_cup {M : Type} [Group M] {p q : ℕ} (f : (Fin p → M) → ℤ) (g : (Fin q → M) → ℤ) :
    dZ (p + q) (cup f g) = fun v => cup (dZ p f) g (v ∘ finCongr (by omega)) +
      (-1 : ℤ) ^ p * cup f (dZ q g) (v ∘ finCongr (by omega)) := by
  ext v; simp only [dZ, cup, Function.comp_apply]
  let vL : Fin (p + 1) → M := fun i => v ⟨i.val, by omega⟩
  let vR : Fin (q + 1) → M := fun j => v ⟨p + j.val, by omega⟩
  let e : Fin p ⊕ Fin (q + 1) ≃ Fin (p + q + 1) := finSumFinEquiv.trans (finCongr (by omega))
  have hsum : (∑ j : Fin (p + q + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) *
      (f (fun i => Fin.contractNth j (· * ·) v (Fin.castAdd q i)) *
        g (fun k => Fin.contractNth j (· * ·) v (Fin.natAdd p k)))) =
      (∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) * (f (Fin.contractNth j.castSucc (· * ·) vL) * g (fun k => vR k.succ))) +
      (-1 : ℤ) ^ p * ∑ j : Fin (q + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) *
        (f (fun i => vL i.castSucc) * g (Fin.contractNth j (· * ·) vR)) := by
    rw [← e.sum_comp, Fintype.sum_sum_type]; congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_; have hj : (e (Sum.inl j) : ℕ) = j.val := by simp [e]
      rw [hj]; refine congrArg ((-1 : ℤ) ^ ((j : ℕ) + 1) * ·) (congrArg₂ (· * ·) (congrArg f ?_) (congrArg g ?_))
      · ext i; rcases Nat.lt_trichotomy i.val j.val with hik | hieq | hgt
        · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp [hj, hik]), Fin.contractNth_apply_of_lt _ _ _ _ hik]; rfl
        · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp [hj, hieq]), Fin.contractNth_apply_of_eq _ _ _ _ hieq]; rfl
        · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp [hj, hgt]), Fin.contractNth_apply_of_gt _ _ _ _ hgt]; rfl
      · ext k; rw [Fin.contractNth_apply_of_gt _ _ _ _ (by rw [hj]; simp; omega)]; rfl
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; have hj : (e (Sum.inr j) : ℕ) = p + j.val := by simp [e]
      rw [hj, show (-1 : ℤ) ^ (p + j.val + 1) = (-1 : ℤ) ^ p * (-1 : ℤ) ^ (j.val + 1) by
        rw [show p + j.val + 1 = p + (j.val + 1) by omega, pow_add], mul_assoc]
      refine congrArg (fun x => (-1 : ℤ) ^ p * ((-1 : ℤ) ^ ((j : ℕ) + 1) * x))
        (congrArg₂ (· * ·) (congrArg f ?_) (congrArg g ?_))
      · ext i; rw [Fin.contractNth_apply_of_lt _ _ _ _ (by rw [hj]; simp; omega)]; rfl
      · ext k; rcases Nat.lt_trichotomy k.val j.val with hkl | hkeq | hgt
        · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp [hj]; omega), Fin.contractNth_apply_of_lt _ _ _ _ hkl]; rfl
        · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp [hj]; omega), Fin.contractNth_apply_of_eq _ _ _ _ hkeq]; rfl
        · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp [hj]; omega), Fin.contractNth_apply_of_gt _ _ _ _ hgt]; rfl
  have hfirst : f (fun i => v (Fin.castAdd q i).succ) * g (fun j => v (Fin.natAdd p j).succ) =
      f (fun i => vL i.succ) * g (fun k => vR k.succ) := by congr 1
  have hlast : Fin.contractNth (Fin.last p) (· * ·) vL = fun i => vL i.castSucc := by ext i; rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
  have hcancel : (dZ p f vL) * g (fun k => vR k.succ) + (-1 : ℤ) ^ p * (f (fun i => vL i.castSucc) * dZ q g vR) =
      f (fun i => vL i.succ) * g (fun k => vR k.succ) +
      ((∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) * (f (Fin.contractNth j.castSucc (· * ·) vL) * g (fun k => vR k.succ))) +
      (-1 : ℤ) ^ p * ∑ j : Fin (q + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) * (f (fun i => vL i.castSucc) * g (Fin.contractNth j (· * ·) vR))) := by
    rw [dZ]; nth_rw 1 [Fin.sum_univ_castSucc]; rw [dZ]
    simp only [Fin.val_last, Fin.val_castSucc, hlast, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    simp_rw [mul_assoc, mul_left_comm ((-1 : ℤ) ^ p), mul_left_comm (f fun i => vL i.castSucc)]
    have h0 : (-1 : ℤ) ^ (p + 1) * (f (fun i => vL i.castSucc) * g (fun k => vR k.succ)) +
        (-1 : ℤ) ^ p * (f (fun i => vL i.castSucc) * g (fun i => vR i.succ)) = 0 := by rw [pow_succ]; ring
    have h1 : (f fun i => vL i.castSucc) * ((-1 : ℤ) ^ (p + 1) * g fun k => vR k.succ) =
        (-1 : ℤ) ^ (p + 1) * (f (fun i => vL i.castSucc) * g (fun k => vR k.succ)) := by ring
    have h2 : (f fun i => vL i.castSucc) * ((-1 : ℤ) ^ p * g fun i => vR i.succ) =
        (-1 : ℤ) ^ p * (f (fun i => vL i.castSucc) * g (fun i => vR i.succ)) := by ring
    linear_combination h0 - h1 - h2
  have hL : (fun i : Fin (p + 1) => v (finCongr (by omega) (Fin.castAdd q i))) = vL := rfl
  have hR1 : (fun j : Fin q => v (finCongr (by omega) (Fin.natAdd (p + 1) j))) = fun k => vR k.succ := by ext k; dsimp [vR]; congr 1; ext; simp; omega
  have hL2 : (fun i : Fin p => v (finCongr (by omega) (Fin.castAdd (q + 1) i))) = fun i => vL i.castSucc := rfl
  have hR2 : (fun j : Fin (q + 1) => v (finCongr (by omega) (Fin.natAdd p j))) = vR := rfl
  conv_lhs => rw [hfirst, hsum, ← hcancel]
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) (congrArg (dZ p f) hL.symm) (congrArg g hR1.symm))
    (congrArg ((-1 : ℤ) ^ p * ·) (congrArg₂ (· * ·) (congrArg f hL2.symm) (congrArg (dZ q g) hR2.symm)))
def cupPow {M : Type} (f : (Fin 2 → M) → ℤ) : (m : ℕ) → (Fin (2 * m) → M) → ℤ
  | 0 => fun _ => 1
  | m + 1 => fun v => cup (cupPow f m) f (v ∘ finCongr (by omega))
lemma cupPow_cocycle {M : Type} [Group M] (f : (Fin 2 → M) → ℤ) (hf : dZ 2 f = 0) :
    ∀ m : ℕ, dZ (2 * m) (cupPow f m) = 0 := by
  intro m; induction m with
  | zero => ext v; simp [dZ, cupPow]
  | succ m ih => ext v; dsimp [cupPow]; rw [dZ_comp_finCongr (by omega) (cup (cupPow f m) f) v, dZ_cup]; simp [ih, hf, cup]
def cosetRep (r : ℤˣ) : G := if r = 1 then 1 else Equiv.swap 0 1
lemma sign_injective_range (i : H →* G) (hi : Function.Injective i) : ∀ g : G, Equiv.Perm.sign g = 1 ↔ g ∈ i.range := by
  have hsub : i.range ≤ Equiv.Perm.sign.ker := by
    rintro _ ⟨x, rfl⟩
    have hx3 : x ^ 3 = 1 := by revert x; decide
    have h1 : (Equiv.Perm.sign (i x)) ^ 3 = 1 := by rw [← map_pow, ← i.map_pow, hx3, map_one, map_one]
    have h2 : (Equiv.Perm.sign (i x)) ^ 2 = 1 := Int.units_sq _
    rw [pow_succ, h2, one_mul] at h1; exact h1
  have hcard : Nat.card i.range = 3 := by
    change Nat.card (Set.range i) = 3; rw [Nat.card_congr (Equiv.ofInjective i hi).symm, Nat.card_eq_fintype_card]; decide
  have hker : Nat.card (Equiv.Perm.sign (α := Fin 3)).ker = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have heq : i.range = Equiv.Perm.sign.ker := Subgroup.eq_of_le_of_card_ge hsub (by rw [hcard, hker])
  intro g; change g ∈ Equiv.Perm.sign.ker ↔ g ∈ i.range; rw [heq]
lemma cosetRep_sign (r : ℤˣ) : Equiv.Perm.sign (cosetRep r) = r := by rcases Int.units_eq_one_or r with rfl | rfl <;> simp [cosetRep]
lemma swap_conj_ker (g : G) (hg : Equiv.Perm.sign g = 1) : Equiv.swap 0 1 * g * (Equiv.swap 0 1)⁻¹ = g⁻¹ := by revert g hg; decide
lemma sign_coset_aux (r : ℤˣ) (g : G) : Equiv.Perm.sign (cosetRep r * g * (cosetRep (r * Equiv.Perm.sign g))⁻¹) = 1 := by
  rw [map_mul, map_mul, map_inv, cosetRep_sign, cosetRep_sign]
  rcases Int.units_eq_one_or r with rfl | rfl <;> rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;> simp [hg]
noncomputable def hMap (i : H →* G) (hi : Function.Injective i) (r : ℤˣ) (g : G) : H :=
  Classical.choose ((sign_injective_range i hi _).mp (sign_coset_aux r g))
lemma i_hMap (i : H →* G) (hi : Function.Injective i) (r : ℤˣ) (g : G) :
    i (hMap i hi r g) = cosetRep r * g * (cosetRep (r * Equiv.Perm.sign g))⁻¹ :=
  Classical.choose_spec ((sign_injective_range i hi _).mp (sign_coset_aux r g))
lemma hMap_mul (i : H →* G) (hi : Function.Injective i) (r : ℤˣ) (g₁ g₂ : G) :
    hMap i hi r (g₁ * g₂) = hMap i hi r g₁ * hMap i hi (r * Equiv.Perm.sign g₁) g₂ := by
  apply hi; rw [map_mul, i_hMap, i_hMap, i_hMap, map_mul, ← mul_assoc]; group
lemma hMap_one_i (i : H →* G) (hi : Function.Injective i) (x : H) : hMap i hi 1 (i x) = x := by
  apply hi; rw [i_hMap]; have hx : Equiv.Perm.sign (i x) = 1 := (sign_injective_range i hi _).mpr ⟨x, rfl⟩; simp [cosetRep, hx]
lemma hMap_neg_one_i (i : H →* G) (hi : Function.Injective i) (x : H) : hMap i hi (-1) (i x) = x⁻¹ := by
  apply hi; rw [i_hMap, map_inv]; have hx : Equiv.Perm.sign (i x) = 1 := (sign_injective_range i hi _).mpr ⟨x, rfl⟩
  simp only [cosetRep, hx, mul_one, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte]; exact swap_conj_ker (i x) hx
noncomputable def cores (i : H →* G) (hi : Function.Injective i) {n : ℕ} (c : (Fin n → H) → ℤ) (v : Fin n → G) : ℤ :=
  ∑ r : ℤˣ, c (fun j => hMap i hi (r * ∏ k : Fin n with k < j, Equiv.Perm.sign (v k)) (v j))
lemma prod_sign_lt_succ {n : ℕ} (v : Fin (n + 1) → G) (j : Fin n) :
    Equiv.Perm.sign (v 0) * (∏ k : Fin n with k < j, Equiv.Perm.sign (v k.succ)) =
      ∏ k : Fin (n + 1) with k < j.succ, Equiv.Perm.sign (v k) := by
  have hsplit : (Finset.univ.filter (fun k : Fin (n + 1) => k < j.succ)) =
      insert 0 ((Finset.univ.filter (fun k : Fin n => k < j)).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext k; cases k using Fin.cases with | zero => simp [Fin.succ_pos] | succ k => simp [Fin.succ_lt_succ_iff]
  rw [hsplit, Finset.prod_insert (by simp), Finset.prod_map]; rfl
lemma prod_sign_contractNth_lt {n : ℕ} (j : Fin (n + 1)) (v : Fin (n + 1) → G) :
    ∀ k : ℕ, k < n → k ≤ j →
      (∏ l : Fin n with l.val < k, Equiv.Perm.sign (Fin.contractNth j (· * ·) v l)) =
        ∏ m : Fin (n + 1) with m.val < k, Equiv.Perm.sign (v m) := by
  intro k; induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro hk hkj
    have hs1 : Finset.univ.filter (fun l : Fin n => l.val < k + 1) =
        insert ⟨k, by omega⟩ (Finset.univ.filter (fun l : Fin n => l.val < k)) := by ext l; simp [Fin.ext_iff]; omega
    have hs2 : Finset.univ.filter (fun m : Fin (n + 1) => m.val < k + 1) =
        insert ⟨k, by omega⟩ (Finset.univ.filter (fun m : Fin (n + 1) => m.val < k)) := by ext m; simp [Fin.ext_iff]; omega
    rw [hs1, hs2, Finset.prod_insert (by simp), Finset.prod_insert (by simp), ih (by omega) (by omega)]
    congr 1; rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]; rfl
lemma prod_sign_contractNth_gt {n : ℕ} (j : Fin (n + 1)) (v : Fin (n + 1) → G) :
    ∀ k : ℕ, k < n → (j : ℕ) < k →
      (∏ l : Fin n with l.val < k, Equiv.Perm.sign (Fin.contractNth j (· * ·) v l)) =
        ∏ m : Fin (n + 1) with m.val < k + 1, Equiv.Perm.sign (v m) := by
  intro k; induction k with
  | zero => intro _ hjk; omega
  | succ k ih =>
    intro hk hjk
    have hs1 : Finset.univ.filter (fun l : Fin n => l.val < k + 1) =
        insert ⟨k, by omega⟩ (Finset.univ.filter (fun l : Fin n => l.val < k)) := by ext l; simp [Fin.ext_iff]; omega
    rw [hs1, Finset.prod_insert (by simp)]
    by_cases heq : k = j.val
    · rw [prod_sign_contractNth_lt j v k (by omega) (by omega), Fin.contractNth_apply_of_eq _ _ _ _ (by simp [heq]), map_mul]
      have hs2 : Finset.univ.filter (fun m : Fin (n + 1) => m.val < k + 2) =
          insert ⟨k + 1, by omega⟩ (insert ⟨k, by omega⟩ (Finset.univ.filter (fun m : Fin (n + 1) => m.val < k))) := by
        ext m; simp [Fin.ext_iff]; omega
      rw [hs2, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      simp only [Fin.castSucc_mk, Fin.succ_mk]; rw [mul_assoc, mul_left_comm (Equiv.Perm.sign (v ⟨k, by omega⟩))]
    · have hgt : (j : ℕ) < k := by omega
      rw [ih (by omega) hgt, Fin.contractNth_apply_of_gt _ _ _ _ (by simp [hgt])]
      have hs2 : Finset.univ.filter (fun m : Fin (n + 1) => m.val < k + 2) =
          insert ⟨k + 1, by omega⟩ (Finset.univ.filter (fun m : Fin (n + 1) => m.val < k + 1)) := by
        ext m; simp [Fin.ext_iff]; omega
      rw [hs2, Finset.prod_insert (by simp)]; rfl
lemma dZ_cores (i : H →* G) (hi : Function.Injective i) {n : ℕ} (c : (Fin n → H) → ℤ) :
    dZ n (cores i hi c) = cores i hi (dZ n c) := by
  ext v; simp only [dZ, cores]
  have h1 : (∑ r : ℤˣ, c (fun j : Fin n => hMap i hi
      (r * ∏ k : Fin (n + 1) with k < j.succ, Equiv.Perm.sign (v k)) (v j.succ))) =
      ∑ r : ℤˣ, c (fun j : Fin n => hMap i hi (r * ∏ k : Fin n with k < j, Equiv.Perm.sign (v k.succ)) (v j.succ)) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.Perm.sign (v 0))) _ _ fun r => ?_; congr 1; ext j
    have hmul : (Equiv.mulRight (Equiv.Perm.sign (v 0))) r = r * Equiv.Perm.sign (v 0) := rfl
    rw [hmul, mul_assoc, prod_sign_lt_succ]
  rw [← h1]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_; congr 1; refine Finset.sum_congr rfl fun j _ => ?_; congr 2; ext k
  rcases Nat.lt_trichotomy k.val j.val with hkl | hkeq | hgt
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hkl, Fin.contractNth_apply_of_lt _ _ _ _ hkl]
    have hp : (∏ l : Fin n with l < k, Equiv.Perm.sign (j.contractNth (· * ·) v l)) =
        ∏ m : Fin (n + 1) with m < k.castSucc, Equiv.Perm.sign (v m) := by
      convert prod_sign_contractNth_lt j v k.val k.isLt (by omega) using 2 <;>
        · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc]
    rw [hp]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ hkeq, Fin.contractNth_apply_of_eq _ _ _ _ hkeq, hMap_mul]
    have hp1 : (∏ l : Fin n with l < k, Equiv.Perm.sign (j.contractNth (· * ·) v l)) =
        ∏ m : Fin (n + 1) with m < k.castSucc, Equiv.Perm.sign (v m) := by
      convert prod_sign_contractNth_lt j v k.val k.isLt (by omega) using 2 <;>
        · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc]
    have hp2 : (∏ m : Fin (n + 1) with m < k.succ, Equiv.Perm.sign (v m)) =
        (∏ m : Fin (n + 1) with m < k.castSucc, Equiv.Perm.sign (v m)) * Equiv.Perm.sign (v k.castSucc) := by
      have hs : Finset.univ.filter (fun m : Fin (n + 1) => m < k.succ) =
          insert k.castSucc (Finset.univ.filter (fun m : Fin (n + 1) => m < k.castSucc)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      rw [hs, Finset.prod_insert (by simp [Fin.lt_def]), mul_comm]
    rw [hp1, hp2, ← mul_assoc]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hgt, Fin.contractNth_apply_of_gt _ _ _ _ hgt]
    have hp : (∏ l : Fin n with l < k, Equiv.Perm.sign (j.contractNth (· * ·) v l)) =
        ∏ m : Fin (n + 1) with m < k.succ, Equiv.Perm.sign (v m) := by
      convert prod_sign_contractNth_gt j v k.val k.isLt hgt using 2 <;>
        · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_succ]
    rw [hp]
lemma cores_comp_i (i : H →* G) (hi : Function.Injective i) {n : ℕ} (c : (Fin n → H) → ℤ) (w : Fin n → H) :
    cores i hi c (i ∘ w) = c w + c (fun j => (w j)⁻¹) := by
  have hsign : ∀ k, Equiv.Perm.sign (i (w k)) = 1 := fun k => (sign_injective_range i hi _).mpr ⟨w k, rfl⟩
  simp only [cores, Function.comp_apply, hsign, Finset.prod_const_one, mul_one]
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} by decide, Finset.sum_pair (by decide)]; simp [hMap_one_i, hMap_neg_one_i]
def altVec (m : ℕ) (a : Fin m → H) : Fin (2 * m) → H := fun j => if h : j.val % 2 = 0 then a ⟨j.val / 2, by omega⟩ else Multiplicative.ofAdd 1
def Φ (m : ℕ) (c : (Fin (2 * m) → H) → ℤ) : ℤ := ∑ a : Fin m → H, c (altVec m a)
lemma Φ_u2 : Φ 1 u2 = 1 := by decide
lemma Φ_u2_inv : Φ 1 (fun v => u2 (fun j => (v j)⁻¹)) = 2 := by decide
def splitPairEquiv (m₁ m₂ : ℕ) : (Fin m₁ → H) × (Fin m₂ → H) ≃ (Fin (m₁ + m₂) → H) where
  toFun p i := if hi : i.val < m₁ then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - m₁, by omega⟩
  invFun f := (fun i => f ⟨i.val, by omega⟩, fun j => f ⟨m₁ + j.val, by omega⟩)
  left_inv p := by ext i <;> simp [i.isLt]
  right_inv f := funext fun i => by dsimp; split_ifs with hi <;> [rfl; exact congrArg f (Fin.ext (by dsimp; omega))]
lemma Φ_cup {m₁ m₂ : ℕ} (c₁ : (Fin (2 * m₁) → H) → ℤ) (c₂ : (Fin (2 * m₂) → H) → ℤ) :
    Φ (m₁ + m₂) (fun v => cup c₁ c₂ (v ∘ finCongr (by omega))) = Φ m₁ c₁ * Φ m₂ c₂ := by
  simp only [Φ, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (splitPairEquiv m₁ m₂) _ _ fun p => ?_).symm; simp only [cup, Function.comp_apply]; congr 1
  · congr 1; ext i; have hc : ((finCongr (by omega) (Fin.castAdd (2 * m₂) i) : Fin (2 * (m₁ + m₂))) : ℕ) = i.val := rfl
    simp only [altVec, splitPairEquiv, Equiv.coe_fn_mk, hc]
    by_cases hi : i.val % 2 = 0 <;> [rw [dif_pos hi, dif_pos hi, dif_pos (by have := i.isLt; omega)]; rw [dif_neg hi, dif_neg hi]]
  · congr 1; ext j; have hn : ((finCongr (by omega) (Fin.natAdd (2 * m₁) j) : Fin (2 * (m₁ + m₂))) : ℕ) = 2 * m₁ + j.val := rfl
    simp only [altVec, splitPairEquiv, Equiv.coe_fn_mk, hn]
    by_cases hj : j.val % 2 = 0
    · rw [dif_pos hj, dif_pos (by omega), dif_neg (by omega)]; exact congrArg p.2 (Fin.ext (by simp; omega))
    · rw [dif_neg hj, dif_neg (by omega)]
lemma Φ_cupPow_u2 (m : ℕ) : Φ m (cupPow u2 m) = 1 := by induction m with | zero => simp [Φ, cupPow] | succ m ih => simp only [cupPow, Φ_cup, ih, Φ_u2, mul_one]
lemma Φ_cupPow_u2_inv (m : ℕ) : Φ m (fun v => cupPow u2 m (fun j => (v j)⁻¹)) = 2 ^ m := by
  induction m with | zero => simp [Φ, cupPow] | succ m ih =>
    change Φ (m + 1) (fun v => cup (fun w => cupPow u2 m (fun j => (w j)⁻¹)) (fun w => u2 (fun j => (w j)⁻¹)) (v ∘ finCongr (by omega))) = _
    rw [Φ_cup, ih, Φ_u2_inv, pow_succ]
lemma Φ_dZ_mod3 (m : ℕ) (b : (Fin (2 * m + 1) → H) → ℤ) :
    (3 : ℤ) ∣ Φ (m + 1) (fun v => dZ (2 * m + 1) b (v ∘ finCongr (by omega))) := by
  simp only [Φ, dZ, Function.comp_apply, Finset.sum_add_distrib]
  let consEquiv : H × (Fin m → H) ≃ (Fin (m + 1) → H) :=
    { toFun := fun p => Fin.cases p.1 p.2, invFun := fun a => (a 0, Fin.tail a),
      left_inv := fun _ => by ext <;> rfl, right_inv := fun _ => by ext i; cases i using Fin.cases <;> rfl }
  have hfirst_eq : (∑ a : Fin (m + 1) → H, b (fun i => altVec (m + 1) a ((finCongr (by omega)) i.succ))) =
      (3 : ℤ) * ∑ t : Fin m → H, b (fun i =>
        if h : i.val % 2 = 1 then t ⟨(i.val + 1) / 2 - 1, by have := i.isLt; omega⟩ else Multiplicative.ofAdd 1) := by
    rw [← consEquiv.sum_comp, Fintype.sum_prod_type]
    have hindep : ∀ (x : H) (t : Fin m → H),
        (fun i : Fin (2 * m + 1) => altVec (m + 1) (consEquiv (x, t)) ((finCongr (by omega)) i.succ)) =
        fun i => if h : i.val % 2 = 1 then t ⟨(i.val + 1) / 2 - 1, by have := i.isLt; omega⟩ else Multiplicative.ofAdd 1 := by
      intro x t; ext i; have hcast : ((finCongr (by omega) i.succ : Fin (2 * m + 2)) : ℕ) = i.val + 1 := rfl
      simp only [altVec, hcast]; by_cases hi : i.val % 2 = 1
      · rw [dif_pos (by omega), dif_pos hi, show (⟨(i.val + 1) / 2, by have := i.isLt; omega⟩ : Fin (m + 1)) =
            Fin.succ ⟨(i.val + 1) / 2 - 1, by have := i.isLt; omega⟩ by ext; simp; omega]; rfl
      · rw [dif_neg (by omega), dif_neg hi]
    simp_rw [hindep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show (Fintype.card H : ℤ) = 3 by decide]
  have hsecond_zero : (∑ a : Fin (m + 1) → H, ∑ j : Fin (2 * m + 2),
      (-1 : ℤ) ^ ((j : ℕ) + 1) * b (j.contractNth (· * ·) (altVec (m + 1) a ∘ finCongr (by omega)))) = 0 := by
    rw [Finset.sum_comm]
    let eJ : Fin (m + 1) × Fin 2 ≃ Fin (2 * m + 2) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩, invFun := fun j => (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩),
        left_inv := fun _ => by ext <;> simp <;> omega, right_inv := fun _ => by ext; simp; omega }
    rw [← eJ.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun r _ => ?_; rw [Fin.sum_univ_two]
    let g1 : H := Multiplicative.ofAdd 1
    have hsgn0 : (-1 : ℤ) ^ ((eJ (r, 0) : ℕ) + 1) = -1 := by
      change (-1 : ℤ) ^ (2 * r.val + 0 + 1) = -1; rw [add_zero, pow_add, pow_mul]; norm_num
    have hsgn1 : (-1 : ℤ) ^ ((eJ (r, 1) : ℕ) + 1) = 1 := by
      change (-1 : ℤ) ^ (2 * r.val + 1 + 1) = 1; rw [show 2 * r.val + 1 + 1 = 2 * (r.val + 1) by omega, pow_mul]; norm_num
    simp only [hsgn0, hsgn1, neg_one_mul, one_mul, Finset.sum_neg_distrib]; rw [neg_add_eq_zero]
    let upd0 : (Fin (m + 1) → H) ≃ (Fin (m + 1) → H) :=
      { toFun := fun a => Function.update a r (a r * g1⁻¹), invFun := fun a => Function.update a r (a r * g1),
        left_inv := fun a => by ext k; by_cases hk : k = r <;> simp [hk, mul_assoc],
        right_inv := fun a => by ext k; by_cases hk : k = r <;> simp [hk, mul_assoc] }
    rw [← upd0.sum_comp]
    have hc : ∀ x : Fin (2 * m + 1), ((finCongr (by omega) x.castSucc : Fin (2 * m + 2)) : ℕ) = x.val := fun _ => rfl
    have hs : ∀ x : Fin (2 * m + 1), ((finCongr (by omega) x.succ : Fin (2 * m + 2)) : ℕ) = x.val + 1 := fun _ => rfl
    by_cases hrm : r.val < m
    · let r' : Fin (m + 1) := ⟨r.val + 1, by omega⟩; have hrr' : r ≠ r' := Fin.ne_of_val_ne (by simp [r'])
      let upd1 : (Fin (m + 1) → H) ≃ (Fin (m + 1) → H) :=
        { toFun := fun a => Function.update a r' (g1 * a r'), invFun := fun a => Function.update a r' (g1⁻¹ * a r'),
          left_inv := fun a => by ext k; by_cases hk : k = r' <;> simp [hk], right_inv := fun a => by ext k; by_cases hk : k = r' <;> simp [hk] }
      rw [← upd1.sum_comp]; refine Finset.sum_congr rfl fun a _ => ?_; congr 1; ext k
      by_cases hkl : (k : ℕ) < 2 * r.val
      · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp [eJ]; omega), Fin.contractNth_apply_of_lt _ _ _ _ (by simp [eJ]; omega)]
        simp only [Function.comp_apply, altVec, hc]; split_ifs with hk2
        · dsimp [upd0, upd1]; rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [r']; omega))]
        · rfl
      · by_cases hkeq0 : (k : ℕ) = 2 * r.val
        · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp [eJ]; omega), Fin.contractNth_apply_of_lt _ _ _ _ (by simp [eJ]; omega)]
          simp only [Function.comp_apply, altVec, hc, hs]; rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hkr : (⟨k.val / 2, by omega⟩ : Fin (m + 1)) = r := by ext; simp; omega
          simp [upd0, upd1, hkr, hrr', g1, mul_assoc]
        · by_cases hkeq1 : (k : ℕ) = 2 * r.val + 1
          · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp [eJ]; omega), Fin.contractNth_apply_of_eq _ _ _ _ (by simp [eJ]; omega)]
            simp only [Function.comp_apply, altVec, hc, hs]; rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hkr' : (⟨(k.val + 1) / 2, by omega⟩ : Fin (m + 1)) = r' := by ext; simp [r']; omega
            simp [upd0, upd1, hkr', hrr', hrr'.symm, g1]
          · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp [eJ]; omega), Fin.contractNth_apply_of_gt _ _ _ _ (by simp [eJ]; omega)]
            simp only [Function.comp_apply, altVec, hs]; split_ifs with hk2
            · dsimp [upd0, upd1]; rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [r']; omega))]
            · rfl
    · have hrm_eq : r.val = m := by omega
      refine Finset.sum_congr rfl fun a _ => ?_; congr 1; ext k
      by_cases hkl : (k : ℕ) < 2 * m
      · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp [eJ, hrm_eq]; omega), Fin.contractNth_apply_of_lt _ _ _ _ (by simp [eJ, hrm_eq]; omega)]
        simp only [Function.comp_apply, altVec, hc]; split_ifs with hk2
        · dsimp [upd0]; rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
        · rfl
      · have hkeq : (k : ℕ) = 2 * m := by omega
        rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp [eJ, hrm_eq]; omega), Fin.contractNth_apply_of_lt _ _ _ _ (by simp [eJ, hrm_eq]; omega)]
        simp only [Function.comp_apply, altVec, hc, hs]; rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        have hkr : (⟨k.val / 2, by omega⟩ : Fin (m + 1)) = r := by ext; simp [hrm_eq]; omega
        simp [upd0, hkr, g1]
  rw [hfirst_eq, hsecond_zero, add_zero]; exact dvd_mul_right 3 _
end OMA.P_mo_314446
open CategoryTheory groupCohomology OMA.P_mo_314446
theorem OMA.solution : type_of% @OMA.S_mo_314446.main := by
  intro i hi k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let n : ℕ := 2 * (2 * m + 1) + 1; intro hzero; rw [show 4 * (m + 1) = n + 1 by omega] at hzero
  let cH : (Fin (n + 1) → H) → ℤ := fun w => cupPow u2 (2 * (m + 1)) (w ∘ finCongr (by omega))
  have hcH : dZ (n + 1) cH = 0 := by ext w; rw [dZ_comp_finCongr (by omega) (cupPow u2 (2 * (m + 1))) w]; simp [cupPow_cocycle u2 u2_cocycle]
  let cG : (Fin (n + 1) → G) → ℤ := cores i hi cH
  have hcG_d : inhomogeneousCochains.d (Rep.trivial ℤ G ℤ) (n + 1) cG = 0 := by
    ext v; rw [d_trivial_G_apply, show dZ (n + 1) cG = 0 by rw [dZ_cores, hcH]; ext; simp [cores]]
  let zG : cocycles (Rep.trivial ℤ G ℤ) (n + 1) := cocyclesMk cG hcG_d
  let K := inhomogeneousCochains (Rep.res i (Rep.trivial ℤ G ℤ)); let S := K.sc (n + 1)
  let zH : S.cycles := (cocyclesMap i (𝟙 (Rep.res i (Rep.trivial ℤ G ℤ))) (n + 1)) zG
  let k0 : LinearMap.ker S.g.hom := S.moduleCatCyclesIso.hom zH
  have hS2 : S.moduleCatToCycles.range.mkQ k0 = 0 := by
    have hpm := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (π_map i (𝟙 (Rep.res i (Rep.trivial ℤ G ℤ))) (n + 1))) zG
    have hres : S.homologyπ zH = 0 := by
      change ((cocyclesMap i (𝟙 _) (n + 1) ≫ π (Rep.res i (Rep.trivial ℤ G ℤ)) (n + 1)) zG) = 0
      rw [← hpm]; change (map i (𝟙 _) (n + 1)) (π _ (n + 1) zG) = 0; rw [hzero]; rfl
    have hS1 : (S.homologyπ ≫ S.moduleCatHomologyIso.hom) zH = 0 := by rw [ConcreteCategory.comp_apply, hres, map_zero]
    rwa [S.π_moduleCatCyclesIso_hom, ConcreteCategory.comp_apply] at hS1
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hS2; obtain ⟨b0, hb0⟩ := hS2
  have hb1 : S.f b0 = S.iCycles zH := by
    have hv := congr_arg Subtype.val hb0
    have h2 : k0.1 = S.iCycles zH := by change (S.moduleCatCyclesIso.hom ≫ S.moduleCatLeftHomologyData.i) zH = S.iCycles zH; rw [S.moduleCatCyclesIso_hom_i]
    rw [show (S.moduleCatToCycles b0).1 = S.f b0 from rfl, h2] at hv; exact hv
  have hprev : (ComplexShape.up ℕ).prev (n + 1) = n := by simp
  let b : (Fin n → H) → ℤ := (K.XIsoOfEq hprev).hom (b0 : K.X ((ComplexShape.up ℕ).prev (n + 1)))
  have hd_eq : ∀ w : Fin (n + 1) → H, dZ n b w = cG (i ∘ w) := by
    intro w; have hval := congr_fun hb1 w
    have hL : (S.f b0) w = dZ n b w := by
      have hfd : K.d ((ComplexShape.up ℕ).prev (n + 1)) (n + 1) = (K.XIsoOfEq hprev).hom ≫ K.d n (n + 1) := by rw [← K.XIsoOfEq_inv_comp_d hprev]; simp
      change (K.d ((ComplexShape.up ℕ).prev (n + 1)) (n + 1) b0) w = _; rw [hfd]; change (K.d n (n + 1) b) w = _
      rw [inhomogeneousCochains.d_def _ n, inhomogeneousCochains.d_hom_apply]; rfl
    have hR : (S.iCycles zH) w = cG (i ∘ w) := by
      have hR1 : (S.iCycles zH) = ((cochainsMap i (𝟙 (Rep.res i (Rep.trivial ℤ G ℤ)))).f (n + 1)) (iCocycles (Rep.trivial ℤ G ℤ) (n + 1) zG) := by
        change (cocyclesMap i (𝟙 _) (n + 1) ≫ iCocycles _ (n + 1)) zG = _; rw [HomologicalComplex.cyclesMap_i]; rfl
      rw [hR1, iCocycles_mk]; rfl
    rw [← hL, ← hR, hval]
  have hdvd : (3 : ℤ) ∣ Φ (2 * m + 2) (fun v => cG (i ∘ v ∘ finCongr (by omega))) := by
    convert Φ_dZ_mod3 (2 * m + 1) b using 2; ext a; exact (hd_eq _).symm
  have hval : Φ (2 * m + 2) (fun v => cG (i ∘ v ∘ finCongr (by omega))) = 1 + 2 ^ (2 * (m + 1)) := by
    simp only [cG, cores_comp_i, Φ, Finset.sum_add_distrib]
    rw [show (∑ a : Fin (2 * m + 2) → H, cH (altVec (2 * m + 2) a ∘ finCongr (by omega))) = Φ (2 * (m + 1)) (cupPow u2 (2 * (m + 1))) from rfl,
      show (∑ a : Fin (2 * m + 2) → H, cH (fun j => ((altVec (2 * m + 2) a ∘ finCongr (by omega)) j)⁻¹)) =
        Φ (2 * (m + 1)) (fun v => cupPow u2 (2 * (m + 1)) (fun j => (v j)⁻¹)) from rfl, Φ_cupPow_u2, Φ_cupPow_u2_inv]
  rw [hval, pow_mul, show (2 : ℤ) ^ 2 = 4 by norm_num] at hdvd
  have h4 : ∀ l : ℕ, ((4 : ℤ) ^ l) % 3 = 1 := fun l => by induction l with | zero => norm_num | succ l ihl => rw [pow_succ, Int.mul_emod, ihl]; norm_num
  have := h4 (m + 1); omega
