import OMAStatements.S_mo_181255

namespace OMA.S_mo_181255

lemma rank_cols {n : ℕ} {K : Type*} [Field K] (A B : Matrix (Fin n) (Fin n) K) :
    (A.fromCols B).rank = pairRank A B := by
  suffices h : (A.fromCols B).mulVecLin.range = A.mulVecLin.range ⊔ B.mulVecLin.range by
    exact congrArg (fun S : Submodule K (Fin n → K) => Module.finrank K S) h
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec]
    exact Submodule.add_mem_sup ⟨x ∘ Sum.inl, rfl⟩ ⟨x ∘ Sum.inr, rfl⟩
  · rw [sup_le_iff]
    constructor
    · rintro _ ⟨x, rfl⟩
      refine ⟨Sum.elim x 0, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec]
      change A.mulVec x + B.mulVec 0 = A.mulVecLin x
      simp
    · rintro _ ⟨x, rfl⟩
      refine ⟨Sum.elim 0 x, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec]
      change A.mulVec 0 + B.mulVec x = B.mulVecLin x
      simp

lemma count_ker {K V U : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [FiniteDimensional K V] [AddCommGroup U] [Module K U]
    (L : V →ₗ[K] U) [Fintype L.ker] :
    (Fintype.card L.ker : ℚ) * (Fintype.card K : ℚ) ^ Module.finrank K L.range =
      Fintype.card V := by
  exact_mod_cast (show Fintype.card L.ker * Fintype.card K ^ Module.finrank K L.range =
      Fintype.card V by
    rw [Module.card_eq_pow_finrank (K := K) (V := L.ker),
      Module.card_eq_pow_finrank (K := K) (V := V), ← pow_add, add_comm,
      L.finrank_range_add_finrank_ker])

lemma summand {n : ℕ} {K : Type*} [Field K] [Fintype K]
    (A B : Matrix (Fin n) (Fin n) K) :
    letI := Classical.decEq K
    ∑ x : Fin n → K, (if A.transpose.mulVec x = 0 ∧ B.transpose.mulVec x = 0 then (1 : ℚ) else 0) =
      (Fintype.card K : ℚ)^n / (Fintype.card K : ℚ)^pairRank A B := by
  classical
  let L := (A.fromCols B).transpose.mulVecLin
  letI : Fintype L.ker := Fintype.ofFinite _
  have hr : Module.finrank K L.range = pairRank A B := by
    change (A.fromCols B).transpose.rank = _
    rw [Matrix.rank_transpose, rank_cols]
  have hc (x : Fin n → K) : x ∈ L.ker ↔
      A.transpose.mulVec x = 0 ∧ B.transpose.mulVec x = 0 := by
    rw [LinearMap.mem_ker]
    change (A.fromCols B).transpose.mulVec x = 0 ↔ _
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
    · rintro ⟨ha,hb⟩
      rw [ha, hb]
      funext i
      cases i <;> rfl
  change (∑ x : Fin n → K, _) = _
  calc
    _ = (Fintype.card L.ker : ℚ) := by
      rw [Fintype.card_subtype (fun x => x ∈ L.ker), ← Finset.sum_boole]
      exact Finset.sum_congr rfl fun x _ => if_congr (hc x).symm rfl rfl
    _ = _ := by
      have h := count_ker L
      rw [hr, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
      exact (eq_div_iff (by positivity)).2 h

lemma mem_support_iff {n : ℕ} {K : Type*} [Field K] (E : Finset (Fin n × Fin n))
    (A : Matrix (Fin n) (Fin n) K) :
    A ∈ supportSpace K E ↔ ∀ i j, (i,j) ∉ E → A i j = 0 := by
  classical
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := hM
      intro i j hij
      simp only [Matrix.single_apply]
      split
      · rename_i hh
        aesop
      · rfl
    | zero => simp
    | add x y hx hy ihx ihy => intro i j hij; simp [ihx i j hij, ihy i j hij]
    | smul c x hx ih => intro i j hij; simp [ih i j hij]
  · intro h
    have he (p : Fin n × Fin n) (hp : p ∈ E) :
        Matrix.single p.1 p.2 (A p.1 p.2) ∈ supportSpace K E := by
      have hm : Matrix.single p.1 p.2 (1 : K) ∈ supportSpace K E :=
        Submodule.subset_span ⟨p, hp, rfl⟩
      convert (supportSpace K E).smul_mem (A p.1 p.2) hm using 1
      ext i j
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      split <;> simp_all
    have hs : (∑ p ∈ E, Matrix.single p.1 p.2 (A p.1 p.2)) ∈ supportSpace K E :=
      (supportSpace K E).sum_mem he
    convert hs using 1
    ext i j
    simp only [Matrix.sum_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single (i,j)]
    · simp
    · intro p hp hn
      simp_all [Prod.ext_iff, eq_comm]
    · intro hn
      simp [h i j hn]

lemma count_support {n : ℕ} {K : Type*} [Field K] [Fintype K] (E : Finset (Fin n × Fin n))
    [Fintype (supportSpace K E)] : Fintype.card (supportSpace K E) = Fintype.card K ^ E.card := by
  classical
  let e : supportSpace K E ≃ (E → K) :=
    { toFun := fun A p => A.1 p.1.1 p.1.2
      invFun := fun y => ⟨Matrix.of fun i j => if h : (i,j) ∈ E then y ⟨(i,j),h⟩ else 0,
        (mem_support_iff E _).2 (by intro i j h; simp [h])⟩
      left_inv := by
        intro A
        apply Subtype.ext
        ext i j
        by_cases h : (i,j) ∈ E
        · simp [h]
        · simp [h, (mem_support_iff E _).1 A.2 i j h]
      right_inv := by rintro y; funext p; rcases p with ⟨⟨i,j⟩,h⟩; simp [h] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe]

noncomputable def nz {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => x i ≠ 0

@[simp] lemma mem_nz {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) (i : Fin n) :
    i ∈ nz x ↔ x i ≠ 0 := by
  classical
  simp [nz]

lemma mem_neighbors_iff {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) (j : Fin n) :
    j ∈ neighbors E S ↔ ∃ i ∈ S, (i,j) ∈ E := by
  simp [neighbors]

noncomputable def evalNeighbors {n : ℕ} {K : Type*} [Field K] (E : Finset (Fin n × Fin n))
    (x : Fin n → K) : supportSpace K E →ₗ[K] (neighbors E (nz x) → K) where
  toFun A j := A.1.transpose.mulVec x j
  map_add' A B := by
    funext j
    simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    funext j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma evalNeighbors_surj {n : ℕ} {K : Type*} [Field K] (E : Finset (Fin n × Fin n))
    (x : Fin n → K) : Function.Surjective (evalNeighbors E x) := by
  classical
  let N := neighbors E (nz x)
  have hex (j : N) := (mem_neighbors_iff E (nz x) j.1).1 j.2
  choose t ht he using hex
  have hn (j : N) : x (t j) ≠ 0 := (mem_nz x _).1 (ht j)
  intro y
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
    if hj : j ∈ N then if i = t ⟨j,hj⟩ then y ⟨j,hj⟩ / x i else 0 else 0
  have hA : A ∈ supportSpace K E := by
    apply (mem_support_iff E A).2
    intro i j hij
    change (if hj : j ∈ N then if i = t ⟨j,hj⟩ then y ⟨j,hj⟩ / x i else 0 else 0) = 0
    split
    · rename_i hj
      split
      · rename_i hi
        exact (hij (hi.symm ▸ he ⟨j,hj⟩)).elim
      · rfl
    · rfl
  refine ⟨⟨A,hA⟩, ?_⟩
  funext j
  change (∑ i : Fin n, A i j.1 * x i) = y j
  rw [Finset.sum_eq_single (t j)]
  · simp [A, hn j]
  · intro i _ hi
    simp [A, hi]
  · simp

lemma evalNeighbors_ker {n : ℕ} {K : Type*} [Field K] (E : Finset (Fin n × Fin n))
    (x : Fin n → K) (A : supportSpace K E) :
    A ∈ (evalNeighbors E x).ker ↔ A.1.transpose.mulVec x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    funext j
    by_cases hj : j ∈ neighbors E (nz x)
    · exact congrFun h ⟨j,hj⟩
    · change (∑ i : Fin n, A.1 i j * x i) = 0
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : x i = 0
      · simp [hi]
      · have hE : (i,j) ∉ E := fun he => hj <|
          (mem_neighbors_iff E (nz x) j).2 ⟨i, (mem_nz x i).2 hi, he⟩
        simp [(mem_support_iff E _).1 A.2 i j hE]
  · intro h
    funext j
    exact congrFun h j.1

lemma count_eval {n : ℕ} {K : Type*} [Field K] [Fintype K] (E : Finset (Fin n × Fin n))
    [Fintype (supportSpace K E)] (x : Fin n → K) :
    letI := Classical.decEq K
    ∑ A : supportSpace K E, (if A.1.transpose.mulVec x = 0 then (1 : ℚ) else 0) =
      (Fintype.card K : ℚ)^E.card / (Fintype.card K : ℚ)^(neighbors E (nz x)).card := by
  classical
  let L := evalNeighbors E x
  letI : Fintype L.ker := Fintype.ofFinite _
  have hr : Module.finrank K L.range = (neighbors E (nz x)).card := by
    have he := LinearMap.range_eq_top.mpr (evalNeighbors_surj E x)
    change L.range = ⊤ at he
    rw [he, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  change (∑ A : supportSpace K E, _) = _
  calc
    _ = (Fintype.card L.ker : ℚ) := by
      rw [Fintype.card_subtype (fun A => A ∈ L.ker), ← Finset.sum_boole]
      exact Finset.sum_congr rfl fun A _ => if_congr (evalNeighbors_ker E x A).symm rfl rfl
    _ = _ := by
      have h := count_ker L
      rw [hr, count_support E, Nat.cast_pow] at h
      exact (eq_div_iff (by positivity)).2 h

lemma count_nz {n : ℕ} {K : Type*} [Field K] [Fintype K] (S : Finset (Fin n))
    [Fintype {x : Fin n → K // nz x = S}] :
    (Fintype.card {x : Fin n → K // nz x = S} : ℚ) = ((Fintype.card K : ℚ) - 1)^S.card := by
  classical
  let e : {x : Fin n → K // nz x = S} ≃ (S → {a : K // a ≠ 0}) :=
    { toFun := fun x i => ⟨x.1 i, (mem_nz x.1 i).1 (x.2.symm ▸ i.2)⟩
      invFun := fun y => ⟨fun i => if hi : i ∈ S then (y ⟨i, hi⟩).1 else 0, by
        ext i
        rw [mem_nz]
        by_cases hi : i ∈ S
        · simp [hi, (y ⟨i, hi⟩).2]
        · simp [hi]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · have h' : x.1 i = 0 := by
            simpa only [mem_nz, not_not] using (show i ∉ nz x.1 from x.2.symm ▸ hi)
          simp [hi, h']
      right_inv := by intro y; funext i; apply Subtype.ext; simp [i.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Nat.cast_pow, Nat.cast_sub (Fintype.card_pos (α := K))]
  norm_num

lemma group_nz {n : ℕ} {K : Type*} [Field K] [Fintype K] (g : Finset (Fin n) → ℚ) :
    (∑ x : Fin n → K, g (nz x)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, ((Fintype.card K : ℚ) - 1)^S.card * g S := by
  classical
  rw [← Fintype.sum_fiberwise nz (fun x : Fin n → K => g (nz x)), Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro S _
  calc
    _ = ∑ x : {x : Fin n → K // nz x = S}, g S := Finset.sum_congr rfl (fun x _ => congrArg g x.2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, count_nz]

lemma formula {n : ℕ} {K : Type*} [Field K] [Fintype K] (E : Finset (Fin n × Fin n)) :
    (Fintype.card K : ℚ)^n * f (supportSpace K E) =
      ((Fintype.card K : ℚ)^E.card)^2 * neighborhoodSum (Fintype.card K) E := by
  classical
  let W := supportSpace K E
  letI : Fintype W := Fintype.ofFinite W
  let q := (Fintype.card K : ℚ)
  let c (A : W) (x : Fin n → K) : ℚ := if A.1.transpose.mulVec x = 0 then 1 else 0
  have hc (A B : W) (x : Fin n → K) : c A x * c B x =
      if A.1.transpose.mulVec x = 0 ∧ B.1.transpose.mulVec x = 0 then 1 else 0 := by
    by_cases hA : A.1.transpose.mulVec x = 0 <;> by_cases hB : B.1.transpose.mulVec x = 0 <;>
      simp [c, hA, hB]
  calc
    _ = ∑ A : W, ∑ B : W, ∑ x : Fin n → K, c A x * c B x := by
      change q^n * (∑ A : W, ∑ B : W, 1 / q^pairRank A.1 B.1) = _
      simp_rw [Finset.mul_sum, mul_one_div, hc, summand]
      rfl
    _ = ∑ A : W, ∑ x : Fin n → K, ∑ B : W, c A x * c B x :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Fin n → K, ∑ A : W, ∑ B : W, c A x * c B x := Finset.sum_comm
    _ = ∑ x : Fin n → K, (∑ A : W, c A x)^2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
    _ = ∑ x : Fin n → K, (q^E.card / q^(neighbors E (nz x)).card)^2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [show (∑ A : W, c A x) = _ from count_eval E x]
    _ = _ := by
      rw [group_nz (fun S => (q^E.card / q^(neighbors E S).card)^2)]
      unfold neighborhoodSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [div_pow, ← pow_mul (q) (neighbors E S).card 2, mul_comm (neighbors E S).card 2]
      simp only [div_eq_mul_inv]
      ring

end OMA.S_mo_181255

open OMA.S_mo_181255

theorem OMA.solution : type_of% @OMA.S_mo_181255.main := by
  intro n K _ _ E
  have hcard : (transposeSupport E).card = E.card :=
    Finset.card_image_of_injective E Prod.swap_injective
  have hq : 0 < (Fintype.card K : ℚ) := by exact_mod_cast Fintype.card_pos
  have hn := pow_pos hq n
  have he := pow_pos (pow_pos hq E.card) 2
  change f (supportSpace K (transposeSupport E)) ≤ f (supportSpace K E) ↔
    neighborhoodSum (Fintype.card K) (transposeSupport E) ≤ neighborhoodSum (Fintype.card K) E
  rw [← mul_le_mul_iff_right₀ hn, formula, formula, hcard]
  exact mul_le_mul_iff_right₀ he
