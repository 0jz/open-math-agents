import OMAStatements.S_mo_317286

-- Proof against a statement another account has sent (pull request 131900); not merged yet.

namespace OMAProof317286

open OMA.S_mo_317286

abbrev Wd := List (Fin 11 × Bool)

def myRels : List Wd := [[(0, true), (0, true)],
    [(1, true), (1, true)],
    [(2, true), (2, true)],
    [(3, true), (3, true)],
    [(4, true), (4, true)],
    [(5, true), (5, true)],
    [(6, true), (6, true)],
    [(7, true), (7, true)],
    [(8, true), (8, true)],
    [(9, true), (9, true)],
    [(10, true), (10, true), (10, true)],
    [(0, true), (1, true), (2, true)],
    [(3, true), (4, true), (5, true)],
    [(6, true), (7, true), (8, true), (9, true)],
    [(0, true), (3, true), (6, true)],
    [(1, true), (4, true), (7, true)],
    [(2, true), (5, true), (8, true)],
    [(0, true), (1, true), (0, false), (1, false)],
    [(0, true), (2, true), (0, false), (2, false)],
    [(0, true), (3, true), (0, false), (3, false)],
    [(0, true), (6, true), (0, false), (6, false)],
    [(0, true), (9, true), (0, false), (9, false)],
    [(0, true), (10, true), (0, false), (10, false)],
    [(1, true), (0, true), (1, false), (0, false)],
    [(1, true), (2, true), (1, false), (2, false)],
    [(1, true), (4, true), (1, false), (4, false)],
    [(1, true), (7, true), (1, false), (7, false)],
    [(1, true), (9, true), (1, false), (9, false)],
    [(1, true), (10, true), (1, false), (10, false)],
    [(2, true), (0, true), (2, false), (0, false)],
    [(2, true), (1, true), (2, false), (1, false)],
    [(2, true), (5, true), (2, false), (5, false)],
    [(2, true), (8, true), (2, false), (8, false)],
    [(2, true), (9, true), (2, false), (9, false)],
    [(2, true), (10, true), (2, false), (10, false)],
    [(3, true), (0, true), (3, false), (0, false)],
    [(3, true), (4, true), (3, false), (4, false)],
    [(3, true), (5, true), (3, false), (5, false)],
    [(3, true), (6, true), (3, false), (6, false)],
    [(3, true), (9, true), (3, false), (9, false)],
    [(3, true), (10, true), (3, false), (10, false)],
    [(4, true), (1, true), (4, false), (1, false)],
    [(4, true), (3, true), (4, false), (3, false)],
    [(4, true), (5, true), (4, false), (5, false)],
    [(4, true), (7, true), (4, false), (7, false)],
    [(4, true), (9, true), (4, false), (9, false)],
    [(4, true), (10, true), (4, false), (10, false)],
    [(5, true), (2, true), (5, false), (2, false)],
    [(5, true), (3, true), (5, false), (3, false)],
    [(5, true), (4, true), (5, false), (4, false)],
    [(5, true), (8, true), (5, false), (8, false)],
    [(5, true), (9, true), (5, false), (9, false)],
    [(5, true), (10, true), (5, false), (10, false)],
    [(6, true), (0, true), (6, false), (0, false)],
    [(6, true), (3, true), (6, false), (3, false)],
    [(6, true), (7, true), (6, false), (7, false)],
    [(6, true), (8, true), (6, false), (8, false)],
    [(6, true), (9, true), (6, false), (9, false)],
    [(6, true), (10, true), (6, false), (10, false)],
    [(7, true), (1, true), (7, false), (1, false)],
    [(7, true), (4, true), (7, false), (4, false)],
    [(7, true), (6, true), (7, false), (6, false)],
    [(7, true), (8, true), (7, false), (8, false)],
    [(7, true), (9, true), (7, false), (9, false)],
    [(7, true), (10, true), (7, false), (10, false)],
    [(8, true), (2, true), (8, false), (2, false)],
    [(8, true), (5, true), (8, false), (5, false)],
    [(8, true), (6, true), (8, false), (6, false)],
    [(8, true), (7, true), (8, false), (7, false)],
    [(8, true), (9, true), (8, false), (9, false)],
    [(8, true), (10, true), (8, false), (10, false)],
    [(9, true), (0, true), (9, false), (0, false)],
    [(9, true), (1, true), (9, false), (1, false)],
    [(9, true), (2, true), (9, false), (2, false)],
    [(9, true), (3, true), (9, false), (3, false)],
    [(9, true), (4, true), (9, false), (4, false)],
    [(9, true), (5, true), (9, false), (5, false)],
    [(9, true), (6, true), (9, false), (6, false)],
    [(9, true), (7, true), (9, false), (7, false)],
    [(9, true), (8, true), (9, false), (8, false)],
    [(9, true), (10, true), (9, false), (10, false)],
    [(10, true), (0, true), (10, false), (0, false)],
    [(10, true), (1, true), (10, false), (1, false)],
    [(10, true), (2, true), (10, false), (2, false)],
    [(10, true), (3, true), (10, false), (3, false)],
    [(10, true), (4, true), (10, false), (4, false)],
    [(10, true), (5, true), (10, false), (5, false)],
    [(10, true), (6, true), (10, false), (6, false)],
    [(10, true), (7, true), (10, false), (7, false)],
    [(10, true), (8, true), (10, false), (8, false)],
    [(10, true), (9, true), (10, false), (9, false)]]

abbrev G := Presented myRels

abbrev x (i : Fin 11) : G := PresentedGroup.of i

def img (i : Fin 11) : Equiv.Perm (Fin 11) :=
  ![Equiv.swap (0 : Fin 11) 2 * Equiv.swap (1 : Fin 11) 3 * Equiv.swap (4 : Fin 11) 6 * Equiv.swap (5 : Fin 11) 7,
    Equiv.swap (0 : Fin 11) 1 * Equiv.swap (2 : Fin 11) 3 * Equiv.swap (4 : Fin 11) 5 * Equiv.swap (6 : Fin 11) 7,
    Equiv.swap (0 : Fin 11) 3 * Equiv.swap (1 : Fin 11) 2 * Equiv.swap (4 : Fin 11) 7 * Equiv.swap (5 : Fin 11) 6,
    Equiv.swap (1 : Fin 11) 5 * Equiv.swap (3 : Fin 11) 7,
    Equiv.swap (2 : Fin 11) 6 * Equiv.swap (3 : Fin 11) 7,
    Equiv.swap (1 : Fin 11) 5 * Equiv.swap (2 : Fin 11) 6,
    Equiv.swap (0 : Fin 11) 2 * Equiv.swap (1 : Fin 11) 7 * Equiv.swap (3 : Fin 11) 5 * Equiv.swap (4 : Fin 11) 6,
    Equiv.swap (0 : Fin 11) 1 * Equiv.swap (2 : Fin 11) 7 * Equiv.swap (3 : Fin 11) 6 * Equiv.swap (4 : Fin 11) 5,
    Equiv.swap (0 : Fin 11) 3 * Equiv.swap (1 : Fin 11) 6 * Equiv.swap (2 : Fin 11) 5 * Equiv.swap (4 : Fin 11) 7,
    Equiv.swap (0 : Fin 11) 4 * Equiv.swap (1 : Fin 11) 5 * Equiv.swap (2 : Fin 11) 6 * Equiv.swap (3 : Fin 11) 7,
    Equiv.swap (8 : Fin 11) 10 * Equiv.swap (8 : Fin 11) 9] i

set_option maxRecDepth 100000 in
theorem lc : LocallyCommuting myRels := by
  unfold LocallyCommuting
  simp only [myRels, List.forall_mem_cons]
  and_intros
  all_goals decide

set_option maxRecDepth 100000 in
theorem img_rels : ∀ w ∈ myRels,
    (w.map fun p => bif p.2 then img p.1 else (img p.1)⁻¹).prod = 1 := by
  simp only [myRels, List.forall_mem_cons]
  and_intros
  all_goals decide

theorem hpsi : ∀ r ∈ (FreeGroup.mk '' {w | w ∈ myRels}), FreeGroup.lift img r = 1 := by
  rintro r ⟨w, hw, rfl⟩
  rw [FreeGroup.lift_mk]
  exact img_rels w hw

def psi : G →* Equiv.Perm (Fin 11) := PresentedGroup.toGroup hpsi

theorem psi_x (i : Fin 11) : psi (x i) = img i := PresentedGroup.toGroup.of hpsi

theorem hmk : PresentedGroup.mk (FreeGroup.mk '' {w | w ∈ myRels}) = FreeGroup.lift x := by
  ext i
  rfl

theorem rel (w : Wd) (hw : w ∈ myRels) :
    (w.map fun p => bif p.2 then x p.1 else (x p.1)⁻¹).prod = 1 := by
  rw [← FreeGroup.lift_mk, ← hmk]
  exact PresentedGroup.one_of_mem ⟨w, hw, rfl⟩

theorem comm_of {H : Type*} [Group H] {a b : H} (h : a * (b * (a⁻¹ * b⁻¹)) = 1) : a * b = b * a := by
  have h' : a * b * a⁻¹ * b⁻¹ = 1 := by simpa [mul_assoc] using h
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h'
  exact h'

theorem solveFirst {H : Type*} [Group H] {u v w : H} (h : u * (v * w) = 1) (hv : v * v = 1)
    (hw : w * w = 1) (hvw : v * w = w * v) : u = v * w := by
  rw [eq_inv_of_mul_eq_one_left h, mul_inv_rev, inv_eq_of_mul_eq_one_right hw,
    inv_eq_of_mul_eq_one_right hv, hvw]

theorem solveMid {H : Type*} [Group H] {u v w : H} (h : u * (v * w) = 1) (hu : u * u = 1)
    (hw : w * w = 1) : v = u * w := by
  calc v = u⁻¹ * (u * (v * w)) * w⁻¹ := by group
    _ = u * w := by rw [h, mul_one, inv_eq_of_mul_eq_one_right hu, inv_eq_of_mul_eq_one_right hw]

theorem solveLast {H : Type*} [Group H] {u v w : H} (h : u * (v * w) = 1) (hu : u * u = 1)
    (hv : v * v = 1) : w = v * u := by
  calc w = (u * v)⁻¹ * (u * (v * w)) := by group
    _ = v * u := by rw [h, mul_one, mul_inv_rev, inv_eq_of_mul_eq_one_right hu,
      inv_eq_of_mul_eq_one_right hv]

theorem key {H : Type*} [Group H] (a b c d e f g h i : H) (hb : b * b = 1) (hd : d * d = 1)
    (hi : i * i = 1) (hdg : d * g = g * d) (hci : c * i = i * c) (ha : a = d * g)
    (he : e = d * f) (hg : g = h * i) (hf : f = c * i) (hh : h = e * b) (hc : c = b * a) :
    a * e = e * a := by
  have h1 : a * e = g * f := by
    rw [ha, he, hdg]; simp only [mul_assoc]; rw [← mul_assoc d d f, hd, one_mul]
  have h2 : g * f = h * c := by
    rw [hg, hf]; simp only [mul_assoc]; rw [← mul_assoc i c i, ← hci, mul_assoc, hi, mul_one]
  have h3 : h * c = e * a := by
    rw [hh, hc]; simp only [mul_assoc]; rw [← mul_assoc b b a, hb, one_mul]
  exact h1.trans (h2.trans h3)

theorem hc (i j : Fin 11) (h : commWord i j ∈ myRels) : x i * x j = x j * x i := by
  have r := rel _ h
  simp only [commWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    cond_true, cond_false] at r
  exact comm_of r

theorem J_gen (i : Fin 11) : x i * x 9 = x 9 * x i := by
  fin_cases i <;> first | rfl | exact hc _ _ (by decide)

theorem J_comm (g : G) : g * x 9 = x 9 * g := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := FreeGroup.mk '' {w | w ∈ myRels}))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact J_gen i
  | one => simp
  | mul a b _ _ ha hb => exact Commute.mul_left (a := a) (b := b) (c := x 9) ha hb
  | inv a _ ha => exact Commute.inv_left (a := a) (b := x 9) ha

abbrev N : Subgroup G := Subgroup.zpowers (x 9)

instance hNnormal : N.Normal := by
  constructor
  intro n hn g
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have hcm : Commute g (x 9 ^ k) := (show Commute g (x 9) from J_comm g).zpow_right k
  rw [hcm.eq, mul_inv_cancel_right]
  exact Subgroup.zpow_mem_zpowers _ _

abbrev Q := G ⧸ N

abbrev y (i : Fin 11) : Q := QuotientGroup.mk (x i)

theorem relQ (w : Wd) (hw : w ∈ myRels) :
    (w.map fun p => bif p.2 then y p.1 else (y p.1)⁻¹).prod = 1 := by
  have h := congrArg (QuotientGroup.mk' N) (rel w hw)
  rw [map_list_prod, List.map_map, map_one] at h
  rw [← h]
  congr 1
  apply List.map_congr_left
  rintro ⟨i, _ | _⟩ _ <;> simp [y]

end OMAProof317286

namespace OMAProof317286

open OMA.S_mo_317286

theorem y9 : y 9 = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)

theorem hcQ (i j : Fin 11) (h : commWord i j ∈ myRels) : y i * y j = y j * y i := by
  have r := relQ _ h
  simp only [commWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    cond_true, cond_false] at r
  exact comm_of r

theorem sqQ (i : Fin 11) (h : [(i, true), (i, true)] ∈ myRels) : y i * y i = 1 := by
  have r := relQ _ h
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    cond_true] using r

theorem p3 (i j k : Fin 11) (h : [(i, true), (j, true), (k, true)] ∈ myRels) :
    y i * (y j * y k) = 1 := by
  have r := relQ _ h
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    cond_true] using r

theorem pghi : y 6 * (y 7 * y 8) = 1 := by
  have r := relQ [(6, true), (7, true), (8, true), (9, true)] (by decide)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    cond_true] at r
  rwa [y9, mul_one] at r

theorem closure_range_y : Subgroup.closure (Set.range y) = ⊤ := by
  have h1 : Set.range y = (QuotientGroup.mk' N) '' Set.range
      (PresentedGroup.of (rels := FreeGroup.mk '' {w | w ∈ myRels})) := by
    rw [← Set.range_comp]; rfl
  rw [h1, ← MonoidHom.map_closure, PresentedGroup.closure_range_of,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]

theorem Qcomm : ∀ p q : Q, p * q = q * p := by
  have s0 := sqQ 0 (by decide); have s1 := sqQ 1 (by decide); have s2 := sqQ 2 (by decide)
  have s3 := sqQ 3 (by decide); have s4 := sqQ 4 (by decide); have s5 := sqQ 5 (by decide)
  have s6 := sqQ 6 (by decide); have s7 := sqQ 7 (by decide); have s8 := sqQ 8 (by decide)
  have pabc := p3 0 1 2 (by decide); have pdef := p3 3 4 5 (by decide)
  have padg := p3 0 3 6 (by decide); have pbeh := p3 1 4 7 (by decide)
  have pcfi := p3 2 5 8 (by decide)
  have c36 := hcQ 3 6 (by decide); have c28 := hcQ 2 8 (by decide)
  have c78 := hcQ 7 8 (by decide); have c47 := hcQ 4 7 (by decide)
  have c45 := hcQ 4 5 (by decide)
  have c01 := hcQ 0 1 (by decide); have c03 := hcQ 0 3 (by decide)
  have c14 := hcQ 1 4 (by decide); have c34 := hcQ 3 4 (by decide)
  have t0 := hcQ 0 10 (by decide); have t1 := hcQ 1 10 (by decide)
  have t3 := hcQ 3 10 (by decide); have t4 := hcQ 4 10 (by decide)
  have k04 : y 0 * y 4 = y 4 * y 0 :=
    key (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (y 8) s1 s3 s8 c36 c28
      (solveFirst padg s3 s6 c36) (solveMid pdef s3 s5) (solveFirst pghi s7 s8 c78)
      (solveMid pcfi s2 s8) (solveLast pbeh s1 s4) (solveLast pabc s0 s1)
  have k13 : y 1 * y 3 = y 3 * y 1 :=
    key (y 1) (y 0) (y 2) (y 4) (y 3) (y 5) (y 7) (y 6) (y 8) s0 s4 s8 c47 c28
      (solveFirst pbeh s4 s7 c47) (solveFirst pdef s4 s5 c45) (solveMid pghi s6 s8)
      (solveMid pcfi s2 s8) (solveLast padg s0 s3) (by rw [c01]; exact solveLast pabc s0 s1)
  let S : Set Q := {y 0, y 1, y 3, y 4, y 10}
  have hS : ∀ p ∈ S, ∀ q ∈ S, p * q = q * p := by
    intro p hp q hq
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | assumption | (symm; assumption)
  have m0 : y 0 ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have m1 : y 1 ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have m3 : y 3 ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have m4 : y 4 ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have m10 : y 10 ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have m2 : y 2 ∈ Subgroup.closure S := by
    rw [solveLast pabc s0 s1]; exact Subgroup.mul_mem _ m1 m0
  have m5 : y 5 ∈ Subgroup.closure S := by
    rw [solveLast pdef s3 s4]; exact Subgroup.mul_mem _ m4 m3
  have m6 : y 6 ∈ Subgroup.closure S := by
    rw [solveLast padg s0 s3]; exact Subgroup.mul_mem _ m3 m0
  have m7 : y 7 ∈ Subgroup.closure S := by
    rw [solveLast pbeh s1 s4]; exact Subgroup.mul_mem _ m4 m1
  have m8 : y 8 ∈ Subgroup.closure S := by
    rw [solveLast pghi s6 s7]; exact Subgroup.mul_mem _ m7 m6
  have m9 : y 9 ∈ Subgroup.closure S := by rw [y9]; exact Subgroup.one_mem _
  have hgen : ∀ i, y i ∈ Subgroup.closure S := by
    intro i; fin_cases i
    exacts [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
  have hSt : Subgroup.closure S = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← closure_range_y]
    exact (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hgen i)
  intro p q
  have hp : p ∈ Subgroup.closure S := by rw [hSt]; trivial
  have hq : q ∈ Subgroup.closure S := by rw [hSt]; trivial
  have := @mul_comm _ (Subgroup.closureCommGroupOfComm hS).toCommMagma ⟨p, hp⟩ ⟨q, hq⟩
  exact congrArg Subtype.val this

theorem finQ : Finite Q := by
  letI : CommGroup Q := { (inferInstance : Group Q) with mul_comm := Qcomm }
  haveI : Group.FG Q := by
    rw [Group.fg_iff]
    exact ⟨Set.range y, closure_range_y, Set.finite_range y⟩
  have hfin : ∀ i, IsOfFinOrder (y i) := by
    intro i
    by_cases h10 : i = 10
    · subst h10
      have r := relQ [(10, true), (10, true), (10, true)] (by decide)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        cond_true] at r
      exact isOfFinOrder_iff_pow_eq_one.mpr
        ⟨3, by norm_num, by rw [pow_succ, pow_two, mul_assoc]; exact r⟩
    · have hm : [(i, true), (i, true)] ∈ myRels := by
        revert h10; revert i; decide
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by rw [pow_two]; exact sqQ i hm⟩
  have htors : IsMulTorsion Q := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range y) := by rw [closure_range_y]; trivial
    have hle : Subgroup.closure (Set.range y) ≤ CommGroup.torsion Q :=
      (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hfin i)
    exact hle hg
  exact CommGroup.finite_of_fg_torsion Q htors

theorem finG : Finite G := by
  have hJ : x 9 * x 9 = 1 := by
    have r := rel [(9, true), (9, true)] (by decide)
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      cond_true] using r
  haveI : Finite N :=
    (IsOfFinOrder.finite_zpowers (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨2, by norm_num, by rw [pow_two]; exact hJ⟩)).to_subtype
  haveI : Finite Q := finQ
  exact Finite.of_subgroup_quotient N

theorem pauli_sq {n : ℕ} (p : Pauli n) : p * p = ⟨0, 0, dot p.a p.b⟩ := by
  obtain ⟨a, b, c⟩ := p
  show pauliMul _ _ = _
  simp only [pauliMul, Pauli.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext j; simp [CharTwo.add_self_eq_zero]
  · funext j; simp [CharTwo.add_self_eq_zero]
  · rw [CharTwo.add_self_eq_zero, zero_add]

theorem pauli_four {n : ℕ} (p : Pauli n) : p ^ 4 = 1 := by
  have h : p ^ 4 = (p * p) * (p * p) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h, pauli_sq (p * p), pauli_sq p]
  show (⟨0, 0, dot (0 : Fin n → ZMod 2) 0⟩ : Pauli n) = pauliOne n
  simp [pauliOne, dot]

theorem mainProof : ∃ (k : ℕ) (rels : List (List (Fin k × Bool))),
    LocallyCommuting rels ∧ Finite (Presented rels) ∧
    (∃ x y : Presented rels, x * y ≠ y * x) ∧
    ∀ n ≥ 2, ¬ Nonempty (Presented rels ≃* Pauli n) := by
  refine ⟨11, myRels, lc, finG, ⟨x 0, x 4, ?_⟩, ?_⟩
  · intro h
    have h2 := congrArg psi h
    simp only [map_mul, psi_x] at h2
    revert h2
    decide
  · rintro n - ⟨φ⟩
    have h4 : x 10 ^ 4 = 1 := φ.injective (by rw [map_pow, map_one]; exact pauli_four _)
    have h3 : x 10 * (x 10 * x 10) = 1 := by
      have r := rel [(10, true), (10, true), (10, true)] (by decide)
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        cond_true] using r
    have h1 : x 10 = 1 := by
      calc x 10 = x 10 ^ 4 * (x 10 * (x 10 * x 10))⁻¹ := by group
        _ = 1 := by rw [h4, h3]; simp
    have h5 := congrArg psi h1
    rw [psi_x, map_one] at h5
    revert h5
    decide

end OMAProof317286


theorem OMA.solution : type_of% @OMA.S_mo_317286.main := by
  exact OMAProof317286.mainProof
