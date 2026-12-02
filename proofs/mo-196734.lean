import OMAStatements.S_mo_196734
import Mathlib

open OMA.S_mo_196734

private def IsTree {n : ℕ} (p : Fin n → Fin n) : Prop :=
  (∀ i : Fin n, (i : ℕ) = 0 → p i = i) ∧
  (∀ i : Fin n, 0 < (i : ℕ) → p i < i) ∧
  ∀ v : Fin n, numChildren p v ≤ 2

private instance {n : ℕ} : DecidablePred (@IsTree n) := fun p => by
  unfold IsTree
  infer_instance

private lemma count_eq_card_filter (n : ℕ) :
    count n = (Finset.univ.filter (@IsTree n)).card := rfl

private lemma count_zero : count 0 = 1 := by
  rw [count_eq_card_filter]
  have h : Finset.univ.filter (@IsTree 0) = Finset.univ := by
    ext p
    simp [IsTree]
  rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  norm_num

private lemma count_one : count 1 = 1 := by
  rw [count_eq_card_filter]
  have h : Finset.univ.filter (@IsTree 1) = Finset.univ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    refine ⟨?_, ?_, ?_⟩
    · intro i _
      exact Subsingleton.elim _ _
    · intro i hi
      omega
    · intro v
      unfold numChildren
      have h0 : Finset.univ.filter (fun i : Fin 1 => 0 < (i : ℕ) ∧ p i = v) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hi
        omega
      rw [h0]
      simp
  rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  norm_num

private lemma orderIso_symm_mk {n : ℕ} (A : Finset (Fin n)) (j : Fin A.card) :
    (A.orderIsoOfFin rfl).symm ⟨(A.orderIsoOfFin rfl j).1, (A.orderIsoOfFin rfl j).2⟩ = j := by
  exact (A.orderIsoOfFin rfl).symm_apply_apply j

/-- Follow parents of a non-root vertex until reaching a direct child of `0`. -/
private def rootChild {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (hp : IsTree p)
    (v : Fin (n + 1)) : Fin (n + 1) :=
  if hv : (v : ℕ) = 0 then v
  else if (p v : ℕ) = 0 then v
  else rootChild p hp (p v)
termination_by (v : ℕ)
decreasing_by
  exact hp.2.1 v (Nat.pos_of_ne_zero hv)

private lemma rootChild_of_parent_zero {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (hp : IsTree p)
    {v : Fin (n + 1)} (hv : 0 < (v : ℕ)) (hpv : p v = 0) :
    rootChild p hp v = v := by
  rw [rootChild]
  have hv' : (v : ℕ) ≠ 0 := hv.ne'
  simp [hv', hpv]

private lemma rootChild_of_parent_pos {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (hp : IsTree p)
    {v : Fin (n + 1)} (hv : 0 < (v : ℕ)) (hpv : 0 < (p v : ℕ)) :
    rootChild p hp v = rootChild p hp (p v) := by
  rw [rootChild]
  have hv' : (v : ℕ) ≠ 0 := hv.ne'
  have hpv' : (p v : ℕ) ≠ 0 := hpv.ne'
  simp [hv', hpv']

private lemma rootChild_spec {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (hp : IsTree p) :
    ∀ v : Fin (n + 1), 0 < (v : ℕ) →
      0 < (rootChild p hp v : ℕ) ∧ p (rootChild p hp v) = 0 ∧ rootChild p hp v ≤ v := by
  intro v
  induction hvn : (v : ℕ) using Nat.strong_induction_on generalizing v with
  | h k ih =>
    intro hv
    have hv' : 0 < (v : ℕ) := by omega
    by_cases hpv : (p v : ℕ) = 0
    · have hp0 : p v = 0 := Fin.ext hpv
      rw [rootChild_of_parent_zero p hp hv' hp0]
      exact ⟨hv', hp0, le_rfl⟩
    · have hppos : 0 < (p v : ℕ) := Nat.pos_of_ne_zero hpv
      rw [rootChild_of_parent_pos p hp hv' hppos]
      have hlt : (p v : ℕ) < k := by
        rw [← hvn]
        exact hp.2.1 v hv'
      obtain ⟨h1, h2, h3⟩ := ih (p v : ℕ) hlt (p v) rfl hppos
      exact ⟨h1, h2, le_trans h3 (le_of_lt (hp.2.1 v hv'))⟩

private lemma rootChild_one {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → Fin (n + 1)) (hp : IsTree p) :
    rootChild p hp ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
  have hp1 : p ⟨1, by omega⟩ = 0 := by
    have hlt := hp.2.1 ⟨1, by omega⟩ (by simp)
    apply Fin.ext
    change (p ⟨1, by omega⟩ : ℕ) = 0
    have : (p ⟨1, by omega⟩ : ℕ) < 1 := hlt
    omega
  exact rootChild_of_parent_zero p hp (by simp) hp1

private lemma rootChild_unique_other {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → Fin (n + 1))
    (hp : IsTree p) {u v : Fin (n + 1)} (hu : 0 < (u : ℕ)) (hv : 0 < (v : ℕ))
    (hu1 : rootChild p hp u ≠ ⟨1, by omega⟩) (hv1 : rootChild p hp v ≠ ⟨1, by omega⟩) :
    rootChild p hp u = rootChild p hp v := by
  by_contra hne
  have h1 := rootChild_spec p hp ⟨1, by omega⟩ (by simp)
  rw [rootChild_one hn p hp] at h1
  have hu' := rootChild_spec p hp u hu
  have hv' := rootChild_spec p hp v hv
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun i : Fin (n + 1) => 0 < (i : ℕ) ∧ p i = 0)
  have hsub : ({⟨1, by omega⟩, rootChild p hp u, rootChild p hp v} : Finset (Fin (n + 1))) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact ⟨h1.1, h1.2.1⟩
    · exact ⟨hu'.1, hu'.2.1⟩
    · exact ⟨hv'.1, hv'.2.1⟩
  have hcard3 :
      ({⟨1, by omega⟩, rootChild p hp u, rootChild p hp v} : Finset (Fin (n + 1))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne]
    · simp [hu1.symm, hv1.symm]
  have hle : 3 ≤ S.card := by
    rw [← hcard3]
    exact Finset.card_le_card hsub
  have h2 : S.card ≤ 2 := hp.2.2 0
  omega

/-- Extract the restricted tree on a subset `A ⊆ Fin n`. -/
private def restrictTree {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (A : Finset (Fin n))
    (hclosed : ∀ i ∈ A, (p i.succ : ℕ) ≠ 0 →
      (⟨(p i.succ : ℕ) - 1, by have := i.isLt; have := (p i.succ).isLt; omega⟩ : Fin n) ∈ A) :
    Fin A.card → Fin A.card := fun j =>
  if hj : (j : ℕ) = 0 then j
  else
    let i : Fin n := (A.orderIsoOfFin rfl j).1
    let hi : i ∈ A := (A.orderIsoOfFin rfl j).2
    if hp0 : (p i.succ : ℕ) = 0 then j
    else
      (A.orderIsoOfFin rfl).symm
        ⟨⟨(p i.succ : ℕ) - 1, by have := i.isLt; have := (p i.succ).isLt; omega⟩, hclosed i hi hp0⟩

private lemma restrictTree_isTree {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (hp : IsTree p)
    (A : Finset (Fin n))
    (hroot : ∀ i ∈ A, p i.succ = 0 → ∀ i' ∈ A, i ≤ i')
    (hclosed : ∀ i ∈ A, (p i.succ : ℕ) ≠ 0 →
      (⟨(p i.succ : ℕ) - 1, by have := i.isLt; have := (p i.succ).isLt; omega⟩ : Fin n) ∈ A) :
    IsTree (restrictTree p A hclosed) := by
  let e := A.orderIsoOfFin rfl
  have hp_nonzero : ∀ j : Fin A.card, 0 < (j : ℕ) → (p (e j).1.succ : ℕ) ≠ 0 := by
    intro j hj hp0
    have hmin := hroot (e j).1 (e j).2 (Fin.ext hp0) (e ⟨0, by omega⟩).1 (e ⟨0, by omega⟩).2
    have hle : j ≤ ⟨0, by omega⟩ := e.le_iff_le.mp hmin
    have : (j : ℕ) ≤ 0 := hle
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    simp [restrictTree, hj]
  · intro j hj
    have hj0 : (j : ℕ) ≠ 0 := hj.ne'
    have hpnz : (p (e j).1.succ : ℕ) ≠ 0 := hp_nonzero j hj
    dsimp only [restrictTree]
    rw [dif_neg hj0, dif_neg hpnz]
    have hlt_succ : p (e j).1.succ < (e j).1.succ := hp.2.1 _ (Nat.succ_pos _)
    have hlt_n : (⟨(p (e j).1.succ : ℕ) - 1, by
        have := (e j).1.isLt; have := (p (e j).1.succ).isLt; omega⟩ : Fin n) < (e j).1 := by
      apply Fin.lt_def.mpr
      change (p (e j).1.succ : ℕ) - 1 < ((e j).1 : ℕ)
      have : (p (e j).1.succ : ℕ) < ((e j).1 : ℕ) + 1 := hlt_succ
      omega
    have hlt_sub : (⟨⟨(p (e j).1.succ : ℕ) - 1, by
        have := (e j).1.isLt; have := (p (e j).1.succ).isLt; omega⟩,
        hclosed (e j).1 (e j).2 hpnz⟩ : {x // x ∈ A}) < e j := hlt_n
    have hlt_fin := e.symm.lt_iff_lt.mpr hlt_sub
    rwa [OrderIso.symm_apply_apply] at hlt_fin
  · intro v
    unfold numChildren
    have hle_card :
        (Finset.univ.filter (fun j : Fin A.card =>
          0 < (j : ℕ) ∧ restrictTree p A hclosed j = v)).card ≤
        (Finset.univ.filter (fun x : Fin (n + 1) =>
          0 < (x : ℕ) ∧ p x = (e v).1.succ)).card := by
      apply Finset.card_le_card_of_injOn (fun j : Fin A.card => (e j).1.succ)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        refine ⟨Nat.succ_pos _, ?_⟩
        have hpnz := hp_nonzero j hj.1
        have heq : restrictTree p A hclosed j = v := hj.2
        dsimp only [restrictTree] at heq
        rw [dif_neg hj.1.ne', dif_neg hpnz] at heq
        have hval := congrArg (fun t => (e t).1) heq
        dsimp only [e] at hval
        rw [OrderIso.apply_symm_apply] at hval
        apply Fin.ext
        change (p (e j).1.succ : ℕ) = ((e v).1 : ℕ) + 1
        have hval' : (p (e j).1.succ : ℕ) - 1 = ((e v).1 : ℕ) := congrArg Fin.val hval
        omega
      · intro j₁ _ j₂ _ h
        have h' : (e j₁).1 = (e j₂).1 := Fin.succ_injective _ h
        exact e.injective (Subtype.ext h')
    exact le_trans hle_card (hp.2.2 (e v).1.succ)

/-- Glue two trees on `A` and `Aᶜ` under a common root `0`. -/
private def glueTree {n : ℕ} (A : Finset (Fin n))
    (pA : Fin A.card → Fin A.card) (pB : Fin Aᶜ.card → Fin Aᶜ.card) :
    Fin (n + 1) → Fin (n + 1) :=
  fun v =>
    if hv : (v : ℕ) = 0 then 0
    else
      let i : Fin n := ⟨(v : ℕ) - 1, by have := v.isLt; omega⟩
      if hi : i ∈ A then
        let eA := A.orderIsoOfFin rfl
        let j := eA.symm ⟨i, hi⟩
        if (j : ℕ) = 0 then 0 else (eA (pA j)).1.succ
      else
        let eB := Aᶜ.orderIsoOfFin rfl
        let j := eB.symm ⟨i, Finset.mem_compl.mpr hi⟩
        if (j : ℕ) = 0 then 0 else (eB (pB j)).1.succ

private lemma glueTree_zero {n : ℕ} (A : Finset (Fin n))
    (pA : Fin A.card → Fin A.card) (pB : Fin Aᶜ.card → Fin Aᶜ.card) :
    glueTree A pA pB 0 = 0 := by
  simp [glueTree]

private lemma glueTree_succ_mem {n : ℕ} (A : Finset (Fin n))
    (pA : Fin A.card → Fin A.card) (pB : Fin Aᶜ.card → Fin Aᶜ.card)
    {i : Fin n} (hi : i ∈ A) :
    glueTree A pA pB i.succ =
      let eA := A.orderIsoOfFin rfl
      let j := eA.symm ⟨i, hi⟩
      if (j : ℕ) = 0 then 0 else (eA (pA j)).1.succ := by
  simp only [glueTree, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, hi]

private lemma glueTree_succ_notMem {n : ℕ} (A : Finset (Fin n))
    (pA : Fin A.card → Fin A.card) (pB : Fin Aᶜ.card → Fin Aᶜ.card)
    {i : Fin n} (hi : i ∉ A) :
    glueTree A pA pB i.succ =
      let eB := Aᶜ.orderIsoOfFin rfl
      let j := eB.symm ⟨i, Finset.mem_compl.mpr hi⟩
      if (j : ℕ) = 0 then 0 else (eB (pB j)).1.succ := by
  simp only [glueTree, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, hi]

private lemma glueTree_isTree {n : ℕ} (A : Finset (Fin n))
    {pA : Fin A.card → Fin A.card} {pB : Fin Aᶜ.card → Fin Aᶜ.card}
    (hpA : IsTree pA) (hpB : IsTree pB) :
    IsTree (glueTree A pA pB) := by
  let eA := A.orderIsoOfFin rfl
  let eB := Aᶜ.orderIsoOfFin rfl
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hv0 : v = 0 := Fin.ext hv
    rw [hv0, glueTree_zero]
  · intro v hv
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hv.ne')
    by_cases hi : i ∈ A
    · rw [glueTree_succ_mem A pA pB hi]
      dsimp only
      split_ifs with hj
      · exact Fin.succ_pos i
      · have hjpos : 0 < ((eA.symm ⟨i, hi⟩ : Fin A.card) : ℕ) := Nat.pos_of_ne_zero hj
        have hlt : pA (eA.symm ⟨i, hi⟩) < eA.symm ⟨i, hi⟩ := hpA.2.1 _ hjpos
        have hlt2 : eA (pA (eA.symm ⟨i, hi⟩)) < ⟨i, hi⟩ := by
          have := eA.lt_iff_lt.mpr hlt
          rwa [OrderIso.apply_symm_apply] at this
        exact Fin.succ_lt_succ_iff.mpr hlt2
    · rw [glueTree_succ_notMem A pA pB hi]
      dsimp only
      split_ifs with hj
      · exact Fin.succ_pos i
      · have hjpos : 0 < ((eB.symm ⟨i, Finset.mem_compl.mpr hi⟩ : Fin Aᶜ.card) : ℕ) :=
          Nat.pos_of_ne_zero hj
        have hlt : pB (eB.symm ⟨i, Finset.mem_compl.mpr hi⟩) <
            eB.symm ⟨i, Finset.mem_compl.mpr hi⟩ := hpB.2.1 _ hjpos
        have hlt2 : eB (pB (eB.symm ⟨i, Finset.mem_compl.mpr hi⟩)) <
            ⟨i, Finset.mem_compl.mpr hi⟩ := by
          have := eB.lt_iff_lt.mpr hlt
          rwa [OrderIso.apply_symm_apply] at this
        exact Fin.succ_lt_succ_iff.mpr hlt2
  · intro v
    unfold numChildren
    cases v using Fin.cases with
    | zero =>
      have hsub : (Finset.univ.filter (fun x : Fin (n + 1) =>
            0 < (x : ℕ) ∧ glueTree A pA pB x = 0)) ⊆
          (Finset.univ.filter (fun j : Fin A.card => (j : ℕ) = 0)).image (fun j => (eA j).1.succ) ∪
          (Finset.univ.filter (fun j : Fin Aᶜ.card => (j : ℕ) = 0)).image (fun j => (eB j).1.succ) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hx.1.ne')
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ A
        · left
          refine ⟨eA.symm ⟨i, hi⟩, ?_, by rw [OrderIso.apply_symm_apply]⟩
          have h := hx.2
          rw [glueTree_succ_mem A pA pB hi] at h
          dsimp only at h
          split_ifs at h with hj
          · exact hj
          · exact absurd h (Fin.succ_ne_zero _)
        · right
          refine ⟨eB.symm ⟨i, Finset.mem_compl.mpr hi⟩, ?_, by rw [OrderIso.apply_symm_apply]⟩
          have h := hx.2
          rw [glueTree_succ_notMem A pA pB hi] at h
          dsimp only at h
          split_ifs at h with hj
          · exact hj
          · exact absurd h (Fin.succ_ne_zero _)
      have hle1 := Finset.card_le_card hsub
      have hle2 := Finset.card_union_le
        ((Finset.univ.filter (fun j : Fin A.card => (j : ℕ) = 0)).image (fun j => (eA j).1.succ))
        ((Finset.univ.filter (fun j : Fin Aᶜ.card => (j : ℕ) = 0)).image (fun j => (eB j).1.succ))
      have hcA : ((Finset.univ.filter (fun j : Fin A.card => (j : ℕ) = 0)).image
          (fun j => (eA j).1.succ)).card ≤ 1 := by
        calc
          _ ≤ (Finset.univ.filter (fun j : Fin A.card => (j : ℕ) = 0)).card := Finset.card_image_le
          _ ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
            simp only [Finset.mem_filter] at ha hb
            exact Fin.ext (ha.2.trans hb.2.symm))
      have hcB : ((Finset.univ.filter (fun j : Fin Aᶜ.card => (j : ℕ) = 0)).image
          (fun j => (eB j).1.succ)).card ≤ 1 := by
        calc
          _ ≤ (Finset.univ.filter (fun j : Fin Aᶜ.card => (j : ℕ) = 0)).card := Finset.card_image_le
          _ ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
            simp only [Finset.mem_filter] at ha hb
            exact Fin.ext (ha.2.trans hb.2.symm))
      omega
    | succ i =>
      by_cases hi : i ∈ A
      · have hle : (Finset.univ.filter (fun x : Fin (n + 1) =>
              0 < (x : ℕ) ∧ glueTree A pA pB x = i.succ)).card ≤
            (Finset.univ.filter (fun j : Fin A.card =>
              0 < (j : ℕ) ∧ pA j = eA.symm ⟨i, hi⟩)).card := by
          apply Finset.card_le_card_of_injOn (fun x : Fin (n + 1) =>
            if hx : 0 < (x : ℕ) then
              let k : Fin n := ⟨(x : ℕ) - 1, by have := x.isLt; omega⟩
              if hk : k ∈ A then eA.symm ⟨k, hk⟩ else eA.symm ⟨i, hi⟩
            else eA.symm ⟨i, hi⟩)
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hx.1.ne')
            have hkA : k ∈ A := by
              by_contra hk
              have h := hx.2
              rw [glueTree_succ_notMem A pA pB hk] at h
              dsimp only at h
              split_ifs at h with hj
              · exact absurd h.symm (Fin.succ_ne_zero _)
              · have hmem := (eB (pB (eB.symm ⟨k, Finset.mem_compl.mpr hk⟩))).2
                have heq : (eB (pB (eB.symm ⟨k, Finset.mem_compl.mpr hk⟩))).1 = i :=
                  Fin.succ_injective _ h
                rw [heq] at hmem
                exact (Finset.mem_compl.mp hmem) hi
            have h := hx.2
            rw [glueTree_succ_mem A pA pB hkA] at h
            dsimp only at h
            split_ifs at h with hj
            · exact absurd h.symm (Fin.succ_ne_zero _)
            · simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, hkA]
              refine ⟨Nat.pos_of_ne_zero hj, ?_⟩
              have heq : (eA (pA (eA.symm ⟨k, hkA⟩))).1 = i := Fin.succ_injective _ h
              apply eA.injective
              rw [OrderIso.apply_symm_apply]
              exact Subtype.ext heq
          · intro x₁ hx₁ x₂ hx₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
            obtain ⟨k₁, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hx₁.1.ne')
            obtain ⟨k₂, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hx₂.1.ne')
            have hk₁ : k₁ ∈ A := by
              by_contra hk
              have h := hx₁.2
              rw [glueTree_succ_notMem A pA pB hk] at h
              dsimp only at h
              split_ifs at h with hj
              · exact absurd h.symm (Fin.succ_ne_zero _)
              · have hmem := (eB (pB (eB.symm ⟨k₁, Finset.mem_compl.mpr hk⟩))).2
                rw [Fin.succ_injective _ h] at hmem
                exact (Finset.mem_compl.mp hmem) hi
            have hk₂ : k₂ ∈ A := by
              by_contra hk
              have h := hx₂.2
              rw [glueTree_succ_notMem A pA pB hk] at h
              dsimp only at h
              split_ifs at h with hj
              · exact absurd h.symm (Fin.succ_ne_zero _)
              · have hmem := (eB (pB (eB.symm ⟨k₂, Finset.mem_compl.mpr hk⟩))).2
                rw [Fin.succ_injective _ h] at hmem
                exact (Finset.mem_compl.mp hmem) hi
            simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
              hk₁, hk₂] at heq
            have hsub := eA.symm.injective heq
            exact congrArg Fin.succ (congrArg Subtype.val hsub)
        exact le_trans hle (hpA.2.2 (eA.symm ⟨i, hi⟩))
      · have hle : (Finset.univ.filter (fun x : Fin (n + 1) =>
              0 < (x : ℕ) ∧ glueTree A pA pB x = i.succ)).card ≤
            (Finset.univ.filter (fun j : Fin Aᶜ.card =>
              0 < (j : ℕ) ∧ pB j = eB.symm ⟨i, Finset.mem_compl.mpr hi⟩)).card := by
          apply Finset.card_le_card_of_injOn (fun x : Fin (n + 1) =>
            if hx : 0 < (x : ℕ) then
              let k : Fin n := ⟨(x : ℕ) - 1, by have := x.isLt; omega⟩
              if hk : k ∈ Aᶜ then eB.symm ⟨k, hk⟩ else eB.symm ⟨i, Finset.mem_compl.mpr hi⟩
            else eB.symm ⟨i, Finset.mem_compl.mpr hi⟩)
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hx.1.ne')
            have hkB : k ∉ A := by
              intro hk
              have h := hx.2
              rw [glueTree_succ_mem A pA pB hk] at h
              dsimp only at h
              split_ifs at h with hj
              · exact absurd h.symm (Fin.succ_ne_zero _)
              · have hmem := (eA (pA (eA.symm ⟨k, hk⟩))).2
                rw [Fin.succ_injective _ h] at hmem
                exact hi hmem
            have hkBc : k ∈ Aᶜ := Finset.mem_compl.mpr hkB
            have h := hx.2
            rw [glueTree_succ_notMem A pA pB hkB] at h
            dsimp only at h
            split_ifs at h with hj
            · exact absurd h.symm (Fin.succ_ne_zero _)
            · simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, hkBc]
              refine ⟨Nat.pos_of_ne_zero hj, ?_⟩
              have heq : (eB (pB (eB.symm ⟨k, hkBc⟩))).1 = i := Fin.succ_injective _ h
              apply eB.injective
              rw [OrderIso.apply_symm_apply]
              exact Subtype.ext heq
          · intro x₁ hx₁ x₂ hx₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
            obtain ⟨k₁, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hx₁.1.ne')
            obtain ⟨k₂, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hx₂.1.ne')
            have hk₁ : k₁ ∉ A := by
              intro hk
              have h := hx₁.2
              rw [glueTree_succ_mem A pA pB hk] at h
              dsimp only at h
              split_ifs at h with hj
              · exact absurd h.symm (Fin.succ_ne_zero _)
              · have hmem := (eA (pA (eA.symm ⟨k₁, hk⟩))).2
                rw [Fin.succ_injective _ h] at hmem
                exact hi hmem
            have hk₂ : k₂ ∉ A := by
              intro hk
              have h := hx₂.2
              rw [glueTree_succ_mem A pA pB hk] at h
              dsimp only at h
              split_ifs at h with hj
              · exact absurd h.symm (Fin.succ_ne_zero _)
              · have hmem := (eA (pA (eA.symm ⟨k₂, hk⟩))).2
                rw [Fin.succ_injective _ h] at hmem
                exact hi hmem
            have hk₁c : k₁ ∈ Aᶜ := Finset.mem_compl.mpr hk₁
            have hk₂c : k₂ ∈ Aᶜ := Finset.mem_compl.mpr hk₂
            simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
              hk₁c, hk₂c] at heq
            have hsub := eB.symm.injective heq
            exact congrArg Fin.succ (congrArg Subtype.val hsub)
        exact le_trans hle (hpB.2.2 (eB.symm ⟨i, Finset.mem_compl.mpr hi⟩))

private lemma rootChild_glueTree_mem {n : ℕ} (A : Finset (Fin n))
    {pA : Fin A.card → Fin A.card} {pB : Fin Aᶜ.card → Fin Aᶜ.card}
    (hpA : IsTree pA) (hpB : IsTree pB) (hA : A.Nonempty) :
    ∀ i : Fin n, i ∈ A →
      rootChild (glueTree A pA pB) (glueTree_isTree A hpA hpB) i.succ =
        ((A.orderIsoOfFin rfl) ⟨0, hA.card_pos⟩).1.succ := by
  let eA := A.orderIsoOfFin rfl
  intro i hi
  induction hjn : ((eA.symm ⟨i, hi⟩ : Fin A.card) : ℕ) using Nat.strong_induction_on
    generalizing i hi with
  | h k ih =>
    by_cases hk : k = 0
    · have hj0 : eA.symm ⟨i, hi⟩ = ⟨0, hA.card_pos⟩ := Fin.ext (hjn.trans hk)
      have hp0 : glueTree A pA pB i.succ = 0 := by
        rw [glueTree_succ_mem A pA pB hi]
        change (if ((eA.symm ⟨i, hi⟩ : Fin A.card) : ℕ) = 0 then 0 else _) = 0
        rw [if_pos (hjn.trans hk)]
      rw [rootChild_of_parent_zero _ _ (Nat.succ_pos _) hp0]
      have hi_eq : (eA ⟨0, hA.card_pos⟩).1 = i := by
        rw [← hj0, OrderIso.apply_symm_apply]
      rw [hi_eq]
    · have hjpos : 0 < ((eA.symm ⟨i, hi⟩ : Fin A.card) : ℕ) := by omega
      have hpar : glueTree A pA pB i.succ = (eA (pA (eA.symm ⟨i, hi⟩))).1.succ := by
        rw [glueTree_succ_mem A pA pB hi]
        dsimp only
        rw [if_neg hjpos.ne']
      rw [rootChild_of_parent_pos _ _ (Nat.succ_pos _) (by rw [hpar]; exact Nat.succ_pos _), hpar]
      have hlt : (pA (eA.symm ⟨i, hi⟩) : ℕ) < k := by
        rw [← hjn]
        exact hpA.2.1 _ hjpos
      exact ih _ hlt (eA (pA (eA.symm ⟨i, hi⟩))).1 (eA (pA (eA.symm ⟨i, hi⟩))).2
        (congrArg Fin.val (orderIso_symm_mk A _))

private lemma rootChild_glueTree_notMem {n : ℕ} (A : Finset (Fin n))
    {pA : Fin A.card → Fin A.card} {pB : Fin Aᶜ.card → Fin Aᶜ.card}
    (hpA : IsTree pA) (hpB : IsTree pB) (hB : Aᶜ.Nonempty) :
    ∀ i : Fin n, i ∉ A →
      rootChild (glueTree A pA pB) (glueTree_isTree A hpA hpB) i.succ =
        ((Aᶜ.orderIsoOfFin rfl) ⟨0, hB.card_pos⟩).1.succ := by
  let eB := Aᶜ.orderIsoOfFin rfl
  intro i hi
  have hi' : i ∈ Aᶜ := Finset.mem_compl.mpr hi
  induction hjn : ((eB.symm ⟨i, hi'⟩ : Fin Aᶜ.card) : ℕ) using Nat.strong_induction_on
    generalizing i hi hi' with
  | h k ih =>
    by_cases hk : k = 0
    · have hj0 : eB.symm ⟨i, hi'⟩ = ⟨0, hB.card_pos⟩ := Fin.ext (hjn.trans hk)
      have hp0 : glueTree A pA pB i.succ = 0 := by
        rw [glueTree_succ_notMem A pA pB hi]
        change (if ((eB.symm ⟨i, hi'⟩ : Fin Aᶜ.card) : ℕ) = 0 then 0 else _) = 0
        rw [if_pos (hjn.trans hk)]
      rw [rootChild_of_parent_zero _ _ (Nat.succ_pos _) hp0]
      have hi_eq : (eB ⟨0, hB.card_pos⟩).1 = i := by
        rw [← hj0, OrderIso.apply_symm_apply]
      rw [hi_eq]
    · have hjpos : 0 < ((eB.symm ⟨i, hi'⟩ : Fin Aᶜ.card) : ℕ) := by omega
      have hpar : glueTree A pA pB i.succ = (eB (pB (eB.symm ⟨i, hi'⟩))).1.succ := by
        rw [glueTree_succ_notMem A pA pB hi]
        dsimp only
        rw [if_neg hjpos.ne']
      rw [rootChild_of_parent_pos _ _ (Nat.succ_pos _) (by rw [hpar]; exact Nat.succ_pos _), hpar]
      have hlt : (pB (eB.symm ⟨i, hi'⟩) : ℕ) < k := by
        rw [← hjn]
        exact hpB.2.1 _ hjpos
      have hmem := (eB (pB (eB.symm ⟨i, hi'⟩))).2
      exact ih _ hlt (eB (pB (eB.symm ⟨i, hi'⟩))).1 (Finset.mem_compl.mp hmem) hmem
        (congrArg Fin.val (orderIso_symm_mk Aᶜ _))

private lemma recurrence (n : ℕ) (hn : 1 ≤ n) :
    2 * count (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * count k * count (n - k) := by
  let T (m : ℕ) := Finset.univ.filter (@IsTree m)
  have hL : 2 * count (n + 1) = ((Finset.univ : Finset Bool) ×ˢ T (n + 1)).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, count_eq_card_filter]
  have hR_sum :
      ∑ k ∈ Finset.range (n + 1), n.choose k * count k * count (n - k) =
      ∑ A : Finset (Fin n), count A.card * count Aᶜ.card := by
    have h1 : ∑ A : Finset (Fin n), count A.card * count Aᶜ.card =
        ∑ k ∈ Finset.range (n + 1),
          ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = k),
            count A.card * count Aᶜ.card := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : Finset (Fin n) => A.card)]
      intro A _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using A.card_le_univ))
    rw [h1]
    apply Finset.sum_congr rfl
    intro k hk
    have hconst : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = k),
        count A.card * count Aᶜ.card = count k * count (n - k) := by
      intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      rw [hA, Finset.card_compl, Fintype.card_fin, hA]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hcard_pow : ((Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = k)).card =
        n.choose k := by
      have heq : (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = k) =
          Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
        ext A
        simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_pow, mul_assoc]
  rw [hL, hR_sum]
  let RHS := (Finset.univ : Finset (Finset (Fin n))).sigma (fun A => T A.card ×ˢ T Aᶜ.card)
  have hRHS_card : RHS.card = ∑ A : Finset (Fin n), count A.card * count Aᶜ.card := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro A _
    rw [Finset.card_product, count_eq_card_filter, count_eq_card_filter]
  rw [← hRHS_card]
  symm
  refine Finset.card_bij
    (fun (x : Σ A : Finset (Fin n), (Fin A.card → Fin A.card) × (Fin Aᶜ.card → Fin Aᶜ.card)) _ =>
      (decide ((⟨0, by omega⟩ : Fin n) ∉ x.1), glueTree x.1 x.2.1 x.2.2))
    ?_ ?_ ?_
  · intro x hx
    simp only [RHS, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, T,
      Finset.mem_filter] at hx ⊢
    exact glueTree_isTree x.1 hx.1 hx.2
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [RHS, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, T,
      Finset.mem_filter] at hx₁ hx₂
    rcases x₁ with ⟨A₁, pA₁, pB₁⟩
    rcases x₂ with ⟨A₂, pA₂, pB₂⟩
    dsimp only at hx₁ hx₂ heq
    have hdec : decide ((⟨0, by omega⟩ : Fin n) ∉ A₁) = decide ((⟨0, by omega⟩ : Fin n) ∉ A₂) :=
      congrArg Prod.fst heq
    have hglue : glueTree A₁ pA₁ pB₁ = glueTree A₂ pA₂ pB₂ := congrArg Prod.snd heq
    have h0_iff : ((⟨0, by omega⟩ : Fin n) ∈ A₁) ↔ ((⟨0, by omega⟩ : Fin n) ∈ A₂) := by
      by_cases h1 : (⟨0, by omega⟩ : Fin n) ∈ A₁ <;> by_cases h2 : (⟨0, by omega⟩ : Fin n) ∈ A₂ <;>
        simp_all
    have hA_eq : A₁ = A₂ := by
      ext i
      have hrc : rootChild (glueTree A₁ pA₁ pB₁) (glueTree_isTree A₁ hx₁.1 hx₁.2) i.succ =
          rootChild (glueTree A₂ pA₂ pB₂) (glueTree_isTree A₂ hx₂.1 hx₂.2) i.succ := by
        congr 1
      have hrc_iff : ∀ (A : Finset (Fin n)) (pA : Fin A.card → Fin A.card)
          (pB : Fin Aᶜ.card → Fin Aᶜ.card) (hpA : IsTree pA) (hpB : IsTree pB),
          (rootChild (glueTree A pA pB) (glueTree_isTree A hpA hpB) i.succ = ⟨1, by omega⟩) ↔
          (i ∈ A ↔ (⟨0, by omega⟩ : Fin n) ∈ A) := by
        intro A pA pB hpA hpB
        by_cases h0A : (⟨0, by omega⟩ : Fin n) ∈ A
        · have hA_ne : A.Nonempty := ⟨⟨0, by omega⟩, h0A⟩
          have hminA : ((A.orderIsoOfFin rfl) ⟨0, hA_ne.card_pos⟩).1 = ⟨0, by omega⟩ := by
            apply le_antisymm
            · have h0le : (⟨0, hA_ne.card_pos⟩ : Fin A.card) ≤
                  (A.orderIsoOfFin rfl).symm ⟨⟨0, by omega⟩, h0A⟩ :=
                Nat.zero_le _
              have hmono := (A.orderIsoOfFin rfl).monotone h0le
              rw [OrderIso.apply_symm_apply] at hmono
              exact hmono
            · exact Nat.zero_le _
          by_cases hiA : i ∈ A
          · simp only [hiA, h0A, iff_true]
            rw [rootChild_glueTree_mem A hpA hpB hA_ne i hiA, hminA]
            rfl
          · have hB_ne : Aᶜ.Nonempty := ⟨i, Finset.mem_compl.mpr hiA⟩
            rw [rootChild_glueTree_notMem A hpA hpB hB_ne i hiA]
            simp only [hiA, h0A, false_iff, not_true_eq_false, iff_false]
            intro h1
            have hmem := ((Aᶜ.orderIsoOfFin rfl) ⟨0, hB_ne.card_pos⟩).2
            have heq0 : ((Aᶜ.orderIsoOfFin rfl) ⟨0, hB_ne.card_pos⟩).1 = ⟨0, by omega⟩ := by
              apply Fin.ext
              have := congrArg Fin.val h1
              simp at this
              exact this
            rw [heq0] at hmem
            exact (Finset.mem_compl.mp hmem) h0A
        · have hB_ne : Aᶜ.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_compl.mpr h0A⟩
          have hminB : ((Aᶜ.orderIsoOfFin rfl) ⟨0, hB_ne.card_pos⟩).1 = ⟨0, by omega⟩ := by
            apply le_antisymm
            · have h0le : (⟨0, hB_ne.card_pos⟩ : Fin Aᶜ.card) ≤
                  (Aᶜ.orderIsoOfFin rfl).symm ⟨⟨0, by omega⟩, Finset.mem_compl.mpr h0A⟩ :=
                Nat.zero_le _
              have hmono := (Aᶜ.orderIsoOfFin rfl).monotone h0le
              rw [OrderIso.apply_symm_apply] at hmono
              exact hmono
            · exact Nat.zero_le _
          by_cases hiA : i ∈ A
          · have hA_ne : A.Nonempty := ⟨i, hiA⟩
            rw [rootChild_glueTree_mem A hpA hpB hA_ne i hiA]
            simp only [hiA, h0A, iff_false, not_true_eq_false]
            intro h1
            have hmem := ((A.orderIsoOfFin rfl) ⟨0, hA_ne.card_pos⟩).2
            have heq0 : ((A.orderIsoOfFin rfl) ⟨0, hA_ne.card_pos⟩).1 = ⟨0, by omega⟩ := by
              apply Fin.ext
              have := congrArg Fin.val h1
              simp at this
              exact this
            rw [heq0] at hmem
            exact h0A hmem
          · simp only [hiA, h0A, iff_true]
            rw [rootChild_glueTree_notMem A hpA hpB hB_ne i hiA, hminB]
            rfl
      have h1 := hrc_iff A₁ pA₁ pB₁ hx₁.1 hx₁.2
      have h2 := hrc_iff A₂ pA₂ pB₂ hx₂.1 hx₂.2
      rw [hrc] at h1
      have hiff := h1.symm.trans h2
      tauto
    subst hA_eq
    have hpA_eq : pA₁ = pA₂ := by
      funext j
      by_cases hj : (j : ℕ) = 0
      · rw [hx₁.1.1 j hj, hx₂.1.1 j hj]
      · let eA := A₁.orderIsoOfFin rfl
        have h := congrFun hglue (eA j).1.succ
        rw [glueTree_succ_mem A₁ pA₁ pB₁ (eA j).2, glueTree_succ_mem A₁ pA₂ pB₂ (eA j).2] at h
        dsimp only at h
        rw [orderIso_symm_mk A₁ j, if_neg hj, if_neg hj] at h
        have h1 : (eA (pA₁ j)).1 = (eA (pA₂ j)).1 := Fin.succ_injective _ h
        exact eA.injective (Subtype.ext h1)
    have hpB_eq : pB₁ = pB₂ := by
      funext j
      by_cases hj : (j : ℕ) = 0
      · rw [hx₁.2.1 j hj, hx₂.2.1 j hj]
      · let eB := A₁ᶜ.orderIsoOfFin rfl
        have hmem : (eB j).1 ∉ A₁ := Finset.mem_compl.mp (eB j).2
        have h := congrFun hglue (eB j).1.succ
        rw [glueTree_succ_notMem A₁ pA₁ pB₁ hmem, glueTree_succ_notMem A₁ pA₂ pB₂ hmem] at h
        dsimp only at h
        have hmk : (A₁ᶜ.orderIsoOfFin rfl).symm ⟨(eB j).1, Finset.mem_compl.mpr hmem⟩ = j :=
          orderIso_symm_mk A₁ᶜ j
        rw [hmk, if_neg hj, if_neg hj] at h
        have h1 : (eB (pB₁ j)).1 = (eB (pB₂ j)).1 := Fin.succ_injective _ h
        exact eB.injective (Subtype.ext h1)
    subst hpA_eq
    subst hpB_eq
    rfl
  · rintro ⟨b, p⟩ hbp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, T, Finset.mem_filter] at hbp
    let S₁ : Finset (Fin n) :=
      Finset.univ.filter (fun i : Fin n => rootChild p hbp i.succ = ⟨1, by omega⟩)
    let A : Finset (Fin n) := if b then S₁ᶜ else S₁
    have h0S₁ : (⟨0, by omega⟩ : Fin n) ∈ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact rootChild_one hn p hbp
    have hb_eq : decide ((⟨0, by omega⟩ : Fin n) ∉ A) = b := by
      cases b <;> simp [A, h0S₁]
    have hS₁_closed : ∀ i ∈ S₁, (p i.succ : ℕ) ≠ 0 →
        (⟨(p i.succ : ℕ) - 1, by have := i.isLt; have := (p i.succ).isLt; omega⟩ : Fin n) ∈ S₁ := by
      intro i hi hp0
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hsucc : (⟨(p i.succ : ℕ) - 1, by
          have := i.isLt; have := (p i.succ).isLt; omega⟩ : Fin n).succ = p i.succ := by
        apply Fin.ext
        change (p i.succ : ℕ) - 1 + 1 = (p i.succ : ℕ)
        omega
      rw [hsucc, ← rootChild_of_parent_pos p hbp (Nat.succ_pos _) (Nat.pos_of_ne_zero hp0)]
      exact hi
    have hS₁c_closed : ∀ i ∈ S₁ᶜ, (p i.succ : ℕ) ≠ 0 →
        (⟨(p i.succ : ℕ) - 1, by have := i.isLt; have := (p i.succ).isLt; omega⟩ : Fin n) ∈ S₁ᶜ := by
      intro i hi hp0
      simp only [Finset.mem_compl, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hsucc : (⟨(p i.succ : ℕ) - 1, by
          have := i.isLt; have := (p i.succ).isLt; omega⟩ : Fin n).succ = p i.succ := by
        apply Fin.ext
        change (p i.succ : ℕ) - 1 + 1 = (p i.succ : ℕ)
        omega
      rw [hsucc, ← rootChild_of_parent_pos p hbp (Nat.succ_pos _) (Nat.pos_of_ne_zero hp0)]
      exact hi
    have hS₁_root : ∀ i ∈ S₁, p i.succ = 0 → ∀ i' ∈ S₁, i ≤ i' := by
      intro i hi hpi i' hi'
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      have h1 : i.succ = ⟨1, by omega⟩ := by
        rw [← rootChild_of_parent_zero p hbp (Nat.succ_pos _) hpi, hi]
      have hle := (rootChild_spec p hbp i'.succ (Nat.succ_pos _)).2.2
      rw [hi', ← h1] at hle
      exact Fin.succ_le_succ_iff.mp hle
    have hS₁c_root : ∀ i ∈ S₁ᶜ, p i.succ = 0 → ∀ i' ∈ S₁ᶜ, i ≤ i' := by
      intro i hi hpi i' hi'
      simp only [Finset.mem_compl, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      have hrc_eq := rootChild_unique_other hn p hbp (Nat.succ_pos i) (Nat.succ_pos i') hi hi'
      rw [rootChild_of_parent_zero p hbp (Nat.succ_pos _) hpi] at hrc_eq
      have hle := (rootChild_spec p hbp i'.succ (Nat.succ_pos _)).2.2
      rw [← hrc_eq] at hle
      exact Fin.succ_le_succ_iff.mp hle
    have hA_closed : ∀ i ∈ A, (p i.succ : ℕ) ≠ 0 →
        (⟨(p i.succ : ℕ) - 1, by have := i.isLt; have := (p i.succ).isLt; omega⟩ : Fin n) ∈ A := by
      cases b
      · simpa [A] using hS₁_closed
      · simpa [A] using hS₁c_closed
    have hAc_closed : ∀ i ∈ Aᶜ, (p i.succ : ℕ) ≠ 0 →
        (⟨(p i.succ : ℕ) - 1, by have := i.isLt; have := (p i.succ).isLt; omega⟩ : Fin n) ∈ Aᶜ := by
      cases b
      · simpa [A] using hS₁c_closed
      · simpa [A] using hS₁_closed
    have hA_root : ∀ i ∈ A, p i.succ = 0 → ∀ i' ∈ A, i ≤ i' := by
      cases b
      · simpa [A] using hS₁_root
      · simpa [A] using hS₁c_root
    have hAc_root : ∀ i ∈ Aᶜ, p i.succ = 0 → ∀ i' ∈ Aᶜ, i ≤ i' := by
      cases b
      · simpa [A] using hS₁c_root
      · simpa [A] using hS₁_root
    let pA := restrictTree p A hA_closed
    let pB := restrictTree p Aᶜ hAc_closed
    refine ⟨⟨A, pA, pB⟩, ?_, ?_⟩
    · simp only [RHS, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, T,
        Finset.mem_filter]
      exact ⟨restrictTree_isTree p hbp A hA_root hA_closed,
             restrictTree_isTree p hbp Aᶜ hAc_root hAc_closed⟩
    · apply Prod.ext
      · exact hb_eq
      · change glueTree A pA pB = p
        funext v
        cases v using Fin.cases with
        | zero => rw [glueTree_zero, hbp.1 0 rfl]
        | succ i =>
          by_cases hi : i ∈ A
          · rw [glueTree_succ_mem A pA pB hi]
            let eA := A.orderIsoOfFin rfl
            let j := eA.symm ⟨i, hi⟩
            change (if (j : ℕ) = 0 then 0 else (eA (pA j)).1.succ) = p i.succ
            by_cases hj : (j : ℕ) = 0
            · rw [if_pos hj]
              by_contra hne
              have hp0 : (p i.succ : ℕ) ≠ 0 := fun h => hne (Fin.ext h).symm
              let k : Fin n := ⟨(p i.succ : ℕ) - 1, by have := i.isLt; have := (p i.succ).isLt; omega⟩
              have hkA : k ∈ A := hA_closed i hi hp0
              have hklt : k < i := by
                apply Fin.lt_def.mpr
                have := hbp.2.1 i.succ (Nat.succ_pos _)
                change (p i.succ : ℕ) - 1 < (i : ℕ)
                have : (p i.succ : ℕ) < (i : ℕ) + 1 := this
                omega
              have hjk : eA.symm ⟨k, hkA⟩ < j := eA.symm.lt_iff_lt.mpr hklt
              have : (eA.symm ⟨k, hkA⟩ : ℕ) < (j : ℕ) := hjk
              omega
            · rw [if_neg hj]
              have hp0 : (p i.succ : ℕ) ≠ 0 := by
                intro hpz
                have hmin := hA_root i hi (Fin.ext hpz) (eA ⟨0, by omega⟩).1 (eA ⟨0, by omega⟩).2
                have hle : j ≤ ⟨0, by omega⟩ := by
                  have hsub : (⟨i, hi⟩ : {x // x ∈ A}) ≤ eA ⟨0, by omega⟩ := hmin
                  have := eA.symm.le_iff_le.mpr hsub
                  rwa [OrderIso.symm_apply_apply] at this
                have : (j : ℕ) ≤ 0 := hle
                omega
              have heji : (eA j).1 = i := by
                change (eA (eA.symm ⟨i, hi⟩)).1 = i
                rw [OrderIso.apply_symm_apply]
              have hpAj : pA j = eA.symm ⟨⟨(p i.succ : ℕ) - 1, by
                  have := i.isLt; have := (p i.succ).isLt; omega⟩, hA_closed i hi hp0⟩ := by
                dsimp only [pA, restrictTree]
                rw [dif_neg hj]
                have hp0' : (p (eA j).1.succ : ℕ) ≠ 0 := by rw [heji]; exact hp0
                rw [dif_neg hp0']
                congr 1
                apply Subtype.ext
                apply Fin.ext
                change (p (eA j).1.succ : ℕ) - 1 = (p i.succ : ℕ) - 1
                rw [heji]
              rw [hpAj]
              rw [OrderIso.apply_symm_apply]
              apply Fin.ext
              change (p i.succ : ℕ) - 1 + 1 = (p i.succ : ℕ)
              omega
          · rw [glueTree_succ_notMem A pA pB hi]
            let eB := Aᶜ.orderIsoOfFin rfl
            have hi' : i ∈ Aᶜ := Finset.mem_compl.mpr hi
            let j := eB.symm ⟨i, hi'⟩
            change (if (j : ℕ) = 0 then 0 else (eB (pB j)).1.succ) = p i.succ
            by_cases hj : (j : ℕ) = 0
            · rw [if_pos hj]
              by_contra hne
              have hp0 : (p i.succ : ℕ) ≠ 0 := fun h => hne (Fin.ext h).symm
              let k : Fin n := ⟨(p i.succ : ℕ) - 1, by have := i.isLt; have := (p i.succ).isLt; omega⟩
              have hkB : k ∈ Aᶜ := hAc_closed i hi' hp0
              have hklt : k < i := by
                apply Fin.lt_def.mpr
                have := hbp.2.1 i.succ (Nat.succ_pos _)
                change (p i.succ : ℕ) - 1 < (i : ℕ)
                have : (p i.succ : ℕ) < (i : ℕ) + 1 := this
                omega
              have hjk : eB.symm ⟨k, hkB⟩ < j := eB.symm.lt_iff_lt.mpr hklt
              have : (eB.symm ⟨k, hkB⟩ : ℕ) < (j : ℕ) := hjk
              omega
            · rw [if_neg hj]
              have hp0 : (p i.succ : ℕ) ≠ 0 := by
                intro hpz
                have hmin := hAc_root i hi' (Fin.ext hpz) (eB ⟨0, by omega⟩).1 (eB ⟨0, by omega⟩).2
                have hle : j ≤ ⟨0, by omega⟩ := by
                  have hsub : (⟨i, hi'⟩ : {x // x ∈ Aᶜ}) ≤ eB ⟨0, by omega⟩ := hmin
                  have := eB.symm.le_iff_le.mpr hsub
                  rwa [OrderIso.symm_apply_apply] at this
                have : (j : ℕ) ≤ 0 := hle
                omega
              have heji : (eB j).1 = i := by
                change (eB (eB.symm ⟨i, hi'⟩)).1 = i
                rw [OrderIso.apply_symm_apply]
              have hpBj : pB j = eB.symm ⟨⟨(p i.succ : ℕ) - 1, by
                  have := i.isLt; have := (p i.succ).isLt; omega⟩, hAc_closed i hi' hp0⟩ := by
                dsimp only [pB, restrictTree]
                rw [dif_neg hj]
                have hp0' : (p (eB j).1.succ : ℕ) ≠ 0 := by rw [heji]; exact hp0
                rw [dif_neg hp0']
                congr 1
                apply Subtype.ext
                apply Fin.ext
                change (p (eB j).1.succ : ℕ) - 1 = (p i.succ : ℕ) - 1
                rw [heji]
              rw [hpBj]
              rw [OrderIso.apply_symm_apply]
              apply Fin.ext
              change (p i.succ : ℕ) - 1 + 1 = (p i.succ : ℕ)
              omega

theorem OMA.solution : type_of% @OMA.S_mo_196734.main := by
  have hfun : (fun n => if n = 0 then 1 else count n) = count := by
    funext n
    by_cases hn : n = 0
    · simp [hn, count_zero]
    · simp [hn]
  rw [hfun]
  exact ⟨count_zero, count_one, recurrence⟩
