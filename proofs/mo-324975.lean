import OMAStatements.S_mo_324975

open scoped BigOperators
namespace OMA.S_mo_324975

def tblIndex {ν : YoungDiagram} {d : ℕ} (T : BoundedTableau ν d) (c : ↥ν.cells) : Fin d :=
  ⟨T.val c.val.1 c.val.2, T.property c.val c.property⟩

theorem tblIndex_inj {ν : YoungDiagram} {d : ℕ} :
    Function.Injective (tblIndex (ν := ν) (d := d)) := by
  intro S T h
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hc : (i, j) ∈ ν.cells
  · exact congrArg Fin.val (congrFun h ⟨(i,j),hc⟩)
  · have hm : (i,j) ∉ ν := fun hh => hc ((YoungDiagram.mem_cells _).2 hh)
    exact (S.val.zeros' hm).trans (T.val.zeros' hm).symm

noncomputable instance tblFinite (ν : YoungDiagram) (d : ℕ) : Fintype (BoundedTableau ν d) :=
  Fintype.ofInjective tblIndex tblIndex_inj

noncomputable def mon {ν : YoungDiagram} {d : ℕ} (t : Fin d → ℂ) (T : BoundedTableau ν d) : ℂ :=
  ∏ c : ↥ν.cells, t (tblIndex T c)

theorem eval_sum {d : ℕ} (μ : YoungDiagram) (t : Fin d → ℂ) :
    schurEval μ t = ∑ T : BoundedTableau (firstRows μ d) d, mon t T := by rfl

theorem mon_norm {ν : YoungDiagram} {d : ℕ} {t : Fin d → ℂ}
    (ht : ∀ i, ‖t i‖ = 1) (T : BoundedTableau ν d) : ‖mon t T‖ = 1 := by
  simp [mon, norm_prod, ht]

theorem all_ones_norm {d : ℕ} (μ : YoungDiagram) :
    ‖schurEval μ (fun _ : Fin d => 1)‖ = (Fintype.card (BoundedTableau (firstRows μ d) d) : ℝ) := by
  simp [eval_sum, mon, Finset.sum_const, nsmul_eq_mul]

theorem rowsMem {d : ℕ} {μ : YoungDiagram} {i j : ℕ} :
    (i,j) ∈ firstRows μ d ↔ (i,j) ∈ μ ∧ i < d := by
  simp only [← YoungDiagram.mem_cells, firstRows, Finset.mem_filter]

theorem col_height_le {d : ℕ} {ν : YoungDiagram} (hν : ∀ {i j : ℕ}, (i,j) ∈ ν → i < d) (j : ℕ) :
    ν.colLen j ≤ d := by
  by_contra! h
  exact (Nat.lt_irrefl d) (hν (YoungDiagram.mem_iff_lt_colLen.mpr h))

theorem col_exists {d : ℕ} {μ : YoungDiagram} (h : ∃ i j : Fin d, μ.rowLen i.val ≠ μ.rowLen j.val) :
    ∃ c : ℕ, 0 < (firstRows μ d).colLen c ∧ (firstRows μ d).colLen c < d := by
  obtain ⟨i,j,h⟩ := h
  have hgap : ∃ i j : Fin d, μ.rowLen j.val < μ.rowLen i.val := by
    rcases lt_or_gt_of_ne h with hh | hh
    · exact ⟨j,i,hh⟩
    · exact ⟨i,j,hh⟩
  obtain ⟨i,j,hij⟩ := hgap
  let c := μ.rowLen j.val
  refine ⟨c, ?_, ?_⟩
  · have hi : (i.val,c) ∈ firstRows μ d := rowsMem.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hij, i.isLt⟩
    exact Nat.zero_lt_of_lt (YoungDiagram.mem_iff_lt_colLen.mp hi)
  · have hj : ¬ j.val < (firstRows μ d).colLen c := by
      intro hj
      exact (lt_irrefl c) (YoungDiagram.mem_iff_lt_rowLen.mp (rowsMem.mp (YoungDiagram.mem_iff_lt_colLen.mpr hj)).1)
    omega

theorem increasing_bounds {m d : ℕ} {a : ℕ → ℕ}
    (ha : ∀ i j, i < j → j < m → a i < a j) (hb : ∀ i, i < m → a i < d)
    (i : ℕ) (hi : i < m) : i ≤ a i ∧ a i + (m - i) ≤ d := by
  have hdiff : ∀ k n, k + n < m → a k + n ≤ a (k+n) := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h₁ := ih (by omega)
      have h₂ := ha (k+n) (k+(n+1)) (by omega) hn
      omega
  have h₁ := hdiff 0 i (by omega)
  simp only [Nat.zero_add] at h₁
  have h₂ := hdiff i (m-1-i) (by omega)
  have h₃ := hb (i + (m-1-i)) (by omega)
  omega

theorem equal_rows_forced {d : ℕ} {μ : YoungDiagram}
    (he : ∀ i j : Fin d, μ.rowLen i.val = μ.rowLen j.val)
    (T : BoundedTableau (firstRows μ d) d) {i j : ℕ} (hij : (i,j) ∈ firstRows μ d) : T.val i j = i := by
  have hi : i < d := (rowsMem.mp hij).2
  have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp (rowsMem.mp hij).1
  have hall : ∀ k, k < d → (k,j) ∈ firstRows μ d := by
    intro k hk
    refine rowsMem.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr ?_, hk⟩
    simpa only [he ⟨k,hk⟩ ⟨i,hi⟩] using hj
  have hb := increasing_bounds (a := fun k => T.val k j)
    (fun k l hkl hl => T.val.col_strict hkl (hall l hl))
    (fun k hk => T.property (k,j) ((YoungDiagram.mem_cells _).2 (hall k hk))) i hi
  omega

theorem equal_rows_norm {d : ℕ} {μ : YoungDiagram}
    (he : ∀ i j : Fin d, μ.rowLen i.val = μ.rowLen j.val)
    {t : Fin d → ℂ} (ht : ∀ i, ‖t i‖ = 1) : ‖schurEval μ t‖ = 1 := by
  classical
  let ν := firstRows μ d
  let T : BoundedTableau ν d := ⟨SemistandardYoungTableau.highestWeight ν, by
    rintro ⟨i,j⟩ h
    have hm := (YoungDiagram.mem_cells (i,j)).1 h
    simp only [SemistandardYoungTableau.highestWeight_apply, if_pos hm]
    exact (rowsMem.mp hm).2⟩
  have hU : (Finset.univ : Finset (BoundedTableau ν d)) = {T} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply tblIndex_inj
    funext p
    apply Fin.ext
    exact (equal_rows_forced he S ((YoungDiagram.mem_cells p.val).1 p.property)).trans
      (equal_rows_forced he T ((YoungDiagram.mem_cells p.val).1 p.property)).symm
  rw [eval_sum, hU, Finset.sum_singleton]
  exact mon_norm ht T

noncomputable def colEntry (ν : YoungDiagram) (d c : ℕ) (a : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if (i,j) ∈ ν then
    if j < c then i else if j = c then a i else d - ν.colLen j + i
  else 0

theorem num_in_col {ν : YoungDiagram} {i j : ℕ} (h : (i,j) ∈ ν) : i < ν.colLen j :=
  YoungDiagram.mem_iff_lt_colLen.mp h

noncomputable def fillCol {d : ℕ} {ν : YoungDiagram} (c : ℕ)
    (hν : ∀ {i j : ℕ}, (i,j) ∈ ν → i < d) (a : ℕ → ℕ)
    (ha : ∀ i j, i < j → j < ν.colLen c → a i < a j)
    (hb : ∀ i, i < ν.colLen c → a i < d) : BoundedTableau ν d := by
  classical
  have hheight := col_height_le hν
  have ab (i : ℕ) (hi : i < ν.colLen c) := increasing_bounds ha hb i hi
  refine ⟨⟨colEntry ν d c a, ?_, ?_, ?_⟩, ?_⟩
  · intro i j k hjk hk
    have hj : (i,j) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (hjk.trans (YoungDiagram.mem_iff_lt_rowLen.mp hk))
    simp only [colEntry, if_pos hj, if_pos hk]
    have hl := ν.colLen_anti j k hjk.le
    have hjc := num_in_col hj
    have hkc := num_in_col hk
    split_ifs with h₁ h₂ h₃ h₄ h₅
    all_goals try omega
    all_goals first
      | exact (ab i (by subst k; assumption)).1
      | have hci := ab i (by subst j; assumption)
        have hl' := ν.colLen_anti c k (by omega)
        omega
  · intro i k j hik hk
    have hi : (i,j) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr (hik.trans (num_in_col hk))
    simp only [colEntry, if_pos hi, if_pos hk]
    split_ifs
    all_goals first | omega | exact ha i k hik (by subst j; exact num_in_col hk)
  · intro i j h
    simp [colEntry,h]
  · rintro ⟨i,j⟩ h
    have hm := (YoungDiagram.mem_cells (i,j)).1 h
    change colEntry ν d c a i j < d
    simp only [colEntry, if_pos hm]
    have hc := num_in_col hm
    split_ifs
    · exact hν hm
    · subst j; exact hb i hc
    · have := hheight j
      omega

noncomputable def colRank {d : ℕ} (s : Finset (Fin d)) (k : ℕ) : ℕ :=
  if h : k < s.card then ((s.orderIsoOfFin rfl ⟨k,h⟩).val).val else 0

noncomputable def fillSet {d : ℕ} {ν : YoungDiagram} (c : ℕ)
    (hν : ∀ {i j : ℕ}, (i,j) ∈ ν → i < d)
    (s : Finset (Fin d)) (hs : s.card = ν.colLen c) : BoundedTableau ν d := by
  refine fillCol c hν (colRank s) ?_ ?_
  · intro i j hij hj
    rw [← hs] at hj
    rw [colRank, dif_pos (hij.trans hj), colRank, dif_pos hj]
    exact (s.orderIsoOfFin rfl).strictMono (show (⟨i,hij.trans hj⟩ : Fin s.card) < ⟨j,hj⟩ from hij)
  · intro i hi
    rw [← hs] at hi
    rw [colRank, dif_pos hi]
    exact (s.orderIsoOfFin rfl ⟨i,hi⟩).val.isLt

theorem fill_index {d : ℕ} {ν : YoungDiagram} (c : ℕ)
    (hν : ∀ {i j : ℕ}, (i,j) ∈ ν → i < d)
    (s : Finset (Fin d)) (hs : s.card = ν.colLen c) (p : ↥ν.cells) (hp : p.val.2 = c)
    (hps : p.val.1 < s.card) :
    tblIndex (fillSet c hν s hs) p = (s.orderIsoOfFin rfl ⟨p.val.1,hps⟩).val := by
  apply Fin.ext
  have hm : (p.val.1,p.val.2) ∈ ν := (YoungDiagram.mem_cells p.val).1 p.property
  change colEntry ν d c (colRank s) p.val.1 p.val.2 = _
  rw [colEntry, if_pos hm, hp]
  simp [colRank, hps]

noncomputable def offProd {d : ℕ} {ν : YoungDiagram} (c : ℕ) (t : Fin d → ℂ) (T : BoundedTableau ν d) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : ↥ν.cells => p.val.2 ≠ c), t (tblIndex T p)

theorem fill_prod {d : ℕ} {ν : YoungDiagram} (c : ℕ)
    (hν : ∀ {i j : ℕ}, (i,j) ∈ ν → i < d)
    (s : Finset (Fin d)) (hs : s.card = ν.colLen c) (t : Fin d → ℂ) :
    mon t (fillSet c hν s hs) = (∏ k ∈ s, t k) * offProd c t (fillSet c hν s hs) := by
  classical
  let T := fillSet c hν s hs
  change mon t T = _ * offProd c t T
  unfold mon offProd
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : ↥ν.cells => p.val.2 = c)]
  congr 1
  have hc (p : ↥ν.cells) (hp : p.val.2 = c) : p.val.1 < s.card := by
    have h := num_in_col ((YoungDiagram.mem_cells p.val).1 p.property)
    rwa [hp, ← hs] at h
  have hindex (p : ↥ν.cells) (hp : p.val.2 = c) :
      tblIndex T p = (s.orderIsoOfFin rfl ⟨p.val.1,hc p hp⟩).val := fill_index c hν s hs p hp _
  refine Finset.prod_bij (fun p _ => tblIndex T p) ?_ ?_ ?_ (by intros; rfl)
  · intro p hp
    rw [hindex p (Finset.mem_filter.mp hp).2]
    exact Subtype.property _
  · intro p hp q hq he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    rw [hindex p hp', hindex q hq'] at he
    have hh := (s.orderIsoOfFin rfl).injective (Subtype.ext he)
    exact Subtype.ext (Prod.ext (congrArg Fin.val hh) (hp'.trans hq'.symm))
  · intro k hk
    let l := (s.orderIsoOfFin rfl).symm ⟨k,hk⟩
    have hl : l.val < ν.colLen c := by rw [← hs]; exact l.isLt
    let p : ↥ν.cells := ⟨(l.val,c), (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_colLen.mpr hl)⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
    rw [hindex p rfl]
    exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨k,hk⟩)

theorem off_eq {d : ℕ} {ν : YoungDiagram} (c : ℕ)
    (hν : ∀ {i j : ℕ}, (i,j) ∈ ν → i < d)
    (s r : Finset (Fin d)) (hs : s.card = ν.colLen c) (hr : r.card = ν.colLen c) (t : Fin d → ℂ) :
    offProd c t (fillSet c hν s hs) = offProd c t (fillSet c hν r hr) := by
  unfold offProd
  apply Finset.prod_congr rfl
  intro p hp
  congr 1
  apply Fin.ext
  have hm := (YoungDiagram.mem_cells p.val).1 p.property
  have hn := (Finset.mem_filter.mp hp).2
  change colEntry ν d c (colRank s) p.val.1 p.val.2 = colEntry ν d c (colRank r) p.val.1 p.val.2
  simp [colEntry, hm, hn]

theorem two_mons {d : ℕ} {ν : YoungDiagram} (hν : ∀ {i j : ℕ}, (i,j) ∈ ν → i < d)
    (c : ℕ) (hc : 0 < ν.colLen c) (hc' : ν.colLen c < d)
    (t : Fin d → ℂ) (ht : ∀ k, ‖t k‖ = 1) (i j : Fin d) (htij : t i ≠ t j) :
    ∃ (T U : BoundedTableau ν d) (z : ℂ), T ≠ U ∧ ‖z‖ = 1 ∧ mon t T = t i * z ∧ mon t U = t j * z := by
  classical
  have hij : i ≠ j := fun h => htij (congrArg t h)
  let a : Finset (Fin d) := (Finset.univ.erase i).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin d)).erase i := by simp [Ne.symm hij]
  have ha : a.card = d - 2 := by
    simp only [a, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨b,hb,hcb⟩ := Finset.exists_subset_card_eq (s := a) (n := ν.colLen c - 1) (by omega)
  have hi : i ∉ b := by intro h; simpa [a] using hb h
  have hj' : j ∉ b := by intro h; simpa [a] using hb h
  have hci : (insert i b).card = ν.colLen c := by rw [Finset.card_insert_of_notMem hi]; omega
  have hcj : (insert j b).card = ν.colLen c := by rw [Finset.card_insert_of_notMem hj']; omega
  let T := fillSet c hν (insert i b) hci
  let U := fillSet c hν (insert j b) hcj
  let z := (∏ k ∈ b, t k) * offProd c t T
  have hT : mon t T = t i * z := by
    rw [fill_prod c hν (insert i b) hci, Finset.prod_insert hi, mul_assoc]
  have hU : mon t U = t j * z := by
    rw [fill_prod c hν (insert j b) hcj, Finset.prod_insert hj', mul_assoc,
      off_eq c hν (insert j b) (insert i b) hcj hci]
  have hz : ‖z‖ = 1 := by simp [z, offProd, norm_prod, ht]
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  exact ⟨T,U,z,fun h => htij (mul_right_cancel₀ hn (hT.symm.trans (h ▸ hU))),hz,hT,hU⟩

theorem unit_prod {α : Type*} (s : Finset α) (a : α → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    ‖∏ i ∈ s, a i‖ = 1 := by simp [norm_prod, ha]

theorem prod_dist_bound {α : Type*} (s : Finset α) (a b : α → ℂ) (u : ℝ)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hab : ∀ i, ‖a i - b i‖ ≤ u) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ (s.card : ℝ) * u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    let A := ∏ j ∈ s, a j
    let B := ∏ j ∈ s, b j
    change ‖a i * A - b i * B‖ ≤ ((s.card : ℝ) + 1) * u
    have h : a i * A - b i * B = (a i - b i) * A + b i * (A - B) := by ring
    rw [h]
    calc
      _ ≤ ‖(a i - b i) * A‖ + ‖b i * (A - B)‖ := norm_add_le _ _
      _ = ‖a i - b i‖ + ‖A - B‖ := by rw [norm_mul, norm_mul, unit_prod s a ha, hb, mul_one, one_mul]
      _ ≤ _ := by linarith [hab i]

theorem unit_re_lower (z : ℂ) (hz : ‖z‖ = 1) (R : ℝ) (hd : ‖z - 1‖ ≤ R) :
    1 - R ^ 2 / 2 ≤ z.re := by
  have hx := Complex.sq_norm z
  rw [hz] at hx
  simp only [Complex.normSq_apply] at hx
  have hy := Complex.sq_norm (z - 1)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hy
  nlinarith [sq_le_sq' (by linarith [norm_nonneg (z - 1)]) hd]

theorem sum_lower {α : Type*} [Fintype α] (a : α → ℂ) (z : ℂ) (R : ℝ)
    (ha : ∀ i, ‖a i‖ = 1) (hz : ‖z‖ = 1) (hab : ∀ i, ‖a i - z‖ ≤ R) :
    (Fintype.card α : ℝ) * max 0 (1 - R ^ 2 / 2) ≤ ‖∑ i, a i‖ := by
  classical
  have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have hne : z ≠ 0 := by intro h; simp [h] at hz
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
  refine max_le (norm_nonneg _) ?_
  have h : ∀ i, 1 - R ^ 2 / 2 ≤ (a i * z⁻¹).re := by
    intro i
    apply unit_re_lower _ (by rw [norm_mul, ha, hzi, one_mul]) R
    have he : a i * z⁻¹ - 1 = (a i - z) * z⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hne]
    rw [he, norm_mul, hzi, mul_one]
    exact hab i
  calc
    _ = ∑ _i : α, (1 - R ^ 2 / 2) := by simp [nsmul_eq_mul] <;> ring
    _ ≤ ∑ i, (a i * z⁻¹).re := Finset.sum_le_sum fun i _ => h i
    _ = (∑ i, a i * z⁻¹).re := by rw [Complex.re_sum]
    _ ≤ ‖∑ i, a i * z⁻¹‖ := Complex.re_le_norm _
    _ = _ := by rw [← Finset.sum_mul, norm_mul, hzi, mul_one]

theorem pair_norm_bound (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (u : ℝ)
    (hu : 0 ≤ u) (hd : u ≤ ‖x - y‖) : ‖x + y‖ ≤ Real.sqrt (4 - u ^ 2) := by
  have hp : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 := by
    have hx' := Complex.sq_norm x
    have hy' := Complex.sq_norm y
    rw [hx] at hx'
    rw [hy] at hy'
    simp only [Complex.normSq_apply] at hx' hy'
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    nlinarith
  have hsq : u ^ 2 ≤ ‖x - y‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - y)]) hd
  have hr : ‖x + y‖ ^ 2 ≤ 4 - u ^ 2 := by linarith
  calc
    _ = Real.sqrt (‖x + y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hr

theorem sum_pair_bound {α : Type*} [Fintype α] (a : α → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (v w : α) (hvw : v ≠ w) (B : ℝ) (hb : ‖a v + a w‖ ≤ B) :
    ‖∑ i, a i‖ ≤ (Fintype.card α : ℝ) - 2 + B := by
  classical
  let s : Finset α := {v,w}
  have hs : s.card = 2 := by simp [s, hvw]
  have hcs : ((sᶜ : Finset α).card : ℝ) + 2 = (Fintype.card α : ℝ) := by
    exact_mod_cast (show (sᶜ : Finset α).card + 2 = Fintype.card α by simpa [hs] using Finset.card_compl_add_card s)
  have he : (∑ i ∈ s, a i) = a v + a w := by simp [s,hvw]
  rw [← Finset.sum_add_sum_compl s a, he]
  calc
    _ ≤ ‖a v + a w‖ + ‖∑ i ∈ (sᶜ : Finset α), a i‖ := norm_add_le _ _
    _ ≤ B + ∑ i ∈ (sᶜ : Finset α), ‖a i‖ := add_le_add hb (norm_sum_le _ _)
    _ = _ := by simp [ha]; linarith

end OMA.S_mo_324975

open OMA.S_mo_324975

theorem OMA.solution : type_of% @OMA.S_mo_324975.main := by
  classical
  intro d n μ hn
  dsimp only
  intro u t ht
  have hupper : ‖schurEval μ t‖ ≤ ‖schurEval μ (fun _ : Fin d => 1)‖ := by
    rw [all_ones_norm, eval_sum]
    exact (norm_sum_le _ _).trans_eq (by simp [mon_norm ht])
  constructor
  · intro hnear
    refine ⟨?_, hupper⟩
    by_cases h0 : Nonempty (Fin d)
    · obtain ⟨i⟩ := h0
      have hu : 0 ≤ u := le_of_lt (by simpa using hnear i i)
      rw [all_ones_norm, eval_sum]
      let z : ℂ := ∏ _c : ↥(firstRows μ d).cells, t i
      have hz : ‖z‖ = 1 := unit_prod _ _ (fun _ => ht i)
      apply sum_lower (mon t) z ((n : ℝ) * u) (mon_norm ht) hz
      intro T
      refine (prod_dist_bound (Finset.univ : Finset ↥(firstRows μ d).cells)
        (fun c => t (tblIndex T c)) (fun _ => t i) u (fun _ => ht _) (fun _ => ht i)
        (fun c => (hnear (tblIndex T c) i).le)).trans ?_
      apply mul_le_mul_of_nonneg_right ?_ hu
      simp only [Finset.card_univ, Fintype.card_coe]
      exact_mod_cast (show (firstRows μ d).cells.card ≤ n by
        rw [← hn]
        exact Finset.card_filter_le _ _)
    · have he : t = (fun _ => 1) := funext fun i => (h0 ⟨i⟩).elim
      rw [← he]
      calc
        _ ≤ ‖schurEval μ t‖ * 1 := mul_le_mul_of_nonneg_left
          (max_le (by norm_num) (by linarith [sq_nonneg ((n : ℝ) * u)])) (norm_nonneg _)
        _ = _ := mul_one _
  · rintro ⟨i,j,hij⟩
    refine ⟨fun he => equal_rows_norm he ht, fun he => ⟨norm_nonneg _, ?_⟩⟩
    by_cases hu : u ≤ 0
    · rw [max_eq_left hu]
      have hs : Real.sqrt (4 - (0 : ℝ) ^ 2) = 2 := by norm_num
      linarith
    · have hu' : 0 < u := lt_of_not_ge hu
      have htij : t i ≠ t j := by
        intro h
        rw [h, sub_self, norm_zero] at hij
        linarith
      obtain ⟨c,hc,hc'⟩ := col_exists he
      obtain ⟨T,U,z,hTU,hz,hT,hU⟩ := two_mons (ν := firstRows μ d)
        (fun h => (rowsMem.mp h).2) c hc hc' t ht i j htij
      rw [all_ones_norm, eval_sum, max_eq_right hu'.le]
      apply sum_pair_bound _ (mon_norm ht) T U hTU
      rw [hT, hU, ← add_mul, norm_mul, hz, mul_one]
      exact pair_norm_bound (t i) (t j) (ht i) (ht j) u hu'.le hij.le