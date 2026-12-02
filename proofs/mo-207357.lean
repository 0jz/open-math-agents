import OMAStatements.S_mo_207357
import Mathlib

namespace OMA.W216

theorem tree_of_parent {V : Type} [Fintype V] [DecidableEq V] (root : V) (par : V → V)
    (rk : V → ℕ) (h : ∀ v, v ≠ root → rk (par v) < rk v) :
    (SimpleGraph.fromRel (fun u v => u ≠ root ∧ v = par u)).IsTree := by
  set G := SimpleGraph.fromRel (fun u v => u ≠ root ∧ v = par u) with hG
  have adj : ∀ v, v ≠ root → G.Adj v (par v) := by
    intro v hv
    rw [hG, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl ⟨hv, rfl⟩⟩
    intro e
    have := h v hv
    rw [← e] at this
    exact lt_irrefl _ this
  have reach : ∀ k v, rk v = k → G.Reachable v root := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      by_cases hr : v = root
      · rw [hr]
      · exact (adj v hr).reachable.trans (ih _ (hv ▸ h v hr) _ rfl)
  have conn : G.Connected :=
    { preconnected := fun u v => (reach _ u rfl).trans (reach _ v rfl).symm
      nonempty := ⟨root⟩ }
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have sub : G.edgeFinset ⊆ (Finset.univ.erase root).image (fun v => s(v, par v)) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, hG, SimpleGraph.fromRel_adj] at he
      rw [Finset.mem_image]
      rcases he.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact ⟨u, by simp [hu], by rw [hv]⟩
      · exact ⟨v, by simp [hv], by rw [hu, Sym2.eq_swap]⟩
  have := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨root⟩
  omega

abbrev VV := Fin 18 × Fin 9

def ptN (v : VV) : ℕ × ℕ := (v.1.val, 2 * v.2.val + (v.1.val + 1) % 2)

def root : VV := (1, 0)

def par (v : VV) : VV :=
  if v.1.val = 0 then (1, v.2)
  else if v.1.val % 2 = 0 then (⟨v.1.val - 1, by omega⟩, v.2)
  else if v.2.val = 0 then (⟨v.1.val - 1, by omega⟩, 0)
  else (⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩)

def rk (v : VV) : ℕ :=
  3 * ((ptN v).1 + (ptN v).2) + (if (ptN v).2 = 0 then 1 else 0) + (if (ptN v).1 = 0 then 2 else 0)

noncomputable def pp (v : VV) : ℝ × ℝ := (((ptN v).1 : ℝ), ((ptN v).2 : ℝ))

def GG : SimpleGraph VV := SimpleGraph.fromRel (fun u v => u ≠ root ∧ v = par u)

theorem F1 : ∀ v : VV, v ≠ root → rk (par v) < rk v := by decide +kernel

theorem F2 : ∀ v : VV, v ≠ root →
    (((ptN v).1 : ℤ) - (ptN (par v)).1) ^ 2 + (((ptN v).2 : ℤ) - (ptN (par v)).2) ^ 2 = 2 := by
  decide +kernel

theorem F3 (v : VV) : ((ptN v).1 + (ptN v).2) % 2 = 1 := by
  simp only [ptN]; omega

theorem F4 : Function.Injective ptN := by
  intro u v h
  simp only [ptN, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))

theorem F5 : ∀ X Y : Fin 17, (X.val + Y.val) % 2 = 1 →
    ∃ v : VV, v ≠ root ∧ ptN v = (X.val + 1, Y.val + 1) ∧ ptN (par v) = (X.val, Y.val) := by
  intro X Y h
  refine ⟨(⟨X.val + 1, by omega⟩, ⟨(Y.val + 1) / 2, by omega⟩), ?_⟩
  revert X Y
  decide +kernel

theorem F6 (X Y : ℕ) (hX : X ≤ 17) (hY : Y ≤ 17) (h : (X + Y) % 2 = 1) :
    ∃ v : VV, ptN v = (X, Y) := by
  refine ⟨(⟨X, by omega⟩, ⟨Y / 2, by omega⟩), ?_⟩
  simp only [ptN, Prod.mk.injEq, true_and]
  omega

theorem GG_tree : GG.IsTree := tree_of_parent root par rk F1

theorem GG_adj (v : VV) (hv : v ≠ root) : GG.Adj v (par v) := by
  rw [GG, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨hv, rfl⟩⟩
  intro e
  have := F1 v hv
  rw [← e] at this
  exact lt_irrefl _ this

theorem sq_int (a b : ℤ) (hpar : (a + b) % 2 = 0) (hne : ¬ (a = 0 ∧ b = 0)) : 2 ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = 0
  · have hb : b ≥ 2 ∨ b ≤ -2 := by omega
    rcases hb with hb | hb <;> nlinarith
  · by_cases hb : b = 0
    · have ha' : a ≥ 2 ∨ a ≤ -2 := by omega
      rcases ha' with ha' | ha' <;> nlinarith
    · have ha' : a ≥ 1 ∨ a ≤ -1 := by omega
      have hb' : b ≥ 1 ∨ b ≤ -1 := by omega
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> nlinarith

theorem sqd_ge (u v : VV) (h : u ≠ v) :
    2 ≤ ((pp u).1 - (pp v).1) ^ 2 + ((pp u).2 - (pp v).2) ^ 2 := by
  have hne : ptN u ≠ ptN v := fun e => h (F4 e)
  have h3u := F3 u
  have h3v := F3 v
  have key : (2 : ℤ) ≤ (((ptN u).1 : ℤ) - (ptN v).1) ^ 2 + (((ptN u).2 : ℤ) - (ptN v).2) ^ 2 := by
    apply sq_int
    · omega
    · rintro ⟨e1, e2⟩
      apply hne
      apply Prod.ext <;> omega
  simp only [pp]
  exact_mod_cast key

open OMA.S_mo_207357

theorem el (u v : VV) : edgeLength pp s(u, v) =
    Real.sqrt (((pp u).1 - (pp v).1) ^ 2 + ((pp u).2 - (pp v).2) ^ 2) := rfl

theorem len_ge (H : SimpleGraph VV) (hH : H.IsTree) : 161 * Real.sqrt 2 ≤ treeLength pp H := by
  classical
  unfold treeLength
  have hc := hH.card_edgeFinset
  have h161 : (Finset.card H.edgeFinset) = 161 := by
    have : Fintype.card VV = 162 := by simp
    omega
  have := Finset.card_nsmul_le_sum H.edgeFinset (edgeLength pp) (Real.sqrt 2) (by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [el]
      exact Real.sqrt_le_sqrt (sqd_ge u v (H.ne_of_adj he)))
  rw [h161] at this
  simpa using this

theorem len_le : treeLength pp GG ≤ 161 * Real.sqrt 2 := by
  classical
  unfold treeLength
  have hc := GG_tree.card_edgeFinset
  have h161 : (Finset.card GG.edgeFinset) = 161 := by
    have : Fintype.card VV = 162 := by simp
    omega
  have := Finset.sum_le_card_nsmul GG.edgeFinset (edgeLength pp) (Real.sqrt 2) (by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [el]
      apply le_of_eq
      congr 1
      rw [SimpleGraph.mem_edgeSet, GG, SimpleGraph.fromRel_adj] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have := F2 u hu
        rw [hv]
        simp only [pp]
        exact_mod_cast this
      · have := F2 v hv
        rw [hu]
        simp only [pp]
        have h2 : (((ptN v).1 : ℝ) - (ptN (par v)).1) ^ 2 + (((ptN v).2 : ℝ) - (ptN (par v)).2) ^ 2 = 2 := by
          exact_mod_cast this
        linarith [h2])
  rw [h161] at this
  simpa using this

theorem onTree (x y : ℝ) (c : ℤ) (hc : c % 2 = 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 17) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 17) (hxy : x - y = c) :
    ((x, y) ∈ Set.range pp ∨ ∃ i j, GG.Adj i j ∧ (x, y) ∈ segment ℝ (pp i) (pp j)) := by
  have hm1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  have hm2 : x < (⌊x⌋ : ℤ) + 1 := Int.lt_floor_add_one x
  set m : ℤ := ⌊x⌋ with hm
  by_cases hxe : x = m
  · left
    have a1 : (0 : ℤ) ≤ m := by exact_mod_cast (hxe ▸ hx0 : (0 : ℝ) ≤ (m : ℝ))
    have a2 : m ≤ 17 := by exact_mod_cast (hxe ▸ hx1 : (m : ℝ) ≤ 17)
    have hy : y = ((m - c : ℤ) : ℝ) := by push_cast; linarith
    have a3 : (0 : ℤ) ≤ m - c := by exact_mod_cast (hy ▸ hy0 : (0 : ℝ) ≤ ((m - c : ℤ) : ℝ))
    have a4 : m - c ≤ 17 := by exact_mod_cast (hy ▸ hy1 : ((m - c : ℤ) : ℝ) ≤ 17)
    obtain ⟨X, hX⟩ := Int.eq_ofNat_of_zero_le a1
    obtain ⟨Y, hY⟩ := Int.eq_ofNat_of_zero_le a3
    obtain ⟨v, hv⟩ := F6 X Y (by omega) (by omega) (by omega)
    refine ⟨v, ?_⟩
    simp only [pp, hv]
    apply Prod.ext
    · simp only [hxe, hX]; norm_cast
    · simp only [hy, hY]; norm_cast
  · have hlt : (m : ℝ) < x := lt_of_le_of_ne hm1 (Ne.symm hxe)
    right
    have a1 : (0 : ℤ) ≤ m := by
      have : (0 : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
      have : (0 : ℤ) < m + 1 := by exact_mod_cast this
      omega
    have a2 : m ≤ 16 := by
      have : (m : ℝ) < ((17 : ℤ) : ℝ) := by push_cast; linarith
      have : m < 17 := by exact_mod_cast this
      omega
    have a3 : (0 : ℤ) ≤ m - c := by
      have : (0 : ℝ) < ((m - c + 1 : ℤ) : ℝ) := by push_cast; linarith
      have : (0 : ℤ) < m - c + 1 := by exact_mod_cast this
      omega
    have a4 : m - c ≤ 16 := by
      have : ((m - c : ℤ) : ℝ) < ((17 : ℤ) : ℝ) := by push_cast; linarith
      have : m - c < 17 := by exact_mod_cast this
      omega
    obtain ⟨X, hX⟩ := Int.eq_ofNat_of_zero_le a1
    obtain ⟨Y, hY⟩ := Int.eq_ofNat_of_zero_le a3
    obtain ⟨v, hv, hv1, hv2⟩ := F5 ⟨X, by omega⟩ ⟨Y, by omega⟩ (by simp only; omega)
    simp only at hv1 hv2
    refine ⟨v, par v, GG_adj v hv, ?_⟩
    have hXr : (m : ℝ) = (X : ℝ) := by rw [hX]; norm_cast
    have hYr : (m : ℝ) - (c : ℝ) = (Y : ℝ) := by
      have : ((m - c : ℤ) : ℝ) = ((Y : ℤ) : ℝ) := by rw [hY]
      push_cast at this
      exact this
    refine ⟨x - X, X + 1 - x, by linarith, by linarith, by ring, ?_⟩
    simp only [pp, hv1, hv2]
    apply Prod.ext
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      push_cast
      ring
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      push_cast
      nlinarith

theorem meets17 : meetsSquares pp GG 17 := by
  intro a b ha0 ha1 hb0 hb1
  have ha1' : a + 1 ≤ 17 := by simpa using ha1
  have hb1' : b + 1 ≤ 17 := by simpa using hb1
  set k : ℤ := ⌊(a - b) / 2⌋ with hk
  have k1 : (k : ℝ) ≤ (a - b) / 2 := Int.floor_le _
  have k2 : (a - b) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hcast : (((2 * k + 1 : ℤ)) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  refine ⟨(max a (b + (2 * (k : ℝ) + 1)), max a (b + (2 * (k : ℝ) + 1)) - (2 * (k : ℝ) + 1)), ?_, ?_, ?_⟩
  · simp only [Set.mem_Icc]
    exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
  · simp only [Set.mem_Icc]
    constructor
    · have := le_max_right a (b + (2 * (k : ℝ) + 1)); linarith
    · have := max_le (show a ≤ b + 1 + (2 * (k : ℝ) + 1) by linarith)
        (show b + (2 * (k : ℝ) + 1) ≤ b + 1 + (2 * (k : ℝ) + 1) by linarith)
      linarith
  · have hmx0 : a ≤ max a (b + (2 * (k : ℝ) + 1)) := le_max_left _ _
    have hmx1 : max a (b + (2 * (k : ℝ) + 1)) ≤ a + 1 := max_le (by linarith) (by linarith)
    have hmy0 := le_max_right a (b + (2 * (k : ℝ) + 1))
    have hmy1 := max_le (show a ≤ b + 1 + (2 * (k : ℝ) + 1) by linarith)
        (show b + (2 * (k : ℝ) + 1) ≤ b + 1 + (2 * (k : ℝ) + 1) by linarith)
    refine onTree _ _ (2 * k + 1) (by omega) (by linarith) (by linarith) (by linarith) (by linarith) ?_
    rw [hcast]; ring

theorem final_num : ¬ (((4 : ℝ) ^ 4 - 1) / 3 * (Real.sqrt 3 + 1) ≤ 161 * Real.sqrt 2) := by
  have h3 : (1.732 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 2 ≤ (1.4143 : ℝ) := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  intro h
  norm_num at h
  linarith

end OMA.W216

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207357.main) := by
  intro h
  have h4 := h 4
  have hmem : OMA.S_mo_207357.treeLength OMA.W216.pp OMA.W216.GG ∈
      OMA.S_mo_207357.admissibleLengths (2 ^ 4 + 1) := by
    refine ⟨OMA.W216.VV, inferInstance, OMA.W216.pp, OMA.W216.GG, ?_, OMA.W216.GG_tree, ?_, ?_, rfl⟩
    · intro u v e
      apply OMA.W216.F4
      simp only [OMA.W216.pp, Prod.mk.injEq, Nat.cast_inj] at e
      exact Prod.ext e.1 e.2
    · intro H hH
      exact OMA.W216.len_le.trans (OMA.W216.len_ge H hH)
    · have e : (2 ^ 4 + 1 : ℕ) = 17 := by norm_num
      rw [e]
      exact OMA.W216.meets17
  have h1 := h4.2 hmem
  exact OMA.W216.final_num (h1.trans OMA.W216.len_le)
