import OMAStatements.S_mo_93091
import Mathlib

namespace OMA.W259
open OMA.S_mo_93091

inductive Idx (N : ℕ) : Type
  | pr (i j : Fin N) : Idx N
  | lg (i : Fin N) : Idx N
  | cst : Idx N
  deriving DecidableEq

open Idx

def Idx.equiv (N : ℕ) : Option ((Fin N × Fin N) ⊕ Fin N) ≃ Idx N where
  toFun
    | none => .cst
    | some (.inl (i, j)) => .pr i j
    | some (.inr i) => .lg i
  invFun
    | .cst => none
    | .pr i j => some (.inl (i, j))
    | .lg i => some (.inr i)
  left_inv := by rintro (_ | ⟨i, j⟩ | i) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

instance (N : ℕ) : Fintype (Idx N) := Fintype.ofEquiv _ (Idx.equiv N)

theorem sum_idx {N : ℕ} (g : Idx N → ℝ) :
    ∑ x, g x = g cst + (∑ i, ∑ j, g (pr i j) + ∑ i, g (lg i)) := by
  rw [← (Idx.equiv N).sum_comp g]
  simp [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, Idx.equiv]

def key {N : ℕ} : Idx N → ℕ ×ₗ ℕ
  | .cst => toLex (N + 1, 0)
  | .pr i j => toLex (N - 1 - (j : ℕ), (i : ℕ))
  | .lg i => toLex (N, (i : ℕ))

theorem key_inj {N : ℕ} : Function.Injective (key (N := N)) := by
  intro x y h
  cases x with
  | cst =>
    cases y with
    | cst => rfl
    | pr k l => simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h; omega
    | lg k => simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h; omega
  | pr i j =>
    cases y with
    | cst => simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h; omega
    | pr k l =>
      simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      have h1 := j.isLt
      have h2 := l.isLt
      have e1 : i = k := Fin.ext h.2
      have e2 : j = l := Fin.ext (by omega)
      rw [e1, e2]
    | lg k => simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h; omega
  | lg i =>
    cases y with
    | cst => simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h; omega
    | pr k l => simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h; omega
    | lg k =>
      simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      have e1 : i = k := Fin.ext h.2
      rw [e1]

noncomputable instance (N : ℕ) : LinearOrder (Idx N) := LinearOrder.lift' key key_inj

theorem lt_key {N : ℕ} (x y : Idx N) : x < y ↔ key x < key y := Iff.rfl

theorem pr_lt_row {N : ℕ} (i k j : Fin N) (h : i < k) : pr i j < pr k j := by
  rw [lt_key, key, key, Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, h⟩

theorem pr_lt_col {N : ℕ} (i i' k j : Fin N) (h : k < j) : pr i j < pr i' k := by
  rw [lt_key, key, key, Prod.Lex.toLex_lt_toLex]
  left
  have h1 := j.isLt
  have h2 : (k : ℕ) < j := h
  show N - 1 - (j : ℕ) < N - 1 - (k : ℕ)
  omega

theorem pr_lt_lg {N : ℕ} (i j l : Fin N) : pr i j < lg l := by
  rw [lt_key, key, key, Prod.Lex.toLex_lt_toLex]
  left
  have h1 := j.isLt
  show N - 1 - (j : ℕ) < N
  omega

theorem le_cst {N : ℕ} (x : Idx N) : x ≤ cst := by
  rcases eq_or_ne x cst with h | h
  · rw [h]
  · apply le_of_lt
    rw [lt_key]
    cases x with
    | cst => exact absurd rfl h
    | pr i j =>
      rw [key, key, Prod.Lex.toLex_lt_toLex]; left
      show N - 1 - (j : ℕ) < N + 1
      omega
    | lg i =>
      rw [key, key, Prod.Lex.toLex_lt_toLex]; left
      show N < N + 1
      omega

noncomputable def M {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Idx N) (Idx N) ℝ :=
  fun x y => match x, y with
  | .cst, .cst => 1
  | .cst, .pr _ _ => 0
  | .cst, .lg _ => 0
  | .pr i j, .cst => if i < j then A i j / A j j else 0
  | .pr i j, .pr k l =>
      if i < j then (if j = l then (if k < j then A i k / A j j else 0) else 0)
      else (if i = k ∧ j = l then 1 else 0)
  | .pr _ _, .lg _ => 0
  | .lg i, .cst => Real.log (A i i)
  | .lg i, .lg k => if i = k then 1 else 0
  | .lg _, .pr _ _ => 0

theorem row_cst {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Idx N → ℝ) :
    ∑ z, M A cst z * g z = g cst := by
  rw [sum_idx]; simp [M]

theorem row_lg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Idx N → ℝ) (i : Fin N) :
    ∑ z, M A (lg i) z * g z = Real.log (A i i) * g cst + g (lg i) := by
  rw [sum_idx]; simp [M]

theorem row_pr_ge {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Idx N → ℝ) (i j : Fin N)
    (h : ¬ i < j) : ∑ z, M A (pr i j) z * g z = g (pr i j) := by
  rw [sum_idx]
  simp only [M, if_neg h, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [Ne.symm hb]
  · simp

theorem row_pr_lt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Idx N → ℝ) (i j : Fin N)
    (h : i < j) : ∑ z, M A (pr i j) z * g z
      = A i j / A j j * g cst + ∑ k, if k < j then A i k / A j j * g (pr k j) else 0 := by
  rw [sum_idx]
  simp only [M, if_pos h, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

def Upper {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop := ∀ i j, j < i → A i j = 0

theorem diag_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (hA : Upper A) (hB : Upper B)
    (j : Fin N) : (A * B) j j = A j j * B j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA j k h, zero_mul]
    · rw [hB k j h, mul_zero]
  · simp

theorem M_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (hA : PositiveUpper A)
    (hB : PositiveUpper B) : M (A * B) = M A * M B := by
  have dA := fun j => (hA.2 j).ne'
  have dB := fun j => (hB.2 j).ne'
  have dm := diag_mul A B hA.1 hB.1
  ext x y
  rw [Matrix.mul_apply]
  cases x with
  | cst => rw [row_cst]; cases y <;> simp [M]
  | lg i =>
    rw [row_lg]
    cases y with
    | cst => simp only [M]; rw [dm, Real.log_mul (dA i) (dB i)]; ring
    | pr k l => simp [M]
    | lg k => simp [M]
  | pr i j =>
    by_cases h : i < j
    · rw [row_pr_lt _ _ _ _ h]
      cases y with
      | lg k => simp [M]
      | cst =>
        simp only [M, if_pos h, mul_one]
        rw [dm, Matrix.mul_apply]
        have e : ∑ k, A i k * B k j
            = A i j * B j j + ∑ k, if k < j then A i k * B k j else 0 := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_comm]
          congr 1
          have e2 : (∑ k, if k < j then A i k * B k j else 0)
              = ∑ k ∈ Finset.univ.erase j, if k < j then A i k * B k j else 0 :=
            (Finset.sum_erase _ (by simp)).symm
          rw [e2]
          apply Finset.sum_congr rfl
          intro k hk
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          rcases lt_or_gt_of_ne hkj with h1 | h1
          · rw [if_pos h1]
          · rw [if_neg (not_lt.mpr h1.le), hB.1 k j h1, mul_zero]
        have ha := dA j
        have hb := dB j
        rw [e, add_div, Finset.sum_div]
        congr 1
        · field_simp
        · apply Finset.sum_congr rfl
          intro k _
          by_cases h1 : k < j
          · simp only [if_pos h1]; field_simp
          · simp only [if_neg h1, zero_div]
      | pr k l =>
        simp only [M, if_pos h, mul_zero, zero_add]
        by_cases hjl : j = l
        · subst hjl
          by_cases hk : k < j
          · simp only [if_true, if_pos hk]
            have ha := dA j
            have hb := dB j
            rw [dm, Matrix.mul_apply, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro c _
            by_cases h1 : c < j
            · simp only [if_pos h1]; field_simp
            · simp only [if_neg h1]
              rw [hB.1 c k (lt_of_lt_of_le hk (not_lt.mp h1)), mul_zero, zero_div]
          · simp only [if_true, if_neg hk]
            symm
            apply Finset.sum_eq_zero
            intro c _
            by_cases h1 : c < j
            · simp [h1]
            · simp [h1]
        · simp only [if_neg hjl]
          symm
          apply Finset.sum_eq_zero
          intro c _
          by_cases h1 : c < j
          · simp [h1]
          · simp [h1]
    · rw [row_pr_ge _ _ _ _ h]
      cases y <;> simp [M, h]

theorem M_one {N : ℕ} : M (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  ext x y
  cases x with
  | cst => cases y <;> simp [M]
  | lg i => cases y <;> simp [M, Matrix.one_apply]
  | pr i j =>
    cases y with
    | cst =>
      simp only [M, Matrix.one_apply]
      by_cases h : i < j
      · simp [h.ne]
      · simp [h]
    | lg k => simp [M]
    | pr k l =>
      simp only [M, Matrix.one_apply, Idx.pr.injEq]
      by_cases h : i < j
      · simp only [if_pos h, if_true, div_one]
        by_cases hjl : j = l
        · subst hjl
          by_cases hk : k < j
          · simp [hk]
          · have : i ≠ k := fun e => hk (e ▸ h)
            simp [hk, this]
        · simp [hjl]
      · simp [h]

theorem M_pos {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : PositiveUpper A) :
    PositiveUpper (M A) := by
  constructor
  · intro x y hyx
    cases x with
    | cst =>
      cases y with
      | cst => exact absurd hyx (lt_irrefl _)
      | pr k l => rfl
      | lg k => rfl
    | lg i =>
      cases y with
      | cst => exact absurd hyx (not_lt.mpr (le_cst _))
      | pr k l => simp [M]
      | lg k =>
        have : i ≠ k := fun e => (lt_irrefl _ (e ▸ hyx))
        simp [M, this]
    | pr i j =>
      cases y with
      | cst => exact absurd hyx (not_lt.mpr (le_cst _))
      | lg k => simp [M]
      | pr k l =>
        simp only [M]
        by_cases h : i < j
        · simp only [if_pos h]
          by_cases hjl : j = l
          · subst hjl
            by_cases hk : k < j
            · simp only [if_true, if_pos hk]
              rcases lt_trichotomy k i with h1 | h1 | h1
              · rw [hA.1 i k h1, zero_div]
              · subst h1; exact absurd hyx (lt_irrefl _)
              · exact absurd hyx (not_lt.mpr (pr_lt_row i k j h1).le)
            · simp [hk]
          · simp [hjl]
        · simp only [if_neg h]
          have : ¬ (i = k ∧ j = l) := by
            rintro ⟨e1, e2⟩
            subst e1 e2
            exact lt_irrefl _ hyx
          simp [this]
  · intro x
    cases x with
    | cst => simp [M]
    | lg i => simp [M]
    | pr i j =>
      simp only [M]
      by_cases h : i < j
      · simp only [if_pos h, if_true]
        exact div_pos (hA.2 i) (hA.2 j)
      · simp [h]

theorem M_inj {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (hA : PositiveUpper A)
    (hB : PositiveUpper B) (h : M A = M B) : A = B := by
  have hd : ∀ i, A i i = B i i := by
    intro i
    have := congrFun (congrFun h (lg i)) cst
    simp only [M] at this
    exact Real.log_injOn_pos (hA.2 i) (hB.2 i) this
  ext i j
  rcases lt_trichotomy i j with h1 | h1 | h1
  · have := congrFun (congrFun h (pr i j)) cst
    simp only [M, if_pos h1] at this
    rw [hd j] at this
    have hb := (hB.2 j).ne'
    field_simp at this
    exact this
  · subst h1; exact hd i
  · rw [hA.1 i j h1, hB.1 i j h1]

theorem M_adm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : PositiveUpper A) :
    Admissible cst (M A) := by
  by_cases hA1 : A = 1
  · left; rw [hA1, M_one]
  right
  let T : Finset (Idx N) := Finset.univ.filter (fun x => x ≠ cst ∧ M A x cst ≠ 0)
  have hlg : ∀ l, A l l ≠ 1 → lg l ∈ T := by
    intro l hl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩
    show Real.log (A l l) ≠ 0
    exact Real.log_ne_zero_of_pos_of_ne_one (hA.2 l) hl
  have hpr : ∀ i j, i < j → A i j ≠ 0 → pr i j ∈ T := by
    intro i j hij hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩
    show (if i < j then A i j / A j j else 0) ≠ 0
    rw [if_pos hij]
    exact div_ne_zero hne (hA.2 j).ne'
  have hT : T.Nonempty := by
    by_contra hT
    apply hA1
    ext i j
    rw [Matrix.one_apply]
    rcases lt_trichotomy i j with h1 | h1 | h1
    · rw [if_neg h1.ne]
      by_contra hne
      exact hT ⟨_, hpr i j h1 hne⟩
    · subst h1
      rw [if_pos rfl]
      by_contra hne
      exact hT ⟨_, hlg i hne⟩
    · rw [if_neg h1.ne', hA.1 i j h1]
  refine ⟨T.max' hT, ?_, ?_⟩
  · have hm := Finset.max'_mem T hT
    have hm2 := (Finset.mem_filter.mp hm).2
    rw [Matrix.one_apply, if_neg hm2.1]
    exact hm2.2
  · intro x y hxy
    have hle : ∀ z ∈ T, z ≤ T.max' hT := fun z hz => Finset.le_max' T z hz
    have hcol : ∀ z : Idx N, z ≠ cst → M A z cst ≠ (1 : Matrix (Idx N) (Idx N) ℝ) z cst →
        z < T.max' hT ∨ (z = T.max' hT ∧ cst = (cst : Idx N)) := by
      intro z hz hne
      rw [Matrix.one_apply, if_neg hz] at hne
      have hzT : z ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hne⟩
      rcases lt_or_eq_of_le (hle z hzT) with h1 | h1
      · left; exact h1
      · right; exact ⟨h1, rfl⟩
    cases x with
    | cst => exfalso; apply hxy; cases y <;> simp [M]
    | lg i =>
      cases y with
      | cst => exact hcol _ (by simp) hxy
      | pr k l => exfalso; apply hxy; simp [M]
      | lg k => exfalso; apply hxy; simp [M, Matrix.one_apply]
    | pr i j =>
      cases y with
      | cst => exact hcol _ (by simp) hxy
      | lg k => exfalso; apply hxy; simp [M]
      | pr k l =>
        left
        by_cases h : i < j
        · by_cases hjl : j = l
          · subst hjl
            by_cases hk : k < j
            · simp only [M, if_pos h, if_true, if_pos hk, Matrix.one_apply, Idx.pr.injEq,
                and_true] at hxy
              by_cases hd : ∃ l0, A l0 l0 ≠ 1
              · obtain ⟨l0, hl0⟩ := hd
                exact lt_of_lt_of_le (pr_lt_lg i j l0) (hle _ (hlg l0 hl0))
              · simp only [not_exists, not_not] at hd
                rw [hd j, div_one] at hxy
                rcases lt_trichotomy i k with h1 | h1 | h1
                · rw [if_neg h1.ne] at hxy
                  exact lt_of_lt_of_le (pr_lt_col i i k j hk) (hle _ (hpr i k h1 hxy))
                · subst h1; rw [if_pos rfl, hd i] at hxy; exact absurd rfl hxy
                · rw [if_neg h1.ne', hA.1 i k h1] at hxy; exact absurd rfl hxy
            · exfalso; apply hxy
              have : i ≠ k := fun e => hk (e ▸ h)
              simp [M, h, hk, this]
          · exfalso; apply hxy
            simp [M, h, hjl]
        · exfalso; apply hxy
          simp only [M, if_neg h, Matrix.one_apply, Idx.pr.injEq]

theorem noconj {m : ℕ} (F : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hl : F (Fin.last m) (Fin.last m) = 1) (hne : F ≠ 1) (ha : Admissible (Fin.last m) F)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hU : U (Fin.last m) (Fin.last m) = 1)
    (d : Fin (m + 1) → ℝ) : F * U ≠ U * Matrix.diagonal d := by
  intro heq
  rcases ha with ha | ⟨r, hr, hall⟩
  · exact hne ha
  have hrl : r ≠ Fin.last m := by
    intro e; apply hr; rw [e, hl, Matrix.one_apply_eq]
  have hrlt : r < Fin.last m := lt_of_le_of_ne (Fin.le_last r) hrl
  have rowl : ∀ j, F (Fin.last m) j = (1 : Matrix _ _ ℝ) (Fin.last m) j := by
    intro j
    by_contra h
    rcases hall _ _ h with h1 | ⟨h1, _⟩
    · exact absurd h1 (not_lt.mpr hrlt.le)
    · exact hrl h1.symm
  have rowr : ∀ j, j ≠ Fin.last m → F r j = (1 : Matrix _ _ ℝ) r j := by
    intro j hj
    by_contra h
    rcases hall _ _ h with h1 | ⟨_, h1⟩
    · exact lt_irrefl _ h1
    · exact hj h1
  have e1 := congrFun (congrFun heq (Fin.last m)) (Fin.last m)
  rw [Matrix.mul_apply, Matrix.mul_diagonal, hU, one_mul] at e1
  rw [Finset.sum_congr rfl (fun j _ => by rw [rowl j])] at e1
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, hU] at e1
  have e2 := congrFun (congrFun heq r) (Fin.last m)
  rw [Matrix.mul_apply, Matrix.mul_diagonal, ← e1, mul_one] at e2
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last m)), hU, mul_one] at e2
  rw [Finset.sum_congr rfl (fun j hj => by rw [rowr j (Finset.ne_of_mem_erase hj)])] at e2
  rw [Matrix.one_apply, if_neg hrl] at hr
  have e3 : ∑ j ∈ Finset.univ.erase (Fin.last m), (1 : Matrix _ _ ℝ) r j * U j (Fin.last m)
      = U r (Fin.last m) := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨hrl, Finset.mem_univ r⟩) h
  rw [e3] at e2
  exact hr (by linarith)

theorem embeds (n : ℕ) (G : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    (hG : ∀ A ∈ G, PositiveUpper A) (h1G : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∈ G) :
    EmbedsAdmissibly (n + 1) G := by
  have hcard : Fintype.card (Idx (n + 1)) = (Fintype.card (Idx (n + 1)) - 1) + 1 := by
    have : 0 < Fintype.card (Idx (n + 1)) := Fintype.card_pos_iff.mpr ⟨cst⟩
    omega
  let m := Fintype.card (Idx (n + 1)) - 1
  let e : Idx (n + 1) ≃o Fin (m + 1) := (Fintype.orderIsoFinOfCardEq _ hcard).symm
  have ecst : e cst = Fin.last m := by
    apply le_antisymm (Fin.le_last _)
    obtain ⟨x, hx⟩ := e.surjective (Fin.last m)
    rw [← hx]
    exact e.monotone (le_cst x)
  have esymm : e.symm (Fin.last m) = cst := by rw [← ecst, e.symm_apply_apply]
  let f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun A => (M A).submatrix e.symm e.symm
  have fone : f 1 = 1 := by
    show (M 1).submatrix e.symm e.symm = 1
    rw [M_one]
    ext a b
    simp [Matrix.one_apply]
  have finj : Set.InjOn f G := by
    intro A hA B hB hAB
    apply M_inj A B (hG A hA) (hG B hB)
    ext x y
    have := congrFun (congrFun hAB (e x)) (e y)
    simpa [f] using this
  refine ⟨m, f, finj, fone, ?_, ?_⟩
  · intro A hA B hB
    show (M (A * B)).submatrix e.symm e.symm
      = (M A).submatrix e.symm e.symm * (M B).submatrix e.symm e.symm
    rw [M_mul A B (hG A hA) (hG B hB)]
    exact (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
  · intro A hA
    have hp := M_pos A (hG A hA)
    have hlast : f A (Fin.last m) (Fin.last m) = 1 := by
      show M A (e.symm (Fin.last m)) (e.symm (Fin.last m)) = 1
      rw [esymm]; rfl
    have hadm : Admissible (Fin.last m) (f A) := by
      rcases M_adm A (hG A hA) with h | ⟨r, hr, hall⟩
      · left
        show (M A).submatrix e.symm e.symm = 1
        rw [h]; ext a b; simp [Matrix.one_apply]
      · right
        refine ⟨e r, ?_, ?_⟩
        · show M A (e.symm (e r)) (e.symm (Fin.last m)) ≠ _
          rw [esymm, e.symm_apply_apply, Matrix.one_apply, ← ecst]
          rw [Matrix.one_apply] at hr
          simpa using hr
        · intro i j hij
          have h2 : M A (e.symm i) (e.symm j) ≠ (1 : Matrix _ _ ℝ) (e.symm i) (e.symm j) := by
            intro h3; apply hij
            show M A (e.symm i) (e.symm j) = _
            rw [h3]; simp [Matrix.one_apply]
          rcases hall _ _ h2 with h3 | ⟨h3, h4⟩
          · left
            have := e.strictMono h3
            simpa using this
          · right
            constructor
            · rw [← h3, e.apply_symm_apply]
            · rw [← ecst, ← h4, e.apply_symm_apply]
    refine ⟨?_, hlast, hadm, ?_⟩
    · constructor
      · intro i j hji
        exact hp.1 _ _ (e.symm.strictMono hji)
      · intro i
        exact hp.2 _
    · intro hA1 U _ hU d
      exact noconj (f A) hlast (fun h => hA1 (finj hA h1G (h.trans fone.symm))) hadm U hU d

theorem one_pos (n : ℕ) : PositiveUpper (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  constructor
  · intro i j h; rw [Matrix.one_apply, if_neg h.ne']
  · intro i; simp

theorem aux : type_of% @OMA.S_mo_93091.main := by
  constructor
  · intro n
    exact embeds n _ (fun A hA => hA.1) ⟨one_pos n, by simp⟩
  · intro n
    exact embeds n _ (fun A hA => hA) (one_pos n)

end OMA.W259

theorem OMA.solution : type_of% @OMA.S_mo_93091.main := OMA.W259.aux
