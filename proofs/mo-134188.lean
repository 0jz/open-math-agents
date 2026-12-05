import OMAStatements.S_mo_134188

open scoped BigOperators
open OMA.S_mo_134188

lemma OMA.mo134188_clear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b f : ι → ℝ) (hf : ∀ i, f i ≠ 0) :
    (∑ i, b i / f i) * (∏ i, f i) =
      ∑ i, b i * ∏ k ∈ Finset.univ.erase i, f k := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  field_simp [hf i]

lemma OMA.mo134188_row {n : ℕ} (φ : Mat n) (X y Ω : Vec n) (c : ℝ)
    (hw : ∀ j, Ω j = (c * y j)⁻¹) (i : Fin (n + 1)) :
    (∑ j, φ i j * X j / Ω j) = c * rowForm φ X y i := by
  simp only [hw, div_eq_mul_inv, inv_inv, rowForm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma OMA.mo134188_col {n : ℕ} (φ : Mat n) (X y Φ Ω : Vec n) (c : ℝ)
    (hc : c ≠ 0) (hy : ∀ j, y j ≠ 0) (hr : ∀ i, rowForm φ X y i ≠ 0)
    (hf : ∀ i, Φ i = c * rowForm φ X y i) (hw : ∀ j, Ω j = (c * y j)⁻¹)
    (j : Fin (n + 1)) :
    Ω j = (∑ i, φ i j * X i / Φ i) ↔
      y j * (∑ i, φ i j * X i * ∏ h ∈ Finset.univ.erase i, rowForm φ X y h) =
        ∏ i, rowForm φ X y i := by
  let r := rowForm φ X y
  let b (i : Fin (n + 1)) := φ i j * X i
  let s := ∑ i, b i / r i
  let p := ∏ i, r i
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hr i
  have hsum : (∑ i, b i / Φ i) = s * c⁻¹ := by
    simp only [s, hf, div_eq_mul_inv, mul_inv_rev, Finset.sum_mul, mul_assoc, r]
  change Ω j = (∑ i, b i / Φ i) ↔
    y j * (∑ i, b i * ∏ h ∈ Finset.univ.erase i, r h) = p
  rw [hw j, hsum, mul_inv_rev, mul_left_inj' (inv_ne_zero hc),
    ← OMA.mo134188_clear b r hr]
  change (y j)⁻¹ = s ↔ y j * (s * p) = p
  calc
    (y j)⁻¹ = s ↔ s = 1 / y j := by rw [one_div]; exact eq_comm
    _ ↔ y j * s = 1 := by rw [eq_div_iff (hy j), mul_comm s]
    _ ↔ y j * (s * p) = p := by
      rw [← mul_assoc]
      nth_rw 2 [← one_mul p]
      rw [mul_left_inj' hp]

theorem OMA.solution : type_of% @OMA.S_mo_134188.main := by
  intro n φ X Φ Ω
  unfold solves
  constructor
  · rintro ⟨hn, hrow, hcol⟩
    let c : ℝ := (Ω 0)⁻¹
    let y : Vec n := fun j => (Ω j)⁻¹ / c
    have hc : c ≠ 0 := inv_ne_zero (hn 0).2
    have hy (j : Fin (n + 1)) : y j ≠ 0 := div_ne_zero (inv_ne_zero (hn j).2) hc
    have hy0 : y 0 = 1 := div_self hc
    have hw (j : Fin (n + 1)) : Ω j = (c * y j)⁻¹ := by
      have hcy : c * y j = (Ω j)⁻¹ := by
        change c * ((Ω j)⁻¹ / c) = (Ω j)⁻¹
        field_simp [hc]
        <;> ring
      rw [hcy, inv_inv]
    have hf (i : Fin (n + 1)) : Φ i = c * rowForm φ X y i :=
      (hrow i).trans (OMA.mo134188_row φ X y Ω c hw i)
    have hr (i : Fin (n + 1)) : rowForm φ X y i ≠ 0 := by
      intro hz
      exact (hn i).1 (by rw [hf i, hz, mul_zero])
    refine ⟨y, c, hc, hy0, ⟨hy, hr, ?_⟩, hf, hw⟩
    intro j
    exact (OMA.mo134188_col φ X y Φ Ω c hc hy hr hf hw j).mp (hcol j)
  · rintro ⟨y, c, hc, _, ⟨hy, hr, hpoly⟩, hf, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hf i, hw i]
      exact ⟨mul_ne_zero hc (hr i), inv_ne_zero (mul_ne_zero hc (hy i))⟩
    · intro i
      exact (hf i).trans (OMA.mo134188_row φ X y Ω c hw i).symm
    · intro j
      exact (OMA.mo134188_col φ X y Φ Ω c hc hy hr hf hw j).mpr (hpoly j)