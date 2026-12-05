import OMAStatements.S_mo_273643

open Finset
open scoped BigOperators

lemma OMA.sparse_union_bound {M N d : ℕ} (A : Fin M → Fin N → Bool)
    (hA : ∀ i, ((univ : Finset (Fin N)).filter (fun j => A i j = true)).card ≤ d)
    (rows : Finset (Fin M)) :
    (rows.biUnion (fun i => univ.filter (fun j => A i j = true))).card ≤ rows.card * d := by
  calc
    _ ≤ ∑ i ∈ rows, (univ.filter (fun j => A i j = true)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ rows, d := sum_le_sum (fun i _ => hA i)
    _ = rows.card * d := by simp

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  let ones (i : Fin M) := univ.filter (fun j => A i j = true)
  let bad := rows.biUnion ones
  have hbad : bad.card ≤ rows.card * d := OMA.sparse_union_bound A hA rows
  refine ⟨badᶜ, ?_, ?_⟩
  · rw [card_compl, Fintype.card_fin]
    omega
  · intro i hi j hj
    have hnot : j ∉ bad := mem_compl.mp hj
    cases h : A i j with
    | false => rfl
    | true =>
      exact False.elim (hnot (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ j, h⟩⟩))