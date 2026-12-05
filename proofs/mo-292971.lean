import OMAStatements.S_mo_292971
import Mathlib

namespace OMA.Aux292971

open Finset Set OMA.S_mo_292971

lemma split_sub_merged (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    Split m n r P ⊆ Merged m n r P := by
  rintro T ⟨x, y, v, hv, hT⟩
  exact ⟨fun a i j => x a i * y a j, v, hv, hT⟩

lemma merged_sub_split_left (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * m) P := by
  rintro T ⟨M, v, hv, hT⟩
  refine ⟨fun b i => if (finProdFinEquiv.symm b).2 = i then 1 else 0,
    fun b j => M (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 j,
    fun b => v (finProdFinEquiv.symm b).1, fun b => hv _, ?_⟩
  intro i j k
  rw [hT i j k]
  have key := Fintype.sum_equiv (finProdFinEquiv (m := r) (n := m)).symm
    (fun b => (if (finProdFinEquiv.symm b).2 = i then (1 : ℂ) else 0) *
      M (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 j * v (finProdFinEquiv.symm b).1 k)
    (fun p : Fin r × Fin m => (if p.2 = i then (1 : ℂ) else 0) * M p.1 p.2 j * v p.1 k)
    (fun b => rfl)
  rw [key, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

lemma merged_sub_split_right (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * n) P := by
  rintro T ⟨M, v, hv, hT⟩
  refine ⟨fun b i => M (finProdFinEquiv.symm b).1 i (finProdFinEquiv.symm b).2,
    fun b j => if (finProdFinEquiv.symm b).2 = j then 1 else 0,
    fun b => v (finProdFinEquiv.symm b).1, fun b => hv _, ?_⟩
  intro i j k
  rw [hT i j k]
  have key := Fintype.sum_equiv (finProdFinEquiv (m := r) (n := n)).symm
    (fun b => M (finProdFinEquiv.symm b).1 i (finProdFinEquiv.symm b).2 *
      (if (finProdFinEquiv.symm b).2 = j then (1 : ℂ) else 0) * v (finProdFinEquiv.symm b).1 k)
    (fun p : Fin r × Fin n => M p.1 i p.2 * (if p.2 = j then (1 : ℂ) else 0) * v p.1 k)
    (fun b => rfl)
  rw [key, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul, mul_ite]

lemma merged_sub_split (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * min m n) P := by
  rcases min_choice m n with h | h
  · rw [h]; exact merged_sub_split_left m n r P
  · rw [h]; exact merged_sub_split_right m n r P

lemma one_mem_atoms {s : ℕ} (d : Fin s → ℕ) : (fun _ => (1 : ℂ)) ∈ atoms d :=
  ⟨fun _ _ => 1, fun k => by simp⟩

lemma part5 (m n s : ℕ) (hm : 0 < m) (hn : 0 < n) (d : Fin s → ℕ) (hd : ∀ j, 0 < d j) :
    ∃ T ∈ Split m n 1 (atoms d), T ∉ closure (Merged m n 0 (atoms d)) := by
  refine ⟨fun _ _ _ => 1, ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1,
    fun _ => one_mem_atoms d, fun i j k => by simp⟩, ?_⟩
  intro hT
  have hcl : IsClosed {T : Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ |
      T ⟨0, hm⟩ ⟨0, hn⟩ (fun t => ⟨0, hd t⟩) = 0} := by
    apply isClosed_eq
    · fun_prop
    · exact continuous_const
  have hsub : Merged m n 0 (atoms d) ⊆ {T : Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ |
      T ⟨0, hm⟩ ⟨0, hn⟩ (fun t => ⟨0, hd t⟩) = 0} := by
    rintro T ⟨M, v, hv, hT⟩
    simp [hT]
  have h0 := closure_minimal hsub hcl hT
  simp at h0

lemma part6 (m n s : ℕ) (d : Fin s → ℕ) (hd : ∀ j, 0 < d j) :
    ∃ T ∈ Merged m n 1 (atoms d), ∀ r < min m n, T ∉ closure (Split m n r (atoms d)) := by
  refine ⟨fun i j _ => if (i : ℕ) = (j : ℕ) then 1 else 0,
    ⟨fun _ i j => if (i : ℕ) = (j : ℕ) then 1 else 0, fun _ _ => 1,
      fun _ => one_mem_atoms d, fun i j k => by simp⟩, ?_⟩
  intro r hr hT
  have h1 : r + 1 ≤ m := by omega
  have h2 : r + 1 ≤ n := by omega
  let F : (Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ) → ℂ := fun T =>
    Matrix.det (Matrix.of fun (i j : Fin (r + 1)) =>
      T (Fin.castLE h1 i) (Fin.castLE h2 j) (fun t => ⟨0, hd t⟩))
  have hF : Continuous F := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [Matrix.of_apply]
    fun_prop
  have hcl : IsClosed {T | F T = 0} := isClosed_eq hF continuous_const
  have hsub : Split m n r (atoms d) ⊆ {T | F T = 0} := by
    rintro T ⟨x, y, v, hv, hT⟩
    show Matrix.det (Matrix.of fun (i j : Fin (r + 1)) =>
      T (Fin.castLE h1 i) (Fin.castLE h2 j) (fun t => ⟨0, hd t⟩)) = 0
    have hXY : (Matrix.of fun (i j : Fin (r + 1)) =>
        T (Fin.castLE h1 i) (Fin.castLE h2 j) (fun t => ⟨0, hd t⟩)) =
        (Matrix.of fun (i : Fin (r + 1)) (a : Fin r) => x a (Fin.castLE h1 i)) *
        (Matrix.of fun (a : Fin r) (j : Fin (r + 1)) =>
          y a (Fin.castLE h2 j) * v a (fun t => ⟨0, hd t⟩)) := by
      ext i j
      simp [Matrix.mul_apply, hT, mul_assoc]
    by_contra hne
    have hunit : IsUnit (Matrix.of fun (i j : Fin (r + 1)) =>
        T (Fin.castLE h1 i) (Fin.castLE h2 j) (fun t => ⟨0, hd t⟩)) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr hne
    have hrank := Matrix.rank_of_isUnit _ hunit
    rw [hXY] at hrank
    have h3 := Matrix.rank_mul_le_left
      (Matrix.of fun (i : Fin (r + 1)) (a : Fin r) => x a (Fin.castLE h1 i))
      (Matrix.of fun (a : Fin r) (j : Fin (r + 1)) =>
        y a (Fin.castLE h2 j) * v a (fun t => ⟨0, hd t⟩))
    have h4 := Matrix.rank_le_width
      (Matrix.of fun (i : Fin (r + 1)) (a : Fin r) => x a (Fin.castLE h1 i))
    rw [Fintype.card_fin] at hrank
    omega
  have h0 : F (fun i j _ => if (i : ℕ) = (j : ℕ) then 1 else 0) = 0 :=
    closure_minimal hsub hcl hT
  have h1' : F (fun i j _ => if (i : ℕ) = (j : ℕ) then 1 else 0) = 1 := by
    show Matrix.det (Matrix.of fun (i j : Fin (r + 1)) =>
      if ((Fin.castLE h1 i : Fin m) : ℕ) = ((Fin.castLE h2 j : Fin n) : ℕ) then (1 : ℂ) else 0) = 1
    have h5 : (Matrix.of fun (i j : Fin (r + 1)) =>
        if ((Fin.castLE h1 i : Fin m) : ℕ) = ((Fin.castLE h2 j : Fin n) : ℕ)
          then (1 : ℂ) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [h5, Matrix.det_one]
  rw [h1'] at h0
  exact one_ne_zero h0

end OMA.Aux292971

theorem OMA.solution : type_of% @OMA.S_mo_292971.main := by
  intro m n s hm hn d hd
  exact ⟨fun r => ⟨OMA.Aux292971.split_sub_merged m n r _,
    OMA.Aux292971.merged_sub_split m n r _,
    closure_mono (OMA.Aux292971.split_sub_merged m n r _),
    closure_mono (OMA.Aux292971.merged_sub_split m n r _)⟩,
    OMA.Aux292971.part5 m n s hm hn d hd,
    OMA.Aux292971.part6 m n s d hd⟩
