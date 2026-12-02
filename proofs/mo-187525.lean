import OMAStatements.S_mo_187525

namespace OMA.S_mo_187525

lemma constant_partition_one (b : Bool) :
    HasMonochromaticPartition (fun (_ _ : Fin 2) => b) 1 := by
  refine ⟨fun _ => Set.univ, fun _ => Set.univ, ?_, ?_⟩
  · intro t
    exact ⟨⟨0, Set.mem_univ _⟩, ⟨0, Set.mem_univ _⟩, b, fun _ _ _ _ => rfl⟩
  · intro p
    exact ⟨0, ⟨Set.mem_univ _, Set.mem_univ _⟩, fun _ _ => Subsingleton.elim _ _⟩

lemma constant_of_partition_one {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (h : HasMonochromaticPartition A 1) : ∃ b : Bool, ∀ i j, A i j = b := by
  obtain ⟨R, C, hmono, hcover⟩ := h
  obtain ⟨_, _, b, hb⟩ := hmono 0
  refine ⟨b, ?_⟩
  intro i j
  obtain ⟨t, ht, _⟩ := hcover (i, j)
  have ht0 : t = 0 := Subsingleton.elim _ _
  subst t
  exact hb i ht.1 j ht.2

end OMA.S_mo_187525

open OMA.S_mo_187525

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187525.main) := by
  intro h
  obtain ⟨c, d, k, _, _, hk, hA⟩ := h 1 (by decide)
  have hk' : (k : ℝ) = (1 : ℝ) := by simpa using hk
  have hk1 : k = 1 := by exact_mod_cast hk'
  subst k
  obtain ⟨n, A, _, hpart, huniv⟩ := hA 2 (by decide)
  obtain ⟨b, hb⟩ := constant_of_partition_one hpart
  obtain ⟨r, s, hrs⟩ := huniv (fun _ _ => !b) (constant_partition_one (!b))
  have hentry : A (r 0) (s 0) = !b := congrFun (congrFun hrs 0) 0
  have hcontra : b = !b := (hb (r 0) (s 0)).symm.trans hentry
  cases b <;> cases hcontra
