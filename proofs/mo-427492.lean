import OMAStatements.S_mo_427492

open OMA.S_mo_427492

namespace OMA.P_mo_427492

variable {d : ℕ}

theorem cost_cons (w : Lattice d → ℕ) (a : Lattice d) (t : List (Lattice d)) :
    Cost w (a :: t) = w a + Cost w t := by
  simp [Cost]

theorem cost_append (w : Lattice d → ℕ) (s t : List (Lattice d)) :
    Cost w (s ++ t) = Cost w s + Cost w t := by
  simp [Cost]

theorem shortest_le (w : Lattice d → ℕ) {x : Lattice d} {n : ℕ} (h : Attains w x n) :
    shortest w x ≤ n := by
  classical
  unfold shortest
  exact Nat.find_min' _ h

theorem shortest_spec (w : Lattice d → ℕ) (x : Lattice d) : Attains w x (shortest w x) := by
  classical
  unfold shortest
  exact Nat.find_spec (exists_cost w x)

theorem sum_le (ℓ : Lattice d → ℕ) (hℓ : IsLength ℓ) (v : List (Lattice d)) :
    ℓ v.sum ≤ Cost ℓ v := by
  induction v with
  | nil => simp [Cost, hℓ.1]
  | cons a t ih =>
    rw [List.sum_cons, cost_cons]
    exact (hℓ.2.2 a t.sum).trans (by omega)

theorem sum_map_neg (l : List (Lattice d)) : (l.map (fun a => -a)).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; abel

theorem shortest_neg_le (w : Lattice d → ℕ) (hw : ∀ x, w (-x) = w x) (x : Lattice d) :
    shortest w (-x) ≤ shortest w x := by
  obtain ⟨v, hv, hc⟩ := shortest_spec w x
  refine shortest_le w ⟨v.map (fun a => -a), by rw [sum_map_neg, hv], ?_⟩
  rw [← hc]
  unfold Cost
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact hw a

theorem isLength_shortest (w : Lattice d → ℕ) (hw : ∀ x, w (-x) = w x) :
    IsLength (shortest w) := by
  refine ⟨?_, fun x => ?_, fun x y => ?_⟩
  · exact Nat.le_zero.mp (shortest_le w ⟨[], by simp, by simp [Cost]⟩)
  · apply le_antisymm (shortest_neg_le w hw x)
    have := shortest_neg_le w hw (-x)
    rwa [neg_neg] at this
  · obtain ⟨v1, hv1, hc1⟩ := shortest_spec w x
    obtain ⟨v2, hv2, hc2⟩ := shortest_spec w y
    refine shortest_le w ⟨v1 ++ v2, by rw [List.sum_append, hv1, hv2], ?_⟩
    rw [cost_append, hc1, hc2]

theorem shortest_le_w (w : Lattice d → ℕ) (x : Lattice d) : shortest w x ≤ w x :=
  shortest_le w ⟨[x], by simp, by simp [Cost]⟩

theorem cost_replicate (w : Lattice d → ℕ) (x : Lattice d) (k : ℕ) :
    Cost w (List.replicate k x) = k * w x := by
  simp [Cost, List.sum_replicate]

theorem elem_le_cost (w : Lattice d → ℕ) (v : List (Lattice d)) :
    ∀ y ∈ v, w y ≤ Cost w v := by
  induction v with
  | nil => simp
  | cons a t ih =>
    intro y hy
    rw [cost_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := ih y hy; omega

theorem coord_bound (w : Lattice d → ℕ) (hpos : ∀ x ≠ 0, 0 < w x) (B : ℤ) (n : ℕ)
    (hB : ∀ y, w y ≤ n → ∀ i, |y i| ≤ B) (hB0 : 0 ≤ B) :
    ∀ v : List (Lattice d), (∀ y ∈ v, w y ≤ n) → ∀ i, |v.sum i| ≤ (Cost w v : ℤ) * B := by
  intro v
  induction v with
  | nil => intro _ i; simp [Cost]
  | cons a t ih =>
    intro hv i
    rw [List.sum_cons, cost_cons, Pi.add_apply]
    have ht := ih (fun y hy => hv y (List.mem_cons_of_mem a hy)) i
    have ha : |a i| ≤ (w a : ℤ) * B := by
      by_cases ha0 : a = 0
      · subst ha0; simp; positivity
      · have h1 : 1 ≤ w a := hpos a ha0
        have h2 := hB a (hv a List.mem_cons_self) i
        have : (1 : ℤ) ≤ w a := by exact_mod_cast h1
        nlinarith
    calc |a i + t.sum i| ≤ |a i| + |t.sum i| := abs_add_le _ _
      _ ≤ (w a : ℤ) * B + (Cost w t : ℤ) * B := add_le_add ha ht
      _ = ((w a + Cost w t : ℕ) : ℤ) * B := by push_cast; ring

end OMA.P_mo_427492

open OMA.P_mo_427492 in
theorem OMA.solution : type_of% @OMA.S_mo_427492.main := by
  intro d
  refine ⟨fun ℓ => ⟨fun hℓ => ⟨ℓ, hℓ.2.1, ?_⟩, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
  · funext x
    apply le_antisymm
    · obtain ⟨v, hv, hc⟩ := shortest_spec ℓ x
      rw [← hc, ← hv]
      exact sum_le ℓ hℓ v
    · exact shortest_le_w ℓ x
  · rintro ⟨w, hw, rfl⟩
    exact isLength_shortest w hw
  · intro hprop
    refine ⟨fun x hx => ?_, fun n => ?_⟩
    · by_contra h0
      have hw0 : w x = 0 := by omega
      have hsub : Set.range (fun k : ℕ => k • x) ⊆ {y | shortest w y = 0} := by
        rintro y ⟨k, rfl⟩
        refine Nat.le_zero.mp (shortest_le w ⟨List.replicate k x, by simp [List.sum_replicate], ?_⟩)
        rw [cost_replicate, hw0, mul_zero]
      have hinj : Function.Injective (fun k : ℕ => k • x) := by
        intro k k' hkk
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact hx (funext hcon)
        have := congrFun hkk i
        simp only [Pi.smul_apply, nsmul_eq_mul] at this
        have := mul_right_cancel₀ hi this
        exact_mod_cast this
      exact (Set.infinite_range_of_injective hinj) ((hprop 0).subset hsub)
    · refine ((Finset.range (n + 1)).finite_toSet.biUnion fun m _ => hprop m).subset ?_
      intro x hx
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio]
      exact ⟨shortest w x, by have := shortest_le_w w x; simp only [Set.mem_setOf_eq] at hx; omega, rfl⟩
  · rintro ⟨hpos, hfin⟩ n
    have hT := hfin n
    let B : ℤ := ∑ y ∈ hT.toFinset, ∑ i, |y i|
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun i _ => abs_nonneg _
    have hB : ∀ y, w y ≤ n → ∀ i, |y i| ≤ B := by
      intro y hy i
      have hmem : y ∈ hT.toFinset := (Set.Finite.mem_toFinset hT).mpr hy
      calc |y i| ≤ ∑ j, |y j| :=
            Finset.single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        _ ≤ B := Finset.single_le_sum (f := fun y : Lattice d => ∑ j, |y j|)
            (fun y _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hmem
    have hbox : {x : Lattice d | ∀ i, x i ∈ Set.Icc (-((n : ℤ) * B)) ((n : ℤ) * B)}.Finite := by
      have := Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-((n : ℤ) * B)) ((n : ℤ) * B))
        (fun _ => Set.finite_Icc _ _)
      convert this using 1
      ext x; simp [Pi.le_def, forall_and]
    refine hbox.subset ?_
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    obtain ⟨v, hv, hc⟩ := shortest_spec w x
    rw [hx] at hc
    have hle : ∀ y ∈ v, w y ≤ n := fun y hy => hc ▸ elem_le_cost w v y hy
    intro i
    have := coord_bound w hpos B n hB hB0 v hle i
    rw [hv, hc] at this
    exact abs_le.mp this
