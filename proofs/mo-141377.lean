import OMAStatements.S_mo_141377

namespace OMA.S_mo_141377
open Finset
open scoped BigOperators
variable {N L B W D a : ℕ}

def capped (B : ℕ) (v : Fin N → Fin L → Bool) : MatrixN N :=
  fun i j => min B (distance (fun c => bits (fun t => v t c) i)
    (fun c => bits (fun t => v t c) j))

lemma capped_succ (v : Fin N → Fin (L+1) → Bool) :
    capped B v = step B (capped B (fun i c => v i c.succ)) (fun i => v i 0) := by
  funext i j
  simp only [capped, step, distance, Fin.sum_univ_succ]
  omega

lemma mem_states_iff (s : MatrixN N) :
    s ∈ states N B L ↔ ∃ v : Fin N → Fin L → Bool, s = capped B v := by
  induction L generalizing s with
  | zero =>
    have h (v : Fin N → Fin 0 → Bool) : capped B v = fun _ _ => 0 := by
      funext i j
      simp [capped, distance]
    simp only [states, mem_singleton, h]
    exact ⟨fun hs => ⟨fun _ _ => false, hs⟩, fun ⟨_, hv⟩ => hv⟩
  | succ L ih =>
    simp only [states, mem_biUnion, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, u, rfl⟩
      obtain ⟨v, rfl⟩ := (ih t).mp ht
      refine ⟨fun i => Fin.cons (u i) (v i), ?_⟩
      rw [capped_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    · rintro ⟨v, rfl⟩
      refine ⟨capped B (fun i c => v i c.succ), (ih _).mpr ⟨_, rfl⟩, fun i => v i 0, ?_⟩
      exact (capped_succ v).symm

lemma dist_zero_iff (u v : Fin L → Bool) : distance u v = 0 ↔ u = v := by
  constructor
  · intro h
    funext c
    have hc : (if u c = v c then 0 else 1) ≤ distance u v :=
      single_le_sum (f := fun i => if u i = v i then 0 else 1)
        (fun _ _ => Nat.zero_le _) (mem_univ c)
    by_contra hne
    simp [h, hne] at hc
  · rintro rfl
    simp [distance]

lemma capped_some (v : Fin N → Fin L → Bool) (i j : Fin N) :
    capped B v (some i) (some j) = min B (distance (v i) (v j)) := rfl

lemma capped_none (v : Fin N → Fin L → Bool) (i : Fin N) :
    capped B v none (some i) = min B (distance (fun _ => false) (v i)) := rfl

lemma clipped_pos (W x : ℕ) : 0 < min (2 * W + 1) x ↔ x ≠ 0 := by omega

lemma clipped_weight (W x : ℕ) : min (2 * W + 1) x = W ↔ x = W := by omega

lemma clipped_ge (W x : ℕ) : 2 * W ≤ min (2 * W + 1) x ↔ 2 * W ≤ x := by omega

lemma clipped_lt (W x : ℕ) : min (2 * W + 1) x < 2 * W ↔ x < 2 * W := by omega

lemma injective_iff_dist (v : Fin N → Fin L → Bool) :
    (∀ i j : Fin N, i ≠ j → distance (v i) (v j) ≠ 0) ↔ Function.Injective v := by
  simp only [ne_eq, dist_zero_iff]
  constructor
  · intro h i j e
    by_contra hn
    exact h i j hn e
  · intro h i j hn e
    exact hn (h e)

lemma degree_min (countSelf : Bool) (d : Fin N → Fin N → ℕ) (i : Fin N) :
    degree countSelf W (fun i j => min (2 * W + 1) (d i j)) i = degree countSelf W d i := by
  unfold degree
  congr 1
  apply filter_congr
  intro j _
  simp only [clipped_lt]

lemma packing_min (d : Fin N → Fin N → ℕ) :
    packing W (fun i j => min (2 * W + 1) (d i j)) = packing W d := by
  unfold packing
  congr 1
  apply filter_congr
  intro S _
  simp only [clipped_ge]

lemma attainable_iff_spectrum (countSelf : Bool) :
    attainable N L W D a countSelf ↔ a ∈ spectrum N L W D countSelf := by
  rw [attainable, spectrum, mem_image]
  simp only [mem_filter, mem_states_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨capped (2 * W + 1) v, ⟨⟨v, rfl⟩, ?_⟩, ?_⟩
    · simpa only [capped_some, capped_none, clipped_pos, clipped_weight,
        injective_iff_dist, degree_min] using And.intro hv.1 (And.intro hv.2.1 hv.2.2.1)
    · simpa only [capped_some, packing_min] using hv.2.2.2
  · rintro ⟨s, ⟨⟨v, rfl⟩, hs⟩, ha⟩
    refine ⟨v, ?_⟩
    simp only [capped_some, capped_none, clipped_pos, clipped_weight,
      injective_iff_dist, degree_min] at hs
    simp only [capped_some, packing_min] at ha
    exact ⟨hs.1, hs.2.1, hs.2.2, ha⟩

end OMA.S_mo_141377

open OMA.S_mo_141377

theorem OMA.solution : type_of% @OMA.S_mo_141377.main := by
  intro p k w N hp hw a countSelf
  exact attainable_iff_spectrum countSelf
