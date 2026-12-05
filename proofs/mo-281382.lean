import OMAStatements.S_mo_281382
import Mathlib

namespace SchinzelTable
open OMA.S_mo_281382

abbrev P := ℤ × ℤ

def coords (B : ℕ) : List ℤ :=
  (List.range (2*B+1)).map (fun (i : ℕ) => (i : ℤ) - (B : ℤ))

def box (B : ℕ) : List P :=
  (coords B).flatMap (fun x => (coords B).map (fun y => (x,y)))

lemma mem_coords (B : ℕ) (x : ℤ) : x ∈ coords B ↔ -(B : ℤ) ≤ x ∧ x ≤ B := by
  simp only [coords, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h₁,h₂⟩
    exact ⟨(x+(B : ℤ)).toNat, by omega, by omega⟩

lemma mem_box (B : ℕ) (p : P) : p ∈ box B ↔ p.1 ∈ coords B ∧ p.2 ∈ coords B := by
  rcases p with ⟨x,y⟩
  simp [box, List.mem_flatMap, List.mem_map]

lemma coords_nodup (B : ℕ) : (coords B).Nodup := by
  unfold coords
  exact List.nodup_range.map (fun _ _ h => by omega)

lemma box_nodup (B : ℕ) : (box B).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro x hx
    exact (coords_nodup B).map (fun _ _ h => congrArg Prod.snd h)
  · apply (coords_nodup B).imp
    intro x y h p hp hq
    simp only [List.mem_map] at hp hq
    obtain ⟨i,hi,rfl⟩ := hp
    obtain ⟨j,hj,e⟩ := hq
    exact h (congrArg Prod.fst e).symm

def normSq (d a b : ℤ) (p : P) : ℤ := (d*p.1-a)^2 + (d*p.2-b)^2

def scan (B : ℕ) (d a b R : ℤ) : List P :=
  (box B).filter (fun p => decide (normSq d a b p = R))

lemma in_circle (d a b R : ℤ) (p : P) (hd : 0 < d) :
    p ∈ pts ((a:ℚ)/(d:ℚ),(b:ℚ)/(d:ℚ)) ((R:ℚ)/(d:ℚ)^2) ↔ normSq d a b p = R := by
  have hq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  change ((p.1:ℚ) - (a:ℚ)/(d:ℚ))^2 + ((p.2:ℚ) - (b:ℚ)/(d:ℚ))^2 = _ ↔ _
  rw [eq_div_iff (pow_ne_zero _ hq)]
  have he : (((p.1:ℚ) - (a:ℚ)/(d:ℚ))^2 + ((p.2:ℚ) - (b:ℚ)/(d:ℚ))^2) * (d:ℚ)^2 = (normSq d a b p : ℚ) := by
    unfold normSq
    push_cast
    field_simp
  rw [he]
  norm_cast

lemma coord_bound (B : ℕ) (d C R x a : ℤ) (hd : 0 < d)
    (ht : 0 ≤ d*((B:ℤ)+1)-C) (hR : R < (d*((B:ℤ)+1)-C)^2)
    (ha₁ : -C ≤ a) (ha₂ : a ≤ C) (hx : (d*x-a)^2 ≤ R) : x ∈ coords B := by
  rw [mem_coords]
  constructor
  · by_contra! h
    have h₁ : d*x ≤ d*(-((B:ℤ)+1)) := mul_le_mul_of_nonneg_left (by omega) hd.le
    have h₂ : d*((B:ℤ)+1)-C ≤ -(d*x-a) := by linarith
    have h₃ := sq_le_sq' (show -( -(d*x-a)) ≤ d*((B:ℤ)+1)-C by linarith) h₂
    rw [neg_sq] at h₃
    omega
  · by_contra! h
    have h₁ : d*((B:ℤ)+1) ≤ d*x := mul_le_mul_of_nonneg_left (by omega) hd.le
    have h₂ : d*((B:ℤ)+1)-C ≤ d*x-a := by linarith
    have h₃ := sq_le_sq' (show -(d*x-a) ≤ d*((B:ℤ)+1)-C by linarith) h₂
    omega

lemma count (B : ℕ) (d a b C R : ℤ) (hd : 0 < d)
    (ht : 0 ≤ d*((B:ℤ)+1)-C) (hR : R < (d*((B:ℤ)+1)-C)^2)
    (ha₁ : -C ≤ a) (ha₂ : a ≤ C) (hb₁ : -C ≤ b) (hb₂ : b ≤ C) :
    (pts ((a:ℚ)/(d:ℚ),(b:ℚ)/(d:ℚ)) ((R:ℚ)/(d:ℚ)^2)).ncard = (scan B d a b R).length := by
  have he : pts ((a:ℚ)/(d:ℚ),(b:ℚ)/(d:ℚ)) ((R:ℚ)/(d:ℚ)^2) = ((scan B d a b R).toFinset : Set P) := by
    ext p
    rw [in_circle d a b R p hd]
    simp only [Finset.mem_coe, List.mem_toFinset, scan, List.mem_filter, decide_eq_true_eq, mem_box]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, h⟩
      · unfold normSq at h
        exact coord_bound B d C R p.1 a hd ht hR ha₁ ha₂ (by linarith [sq_nonneg (d*p.2-b)])
      · unfold normSq at h
        exact coord_bound B d C R p.2 b hd ht hR hb₁ hb₂ (by linarith [sq_nonneg (d*p.1-a)])
    · exact And.right
  rw [he, Set.ncard_coe_finset]
  exact List.toFinset_card_of_nodup ((box_nodup B).filter _)

end SchinzelTable

open SchinzelTable

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_281382.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := count 1 2 1 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    convert (h.trans (show (scan 1 2 1 1 2).length = 4 by decide)) using 3 <;> norm_num [Prod.mk.injEq]
  · have h := count 6 6 1 1 1 1250 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    convert (h.trans (show (scan 6 6 1 1 1250).length = 5 by decide)) using 3 <;> norm_num [Prod.mk.injEq]
  · have h := count 3 2 1 0 1 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    convert (h.trans (show (scan 3 2 1 0 25).length = 6 by decide)) using 3 <;> norm_num [Prod.mk.injEq]
  · have h := count 24 22 9 5 9 276250 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    convert (h.trans (show (scan 24 22 9 5 276250).length = 7 by decide)) using 3 <;> norm_num [Prod.mk.injEq]
  · have h := count 2 2 1 1 1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    convert (h.trans (show (scan 2 2 1 1 10).length = 8 by decide)) using 3 <;> norm_num [Prod.mk.injEq]
  · have h := count 16 6 1 1 1 8450 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    convert (h.trans (show (scan 16 6 1 1 8450).length = 9 by decide)) using 3 <;> norm_num [Prod.mk.injEq]
  · have h := count 13 2 1 0 1 625 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    convert (h.trans (show (scan 13 2 1 0 625).length = 10 by decide)) using 3 <;> norm_num [Prod.mk.injEq]