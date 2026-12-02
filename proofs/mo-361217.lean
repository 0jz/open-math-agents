import OMAStatements.S_mo_361217
import Mathlib

namespace OMA.W256

open OMA.S_mo_361217

def L1 : List (Fin 8) := [
  0, 4, 5, 4, 1, 6, 0, 2, 0, 4, 7, 6, 3, 5, 6, 0, 6, 1, 5, 6, 7, 3, 0, 4, 6, 3, 4, 3, 0, 4, 6, 3,
  1, 4, 2, 4, 1, 4, 3, 7, 0, 1, 0, 6, 5, 6, 2, 7, 4, 0, 1, 7, 0, 3, 1, 5, 6, 5, 2, 7, 4, 5, 2, 1,
  4, 1, 2, 1, 4, 5, 3, 5, 4, 6, 0, 4, 3, 7, 6, 2, 3, 5, 2, 0, 3, 1, 5, 2, 6, 2, 1, 6, 3, 0, 1, 5,
  2, 0, 5, 6, 7, 2, 0, 3, 4, 6, 4, 2, 3, 0, 5, 2, 6, 0, 7, 2, 7, 3, 2, 4, 0, 2, 1, 3, 4, 0, 7, 2,
  7, 4, 1, 7, 5, 0, 2, 6, 5, 7, 0, 4, 3, 2, 1, 5, 4, 6, 2, 4, 7, 3, 0, 6, 5, 6, 3, 7, 1, 2, 1, 3,
  7, 3, 1, 0, 1, 7, 4, 7, 2, 1, 7, 1, 4, 7, 6, 2, 1, 5, 6, 2, 7, 4, 6, 3, 0, 2, 4, 0, 5, 4, 7, 1,
  0, 5, 6, 3, 5, 7, 3, 7, 0, 5, 6, 1, 0, 5, 7, 6, 7, 2, 0, 5, 6, 5, 3, 7, 2, 1, 2, 4, 3, 4, 7, 3,
  2, 1, 5, 2, 6, 1, 3, 0, 3, 6, 5, 7, 1, 4, 1, 3, 4, 7, 5, 0, 3, 2, 6, 1, 5, 0, 5, 6, 1, 5, 7, 3]

def C1 : List ℕ := [
  0, 1, 17, 49, 33, 35, 99, 98, 102, 103, 119, 247, 183, 191, 159, 223, 222, 158, 156, 188, 252, 124, 116, 117, 101, 37, 45, 61, 53, 52, 36, 100,
  108, 110, 126, 122, 106, 104, 120, 112, 240, 241, 243, 242, 178, 146, 210, 214, 86, 70, 71, 69, 197, 196, 204, 206, 238, 174, 142, 138, 10, 26, 58, 62,
  60, 44, 46, 42, 40, 56, 24, 16, 48, 32, 96, 97, 113, 121, 249, 185, 189, 181, 149, 145, 144, 152, 154, 186, 190, 254, 250, 248, 184, 176, 177, 179,
  147, 151, 150, 182, 246, 118, 114, 115, 123, 107, 43, 59, 63, 55, 54, 22, 18, 82, 83, 211, 215, 87, 95, 91, 75, 74, 78, 76, 68, 84, 85, 213,
  209, 81, 65, 67, 195, 227, 226, 230, 166, 134, 6, 7, 23, 31, 27, 25, 57, 41, 105, 109, 125, 253, 245, 244, 180, 148, 212, 220, 92, 94, 90, 88,
  80, 208, 216, 218, 219, 217, 89, 73, 201, 205, 207, 79, 77, 93, 221, 157, 153, 155, 187, 251, 255, 127, 111, 47, 39, 38, 34, 50, 51, 19, 3, 131,
  129, 128, 160, 224, 232, 200, 72, 64, 192, 193, 225, 161, 163, 162, 130, 2, 66, 194, 198, 199, 231, 167, 135, 143, 15, 11, 9, 13, 29, 21, 5, 133,
  141, 137, 139, 171, 175, 239, 237, 229, 228, 236, 172, 140, 12, 14, 30, 28, 20, 4, 132, 164, 165, 173, 169, 233, 235, 203, 202, 234, 170, 168, 136, 8]

def L2 : List (Fin 8) := [
  4, 6, 7, 2, 5, 1, 7, 3, 5, 7, 6, 5, 7, 0, 6, 3, 7, 4, 1, 5, 2, 3, 5, 7, 4, 1, 3, 7, 3, 6, 2, 3,
  0, 7, 1, 4, 6, 0, 2, 4, 6, 2, 4, 7, 1, 0, 7, 2, 0, 6, 7, 3, 2, 6, 0, 5, 6, 3, 7, 0, 2, 4, 7, 6,
  4, 1, 3, 4, 5, 7, 4, 0, 3, 4, 1, 5, 0, 1, 6, 4, 3, 6, 4, 0, 2, 3, 0, 6, 5, 7, 3, 1, 0, 4, 2, 1,
  7, 5, 1, 0, 6, 4, 7, 2, 1, 6, 4, 1, 3, 2, 0, 6, 3, 4, 1, 5, 2, 3, 4, 2, 1, 6, 7, 1, 4, 2, 3, 0,
  5, 6, 1, 0, 2, 5, 1, 2, 0, 4, 5, 6, 1, 5, 2, 6, 4, 3, 2, 5, 0, 4, 7, 0, 4, 0, 2, 5, 3, 4, 1, 0,
  3, 7, 5, 2, 6, 0, 4, 1, 0, 3, 7, 2, 4, 0, 1, 4, 5, 2, 4, 6, 7, 1, 0, 5, 7, 2, 5, 3, 4, 1, 5, 6,
  2, 1, 0, 2, 3, 5, 7, 1, 5, 2, 7, 6, 3, 2, 5, 6, 1, 7, 5, 3, 0, 1, 7, 5, 3, 4, 0, 2, 1, 7, 0, 6,
  5, 2, 0, 6, 1, 7, 6, 3, 2, 0, 3, 4, 5, 3, 4, 6, 7, 0, 5, 7, 3, 6, 7, 3, 1, 6, 5, 2, 6, 5, 1, 3]

def C2 : List ℕ := [
  0, 16, 80, 208, 212, 244, 246, 118, 126, 94, 222, 158, 190, 62, 63, 127, 119, 247, 231, 229, 197, 193, 201, 233, 105, 121, 123, 115, 243, 251, 187, 191,
  183, 182, 54, 52, 36, 100, 101, 97, 113, 49, 53, 37, 165, 167, 166, 38, 34, 35, 99, 227, 235, 239, 175, 174, 142, 206, 198, 70, 71, 67, 83, 211,
  147, 131, 129, 137, 153, 185, 57, 41, 40, 32, 48, 50, 18, 19, 17, 81, 65, 73, 9, 25, 24, 28, 20, 21, 85, 117, 245, 253, 255, 254, 238, 234,
  232, 104, 72, 74, 75, 11, 27, 155, 159, 157, 221, 205, 207, 199, 195, 194, 130, 138, 154, 152, 184, 188, 180, 164, 160, 162, 226, 98, 96, 112, 116, 124,
  125, 93, 29, 31, 30, 26, 58, 56, 60, 61, 45, 13, 77, 79, 111, 107, 43, 59, 51, 55, 23, 22, 6, 134, 135, 151, 150, 146, 178, 186, 170, 168,
  169, 161, 33, 1, 5, 69, 68, 84, 86, 87, 95, 223, 219, 203, 202, 200, 216, 248, 252, 236, 172, 44, 46, 47, 15, 143, 139, 171, 163, 179, 177, 145,
  209, 213, 215, 214, 210, 218, 250, 122, 120, 88, 92, 220, 156, 148, 144, 176, 240, 242, 114, 82, 90, 91, 89, 217, 249, 241, 225, 224, 228, 230, 102, 103,
  39, 7, 3, 2, 66, 64, 192, 128, 136, 140, 141, 133, 149, 181, 189, 173, 237, 109, 108, 76, 204, 196, 132, 4, 12, 14, 78, 110, 106, 42, 10, 8]

def tOf (L : List (Fin 8)) : Fin 256 → Fin 8 := fun i => L.getD i.val 0

theorem word_succ (t : Fin 256 → Fin 8) (k : ℕ) (hk : k < 256) (b : Fin 8) :
    word t (k+1) b = xor (word t k b) (decide (t ⟨k,hk⟩ = b)) := by
  unfold word
  have hsplit : (Finset.univ.filter (fun i : Fin 256 => i.val < k+1 ∧ t i = b)) =
      (Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b)) ∪
        (if t ⟨k,hk⟩ = b then {⟨k,hk⟩} else ∅) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
      · exact Or.inl ⟨h, h2⟩
      · right
        have : i = ⟨k,hk⟩ := Fin.ext h
        subst this; simp [h2]
    · rintro (⟨h1,h2⟩ | h)
      · exact ⟨by omega, h2⟩
      · split_ifs at h with hb
        · simp at h; subst h; exact ⟨by simp, hb⟩
        · simp at h
  by_cases hb : t ⟨k,hk⟩ = b
  · rw [hsplit, if_pos hb, Finset.card_union_of_disjoint (by simp), Finset.card_singleton]
    simp only [hb, Nat.odd_add_one, decide_true, Bool.xor_true, decide_not]
  · rw [hsplit, if_neg hb]; simp [hb]

theorem word_eq (L : List (Fin 8)) (C : List ℕ) (h0 : C.getD 0 0 = 0)
    (hstep : ∀ k : Fin 255, C.getD (k.val+1) 0 = C.getD k.val 0 ^^^ 2 ^ (L.getD k.val 0).val)
    (k : ℕ) (hk : k < 256) (b : Fin 8) :
    word (tOf L) k b = (C.getD k 0).testBit b.val := by
  induction k with
  | zero =>
    simp only [word]
    rw [h0]
    simp
  | succ k ih =>
    rw [word_succ _ k (by omega), ih (by omega), hstep ⟨k, by omega⟩, Nat.testBit_xor,
      Nat.testBit_two_pow]
    congr 1
    simp [tOf, Fin.ext_iff]

theorem inj_of (L : List (Fin 8)) (C : List ℕ) (h0 : C.getD 0 0 = 0)
    (hstep : ∀ k : Fin 255, C.getD (k.val+1) 0 = C.getD k.val 0 ^^^ 2 ^ (L.getD k.val 0).val)
    (hlt : ∀ k : Fin 256, C.getD k.val 0 < 256) (hlen : C.length = 256) (hnd : C.Nodup) :
    Function.Injective (fun k : Fin 256 => word (tOf L) k.val) := by
  intro j k hjk
  have hb : ∀ b : Fin 8, (C.getD j.val 0).testBit b.val = (C.getD k.val 0).testBit b.val := by
    intro b
    rw [← word_eq L C h0 hstep j.val j.isLt b, ← word_eq L C h0 hstep k.val k.isLt b]
    exact congrFun hjk b
  have he : C.getD j.val 0 = C.getD k.val 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · exact hb ⟨i,hi⟩
    · have h256 : (256:ℕ) ≤ 2 ^ i := by
        calc (256:ℕ) = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hlt j) h256),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hlt k) h256)]
  have hj : j.val < C.length := by rw [hlen]; exact j.isLt
  have hk : k.val < C.length := by rw [hlen]; exact k.isLt
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at he
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 he)

def Pat (t : Fin 256 → Fin 8) : Prop := ∃ i : Fin 256, t i = t (i+2) ∧ t (i+2) = t (i+4)

theorem pat_of_equiv {t t' : Fin 256 → Fin 8} (h : Equivalent t t') (hP : Pat t') : Pat t := by
  obtain ⟨σ, s, h | h⟩ := h <;> obtain ⟨i, h1, h2⟩ := hP
  · refine ⟨s+i, ?_, ?_⟩
    · rw [h i, h (i+2)] at h1
      have := σ.injective h1
      rwa [← add_assoc] at this
    · rw [h (i+2), h (i+4)] at h2
      have := σ.injective h2
      rwa [← add_assoc, ← add_assoc] at this
  · rw [h i, h (i+2)] at h1
    rw [h (i+2), h (i+4)] at h2
    have e1 := σ.injective h1
    have e2 := σ.injective h2
    refine ⟨s-(i+4), ?_, ?_⟩
    · have a1 : s - (i+4) + 2 = s - (i+2) := by
        have h4 : (4 : Fin 256) = 2 + 2 := by decide
        rw [h4]; abel
      have a2 : s - (i+4) + 4 = s - i := by abel
      rw [a1]; exact e2.symm
    · have a1 : s - (i+4) + 2 = s - (i+2) := by
        have h4 : (4 : Fin 256) = 2 + 2 := by decide
        rw [h4]; abel
      have a2 : s - (i+4) + 4 = s - i := by abel
      rw [a1, a2]; exact e1.symm

theorem bal1 : IsBalancedCyclicGray (tOf L1) :=
  ⟨inj_of L1 C1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel), by decide +kernel⟩

theorem bal2 : IsBalancedCyclicGray (tOf L2) :=
  ⟨inj_of L2 C2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel), by decide +kernel⟩

theorem pat1 : Pat (tOf L1) := ⟨33, by decide +kernel, by decide +kernel⟩

theorem nopat2 : ¬ Pat (tOf L2) := by
  unfold Pat
  decide +kernel

end OMA.W256

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361217.main) := fun h =>
  OMA.W256.nopat2 (OMA.W256.pat_of_equiv (h _ _ OMA.W256.bal2 OMA.W256.bal1) OMA.W256.pat1)
