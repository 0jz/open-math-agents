import OMAStatements.S_oeis_a007949

namespace RulerWitness
open OMA.S_oeis_a007949

def bits (w : Word) (ls : List ℕ) : List Bool := ls.flatMap (chunk w)
def payload (w : Word) (e : ℕ) : List Bool := bits w (group e)
def common : List ℕ := (group 8).take 49
def preOne : List ℕ := common ++ [42,39,42,39,35,7,32]
def sufOne : List ℕ := [35,7,32,7,35,7,28]
def headBits (w : Word) : List Bool := bits w preOne ++ (chunk w 7).take 4
def tailBits (w : Word) : List Bool := (chunk w 7).drop 4 ++ bits w sufOne

theorem bits_append (w : Word) (a b : List ℕ) : bits w (a ++ b) = bits w a ++ bits w b := List.flatMap_append

theorem bits_single (w : Word) (a : ℕ) : bits w [a] = chunk w a := by simp [bits]

theorem splice (x p z : List Bool) (k : ℕ) :
    (p ++ x.take k) ++ (x.drop k ++ z) = p ++ (x ++ z) := by
  rw [List.append_assoc, ← List.append_assoc (x.take k), List.take_append_drop]

theorem payload1 (w : Word) : payload w 1 = headBits w ++ tailBits w := by
  have h : group 1 = preOne ++ [7] ++ sufOne := rfl
  rw [payload,h,bits_append,bits_append,bits_single,List.append_assoc,headBits,tailBits,splice]

theorem payload2 (w : Word) : payload w 2 = headBits w ++ ((chunk w 7).drop 4 ++ bits w [35,7,32,7,28]) := by
  have h : group 2 = preOne ++ [7] ++ [35,7,32,7,28] := rfl
  rw [payload,h,bits_append,bits_append,bits_single,List.append_assoc,headBits,splice]

theorem overlap (w : Word) (h : HasPrefix w (prediction w 0)) :
    (chunk w 39).drop 36 = (chunk w 7).drop 4 := by
  have hl : (prediction w 0).length = 43 := rfl
  have h36 := h 36 (by rw [hl]; decide)
  have h37 := h 37 (by rw [hl]; decide)
  have h4 := h 4 (by rw [hl]; decide)
  have h5 := h 5 (by rw [hl]; decide)
  have h6 := h 6 (by rw [hl]; decide)
  have h7 := h 7 (by rw [hl]; decide)
  change w 36 = w 6 at h36
  change w 37 = w 7 at h37
  change w 4 = w 1 at h4
  change w 5 = true at h5
  change w 6 = w 0 at h6
  change w 7 = true at h7
  have h0 := h 0 (by rw [hl]; decide)
  have h1 := h 1 (by rw [hl]; decide)
  change w 0 = false at h0
  change w 1 = false at h1
  change [w 36, w 37, true] = [w 4, w 5, true]
  rw [h36,h37,h4,h5,h6,h7,h0,h1]

theorem payload3 (w : Word) (hw : HasPrefix w (prediction w 0)) : payload w 3 =
    (bits w (common ++ [42,39,42]) ++ (chunk w 39).take 36) ++ tailBits w := by
  have h : group 3 = (common ++ [42,39,42]) ++ [39] ++ sufOne := rfl
  rw [payload,h,bits_append,bits_append,bits_single,List.append_assoc,tailBits,← overlap w hw,splice]

theorem prediction_succ (w : Word) (n : ℕ) :
    prediction w (n+1) = prediction w n ++ payload w (padicValNat 3 (n+1)) := by
  simp only [prediction, lengths, payload, bits, List.flatMap_append, List.append_assoc]

theorem prefix_left (w : Word) (a b : List Bool) (h : HasPrefix w (a ++ b)) :
    HasPrefix w a := by
  intro i hi
  have hi' : i < (a ++ b).length := by simp only [List.length_append]; omega
  exact (h i hi').trans (List.getElem_append_left hi)

def unitBits (w : Word) : List Bool := tailBits w ++ payload w 0 ++ payload w 0 ++ headBits w

theorem group_cube (w : Word) (hw : HasPrefix w (prediction w 0)) (hf : CubeFree w)
    (pre : List Bool) (hp : HasPrefix w
      (pre ++ payload w 3 ++ payload w 0 ++ payload w 0 ++ payload w 1 ++ payload w 0 ++
        payload w 0 ++ payload w 1 ++ payload w 0 ++ payload w 0 ++ payload w 2)) : False := by
  let a := pre ++ (bits w (common ++ [42,39,42]) ++ (chunk w 39).take 36)
  let b := (chunk w 7).drop 4 ++ bits w [35,7,32,7,28]
  have h : HasPrefix w (a ++ unitBits w ++ unitBits w ++ unitBits w ++ b) := by
    simpa only [payload3 w hw, payload1, payload2, a, b, unitBits, List.append_assoc] using hp
  have ht : ((chunk w 7).drop 4).length = 3 := rfl
  have hu : unitBits w ≠ [] := by
    intro he
    have hlen := congrArg List.length he
    simp only [unitBits, tailBits, List.length_append, List.length_nil, ht] at hlen
    omega
  exact hf a (unitBits w) hu (prefix_left w _ b h)

theorem val_eq (n k : ℕ) (hn : n ≠ 0) (hd : 3^k ∣ n) (hu : ¬ 3^(k+1) ∣ n) :
    padicValNat 3 n = k := by
  have aux (j : ℕ) : 3^j ∣ n ↔ j ≤ padicValNat 3 n :=
    Nat.pow_dvd_iff_le_padicValNat (by decide) hn
  have h1 := (aux k).1 hd
  have h2 : ¬ k+1 ≤ padicValNat 3 n := fun h => hu ((aux (k+1)).2 h)
  omega

end RulerWitness

open OMA.S_oeis_a007949 RulerWitness

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a007949.main) := by
  rintro ⟨w, hf, _, hw⟩
  have hp := hw 36 (by decide)
  rw [prediction_succ w 35, prediction_succ w 34, prediction_succ w 33,
    prediction_succ w 32, prediction_succ w 31, prediction_succ w 30,
    prediction_succ w 29, prediction_succ w 28, prediction_succ w 27,
    prediction_succ w 26] at hp
  simp only [val_eq 36 2 (by decide) (by decide) (by decide),
    val_eq 35 0 (by decide) (by decide) (by decide),
    val_eq 34 0 (by decide) (by decide) (by decide),
    val_eq 33 1 (by decide) (by decide) (by decide),
    val_eq 32 0 (by decide) (by decide) (by decide),
    val_eq 31 0 (by decide) (by decide) (by decide),
    val_eq 30 1 (by decide) (by decide) (by decide),
    val_eq 29 0 (by decide) (by decide) (by decide),
    val_eq 28 0 (by decide) (by decide) (by decide),
    val_eq 27 3 (by decide) (by decide) (by decide)] at hp
  exact group_cube w (hw 0 (by decide)) hf (prediction w 26) hp
