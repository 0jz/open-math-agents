import OMAStatements.S_oeis_a263511
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! We use xor2k's side-17 counterexample from PR #49923.
A degree-85 annihilator suffices. The list of coefficients is in ascending
order, with an implicit leading coefficient 1. -/
namespace A263511
open OMA.S_oeis_a263511 Polynomial

abbrev Vertex := Fin 171
private def A : Matrix Vertex Vertex ℚ := adj 17
/-- Adjacency lists, checked against the triangular coordinates below. -/
private def neighborhood : Array (List Vertex) := #[
  [1, 2],
  [0, 2, 3, 4],
  [0, 1, 4, 5],
  [1, 4, 6, 7],
  [1, 2, 3, 5, 7, 8],
  [2, 4, 8, 9],
  [3, 7, 10, 11],
  [3, 4, 6, 8, 11, 12],
  [4, 5, 7, 9, 12, 13],
  [5, 8, 13, 14],
  [6, 11, 15, 16],
  [6, 7, 10, 12, 16, 17],
  [7, 8, 11, 13, 17, 18],
  [8, 9, 12, 14, 18, 19],
  [9, 13, 19, 20],
  [10, 16, 21, 22],
  [10, 11, 15, 17, 22, 23],
  [11, 12, 16, 18, 23, 24],
  [12, 13, 17, 19, 24, 25],
  [13, 14, 18, 20, 25, 26],
  [14, 19, 26, 27],
  [15, 22, 28, 29],
  [15, 16, 21, 23, 29, 30],
  [16, 17, 22, 24, 30, 31],
  [17, 18, 23, 25, 31, 32],
  [18, 19, 24, 26, 32, 33],
  [19, 20, 25, 27, 33, 34],
  [20, 26, 34, 35],
  [21, 29, 36, 37],
  [21, 22, 28, 30, 37, 38],
  [22, 23, 29, 31, 38, 39],
  [23, 24, 30, 32, 39, 40],
  [24, 25, 31, 33, 40, 41],
  [25, 26, 32, 34, 41, 42],
  [26, 27, 33, 35, 42, 43],
  [27, 34, 43, 44],
  [28, 37, 45, 46],
  [28, 29, 36, 38, 46, 47],
  [29, 30, 37, 39, 47, 48],
  [30, 31, 38, 40, 48, 49],
  [31, 32, 39, 41, 49, 50],
  [32, 33, 40, 42, 50, 51],
  [33, 34, 41, 43, 51, 52],
  [34, 35, 42, 44, 52, 53],
  [35, 43, 53, 54],
  [36, 46, 55, 56],
  [36, 37, 45, 47, 56, 57],
  [37, 38, 46, 48, 57, 58],
  [38, 39, 47, 49, 58, 59],
  [39, 40, 48, 50, 59, 60],
  [40, 41, 49, 51, 60, 61],
  [41, 42, 50, 52, 61, 62],
  [42, 43, 51, 53, 62, 63],
  [43, 44, 52, 54, 63, 64],
  [44, 53, 64, 65],
  [45, 56, 66, 67],
  [45, 46, 55, 57, 67, 68],
  [46, 47, 56, 58, 68, 69],
  [47, 48, 57, 59, 69, 70],
  [48, 49, 58, 60, 70, 71],
  [49, 50, 59, 61, 71, 72],
  [50, 51, 60, 62, 72, 73],
  [51, 52, 61, 63, 73, 74],
  [52, 53, 62, 64, 74, 75],
  [53, 54, 63, 65, 75, 76],
  [54, 64, 76, 77],
  [55, 67, 78, 79],
  [55, 56, 66, 68, 79, 80],
  [56, 57, 67, 69, 80, 81],
  [57, 58, 68, 70, 81, 82],
  [58, 59, 69, 71, 82, 83],
  [59, 60, 70, 72, 83, 84],
  [60, 61, 71, 73, 84, 85],
  [61, 62, 72, 74, 85, 86],
  [62, 63, 73, 75, 86, 87],
  [63, 64, 74, 76, 87, 88],
  [64, 65, 75, 77, 88, 89],
  [65, 76, 89, 90],
  [66, 79, 91, 92],
  [66, 67, 78, 80, 92, 93],
  [67, 68, 79, 81, 93, 94],
  [68, 69, 80, 82, 94, 95],
  [69, 70, 81, 83, 95, 96],
  [70, 71, 82, 84, 96, 97],
  [71, 72, 83, 85, 97, 98],
  [72, 73, 84, 86, 98, 99],
  [73, 74, 85, 87, 99, 100],
  [74, 75, 86, 88, 100, 101],
  [75, 76, 87, 89, 101, 102],
  [76, 77, 88, 90, 102, 103],
  [77, 89, 103, 104],
  [78, 92, 105, 106],
  [78, 79, 91, 93, 106, 107],
  [79, 80, 92, 94, 107, 108],
  [80, 81, 93, 95, 108, 109],
  [81, 82, 94, 96, 109, 110],
  [82, 83, 95, 97, 110, 111],
  [83, 84, 96, 98, 111, 112],
  [84, 85, 97, 99, 112, 113],
  [85, 86, 98, 100, 113, 114],
  [86, 87, 99, 101, 114, 115],
  [87, 88, 100, 102, 115, 116],
  [88, 89, 101, 103, 116, 117],
  [89, 90, 102, 104, 117, 118],
  [90, 103, 118, 119],
  [91, 106, 120, 121],
  [91, 92, 105, 107, 121, 122],
  [92, 93, 106, 108, 122, 123],
  [93, 94, 107, 109, 123, 124],
  [94, 95, 108, 110, 124, 125],
  [95, 96, 109, 111, 125, 126],
  [96, 97, 110, 112, 126, 127],
  [97, 98, 111, 113, 127, 128],
  [98, 99, 112, 114, 128, 129],
  [99, 100, 113, 115, 129, 130],
  [100, 101, 114, 116, 130, 131],
  [101, 102, 115, 117, 131, 132],
  [102, 103, 116, 118, 132, 133],
  [103, 104, 117, 119, 133, 134],
  [104, 118, 134, 135],
  [105, 121, 136, 137],
  [105, 106, 120, 122, 137, 138],
  [106, 107, 121, 123, 138, 139],
  [107, 108, 122, 124, 139, 140],
  [108, 109, 123, 125, 140, 141],
  [109, 110, 124, 126, 141, 142],
  [110, 111, 125, 127, 142, 143],
  [111, 112, 126, 128, 143, 144],
  [112, 113, 127, 129, 144, 145],
  [113, 114, 128, 130, 145, 146],
  [114, 115, 129, 131, 146, 147],
  [115, 116, 130, 132, 147, 148],
  [116, 117, 131, 133, 148, 149],
  [117, 118, 132, 134, 149, 150],
  [118, 119, 133, 135, 150, 151],
  [119, 134, 151, 152],
  [120, 137, 153, 154],
  [120, 121, 136, 138, 154, 155],
  [121, 122, 137, 139, 155, 156],
  [122, 123, 138, 140, 156, 157],
  [123, 124, 139, 141, 157, 158],
  [124, 125, 140, 142, 158, 159],
  [125, 126, 141, 143, 159, 160],
  [126, 127, 142, 144, 160, 161],
  [127, 128, 143, 145, 161, 162],
  [128, 129, 144, 146, 162, 163],
  [129, 130, 145, 147, 163, 164],
  [130, 131, 146, 148, 164, 165],
  [131, 132, 147, 149, 165, 166],
  [132, 133, 148, 150, 166, 167],
  [133, 134, 149, 151, 167, 168],
  [134, 135, 150, 152, 168, 169],
  [135, 151, 169, 170],
  [136, 154],
  [136, 137, 153, 155],
  [137, 138, 154, 156],
  [138, 139, 155, 157],
  [139, 140, 156, 158],
  [140, 141, 157, 159],
  [141, 142, 158, 160],
  [142, 143, 159, 161],
  [143, 144, 160, 162],
  [144, 145, 161, 163],
  [145, 146, 162, 164],
  [146, 147, 163, 165],
  [147, 148, 164, 166],
  [148, 149, 165, 167],
  [149, 150, 166, 168],
  [150, 151, 167, 169],
  [151, 152, 168, 170],
  [152, 169]
]
private def neighbors (i : Vertex) : List Vertex := neighborhood[i.val]!
private def coeffs : List ℤ := [
  73277250781184, 4631891870547968, 55218047495188480, -347680572343590912, -7981220249337637888,
  -21367437428893966336, 248770222483299987712, 1725949456402903569920, 732019683899868045632, -28634565457883126064512,
  -102406787231020270432784, 11115060567891258665248, 888548559228200332101040, 1897339669494427638717488, -1323162408943602256874748,
  -11598684382857366563103816, -13391378281794372418310708, 21995287832385214722214020, 72401247718196020698838367, 29951209288193619215942938,
  -143858254953672584564782430, -221516271132651079868480139, 60692847184644940885745975, 449913102798233592131733756, 297527379321711333221069029,
  -408886332578262690961110557, -707914593544478651034210066, -19983894391329415287749385, 765772807460433848032038239, 510803215632927045791911856,
  -401411192351857751725735254, -664436909602434510066148971, -41329631584926346885944825, 461976912633723748412850204, 249489265736334698491192676,
  -174675287735835817694857847, -219215850232862353687472737, 4785179884256617743475850, 111325963850145193373326728, 38277148675260456929050657,
  -35043925824869419052005567, -26887376935566730116262990, 4914235176874897961512315, 10900676411895985508155045, 1395451909400126846503585,
  -2987438931147622240898977, -1139519494144307519270974, 537814800205694418252395, 405575703424964395196666, -42374824592512607548206,
  -97831986347361140506915, -9334464565631594424872, 17305076581574884350065, 4522594671934137528693, -2239867110871147971388,
  -1040392582746346324633, 192366494761590780953, 168712252023193714150, -5168086925219400267, -21026319344010903183,
  -1543936560684527337, 2076308902510770305, 331114000933716360, -164055269749192495, -40079252948063560,
  10345823504813144, 3553292239826478, -513353644760780, -246920315246637, 19425083259512,
  13796798684603, -525142755005, -625368713130, 8650002265, 22957981485,
  -46741804, -674350858, 399255, 15420822, -121762,
  -260075, 5756, 2895, -119, -16
]

private noncomputable def poly : List ℤ → ℚ[X]
  | [] => 1
  | c :: cs => X * poly cs + C (c : ℚ)

private lemma poly_monic (cs : List ℤ) : (poly cs).Monic ∧ (poly cs).natDegree = cs.length := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    have nz : poly cs ≠ 0 := ih.1.ne_zero
    have deg := natDegree_X_mul nz
    have pos : 0 < (X * poly cs).natDegree := by omega
    have less : (C (c : ℚ)).degree < (X * poly cs).degree := by
      exact degree_C_le.trans_lt ((natDegree_pos_iff_degree_pos).mp pos)
    rw [poly]
    constructor
    · exact (monic_X.mul ih.1).add_of_left less
    · rw [natDegree_add_eq_left_of_degree_lt less, deg, ih.2, List.length_cons]

/-- A word holds one integer per vertex. The offset represents negative values. -/
private def digit (w i : ℕ) : ℤ := ((w >>> (96 * i)) % 2^96 : ℕ) - (2^95 : ℤ)

private def pack : List ℤ → Option ℕ
  | [] => some 0
  | x :: xs => match pack xs with
    | none => none
    | some rest =>
      let v := x + 2^95
      if 0 ≤ v ∧ v < 2^96 then some ((rest <<< 96) + v.toNat) else none

private def rowValues (v : ℕ) (c : ℤ) (t : Vertex) : List ℤ :=
  List.ofFn fun i : Vertex =>
    ((neighbors i).map (fun j => digit v j.val)).sum + if i = t then c else 0

/-- Integer Horner evaluation on the unit vector at vertex t. Packing checks
that every coordinate fits in its 96-bit slot at every step. -/
private def column (t : Vertex) : List ℤ → Option ℕ
  | [] => pack (List.ofFn fun i : Vertex => if i = t then 1 else 0)
  | c :: cs => match column t cs with
    | none => none
    | some v => pack (rowValues v c t)

private def zeroWord := pack (List.replicate 171 0)
private theorem digit_pack {xs : List ℤ} {w : ℕ} (hw : pack xs = some w)
    (i : ℕ) (hi : i < xs.length) : digit w i = xs[i] := by
  induction xs generalizing w i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ht : pack xs with
    | none => rw [pack,ht] at hw; contradiction
    | some tail =>
      by_cases h : 0 ≤ x + 2^95 ∧ x + 2^95 < 2^96
      · rw [pack,ht] at hw
        change (if 0 ≤ x + 2^95 ∧ x + 2^95 < 2^96 then
          some ((tail <<< 96) + (x + 2^95).toNat) else none) = some w at hw
        rw [if_pos h, Option.some.injEq] at hw
        subst w
        have low : (x + 2^95).toNat < 2^96 := by omega
        cases i with
        | zero =>
          simp [digit, Nat.shiftLeft_eq, Nat.add_mod]
          omega
        | succ i =>
          rw [List.getElem_cons_succ, ← ih ht i (by simpa using hi)]
          unfold digit
          congr 2
          simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
          rw [show 96 * (i + 1) = 96*i + 96 by omega, pow_add]
          rw [Nat.mul_comm (2^(96*i)) (2^96), ← Nat.div_div_eq_div_mul,
              Nat.add_comm, Nat.mul_comm tail (2^96),
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt low, zero_add]
      · rw [pack, ht] at hw
        change (if 0 ≤ x + 2^95 ∧ x + 2^95 < 2^96 then
          some ((tail <<< 96) + (x + 2^95).toNat) else none) = some w at hw
        rw [if_neg h] at hw
        contradiction

set_option maxRecDepth 4096 in
private theorem neighbor_facts : ∀ i : Vertex, (neighbors i).Nodup ∧
    ∀ j : Vertex, adjacent i.val j.val = decide (j ∈ neighbors i) := by decide +kernel

private theorem mul_row (M : Matrix Vertex Vertex ℚ) (i t : Vertex) :
    (A * M) i t = ((neighbors i).map (fun j => M j t)).sum := by
  change (∑ j : Vertex, (if adjacent i.val j.val then (1 : ℚ) else 0) * M j t) = _
  rw [← List.sum_toFinset _ (neighbor_facts i).1]
  rw [← Finset.sum_subset (Finset.subset_univ (neighbors i).toFinset)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [List.mem_toFinset] at hj
    simp [(neighbor_facts i).2, hj]
  · intro j _ hj
    rw [List.mem_toFinset] at hj
    simp [(neighbor_facts i).2, hj]

private theorem column_spec (t : Vertex) (cs : List ℤ) {w : ℕ} (hw : column t cs = some w)
    (i : Vertex) : (digit w i.val : ℚ) = (aeval A (poly cs)) i t := by
  induction cs generalizing w i with
  | nil =>
    rw [column] at hw
    have h := digit_pack hw i.val (by rw [List.length_ofFn]; exact i.isLt)
    simp only [List.getElem_ofFn, Fin.eta] at h
    rw [poly, map_one, Matrix.one_apply, h]
    split <;> norm_num
  | cons c cs ih =>
    cases hv : column t cs with
    | none => rw [column, hv] at hw; contradiction
    | some v =>
      rw [column, hv] at hw
      have h := digit_pack (xs := rowValues v c t) hw i.val
        (by rw [rowValues, List.length_ofFn]; exact i.isLt)
      simp only [rowValues, List.getElem_ofFn, Fin.eta] at h
      rw [poly, map_add, map_mul, aeval_X, aeval_C, Matrix.add_apply, mul_row, h]
      push_cast
      simp only [List.map_map, Function.comp_def, ih hv, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
      by_cases eq : i = t <;> simp [eq]

private theorem symmetric : ∀ i j : Vertex, adjacent i.val j.val = adjacent j.val i.val := by
  intro i j
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  omega
private theorem force_order : ∀ t : Fin 153, ∃ u : Vertex, t.val < u.val ∧
    (⟨t.val, by omega⟩ : Vertex) ∈ neighbors u ∧
    ∀ j ∈ neighbors u, j.val = t.val ∨ t.val < j.val := by
  let pivot (t : Fin 153) : Vertex := Fin.ofNat 171 (t.val + row t.val + 2)
  have links : ∀ t : Fin 153, t.val < (pivot t).val ∧
      (⟨t.val, by omega⟩ : Vertex) ∈ neighbors (pivot t) ∧
      ∀ j ∈ neighbors (pivot t), j.val = t.val ∨ t.val < j.val := by decide +kernel
  exact fun t => ⟨pivot t, links t⟩
private theorem onCount_nine : onCount 9 = 87 := by decide +kernel
private theorem symmetry : A.transpose = A := by
  ext i j
  change (if adjacent j.val i.val then (1 : ℚ) else 0) = if adjacent i.val j.val then 1 else 0
  rw [symmetric]

private theorem right_row (M : Matrix Vertex Vertex ℚ) (i t : Vertex) :
    (M * A) i t = ((neighbors t).map (fun j => M i j)).sum := by
  have h := mul_row M.transpose t i
  rw [← symmetry, ← Matrix.transpose_mul] at h
  exact h

/-- For a vertex just inside the boundary, the adjacent row below contains
a vertex whose other neighbors all have larger indices. Descending induction
therefore propagates zero columns all the way to the top of the triangle. -/
private theorem boundary_generates (M : Matrix Vertex Vertex ℚ) (hc : A * M = M * A)
    (hb : ∀ t : Vertex, 153 ≤ t.val → ∀ i, M i t = 0) : M = 0 := by
  have all_cols (m : ℕ) : ∀ t : Vertex, 171 - t.val = m → ∀ i, M i t = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro t ht
      by_cases atEdge : 153 ≤ t.val
      · exact hb t atEdge
      · obtain ⟨u, hu, hmem, hrest⟩ := force_order ⟨t.val, by omega⟩
        have after (v : Vertex) (hv : t.val < v.val) : ∀ i, M i v = 0 :=
          ih (171 - v.val) (by omega) v rfl
        intro i
        have hz : (A * M) i u = 0 := by
          rw [Matrix.mul_apply]
          simp [after u hu]
        rw [hc, right_row, ← List.sum_toFinset _ (neighbor_facts u).1] at hz
        rw [Finset.sum_eq_single t] at hz
        · exact hz
        · intro v hv hne
          have alt := hrest v (List.mem_toFinset.mp hv)
          exact after v (by rcases alt with h|h; exact False.elim (hne (Fin.ext h)); exact h) i
        · intro contra
          exact False.elim (contra (List.mem_toFinset.mpr hmem))
  ext i t
  exact all_cols _ t rfl i

private def zeroPacked : ℕ := zeroWord.getD 0
private theorem zero_ok : pack (List.replicate 171 0) = some zeroPacked := by decide +kernel
set_option maxRecDepth 8192 in
private def edge153 : PLift (column 153 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge154 : PLift (column 154 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge155 : PLift (column 155 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge156 : PLift (column 156 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge157 : PLift (column 157 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge158 : PLift (column 158 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge159 : PLift (column 159 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge160 : PLift (column 160 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge161 : PLift (column 161 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge162 : PLift (column 162 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge163 : PLift (column 163 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge164 : PLift (column 164 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge165 : PLift (column 165 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge166 : PLift (column 166 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge167 : PLift (column 167 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge168 : PLift (column 168 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge169 : PLift (column 169 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge170 : PLift (column 170 coeffs = some zeroPacked) := ⟨by decide +kernel⟩

private theorem certificate (t : Vertex) (ht : 153 ≤ t.val) : column t coeffs = some zeroPacked := by
  have choices : t.val = 153 ∨ t.val = 154 ∨ t.val = 155 ∨ t.val = 156 ∨ t.val = 157 ∨ t.val = 158 ∨ t.val = 159 ∨ t.val = 160 ∨ t.val = 161 ∨ t.val = 162 ∨ t.val = 163 ∨ t.val = 164 ∨ t.val = 165 ∨ t.val = 166 ∨ t.val = 167 ∨ t.val = 168 ∨ t.val = 169 ∨ t.val = 170 := by omega
  rcases choices with val | val | val | val | val | val | val | val | val | val | val | val | val | val | val | val | val | val
  · rw [show t = 153 from Fin.ext val]; exact edge153.down
  · rw [show t = 154 from Fin.ext val]; exact edge154.down
  · rw [show t = 155 from Fin.ext val]; exact edge155.down
  · rw [show t = 156 from Fin.ext val]; exact edge156.down
  · rw [show t = 157 from Fin.ext val]; exact edge157.down
  · rw [show t = 158 from Fin.ext val]; exact edge158.down
  · rw [show t = 159 from Fin.ext val]; exact edge159.down
  · rw [show t = 160 from Fin.ext val]; exact edge160.down
  · rw [show t = 161 from Fin.ext val]; exact edge161.down
  · rw [show t = 162 from Fin.ext val]; exact edge162.down
  · rw [show t = 163 from Fin.ext val]; exact edge163.down
  · rw [show t = 164 from Fin.ext val]; exact edge164.down
  · rw [show t = 165 from Fin.ext val]; exact edge165.down
  · rw [show t = 166 from Fin.ext val]; exact edge166.down
  · rw [show t = 167 from Fin.ext val]; exact edge167.down
  · rw [show t = 168 from Fin.ext val]; exact edge168.down
  · rw [show t = 169 from Fin.ext val]; exact edge169.down
  · rw [show t = 170 from Fin.ext val]; exact edge170.down

private theorem bound : spectralCount 17 ≤ 85 := by
  let M := aeval A (poly coeffs)
  have comm : A * M = M * A := by
    change A * aeval A (poly coeffs) = aeval A (poly coeffs) * A
    simpa only [map_mul, aeval_X] using congrArg (aeval A) (X_mul (p := poly coeffs))
  have ann : M = 0 := by
    apply boundary_generates M comm
    intro t ht i
    have h := column_spec t coeffs (certificate t ht) i
    have z := digit_pack zero_ok i.val (by simpa only [List.length_replicate] using i.isLt)
    rw [List.getElem_replicate] at z
    rw [z, Int.cast_zero] at h
    exact h.symm
  have hdvd := minpoly.dvd ℚ A (show aeval A (poly coeffs) = 0 from ann)
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd (poly_monic coeffs).1.ne_zero
  rw [(poly_monic coeffs).2] at hdeg
  exact hdeg

end A263511

open OMA.S_oeis_a263511 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263511.main) := by
  intro h
  have bad : spectralCount 17 = onCount 9 := h 9 (by decide)
  rw [A263511.onCount_nine] at bad
  have := A263511.bound
  omega
