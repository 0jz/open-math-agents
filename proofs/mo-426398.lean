import OMAStatements.S_mo_426398
import Mathlib.Tactic.Eval

open Matrix OMA.S_mo_426398

namespace OMA

def idx (i j : Nat) := i*7-i*(i+1)/2+j

def word (x : Nat) : List Int := (List.range 7).flatMap fun i =>
  (List.range (7-i)).map fun k => if x.testBit (idx i (i+k)) then - (Int.ofNat (k+1)) else k+1

def gs : List (Nat × Nat) := (List.range 6).flatMap fun i => (List.range (6-i)).map fun d => (i,i+d)

def destG (x i j : Nat) : Nat :=
  x ^^^ ((2^(idx i j) + 2^(idx (i+1) (j+1)) + 2^(idx i (j+1))) + (if i < j then 2^(idx (i+1) j) else 0))

def dist (a b : Int) : Nat := (Int.ofNat a.natAbs - Int.ofNat b.natAbs).natAbs

def ins (a : Int) (w : List Int) : List Int := Id.run do
  let mut best := 0
  let mut found := false
  for (b,i) in w.zipIdx do
    if dist a b ≤ 1 then
      best := i + 1
      found := false
    else if !found && a.natAbs < b.natAbs then
      best := i
      found := true
    else if !found then
      best := i + 1
  return (w.take best) ++ a :: w.drop best

def canon (w : List Int) := w.foldl (fun v a => ins a v) []
def sgn (x : Int) : Int := if x < 0 then -1 else 1

def node (t : Int) : Nat × Int := (t.natAbs, sgn t)
def cmds : List (Nat × List Int) :=
  [(6,[1,-1]), (7,[-1,-1,-1,1]), (8,[-1,1,-1,-1,1,1]), (9,[-1,1,1,-1,1,1,1,1]),
   (4,[-1,-1,-1,1,-1,-1,1,1,-1,-1]), (5,[-1,-1,-1,1,1,-1,-1,1,1,1,-1,-1]),
   (11,[-1,-1]), (7,[-1,1,-1,-1]), (15,[-1,-1]), (12,[-1,1,-1,-1]),
   (13,[-1,-1,-1,1,1,-1]), (9,[-1,-1,-1,-1,-1,1,-1,-1]),
   (4,[-1,-1,-1,1,1,-1,-1,1,-1,-1]), (18,[-1,-1])]

def frames : List (List (Nat × Int)) := Id.run do
  let mut x := 2107415
  let mut r := [(word x).map node]
  for (g, ds) in cmds do
    let (i,j) := gs[g]!
    let k := j-i+1
    let w := word x
    let head := w.take (idx i i)
    let u := (w.drop (idx i i)).take (k+1)
    let v := (w.drop (idx (i+1) (i+1))).take k
    let tail := (w.drop (idx i i + k+1)).take (7-i-k-1) ++ w.drop (idx (i+1) (i+1)+k)
    let mut localW := canon (u++v)
    for (d,l) in ds.zipIdx do
      let pos := 2 * min l (ds.length-1-l)
      let a := localW[pos]!
      let rest := localW.drop (pos+1)
      let bef := rest.takeWhile (fun t => t.natAbs != a.natAbs)
      let (b,m) := ((bef.zipIdx).find? (fun (b,_) => dist a b == 1)).getD (1,0)
      let c := rest[bef.length]!
      let p := head ++ localW.take pos ++ bef.take m
      let q := bef.drop (m+1) ++ rest.drop (bef.length+1) ++ tail
      let (a',b',c') := if sgn a == sgn c then (sgn a, 2*sgn b, sgn c)
          else if sgn a == d then (2*sgn a, sgn b, sgn c) else (sgn a, sgn b, 2*sgn c)
      r := (p.map node ++ [(a.natAbs,a'),(b.natAbs,b'),(c.natAbs,c')] ++ q.map node) :: r
      localW := canon (localW.take pos ++ bef.take m ++ (sgn b * sgn c * d * b.natAbs)::(d * a.natAbs)::(sgn b * sgn a * d * b.natAbs)::(bef.drop (m+1) ++ rest.drop (bef.length+1)))
      r := ((head ++ localW ++ tail).map node) :: r
    x := destG x i j
  return r.reverse

def build (w : List (Nat × Int)) : Array Int :=
  w.foldl (fun A (j,c) => Array.ofFn (fun m : Fin 64 =>
    A[m.val]! + if m.val % 8 == j then A[m.val-j+(j-1)]! * c else 0))
  (Array.ofFn (fun m : Fin 64 => if m.val/8 == m.val%8 then 1 else 0))

def pack (a : Array Int) : Nat := a.toList.foldr (fun v b => (v+256).toNat + 512*b) 0

def atN (a : Nat) (i j : Fin 8) : ℤ := ((a / 512^(8*i.val+j.val)) % 512 : ℕ) - (256 : ℤ)

set_option maxRecDepth 4000 in
def mats : List Nat := eval% (frames.map (pack ∘ build))

lemma affine_det {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.det ≠ 0) (u v : Fin k → ℝ)
    (h : ∀ i j, B i j = A i j + u i * v j) (t : ℝ) :
    (Matrix.of fun i j => A i j + t * (B i j - A i j)).det = (1-t)*A.det+t*B.det := by
  classical
  let U : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun i _ => u i
  let V : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ j => v j
  have hu : (U * V) = Matrix.of (fun i j => u i * v j) := by
    ext i j
    simp [Matrix.mul_apply, U, V]
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  have he (s : ℝ) : (Matrix.of fun i j => A i j + s * (u i * v j)).det =
      A.det * (1 + s * (V * (⅟ A * U)) 0 0) := by
    have hh : (Matrix.of fun i j => A i j + s * (u i * v j)) = A * (1 + (⅟ A * U) * (s • V)) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul, Matrix.mul_smul, hu]
      rfl
    rw [hh, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.smul_mul, Matrix.det_fin_one]
    simp
  have hb : B.det = A.det * (1 + 1 * (V * (⅟ A * U)) 0 0) := by
    rw [← he 1]
    congr 1
    ext i j
    simp [h]
  have ht : (Matrix.of fun i j => A i j + t * (B i j - A i j)) = (Matrix.of fun i j => A i j + t * (u i * v j)) := by
    ext i j
    simp [h]
  rw [ht, he, hb]
  ring

lemma segment_join {A B : Matrix (Fin 8) (Fin 8) ℝ}
    (ha : A ∈ oppositeCellIntersection 8) (hb : B ∈ oppositeCellIntersection 8)
    (hv : ∀ k (hk : k < 8), 1 ≤ k → 0 < (upperRight hk.le A).det * (upperRight hk.le B).det)
    (u v : Fin 8 → ℝ) (h : ∀ i j, B i j = A i j + u i * v j) :
    B ∈ connectedComponentIn (oppositeCellIntersection 8) A := by
  let f (t : ℝ) : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => A i j + t * (B i j - A i j)
  have h0 : f 0 = A := by ext i j; simp [f]
  have h1 : f 1 = B := by ext i j; simp [f]
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun t : ℝ => A i j + t * (B i j - A i j))
    fun_prop
  apply (isPreconnected_Icc.image f hc.continuousOn).subset_connectedComponentIn
    (show A ∈ f '' Set.Icc 0 1 from ⟨0, by simp, h0⟩) ?_ (show B ∈ f '' Set.Icc 0 1 from ⟨1, by simp, h1⟩)
  rintro _ ⟨t, ht, rfl⟩
  rcases ht with ⟨ht0, ht1⟩
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    change i > j at hij
    simp [f, ha0 hij, hb0 hij]
  · intro i
    simp [f, ha1, hb1]
  · intro k hk hk8
    let row : Fin k → Fin 8 := Fin.castLE hk8.le
    let col (j : Fin k) : Fin 8 := Fin.cast (Nat.sub_add_cancel hk8.le) (Fin.natAdd (8-k) j)
    have hd := affine_det (upperRight hk8.le A) (upperRight hk8.le B) (ha2 k hk hk8)
      (u ∘ row) (v ∘ col) (fun i j => h (row i) (col j)) t
    change (upperRight hk8.le (f t)).det = _ at hd
    rw [hd]
    rcases (mul_pos_iff.mp (hv k hk8 hk)) with hh | hh
    · by_cases he : t = 1
      · simpa [he] using hh.2.ne'
      · exact (add_pos_of_pos_of_nonneg (mul_pos (by linarith [lt_of_le_of_ne ht1 he]) hh.1) (mul_nonneg ht0 hh.2.le)).ne'
    · by_cases he : t = 1
      · simpa [he] using hh.2.ne
      · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith [lt_of_le_of_ne ht1 he]) hh.1) (mul_nonpos_of_nonneg_of_nonpos ht0 hh.2.le)).ne

def fastDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n+1, A => ∑ j : Fin (n+1), if A 0 j = 0 then 0 else
      (-1)^j.val * A 0 j * fastDet n (A.submatrix Fin.succ j.succAbove)

lemma fastDet_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : fastDet n A = A.det := by
  induction n with
  | zero => simp [fastDet]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero, fastDet]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    split <;> simp_all

abbrev im (a : Nat) : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of (atN a)

def ur (a : Nat) (k : ℕ) (hk : k ≤ 8) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of (fun i j => im a (Fin.castLE hk i) (Fin.cast (Nat.sub_add_cancel hk) (Fin.natAdd (8-k) j)))

noncomputable def realM (a : Nat) : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of (fun i j => (im a i j : ℝ))

lemma det_real (a : Nat) (k : ℕ) (hk : k ≤ 8) : (upperRight hk (realM a)).det = (fastDet k (ur a k hk) : ℝ) := by
  rw [fastDet_eq]
  exact (RingHom.map_det (Int.castRingHom ℝ) _).symm

def good (a : Nat) : Prop :=
  (∀ i j : Fin 8, j < i → im a i j = 0) ∧ (∀ i : Fin 8, im a i i = 1) ∧
  (∀ k : Fin 8, 1 ≤ (k : ℕ) → fastDet k (ur a k k.isLt.le) ≠ 0)

instance (a : Nat) : Decidable (good a) := by
  unfold good
  letI (i : Fin 8) : Decidable (∀ j : Fin 8, j < i → im a i j = 0) := Nat.decidableForallFin _
  infer_instance

lemma good_real {a : Nat} (ha : good a) : realM a ∈ oppositeCellIntersection 8 := by
  rcases ha with ⟨h0,h1,h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    change Int.cast (R := ℝ) (im a i j) = 0
    rw [h0 i j h, Int.cast_zero]
  · intro i
    change Int.cast (R := ℝ) (im a i i) = 1
    rw [h1, Int.cast_one]
  · intro k hk hk8
    rw [det_real]
    exact_mod_cast h2 ⟨k,hk8⟩ hk

def diff (a b : Nat) (i j : Fin 8) := im b i j - im a i j

def pivot (a b : Nat) : Fin 8 × Fin 8 :=
  (((List.finRange 8).flatMap fun i => (List.finRange 8).map fun j => (i,j)).find?
    (fun (i,j) => diff a b i j != 0)).getD (0,0)

def den (a b : Nat) : Int :=
  if diff a b (pivot a b).1 (pivot a b).2 = 0 then 1 else diff a b (pivot a b).1 (pivot a b).2

def edge (a b : Nat) : Prop :=
  (∀ i j : Fin 8, diff a b i j * den a b = diff a b i (pivot a b).2 * diff a b (pivot a b).1 j) ∧
  (∀ k : Fin 8, 1 ≤ (k : ℕ) → 0 < fastDet k (ur a k k.isLt.le) * fastDet k (ur b k k.isLt.le))

instance (a b : Nat) : Decidable (edge a b) := by
  unfold edge
  letI (i : Fin 8) : Decidable (∀ j : Fin 8, diff a b i j * den a b = diff a b i (pivot a b).2 * diff a b (pivot a b).1 j) := Nat.decidableForallFin _
  infer_instance

lemma lin_cast (a b c d e : ℝ) (he : e ≠ 0) (h : (b-a)*e = c*d) : b = a + c * (d/e) := by
  have hh : b - a = c*d/e := (eq_div_iff he).2 h
  rw [← mul_div_assoc, ← hh]
  ring

lemma edge_real {a b : Nat} (ha : good a) (hb : good b) (he : edge a b) :
    realM b ∈ connectedComponentIn (oppositeCellIntersection 8) (realM a) := by
  rcases he with ⟨hr, hd⟩
  have hd' (k : ℕ) (hk : k < 8) (h : 1 ≤ k) : 0 < (upperRight hk.le (realM a)).det * (upperRight hk.le (realM b)).det := by
    rw [det_real, det_real]
    exact_mod_cast hd ⟨k,hk⟩ h
  have hden : den a b ≠ 0 := by
    unfold den
    split <;> simp_all
  refine segment_join (good_real ha) (good_real hb) hd' (fun i => (diff a b i (pivot a b).2 : ℝ))
    (fun j => (diff a b (pivot a b).1 j : ℝ) / den a b) ?_
  intro i j
  apply lin_cast
  · exact_mod_cast hden
  · change ((im b i j : ℝ) - (im a i j : ℝ)) * _ = _
    have hh : (diff a b i j : ℝ) * den a b = (diff a b i (pivot a b).2 : ℝ) * (diff a b (pivot a b).1 j : ℝ) := by exact_mod_cast hr i j
    simpa [diff] using hh

def walk (a : Nat) : List Nat → Prop
  | [] => True
  | b::bs => good b ∧ edge a b ∧ walk b bs

instance (a : Nat) (bs : List Nat) : Decidable (walk a bs) := by
  induction bs generalizing a with
  | nil => exact isTrue trivial
  | cons b bs ih =>
    letI := ih b
    exact inferInstanceAs (Decidable (good b ∧ edge a b ∧ walk b bs))

lemma walk_real (a : Nat) (bs : List Nat) (ha : good a) (hw : walk a bs) :
    realM ((a::bs).getLast!) ∈ connectedComponentIn (oppositeCellIntersection 8) (realM a) := by
  induction bs generalizing a with
  | nil => simpa using mem_connectedComponentIn (good_real ha)
  | cons b bs ih =>
    rcases hw with ⟨hb, he, hrest⟩
    rw [connectedComponentIn_eq (edge_real ha hb he)]
    simpa using (ih b hb hrest)

def isInv (a b : Nat) : Prop :=
  ∀ i j : Fin 8, (im a * im b) i j = (1 : Matrix (Fin 8) (Fin 8) ℤ) i j

instance (a b : Nat) : Decidable (isInv a b) := by
  unfold isInv
  letI (i : Fin 8) : Decidable (∀ j : Fin 8, (im a * im b) i j = (1 : Matrix (Fin 8) (Fin 8) ℤ) i j) := Nat.decidableForallFin _
  infer_instance

lemma inv_real {a b : Nat} (h : isInv a b) : (realM a)⁻¹ = realM b := by
  apply Matrix.inv_eq_right_inv
  ext i j
  simp only [Matrix.mul_apply, realM, Matrix.of_apply, ← Int.cast_mul, ← Int.cast_sum]
  change ((↑((im a * im b) i j) : ℝ)) = _
  rw [h]
  simp [Matrix.one_apply]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma certificate : good mats.head! ∧ walk mats.head! mats.tail ∧ isInv mats.head! (mats.head! :: mats.tail).getLast! := by
  decide +kernel

end OMA

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426398.main) := by
  intro h
  obtain ⟨ha, hw, hi⟩ := certificate
  apply h 8 (by decide) (realM mats.head!) (good_real ha)
  rw [inv_real hi]
  exact walk_real _ _ ha hw