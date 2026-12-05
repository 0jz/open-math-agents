import OMAStatements.S_mo_307130
open OMA.S_mo_307130 Set MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace Ict
abbrev Pt (R : Type) := Fin 2 → R
abbrev Tr (R : Type) := Fin 3 → Pt R
def base {R : Type} [Ring R] : Fin 4 → Tr R := ![![![9,-9], ![4,-1], ![-6,3]], ![![4,-1], ![54,-81], ![24,-9]], ![![-6,3], ![24,-9], ![-36,27]], ![![9,-9], ![-36,27], ![54,-81]]]
def k : ℕ := 10000
def cx {R : Type} [Ring R] (u v : Pt R) : R := u 0 * v 1 - u 1 * v 0
def dt {R : Type} [Ring R] (u v : Pt R) : R := u 0 * v 0 + u 1 * v 1
def ar {R : Type} [Ring R] (p : Tr R) : R := cx (p 1 - p 0) (p 2 - p 0)
def ar0 (j : Fin 4) : ℤ := ar (base j)
def sc (a b : ℝ) (p : Tr ℝ) : Tr ℝ := fun i c => p i c * (if c = 0 then a else b)
def rp (n : ℕ) (j : Fin 4) : Tr ℝ := sc (6^n) (k*9^n) (base j)
abbrev liftP (p : Pt ℝ) : Plane := WithLp.toLp 2 p
@[local simp] theorem vecFin2 {α : Type} (a : α) (f : Fin 2 → α) : Matrix.vecCons a f (2 : Fin 3) = f 1 := rfl
@[local simp] theorem vecFin42 {α : Type} (a : α) (f : Fin 3 → α) : Matrix.vecCons a f (2 : Fin 4) = f 1 := rfl
@[local simp] theorem vecFin43 {α : Type} (a : α) (f : Fin 3 → α) : Matrix.vecCons a f (3 : Fin 4) = f 2 := rfl

def jdx (n : ℕ) : Fin 4 := ⟨if n = 0 then 0 else (n-1)%3+1, by split <;> omega⟩
def ndx (n : ℕ) : ℕ := (n-1)/3
def co (n : ℕ) (i : Fin 3) (c : Fin 2) : ℤ := base (jdx n) i c * ((if c = 0 then 6^(ndx n) else k*9^(ndx n) : ℕ) : ℤ)

theorem base_cast (j : Fin 4) (i : Fin 3) (c : Fin 2) : (base j i c : ℝ) = ((base j i c : ℤ) : ℝ) := by
  fin_cases j <;> fin_cases i <;> fin_cases c <;> norm_num [base]

theorem coord_rp (n : ℕ) (i : Fin 3) (c : Fin 2) : rp (ndx n) (jdx n) i c = (co n i c : ℝ) := by
  unfold rp sc co
  rw [base_cast]
  push_cast
  split <;> simp_all

theorem j0 (n : ℕ) : jdx n = 0 → ndx n = 0 := by
  intro h
  have hh := congrArg Fin.val h
  change (if n = 0 then 0 else (n-1)%3+1) = 0 at hh
  split at hh <;> simp_all [ndx]

theorem ind_inj (m n : ℕ) (h : ndx m = ndx n) (hh : jdx m = jdx n) : m = n := by
  have J := congrArg Fin.val hh
  change (if m = 0 then 0 else (m-1)%3+1) = (if n = 0 then 0 else (n-1)%3+1) at J
  unfold ndx at h
  split at J <;> split at J <;> omega

theorem ind_surj (n : ℕ) (j : Fin 4) (hj : j = 0 → n = 0) : ∃ a, ndx a = n ∧ jdx a = j := by
  by_cases h : j = 0
  · subst j; have e := hj rfl; subst n
    exact ⟨0,rfl,rfl⟩
  · have H : j.val ≠ 0 := fun e => h (Fin.ext e)
    refine ⟨3*n+j.val, ?_, Fin.ext ?_⟩
    · unfold ndx
      omega
    · simp only [jdx]
      split <;> omega

theorem primPow : Primrec₂ (fun a b : ℕ => a^b) := by
  change Primrec (fun z : ℕ × ℕ => z.1 ^ z.2)
  have h := Primrec.nat_iff.mpr Nat.Primrec.pow
  exact (h.comp (Primrec.encode : Primrec (Encodable.encode : ℕ × ℕ → ℕ))).of_eq (by rintro ⟨a,b⟩; simp [Nat.unpaired])

theorem primJ : Primrec jdx := by
  apply Primrec.fin_val_iff.mp
  change Primrec fun n : ℕ => if n = 0 then 0 else (n-1)%3+1
  exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)) (Primrec.const 3)) (Primrec.const 1))

theorem primN : Primrec ndx := Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)) (Primrec.const 3)

def natCo (p : ℕ × Fin 3 × Fin 2) : ℕ :=
  let z : ℤ := base (jdx p.1) p.2.1 p.2.2
  let a := z.natAbs * (if p.2.2 = 0 then 6^(ndx p.1) else k*9^(ndx p.1))
  if z < 0 then 2*a-1 else 2*a

theorem primCo : Primrec natCo := by
  let pJ := primJ.comp (Primrec.fst : Primrec (fun p : ℕ × Fin 3 × Fin 2 => p.1))
  let pI := (Primrec.fst : Primrec (fun p : Fin 3 × Fin 2 => p.1)).comp (Primrec.snd : Primrec (fun p : ℕ × Fin 3 × Fin 2 => p.2))
  let pC := (Primrec.snd : Primrec (fun p : Fin 3 × Fin 2 => p.2)).comp (Primrec.snd : Primrec (fun p : ℕ × Fin 3 × Fin 2 => p.2))
  let pN := primN.comp (Primrec.fst : Primrec (fun p : ℕ × Fin 3 × Fin 2 => p.1))
  let pF := pJ.pair (pI.pair pC)
  have ha := Primrec.nat_mul.comp ((Primrec.dom_finite (fun q : Fin 4 × Fin 3 × Fin 2 => (base q.1 q.2.1 q.2.2 : ℤ).natAbs)).comp pF)
    (Primrec.ite (Primrec.eq.comp pC (Primrec.const 0)) (primPow.comp (Primrec.const 6) pN) (Primrec.nat_mul.comp (Primrec.const k) (primPow.comp (Primrec.const 9) pN)))
  have hb := Primrec.nat_mul.comp (Primrec.const 2) ha
  have hc : Primrec fun p : ℕ × Fin 3 × Fin 2 => decide ((base (jdx p.1) p.2.1 p.2.2 : ℤ) < 0) := (Primrec.dom_finite (fun q : Fin 4 × Fin 3 × Fin 2 => decide ((base q.1 q.2.1 q.2.2 : ℤ) < 0))).comp pF
  exact Primrec.ite (primrecPred_iff_primrec_decide.mpr hc) (Primrec.nat_sub.comp hb (Primrec.const 1)) hb

theorem encodeZ (z : ℤ) : Encodable.encode z = if z < 0 then 2*z.natAbs-1 else 2*z.natAbs := by
  cases z with
  | ofNat n => change 2*n = _; simp
  | negSucc n => change 2*n+1 = _; rw [if_pos (by omega)]; change 2*n+1 = 2*(n+1)-1; omega

theorem cod (n : ℕ) (i : Fin 3) (c : Fin 2) : natCo (n,i,c) = Encodable.encode (co n i c) := by
  rw [encodeZ]
  unfold natCo co
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  have hp : 0 < (if c = 0 then 6^(ndx n) else k*9^(ndx n) : ℕ) := by split <;> first | positivity | (unfold k; positivity)
  have hh : 0 < ((if c = 0 then 6^(ndx n) else k*9^(ndx n) : ℕ) : ℤ) := by exact_mod_cast hp
  by_cases h : (base (jdx n) i c : ℤ) < 0
  · rw [if_pos h, if_pos (mul_neg_of_neg_of_pos h hh)]
  · rw [if_neg h, if_neg (not_lt_of_ge (mul_nonneg (le_of_not_gt h) hh.le))]

theorem program : ∃ prog : Nat.Partrec.Code, ∀ n i c, prog.eval (Nat.pair n (Nat.pair i.val c.val)) = Part.some (Encodable.encode (co n i c)) := by
  have hp := Partrec.bind_decode₂_iff.mp primCo.to_comp.partrec
  obtain ⟨p,hp⟩ := Nat.Partrec.Code.exists_code.mp hp
  use p
  intro n i c
  rw [hp, ← cod]
  change ((Encodable.decode₂ (ℕ × Fin 3 × Fin 2) (Encodable.encode (n,i,c)) : Option _) : Part _).bind (fun a => (Part.some (natCo a)).map Encodable.encode) = _
  simp only [Encodable.decode₂_encode]
  change (Part.some (n,i,c)).bind (fun a => (Part.some (natCo a)).map Encodable.encode) = _
  simp

theorem ar0range : ∀ j : Fin 4, 60 ≤ ar0 j ∧ ar0 j ≤ 1620 := by decide +kernel
theorem ar0inj : ∀ j l : Fin 4, ar0 j = ar0 l → j = l := by decide +kernel

theorem ar_rp (n : ℕ) (j : Fin 4) : ar (rp n j) = (ar0 j : ℝ) * k * 54^n := by
  rw [show (54 : ℝ) = 6*9 by norm_num, mul_pow]
  simp [ar0, ar, cx, rp, sc, base_cast]
  ring

theorem ar_rp_pos (n : ℕ) (j : Fin 4) : 0 < ar (rp n j) := by
  rw [ar_rp]
  have hj : (60:ℝ) ≤ ar0 j := by exact_mod_cast (ar0range j).1
  have hk : (0:ℝ) < k := by norm_num [k]
  positivity

theorem ar_sep (m d : ℕ) (j l : Fin 4) (H : j ≠ l ∨ d ≠ 0) : ar (rp m j) ≠ ar (rp (m+d) l) := by
  rw [ar_rp, ar_rp, pow_add]
  have hk : (0:ℝ) < k := by norm_num [k]
  have hp : (0:ℝ) < 54^m := by positivity
  intro he
  have E : ((ar0 j : ℝ) - (ar0 l : ℝ)*54^d) * ((k:ℝ)*54^m) = 0 := by linear_combination he
  have hEq := sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (mul_ne_zero hk.ne' hp.ne'))
  by_cases hd : d = 0
  · subst d
    simp only [pow_zero,mul_one] at hEq
    exact (H.resolve_right (not_not_intro rfl)) (ar0inj j l (by exact_mod_cast hEq))
  · have hP : (54:ℝ) ≤ 54^d := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 54) (show 1 ≤ d by omega))
    have hj : (ar0 j : ℝ) ≤ 1620 := by exact_mod_cast (ar0range j).2
    have hl : (60:ℝ) ≤ ar0 l := by exact_mod_cast (ar0range l).1
    have hh := mul_le_mul hl hP (by norm_num : (0:ℝ) ≤ 54) (by linarith : 0 ≤ (ar0 l : ℝ))
    linarith only [hh,hj,hEq]

def aa (j : Fin 4) (i : Fin 3) : ℚ := (base j (i+1) 0 - base j i 0 : ℤ)^2
def ba (j : Fin 4) (i : Fin 3) : ℚ := ((base j (i+1) 1 - base j i 1)*(k : ℤ) : ℤ)^2
def ab (j : Fin 4) (i : Fin 3) : ℚ := ((base j (i+1) 0 - base j i 0) * (base j (i+2) 0 - base j i 0) : ℤ) / ((ar0 j : ℤ)*k : ℤ)
def bb (j : Fin 4) (i : Fin 3) : ℚ := ((base j (i+1) 1 - base j i 1) * (base j (i+2) 1 - base j i 1)*(k : ℤ) : ℤ) / (ar0 j : ℤ)

def chk (s r : ℚ) (a b : Fin 4 → Fin 3 → ℚ) (N : ℕ) (e f : ℚ) : Bool :=
  decide (0 < e ∧ e * r^N > f) &&
  (List.finRange 4).all (fun j => (List.finRange 3).all (fun i =>
    decide (e ≤ |b j i| - |a j i| ∧ |b j i| + |a j i| ≤ f))) &&
  (List.finRange 4).all (fun j => (List.finRange 4).all (fun l => (List.finRange 3).all (fun i => (List.finRange 3).all (fun h => (List.finRange N).all (fun d =>
    decide (((j ≠ l ∨ d.val ≠ 0) ∧ (d.val ≠ 0 → l ≠ 0)) →
    (b j i = b l h * r^d.val ∧ a j i ≠ a l h * s^d.val) ∨
       |a j i - a l h * s^d.val| < |b j i - b l h * r^d.val|))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem testA : chk 36 81 aa ba 3 (10^8) (12000*10^8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem testB : chk (2/3) (3/2) ab bb 8 (10000/3) (5*10000) = true := by decide +kernel

theorem chk_spec (s r : ℚ) (a b : Fin 4 → Fin 3 → ℚ) (N : ℕ) (e f : ℚ) (hc : chk s r a b N e f = true) :
    (0 < e ∧ e * r^N > f) ∧ (∀ j i, e ≤ |b j i| - |a j i| ∧ |b j i| + |a j i| ≤ f) ∧
    ∀ j l i h (d : Fin N), (j ≠ l ∨ d.val ≠ 0) → (d.val ≠ 0 → l ≠ 0) →
    (b j i = b l h * r^d.val ∧ a j i ≠ a l h * s^d.val) ∨
       |a j i - a l h * s^d.val| < |b j i - b l h * r^d.val| := by
  simp [chk, List.all_eq_true, and_assoc] at hc
  refine ⟨⟨hc.1,hc.2.1⟩,hc.2.2.1,?_⟩
  intro j l i h d H L
  rcases hc.2.2.2 j l i h d with e|e|e
  · exact (H.elim (fun h => h e.1) (fun h => h e.2)).elim
  · exact (L e.1 e.2).elim
  · exact e

theorem num_sep (s r : ℚ) (a b : Fin 4 → Fin 3 → ℚ) (N : ℕ) (e f : ℚ) (hc : chk s r a b N e f = true)
    (hs : 0 < s) (hsr : s ≤ r) (hr : 1 ≤ r) (j l : Fin 4) (i h : Fin 3) (m d : ℕ)
    (hd : j ≠ l ∨ d ≠ 0) (hl : d ≠ 0 → l ≠ 0) :
    a j i * s^m + b j i * r^m ≠ a l h * s^(m+d) + b l h * r^(m+d) := by
  have ⟨⟨he,hf⟩, hb, hfine⟩ := chk_spec s r a b N e f hc
  have hp (n : ℕ) : s^n ≤ r^n := pow_le_pow_left₀ hs.le hsr _
  have hpos (n : ℕ) : 0 < r^n := pow_pos (by linarith) _
  by_cases hh : d < N
  · rcases hfine j l i h ⟨d, hh⟩ hd hl with K | K
    · rw [pow_add, pow_add]
      intro heq
      have E : (a j i - a l h * s^d) * s^m = 0 := by rw [K.1] at heq; linear_combination heq
      exact (sub_ne_zero.mpr K.2) ((mul_eq_zero.mp E).resolve_right (pow_ne_zero _ hs.ne'))
    · rw [pow_add, pow_add]
      intro heq
      have E : (a j i - a l h * s^d) * s^m = -(b j i - b l h * r^d) * r^m := by linear_combination heq
      have F := congrArg abs E
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (pow_pos hs m), abs_of_pos (hpos m)] at F
      exact (ne_of_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos K (hp m) (abs_nonneg _) (hpos m))) F
  · have B (j i n) : e * r^n ≤ |a j i * s^n + b j i * r^n| ∧ |a j i * s^n + b j i * r^n| ≤ f * r^n := by
      have H := abs_add_le (a j i * s^n) (b j i * r^n)
      have J : |b j i * r^n| ≤ |a j i * s^n + b j i * r^n| + |a j i * s^n| := by
        simpa only [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] using (abs_sub_le (a j i * s^n + b j i * r^n) 0 (a j i * s^n))
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hs _), abs_of_pos (hpos _)] at H
      rw [abs_mul, abs_of_pos (hpos _), abs_mul, abs_of_pos (pow_pos hs _)] at J
      have E := mul_le_mul_of_nonneg_left (hp n) (abs_nonneg (a j i))
      have F := mul_le_mul_of_nonneg_right (hb j i).1 (hpos n).le
      have G := mul_le_mul_of_nonneg_right (hb j i).2 (hpos n).le
      constructor <;> linarith only [E,F,G,H,J]
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (le_of_not_gt hh)) he.le
    have L : f * r^m < e * r^(m+d) := by
      rw [pow_add, ← mul_assoc, mul_comm e (r^m), mul_assoc, mul_comm f]
      exact mul_lt_mul_of_pos_left (hf.trans_le H) (hpos m)
    intro heq
    have E := (B l h (m+d)).1
    rw [← heq] at E
    exact (not_lt_of_ge (E.trans (B j i m).2)) L

theorem side_rp (n : ℕ) (j : Fin 4) (i : Fin 3) :
  dist (liftP (rp n j i)) (liftP (rp n j (i+1))) ^ 2 = (aa j i : ℝ)*36^n + (ba j i : ℝ)*81^n := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  rw [show (36 : ℝ) = 6^2 by norm_num, show (81 : ℝ) = 9^2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 n, pow_mul, pow_mul]
  simp [Fin.sum_univ_two, aa, ba, rp, sc, base_cast, sq]
  ring

theorem cot_rp (n : ℕ) (j : Fin 4) (i : Fin 3) :
    dt (rp n j (i+1) - rp n j i) (rp n j (i+2) - rp n j i) / ar (rp n j) =
    (ab j i : ℝ)*(2/3)^n + (bb j i : ℝ)*(3/2)^n := by
  have h0' : (60:ℝ) ≤ ar0 j := by exact_mod_cast (ar0range j).1
  have h0 : (ar0 j : ℝ) ≠ 0 := by linarith
  have hy : (k : ℝ) ≠ 0 := by norm_num [k]
  rw [ar_rp]
  simp [dt, rp, sc, base_cast, ab, bb]
  rw [div_pow, div_pow, show (54 : ℝ) = 6*9 by norm_num, mul_pow]
  have h3 : (3 : ℝ)^n ≠ 0 := by positivity
  have h2 : (2 : ℝ)^n ≠ 0 := by positivity
  rw [show (6 : ℝ) = 2*3 by norm_num, show (9 : ℝ) = 3*3 by norm_num]
  simp only [mul_pow]
  field_simp [h0, hy, h2, h3]

def boxReg (p : Tr ℝ) (x y : ℝ) : Prop := ∀ i : Fin 3, 0 ≤ cx (p (i+1) - p i) (![x,y] - p i)
def boxStr (p : Tr ℝ) (x y : ℝ) : Prop := ∀ i : Fin 3, 0 < cx (p (i+1) - p i) (![x,y] - p i)
def reg (p : Tr ℝ) : Set Plane := {x | ∀ i : Fin 3, 0 ≤ cx (p (i+1) - p i) (x.ofLp - p i)}
def strict (p : Tr ℝ) : Set Plane := {x | ∀ i : Fin 3, 0 < cx (p (i+1) - p i) (x.ofLp - p i)}

theorem reg_sc (p : Tr ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (z : Plane) : z ∈ reg (sc a b p) ↔ boxReg p (z 0 / a) (z 1 / b) := by
  have E (i : Fin 3) : cx (sc a b p (i+1) - sc a b p i) (z.ofLp - sc a b p i) = (a*b)*cx (p (i+1) - p i) (![z 0/a,z 1/b] - p i) := by
    simp [cx, sc]
    field_simp
  unfold reg boxReg
  simp only [mem_ofPred_eq, E, mul_nonneg_iff_of_pos_left (mul_pos ha hb)]

theorem str_sc (p : Tr ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (z : Plane) : z ∈ strict (sc a b p) ↔ boxStr p (z 0 / a) (z 1 / b) := by
  have E (i : Fin 3) : cx (sc a b p (i+1) - sc a b p i) (z.ofLp - sc a b p i) = (a*b)*cx (p (i+1) - p i) (![z 0/a,z 1/b] - p i) := by
    simp [cx, sc]
    field_simp
  unfold strict boxStr
  simp only [mem_ofPred_eq, E, mul_pos_iff_of_pos_left (mul_pos ha hb)]

theorem cy_next (p : Tr ℝ) (x y : ℝ) (r : ℝ → Prop) :
    (∀ i : Fin 3, r (cx (p (i+1) - p i) (![x,y] - p i))) ↔
    r (cx (p 1 - p 0) (![x,y] - p 0)) ∧ r (cx (p 2 - p 1) (![x,y] - p 1)) ∧ r (cx (p 0 - p 2) (![x,y] - p 2)) := by
  constructor
  · exact fun h => ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem c_reg (p : Tr ℝ) (x y : ℝ) : boxReg p x y ↔ 0 ≤ cx (p 1 - p 0) (![x,y] - p 0) ∧ 0 ≤ cx (p 2 - p 1) (![x,y] - p 1) ∧ 0 ≤ cx (p 0 - p 2) (![x,y] - p 2) := cy_next p x y (0 ≤ ·)
theorem c_str (p : Tr ℝ) (x y : ℝ) : boxStr p x y ↔ 0 < cx (p 1 - p 0) (![x,y] - p 0) ∧ 0 < cx (p 2 - p 1) (![x,y] - p 1) ∧ 0 < cx (p 0 - p 2) (![x,y] - p 2) := cy_next p x y (0 < ·)

set_option maxHeartbeats 0 in
theorem cover_one (x y : ℝ) : boxReg (sc 6 9 (base 0)) x y ↔ ∃ j, boxReg (base j) x y := by
  constructor
  · intro h
    rw [c_reg] at h
    norm_num [base, sc, cx] at h
    rcases h with ⟨h1,h2,h3⟩
    have H (j : Fin 4) (hh : boxReg (base j) x y) : ∃ j, boxReg (base j) x y := ⟨j,hh⟩
    rcases lt_or_ge (27-8*x-5*y) 0 with h4|h4 <;>
      rcases lt_or_ge (6-4*x-10*y) 0 with h5|h5 <;>
      rcases lt_or_ge (12*x+15*y+27) 0 with h6|h6 <;>
      (first | (exfalso; linarith) | exact H 0 (by rw [c_reg]; norm_num [base, cx]; exact ⟨by linarith, by linarith, by linarith⟩) | exact H 1 (by rw [c_reg]; norm_num [base, cx]; exact ⟨by linarith, by linarith, by linarith⟩) | exact H 2 (by rw [c_reg]; norm_num [base, cx]; exact ⟨by linarith, by linarith, by linarith⟩) | exact H 3 (by rw [c_reg]; norm_num [base, cx]; exact ⟨by linarith, by linarith, by linarith⟩))
  · rintro ⟨j,hj⟩
    fin_cases j <;> rw [c_reg] at hj ⊢ <;> norm_num [base, sc, cx] at hj ⊢ <;> rcases hj with ⟨h1,h2,h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 0 in
theorem sep_one (j l : Fin 4) (h : j ≠ l) (x y : ℝ) (hj : boxStr (base j) x y) (hl : boxReg (base l) x y) : False := by
  fin_cases j <;> fin_cases l <;> try contradiction
  all_goals norm_num [c_reg, c_str, base, cx] at hj hl
  all_goals rcases hj with ⟨a,b,c⟩; rcases hl with ⟨d,e,f⟩; linarith

theorem box_small (x y : ℝ) (h1 : |x| ≤ 1/4) (h2 : |y| ≤ 1/4) : boxReg (base 0) x y := by
  obtain ⟨a,b⟩ := abs_le.mp h1
  obtain ⟨c,d⟩ := abs_le.mp h2
  rw [c_reg]
  norm_num [base, cx]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem sc_sc (a b c d : ℝ) (p : Tr ℝ) : sc a b (sc c d p) = sc (a*c) (b*d) p := by
  funext i j
  by_cases h : j = 0 <;> simp [sc,h] <;> ring

theorem rp_succ (n : ℕ) : rp (n+1) 0 = sc (6^n) (k*9^n) (sc 6 9 (base 0)) := by
  simp only [rp,sc_sc,pow_succ,mul_assoc]

theorem ge_pow (x : Plane) : ∃ n : ℕ, |x 0 / (6:ℝ)^n| ≤ 1 ∧ |x 1 / ((k:ℝ)*9^n)| ≤ 1 := by
  have H (n : ℕ) (b : ℝ) (hb : 2 ≤ b) : (n:ℝ) ≤ b^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : 1 ≤ b^n := one_le_pow₀ (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ b^n)
      linarith only [ih,h1,h2]
  obtain ⟨n,hn⟩ := exists_nat_gt (max |x 0| |x 1|)
  have hk : (1:ℝ) ≤ k := by norm_num [k]
  have HK : (9:ℝ)^n ≤ (k:ℝ)*9^n := by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 9^n))
  refine ⟨n,?_,?_⟩
  · have hp : (0:ℝ) < 6^n := by positivity
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact ((le_max_left _ _).trans hn.le).trans (H n 6 (by norm_num))
  · have hp : (0:ℝ) < k*9^n := by unfold k; positivity
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact ((le_max_right _ _).trans hn.le).trans ((H n 9 (by norm_num)).trans HK)

theorem rec_geom :
    (∀ z, ∃ (n : ℕ) (j : Fin 4), (j = 0 → n = 0) ∧ z ∈ reg (rp n j)) ∧
    (∀ (m n : ℕ) (j l : Fin 4), m ≤ n → (l = 0 → n = 0) →
      (m ≠ n ∨ j ≠ l) → Disjoint (strict (rp n l)) (reg (rp m j))) := by
  have pos6 (n : ℕ) : (0:ℝ) < 6^n := by positivity
  have pos9 (n : ℕ) : (0:ℝ) < k*9^n := by unfold k; positivity
  have Rec (n : ℕ) (z : Plane) : z ∈ reg (rp (n+1) 0) ↔ ∃ j, z ∈ reg (rp n j) := by
    rw [rp_succ, reg_sc _ _ _ (pos6 n) (pos9 n), cover_one]
    simp only [rp, reg_sc _ _ _ (pos6 n) (pos9 n)]
  have incl (n j) : reg (rp n j) ⊆ reg (rp (n+1) 0) := fun z hz => (Rec n z).mpr ⟨j,hz⟩
  have II (m n) (h : m ≤ n) : reg (rp m 0) ⊆ reg (rp n 0) := by
    induction h with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (incl _ 0)
  constructor
  · intro z
    obtain ⟨n,h0,h1⟩ := ge_pow z
    have HE : z ∈ reg (rp (n+1) 0) := by
      apply (reg_sc _ _ _ (pos6 _) (pos9 _) _).mpr
      apply box_small
      · rw [pow_succ, ← div_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
        linarith
      · rw [pow_succ, ← mul_assoc, ← div_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 9)]
        linarith
    have HH (n : ℕ) (A : z ∈ reg (rp n 0)) : ∃ (n : ℕ) (j : Fin 4), (j = 0 → n = 0) ∧ z ∈ reg (rp n j) := by
      induction n with
      | zero => exact ⟨0,0,fun _ => rfl,A⟩
      | succ n ih =>
        obtain ⟨j,hj⟩ := (Rec n z).mp A
        by_cases e : j = 0
        · exact ih (e ▸ hj)
        · exact ⟨n,j,fun h => (e h).elim,hj⟩
    exact HH (n+1) HE
  · intro m n j l hmn hl hne
    rw [Set.disjoint_left]
    intro z hs ht
    have B := (str_sc _ _ _ (pos6 n) (pos9 n) z).mp hs
    by_cases e : m = n
    · subst m
      exact sep_one l j (Ne.symm (hne.resolve_left (not_not_intro rfl))) _ _ B ((reg_sc _ _ _ (pos6 n) (pos9 n) z).mp ht)
    · have hlt : m < n := lt_of_le_of_ne hmn e
      have H := II (m+1) n (by omega) (incl m j ht)
      have hL : l ≠ 0 := by intro hh; have := hl hh; omega
      exact sep_one l 0 hL _ _ B ((reg_sc _ _ _ (pos6 n) (pos9 n) z).mp H)

theorem an (p : Tr ℝ) (i : Fin 3) : cx (p (i+1) - p i) (p (i+2) - p i) = ar p := by
  fin_cases i
  · rfl
  · simp [ar, cx]; ring
  · simp [ar, cx]; ring

theorem aim (p : Tr ℝ) (h : ar p ≠ 0) : AffineIndependent ℝ (fun i => liftP (p i)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv i
  rw [Fin.sum_univ_three] at hw
  have hv0 := congrArg (fun z : Plane => z 0) hv
  have hv1 := congrArg (fun z : Plane => z 1) hv
  simp [Finset.weightedVSub, Fin.sum_univ_three] at hv0 hv1
  have e (j : Fin 2) (z : ℝ) (hj : w 0 * (p 0 j - z) + w 1 * (p 1 j - z) + w 2 * (p 2 j - z) = 0) : w 1 * (p 1 j - p 0 j) + w 2 * (p 2 j - p 0 j) = 0 := by
    linear_combination hj + (z - p 0 j) * hw
  have e0 := e 0 _ hv0
  have e1 := e 1 _ hv1
  have hh := h
  simp [ar, cx] at hh
  have h1 : w 1 = 0 := (mul_eq_zero.mp (show w 1 * ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) = 0 by
    linear_combination (p 2 1 - p 0 1) * e0 - (p 2 0 - p 0 0) * e1)).resolve_right hh
  have h2 : w 2 = 0 := (mul_eq_zero.mp (show w 2 * ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) = 0 by
    linear_combination (p 1 0 - p 0 0) * e1 - (p 1 1 - p 0 1) * e0)).resolve_right hh
  fin_cases i <;> simp_all

def tri (p : Tr ℝ) (h : ar p ≠ 0) : Affine.Triangle ℝ Plane := ⟨fun i => liftP (p i), aim p h⟩

theorem reg_tri (p : Tr ℝ) (h : 0 < ar p) : (tri p h.ne').closedInterior = reg p := by
  ext x
  let w (i : Fin 3) := cx (p (i+1+1) - p (i+1)) (x.ofLp - p (i+1)) / ar p
  have hw : ∑ i, w i = 1 := by
    simp only [Fin.sum_univ_three, w]
    field_simp [h.ne']
    simp [ar,cx]
    ring
  have hv : (∑ i, w i • liftP (p i)) = x := by
    ext j
    simp [Fin.sum_univ_three, w]
    field_simp [h.ne']
    fin_cases j
    · simp only [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, ar, cx, Pi.sub_apply]
      ring
    · simp only [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, ar, cx, Pi.sub_apply]
      ring
  conv_lhs => rw [← hv, ← Finset.affineCombination_eq_linear_combination _ _ _ hw]
  change (Finset.univ.affineCombination ℝ (tri p h.ne').points) w ∈ (tri p h.ne').closedInterior ↔ _
  rw [Affine.Simplex.affineCombination_mem_closedInterior_iff hw]
  constructor
  · intro H i
    have hh := (H (i+2)).1
    have ee : i + 2 + 1 = i := by fin_cases i <;> rfl
    have hh' : 0 ≤ cx (p (i+1) - p i) (x.ofLp - p i) / ar p := by
      simpa only [w,ee] using hh
    simpa only [zero_mul] using (le_div_iff₀ h).mp hh'
  · intro H i
    have hw0 (j : Fin 3) : 0 ≤ w j := div_nonneg (H (j+1)) h.le
    exact ⟨hw0 i, by rw [← hw]; exact Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩

theorem interior_str (p : Tr ℝ) (h : 0 < ar p) : interior (reg p) ⊆ strict p := by
  intro x hx i
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hx0 := (interior_subset hx : x ∈ reg p) i
  by_contra! hn
  have hz := le_antisymm hn hx0
  let v := liftP (p (i+2)) - x
  let t := r / (2*(‖v‖+1))
  have tpos : 0 < t := by dsimp [t]; positivity
  have hy : x - t • v ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos tpos]
    dsimp [t]
    have H : 0 < (2*(‖v‖+1)) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ H]
    nlinarith [norm_nonneg v]
  have hnz := an p i
  simp [cx] at hz hnz
  have E : cx (p (i+1) - p i) ((x - t • v).ofLp - p i) = -t * ar p := by
    simp [v,cx]
    linear_combination (1+t) * hz - t * hnz
  exact (not_lt_of_ge (hball hy i)) (E ▸ (mul_neg_of_neg_of_pos (neg_neg_of_pos tpos) h))

theorem cot_eq (p q : Tr ℝ) (hp : 0 < ar p) (hq : 0 < ar q) (i j : Fin 3)
    (H : EuclideanGeometry.angle (liftP (p (i+1))) (liftP (p i)) (liftP (p (i+2))) = EuclideanGeometry.angle (liftP (q (j+1))) (liftP (q j)) (liftP (q (j+2)))) :
    dt (p (i+1) - p i) (p (i+2) - p i) / ar p = dt (q (j+1) - q j) (q (j+2) - q j) / ar q := by
  have hi (u v : Pt ℝ) : ⟪(liftP u), (liftP v)⟫ = dt u v := by simp [PiLp.inner_apply, Fin.sum_univ_two, dt, mul_comm]
  have G (u v : Pt ℝ) : dt u u * dt v v - dt u v * dt u v = cx u v ^ 2 := by unfold cx dt; ring
  have E (p : Tr ℝ) (i : Fin 3) (h : 0 < ar p) :
      dt (p (i+1) - p i) (p (i+2) - p i) / ar p =
      Real.cos (EuclideanGeometry.angle (liftP (p (i+1))) (liftP (p i)) (liftP (p (i+2)))) /
      Real.sin (EuclideanGeometry.angle (liftP (p (i+1))) (liftP (p i)) (liftP (p (i+2)))) := by
    let u := p (i+1) - p i
    let v := p (i+2) - p i
    have S := InnerProductGeometry.sin_angle_mul_norm_mul_norm (liftP u) (liftP v)
    have C := InnerProductGeometry.cos_angle_mul_norm_mul_norm (liftP u) (liftP v)
    rw [hi, hi, hi, G, show cx u v = ar p from an p i, Real.sqrt_sq_eq_abs, abs_of_pos h] at S
    rw [hi] at C
    change dt u v / ar p = Real.cos (InnerProductGeometry.angle (liftP u) (liftP v)) / Real.sin (InnerProductGeometry.angle (liftP u) (liftP v))
    have hn : Real.sin (InnerProductGeometry.angle (liftP u) (liftP v)) ≠ 0 := by intro hh; rw [hh, zero_mul] at S; linarith
    apply (div_eq_div_iff h.ne' hn).mpr
    rw [← C, ← S]
    ring
  rw [E _ _ hp, E _ _ hq, H]

def corner : Set (Pt ℝ) := convexHull ℝ (range (![![0,0], ![1,0], ![0,1]] : Tr ℝ))
theorem corner_comp : IsCompact corner := (finite_range _).isCompact_convexHull ℝ

theorem haar (p : Tr ℝ) (h : 0 < ar p) (S : Affine.Triangle ℝ Plane) (hp : S.points = fun i => liftP (p i)) :
    volume S.closedInterior = ENNReal.ofReal (ar p) * volume corner := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => p j.succ i - p 0 i
  let L : Pt ℝ →ₗ[ℝ] Pt ℝ := Matrix.toLin' M
  have dL : LinearMap.det L = ar p := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
    change (LinearMap.toMatrix' (Matrix.toLin' M)).det = _
    rw [LinearMap.toMatrix'_toLin', Matrix.det_fin_two]
    change (p 1 0 - p 0 0)*(p 2 1 - p 0 1)-(p 2 0 - p 0 0)*(p 1 1-p 0 1) = _
    simp [ar,cx,mul_comm]
  let A : Pt ℝ →ᵃ[ℝ] Plane := (WithLp.linearEquiv 2 ℝ (Pt ℝ)).symm.toLinearMap.toAffineMap.comp (L.toAffineMap + AffineMap.const ℝ (Pt ℝ) (p 0))
  have AL (z : Pt ℝ) : A z = liftP (L z + p 0) := rfl
  have E : S.closedInterior = A '' corner := by
    rw [corner, AffineMap.image_convexHull, ← Affine.Simplex.convexHull_eq_closedInterior, ← Set.range_comp, hp]
    apply congrArg (convexHull ℝ) (congrArg Set.range ?_)
    funext i
    rw [Function.comp_apply, AL]
    apply congrArg (WithLp.toLp 2)
    funext c
    have LL (v : Pt ℝ) : L v c = (p 1 c - p 0 c)*v 0 + (p 2 c - p 0 c)*v 1 := by
      change (Matrix.toLin' M v) c = _
      rw [Matrix.toLin'_apply]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rfl
    rw [Pi.add_apply, LL]
    fin_cases i
    · change p 0 c = (p 1 c-p 0 c)*0+(p 2 c-p 0 c)*0+p 0 c; ring
    · change p 1 c = (p 1 c-p 0 c)*1+(p 2 c-p 0 c)*0+p 0 c; ring
    · change p 2 c = (p 1 c-p 0 c)*0+(p 2 c-p 0 c)*1+p 0 c; ring
  let U := L '' corner
  have hc : IsCompact U := corner_comp.image L.continuous_of_finiteDimensional
  let F : Pt ℝ → Pt ℝ := fun z => z + p 0
  have hFinj : Function.Injective F := fun a b e => add_right_cancel e
  have hFm : MeasurePreserving F volume volume := by simpa only [F, add_comm] using (measurePreserving_add_left (volume : Measure (Pt ℝ)) (p 0))
  have V : volume (A '' corner) = volume U := by
    rw [show A '' corner = liftP '' (F '' U) by simp only [F, U, image_image]; exact congrArg (fun f : Pt ℝ → Plane => f '' corner) (funext AL)]
    have hl := (PiLp.volume_preserving_toLp (Fin 2))
    have hmeas : MeasurableSet (F '' U) := (hc.image (continuous_id.add continuous_const)).measurableSet
    have hmeas2 : MeasurableSet (liftP '' (F '' U)) := (MeasurableEquiv.toLp 2 (Pt ℝ)).measurableSet_image.mpr hmeas
    calc
      volume (liftP '' (F '' U)) = volume (F '' U) := by
        rw [← hl.map_eq, Measure.map_apply hl.measurable hmeas2, Set.preimage_image_eq _ (WithLp.toLp_injective 2)]
      _ = volume U := by nth_rw 1 [← hFm.map_eq]; rw [Measure.map_apply hFm.measurable hmeas, Set.preimage_image_eq _ hFinj]
  rw [E,V, show U = L '' corner from rfl, Measure.addHaar_image_linearMap, dL, abs_of_pos h]

theorem corner_fin : volume corner ≠ ∞ := corner_comp.measure_lt_top.ne

theorem corner_pos : volume corner ≠ 0 := by
  let U : Set (Pt ℝ) := (fun z : Pt ℝ => z 0) ⁻¹' Ioo 0 (1/4) ∩ (fun z : Pt ℝ => z 1) ⁻¹' Ioo 0 (1/4)
  have ho : IsOpen U := (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have he : U.Nonempty := ⟨![1/8,1/8], by norm_num [U]⟩
  have hu : U ⊆ corner := by
    intro z hz
    obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hz
    let a : Pt ℝ := ![0,0]
    let b : Pt ℝ := ![1,0]
    let c : Pt ℝ := ![0,1]
    have H0 : a ∈ corner := subset_convexHull ℝ _ ⟨0,rfl⟩
    have H1 : b ∈ corner := subset_convexHull ℝ _ ⟨1,rfl⟩
    have H2 : c ∈ corner := subset_convexHull ℝ _ ⟨2,rfl⟩
    have HH : Convex ℝ corner := convex_convexHull ℝ _
    have U1 := HH H0 H1 (show 0 ≤ 1-2*z 0 by linarith) (show 0 ≤ 2*z 0 by linarith) (show 1-2*z 0 + 2*z 0 = 1 by ring)
    have U2 := HH H0 H2 (show 0 ≤ 1-2*z 1 by linarith) (show 0 ≤ 2*z 1 by linarith) (show 1-2*z 1 + 2*z 1 = 1 by ring)
    have UH := HH U1 U2 (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
    have EE : z = (1/2:ℝ) • ((1-2*z 0) • a + (2*z 0) • b) + (1/2:ℝ) • ((1-2*z 1) • a + (2*z 1) • c) := by
      funext i
      fin_cases i
      · change z 0 = (1/2:ℝ)*((1-2*z 0)*0+(2*z 0)*1)+(1/2:ℝ)*((1-2*z 1)*0+(2*z 1)*0); ring
      · change z 1 = (1/2:ℝ)*((1-2*z 0)*0+(2*z 0)*0)+(1/2:ℝ)*((1-2*z 1)*0+(2*z 1)*1); ring
    rw [EE]
    exact UH
  exact (lt_of_lt_of_le (ho.measure_pos volume he) (measure_mono hu)).ne'

def tile (n : ℕ) : Affine.Triangle ℝ Plane := tri (rp (ndx n) (jdx n)) (ar_rp_pos _ _).ne'

theorem tile_reg (n : ℕ) : (tile n).closedInterior = reg (rp (ndx n) (jdx n)) := reg_tri _ (ar_rp_pos _ _)

theorem tiling (m n : ℕ) (hmn : ndx m ≤ ndx n) (hm : m ≠ n) :
    Disjoint (interior (tile m).closedInterior) (interior (tile n).closedInterior) ∧ Incommensurate (tile m) (tile n) := by
  have H : ndx m ≠ ndx n ∨ jdx m ≠ jdx n := by
    by_contra! K
    exact hm (ind_inj m n K.1 K.2)
  constructor
  · rw [tile_reg, tile_reg]
    exact ((rec_geom.2 _ _ _ _ hmn (j0 n) H).mono (interior_str _ (ar_rp_pos _ _)) interior_subset).symm
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hmn
    have Hd : jdx m ≠ jdx n ∨ d ≠ 0 := by
      by_contra! J
      exact H.elim (fun h => h (by omega)) (fun h => h J.1)
    have Hl : d ≠ 0 → jdx n ≠ 0 := by
      intro h e
      have := j0 n e
      omega
    constructor
    · rw [haar _ (ar_rp_pos _ _) _ rfl, haar _ (ar_rp_pos _ _) _ rfl]
      intro e
      have E := congrArg ENNReal.toReal e
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (ar_rp_pos _ _).le, ENNReal.toReal_ofReal (ar_rp_pos _ _).le] at E
      have F := mul_right_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨corner_pos,corner_fin⟩) E
      rw [hd] at F
      exact ar_sep _ _ _ _ Hd F
    · intro i j
      constructor
      · intro e
        change dist (liftP (rp (ndx m) (jdx m) i)) (liftP (rp (ndx m) (jdx m) (i+1))) = dist (liftP (rp (ndx n) (jdx n) j)) (liftP (rp (ndx n) (jdx n) (j+1))) at e
        have E := congrArg (fun x : ℝ => x^2) e
        change dist _ _ ^ 2 = dist _ _ ^ 2 at E
        rw [side_rp, side_rp, hd] at E
        apply num_sep _ _ _ _ _ _ _ testA (by norm_num) (by norm_num) (by norm_num) _ _ i j (ndx m) d Hd Hl
        apply Rat.cast_injective (α := ℝ)
        push_cast
        exact E
      · intro e
        have E := cot_eq _ _ (ar_rp_pos (ndx m) (jdx m)) (ar_rp_pos (ndx n) (jdx n)) i j e
        rw [cot_rp, cot_rp, hd] at E
        apply num_sep _ _ _ _ _ _ _ testB (by norm_num) (by norm_num) (by norm_num) _ _ i j (ndx m) d Hd Hl
        apply Rat.cast_injective (α := ℝ)
        push_cast
        exact E
end Ict

open Ict in
theorem OMA.solution : type_of% @OMA.S_mo_307130.main := by
  obtain ⟨prog,hprog⟩ := program
  refine ⟨prog,co,tile,hprog,?_,?_,?_⟩
  · intro n i
    apply congrArg (WithLp.toLp 2)
    funext c
    exact coord_rp n i c
  · apply Set.iUnion_eq_univ_iff.mpr
    intro z
    obtain ⟨n,j,hj,hz⟩ := rec_geom.1 z
    obtain ⟨a,ha,hb⟩ := ind_surj n j hj
    exact ⟨a, by rw [tile_reg,ha,hb]; exact hz⟩
  · intro m n h
    cases le_total (ndx m) (ndx n) with
    | inl e => exact tiling m n e h
    | inr e =>
      obtain ⟨D,A,L⟩ := tiling n m e h.symm
      exact ⟨D.symm,A.symm,fun i j => ⟨(L j i).1.symm,(L j i).2.symm⟩⟩
