import OMAStatements.S_oeis_a179772

namespace Proof179772
open OMA.S_oeis_a179772

inductive Tr where
  | e
  | t : Tr → Tr → Tr
open Tr

@[simp] def ct : Tr → Nat
  | e => 0
  | t l r => ct l + ct r + 1

def w (x : Tr) := 2 * ct x
@[simp] lemma we : w e = 0 := rfl
@[simp] lemma wt (l r : Tr) : w (t l r) = w l + w r + 2 := by simp [w]; omega

@[simp] def code : Tr → Nat
  | e => 0
  | t l r => 2 ^ w r * (2 ^ (w l + 1) + 2 * code l) + code r

lemma pw (x : Tr) : 2 ^ w x = 4 ^ ct x := by rw [w, pow_mul]; rfl

abbrev P (x : Tr) := t x e
abbrev Q (x : Tr) := t e x
abbrev U := t e e

@[simp] def F : Tr → Tr
  | e => e
  | t e r => t (F r) e
  | t (t e b) r => t e (F (t b r))
  | t (t (t a s) b) r => t (F (t b r)) (F (t a s))
termination_by x => ct x
decreasing_by all_goals (simp <;> omega)

@[simp] def quads : Tr → Bool → List Nat
  | e, false => []
  | e, true => [0]
  | t l r, true => quads r true ++ quads l false ++ [1]
  | t e r, false => quads r false ++ [2]
  | t (t a s) r, false => quads r false ++ quads s true ++ quads a false ++ [3]
termination_by structural x _ => x

@[simp] lemma qlen (x : Tr) (b : Bool) : (quads x b).length = ct x + (if b then 1 else 0) := by
  induction x, b using quads.induct <;> simp_all <;> omega

@[simp] lemma qvalue (x : Tr) (b : Bool) : Nat.ofDigits 4 (quads x b) = (if b then 2 else 1) * code x := by
  induction x, b using quads.induct <;>
    simp_all [Nat.ofDigits_append, pow_add, Nat.ofDigits, pw] <;> ring

lemma qsmall (x : Tr) (b : Bool) : ∀ d ∈ quads x b, d < 4 := by
  induction x, b using quads.induct <;> intro d hd <;> simp at hd <;> aesop

@[simp] def qstep (s : List Tr) (k : Nat) : List Tr :=
  match k, s with
  | 0, s => U :: s
  | 1, r :: s => P r :: s
  | 2, l :: s => Q l :: s
  | 3, l :: r :: s => t r l :: s
  | _, s => s

@[simp] def pre : Tr → List Nat
  | e => []
  | t l r => quads r true ++ quads l false

lemma qrun (x : Tr) (s : List Tr) : (pre x).foldl qstep s = F x :: s ∨ x = e := by
  induction x using F.induct generalizing s with
  | case1 => exact Or.inr rfl
  | case2 r ih =>
    left
    cases r with
    | e => simp
    | t a b =>
      have h := (ih s).resolve_right (by simp)
      simpa [List.foldl_append] using congrArg (fun z => qstep z 1) h
  | case3 b r ih =>
    left
    have h := (ih s).resolve_right (by simp)
    simpa [List.foldl_append] using congrArg (fun z => qstep z 2) h
  | case4 a v b r ih1 ih2 =>
    left
    have h1 := (ih1 s).resolve_right (by simp)
    have h2 := (ih2 (F (t b r) :: s)).resolve_right (by simp)
    simp only [pre] at h1 h2
    simp only [pre, quads, List.foldl_append, List.foldl_cons, List.foldl_nil, F] at *
    rw [h1,h2]
    rfl

lemma lowZero (x : Tr) : ∃ zs, quads x true = 0 :: zs := by
  induction x with
  | e => exact ⟨[], rfl⟩
  | t l r _ hr =>
    obtain ⟨zs,h⟩ := hr
    simp [h]

@[simp] def mir : Tr → Tr
  | e => e
  | t l r => t (mir r) (mir l)

@[simp] lemma mir_mir (x : Tr) : mir (mir x) = x := by induction x <;> simp_all

def enc (x : Tr) : Nat × Nat := (2 * code x, w x + 1)

lemma enc_node (l r : Tr) : (enc (t l r)).1 = 2 ^ ((enc l).2 + (enc r).2) + (enc l).1 * 2 ^ (enc r).2 + (enc r).1 := by
  simp [enc, pow_add]; ring

lemma enc_size (l r : Tr) : (enc (t l r)).2 = 1 + (enc l).2 + (enc r).2 := by simp [enc]; omega

lemma enc_pair (l r : Tr) : enc (t l r) = (2 ^ ((enc l).2 + (enc r).2) + (enc l).1 * 2 ^ (enc r).2 + (enc r).1, 1 + (enc l).2 + (enc r).2) :=
  Prod.ext (enc_node l r) (enc_size l r)

@[simp] lemma enc_e : enc e = (0,1) := rfl

@[simp] def bits : Tr → List Nat
  | e => []
  | t l r => bits r ++ [0] ++ bits l ++ [1]

@[simp] lemma blen (x : Tr) : (bits x).length = w x := by induction x <;> simp_all <;> omega

@[simp] lemma bvalue (x : Tr) : Nat.ofDigits 2 (bits x) = code x := by
  induction x <;> simp_all [Nat.ofDigits_append, Nat.ofDigits, pow_add] <;> ring

lemma bsmall (x : Tr) : ∀ d ∈ bits x, d < 2 := by
  induction x <;> intro d hd <;> simp at hd <;> aesop

lemma bdigits (x : Tr) : Nat.digits 2 (code x) = bits x := by
  rw [← bvalue x]
  apply Nat.digits_ofDigits _ (by decide) _ (bsmall x)
  cases x <;> simp

lemma brun (x : Tr) (s : List (Nat × Nat)) : (bits x).foldl tbA057163Step (enc e :: s) = enc (mir x) :: s := by
  induction x generalizing s with
  | e => rfl
  | t l r il ir =>
    simp only [bits, List.foldl_append, List.foldl_cons, List.foldl_nil, ir]
    change tbA057163Step ((bits l).foldl tbA057163Step (enc e :: enc (mir r) :: s)) 1 = _
    rw [il]
    simp only [tbA057163Step, Nat.one_ne_zero, if_false, mir, List.cons.injEq, and_true]
    rw [enc_pair, Prod.mk.injEq, Nat.add_comm (enc (mir r)).2]
    exact ⟨rfl, by omega⟩

lemma reflect_code (x : Tr) : tbA057163 (code x) = code (mir x) := by
  unfold tbA057163
  rw [bdigits]
  change (match (bits x).foldl tbA057163Step (enc e :: []) with | (n,_) :: _ => n / 2 | [] => 0) = _
  rw [brun]
  simp [enc]

def rawStep (k : Nat) (s : List (Nat × Nat)) : List (Nat × Nat) :=
  match k, s with
  | 0, s => (4, 3) :: s
  | 1, (rt, rs) :: s => (2 ^ (1 + rs) + rt, rs + 2) :: s
  | 2, (lt, ls) :: s => (2 ^ (ls + 1) + lt * 2, ls + 2) :: s
  | _, (lt, ls) :: (rt, rs) :: s => (2 ^ (ls + rs) + lt * 2 ^ rs + rt, 1 + ls + rs) :: s
  | _, s => s

lemma raw_sim (s : List Tr) (k : Nat) (hk : k < 4) :
    rawStep k (s.map (fun x => enc (mir x))) = (qstep s k).map (fun x => enc (mir x)) := by
  rcases s with _ | ⟨l, _ | ⟨r,s⟩⟩ <;> interval_cases k <;>
    simp only [List.map_cons, List.map_nil, rawStep, qstep, mir, enc_pair, enc_e] <;>
    try rfl
  all_goals (simp [Nat.add_comm] <;> omega)

def top (s : List (Nat × Nat)) : Nat :=
  match s with
  | (n, _) :: _ => n / 2
  | [] => 0

lemma qpos (zs : List Nat) : 0 < Nat.ofDigits 4 (zs ++ [1]) := by
  induction zs with
  | nil => decide
  | cons d zs ih => simp only [List.cons_append, Nat.ofDigits_cons]; omega

lemma aux_run (zs : List Nat) (hs : ∀ j ∈ zs, j < 4) (s : List Tr) :
    tbA082356Aux (Nat.ofDigits 4 (zs ++ [1])) (s.map (fun x => enc (mir x))) =
      top ((zs.foldl qstep s).map (fun x => enc (mir x))) := by
  induction zs generalizing s with
  | nil =>
    change tbA082356Aux 1 _ = top _
    rw [tbA082356Aux.eq_def, if_pos (by decide : 1 ≤ 2)]
    rfl
  | cons d zs ih =>
    have hd := hs d (by simp)
    have hp := qpos zs
    simp only [List.cons_append, Nat.ofDigits_cons, List.foldl_cons]
    rw [tbA082356Aux.eq_def, if_neg (by omega)]
    rw [show (d + 4 * Nat.ofDigits 4 (zs ++ [1])) % 4 = d by omega,
      show (d + 4 * Nat.ofDigits 4 (zs ++ [1])) / 4 = Nat.ofDigits 4 (zs ++ [1]) by omega]
    change tbA082356Aux _ (rawStep d _) = _
    rw [raw_sim _ _ hd, ih _]
    intro j hj
    exact hs j (by simp [hj])

lemma quad_code (x : Tr) : tbA082356 (code x) = code (mir (F x)) := by
  cases x with
  | e => rw [code, tbA082356, if_pos rfl, F, mir, code]
  | t l r =>
    obtain ⟨zs,hz⟩ := lowZero r
    let ds := zs ++ quads l false
    have hp : pre (t l r) = 0 :: ds := by simp [hz, ds]
    have hq : quads (t l r) true = 0 :: (ds ++ [1]) := by simp [hz, ds]
    have hv := qvalue (t l r) true
    rw [hq, Nat.ofDigits_cons, zero_add] at hv
    have hb : code (t l r) = 2 * Nat.ofDigits 4 (ds ++ [1]) := by simp only [if_true] at hv; omega
    have hd : ∀ d ∈ ds, d < 4 := by
      intro d h
      apply qsmall (t l r) true d
      rw [hq]
      simp [h]
    have hr := (qrun (t l r) []).resolve_right (by simp)
    rw [hp] at hr
    change ds.foldl qstep [U] = _ at hr
    have hn : code (t l r) ≠ 0 := by have hh := qpos ds; omega
    rw [tbA082356, if_neg hn, hb, show (2 * Nat.ofDigits 4 (ds ++ [1])) / 2 = Nat.ofDigits 4 (ds ++ [1]) by omega]
    change tbA082356Aux _ (([U] : List Tr).map (fun x => enc (mir x))) = _
    rw [aux_run _ hd, hr]
    simp [top, enc]

lemma auto_code (x : Tr) : tbA082358 (code x) = code (F x) := by
  rw [tbA082358, quad_code, reflect_code, mir_mir]

lemma code_lt (x : Tr) : code x < 2 ^ w x := by
  induction x with
  | e => decide
  | t l r hl hr =>
    rw [code, wt, show w l + w r + 2 = w r + (w l + 2) by omega, pow_add 2 (w r) (w l + 2)]
    calc
      _ < 2 ^ w r * ((2 ^ (w l + 1) + 2 * code l) + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        rw [show w l + 2 = (w l + 1) + 1 by omega, pow_succ 2 (w l + 1), pow_succ 2 (w l)]
        omega

lemma code_ge (l r : Tr) : 2 ^ (w r + (w l + 1)) ≤ code (t l r) := by
  rw [pow_add, code, Nat.mul_add]; omega

lemma wrap_code (x : Tr) : A079946 (code x) = code (P x) := by
  cases x with
  | e => rfl
  | t l r =>
    have h := code_ge l r
    have hn : code (t l r) ≠ 0 := by have := Nat.two_pow_pos (w r + (w l + 1)); omega
    have hlog : Nat.log 2 (code (t l r)) = w r + (w l + 1) := by
      apply Nat.log_eq_of_pow_le_of_lt_pow h
      convert code_lt (t l r) using 2
      simp; omega
    unfold A079946
    rw [if_neg hn, hlog]
    simp only [code, we, pow_zero, one_mul, add_zero, wt]
    rw [show w r + (w l + 1) + 1 = w l + w r + 2 by omega, pow_succ]
    ring

lemma bit_left (l r : Tr) {j : Nat} (hj : j < w l) :
    (code (t l r)).testBit (w r + 1 + j) = (code l).testBit j := by
  rw [code, Nat.testBit_two_pow_mul_add _ (code_lt r), if_neg (by omega),
    show w r + 1 + j - w r = j + 1 by omega, Nat.testBit_two_pow_add_gt (by omega),
    Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < (2 : Nat))]

lemma bit_right (l r : Tr) {j : Nat} (hj : j < w r) :
    (code (t l r)).testBit j = (code r).testBit j := by
  rw [code, Nat.testBit_two_pow_mul_add _ (code_lt r), if_pos hj]

@[simp] def f : Nat → Tr → Tr
  | 0, x => x
  | _+1, e => e
  | k+1, t e r => t (f k r) e
  | k+1, t (t e b) r => t e (f k (t b r))
  | k+1, t (t (t a s) b) r => t (f k (t b r)) (f k (t a s))

lemma f_eq (k : Nat) (x : Tr) (h : ct x ≤ k) : f k x = F x := by
  induction k generalizing x with
  | zero => cases x <;> simp_all
  | succ k ih =>
    rcases x with _ | ⟨_ | ⟨_ | ⟨a,s⟩, b⟩, r⟩
    · simp
    · simp only [f, F]; rw [ih]; simp at h; omega
    · simp only [f, F]; rw [ih]; simp at *; omega
    · simp only [f, F]; rw [ih, ih] <;> simp at * <;> omega

@[simp] lemma ct_F (x : Tr) : ct (F x) = ct x := by
  induction x using F.induct <;> simp_all <;> omega

abbrev D (x : Tr) := t U x
abbrev pat (a : Tr) := Q (D (t (t a U) U))
abbrev root (l r : Tr) := P (t l r)
def S (x : Tr) := F (P x)
def G (x : Tr) := S (F x)
def step (x : Tr) := P (F x)

lemma F_node (l r : Tr) (h : l ≠ e) : F (root l r) = t (S r) (F l) := by cases l <;> simp_all [S]
lemma F_ne (x : Tr) (h : x ≠ e) : F x ≠ e := by
  intro hh
  have hc := ct_F x
  rw [hh] at hc
  cases x <;> simp_all
lemma S_ne (x : Tr) : S x ≠ e := F_ne _ (by simp)
lemma F_top (l r z : Tr) (h : l ≠ e) : F (t (t l r) z) = t (F (t r z)) (F l) := by
  cases l <;> simp_all

lemma pat_step (a : Tr) (ha : a ≠ e) : ∃ b, b ≠ e ∧ G (G (pat a)) = pat b := by
  let d := S (F a)
  have hd : d ≠ e := S_ne _
  have h1 : F (t (t a U) U) = t (Q (P U)) (F a) := by rw [F_top _ _ _ ha]; simp
  have h2 : G (pat a) = D (P (t d (P (Q U)))) := by
    simp only [G, S, F]
    rw [h1]
    simp [d, S]
  have h3 : F (G (pat a)) = Q (P (t (t U (P U)) (F d))) := by
    rw [h2]
    simp only [F]
    rw [F_node _ _ hd]
    simp [S]
  have h4 : G (G (pat a)) = Q (D (t (t (P (F (F d))) U) U)) := by
    rw [G, h3]
    simp [S]
  exact ⟨_, by simp, h4⟩

lemma step4 (l r : Tr) (hl : l ≠ e) :
    step (step (step (step (root l r)))) = root (G (G l)) (F (S (F (S r)))) := by
  simp only [step, F_node _ _ hl, F_node _ _ (S_ne _), G]

def tr : Nat → Tr
  | 0 => e
  | k+1 => if k = 0 then Q (Q U) else P (f (k+2) (tr k))

lemma tr_ct (n : Nat) : ct (tr (n+1)) = n+3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tr, if_neg (by omega), f_eq _ _ (by omega)]
    simp [ih]

lemma tr_step (n : Nat) (hn : n ≠ 0) : tr (n+1) = step (tr n) := by
  have hc : ct (tr n) = n+2 := by cases n with | zero => contradiction | succ k => simpa using tr_ct k
  rw [tr, if_neg hn, f_eq _ _ (by omega)]
  rfl

lemma tr_code (n : Nat) : A122242 n = code (tr n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      rw [A122242, ih, auto_code, wrap_code, tr_step (k+1) (by omega)] <;> first | rfl | omega

def ok : Tr → Bool
  | t (t (t e (t (t e e) (t (t (t _ _) (t e e)) (t e e)))) r) e => ct r == 335
  | _ => false

lemma ok_spec (x : Tr) (h : ok x = true) : ∃ a r, a ≠ e ∧ x = root (pat a) r ∧ ct r = 335 := by
  unfold ok at h
  split at h <;> simp_all

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma base : ok (tr 672) = true := by decide +kernel

lemma tr_pattern (k : Nat) : ∃ a r, a ≠ e ∧ tr (672+4*k) = root (pat a) r ∧ ct r = 335+2*k := by
  induction k with
  | zero => simpa using ok_spec _ base
  | succ k ih =>
    obtain ⟨a,r,ha,htr,hr⟩ := ih
    obtain ⟨b,hb,hp⟩ := pat_step a ha
    refine ⟨b, F (S (F (S r))), hb, ?_, ?_⟩
    · rw [show 672+4*(k+1) = (672+4*k)+1+1+1+1 by omega,
        tr_step _ (by omega), tr_step _ (by omega), tr_step _ (by omega), tr_step _ (by omega),
        htr, step4 _ _ (by simp), hp]
    · simp [S, hr]; omega

lemma pat_bit (a r : Tr) : (code (root (pat a) r)).testBit (w r+3) = true := by
  rw [show w r+3 = w e+1+(w r+2) by simp; omega,
    bit_left _ _ (by simp [w]; omega),
    show w r+2 = w r+1+1 by omega, bit_left _ _ (by simp [w]; omega)]
  rw [bit_right _ _ (by simp [w]; omega), bit_right _ _ (by simp [w]; omega),
    bit_right _ _ (by decide : 1 < w U)]
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma first_bit : (code (tr 668)).testBit 669 = true := by decide +kernel

end Proof179772

open OMA.S_oeis_a179772 Proof179772

theorem OMA.solution : type_of% @OMA.S_oeis_a179772.main := by
  intro n hn
  unfold A179771 A179770
  rw [tr_code, ← Nat.toNat_testBit]
  by_cases he : n = 167
  · subst n
    change ((code (tr 668)).testBit 669).toNat = 1
    rw [first_bit]
    rfl
  · obtain ⟨a,r,_,ht,hr⟩ := tr_pattern (n-168)
    have hi : 4*n = 672+4*(n-168) := by omega
    have hj : 4*n+1 = w r+3 := by simp [w, hr]; omega
    rw [hj,hi,ht,pat_bit]
    rfl
