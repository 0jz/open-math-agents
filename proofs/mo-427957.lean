import OMAStatements.S_mo_427957

/-!
# Proof of `mo-427957`

We construct the Hall projective plane of order 9 (91 points and 91 lines) over the right
nearfield `J_9`, prove that it is a finite non-Desarguesian projective plane, and show that
no automorphism maps the point at infinity `inf 0` to the affine origin `aff 0 0`:
`inf 0` is the center of an explicit nontrivial elation (the translation `(x, y) ↦ (x + 1, y)`
with axis `linfty`), whereas `aff 0 0` is the center of no nontrivial elation (verified across
all 10 candidate axes through `aff 0 0` and all 8 candidate off-axis images via explicit
2-point collinearity obstructions).

Consequently, for each `n ∈ {1, 2, 3}`, choosing two `n`-tuples of non-collinear points whose
first entries are `inf 0` and `aff 0 0` respectively gives an ordered configuration that no
automorphism can carry to the other.
-/

namespace OMA.Proof_mo_427957

private abbrev J9 := Fin 9

private def add9 (x y : J9) : J9 :=
  ⟨(x.1 % 3 + y.1 % 3) % 3 + 3 * ((x.1 / 3 + y.1 / 3) % 3), by omega⟩

private def sub9 (x y : J9) : J9 :=
  ⟨(x.1 % 3 + 3 - y.1 % 3) % 3 + 3 * ((x.1 / 3 + 3 - y.1 / 3) % 3), by omega⟩

private def f9Mul (x y : J9) : J9 :=
  ⟨((x.1 % 3) * (y.1 % 3) + 2 * (x.1 / 3) * (y.1 / 3)) % 3 +
    3 * (((x.1 % 3) * (y.1 / 3) + (x.1 / 3) * (y.1 % 3)) % 3), by omega⟩

private def frob9 (x : J9) : J9 :=
  ⟨x.1 % 3 + 3 * ((3 - x.1 / 3) % 3), by omega⟩

private def isSq9 (y : J9) : Bool :=
  y.1 == 0 || y.1 == 1 || y.1 == 2 || y.1 == 3 || y.1 == 6

private def mul9 (x y : J9) : J9 :=
  if isSq9 y then f9Mul x y else f9Mul (frob9 x) y

private def inv9 (x : J9) : J9 :=
  match x.1 with
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 8
  | 5 => 7
  | 6 => 3
  | 7 => 5
  | 8 => 4
  | _ => 0

private def solveInter (m1 m2 d : J9) : J9 :=
  if sub9 (mul9 0 m1) (mul9 0 m2) == d then 0
  else if sub9 (mul9 1 m1) (mul9 1 m2) == d then 1
  else if sub9 (mul9 2 m1) (mul9 2 m2) == d then 2
  else if sub9 (mul9 3 m1) (mul9 3 m2) == d then 3
  else if sub9 (mul9 4 m1) (mul9 4 m2) == d then 4
  else if sub9 (mul9 5 m1) (mul9 5 m2) == d then 5
  else if sub9 (mul9 6 m1) (mul9 6 m2) == d then 6
  else if sub9 (mul9 7 m1) (mul9 7 m2) == d then 7
  else 8

private lemma add9_comm : ∀ a b : J9, add9 a b = add9 b a := by decide
private lemma add9_assoc : ∀ a b c : J9, add9 (add9 a b) c = add9 a (add9 b c) := by
  intro a b c; apply Fin.ext; dsimp [add9]; omega
private lemma add9_sub9 : ∀ a b : J9, add9 a (sub9 b a) = b := by decide
private lemma sub9_add9 : ∀ a b : J9, add9 (sub9 a b) b = a := by decide
private lemma sub9_eq_zero : ∀ a b : J9, sub9 a b = 0 → a = b := by decide
private lemma add9_left_cancel : ∀ a b c : J9, add9 a b = add9 a c → b = c := by
  intro a b c h; apply Fin.ext; have h' := congrArg Fin.val h; dsimp [add9] at h'; omega
private lemma add9_zero_left : ∀ b : J9, add9 0 b = b := by decide
private lemma mul9_zero_left : ∀ m : J9, mul9 0 m = 0 := by decide
private lemma sub9_zero : ∀ b : J9, sub9 b 0 = b := by decide
private lemma add9_one_sub : ∀ x : J9, sub9 (add9 x 1) 1 = x ∧ add9 (sub9 x 1) 1 = x := by decide
private lemma add9_sub9_right : ∀ b m : J9, add9 (sub9 b m) m = b ∧ sub9 (add9 b m) m = b := by decide
private lemma trans_eq : ∀ x m b : J9, add9 (mul9 (add9 x 1) m) (sub9 b m) = add9 (mul9 x m) b := by
  decide +kernel
private lemma mul9_add9_left : ∀ x y m : J9, mul9 (add9 x y) m = add9 (mul9 x m) (mul9 y m) := by
  decide +kernel
private lemma mul9_sub9_left : ∀ x y m : J9, mul9 (sub9 x y) m = sub9 (mul9 x m) (mul9 y m) := by
  decide +kernel
private lemma mul9_inv9_cancel : ∀ d u : J9, d ≠ 0 → mul9 d (mul9 (inv9 d) u) = u := by
  decide
private lemma mul9_right_cancel : ∀ d m1 m2 : J9, m1 ≠ m2 → mul9 d m1 = mul9 d m2 → d = 0 := by
  decide +kernel
private lemma solveInter_spec : ∀ m1 m2 d : J9, m1 ≠ m2 →
    sub9 (mul9 (solveInter m1 m2 d) m1) (mul9 (solveInter m1 m2 d) m2) = d := by
  decide +kernel

private lemma add9_sub_eq : ∀ a b c d : J9, add9 a b = add9 c d → sub9 a c = sub9 d b := by
  intro a b c d h
  apply add9_left_cancel (add9 c b)
  calc
    add9 (add9 c b) (sub9 a c) = add9 (add9 b c) (sub9 a c) := by rw [add9_comm c b]
    _ = add9 b (add9 c (sub9 a c)) := add9_assoc b c (sub9 a c)
    _ = add9 b a := by rw [add9_sub9 c a]
    _ = add9 a b := add9_comm b a
    _ = add9 c d := h
    _ = add9 c (add9 b (sub9 d b)) := by rw [add9_sub9 b d]
    _ = add9 (add9 c b) (sub9 d b) := (add9_assoc c b (sub9 d b)).symm

private lemma add9_of_sub_eq : ∀ a b c d : J9, sub9 a c = sub9 d b → add9 a b = add9 c d := by
  intro a b c d h
  calc
    add9 a b = add9 (add9 c (sub9 a c)) b := by rw [add9_sub9 c a]
    _ = add9 c (add9 (sub9 d b) b) := by rw [h, add9_assoc]
    _ = add9 c d := by rw [sub9_add9 d b]

private lemma inter_uniq : ∀ m1 m2 x1 x2 : J9, m1 ≠ m2 →
    sub9 (mul9 x1 m1) (mul9 x1 m2) = sub9 (mul9 x2 m1) (mul9 x2 m2) → x1 = x2 := by
  intro m1 m2 x1 x2 hm h
  have h1 : add9 (mul9 x1 m1) (mul9 x2 m2) = add9 (mul9 x1 m2) (mul9 x2 m1) :=
    add9_of_sub_eq _ _ _ _ h
  have h2 : add9 (mul9 x1 m1) (mul9 x2 m2) = add9 (mul9 x2 m1) (mul9 x1 m2) :=
    h1.trans (add9_comm _ _)
  have h3 : sub9 (mul9 x1 m1) (mul9 x2 m1) = sub9 (mul9 x1 m2) (mul9 x2 m2) :=
    add9_sub_eq _ _ _ _ h2
  rw [← mul9_sub9_left, ← mul9_sub9_left] at h3
  exact sub9_eq_zero x1 x2 (mul9_right_cancel (sub9 x1 x2) m1 m2 hm h3)

private lemma solveSlope_spec : ∀ x1 y1 x2 y2 : J9, x1 ≠ x2 →
    let m := mul9 (inv9 (sub9 x2 x1)) (sub9 y2 y1)
    let b := sub9 y1 (mul9 x1 m)
    add9 (mul9 x1 m) b = y1 ∧ add9 (mul9 x2 m) b = y2 := by
  intro x1 y1 x2 y2 hx
  dsimp only
  set m := mul9 (inv9 (sub9 x2 x1)) (sub9 y2 y1)
  have hdx : sub9 x2 x1 ≠ 0 := fun h => hx (sub9_eq_zero x2 x1 h).symm
  refine ⟨add9_sub9 _ _, ?_⟩
  have hx2 : x2 = add9 (sub9 x2 x1) x1 := (sub9_add9 x2 x1).symm
  conv_lhs => rw [hx2, mul9_add9_left]
  rw [show mul9 (sub9 x2 x1) m = sub9 y2 y1 from mul9_inv9_cancel _ _ hdx,
    add9_assoc, add9_sub9, sub9_add9]

private lemma solveInter_eq : ∀ m1 m2 b1 b2 : J9, m1 ≠ m2 →
    let x := solveInter m1 m2 (sub9 b2 b1)
    add9 (mul9 x m1) b1 = add9 (mul9 x m2) b2 := by
  intro m1 m2 b1 b2 hm
  exact add9_of_sub_eq _ _ _ _ (solveInter_spec m1 m2 (sub9 b2 b1) hm)

private inductive Pt : Type
  | aff (x y : J9)
  | inf (m : J9)
  | vinf
  deriving DecidableEq

private inductive Ln : Type
  | slope (m b : J9)
  | vert (c : J9)
  | linfty
  deriving DecidableEq

private def ptEquiv : Pt ≃ (J9 × J9) ⊕ J9 ⊕ Unit where
  toFun
    | .aff x y => Sum.inl (x, y)
    | .inf m => Sum.inr (Sum.inl m)
    | .vinf => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (x, y) => .aff x y
    | Sum.inr (Sum.inl m) => .inf m
    | Sum.inr (Sum.inr ()) => .vinf
  left_inv p := by cases p <;> rfl
  right_inv s := by rcases s with ⟨x, y⟩ | m | ⟨⟩ <;> rfl

private def lnEquiv : Ln ≃ (J9 × J9) ⊕ J9 ⊕ Unit where
  toFun
    | .slope m b => Sum.inl (m, b)
    | .vert c => Sum.inr (Sum.inl c)
    | .linfty => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (m, b) => .slope m b
    | Sum.inr (Sum.inl c) => .vert c
    | Sum.inr (Sum.inr ()) => .linfty
  left_inv l := by cases l <;> rfl
  right_inv s := by rcases s with ⟨m, b⟩ | c | ⟨⟩ <;> rfl

private instance : Fintype Pt := Fintype.ofEquiv _ ptEquiv.symm
private instance : Fintype Ln := Fintype.ofEquiv _ lnEquiv.symm

private def incB : Pt → Ln → Bool
  | .aff x y, .slope m b => add9 (mul9 x m) b == y
  | .aff x _, .vert c => x == c
  | .aff _ _, .linfty => false
  | .inf m, .slope m' _ => m == m'
  | .inf _, .vert _ => false
  | .inf _, .linfty => true
  | .vinf, .slope _ _ => false
  | .vinf, .vert _ => true
  | .vinf, .linfty => true

private instance : Membership Pt Ln := ⟨fun l p => incB p l = true⟩

private instance (p : Pt) (l : Ln) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (incB p l = true))

private def mkLineB : Pt → Pt → Ln
  | .aff x1 y1, .aff x2 y2 =>
    if x1 = x2 then .vert x1
    else
      let m := mul9 (inv9 (sub9 x2 x1)) (sub9 y2 y1)
      .slope m (sub9 y1 (mul9 x1 m))
  | .aff x y, .inf m => .slope m (sub9 y (mul9 x m))
  | .inf m, .aff x y => .slope m (sub9 y (mul9 x m))
  | .aff x _, .vinf => .vert x
  | .vinf, .aff x _ => .vert x
  | _, _ => .linfty

private def mkPointB : Ln → Ln → Pt
  | .slope m1 b1, .slope m2 b2 =>
    if m1 = m2 then .inf m1
    else
      let x := solveInter m1 m2 (sub9 b2 b1)
      .aff x (add9 (mul9 x m1) b1)
  | .slope m b, .vert c => .aff c (add9 (mul9 c m) b)
  | .vert c, .slope m b => .aff c (add9 (mul9 c m) b)
  | .slope m _, .linfty => .inf m
  | .linfty, .slope m _ => .inf m
  | _, _ => .vinf

private lemma hall_eq_or_eq {p1 p2 : Pt} {l1 l2 : Ln}
    (h11 : p1 ∈ l1) (h21 : p2 ∈ l1) (h12 : p1 ∈ l2) (h22 : p2 ∈ l2) :
    p1 = p2 ∨ l1 = l2 := by
  by_cases hl : l1 = l2
  · exact Or.inr hl
  · left
    have hmem : ∀ p : Pt, p ∈ l1 → p ∈ l2 → p = mkPointB l1 l2 := by
      intro p hp1 hp2
      cases l1 with
      | slope m1 b1 =>
        cases l2 with
        | slope m2 b2 =>
          by_cases hm : m1 = m2
          · subst hm
            have hb : b1 ≠ b2 := fun h => hl (by rw [h])
            cases p with
            | aff x y =>
              have e1 : add9 (mul9 x m1) b1 = y := by simpa [Membership.mem, incB] using hp1
              have e2 : add9 (mul9 x m1) b2 = y := by simpa [Membership.mem, incB] using hp2
              exact (hb (add9_left_cancel _ _ _ (e1.trans e2.symm))).elim
            | inf m =>
              have hm' : m = m1 := by simpa [Membership.mem, incB] using hp1
              subst hm'
              simp [mkPointB]
            | vinf => simp [Membership.mem, incB] at hp1
          · cases p with
            | aff x y =>
              have e1 : add9 (mul9 x m1) b1 = y := by simpa [Membership.mem, incB] using hp1
              have e2 : add9 (mul9 x m2) b2 = y := by simpa [Membership.mem, incB] using hp2
              have hsol := solveInter_eq m1 m2 b1 b2 hm
              have hs1 := add9_sub_eq _ _ _ _ (e1.trans e2.symm)
              have hs2 := add9_sub_eq _ _ _ _ hsol
              have hx : x = solveInter m1 m2 (sub9 b2 b1) := inter_uniq m1 m2 _ _ hm (hs1.trans hs2.symm)
              simp only [mkPointB, hm, ↓reduceIte]
              rw [← hx, e1]
            | inf m =>
              have e1 : m = m1 := by simpa [Membership.mem, incB] using hp1
              have e2 : m = m2 := by simpa [Membership.mem, incB] using hp2
              exact (hm (e1.symm.trans e2)).elim
            | vinf => simp [Membership.mem, incB] at hp1
        | vert c =>
          cases p with
          | aff x y =>
            have e1 : add9 (mul9 x m1) b1 = y := by simpa [Membership.mem, incB] using hp1
            have e2 : x = c := by simpa [Membership.mem, incB] using hp2
            subst e2
            simp [mkPointB, e1]
          | inf _ => simp [Membership.mem, incB] at hp2
          | vinf => simp [Membership.mem, incB] at hp1
        | linfty =>
          cases p with
          | aff _ _ => simp [Membership.mem, incB] at hp2
          | inf m =>
            have e1 : m = m1 := by simpa [Membership.mem, incB] using hp1
            subst e1; rfl
          | vinf => simp [Membership.mem, incB] at hp1
      | vert c1 =>
        cases l2 with
        | slope m2 b2 =>
          cases p with
          | aff x y =>
            have e1 : x = c1 := by simpa [Membership.mem, incB] using hp1
            have e2 : add9 (mul9 x m2) b2 = y := by simpa [Membership.mem, incB] using hp2
            subst e1
            simp [mkPointB, e2]
          | inf _ => simp [Membership.mem, incB] at hp1
          | vinf => simp [Membership.mem, incB] at hp2
        | vert c2 =>
          have hc : c1 ≠ c2 := fun h => hl (by rw [h])
          cases p with
          | aff x y =>
            have e1 : x = c1 := by simpa [Membership.mem, incB] using hp1
            have e2 : x = c2 := by simpa [Membership.mem, incB] using hp2
            exact (hc (e1.symm.trans e2)).elim
          | inf _ => simp [Membership.mem, incB] at hp1
          | vinf => rfl
        | linfty =>
          cases p with
          | aff _ _ => simp [Membership.mem, incB] at hp2
          | inf _ => simp [Membership.mem, incB] at hp1
          | vinf => rfl
      | linfty =>
        cases l2 with
        | slope m2 b2 =>
          cases p with
          | aff _ _ => simp [Membership.mem, incB] at hp1
          | inf m =>
            have e2 : m = m2 := by simpa [Membership.mem, incB] using hp2
            subst e2; rfl
          | vinf => simp [Membership.mem, incB] at hp2
        | vert c2 =>
          cases p with
          | aff _ _ => simp [Membership.mem, incB] at hp1
          | inf _ => simp [Membership.mem, incB] at hp2
          | vinf => rfl
        | linfty => exact (hl rfl).elim
    exact (hmem p1 h11 h12).trans (hmem p2 h21 h22).symm

private lemma mkLineB_mem {p1 p2 : Pt} (h : p1 ≠ p2) :
    p1 ∈ mkLineB p1 p2 ∧ p2 ∈ mkLineB p1 p2 := by
  cases p1 with
  | aff x1 y1 =>
    cases p2 with
    | aff x2 y2 =>
      by_cases hx : x1 = x2
      · subst hx; simp [mkLineB, Membership.mem, incB]
      · simp only [mkLineB, hx, ↓reduceIte, Membership.mem, incB, beq_iff_eq]
        exact solveSlope_spec x1 y1 x2 y2 hx
    | inf m =>
      simp only [mkLineB, Membership.mem, incB, beq_iff_eq]
      exact ⟨add9_sub9 _ _, trivial⟩
    | vinf =>
      simp [mkLineB, Membership.mem, incB]
  | inf m1 =>
    cases p2 with
    | aff x2 y2 =>
      simp only [mkLineB, Membership.mem, incB, beq_iff_eq]
      exact ⟨trivial, add9_sub9 _ _⟩
    | inf m2 => simp [mkLineB, Membership.mem, incB]
    | vinf => simp [mkLineB, Membership.mem, incB]
  | vinf =>
    cases p2 with
    | aff x2 y2 => simp [mkLineB, Membership.mem, incB]
    | inf m2 => simp [mkLineB, Membership.mem, incB]
    | vinf => exact (h rfl).elim

private lemma mkPointB_mem {l1 l2 : Ln} (h : l1 ≠ l2) :
    mkPointB l1 l2 ∈ l1 ∧ mkPointB l1 l2 ∈ l2 := by
  cases l1 with
  | slope m1 b1 =>
    cases l2 with
    | slope m2 b2 =>
      by_cases hm : m1 = m2
      · subst hm; simp [mkPointB, Membership.mem, incB]
      · simp only [mkPointB, hm, ↓reduceIte, Membership.mem, incB, beq_iff_eq]
        exact ⟨trivial, (solveInter_eq m1 m2 b1 b2 hm).symm⟩
    | vert c => simp [mkPointB, Membership.mem, incB]
    | linfty => simp [mkPointB, Membership.mem, incB]
  | vert c1 =>
    cases l2 with
    | slope m2 b2 => simp [mkPointB, Membership.mem, incB]
    | vert c2 => simp [mkPointB, Membership.mem, incB]
    | linfty => simp [mkPointB, Membership.mem, incB]
  | linfty =>
    cases l2 with
    | slope m2 b2 => simp [mkPointB, Membership.mem, incB]
    | vert c2 => simp [mkPointB, Membership.mem, incB]
    | linfty => exact (h rfl).elim

private instance : Configuration.ProjectivePlane Pt Ln where
  exists_point l := by
    cases l with
    | slope m b => exact ⟨.vinf, by simp [Membership.mem, incB]⟩
    | vert c => exact ⟨.inf 0, by simp [Membership.mem, incB]⟩
    | linfty => exact ⟨.aff 0 0, by simp [Membership.mem, incB]⟩
  exists_line p := by
    cases p with
    | aff x y => exact ⟨.linfty, by simp [Membership.mem, incB]⟩
    | inf m => exact ⟨.vert 0, by simp [Membership.mem, incB]⟩
    | vinf => exact ⟨.slope 0 0, by simp [Membership.mem, incB]⟩
  eq_or_eq := @hall_eq_or_eq
  mkPoint {l1 l2} _ := mkPointB l1 l2
  mkPoint_ax {l1 l2} h := mkPointB_mem h
  mkLine {p1 p2} _ := mkLineB p1 p2
  mkLine_ax {p1 p2} h := mkLineB_mem h
  exists_config :=
    ⟨.aff 0 0, .aff 1 1, .aff 1 0, .slope 0 2, .vert 1, .slope 0 1, by decide⟩

private lemma eq_mkLineB {p1 p2 : Pt} {l : Ln} (hne : p1 ≠ p2) (h1 : p1 ∈ l) (h2 : p2 ∈ l) :
    l = mkLineB p1 p2 :=
  (hall_eq_or_eq h1 h2 (mkLineB_mem hne).1 (mkLineB_mem hne).2).resolve_left hne

private lemma eq_mkPointB {l1 l2 : Ln} {p : Pt} (hne : l1 ≠ l2) (h1 : p ∈ l1) (h2 : p ∈ l2) :
    p = mkPointB l1 l2 :=
  (hall_eq_or_eq h1 (mkPointB_mem hne).1 h2 (mkPointB_mem hne).2).resolve_right hne

private lemma hall_failsDesargues :
    OMA.S_mo_427957.failsDesargues (fun (p : Pt) (l : Ln) => p ∈ l) := by
  let a : Fin 3 ↪ Pt :=
    ⟨![Pt.aff 0 1, Pt.aff 1 0, Pt.aff 1 1], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
  let b : Fin 3 ↪ Pt :=
    ⟨![Pt.aff 0 2, Pt.aff 3 0, Pt.aff 2 2], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
  let s : Fin 3 ↪ Ln :=
    ⟨![Ln.vert 1, Ln.slope 0 1, Ln.slope 2 1], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
  let t : Fin 3 ↪ Ln :=
    ⟨![Ln.slope 8 7, Ln.slope 0 2, Ln.slope 6 2], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
  let c : Fin 3 ↪ Ln :=
    ⟨![Ln.vert 0, Ln.slope 0 0, Ln.slope 1 0], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
  let d : Fin 3 ↪ Pt :=
    ⟨![Pt.aff 1 3, Pt.inf 0, Pt.aff 4 6], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
  refine ⟨a, b, s, t, c, Pt.aff 0 0, d, ?_, ?_, ?_, ?_⟩
  · dsimp only [a, s]; decide
  · dsimp only [b, t]; decide
  · dsimp only [a, b, s, t, c, d]; decide
  · rintro ⟨l, hl⟩
    have hl_eq : l = mkLineB (d 0) (d 1) :=
      eq_mkLineB (by dsimp only [d]; decide) (hl 0) (hl 1)
    have h2 : d 2 ∈ mkLineB (d 0) (d 1) := hl_eq ▸ hl 2
    exact (by dsimp only [d]; decide : ¬ (d 2 ∈ mkLineB (d 0) (d 1))) h2

/- ## Elation invariant distinguishing `Pt.inf 0` from `Pt.aff 0 0` -/

private def HasElation {P : Type} (L : Type) [Membership P L] (p : P) : Prop :=
  ∃ (l : L) (e : Equiv.Perm P) (f : Equiv.Perm L),
    p ∈ l ∧
    (∀ q m, q ∈ m ↔ e q ∈ f m) ∧
    e ≠ 1 ∧
    (∀ q, q ∈ l → e q = q) ∧
    (∀ m, p ∈ m → f m = m)

private lemma hasElation_of_auto {P L : Type} [Membership P L] {p : P}
    (e0 : Equiv.Perm P) (f0 : Equiv.Perm L)
    (hauto : ∀ q m, q ∈ m ↔ e0 q ∈ f0 m) (h : HasElation L p) :
    HasElation L (e0 p) := by
  obtain ⟨l, e, f, hpl, hef, hne, hfixP, hfixL⟩ := h
  refine ⟨f0 l, e0 * e * e0⁻¹, f0 * f * f0⁻¹, (hauto p l).mp hpl, ?_, ?_, ?_, ?_⟩
  · intro q m
    have h1 := hauto (e0.symm q) (f0.symm m)
    have h2 := hef (e0.symm q) (f0.symm m)
    have h3 := hauto (e (e0.symm q)) (f (f0.symm m))
    simp only [Equiv.apply_symm_apply] at h1
    exact h1.symm.trans (h2.trans h3)
  · intro h1
    apply hne
    have h1' : e0 * e = e0 := by
      have := congrArg (· * e0) h1
      simpa [mul_assoc] using this
    exact mul_eq_left.mp h1'
  · intro q hq
    have hq' : e0.symm q ∈ l := by
      have := (hauto (e0.symm q) l).mpr
      simp only [Equiv.apply_symm_apply] at this
      exact this hq
    change e0 (e (e0.symm q)) = q
    rw [hfixP _ hq', Equiv.apply_symm_apply]
  · intro m hm
    have hm' : p ∈ f0.symm m := by
      have := (hauto p (f0.symm m)).mpr
      simp only [Equiv.apply_symm_apply] at this
      exact this hm
    change f0 (f (f0.symm m)) = m
    rw [hfixL _ hm', Equiv.apply_symm_apply]

private lemma hasElation_inf0 : HasElation Ln (Pt.inf 0) := by
  let e : Equiv.Perm Pt :=
    { toFun := fun p => match p with
        | .aff x y => .aff (add9 x 1) y
        | .inf m => .inf m
        | .vinf => .vinf
      invFun := fun p => match p with
        | .aff x y => .aff (sub9 x 1) y
        | .inf m => .inf m
        | .vinf => .vinf
      left_inv := fun p => by cases p with
        | aff x y => simp [(add9_one_sub x).1]
        | inf m => rfl
        | vinf => rfl
      right_inv := fun p => by cases p with
        | aff x y => simp [(add9_one_sub x).2]
        | inf m => rfl
        | vinf => rfl }
  let f : Equiv.Perm Ln :=
    { toFun := fun l => match l with
        | .slope m b => .slope m (sub9 b m)
        | .vert c => .vert (add9 c 1)
        | .linfty => .linfty
      invFun := fun l => match l with
        | .slope m b => .slope m (add9 b m)
        | .vert c => .vert (sub9 c 1)
        | .linfty => .linfty
      left_inv := fun l => by cases l with
        | slope m b => simp [(add9_sub9_right b m).1]
        | vert c => simp [(add9_one_sub c).1]
        | linfty => rfl
      right_inv := fun l => by cases l with
        | slope m b => simp [(add9_sub9_right b m).2]
        | vert c => simp [(add9_one_sub c).2]
        | linfty => rfl }
  refine ⟨.linfty, e, f, by decide, ?_, ?_, ?_, ?_⟩
  · intro q m
    cases q with
    | aff x y =>
      cases m with
      | slope k b =>
        simp only [e, f, Equiv.coe_fn_mk, Membership.mem, incB, beq_iff_eq]
        rw [trans_eq x k b]
      | vert c =>
        simp only [e, f, Equiv.coe_fn_mk, Membership.mem, incB, beq_iff_eq]
        constructor
        · intro h; rw [h]
        · intro h
          have := congrArg (fun z => sub9 z 1) h
          simpa [(add9_one_sub x).1, (add9_one_sub c).1] using this
      | linfty => simp [e, f, Membership.mem, incB]
    | inf m' =>
      cases m <;> simp [e, f, Membership.mem, incB]
    | vinf =>
      cases m <;> simp [e, f, Membership.mem, incB]
  · intro h1
    have h0 := congrArg (fun g : Equiv.Perm Pt => g (.aff 0 0)) h1
    have : Pt.aff 1 0 = Pt.aff 0 0 := h0
    exact (by decide : Pt.aff 1 0 ≠ Pt.aff 0 0) this
  · intro q hq
    cases q with
    | aff _ _ => simp [Membership.mem, incB] at hq
    | inf _ => rfl
    | vinf => rfl
  · intro m hm
    cases m with
    | slope k b =>
      have hk : (0 : J9) = k := by simpa [Membership.mem, incB] using hm
      subst hk
      simp [f, sub9_zero]
    | vert _ => simp [Membership.mem, incB] at hm
    | linfty => rfl

private def forcedPt (l : Ln) (q qp r : Pt) : Pt :=
  mkPointB (mkLineB (.aff 0 0) r) (mkLineB qp (mkPointB (mkLineB q r) l))

private def checkPair (l : Ln) (q qp r1 r2 : Pt) : Bool :=
  let lyq := mkLineB (.aff 0 0) q
  let r1' := forcedPt l q qp r1
  let r2' := forcedPt l q qp r2
  let w := mkPointB (mkLineB r1 r2) l
  (r1 != r2) && !incB r1 l && !incB r2 l && !incB r1 lyq && !incB r2 lyq && !incB r2' (mkLineB w r1')

private def vertQps : List Pt :=
  [.aff 2 0, .aff 3 0, .aff 4 0, .aff 5 0, .aff 6 0, .aff 7 0, .aff 8 0, .inf 0]

private def slopeQps : List Pt :=
  [.aff 0 2, .aff 0 3, .aff 0 4, .aff 0 5, .aff 0 6, .aff 0 7, .aff 0 8, .vinf]

private def witnessVert (qp : Pt) : Pt × Pt :=
  match qp with
  | .aff 2 0 => (.aff 1 1, .aff 3 1)
  | .inf 0 => (.aff 1 1, .aff 3 1)
  | _ => (.aff 1 1, .aff 2 1)

private def witnessSlope (m : J9) (qp : Pt) : Pt × Pt :=
  match m.1, qp with
  | 0, .aff 0 2 => (.aff 1 1, .aff 1 3)
  | 0, .vinf => (.aff 1 1, .aff 1 3)
  | 0, _ => (.aff 1 1, .aff 1 2)
  | 1, .aff 0 2 => (.aff 1 0, .aff 1 3)
  | 1, .vinf => (.aff 1 0, .aff 1 3)
  | 1, _ => (.aff 1 0, .aff 1 2)
  | 2, _ => (.aff 1 0, .aff 1 3)
  | 3, .aff 0 4 => (.aff 1 0, .aff 1 2)
  | 3, .aff 0 8 => (.aff 1 0, .aff 1 2)
  | 3, .vinf => (.aff 1 0, .aff 1 2)
  | 3, _ => (.aff 1 0, .aff 1 1)
  | 4, .aff 0 5 => (.aff 1 0, .aff 1 2)
  | 4, .aff 0 7 => (.aff 1 0, .aff 1 2)
  | 4, .vinf => (.aff 1 0, .aff 1 2)
  | 4, _ => (.aff 1 0, .aff 1 1)
  | 5, .aff 0 3 => (.aff 1 0, .aff 1 2)
  | 5, .aff 0 6 => (.aff 1 0, .aff 1 2)
  | 5, .vinf => (.aff 1 0, .aff 1 2)
  | 5, _ => (.aff 1 0, .aff 1 1)
  | 6, .aff 0 5 => (.aff 1 0, .aff 1 2)
  | 6, .aff 0 7 => (.aff 1 0, .aff 1 2)
  | 6, .vinf => (.aff 1 0, .aff 1 2)
  | 6, _ => (.aff 1 0, .aff 1 1)
  | 7, .aff 0 4 => (.aff 1 0, .aff 1 2)
  | 7, .aff 0 8 => (.aff 1 0, .aff 1 2)
  | 7, .vinf => (.aff 1 0, .aff 1 2)
  | 7, _ => (.aff 1 0, .aff 1 1)
  | _, .aff 0 3 => (.aff 1 0, .aff 1 2)
  | _, .aff 0 6 => (.aff 1 0, .aff 1 2)
  | _, .vinf => (.aff 1 0, .aff 1 2)
  | _, _ => (.aff 1 0, .aff 1 1)

private lemma vert_witness_ok :
    ∀ qp ∈ vertQps, let p := witnessVert qp; checkPair (.vert 0) (.aff 1 0) qp p.1 p.2 = true := by
  decide +kernel

private lemma slope_witness_ok :
    ∀ m : J9, ∀ qp ∈ slopeQps,
      let p := witnessSlope m qp; checkPair (.slope m 0) (.aff 0 1) qp p.1 p.2 = true := by
  decide +kernel

private lemma mem_vertQps {qp : Pt} (hmem : qp ∈ Ln.slope 0 0)
    (h0 : qp ≠ .aff 0 0) (h1 : qp ≠ .aff 1 0) : qp ∈ vertQps := by
  cases qp with
  | aff x y =>
    have hy : y = 0 := by
      have : add9 (mul9 x 0) 0 = y := by simpa [Membership.mem, incB] using hmem
      have hz : ∀ t : J9, add9 (mul9 t 0) 0 = 0 := by decide
      rw [hz x] at this
      exact this.symm
    subst hy
    fin_cases x
    · exact (h0 rfl).elim
    · exact (h1 rfl).elim
    all_goals decide
  | inf m =>
    have hm : m = 0 := by simpa [Membership.mem, incB] using hmem
    subst hm
    decide
  | vinf => simp [Membership.mem, incB] at hmem

private lemma mem_slopeQps {qp : Pt} (hmem : qp ∈ Ln.vert 0)
    (h0 : qp ≠ .aff 0 0) (h1 : qp ≠ .aff 0 1) : qp ∈ slopeQps := by
  cases qp with
  | aff x y =>
    have hx : x = 0 := by simpa [Membership.mem, incB] using hmem
    subst hx
    fin_cases y
    · exact (h0 rfl).elim
    · exact (h1 rfl).elim
    all_goals decide
  | inf _ => simp [Membership.mem, incB] at hmem
  | vinf => decide

private lemma elation_fix_off_axis_eq_one {l : Ln} {e : Equiv.Perm Pt} {f : Equiv.Perm Ln}
    (hy : Pt.aff 0 0 ∈ l) (hauto : ∀ p m, p ∈ m ↔ e p ∈ f m)
    (hfixP : ∀ p, p ∈ l → e p = p) (hfixL : ∀ m, Pt.aff 0 0 ∈ m → f m = m)
    {q s : Pt} (hq : q ∉ l) (hs : s ∉ l) (hs_off : s ∉ mkLineB (.aff 0 0) q)
    (heq : e q = q) : e = 1 := by
  have hfix_off : ∀ (a : Pt), a ∉ l → e a = a →
      ∀ r : Pt, r ∉ l → r ∉ mkLineB (.aff 0 0) a → e r = r := by
    intro a ha hea r hr hr_off
    have ha_ne_y : Pt.aff 0 0 ≠ a := fun h => ha (h ▸ hy)
    have hr_ne_y : Pt.aff 0 0 ≠ r := fun h => hr (h ▸ hy)
    have ha_ne_r : a ≠ r := fun h => hr_off (h ▸ (mkLineB_mem ha_ne_y).2)
    have hlar_ne_l : mkLineB a r ≠ l := fun h => ha (h ▸ (mkLineB_mem ha_ne_r).1)
    let u := mkPointB (mkLineB a r) l
    have hu_lar : u ∈ mkLineB a r := (mkPointB_mem hlar_ne_l).1
    have hu_l : u ∈ l := (mkPointB_mem hlar_ne_l).2
    have hu_ne_a : u ≠ a := fun h => ha (h ▸ hu_l)
    have hflar : f (mkLineB a r) = mkLineB a r := by
      have h1 : u ∈ f (mkLineB a r) := by
        rw [← hfixP u hu_l]; exact (hauto u _).mp hu_lar
      have h2 : a ∈ f (mkLineB a r) := by
        have h2' : e a ∈ f (mkLineB a r) := (hauto a _).mp (mkLineB_mem ha_ne_r).1
        rwa [hea] at h2'
      exact (eq_mkLineB hu_ne_a h1 h2).trans (eq_mkLineB hu_ne_a hu_lar (mkLineB_mem ha_ne_r).1).symm
    have her_lar : e r ∈ mkLineB a r := hflar ▸ (hauto r _).mp (mkLineB_mem ha_ne_r).2
    have hflyr : f (mkLineB (.aff 0 0) r) = mkLineB (.aff 0 0) r :=
      hfixL _ (mkLineB_mem hr_ne_y).1
    have her_lyr : e r ∈ mkLineB (.aff 0 0) r := hflyr ▸ (hauto r _).mp (mkLineB_mem hr_ne_y).2
    have hne_lines : mkLineB a r ≠ mkLineB (.aff 0 0) r := by
      intro hEq
      have hy_lar : Pt.aff 0 0 ∈ mkLineB a r := hEq ▸ (mkLineB_mem hr_ne_y).1
      have hEq2 : mkLineB a r = mkLineB (.aff 0 0) a :=
        eq_mkLineB ha_ne_y hy_lar (mkLineB_mem ha_ne_r).1
      exact hr_off (hEq2 ▸ (mkLineB_mem ha_ne_r).2)
    exact (hall_eq_or_eq her_lar (mkLineB_mem ha_ne_r).2 her_lyr (mkLineB_mem hr_ne_y).2).resolve_right hne_lines
  have hes : e s = s := hfix_off q hq heq s hs hs_off
  ext r
  by_cases hrl : r ∈ l
  · exact hfixP r hrl
  · by_cases hryq : r ∈ mkLineB (.aff 0 0) q
    · have hrs : r ∉ mkLineB (.aff 0 0) s := by
        intro hmem
        have hq_ne_y : Pt.aff 0 0 ≠ q := fun h => hq (h ▸ hy)
        have hs_ne_y : Pt.aff 0 0 ≠ s := fun h => hs (h ▸ hy)
        have hne : mkLineB (.aff 0 0) q ≠ mkLineB (.aff 0 0) s :=
          fun h => hs_off (h ▸ (mkLineB_mem hs_ne_y).2)
        have hry : r = .aff 0 0 :=
          (hall_eq_or_eq hryq (mkLineB_mem hq_ne_y).1 hmem (mkLineB_mem hs_ne_y).1).resolve_right hne
        exact hrl (hry ▸ hy)
      exact hfix_off s hs hes r hrl hrs
    · exact hfix_off q hq heq r hrl hryq

private lemma elation_pair_contradiction {l : Ln} {e : Equiv.Perm Pt} {f : Equiv.Perm Ln}
    (hy : Pt.aff 0 0 ∈ l) (hauto : ∀ p m, p ∈ m ↔ e p ∈ f m)
    (hfixP : ∀ p, p ∈ l → e p = p) (hfixL : ∀ m, Pt.aff 0 0 ∈ m → f m = m)
    {q r1 r2 : Pt} (hq : q ∉ l) (hchk : checkPair l q (e q) r1 r2 = true) : False := by
  have hnotl : ∀ p : Pt, p ∉ l → e p ∉ l := by
    intro p hp hep
    have heep : e (e p) = e p := hfixP (e p) hep
    exact hp (e.injective heep ▸ hep)
  have hqp_notl : e q ∉ l := hnotl q hq
  have hbool : r1 ≠ r2 ∧ r1 ∉ l ∧ r2 ∉ l ∧ r1 ∉ mkLineB (.aff 0 0) q ∧ r2 ∉ mkLineB (.aff 0 0) q ∧
      forcedPt l q (e q) r2 ∉ mkLineB (mkPointB (mkLineB r1 r2) l) (forcedPt l q (e q) r1) := by
    unfold checkPair at hchk
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hchk
    refine ⟨hchk.1.1.1.1.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; simp [Membership.mem, hchk.1.1.1.1.2] at h
    · intro h; simp [Membership.mem, hchk.1.1.1.2] at h
    · intro h; simp [Membership.mem, hchk.1.1.2] at h
    · intro h; simp [Membership.mem, hchk.1.2] at h
    · intro h; simp [Membership.mem, hchk.2] at h
  rcases hbool with ⟨hr12, hr1l, hr2l, hr1yq, hr2yq, hfail⟩
  have hforced : ∀ r : Pt, r ∉ l → r ∉ mkLineB (.aff 0 0) q → e r = forcedPt l q (e q) r := by
    intro r hrl hryq
    have hq_ne_y : Pt.aff 0 0 ≠ q := fun h => hq (h ▸ hy)
    have hr_ne_y : Pt.aff 0 0 ≠ r := fun h => hrl (h ▸ hy)
    have hq_ne_r : q ≠ r := fun h => hryq (h ▸ (mkLineB_mem hq_ne_y).2)
    have hlqr_ne_l : mkLineB q r ≠ l := fun h => hq (h ▸ (mkLineB_mem hq_ne_r).1)
    let u := mkPointB (mkLineB q r) l
    have hu_lqr : u ∈ mkLineB q r := (mkPointB_mem hlqr_ne_l).1
    have hu_l : u ∈ l := (mkPointB_mem hlqr_ne_l).2
    have hqp_ne_u : e q ≠ u := fun h => hqp_notl (h ▸ hu_l)
    have hflqr : f (mkLineB q r) = mkLineB (e q) u := by
      have h1 : e q ∈ f (mkLineB q r) := (hauto q _).mp (mkLineB_mem hq_ne_r).1
      have h2 : u ∈ f (mkLineB q r) := by rw [← hfixP u hu_l]; exact (hauto u _).mp hu_lqr
      exact eq_mkLineB hqp_ne_u h1 h2
    have her_qpu : e r ∈ mkLineB (e q) u := hflqr ▸ (hauto r _).mp (mkLineB_mem hq_ne_r).2
    have hflyr : f (mkLineB (.aff 0 0) r) = mkLineB (.aff 0 0) r := hfixL _ (mkLineB_mem hr_ne_y).1
    have her_lyr : e r ∈ mkLineB (.aff 0 0) r := hflyr ▸ (hauto r _).mp (mkLineB_mem hr_ne_y).2
    have hne_lines : mkLineB (.aff 0 0) r ≠ mkLineB (e q) u := by
      intro hEq
      have hy_qpu : Pt.aff 0 0 ∈ mkLineB (e q) u := hEq ▸ (mkLineB_mem hr_ne_y).1
      have hqpu_ne_l : mkLineB (e q) u ≠ l := fun h => hqp_notl (h ▸ (mkLineB_mem hqp_ne_u).1)
      have hyu : Pt.aff 0 0 = u :=
        (hall_eq_or_eq hy hu_l hy_qpu (mkLineB_mem hqp_ne_u).2).resolve_right hqpu_ne_l.symm
      have hy_lqr : Pt.aff 0 0 ∈ mkLineB q r := hyu ▸ hu_lqr
      have hEq2 : mkLineB q r = mkLineB (.aff 0 0) q :=
        eq_mkLineB hq_ne_y hy_lqr (mkLineB_mem hq_ne_r).1
      exact hryq (hEq2 ▸ (mkLineB_mem hq_ne_r).2)
    exact eq_mkPointB hne_lines her_lyr her_qpu
  have he1 : e r1 = forcedPt l q (e q) r1 := hforced r1 hr1l hr1yq
  have he2 : e r2 = forcedPt l q (e q) r2 := hforced r2 hr2l hr2yq
  have hmr_ne_l : mkLineB r1 r2 ≠ l := fun h => hr1l (h ▸ (mkLineB_mem hr12).1)
  let w := mkPointB (mkLineB r1 r2) l
  have hw_m : w ∈ mkLineB r1 r2 := (mkPointB_mem hmr_ne_l).1
  have hw_l : w ∈ l := (mkPointB_mem hmr_ne_l).2
  have hw_ne_r1' : w ≠ forcedPt l q (e q) r1 := by
    intro h
    have her1_l : e r1 ∈ l := by rw [he1, ← h]; exact hw_l
    exact hnotl r1 hr1l her1_l
  have hfm : f (mkLineB r1 r2) = mkLineB w (forcedPt l q (e q) r1) := by
    have h1 : w ∈ f (mkLineB r1 r2) := by rw [← hfixP w hw_l]; exact (hauto w _).mp hw_m
    have h2 : forcedPt l q (e q) r1 ∈ f (mkLineB r1 r2) :=
      he1 ▸ (hauto r1 _).mp (mkLineB_mem hr12).1
    exact eq_mkLineB hw_ne_r1' h1 h2
  have her2_in : forcedPt l q (e q) r2 ∈ mkLineB w (forcedPt l q (e q) r1) :=
    hfm ▸ he2 ▸ (hauto r2 _).mp (mkLineB_mem hr12).2
  exact hfail her2_in

private lemma not_hasElation_aff00 : ¬ HasElation Ln (Pt.aff 0 0) := by
  rintro ⟨l, e, f, hy, hauto, hne, hfixP, hfixL⟩
  cases l with
  | linfty => simp [Membership.mem, incB] at hy
  | vert c =>
    have hc : c = 0 := Eq.symm (by simpa [Membership.mem, incB] using hy)
    subst hc
    have hq_notl : Pt.aff 1 0 ∉ Ln.vert 0 := by decide
    have hqp_ne_q : e (.aff 1 0) ≠ .aff 1 0 := fun heq =>
      hne (elation_fix_off_axis_eq_one hy hauto hfixP hfixL hq_notl
        (s := .aff 1 1) (by decide) (by decide) heq)
    have hqp_ne_y : e (.aff 1 0) ≠ .aff 0 0 := fun heq =>
      (by decide : Pt.aff 1 0 ≠ .aff 0 0) (e.injective (heq.trans (hfixP (.aff 0 0) hy).symm))
    have hqp_mem : e (.aff 1 0) ∈ Ln.slope 0 0 := by
      have hfix0 : f (.slope 0 0) = .slope 0 0 := hfixL _ (by decide)
      exact hfix0 ▸ (hauto (.aff 1 0) (.slope 0 0)).mp (by decide)
    have hmem := mem_vertQps hqp_mem hqp_ne_y hqp_ne_q
    have hchk := vert_witness_ok (e (.aff 1 0)) hmem
    exact elation_pair_contradiction hy hauto hfixP hfixL hq_notl hchk
  | slope m b =>
    have hb : b = 0 := by
      have : add9 (mul9 0 m) b = 0 := by simpa [Membership.mem, incB] using hy
      rwa [mul9_zero_left, add9_zero_left] at this
    subst hb
    have hq_notl : Pt.aff 0 1 ∉ Ln.slope m 0 := by
      simp only [Membership.mem, incB, beq_iff_eq, mul9_zero_left, add9_zero_left]
      decide
    have hs_notl : Pt.aff 1 (add9 (mul9 1 m) 1) ∉ Ln.slope m 0 := by
      simp only [Membership.mem, incB, beq_iff_eq]
      have : ∀ t : J9, add9 (mul9 1 t) 0 ≠ add9 (mul9 1 t) 1 := by decide
      exact this m
    have hs_off : Pt.aff 1 (add9 (mul9 1 m) 1) ∉ mkLineB (.aff 0 0) (.aff 0 1) := by
      simp [mkLineB, Membership.mem, incB]
    have hqp_ne_q : e (.aff 0 1) ≠ .aff 0 1 := fun heq =>
      hne (elation_fix_off_axis_eq_one hy hauto hfixP hfixL hq_notl hs_notl hs_off heq)
    have hqp_ne_y : e (.aff 0 1) ≠ .aff 0 0 := fun heq =>
      (by decide : Pt.aff 0 1 ≠ .aff 0 0) (e.injective (heq.trans (hfixP (.aff 0 0) hy).symm))
    have hqp_mem : e (.aff 0 1) ∈ Ln.vert 0 := by
      have hfix0 : f (.vert 0) = .vert 0 := hfixL _ (by decide)
      exact hfix0 ▸ (hauto (.aff 0 1) (.vert 0)).mp (by decide)
    have hmem := mem_slopeQps hqp_mem hqp_ne_y hqp_ne_q
    have hchk := slope_witness_ok m (e (.aff 0 1)) hmem
    exact elation_pair_contradiction hy hauto hfixP hfixL hq_notl hchk

end OMA.Proof_mo_427957

theorem OMA.solution : type_of% @OMA.S_mo_427957.main := by
  intro n hn1 hn3 hall
  interval_cases n
  · let a : Fin 1 ↪ OMA.Proof_mo_427957.Pt :=
      ⟨![.inf 0], by intro i j _; exact Subsingleton.elim i j⟩
    let b : Fin 1 ↪ OMA.Proof_mo_427957.Pt :=
      ⟨![.aff 0 0], by intro i j _; exact Subsingleton.elim i j⟩
    have ha : OMA.S_mo_427957.noThreeCollinear (fun (p : OMA.Proof_mo_427957.Pt) (l : OMA.Proof_mo_427957.Ln) => p ∈ l) a := by
      intro _ i j _ hij; exact (hij (Subsingleton.elim i j)).elim
    have hb : OMA.S_mo_427957.noThreeCollinear (fun (p : OMA.Proof_mo_427957.Pt) (l : OMA.Proof_mo_427957.Ln) => p ∈ l) b := by
      intro _ i j _ hij; exact (hij (Subsingleton.elim i j)).elim
    obtain ⟨e, f, hauto, hab⟩ := hall OMA.Proof_mo_427957.Pt OMA.Proof_mo_427957.Ln
      OMA.Proof_mo_427957.hall_failsDesargues a b ha hb
    have he0 : e (.inf 0) = .aff 0 0 := hab 0
    exact OMA.Proof_mo_427957.not_hasElation_aff00
      (he0 ▸ OMA.Proof_mo_427957.hasElation_of_auto e f hauto OMA.Proof_mo_427957.hasElation_inf0)
  · let a : Fin 2 ↪ OMA.Proof_mo_427957.Pt :=
      ⟨![.inf 0, .inf 1], by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩
    let b : Fin 2 ↪ OMA.Proof_mo_427957.Pt :=
      ⟨![.aff 0 0, .aff 1 0], by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩
    have ha : OMA.S_mo_427957.noThreeCollinear (fun (p : OMA.Proof_mo_427957.Pt) (l : OMA.Proof_mo_427957.Ln) => p ∈ l) a := by
      intro _ i j k hij hjk hik; omega
    have hb : OMA.S_mo_427957.noThreeCollinear (fun (p : OMA.Proof_mo_427957.Pt) (l : OMA.Proof_mo_427957.Ln) => p ∈ l) b := by
      intro _ i j k hij hjk hik; omega
    obtain ⟨e, f, hauto, hab⟩ := hall OMA.Proof_mo_427957.Pt OMA.Proof_mo_427957.Ln
      OMA.Proof_mo_427957.hall_failsDesargues a b ha hb
    have he0 : e (.inf 0) = .aff 0 0 := hab 0
    exact OMA.Proof_mo_427957.not_hasElation_aff00
      (he0 ▸ OMA.Proof_mo_427957.hasElation_of_auto e f hauto OMA.Proof_mo_427957.hasElation_inf0)
  · let a : Fin 3 ↪ OMA.Proof_mo_427957.Pt :=
      ⟨![.inf 0, .inf 1, .aff 0 0], by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩
    let b : Fin 3 ↪ OMA.Proof_mo_427957.Pt :=
      ⟨![.aff 0 0, .aff 1 0, .aff 0 1], by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩
    have hfin3 : ∀ {P : Fin 3 → Prop} {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k →
        P i → P j → P k → P 0 ∧ P 1 ∧ P 2 := by
      intro P i j k hij hjk hik hi hj hk
      have hcov : ∀ t : Fin 3, t = i ∨ t = j ∨ t = k := fun t => by
        have hval : t.val = i.val ∨ t.val = j.val ∨ t.val = k.val := by
          have := i.isLt; have := j.isLt; have := k.isLt; have := t.isLt
          have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hjk; have := Fin.val_ne_of_ne hik
          omega
        rcases hval with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      refine ⟨?_, ?_, ?_⟩
      · rcases hcov 0 with h | h | h <;> rw [h] <;> assumption
      · rcases hcov 1 with h | h | h <;> rw [h] <;> assumption
      · rcases hcov 2 with h | h | h <;> rw [h] <;> assumption
    have ha : OMA.S_mo_427957.noThreeCollinear (fun (p : OMA.Proof_mo_427957.Pt) (l : OMA.Proof_mo_427957.Ln) => p ∈ l) a := by
      intro l i j k hij hjk hik hi hj hk
      obtain ⟨h0, h1, h2⟩ := hfin3 (P := fun t => a t ∈ l) hij hjk hik hi hj hk
      have hl : l = OMA.Proof_mo_427957.mkLineB (a 0) (a 1) :=
        OMA.Proof_mo_427957.eq_mkLineB (by dsimp only [a]; decide) h0 h1
      rw [hl] at h2
      exact (by dsimp only [a]; decide : ¬ (a 2 ∈ OMA.Proof_mo_427957.mkLineB (a 0) (a 1))) h2
    have hb : OMA.S_mo_427957.noThreeCollinear (fun (p : OMA.Proof_mo_427957.Pt) (l : OMA.Proof_mo_427957.Ln) => p ∈ l) b := by
      intro l i j k hij hjk hik hi hj hk
      obtain ⟨h0, h1, h2⟩ := hfin3 (P := fun t => b t ∈ l) hij hjk hik hi hj hk
      have hl : l = OMA.Proof_mo_427957.mkLineB (b 0) (b 1) :=
        OMA.Proof_mo_427957.eq_mkLineB (by dsimp only [b]; decide) h0 h1
      rw [hl] at h2
      exact (by dsimp only [b]; decide : ¬ (b 2 ∈ OMA.Proof_mo_427957.mkLineB (b 0) (b 1))) h2
    obtain ⟨e, f, hauto, hab⟩ := hall OMA.Proof_mo_427957.Pt OMA.Proof_mo_427957.Ln
      OMA.Proof_mo_427957.hall_failsDesargues a b ha hb
    have he0 : e (.inf 0) = .aff 0 0 := hab 0
    exact OMA.Proof_mo_427957.not_hasElation_aff00
      (he0 ▸ OMA.Proof_mo_427957.hasElation_of_auto e f hauto OMA.Proof_mo_427957.hasElation_inf0)
