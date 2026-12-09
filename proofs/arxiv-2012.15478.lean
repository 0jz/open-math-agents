import OMAStatements.S_arxiv_2012_15478

-- Credit: @Oceanswave

/-!
In the quandle `Q`, the involutive actions of `a` and `b` make `exIter a b t` and `exIter b a t`
mutually inverse quandle automorphisms, and the relation `(c^a)^b = c` implies that both fix `c`
and hence commute with `exInv · c`. Applying `exInv · c` and `exIter b a t` to `b^{(ab)^t c} = a`
gives `P1 : (a^{c̄})^{(ba)^t} = b`, and commutation gives `P2 : (a^{(ba)^t})^{c̄} = b`. Thus
`b^c = a^{(ba)^t}`, which substitutes directly into `a^{(ba)^t b c} = b` to yield `P4 : b^{cbc} = b`.
Finally, applying the automorphism `exIter a b t` to `P4` gives `(a^{a^{c̄}})^c = a^{c̄}`, which by
self-distributivity simplifies to `(a^c)^a = a^{c̄}` and hence `P3 : a^{cac} = a`.
-/

open OMA.S_arxiv_2012_15478

private lemma ex_self_distrib {Q : Type} [Rack Q] (x y z : Q) :
    ex (ex x y) z = ex (ex x z) (ex y z) :=
  Shelf.self_distrib

private lemma exInv_ex {Q : Type} [Rack Q] (x y : Q) : exInv (ex x y) y = x :=
  Rack.invAct_act_eq y x

private lemma ex_exInv {Q : Type} [Rack Q] (x y : Q) : ex (exInv x y) y = x :=
  Rack.act_invAct_eq y x

private lemma exIter_succ {Q : Type} [Rack Q] (u v : Q) (t : ℕ) (x : Q) :
    exIter u v (t + 1) x = ex (ex (exIter u v t x) u) v :=
  Function.iterate_succ_apply' _ t x

private lemma exIter_succ' {Q : Type} [Rack Q] (u v : Q) (t : ℕ) (x : Q) :
    exIter u v (t + 1) x = exIter u v t (ex (ex x u) v) :=
  Function.iterate_succ_apply _ t x

private lemma exIter_map_ex {Q : Type} [Rack Q] (u v : Q) :
    ∀ (t : ℕ) (x y : Q), exIter u v t (ex x y) = ex (exIter u v t x) (exIter u v t y)
  | 0, _, _ => rfl
  | t + 1, x, y => by
    calc exIter u v (t + 1) (ex x y)
        = ex (ex (exIter u v t (ex x y)) u) v := exIter_succ u v t (ex x y)
      _ = ex (ex (ex (exIter u v t x) (exIter u v t y)) u) v := by rw [exIter_map_ex u v t x y]
      _ = ex (ex (ex (exIter u v t x) u) (ex (exIter u v t y) u)) v :=
          congrArg (fun z => ex z v) (ex_self_distrib _ _ _)
      _ = ex (ex (ex (exIter u v t x) u) v) (ex (ex (exIter u v t y) u) v) := by rw [ex_self_distrib]
      _ = ex (exIter u v (t + 1) x) (exIter u v (t + 1) y) := by rw [← exIter_succ, ← exIter_succ]

private lemma exIter_inv_left {Q : Type} [Rack Q] {a b : Q}
    (ha : ∀ x : Q, ex (ex x a) a = x) (hb : ∀ x : Q, ex (ex x b) b = x) :
    ∀ (t : ℕ) (x : Q), exIter b a t (exIter a b t x) = x
  | 0, _ => rfl
  | t + 1, x => by
    rw [exIter_succ', exIter_succ, hb, ha, exIter_inv_left ha hb t x]

private lemma exIter_fix {Q : Type} [Rack Q] {u v c : Q} (h : ex (ex c u) v = c) :
    ∀ t : ℕ, exIter u v t c = c
  | 0 => rfl
  | t + 1 => by
    rw [exIter_succ, exIter_fix h t, h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478.main := by
  intro Q _ a b c t ha hb hR1 hR2 hR3
  have hcba : ex (ex c b) a = c := by
    have hcab : ex c a = ex c b := by
      calc
        ex c a = ex (ex (ex c a) b) b := (hb (ex c a)).symm
        _ = ex c b := by rw [hR1]
    rw [← hcab, ha]
  have hc_ab : exIter a b t c = c := exIter_fix hR1 t
  have hc_ba : exIter b a t c = c := exIter_fix hcba t
  have hcomm : ∀ x : Q, exIter b a t (exInv x c) = exInv (exIter b a t x) c := by
    intro x
    have h : ex (exIter b a t (exInv x c)) c = exIter b a t x := by
      calc
        ex (exIter b a t (exInv x c)) c
          = ex (exIter b a t (exInv x c)) (exIter b a t c) := by rw [hc_ba]
        _ = exIter b a t (ex (exInv x c) c) := (exIter_map_ex b a t (exInv x c) c).symm
        _ = exIter b a t x := by rw [ex_exInv]
    rw [← h, exInv_ex]
  have h1 : exIter a b t b = exInv a c := by
    conv_rhs => rw [← hR3, exInv_ex]
  have hP1 : exIter b a t (exInv a c) = b := by
    rw [← h1, exIter_inv_left ha hb]
  have hP2 : exInv (exIter b a t a) c = b := by
    rw [← hcomm a, hP1]
  have hbc : ex b c = exIter b a t a := by
    conv_lhs => rw [← hP2, ex_exInv]
  have hP4 : ex (ex (ex b c) b) c = b := by
    rw [hbc, hR2]
  have hP3 : ex (ex (ex a c) a) c = a := by
    have h := congrArg (exIter a b t) hP4
    rw [exIter_map_ex, exIter_map_ex, hc_ab, hbc, exIter_inv_left hb ha, h1] at h
    rw [ex_self_distrib, ex_exInv] at h
    rw [h, ex_exInv]
  exact ⟨hP1, hP2, hP3, hP4⟩
