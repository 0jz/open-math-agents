import OMAStatements.S_arxiv_2302_10162

open OMA.S_arxiv_2302_10162 Polynomial

namespace OMA.Test27
abbrev T := ZMod 3 × ZMod 3 × ZMod 3
noncomputable def poly27 : (ZMod 3)[X] := X ^ 3 - X - 1
lemma poly27deg : poly27.natDegree = 3 := by
  unfold poly27
  compute_degree
  decide
lemma poly27irr : Irreducible poly27 := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [poly27deg]; decide
  · intro x
    change ¬ (X ^ 3 - X - 1 : (ZMod 3)[X]).eval x = 0
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide
instance : Fact (Irreducible poly27) := ⟨poly27irr⟩
abbrev K := AdjoinRoot poly27
noncomputable def r : K := AdjoinRoot.root poly27
lemma r3 : r^3 = r + 1 := by
  have h := AdjoinRoot.eval₂_root poly27
  change (X ^ 3 - X - 1 : (ZMod 3)[X]).eval₂ (AdjoinRoot.of poly27) r = 0 at h
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
  linear_combination h
noncomputable def bas : Module.Basis (Fin 3) (ZMod 3) K :=
  (AdjoinRoot.powerBasis poly27irr.ne_zero).basis.reindex (finCongr poly27deg)
lemma bas_eq (i : Fin 3) : bas i = r ^ i.val := by
  rw [bas, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl
def vco (a : T) : Fin 3 → ZMod 3 := ![a.1, a.2.1, a.2.2]
lemma vco_bij : Function.Bijective vco := by
  constructor
  · intro a b h
    exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
  · intro x
    refine ⟨(x 0, x 1, x 2), ?_⟩
    funext i
    fin_cases i <;> rfl
noncomputable def emb (a : T) : K := bas.equivFun.symm (vco a)
lemma emb_bij : Function.Bijective emb := bas.equivFun.symm.bijective.comp vco_bij
noncomputable instance : Fintype K := Fintype.ofEquiv T (Equiv.ofBijective emb emb_bij)
lemma cardK : Fintype.card K = 3^3 := by
  rw [← Fintype.card_congr (Equiv.ofBijective emb emb_bij)]
  decide
lemma emb_eq (a : T) : emb a = AdjoinRoot.of poly27 a.1 + AdjoinRoot.of poly27 a.2.1 * r + AdjoinRoot.of poly27 a.2.2 * r^2 := by
  rw [emb, Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
  simp [bas_eq, vco, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
@[simp] lemma emb_zero : emb (0,0,0) = 0 := by simp [emb_eq]
@[simp] lemma emb_two : emb (2,0,0) = 2 := by simp [emb_eq, map_ofNat]
lemma twoK : (2 : K) = -1 := by
  simpa only [map_ofNat, map_neg, map_one] using congrArg (AdjoinRoot.of poly27) (show (2 : ZMod 3) = -1 by decide)
lemma twoK_ne : (2 : K) ≠ 0 := by rw [twoK]; exact neg_ne_zero.mpr one_ne_zero

def plus (a b : T) : T := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def times (a b : T) : T :=
  let c := a.2.1*b.2.2+a.2.2*b.2.1
  let d := a.2.2*b.2.2
  (a.1*b.1+c,a.1*b.2.1+a.2.1*b.1+c+d,a.1*b.2.2+a.2.1*b.2.1+a.2.2*b.1+d)
def negT (a : T) : T := (-a.1,-a.2.1,-a.2.2)
def subT (a b : T) : T := plus a (negT b)
def cub (a : T) : T := times (times a a) a
def sq (a : T) : T := times a a
def curve (x y : T) : T :=
  plus (subT (sq (sq y)) (plus (cub x) x)) (sq (subT (sq y) (times (2,0,0) x)))
def rootsH (s c : T) : Finset T := Finset.univ.filter fun x => curve x (plus (times s x) c) = (0,0,0)
def rootsV (a : T) : Finset T := Finset.univ.filter fun y => curve a y = (0,0,0)
def good (a b : T) : Prop := curve a b ≠ (0,0,0) ∧ (rootsV a).card < 4 ∧ ∀ s : T, (rootsH s (subT b (times s a))).card + (if s = (0,0,0) then 1 else 0) < 4
instance (a b : T) : Decidable (good a b) := by unfold good; infer_instance
def a : T := (0,2,0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
lemma test : ∃ b : T, good a b := by decide

@[simp] lemma emb_plus (a b : T) : emb (plus a b) = emb a + emb b := by
  simp only [plus, emb_eq, map_add]
  ring
@[simp] lemma emb_neg (a : T) : emb (negT a) = -emb a := by
  simp only [negT, emb_eq, map_neg]
  ring
@[simp] lemma emb_times (a b : T) : emb (times a b) = emb a * emb b := by
  have r4 : r^4 = r^2 + r := by linear_combination r * r3
  simp only [times, emb_eq, map_add, map_mul]
  linear_combination - (AdjoinRoot.of poly27 a.2.1 * AdjoinRoot.of poly27 b.2.2 + AdjoinRoot.of poly27 a.2.2 * AdjoinRoot.of poly27 b.2.1) * r3 - (AdjoinRoot.of poly27 a.2.2 * AdjoinRoot.of poly27 b.2.2) * r4
lemma emb_curve (x y : T) : emb (curve x y) =
    emb y ^ 4 - (emb x ^ 3 + emb x) + (emb y ^ 2 - 2 * emb x) ^ 2 := by
  simp [curve, subT, sq, cub]
  ring
lemma a_not_base : emb a ^ 3 ≠ emb a := by
  intro h
  have hc : cub a = a := emb_bij.1 (by simpa [cub, pow_succ] using h)
  exact (by decide : cub a ≠ a) hc

lemma card_filter (U : T → Prop) (S : K → Prop) [DecidablePred U] [DecidablePred S]
    (h : ∀ x, U x ↔ S (emb x)) :
    (Finset.univ.filter U).card = (Finset.univ.filter S).card := by
  let e := (Equiv.ofBijective emb emb_bij).toEmbedding
  have hm : (Finset.univ.filter U).map e = Finset.univ.filter S := by
    ext x
    obtain ⟨t, rfl⟩ := emb_bij.2 x
    change e t ∈ _ ↔ e t ∈ _
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨u, hu, he⟩
      obtain rfl := e.injective he
      exact ⟨Finset.mem_univ _, (h u).mp (Finset.mem_filter.mp hu).2⟩
    · rintro ⟨_, ht⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h t).mpr ht⟩, rfl⟩
  rw [← hm, Finset.card_map]

section
variable [DecidableEq K]
lemma affine_bool (x y : T) : curve x y = (0,0,0) ↔ bks 3 (.affine (emb x) (emb y)) = true := by
  change curve x y = (0,0,0) ↔
    decide (emb y ^ 4 - (emb x ^ 3 + emb x) + (emb y ^ 2 - 2 * emb x) ^ 2 = 0) = true
  rw [decide_eq_true_eq, ← emb_curve, ← emb_zero]
  exact emb_bij.1.eq_iff.symm
lemma vertical_bool : bks 3 (Point.vertical : Point K) = false := by
  change decide ((1 : K) + 1 = 0) = false
  exact decide_eq_false (show (1 : K) + 1 ≠ 0 by simpa only [one_add_one_eq_two] using twoK_ne)
lemma infinity_bool (s : T) : (bks 3 (Point.infinity (emb s))).toNat = (if s = (0,0,0) then 1 else 0) := by
  have h : emb s ^ 4 + (emb s ^ 2) ^ 2 = 0 ↔ s = (0,0,0) := by
    constructor
    · intro hz
      have hh : (2 : K) * emb s ^ 4 = 0 := by linear_combination hz
      have hs : emb s = 0 := by
        by_contra hn
        exact (mul_ne_zero twoK_ne (pow_ne_zero _ hn)) hh
      exact emb_bij.1 (hs.trans emb_zero.symm)
    · rintro rfl
      simp
  change (decide (_ : Prop)).toNat = _
  by_cases hs : s = (0,0,0)
  · simp [hs]
  · simp [show ¬ (emb s ^ 4 + (emb s ^ 2) ^ 2 = 0) from fun hz => hs (h.mp hz), hs]

set_option maxHeartbeats 3000000 in
lemma uncovered_point (b : T) (hg : good a b) : ¬ Covered (bks 3) 4 (.affine (emb a) (emb b)) := by
  obtain ⟨_, hv, hs⟩ := hg
  rintro ⟨l, hi, hc⟩
  cases l with
  | infinity => exact hi
  | vertical x =>
    change emb a = x at hi
    subst x
    have hcard : (rootsV a).card = (Finset.univ.filter fun y => bks 3 (.affine (emb a) y)).card := by
      unfold rootsV
      exact card_filter (fun y => curve a y = (0,0,0)) (fun y => bks 3 (.affine (emb a) y) = true) (affine_bool a)
    rw [intersection, ← hcard, vertical_bool] at hc
    simp only [Bool.toNat_false, add_zero] at hc
    exact (Nat.ne_of_lt hv) hc
  | slope m c =>
    obtain ⟨s, rfl⟩ := emb_bij.2 m
    change emb b = emb s * emb a + c at hi
    have hc' : c = emb (subT b (times s a)) := by
      simp [subT, hi]
    subst c
    let d := subT b (times s a)
    have hcard : (rootsH s d).card = (Finset.univ.filter fun x => bks 3 (.affine x (emb s * x + emb d))).card := by
      unfold rootsH
      refine card_filter (fun x => curve x (plus (times s x) d) = (0,0,0))
        (fun x => bks 3 (.affine x (emb s * x + emb d)) = true) ?_
      intro x
      simpa only [emb_plus, emb_times] using affine_bool x (plus (times s x) d)
    change (Finset.univ.filter fun x => bks 3 (.affine x (emb s * x + emb d))).card + (bks 3 (.infinity (emb s))).toNat = 4 at hc
    rw [← hcard, infinity_bool] at hc
    exact (Nat.ne_of_lt (hs s)) hc
end
end OMA.Test27

open OMA.Test27

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_10162.main) := by
  classical
  intro h
  have he := (h.2.1 3 (Nat.Prime.isPrimePow (by decide : Nat.Prime 3)) (by decide : Odd (3 : ℕ)) K cardK).1
  obtain ⟨b, hb⟩ := test
  have hout : bks 3 (.affine (emb a) (emb b)) = false := by
    cases hval : bks 3 (.affine (emb a) (emb b))
    · rfl
    · exact (hb.1 ((affine_bool a b).mpr hval)).elim
  have hbase := (he _ hout).mp (uncovered_point b hb)
  exact a_not_base (of_decide_eq_true hbase).1