import OMAStatements.S_mo_194247

namespace OMA.SchreierProof

open FreeGroup

abbrev F (m : ℕ) := FreeGroup (Fin m)
abbrev W (m : ℕ) := List (Fin m × Bool)
abbrev sl (m : ℕ) : W m → W m → Prop :=
  List.Shortlex (Prod.Lex (fun a b : Fin m => a < b) (fun a b : Bool => a < b))

variable {m : ℕ} (H : Subgroup (F m))

def Same (x y : F m) : Prop := x * y⁻¹ ∈ H

lemma same_refl (x : F m) : Same H x x := by simp [Same]

lemma same_symm {x y : F m} (h : Same H x y) : Same H y x := by
  simpa only [Same, mul_inv_rev, inv_inv] using H.inv_mem h

lemma same_trans {x y z : F m} (h : Same H x y) (k : Same H y z) : Same H x z := by
  have e : (x * y⁻¹) * (y * z⁻¹) = x * z⁻¹ := by group
  rw [Same, ← e]
  exact H.mul_mem h k

lemma same_right (x y z : F m) : Same H (x * z) (y * z) ↔ Same H x y := by
  have e : (x * z) * (y * z)⁻¹ = x * y⁻¹ := by group
  simp only [Same, e]

lemma same_one {x : F m} : Same H x 1 ↔ x ∈ H := by simp [Same]

def Good (x : F m) (t : W m) : Prop :=
  Same H x (mk t) ∧ ∀ v, Same H x (mk v) → ¬ sl m v t

lemma good_congr {x y : F m} {t : W m} (h : Same H x y) : Good H x t ↔ Good H y t := by
  have e (v : W m) : Same H x (mk v) ↔ Same H y (mk v) :=
    ⟨same_trans H (same_symm H h), same_trans H h⟩
  simp only [Good, e]

lemma good_exists (x : F m) : ∃ t, Good H x t := by
  have wf : WellFounded (sl m) := List.Shortlex.wf
    (WellFounded.prod_lex (wellFounded_lt (α := Fin m)) (wellFounded_lt (α := Bool)))
  apply wf.has_min {t | Same H x (mk t)}
  refine Quot.inductionOn x ?_
  intro t
  exact ⟨t, same_refl H (mk t)⟩

lemma good_unique {x : F m} {s t : W m} (h : Good H x s) (k : Good H x t) : s = t :=
  Std.Trichotomous.trichotomous s t (k.2 _ h.1) (h.2 _ k.1)

noncomputable def rep (x : F m) : W m := Classical.choose (good_exists H x)

lemma good_rep (x : F m) : Good H x (rep H x) := Classical.choose_spec (good_exists H x)

noncomputable def R (x : F m) : F m := mk (rep H x)

lemma same_R (x : F m) : Same H x (R H x) := (good_rep H x).1

lemma R_congr {x y : F m} (h : Same H x y) : R H x = R H y := by
  unfold R
  rw [good_unique H ((good_congr H h).mp (good_rep H x)) (good_rep H y)]

lemma R_good {x : F m} {t : W m} (h : Good H x t) : R H x = mk t :=
  congrArg mk (good_unique H (good_rep H x) h)

lemma good_self {x : F m} {t : W m} (h : Good H x t) : Good H (mk t) t :=
  (good_congr H h.1).mp h

@[simp] lemma R_one : R H 1 = 1 := by
  apply R_good H (t := [])
  exact ⟨same_refl H 1, fun _ _ => List.not_shortlex_nil_right⟩

lemma lex_suffix {β : Type*} {r : β → β → Prop} {s t : List β}
    (h : List.Lex r s t) (hlen : s.length = t.length) (u : List β) :
    List.Lex r (s ++ u) (t ++ u) := by
  induction h with
  | nil => simp at hlen
  | rel h => exact .rel h
  | cons _ ih => exact .cons (ih (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen))

lemma good_prefix {s t : W m} (h : Good H (mk (s ++ t)) (s ++ t)) : Good H (mk s) s := by
  refine ⟨same_refl H _, fun v hv hlt => ?_⟩
  apply h.2 (v ++ t)
  · simpa only [← mul_mk] using (same_right H (mk s) (mk v) (mk t)).mpr hv
  · rcases List.shortlex_def.mp hlt with hlen | ⟨hlen, hl⟩
    · exact List.Shortlex.of_length_lt (by simpa only [List.length_append] using Nat.add_lt_add_right hlen t.length)
    · exact List.Shortlex.of_lex (by simp only [List.length_append, hlen]) (lex_suffix hl hlen t)

noncomputable def edge (x : F m) (i : Fin m) : F m :=
  R H x * of i * (R H (x * of i))⁻¹

lemma edge_congr {x y : F m} (h : Same H x y) (i : Fin m) : edge H x i = edge H y i := by
  rw [edge, edge, R_congr H h, R_congr H ((same_right H x y (of i)).mpr h)]

lemma mk_pos (i : Fin m) : mk [(i, true)] = of i := rfl
lemma mk_neg (i : Fin m) : mk [(i, false)] = (of i)⁻¹ := rfl
lemma mk_cons' (a : Fin m × Bool) (s : W m) : mk (a :: s) = mk [a] * mk s := rfl

variable {G : Type*} [Group G] (f : F m → G)

noncomputable def label (x : F m) (a : Fin m × Bool) : G :=
  if a.2 then f (edge H x a.1) else (f (edge H (x * (of a.1)⁻¹) a.1))⁻¹

lemma label_congr {x y : F m} (h : Same H x y) (a : Fin m × Bool) :
    label H f x a = label H f y a := by
  unfold label
  rw [edge_congr H h, edge_congr H ((same_right H x y (of a.1)⁻¹).mpr h)]

noncomputable def walk (x : F m) : W m → G
  | [] => 1
  | a :: s => label H f x a * walk (x * mk [a]) s

@[simp] lemma walk_nil (x : F m) : walk H f x [] = 1 := rfl

lemma walk_append (x : F m) (s t : W m) :
    walk H f x (s ++ t) = walk H f x s * walk H f (x * mk s) t := by
  induction s generalizing x with
  | nil => simp [← one_eq_mk]
  | cons a s ih => simp only [List.cons_append, walk, ih, mk_cons' a s, mul_assoc]

lemma walk_congr {x y : F m} (h : Same H x y) (s : W m) : walk H f x s = walk H f y s := by
  induction s generalizing x y with
  | nil => rfl
  | cons a s ih =>
    simp only [walk, label_congr H f h a, ih ((same_right H x y (mk [a])).mpr h)]

lemma walk_cancel (x : F m) (i : Fin m) (b : Bool) (t : W m) :
    walk H f x ((i, b) :: (i, !b) :: t) = walk H f x t := by
  cases b <;> simp [walk, label, mk_pos, mk_neg, mul_assoc, -mul_mk]

lemma walk_step (x : F m) (s t : W m) (h : Red.Step s t) : walk H f x s = walk H f x t := by
  cases h with
  | @not p q i b => rw [walk_append, walk_append, walk_cancel]

noncomputable def travel (x y : F m) : G := Quot.lift (walk H f x) (walk_step H f x) y

@[simp] lemma travel_mk (x : F m) (s : W m) : travel H f x (mk s) = walk H f x s := rfl

@[simp] lemma travel_one (x : F m) : travel H f x 1 = 1 := rfl

lemma travel_mul (x y z : F m) : travel H f x (y * z) = travel H f x y * travel H f (x * y) z := by
  refine Quot.inductionOn y (fun s => Quot.inductionOn z ?_)
  exact walk_append H f x s

lemma travel_congr {x y : F m} (h : Same H x y) (z : F m) :
    travel H f x z = travel H f y z := by
  refine Quot.inductionOn z ?_
  exact walk_congr H f h

lemma travel_back (x y : F m) (h : travel H f x y = 1) : travel H f (x * y) y⁻¹ = 1 := by
  have e := travel_mul H f x y y⁻¹
  simpa only [mul_inv_cancel, travel_one, h, one_mul] using e.symm

lemma edge_good {s : W m} {a : Fin m × Bool} (hs : Good H (mk s) s)
    (ht : Good H (mk (s ++ [a])) (s ++ [a])) (hf : f 1 = 1) :
    label H f (mk s) a = 1 := by
  rcases a with ⟨i,b⟩
  rw [← mul_mk] at ht
  cases b
  · rw [mk_neg] at ht
    change (f (edge H (mk s * (of i)⁻¹) i))⁻¹ = 1
    have e : mk s * (of i)⁻¹ * of i = mk s := by group
    rw [edge, e, R_good H ht, R_good H hs, ← mul_mk, mk_neg, e, mul_inv_cancel, hf, inv_one]
  · rw [mk_pos] at ht
    change f (edge H (mk s) i) = 1
    rw [edge, R_good H hs, R_good H ht, ← mul_mk, mk_pos, mul_inv_cancel, hf]

lemma travel_rep {s : W m} (hs : Good H (mk s) s) (hf : f 1 = 1) :
    travel H f 1 (mk s) = 1 := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s a ih =>
    rw [← mul_mk, travel_mul, ih (good_prefix H hs), one_mul, one_mul, travel_mk]
    simpa only [walk, walk_nil, mul_one] using edge_good H f (good_prefix H hs) hs hf

def basis : Set (F m) := {g | g ≠ 1 ∧ ∃ (t u : W m) (i : Fin m),
  Good H (mk t) t ∧ Good H (mk t * of i) u ∧ g = mk t * of i * (mk u)⁻¹}

lemma basis_le : basis H ⊆ H := by
  rintro g ⟨_, t, u, i, _, hu, rfl⟩
  exact hu.1

lemma edge_mem (x : F m) (i : Fin m) : edge H x i ∈ Subgroup.closure (basis H) := by
  by_cases h : edge H x i = 1
  · rw [h]; exact Subgroup.one_mem _
  · apply Subgroup.subset_closure
    have e : Same H (R H x * of i) (x * of i) :=
      (same_right H (R H x) x (of i)).mpr (same_symm H (same_R H x))
    exact ⟨h, rep H x, rep H (x * of i), i, good_self H (good_rep H x),
      (good_congr H e).mpr (good_rep H (x * of i)), rfl⟩

lemma walk_mem (x : F m) (s : W m) : walk H id x s ∈ Subgroup.closure (basis H) := by
  induction s generalizing x with
  | nil => exact Subgroup.one_mem _
  | cons a s ih =>
    apply Subgroup.mul_mem _ _ (ih _)
    rcases a with ⟨i,b⟩
    cases b
    · exact Subgroup.inv_mem _ (edge_mem H (x * (of i)⁻¹) i)
    · exact edge_mem H x i

lemma label_tel (x : F m) (a : Fin m × Bool) :
    label H id x a = R H x * mk [a] * (R H (x * mk [a]))⁻¹ := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [label, edge, mk_neg, mk_pos, mul_inv_rev, mul_assoc, -mul_mk]

lemma walk_tel (x : F m) (s : W m) :
    walk H id x s = R H x * mk s * (R H (x * mk s))⁻¹ := by
  induction s generalizing x with
  | nil => simp [← one_eq_mk]
  | cons a s ih =>
    rw [walk, label_tel, ih, mk_cons' a s, ← mul_assoc x]
    group

lemma closure_basis : Subgroup.closure (basis H) = H := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    exact basis_le H
  intro x
  refine Quot.inductionOn x ?_
  intro s hs
  change mk s ∈ Subgroup.closure (basis H)
  have e : R H (mk s) = 1 := (R_congr H ((same_one H).mpr hs)).trans (R_one H)
  simpa only [walk_tel, R_one, one_mul, e, inv_one, mul_one] using walk_mem H 1 s

lemma travel_basis {g : F m} (hg : g ∈ basis H) (hf : f 1 = 1) : travel H f 1 g = f g := by
  rcases hg with ⟨_, t, u, i, ht, hu, rfl⟩
  have e := travel_back H f 1 (mk u) (travel_rep H f (good_self H hu) hf)
  rw [one_mul] at e
  rw [travel_mul, travel_mul, travel_rep H f ht hf, one_mul, one_mul, one_mul,
    travel_congr H f hu.1, e, mul_one]
  change walk H f (mk t) [(i, true)] = _
  simp [walk, label, edge, R_good H ht, R_good H hu]

def zeroTravel : Subgroup (F m) where
  carrier := {x | x ∈ H ∧ travel H f 1 x = 1}
  one_mem' := ⟨H.one_mem, travel_one H f 1⟩
  mul_mem' := by
    rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨H.mul_mem hx hy, ?_⟩
    rw [travel_mul, one_mul, travel_congr H f ((same_one H).mpr hx), ex, ey, mul_one]
  inv_mem' := by
    rintro x ⟨hx, ex⟩
    refine ⟨H.inv_mem hx, ?_⟩
    have e := travel_back H f 1 x ex
    rwa [one_mul, travel_congr H f ((same_one H).mpr hx)] at e

lemma minimal_basis : Minimal (fun S : Set (F m) => Subgroup.closure S = H) (basis H) := by
  classical
  refine ⟨closure_basis H, ?_⟩
  intro S hS hsub s hs
  by_contra hn
  let f : F m → Multiplicative ℤ := fun g => if g = s then Multiplicative.ofAdd 1 else 1
  have hf : f 1 = 1 := if_neg hs.1.symm
  have hle : Subgroup.closure S ≤ zeroTravel H f := by
    rw [Subgroup.closure_le]
    intro g hg
    have hb := hsub hg
    have hgs : g ≠ s := by
      intro e
      subst g
      exact hn hg
    have hfg : f g = 1 := if_neg hgs
    exact ⟨basis_le H hb, (travel_basis H f hb hf).trans hfg⟩
  have hc : s ∈ Subgroup.closure S := by rw [hS]; exact basis_le H hs
  have hm : s ∈ zeroTravel H f := hle hc
  have he : f s = 1 := (travel_basis H f hs hf).symm.trans hm.2
  have he' := congrArg Multiplicative.toAdd he
  simp [f] at he'

end OMA.SchreierProof

theorem OMA.solution : type_of% @OMA.S_mo_194247.main := by
  intro n
  exact OMA.SchreierProof.minimal_basis (OMA.S_mo_194247.equalizer n)
