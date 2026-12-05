import OMAStatements.S_mo_263770

namespace OMA.S_mo_263770

abbrev Letter := Fin 2 × Bool
abbrev FG := FreeGroup (Fin 2)

def flip (a : Letter) : Letter := (a.1, !a.2)

@[simp] theorem flip_flip (a : Letter) : flip (flip a) = a := by
  rcases a with ⟨i, b⟩
  cases b <;> rfl

@[simp] theorem mk_nil : FreeGroup.mk ([] : List Letter) = 1 := rfl

theorem mk_append (l m : List Letter) : FreeGroup.mk (l ++ m) = FreeGroup.mk l * FreeGroup.mk m := rfl

theorem mk_cons (a : Letter) (w : List Letter) : FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := rfl

@[simp] theorem mk_flip (a : Letter) : FreeGroup.mk [flip a] = (FreeGroup.mk [a])⁻¹ := rfl

theorem mk_false (i : Fin 2) : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl

abbrev Graph (V : Type) := V → Letter → V → Prop

def SymmEdges {V : Type} (E : Graph V) : Prop :=
  ∀ ⦃x y a⦄, E x a y → E y (flip a) x

inductive Walk {V : Type} (E : Graph V) : V → List Letter → V → Prop
  | nil (x) : Walk E x [] x
  | cons {x y z a w} : E x a y → Walk E y w z → Walk E x (a :: w) z

variable {V : Type} {E : Graph V}

theorem Walk.empty {x y : V} (h : Walk E x [] y) : x = y := by cases h; rfl

theorem Walk.uncons {x z : V} {a : Letter} {l : List Letter} (h : Walk E x (a :: l) z) :
    ∃ y, E x a y ∧ Walk E y l z := by cases h with | cons e h => exact ⟨_, e, h⟩

theorem Walk.append {x y z : V} {l m : List Letter}
    (h : Walk E x l y) (k : Walk E y m z) : Walk E x (l ++ m) z := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

theorem Walk.split {x z : V} {l m : List Letter} (h : Walk E x (l ++ m) z) :
    ∃ y, Walk E x l y ∧ Walk E y m z := by
  induction l generalizing x with
  | nil => exact ⟨x, .nil _, h⟩
  | cons a l ih =>
    obtain ⟨q, e, ht⟩ := Walk.uncons h
    obtain ⟨y, h₁, h₂⟩ := ih ht
    exact ⟨y, .cons e h₁, h₂⟩

theorem Walk.rev (hs : SymmEdges E) {x y : V} {w : List Letter}
    (h : Walk E x w y) : Walk E y (FreeGroup.invRev w) x := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih =>
    rw [FreeGroup.invRev_cons]
    exact ih.append (.cons (hs e) (.nil _))

theorem Walk.reduce (hs : SymmEdges E) (hd : ∀ ⦃x y z a⦄, E x a y → E x a z → y = z)
    {x y : V} {l m : List Letter} (hr : FreeGroup.Red l m) (h : Walk E x l y) : Walk E x m y := by
  induction hr with
  | refl => exact h
  | tail _ hstep ih =>
    cases hstep
    obtain ⟨z, hp, ht⟩ := Walk.split ih
    obtain ⟨q, e, ht⟩ := Walk.uncons ht
    obtain ⟨r, e', ht⟩ := Walk.uncons ht
    rw [← hd (hs e) e'] at ht
    exact hp.append ht

def Fold (E : Graph V) (f : V → V) : Graph V :=
  fun x a y => ∃ p q, E p a q ∧ f p = x ∧ f q = y

theorem Walk.fold (f : V → V) {x y : V} {l : List Letter} (h : Walk E x l y) :
    Walk (Fold E f) (f x) l (f y) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨_, _, e, rfl, rfl⟩ ih

theorem liftWalk {f : V → V}
    (bridge : ∀ x y, f x = f y → ∃ w, Walk E x w y ∧ FreeGroup.mk w = 1 ∧ w.length ≤ 2)
    {l : List Letter} {x y : V} (h : Walk (Fold E f) (f x) l (f y)) :
    ∃ w, Walk E x w y ∧ FreeGroup.mk w = FreeGroup.mk l ∧ w.length ≤ 3 * l.length + 2 := by
  induction l generalizing x y with
  | nil => simpa using bridge x y h.empty
  | cons a l ih =>
    obtain ⟨r, ⟨p, q, epq, hp, hq⟩, ht⟩ := h.uncons
    obtain ⟨u, hu, eu, lu⟩ := bridge x p hp.symm
    rw [← hq] at ht
    obtain ⟨v, hv, ev, lv⟩ := ih ht
    refine ⟨u ++ a :: v, hu.append (.cons epq hv), ?_, ?_⟩
    · rw [mk_append, eu, one_mul, mk_cons, ev, ← mk_cons]
    · simp only [List.length_append, List.length_cons]
      omega

theorem shortWalk [DecidableEq V] (s : Finset V) {r : V} {E : Graph V} (hr : r ∈ s)
    (hs : SymmEdges E) (he : ∀ ⦃x y a⦄, E x a y → x ∈ s ∧ y ∈ s)
    (i : Fin 2) (hw : ∃ w, Walk E r w r ∧ FreeGroup.mk w = FreeGroup.of i) :
    ∃ w, Walk E r w r ∧ FreeGroup.mk w = FreeGroup.of i ∧ w.length + 1 ≤ 2 * 3 ^ (s.card - 1) := by
  induction s using Finset.strongInductionOn generalizing r E with
  | _ s ih =>
    by_cases hd : ∀ ⦃x y z a⦄, E x a y → E x a z → y = z
    · obtain ⟨w, hw, hw'⟩ := hw
      obtain ⟨m, hm, hm'⟩ := FreeGroup.Red.exact.mp hw'
      have hm'' : m = [(i, true)] := FreeGroup.Red.singleton_iff.mp hm'
      subst m
      refine ⟨_, hw.reduce hs hd hm, rfl, ?_⟩
      have hh : 0 < (3 : ℕ) ^ (s.card - 1) := by positivity
      simp only [List.length_singleton]
      omega
    · push Not at hd
      obtain ⟨x, u, v, a, eu, ev, huv⟩ := hd
      let f : V → V := fun q => if q = v then u else q
      have hf (q : V) (hq : q ∈ s) : f q ∈ s.erase v := by
        by_cases h : q = v
        · simp [f, h, huv, (he eu).2]
        · simp [f, h, hq]
      have hsymm : SymmEdges (Fold E f) := by
        rintro _ _ _ ⟨p, q, e, hp, hq⟩
        exact ⟨q, p, hs e, hq, hp⟩
      have hedge : ∀ ⦃p q a⦄, Fold E f p a q → p ∈ s.erase v ∧ q ∈ s.erase v := by
        rintro _ _ _ ⟨p, q, e, rfl, rfl⟩
        exact ⟨hf p (he e).1, hf q (he e).2⟩
      obtain ⟨l, hl, el⟩ := hw
      obtain ⟨m, hm, em, lm⟩ := ih (s.erase v) (Finset.erase_ssubset (he ev).2)
        (hf r hr) hsymm hedge ⟨l, hl.fold f, el⟩
      have twoEdges {p q : V} (ep : E x a p) (eq : E x a q) :
          ∃ w, Walk E p w q ∧ FreeGroup.mk w = 1 ∧ w.length ≤ 2 :=
        ⟨[flip a, a], .cons (hs ep) (.cons eq (.nil _)), by rw [mk_cons, mk_flip, inv_mul_cancel], le_rfl⟩
      have bridge (p q : V) (h : f p = f q) :
          ∃ w, Walk E p w q ∧ FreeGroup.mk w = 1 ∧ w.length ≤ 2 := by
        by_cases hp : p = v <;> by_cases hq : q = v
        · subst p; subst q; exact ⟨[], .nil _, rfl, by decide⟩
        · simp [f, hp, hq] at h
          subst p; subst q
          exact twoEdges ev eu
        · simp [f, hp, hq] at h
          subst q; subst p
          exact twoEdges eu ev
        · simp [f, hp, hq] at h
          subst q
          exact ⟨[], .nil _, rfl, by decide⟩
      obtain ⟨w, hw, ew, lw⟩ := liftWalk bridge hm
      refine ⟨w, hw, ew.trans em, ?_⟩
      have hc : (s.erase v).card + 1 = s.card := Finset.card_erase_add_one (he ev).2
      have hn : 0 < (s.erase v).card := Finset.card_pos.mpr ⟨f r, hf r hr⟩
      have hh : s.card - 1 = (s.erase v).card - 1 + 1 := by omega
      rw [hh, pow_succ]
      omega

def walkSubgroup (E : Graph V) (r : V) (hs : SymmEdges E) : Subgroup FG where
  carrier := {g | ∃ w, Walk E r w r ∧ FreeGroup.mk w = g}
  one_mem' := ⟨[], .nil _, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨_, hu.append hv, mk_append u v⟩
  inv_mem' := by
    rintro _ ⟨w, h, rfl⟩
    exact ⟨_, h.rev hs, FreeGroup.inv_mk.symm⟩

theorem toLetters (w : List FG) (h : ∀ g ∈ w, g ∈ standardBasis ∨ g⁻¹ ∈ standardBasis) :
    ∃ l : List Letter, l.length = w.length ∧ FreeGroup.mk l = w.prod := by
  induction w with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons g w ih =>
    obtain ⟨l, hl, el⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rcases h g (List.mem_cons_self) with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨(i, true) :: l, congrArg Nat.succ hl, by rw [mk_cons, el, List.prod_cons, ← hi]; rfl⟩
    · exact ⟨(i, false) :: l, congrArg Nat.succ hl, by rw [mk_cons, mk_false, el,
        List.prod_cons, hi, inv_inv]⟩

theorem basisWord (g : FG) : ∃ w : List Letter, w.length = wordLength standardBasis g ∧ FreeGroup.mk w = g := by
  have h (a : Letter) : FreeGroup.mk [a] ∈ standardBasis ∨ (FreeGroup.mk [a])⁻¹ ∈ standardBasis := by
    rcases a with ⟨i, b⟩
    cases b
    · exact Or.inr ⟨i, by rw [mk_false, inv_inv]⟩
    · exact Or.inl ⟨i, rfl⟩
  have hp (l : List Letter) : (l.map (fun a => FreeGroup.mk [a])).prod = FreeGroup.mk l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih]
      exact (mk_cons a l).symm
  have hn : ∃ n : ℕ, ∃ w : List FG, w.length = n ∧ w.prod = g ∧
      (∀ a ∈ w, a ∈ standardBasis ∨ a⁻¹ ∈ standardBasis) := by
    refine Quot.inductionOn g ?_
    intro l
    refine ⟨l.length, l.map (fun a => FreeGroup.mk [a]), List.length_map _, hp l, ?_⟩
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ a _ rfl
    exact h a
  obtain ⟨w, lw, ew, hw⟩ := Nat.sInf_mem (s := {n : ℕ | ∃ w : List FG,
    w.length = n ∧ w.prod = g ∧ (∀ a ∈ w, a ∈ standardBasis ∨ a⁻¹ ∈ standardBasis)}) hn
  obtain ⟨l, hl, el⟩ := toLetters w hw
  exact ⟨l, hl.trans lw, el.trans ew⟩

variable {I : Type}

abbrev Vertex (I : Type) := Option (I × ℕ)

def spot (W : I → List Letter) (i : I) (k : ℕ) : Vertex I :=
  if 0 < k ∧ k < (W i).length then some (i, k) else none

def forward (W : I → List Letter) : Graph (Vertex I) :=
  fun x a y => ∃ (i : I) (j : ℕ) (hj : j < (W i).length),
    spot W i j = x ∧ (W i)[j] = a ∧ spot W i (j + 1) = y

def flower (W : I → List Letter) : Graph (Vertex I) :=
  fun x a y => forward W x a y ∨ forward W y (flip a) x

theorem flowerSymm (W : I → List Letter) : SymmEdges (flower W) := by
  intro x y a h
  rcases h with h | h
  · exact Or.inr (by simpa only [flip_flip] using h)
  · exact Or.inl h

theorem flowerLoop (W : I → List Letter) (i : I) : Walk (flower W) none (W i) none := by
  have aux (j : ℕ) (hj : j ≤ (W i).length) : Walk (flower W) none ((W i).take j) (spot W i j) := by
    induction j with
    | zero => simpa [spot] using (Walk.nil (E := flower W) none)
    | succ j ih =>
      have lt : j < (W i).length := by omega
      rw [List.take_succ_eq_append_getElem lt]
      exact (ih (by omega)).append (.cons (Or.inl ⟨i, j, lt, rfl, rfl, rfl⟩) (.nil _))
  simpa [spot] using aux (W i).length le_rfl

def pot (W : I → List Letter) : Vertex I → FG
  | none => 1
  | some (i, k) => FreeGroup.mk ((W i).take k)

theorem pot_spot (W : I → List Letter) (i : I) (k : ℕ) (h : k < (W i).length) :
    pot W (spot W i k) = FreeGroup.mk ((W i).take k) := by
  cases k with
  | zero => simp [spot, pot]
  | succ k => simp [spot, pot, h]

theorem flowerCost (W : I → List Letter) {x y : Vertex I} {a : Letter} (h : flower W x a y) :
    ∃ d : FG, (d = 1 ∨ d ∈ Set.range (fun i => FreeGroup.mk (W i)) ∨ d⁻¹ ∈ Set.range (fun i => FreeGroup.mk (W i))) ∧
      pot W x * FreeGroup.mk [a] = d * pot W y := by
  have fw {x y : Vertex I} {a : Letter} (h : forward W x a y) :
      ∃ d : FG, (d = 1 ∨ d ∈ Set.range (fun i => FreeGroup.mk (W i))) ∧
        pot W x * FreeGroup.mk [a] = d * pot W y := by
    obtain ⟨i, j, hj, rfl, rfl, rfl⟩ := h
    have htake : FreeGroup.mk ((W i).take j) * FreeGroup.mk [(W i)[j]] =
        FreeGroup.mk ((W i).take (j + 1)) := by
      rw [List.take_succ_eq_append_getElem hj, mk_append]
    rw [pot_spot W i j hj, htake]
    by_cases hlt : j + 1 < (W i).length
    · exact ⟨1, Or.inl rfl, by rw [pot_spot W i _ hlt, one_mul]⟩
    · have heq : j + 1 = (W i).length := by omega
      exact ⟨FreeGroup.mk (W i), Or.inr ⟨i, rfl⟩, by simp [heq, spot, pot]⟩
  rcases h with h | h
  · obtain ⟨d, hd, he⟩ := fw h
    exact ⟨d, hd.imp id Or.inl, he⟩
  · obtain ⟨d, hd, he⟩ := fw h
    rw [mk_flip] at he
    refine ⟨d⁻¹, ?_, ?_⟩
    · rcases hd with rfl | hd
      · simp
      · exact Or.inr (Or.inr (by simpa only [inv_inv] using hd))
    · calc
        pot W x * FreeGroup.mk [a] = d⁻¹ * ((d * pot W x) * FreeGroup.mk [a]) := by
          simp only [← mul_assoc, inv_mul_cancel, one_mul]
        _ = d⁻¹ * pot W y := by rw [← he]; simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem Walk.cost {B : Set FG} (P : V → FG)
    (hcost : ∀ ⦃x y a⦄, E x a y → ∃ d : FG, (d = 1 ∨ d ∈ B ∨ d⁻¹ ∈ B) ∧
      P x * FreeGroup.mk [a] = d * P y)
    {x y : V} {w : List Letter} (h : Walk E x w y) :
    ∃ l : List FG, l.length ≤ w.length ∧ (∀ g ∈ l, g ∈ B ∨ g⁻¹ ∈ B) ∧
      P x * FreeGroup.mk w = l.prod * P y := by
  induction h with
  | nil x => exact ⟨[], by simp, by simp, by simp⟩
  | @cons x y z a w e _ ih =>
    obtain ⟨d, hd, eq⟩ := hcost e
    obtain ⟨l, ll, hl, el⟩ := ih
    have hmul : P x * FreeGroup.mk (a :: w) = (d * l.prod) * P z := by
      rw [mk_cons, ← mul_assoc, eq, mul_assoc, el, ← mul_assoc]
    rcases hd with rfl | hd
    · exact ⟨l, by simp; omega, hl, by simpa only [one_mul] using hmul⟩
    · refine ⟨d :: l, by simpa using Nat.succ_le_succ ll, ?_, hmul⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hd
      · exact hl _ hg

end OMA.S_mo_263770

open OMA.S_mo_263770 in
theorem OMA.solution : type_of% @OMA.S_mo_263770.main := by
  classical
  intro B h b hb
  obtain ⟨a, rfl⟩ := hb
  choose W hW eW using fun i : B => basisWord i.val
  let E := flower W
  let s : Finset (Vertex B) := insert none (Finset.univ.biUnion fun i =>
    (Finset.range (W i).length).image (spot W i))
  have hs : SymmEdges E := flowerSymm W
  have hmem (i : B) (j : ℕ) (hj : j ≤ (W i).length) : spot W i j ∈ s := by
    by_cases lt : j < (W i).length
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr lt, rfl⟩⟩
    · have heq : j = (W i).length := by omega
      simp [s, spot, heq]
  have hedge : ∀ ⦃x y z⦄, E x z y → x ∈ s ∧ y ∈ s := by
    rintro _ _ _ (h | h)
    · obtain ⟨i, j, hj, rfl, _, rfl⟩ := h
      exact ⟨hmem i j (by omega), hmem i (j + 1) (by omega)⟩
    · obtain ⟨i, j, hj, rfl, _, rfl⟩ := h
      exact ⟨hmem i (j + 1) (by omega), hmem i j (by omega)⟩
  have hgen : Subgroup.closure (B : Set FG) ≤ walkSubgroup E none hs := by
    rw [Subgroup.closure_le]
    intro g hg
    exact ⟨W ⟨g, hg⟩, flowerLoop W _, eW _⟩
  have hbmem : FreeGroup.of a ∈ walkSubgroup E none hs := hgen (by rw [h]; trivial)
  obtain ⟨w, hw, ew, lw⟩ := shortWalk s (r := none) (by simp [s]) hs hedge a hbmem
  have hrange : Set.range (fun i => FreeGroup.mk (W i)) = (B : Set FG) := by
    simp_rw [eW]
    ext g
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.property, fun hg => ⟨⟨g, hg⟩, rfl⟩⟩
  obtain ⟨l, ll, hl, el⟩ := hw.cost (B := (B : Set FG)) (pot W) (by
    intro x y a ha
    simpa only [hrange] using flowerCost W ha)
  have e : l.prod = FreeGroup.of a := by simpa [pot, ew] using el.symm
  have hlen : wordLength (B : Set FG) (FreeGroup.of a) ≤ l.length :=
    Nat.sInf_le (s := {n | ∃ w : List FG, w.length = n ∧ w.prod = FreeGroup.of a ∧
      (∀ g ∈ w, g ∈ (B : Set FG) ∨ g⁻¹ ∈ (B : Set FG))}) ⟨l, rfl, e, hl⟩
  have hcard : s.card - 1 ≤ B.sum (wordLength standardBasis) := by
    have hb : ((Finset.univ : Finset B).biUnion fun i => (Finset.range (W i).length).image (spot W i)).card
        ≤ ∑ i : B, (W i).length :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => by simpa using
        (Finset.card_image_le (s := Finset.range (W i).length) (f := spot W i)))
    have hins := Finset.card_insert_le (none : Vertex B)
      ((Finset.univ : Finset B).biUnion fun i => (Finset.range (W i).length).image (spot W i))
    rw [show (∑ i : B, (W i).length) = B.sum (wordLength standardBasis) by
      simp_rw [hW]; exact Finset.sum_attach B _] at hb
    change s.card ≤ _ at hins
    omega
  have hpow : (3 : ℕ) ^ (s.card - 1) ≤ 3 ^ (B.sum (wordLength standardBasis)) :=
    Nat.pow_le_pow_right (by decide) hcard
  omega
