import OMAStatements.S_mo_149802

namespace OMA.KleeneDirect
open scoped Computability BigOperators
variable {α ι M : Type*}

def Rat (X : Language α) : Prop := ∃ r : RegularExpression α, r.matches' = X

lemma rat_zero : Rat (0 : Language α) := ⟨0, rfl⟩
lemma rat_one : Rat (1 : Language α) := ⟨1, rfl⟩
lemma rat_char (a : α) : Rat ({[a]} : Language α) := ⟨.char a, rfl⟩
lemma Rat.add {X Y : Language α} (hx : Rat X) (hy : Rat Y) : Rat (X + Y) := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  exact ⟨x + y, rfl⟩
lemma Rat.mul {X Y : Language α} (hx : Rat X) (hy : Rat Y) : Rat (X * Y) := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  exact ⟨x * y, rfl⟩
lemma Rat.star {X : Language α} (hx : Rat X) : Rat X∗ := by
  obtain ⟨x, rfl⟩ := hx
  exact ⟨x.star, rfl⟩
lemma rat_sum (s : Finset ι) (X : ι → Language α) (h : ∀ i ∈ s, Rat (X i)) :
    Rat (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rat_zero (α := α))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma mem_sum (s : Finset ι) (X : ι → Language α) (w : List α) :
    w ∈ (∑ i ∈ s, X i) ↔ ∃ i ∈ s, w ∈ X i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, Language.mem_add, ih, Finset.mem_insert]; aesop

lemma nil_mul {X Y : Language α} (h : [] ∈ X * Y) : [] ∈ X := by
  obtain ⟨a, ha, b, hb, hab⟩ := Language.mem_mul.mp h
  have hn : a = [] := (List.append_eq_nil_iff.mp hab).1
  simpa [hn] using ha

lemma eliminate (s : Finset ι) (A : ι → ι → Language α) (B X : ι → Language α)
    (ha : ∀ i j, Rat (A i j)) (hp : ∀ i j, [] ∉ A i j) (hb : ∀ i, Rat (B i))
    (he : ∀ i ∈ s, X i = (∑ j ∈ s, A i j * X j) + B i) :
    ∀ i ∈ s, Rat (X i) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty => simp
  | insert k s hk ih =>
    let D := (A k k)∗
    have hD : Rat D := (ha k k).star
    have hsol : X k = D * ((∑ j ∈ s, A k j * X j) + B k) := by
      apply (Language.self_eq_mul_add_iff (hp k k)).mp
      simpa only [Finset.sum_insert hk, add_assoc] using he k (Finset.mem_insert_self k s)
    let A' i j := A i j + A i k * D * A k j
    let B' i := A i k * D * B k + B i
    have hrem : ∀ i ∈ s, Rat (X i) := by
      apply ih A' B'
      · exact fun i j => (ha i j).add (((ha i k).mul hD).mul (ha k j))
      · intro i j h
        rcases (Language.mem_add _ _ _).mp h with h | h
        · exact hp i j h
        · exact hp i k (nil_mul (nil_mul h))
      · exact fun i => (((ha i k).mul hD).mul (hb k)).add (hb i)
      · intro i hi
        calc
          X i = A i k * X k + (∑ j ∈ s, A i j * X j) + B i := by
            simpa only [Finset.sum_insert hk] using he i (Finset.mem_insert_of_mem hi)
          _ = (∑ j ∈ s, A' i j * X j) + B' i := by
            rw [hsol]
            simp only [A', B', add_mul, Finset.sum_add_distrib, ← mul_assoc, mul_add, Finset.mul_sum]
            simp only [add_assoc, add_left_comm, add_comm]
    intro i hi
    rcases Finset.mem_insert.mp hi with h | hi
    · subst i
      rw [hsol]
      exact hD.mul ((rat_sum s _ (fun j hj => (ha k j).mul (hrem j hj))).add (hb k))
    · exact hrem i hi

lemma finite_preimage [Finite α] [Monoid M] [Finite M] (f : FreeMonoid α →* M)
    (P : Set M) : Rat ({w | f (FreeMonoid.ofList w) ∈ P} : Language α) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite M
  let A (i j : M) : Language α := ∑ a ∈ Finset.univ.filter (fun a => i * f (FreeMonoid.of a) = j), ({[a]} : Language α)
  let B (i : M) : Language α := if i ∈ P then 1 else 0
  let X (i : M) : Language α := {w | i * f (FreeMonoid.ofList w) ∈ P}
  have hA (i j : M) (w : List α) : w ∈ A i j ↔ ∃ a : α, i * f (FreeMonoid.of a) = j ∧ w = [a] := by
    change w ∈ (∑ a ∈ Finset.univ.filter (fun a => i * f (FreeMonoid.of a) = j), ({[a]} : Language α)) ↔ _
    rw [mem_sum]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have eqs (i : M) : X i = (∑ j ∈ Finset.univ, A i j * X j) + B i := by
    apply Language.ext
    intro w
    simp only [Language.mem_add, mem_sum, Finset.mem_univ, true_and, Language.mem_mul, hA]
    constructor
    · intro h
      cases w with
      | nil =>
        right
        change i * f (1 : FreeMonoid α) ∈ P at h
        have hi : i ∈ P := by simpa only [map_one, mul_one] using h
        simp [B, hi]
      | cons a w =>
        left
        refine ⟨i * f (FreeMonoid.of a), [a], ⟨a, rfl, rfl⟩, w, ?_, rfl⟩
        change (i * f (FreeMonoid.of a)) * f (FreeMonoid.ofList w) ∈ P
        change i * f (FreeMonoid.of a * FreeMonoid.ofList w) ∈ P at h
        simpa only [map_mul, mul_assoc] using h
    · rintro (⟨j, _, ⟨a, rfl, rfl⟩, w, hw, rfl⟩ | h)
      · change i * f (FreeMonoid.of a * FreeMonoid.ofList w) ∈ P
        change (i * f (FreeMonoid.of a)) * f (FreeMonoid.ofList w) ∈ P at hw
        simpa only [map_mul, mul_assoc] using hw
      · by_cases hi : i ∈ P
        · have hw : w = [] := by simpa [B, hi] using h
          subst w
          change i * f (1 : FreeMonoid α) ∈ P
          simpa only [map_one, mul_one] using hi
        · simp [B, hi] at h
  have hr := eliminate Finset.univ A B X
    (fun i j => rat_sum _ _ (fun a _ => rat_char a))
    (fun i j h => by obtain ⟨a, _, hn⟩ := (hA i j []).mp h; cases hn)
    (fun i => by by_cases hi : i ∈ P <;> simp [B, hi, rat_one, rat_zero])
    (fun i _ => eqs i) 1 (Finset.mem_univ _)
  have hx : ({w | f (FreeMonoid.ofList w) ∈ P} : Language α) = X 1 := by
    apply Language.ext
    intro w
    change f (FreeMonoid.ofList w) ∈ P ↔ 1 * f (FreeMonoid.ofList w) ∈ P
    rw [one_mul]
  rwa [hx]

lemma forward [Finite α] (L : Language α) (c : Con (FreeMonoid α)) [Finite c.Quotient]
    (hc : ∀ x y : FreeMonoid α, c x y → (x.toList ∈ L ↔ y.toList ∈ L)) : Rat L := by
  let P : Set c.Quotient := {q | ∃ x : FreeMonoid α, c.mk' x = q ∧ x.toList ∈ L}
  have hL : L = ({w | c.mk' (FreeMonoid.ofList w) ∈ P} : Language α) := by
    apply Language.ext
    intro w
    change w ∈ L ↔ ∃ x : FreeMonoid α, c.mk' x = c.mk' (FreeMonoid.ofList w) ∧ x.toList ∈ L
    constructor
    · exact fun h => ⟨FreeMonoid.ofList w, rfl, h⟩
    · rintro ⟨x, hx, h⟩
      exact (hc x (FreeMonoid.ofList w) (Quotient.exact' hx)).mp h
  rw [hL]
  exact finite_preimage c.mk' P

def res (u : List α) (X : Language α) : Language α := {w | u ++ w ∈ X}

lemma res_zero (a : α) : res [a] (0 : Language α) = 0 := rfl
lemma res_one (a : α) : res [a] (1 : Language α) = 0 := by
  apply Language.ext
  intro w
  change a :: w = [] ↔ False
  simp
lemma res_char (a b : α) [Decidable (a = b)] :
    res [a] ({[b]} : Language α) = if a = b then 1 else 0 := by
  apply Language.ext
  intro w
  change a :: w = [b] ↔ w ∈ (if a = b then (1 : Language α) else 0)
  by_cases h : a = b <;> simp [h]
lemma res_add (a : α) (X Y : Language α) : res [a] (X + Y) = res [a] X + res [a] Y := rfl

lemma res_mul (a : α) (X Y : Language α) [Decidable ([] ∈ X)] :
    res [a] (X * Y) = res [a] X * Y + (if [] ∈ X then res [a] Y else 0) := by
  apply Language.ext
  intro w
  change a :: w ∈ X * Y ↔ w ∈ _
  rw [Language.mem_mul, Language.mem_add, Language.mem_mul]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    cases u with
    | nil =>
      right
      rw [if_pos hu]
      change a :: w ∈ Y
      simp only [List.nil_append] at h
      exact h ▸ hv
    | cons b u =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨u, hu, v, hv, rfl⟩
  · rintro (⟨u, hu, v, hv, rfl⟩ | h)
    · exact ⟨a :: u, hu, v, hv, rfl⟩
    · split_ifs at h with hx
      · exact ⟨[], hx, a :: w, h, rfl⟩
      · exact (Language.notMem_zero _ h).elim

lemma res_star (a : α) (X : Language α) : res [a] X∗ = res [a] X * X∗ := by
  apply Language.ext
  intro w
  change a :: w ∈ X∗ ↔ w ∈ res [a] X * X∗
  rw [Language.mem_mul]
  constructor
  · rintro h
    obtain ⟨s, hs, hr⟩ := Language.mem_kstar_iff_exists_nonempty.mp h
    cases s with
    | nil => cases hs
    | cons u s =>
      have hu := hr u (List.mem_cons_self ..)
      cases u with
      | nil => exact (hu.2 rfl).elim
      | cons b u =>
        simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨u, hu.1, s.flatten, Language.join_mem_kstar (fun v hv =>
          (hr v (List.mem_cons_of_mem _ hv)).1), rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨s, rfl, hs⟩ := Language.mem_kstar.mp hv
    have hhead : a :: u ∈ X := hu
    exact Language.join_mem_kstar (L := (a :: u) :: s) (List.forall_mem_cons.mpr ⟨hhead, hs⟩)

def Span (G : Set (Language α)) : Set (Language α) :=
  {X | ∀ w ∈ X, ∃ J ∈ G, w ∈ J ∧ J ≤ X}

lemma span_finite {G : Set (Language α)} (hG : G.Finite) : (Span G).Finite := by
  let U (S : Set (Language α)) : Language α := {w | ∃ J ∈ S, w ∈ J}
  apply (hG.powerset.image U).subset
  intro X hX
  refine ⟨{J | J ∈ G ∧ J ≤ X}, fun _ h => h.1, ?_⟩
  apply Language.ext
  intro w
  constructor
  · rintro ⟨J, hJ, hw⟩
    exact hJ.2 hw
  · intro hw
    obtain ⟨J, hJ, h, hle⟩ := hX w hw
    exact ⟨J, ⟨hJ, hle⟩, h⟩

lemma span_gen {G : Set (Language α)} {X : Language α} (h : X ∈ G) : X ∈ Span G :=
  fun _ hw => ⟨X, h, hw, le_rfl⟩
lemma span_zero (G : Set (Language α)) : 0 ∈ Span G :=
  fun w hw => (Language.notMem_zero w hw).elim
lemma span_mono {G H : Set (Language α)} (h : G ⊆ H) : Span G ⊆ Span H := by
  intro X hx w hw
  obtain ⟨J, hj, hm, hl⟩ := hx w hw
  exact ⟨J, h hj, hm, hl⟩
lemma span_add {G : Set (Language α)} {X Y : Language α}
    (hx : X ∈ Span G) (hy : Y ∈ Span G) : X + Y ∈ Span G := by
  intro w hw
  rcases (Language.mem_add _ _ _).mp hw with hw | hw
  · obtain ⟨J, hj, hm, hl⟩ := hx w hw
    exact ⟨J, hj, hm, fun _ ht => Or.inl (hl ht)⟩
  · obtain ⟨J, hj, hm, hl⟩ := hy w hw
    exact ⟨J, hj, hm, fun _ ht => Or.inr (hl ht)⟩
lemma span_mul {G : Set (Language α)} {X : Language α} (hx : X ∈ Span G) (Y : Language α) :
    X * Y ∈ Span ((fun J => J * Y) '' G) := by
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
  obtain ⟨J, hj, hm, hl⟩ := hx u hu
  refine ⟨J * Y, ⟨J, hj, rfl⟩, Language.append_mem_mul hm hv, ?_⟩
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
  exact Language.append_mem_mul (hl hu) hv

def Stable (G : Set (Language α)) : Prop := ∀ a X, X ∈ G → res [a] X ∈ Span G

lemma span_res {G : Set (Language α)} (hG : Stable G) (u : List α) {X : Language α}
    (hx : X ∈ Span G) : res u X ∈ Span G := by
  induction u generalizing X with
  | nil => exact hx
  | cons a u ih =>
    change res u (res [a] X) ∈ Span G
    apply ih
    intro w hw
    obtain ⟨J, hj, hm, hl⟩ := hx (a :: w) hw
    obtain ⟨K, hk, hu, hs⟩ := hG a J hj w hm
    exact ⟨K, hk, hu, fun v hv => hl (hs hv)⟩

lemma regex_span (r : RegularExpression α) :
    ∃ G : Set (Language α), G.Finite ∧ Stable G ∧ r.matches' ∈ Span G := by
  classical
  induction r with
  | zero =>
    refine ⟨∅, Set.finite_empty, ?_, span_zero _⟩
    intro a X h
    exact h.elim
  | epsilon =>
    refine ⟨{1}, Set.finite_singleton _, ?_, span_gen (Set.mem_singleton _)⟩
    intro a X h
    have h' : X = 1 := h
    rw [h', res_one]
    exact span_zero _
  | char b =>
    let C : Language α := {[b]}
    refine ⟨insert C {1}, (Set.finite_singleton _).insert _, ?_, span_gen (Set.mem_insert _ _)⟩
    intro a X h
    rcases Set.mem_insert_iff.mp h with rfl | h
    · change res [a] ({[b]} : Language α) ∈ Span _
      rw [res_char]
      split_ifs
      · exact span_gen (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · exact span_zero _
    · have h' : X = 1 := h
      rw [h', res_one]
      exact span_zero _
  | plus r s ihr ihs =>
    obtain ⟨G, hf, hg, hr⟩ := ihr
    obtain ⟨H, hf', hh, hs⟩ := ihs
    refine ⟨G ∪ H, hf.union hf', ?_, span_add (span_mono Set.subset_union_left hr) (span_mono Set.subset_union_right hs)⟩
    intro a X h
    rcases h with h | h
    · exact span_mono Set.subset_union_left (hg a X h)
    · exact span_mono Set.subset_union_right (hh a X h)
  | comp r s ihr ihs =>
    obtain ⟨G, hf, hg, hr⟩ := ihr
    obtain ⟨H, hf', hh, hs⟩ := ihs
    let Y := s.matches'
    refine ⟨(fun J => J * Y) '' G ∪ H, (hf.image _).union hf', ?_,
      span_mono Set.subset_union_left (span_mul hr Y)⟩
    intro a X h
    rcases h with h | h
    · obtain ⟨J, hj, rfl⟩ := h
      rw [res_mul]
      apply span_add (span_mono Set.subset_union_left (span_mul (hg a J hj) Y))
      split_ifs
      · exact span_mono Set.subset_union_right (span_res hh [a] hs)
      · exact span_zero _
    · exact span_mono Set.subset_union_right (hh a X h)
  | star r ihr =>
    obtain ⟨G, hf, hg, hr⟩ := ihr
    let X := r.matches'
    let Y := X∗
    let H := (fun J => J * Y) '' G
    have hi : H ⊆ insert Y H := fun _ h => Set.mem_insert_of_mem _ h
    have hy (a : α) : res [a] Y ∈ Span (insert Y H) := by
      change res [a] X∗ ∈ Span _
      rw [res_star]
      exact span_mono hi (span_mul (span_res hg [a] hr) Y)
    refine ⟨insert Y H, (hf.image _).insert _, ?_, span_gen (Set.mem_insert _ _)⟩
    intro a K hk
    rcases Set.mem_insert_iff.mp hk with rfl | hk
    · exact hy a
    · obtain ⟨J, hj, rfl⟩ := hk
      rw [res_mul]
      apply span_add (span_mono hi (span_mul (hg a J hj) Y))
      split_ifs
      · exact hy a
      · exact span_zero _

lemma backward (r : RegularExpression α) :
    ∃ c : Con (FreeMonoid α), Finite c.Quotient ∧
      ∀ x y : FreeMonoid α, c x y → (x.toList ∈ r.matches' ↔ y.toList ∈ r.matches') := by
  obtain ⟨G, hf, hg, hr⟩ := regex_span r
  let _ : Finite (Span G) := span_finite hf
  let act (x : FreeMonoid α) (Z : Span G) : Span G :=
    ⟨res x.toList Z.1, span_res hg _ Z.2⟩
  have ha (x y : FreeMonoid α) : act (x * y) = act y ∘ act x := by
    funext Z
    apply Subtype.ext
    apply Language.ext
    intro w
    change (x.toList ++ y.toList) ++ w ∈ Z.1 ↔ x.toList ++ (y.toList ++ w) ∈ Z.1
    rw [List.append_assoc]
  let c : Con (FreeMonoid α) :=
    { toSetoid := Setoid.ker act
      mul' := by
        intro x y z t hxy hzt
        change act x = act y at hxy
        change act z = act t at hzt
        change act (x * z) = act (y * t)
        rw [ha, ha, hxy, hzt] }
  let emb : c.Quotient → (Span G → Span G) := Quotient.lift act (fun _ _ h => h)
  have hinj : Function.Injective emb := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v huv
    exact Quotient.sound huv
  refine ⟨c, Finite.of_injective emb hinj, ?_⟩
  intro x y h
  have hh := congrArg (fun f : Span G → Span G => (f ⟨r.matches', hr⟩).1) (show act x = act y from h)
  change res x.toList r.matches' = res y.toList r.matches' at hh
  have hh' : x.toList ++ [] ∈ r.matches' ↔ y.toList ++ [] ∈ r.matches' := by
    change [] ∈ res x.toList r.matches' ↔ [] ∈ res y.toList r.matches'
    rw [hh]
  simpa using hh'

end OMA.KleeneDirect

theorem OMA.solution : type_of% @OMA.S_mo_149802.main := by
  intro α _ L
  constructor
  · rintro ⟨c, hf, hc⟩
    exact OMA.KleeneDirect.forward L c hc
  · rintro ⟨r, rfl⟩
    exact OMA.KleeneDirect.backward r