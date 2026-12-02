import OMAStatements.S_mo_185143

namespace OMA185143

open FirstOrder FirstOrder.Language OMA.S_mo_185143 Relation

abbrev A := ℕ × Bool
abbrev Z := ZFSet.{0}

def flip (i : ℕ) : A → A := fun p => (p.1, if p.1 = i then !p.2 else p.2)

@[simp] theorem flip_inv (i : ℕ) (p : A) : flip i (flip i p) = p := by
  rcases p with ⟨j,b⟩
  by_cases h : j = i <;> simp [flip,h]

theorem flip_comm (i j : ℕ) (p : A) : flip i (flip j p) = flip j (flip i p) := by
  by_cases h : i = j
  · subst j; rfl
  · rcases p with ⟨k,b⟩
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp [flip,hi,hj,h,Ne.symm h]

inductive Raw where
  | atom : A → Raw
  | node (s : Set ℕ) (f : s → Raw) : Raw

def num : ℕ → Z
  | 0 => ∅
  | n + 1 => {num n}

theorem single_ne_empty (x : Z) : ({x} : Z) ≠ ∅ := by
  intro h
  have hh : x ∈ ({x} : Z) := by simp
  rw [h] at hh
  exact ZFSet.notMem_empty _ hh

theorem num_inj : Function.Injective num := by
  intro n
  induction n with
  | zero =>
    intro m h
    cases m with
    | zero => rfl
    | succ m => exact (single_ne_empty _ h.symm).elim
  | succ n ih =>
    intro m h
    cases m with
    | zero => exact (single_ne_empty _ h).elim
    | succ m => exact congrArg Nat.succ (ih (ZFSet.singleton_inj.mp h))

def tag (p : A) : Z := ZFSet.pair (∅ : Z) (ZFSet.pair (num p.1) (num p.2.toNat))
def box (s : Z) : Z := ZFSet.pair ({∅} : Z) s

@[simp] theorem tag_eq {i j : A} : tag i = tag j ↔ i = j := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  cases b <;> cases c <;> simp [tag, num_inj.eq_iff]

@[simp] theorem box_eq {s t : Z} : box s = box t ↔ s = t := by simp [box]
@[simp] theorem box_ne_tag (s : Z) (i : A) : box s ≠ tag i := by simp [box, tag, single_ne_empty]

noncomputable def pack (s : Z) : Z := by
  classical
  exact if h : ∃ n, s = {tag n} then tag (Classical.choose h) else box s

def kids (z : Z) : Set Z := {w | (∃ n, z = tag n ∧ w = tag n) ∨ ∃ s, z = box s ∧ w ∈ s}

@[simp] theorem kids_tag (i : A) (w : Z) : w ∈ kids (tag i) ↔ w = tag i := by
  simp [kids, Ne.symm (box_ne_tag _ _)]
@[simp] theorem kids_box (s : Z) (w : Z) : w ∈ kids (box s) ↔ w ∈ s := by simp [kids]

@[simp] theorem kids_pack (s w : Z) : w ∈ kids (pack s) ↔ w ∈ s := by
  classical
  unfold pack
  split
  · rename_i h
    exact (kids_tag _ _).trans (ZFSet.mem_singleton.symm.trans (Classical.choose_spec h ▸ Iff.rfl))
  · simp

@[simp] theorem pack_single_tag (i : A) : pack {tag i} = tag i := by
  classical
  unfold pack
  split
  · rename_i h
    have hh := Classical.choose_spec h
    simpa using hh.symm
  · rename_i h
    exact (h ⟨i, rfl⟩).elim

theorem pack_inj : Function.Injective pack := by
  intro s t h
  apply ZFSet.ext
  intro w
  rw [← kids_pack, h, kids_pack]

noncomputable def enc : Raw → Z
  | .atom i => tag i
  | .node _ f => pack (ZFSet.range fun a => enc (f a))

@[simp] theorem enc_atom (i : A) : enc (.atom i) = tag i := by rw [enc]
@[simp] theorem kids_node (s : Set ℕ) (f : s → Raw) (w : Z) :
    w ∈ kids (enc (.node s f)) ↔ ∃ a, enc (f a) = w := by simp [enc]

theorem enc_node_eq_tag {s : Set ℕ} {f : s → Raw} {i : A} :
    enc (.node s f) = tag i ↔ Nonempty s ∧ ∀ a, enc (f a) = tag i := by
  have hp : enc (.node s f) = tag i ↔ ZFSet.range (fun a => enc (f a)) = {tag i} := by
    rw [enc]
    exact ⟨fun h => pack_inj (h.trans (pack_single_tag i).symm),
      fun h => (congrArg pack h).trans (pack_single_tag i)⟩
  rw [hp]
  constructor
  · intro h
    refine ⟨?_, fun a => ?_⟩
    · have ha : tag i ∈ ZFSet.range (fun a => enc (f a)) := by rw [h]; simp
      obtain ⟨a, _⟩ := ZFSet.mem_range.mp ha
      exact ⟨a⟩
    · have ha := ZFSet.mem_range_self (f := fun a => enc (f a)) a
      rw [h] at ha
      exact ZFSet.mem_singleton.mp ha
  · rintro ⟨⟨b⟩, h⟩
    apply ZFSet.ext
    intro x
    simp only [ZFSet.mem_range, ZFSet.mem_singleton]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ h a, fun hx => ⟨b, (h b).trans hx.symm⟩⟩

def Raw.map (e : A → A) : Raw → Raw
  | .atom i => .atom (e i)
  | .node s f => .node s (fun a => (f a).map e)

@[simp] theorem Raw.map_id (x : Raw) : x.map id = x := by
  induction x with
  | atom i => rfl
  | node s f ih => simp [Raw.map, ih]
@[simp] theorem Raw.map_map (x : Raw) (e g : A → A) : (x.map g).map e = x.map (e ∘ g) := by
  induction x with
  | atom i => rfl
  | node s f ih => simp [Raw.map, ih]

theorem map_tag (e : A → A) (x : Raw) (i : A) (h : enc x = tag i) : enc (x.map e) = tag (e i) := by
  induction x with
  | atom j =>
    have hj : j = i := by simpa using h
    simp [Raw.map, hj]
  | node s f ih =>
    obtain ⟨hs, he⟩ := enc_node_eq_tag.mp h
    exact enc_node_eq_tag.mpr ⟨hs, fun a => ih a (he a)⟩

theorem map_congr (e : A → A) (x y : Raw) (h : enc x = enc y) : enc (x.map e) = enc (y.map e) := by
  induction x generalizing y with
  | atom i => exact ((map_tag e y i (h.symm.trans (enc_atom i))).trans (enc_atom (e i)).symm).symm
  | node s f ih =>
    cases y with
    | atom i => exact (map_tag e (.node s f) i (h.trans (enc_atom i))).trans (enc_atom (e i)).symm
    | node t g =>
      have hr : ∀ w : Z, (∃ a, enc (f a) = w) ↔ ∃ b, enc (g b) = w := by
        intro w
        rw [← kids_node, h, kids_node]
      simp only [Raw.map, enc]
      congr 1
      apply ZFSet.ext
      intro w
      simp only [ZFSet.mem_range]
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := (hr _).mp ⟨a, rfl⟩
        exact ⟨b, (ih a _ hb.symm).symm⟩
      · rintro ⟨b, rfl⟩
        obtain ⟨a, ha⟩ := (hr _).mpr ⟨b, rfl⟩
        exact ⟨a, ih a _ ha⟩

abbrev U := {z : Z // ∃ r : Raw, enc r = z}
noncomputable def mk (r : Raw) : U := ⟨enc r, r, rfl⟩
def In (x y : U) : Prop := x.val ∈ kids y.val

theorem mk_surj : Function.Surjective mk := by
  rintro ⟨_, r, rfl⟩
  exact ⟨r, rfl⟩

theorem uext {x y : U} (h : ∀ w : U, In w x ↔ In w y) : x = y := by
  have ex (x : U) : ∃ s : Z, x.val = pack s := by
    obtain ⟨r, rfl⟩ := mk_surj x
    cases r with
    | atom i => exact ⟨{tag i}, (enc_atom i).trans (pack_single_tag i).symm⟩
    | node s f => exact ⟨ZFSet.range (fun a => enc (f a)), by simp [mk, enc]⟩
  have hk {x : U} {w : Z} (hw : w ∈ kids x.val) : ∃ r : Raw, enc r = w := by
    obtain ⟨r, rfl⟩ := mk_surj x
    cases r with
    | atom i => exact ⟨.atom i, (enc_atom i).trans (by simpa [mk] using hw : w = tag i).symm⟩
    | node s f => obtain ⟨a, ha⟩ := (kids_node s f w).mp hw; exact ⟨f a, ha⟩
  obtain ⟨s, hs⟩ := ex x
  obtain ⟨t, ht⟩ := ex y
  have eq : s = t := by
    apply ZFSet.ext
    intro w
    rw [← kids_pack s, ← kids_pack t, ← hs, ← ht]
    exact ⟨fun hw => (h ⟨w, hk hw⟩).mp hw, fun hw => (h ⟨w, hk hw⟩).mpr hw⟩
  exact Subtype.ext (hs.trans ((congrArg pack eq).trans ht.symm))

noncomputable def move (e : A → A) (x : U) : U := mk ((Classical.choose (mk_surj x)).map e)

@[simp] theorem move_mk (e : A → A) (r : Raw) : move e (mk r) = mk (r.map e) :=
  Subtype.ext (map_congr e _ _ (congrArg Subtype.val (Classical.choose_spec (mk_surj (mk r)))))
@[simp] theorem move_id (x : U) : move id x = x := by
  obtain ⟨r,rfl⟩ := mk_surj x
  simp
@[simp] theorem move_move (e g : A → A) (x : U) : move e (move g x) = move (e ∘ g) x := by
  obtain ⟨r,rfl⟩ := mk_surj x
  simp

@[simp] theorem in_atom (w : U) (p : A) : In w (mk (.atom p)) ↔ w = mk (.atom p) := by
  simp [In, mk, Subtype.ext_iff]
@[simp] theorem in_node (w : U) (s : Set ℕ) (f : s → Raw) : In w (mk (.node s f)) ↔ ∃ a, mk (f a) = w := by
  simp [In, mk, Subtype.ext_iff]

theorem move_in (e : A → A) (he : e ∘ e = id) (x y : U) : In (move e x) (move e y) ↔ In x y := by
  have hi : Function.Injective (move e) := by
    intro x y h
    simpa [he] using congrArg (move e) h
  obtain ⟨r,rfl⟩ := mk_surj y
  rw [move_mk]
  cases r with
  | atom i =>
    simp only [Raw.map, in_atom]
    rw [← show move e (mk (.atom i)) = mk (.atom (e i)) from move_mk e _]
    exact hi.eq_iff
  | node s f =>
    simp only [Raw.map, in_node]
    exact exists_congr (fun a => by rw [← move_mk]; exact hi.eq_iff)

theorem countKids (x : U) : Countable {y : U // In y x} := by
  obtain ⟨r,rfl⟩ := mk_surj x
  cases r with
  | atom i =>
    exact (show Function.Injective (fun _ : {y : U // In y (mk (.atom i))} => ()) from by
      intro a b _
      exact Subtype.ext (((in_atom _ _).mp a.property).trans ((in_atom _ _).mp b.property).symm)).countable
  | node s f =>
    exact (show Function.Surjective (fun a : s => (⟨mk (f a), (in_node _ _ _).mpr ⟨a,rfl⟩⟩ : {y : U // In y (mk (.node s f))})) from by
      intro w
      obtain ⟨a,ha⟩ := (in_node _ _ _).mp w.property
      exact ⟨a, Subtype.ext ha⟩).countable

theorem gatherU (p : Set U) (hc : Countable p) : ∃ z, ∀ w, In w z ↔ p w := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat p
  let e := Equiv.ofInjective g hg
  let r (a : Set.range g) := Classical.choose (mk_surj (e.symm a).val)
  have hr (a : Set.range g) : mk (r a) = (e.symm a).val := Classical.choose_spec (mk_surj _)
  refine ⟨mk (.node (Set.range g) r), fun w => (in_node _ _ _).trans ?_⟩
  constructor
  · rintro ⟨i,hi⟩
    rw [hr] at hi
    exact hi ▸ (e.symm i).property
  · intro hw
    refine ⟨e ⟨w,hw⟩, ?_⟩
    rw [hr, e.symm_apply_apply]

structure Ambient where
  U : Type 1
  mem : U → U → Prop
  ext : ∀ {x y}, (∀ w, mem w x ↔ mem w y) → x = y
  count : ∀ x, Countable {y // mem y x}
  gather : ∀ p : Set U, Countable p → ∃ x, ∀ w, mem w x ↔ p w
  sw : ℕ → U → U
  sw_inv : ∀ i x, sw i (sw i x) = x
  sw_comm : ∀ i j x, sw i (sw j x) = sw j (sw i x)
  sw_mem : ∀ i x y, mem (sw i x) (sw i y) ↔ mem x y
  atom : A → U
  atom_inj : Function.Injective atom
  mem_atom : ∀ w p, mem w (atom p) ↔ w = atom p
  sw_atom : ∀ i p, sw i (atom p) = atom (flip i p)

noncomputable def ambient : Ambient where
  U := U
  mem := In
  ext := uext
  count := countKids
  gather := gatherU
  sw i := move (flip i)
  sw_inv i x := by rw [move_move, show flip i ∘ flip i = id from funext (flip_inv i), move_id]
  sw_comm i j x := by simp only [move_move]; rw [show flip i ∘ flip j = flip j ∘ flip i from funext (flip_comm i j)]
  sw_mem i := move_in (flip i) (funext (flip_inv i))
  atom p := mk (.atom p)
  atom_inj := fun _ _ h => tag_eq.mp (congrArg Subtype.val h)
  mem_atom := in_atom
  sw_atom i p := move_mk (flip i) (.atom p)

namespace Ambient
variable {D : Ambient}

abbrev Desc (D : Ambient) := ReflTransGen D.mem

def Few (D : Ambient) (s : Finset ℕ) (y : D.U) : Prop :=
  ∀ ⦃i j⦄, i ∉ s → j ∉ s → D.sw i y ≠ y → D.sw j y ≠ y → i = j

def Thin (D : Ambient) (s : Finset ℕ) (x : D.U) : Prop := ∀ y, D.Desc y x → D.Few s y
def Fixed (D : Ambient) (s : Finset ℕ) (x : D.U) : Prop := ∀ i ∉ s, D.sw i x = x
def Good (D : Ambient) (x : D.U) : Prop := ∃ s, D.Thin s x

theorem thin_mono {s t : Finset ℕ} {x : D.U} (h : s ⊆ t) (hx : D.Thin s x) : D.Thin t x :=
  fun y hy _ _ hi hj => hx y hy (fun hm => hi (h hm)) (fun hm => hj (h hm))

theorem thin_desc {s : Finset ℕ} {x y : D.U} (h : D.Desc y x) (hx : D.Thin s x) : D.Thin s y :=
  fun w hw => hx w (hw.trans h)

theorem good_mem {x y : D.U} (hx : D.Good x) (hy : D.mem y x) : D.Good y := by
  obtain ⟨s,hs⟩ := hx
  exact ⟨s, thin_desc (ReflTransGen.single hy) hs⟩

theorem good_fixed {x : D.U} (hx : D.Good x) : ∃ s, D.Fixed s x ∧ D.Thin s x := by
  classical
  obtain ⟨s,hs⟩ := hx
  by_cases h : ∃ i, i ∉ s ∧ D.sw i x ≠ x
  · obtain ⟨i, hi, hm⟩ := h
    refine ⟨insert i s, ?_, thin_mono (Finset.subset_insert _ _) hs⟩
    intro j hj
    have hj' : j ≠ i ∧ j ∉ s := by simpa only [Finset.mem_insert, not_or] using hj
    by_contra hjm
    exact hj'.1 (hs x .refl hj'.2 hi hjm hm)
  · exact ⟨s, fun i hi => not_not.mp fun hm => h ⟨i,hi,hm⟩, hs⟩

theorem thin_intro {s : Finset ℕ} {x : D.U}
    (h : D.Few s x) (hm : ∀ y, D.mem y x → D.Thin s y) : D.Thin s x := by
  intro w hw
  cases hw with
  | refl => exact h
  | tail hw hy => exact hm _ hy _ hw

theorem fixed_of_mem {x : D.U} {i : ℕ} (h : ∀ w, D.mem (D.sw i w) x → D.mem w x) : D.sw i x = x := by
  apply D.ext
  intro w
  have hm := D.sw_mem i (D.sw i w) x
  rw [D.sw_inv] at hm
  refine hm.trans ⟨h w, fun hw => h (D.sw i w) ?_⟩
  rwa [D.sw_inv]

theorem desc_sw (i : ℕ) {x y : D.U} (h : D.Desc x y) : D.Desc (D.sw i x) (D.sw i y) := by
  induction h with
  | refl => exact .refl
  | tail h hy ih => exact ih.tail ((D.sw_mem _ _ _).mpr hy)

theorem good_sw {x : D.U} (hx : D.Good x) (i : ℕ) : D.Good (D.sw i x) := by
  obtain ⟨s,hs⟩ := hx
  refine ⟨s, fun y hy j k hj hk hm hn => ?_⟩
  have hy' := desc_sw i hy
  rw [D.sw_inv] at hy'
  refine hs _ hy' hj hk (fun h => hm ?_) (fun h => hn ?_)
  all_goals
    have he := congrArg (D.sw i) h
    rw [D.sw_comm i] at he
    simpa only [D.sw_inv] using he

abbrev M (D : Ambient) := {x : D.U // D.Good x}
def E (x y : D.M) := D.mem x.val y.val

theorem mext {x y : D.M} (h : ∀ w, E w x ↔ E w y) : x = y := by
  apply Subtype.ext
  apply D.ext
  intro w
  exact ⟨fun hw => (h ⟨w,good_mem x.property hw⟩).mp hw,
    fun hw => (h ⟨w,good_mem y.property hw⟩).mpr hw⟩

def sm (i : ℕ) (x : D.M) : D.M := ⟨D.sw i x.val, good_sw x.property i⟩
@[simp] theorem sm_inv (i : ℕ) (x : D.M) : sm i (sm i x) = x := Subtype.ext (D.sw_inv i x.val)
@[simp] theorem sm_mem (i : ℕ) (x y : D.M) : E (sm i x) (sm i y) ↔ E x y := D.sw_mem i x.val y.val

theorem sm_fixed (x : D.M) {s : Finset ℕ} (h : D.Fixed s x.val) (i : ℕ) (hi : i ∉ s) : sm i x = x :=
  Subtype.ext (h i hi)

def Sub (x y : D.M) := ∀ z, E z x → E z y

theorem sub_sw (i : ℕ) (x y : D.M) : Sub (sm i x) (sm i y) ↔ Sub x y := by
  constructor
  · intro h z hz
    exact (sm_mem _ _ _).mp (h _ ((sm_mem _ _ _).mpr hz))
  · intro h z hz
    have h' := (sm_mem i z (sm i x)).mpr hz
    rw [sm_inv] at h'
    have he := (sm_mem i (sm i z) y).mpr (h _ h')
    rwa [sm_inv] at he

theorem count_mem (a : D.M) : Countable {x : D.M // E x a} := by
  letI := D.count a.val
  let f (x : {x : D.M // E x a}) : {w // D.mem w a.val} := ⟨x.val.val,x.property⟩
  exact (show Function.Injective f from fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun (z : {w // D.mem w a.val}) => z.val) h))).countable

theorem build {ι : Type*} [Countable ι] (f : ι → D.M) (s : Finset ℕ) (P : D.M → Prop)
    (hp : ∀ x, P x ↔ ∃ i, f i = x)
    (hf : ∀ i ∉ s, ∀ x, P x → P (sm i x)) (ht : ∀ x, P x → D.Thin s x.val) :
    ∃ z : D.M, ∀ x, E x z ↔ P x := by
  let g := fun i => (f i).val
  have hg : Countable (Set.range g) := (show Function.Surjective (fun i => (⟨g i,⟨i,rfl⟩⟩ : Set.range g)) from by
    rintro ⟨_, i, rfl⟩; exact ⟨i,rfl⟩).countable
  obtain ⟨z,hz⟩ := D.gather (Set.range g) hg
  have he (x : D.M) : D.mem x.val z ↔ P x := by
    rw [hz, hp]
    exact exists_congr (fun i => Subtype.ext_iff.symm)
  refine ⟨⟨z, ⟨s, thin_intro ?_ ?_⟩⟩,he⟩
  · intro i j hi hj hm hn
    refine (hm (fixed_of_mem fun w hw => ?_)).elim
    obtain ⟨k,hk⟩ := (hz _).mp hw
    have hs : (sm i (f k)).val = w := by
      change D.sw i (g k) = w
      rw [hk,D.sw_inv]
    rw [← hs]
    exact (he _).mpr (hf i hi _ ((hp _).mpr ⟨k,rfl⟩))
  · intro w hw
    obtain ⟨k,rfl⟩ := (hz w).mp hw
    exact ht _ ((hp _).mpr ⟨k,rfl⟩)

theorem empty_exists (D : Ambient) : ∃ z : D.M, ∀ x : D.M, ¬ E x z := by
  obtain ⟨z,hz⟩ := build (fun i : Empty => i.elim) ∅ (fun _ : D.M => False)
    (fun _ => ⟨False.elim, fun ⟨i,_⟩ => i.elim⟩) (fun _ _ _ h => h.elim) (fun _ h => h.elim)
  exact ⟨z, fun x => (hz x).mp⟩

theorem pair_exists (x y : D.M) : ∃ z : D.M, ∀ w : D.M, E w z ↔ w = x ∨ w = y := by
  classical
  obtain ⟨s,hs,hst⟩ := good_fixed x.property
  obtain ⟨t,ht,htt⟩ := good_fixed y.property
  let f (b : Bool) := if b then x else y
  refine build f (s ∪ t) (fun w => w = x ∨ w = y) ?_ ?_ ?_
  · intro w
    constructor
    · rintro (rfl | rfl)
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
    · rintro ⟨b,rfl⟩; cases b <;> simp [f]
  · intro i hi w hw
    rw [Finset.mem_union, not_or] at hi
    rcases hw with rfl | rfl
    · exact Or.inl (sm_fixed _ hs _ hi.1)
    · exact Or.inr (sm_fixed _ ht _ hi.2)
  · rintro w (rfl | rfl)
    · exact thin_mono Finset.subset_union_left hst
    · exact thin_mono Finset.subset_union_right htt

noncomputable def upair (x y : D.M) : D.M := Classical.choose (pair_exists x y)
@[simp] theorem epair (w x y : D.M) : E w (upair x y) ↔ w = x ∨ w = y := Classical.choose_spec (pair_exists x y) w

theorem union_exists (a : D.M) : ∃ z : D.M, ∀ x : D.M, E x z ↔ ∃ y : D.M, E y a ∧ E x y := by
  obtain ⟨s,hs,hst⟩ := good_fixed a.property
  let I := {y : D.M // E y a}
  letI : Countable I := count_mem a
  letI (y : I) : Countable {x : D.M // E x y.val} := count_mem y.val
  let f (p : Σ y : I, {x : D.M // E x y.val}) := p.2.val
  refine build f s (fun w => ∃ y, E y a ∧ E w y) ?_ ?_ ?_
  · intro w
    exact ⟨fun ⟨y,hy,hw⟩ => ⟨⟨⟨y,hy⟩,⟨w,hw⟩⟩,rfl⟩,
      fun ⟨⟨y,x⟩,h⟩ => ⟨y.val,y.property,h ▸ x.property⟩⟩
  · rintro i hi w ⟨y,hy,hw⟩
    exact ⟨sm i y, sm_fixed a hs i hi ▸ (sm_mem i y a).mpr hy, (sm_mem i w y).mpr hw⟩
  · rintro w ⟨y,hy,hw⟩
    exact thin_desc ((ReflTransGen.single (show D.mem w.val y.val from hw)).tail hy) hst

theorem desc_atom {x : D.U} (p : A) (h : D.Desc x (D.atom p)) : x = D.atom p := by
  generalize he : D.atom p = z at h
  induction h with
  | refl => rfl
  | tail h hw ih =>
    have hb := (D.mem_atom _ p).mp (he.symm ▸ hw)
    exact (ih hb.symm).trans (hb.trans he)

theorem thin_atom (p : A) : D.Thin ∅ (D.atom p) := by
  intro w hw i j hi hj hm hn
  rw [desc_atom p hw] at hm hn
  have hk (k : ℕ) (h : D.sw k (D.atom p) ≠ D.atom p) : k = p.1 := by
    by_contra hne
    apply h
    rw [D.sw_atom]
    congr 1
    simp [flip,Ne.symm hne]
  exact (hk _ hm).trans (hk _ hn).symm

def ma (p : A) : D.M := ⟨D.atom p, ∅, thin_atom p⟩
@[simp] theorem sm_ma (i : ℕ) (p : A) : sm i (ma p : D.M) = ma (flip i p) := Subtype.ext (D.sw_atom i p)

theorem ma_inj : Function.Injective (ma (D := D)) := fun _ _ h => D.atom_inj (congrArg Subtype.val h)

theorem all_atoms (D : Ambient) : ∃ a : D.M, ∀ p : A, E (ma p) a := by
  obtain ⟨a,ha⟩ := build (ma (D := D)) ∅ (fun x => ∃ p, ma p = x) (fun _ => Iff.rfl)
    (by rintro i hi x ⟨p,rfl⟩; exact ⟨flip i p, (sm_ma i p).symm⟩)
    (by rintro x ⟨p,rfl⟩; exact thin_atom p)
  exact ⟨a, fun p => (ha (ma p)).mpr ⟨p,rfl⟩⟩

theorem pair_moved (i j : ℕ) (hij : i ≠ j) (t : D.M)
    (ht : ∀ z, E z t ↔ z = ma (i,false) ∨ z = ma (j,false)) : D.sw i t.val ≠ t.val := by
  intro h
  have h' : sm i t = t := Subtype.ext h
  have hm := (sm_mem i (ma (i,false)) t).mpr ((ht _).mpr (Or.inl rfl))
  rw [h',sm_ma] at hm
  rcases (ht _).mp hm with h1 | h2
  · have hh := congrArg Prod.snd (ma_inj h1)
    simp [flip] at hh
  · exact hij (congrArg Prod.fst (ma_inj h2))

theorem no_prod (D : Ambient) : ¬ (∀ a b : D.M, ∃ p, ∀ w, E w p ↔ ∃ x y, E x a ∧ E y b ∧ ∃ s t,
      (∀ z, E z s ↔ z = x) ∧ (∀ z, E z t ↔ z = x ∨ z = y) ∧ (∀ z, E z w ↔ z = s ∨ z = t)) := by
  classical
  intro h
  obtain ⟨a,ha⟩ := all_atoms D
  obtain ⟨p,hp⟩ := h a a
  obtain ⟨s,hs⟩ := p.property
  obtain ⟨i,_,hi⟩ := (Set.infinite_univ : (Set.univ : Set ℕ).Infinite).exists_notMem_finset s
  obtain ⟨j,_,hj⟩ := (Set.infinite_univ : (Set.univ : Set ℕ).Infinite).exists_notMem_finset (insert i s)
  have hj' : j ≠ i ∧ j ∉ s := by simpa only [Finset.mem_insert,not_or] using hj
  let x := ma (D := D) (i,false)
  let y := ma (D := D) (j,false)
  let v := upair x x
  let t := upair x y
  let w := upair v t
  have hw : E w p := (hp w).mpr ⟨x,y,ha _,ha _,v,t,by simp [v],by simp [t],by simp [w]⟩
  have ht : D.mem t.val w.val := (epair _ _ _).mpr (Or.inr rfl)
  have hthin := hs t.val ((ReflTransGen.single ht).tail hw)
  exact hj'.1 ((hthin hi hj'.2 (pair_moved i j (Ne.symm hj'.1) t (by simp [t,x,y]))
    (pair_moved j i hj'.1 t (by simp [t,x,y,or_comm]))).symm)

theorem fixed_params {k : ℕ} (v : Fin k → D.M) : ∃ s, ∀ j, D.Fixed s (v j).val := by
  classical
  choose t ht using fun j => good_fixed (v j).property
  refine ⟨Finset.univ.biUnion t, fun j i hi => (ht j).1 i ?_⟩
  exact fun h => hi (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩)

theorem image_exists {k : ℕ} (a c : D.M) (v : Fin k → D.M) (F : D.M → D.M → Prop)
    (hF : ∀ i, (∀ j, sm i (v j) = v j) → sm i c = c → ∀ x y, F x y → F (sm i x) (sm i y))
    (hSub : ∀ x y, F x y → Sub y c) (h : ∀ x, E x a → ∃! y, F x y) :
    ∃ z : D.M, ∀ y, E y z ↔ ∃ x, E x a ∧ F x y := by
  classical
  obtain ⟨sa,haf,hat⟩ := good_fixed a.property
  obtain ⟨sc,hcf,hct⟩ := good_fixed c.property
  obtain ⟨sv,hv⟩ := fixed_params v
  let s := (sa ∪ sc) ∪ sv
  have ha : sa ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have hc : sc ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have hvs : sv ⊆ s := Finset.subset_union_right
  let I := {x : D.M // E x a}
  letI : Countable I := count_mem a
  let f (x : I) := Classical.choose (h x.val x.property)
  have fs (x : I) : F x.val (f x) := (Classical.choose_spec (h x.val x.property)).1
  have inv (i : ℕ) (hi : i ∉ s) : ∀ x y, F x y → F (sm i x) (sm i y) :=
    hF i (fun j => sm_fixed _ (hv j) _ (fun hh => hi (hvs hh))) (sm_fixed _ hcf _ (fun hh => hi (hc hh)))
  refine build f s (fun y => ∃ x, E x a ∧ F x y) ?_ ?_ ?_
  · intro y
    constructor
    · rintro ⟨x,hx,hxy⟩
      exact ⟨⟨x,hx⟩,(h x hx).unique (fs ⟨x,hx⟩) hxy⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,fs x⟩
  · rintro i hi y ⟨x,hx,hxy⟩
    exact ⟨sm i x, sm_fixed a haf i (fun hh => hi (ha hh)) ▸ (sm_mem i x a).mpr hx, inv i hi x y hxy⟩
  · rintro y ⟨x,hx,hxy⟩
    refine thin_intro ?_ (fun w hw => ?_)
    · have hm (i : ℕ) (hi : i ∉ s) (he : D.sw i y.val ≠ y.val) : D.sw i x.val ≠ x.val := by
        intro hh
        have hsx : sm i x = x := Subtype.ext hh
        have hh' := inv i hi x y hxy
        rw [hsx] at hh'
        exact he (congrArg Subtype.val ((h x hx).unique hh' hxy))
      intro i j hi hj hmi hmj
      have hx' : D.mem x.val a.val := hx
      exact (thin_mono ha hat) x.val (.single hx') hi hj (hm i hi hmi) (hm j hj hmj)
    · let wm : D.M := ⟨w,good_mem y.property hw⟩
      have hwc : D.mem w c.val := hSub x y hxy wm hw
      exact thin_desc (.single hwc) (thin_mono hc hct)

end Ambient

section
variable {M : Type*} (E : M → M → Prop)

abbrev str : memLanguage.Structure M where
  funMap f := Empty.elim f
  RelMap r xs := E (xs ⟨0, r.down.symm ▸ (by decide : 0 < 2)⟩) (xs ⟨1, r.down.symm ▸ (by decide : 1 < 2)⟩)

abbrev Br {α : Type} {n : ℕ} (φ : BF α n) (v : α → M) (xs : Fin n → M) : Prop :=
  @BoundedFormula.Realize _ M (str E) α n φ v xs
abbrev Fr {α : Type} (φ : memLanguage.Formula α) (v : α → M) := @Formula.Realize _ M (str E) α φ v

@[local simp] theorem mem_real {α : Type} {n : ℕ} (x y : α ⊕ Fin n) (v : α → M) (xs : Fin n → M) :
    Br E (memAtom x y) v xs ↔ E (Sum.elim v xs x) (Sum.elim v xs y) := Iff.rfl
@[local simp] theorem varMem_real {α : Type} {n : ℕ} (x y : Fin n) (v : α → M) (xs : Fin n → M) :
    Br E (varMem x y) v xs ↔ E (xs x) (xs y) := Iff.rfl
@[local simp] theorem varEq_real {α : Type} {n : ℕ} (x y : Fin n) (v : α → M) (xs : Fin n → M) :
    Br E (varEq x y) v xs ↔ xs x = xs y := Iff.rfl
@[local simp] theorem subset_real {α : Type} {n : ℕ} (x y : Fin n) (v : α → M) (xs : Fin n → M) :
    Br E (subsetFormula x y) v xs ↔ ∀ z, E z (xs x) → E z (xs y) := by
  simp [Br, subsetFormula, memGuard, mem_real]
@[local simp] theorem pair_real {n : ℕ} (p x y : Fin n) (v : Empty → M) (xs : Fin n → M) :
    Br E (pairFormula p x y) v xs ↔ ∀ z, E z (xs p) ↔ z = xs x ∨ z = xs y := by
  simp [Br, pairFormula, varMem_real, varEq_real]
@[local simp] theorem kur_real {n : ℕ} (p x y : Fin n) (v : Empty → M) (xs : Fin n → M) :
    Br E (kuratowskiFormula p x y) v xs ↔ ∃ s t,
      (∀ z, E z s ↔ z = xs x) ∧ (∀ z, E z t ↔ z = xs x ∨ z = xs y) ∧
      (∀ z, E z (xs p) ↔ z = s ∨ z = t) := by
  simp [Br, kuratowskiFormula, pair_real, and_assoc]
@[local simp] theorem rfalse {α : Type} {n : ℕ} (v : α → M) (xs : Fin n → M) : Br E .falsum v xs ↔ False := Iff.rfl

theorem ext_real : @Sentence.Realize _ M (str E) extensionalityAxiom ↔
    ∀ a b : M, ((∀ z, E z a → E z b) ∧ (∀ z, E z b → E z a)) → a = b := by
  simp [Sentence.Realize, Formula.Realize, extensionalityAxiom, Fin.snoc]

theorem empty_real : @Sentence.Realize _ M (str E) emptySetAxiom ↔ ∃ a : M, ∀ z, ¬ E z a := by
  simp [Sentence.Realize, Formula.Realize, emptySetAxiom, Fin.snoc]

theorem pair_axiom_real : @Sentence.Realize _ M (str E) pairingAxiom ↔
    ∀ a b : M, ∃ p, ∀ z, E z p ↔ z = a ∨ z = b := by
  simp [Sentence.Realize, Formula.Realize, pairingAxiom, Fin.snoc]

theorem union_real : @Sentence.Realize _ M (str E) unionAxiom ↔
    ∀ a : M, ∃ s, ∀ x, E x s ↔ ∃ y, E y a ∧ E x y := by
  simp [Sentence.Realize, Formula.Realize, unionAxiom, Fin.snoc]

theorem prod_real : @Sentence.Realize _ M (str E) productSentence ↔
    ∀ a b : M, ∃ p, ∀ w, E w p ↔ ∃ x y, E x a ∧ E y b ∧ ∃ s t,
      (∀ z, E z s ↔ z = x) ∧ (∀ z, E z t ↔ z = x ∨ z = y) ∧ (∀ z, E z w ↔ z = s ∨ z = t) := by
  simp [Sentence.Realize, Formula.Realize, productSentence, Fin.snoc, and_assoc]

@[local simp] theorem rm_real {k n : ℕ} (φ : memLanguage.Formula (Fin k ⊕ Fin 2)) (x y c : Fin n)
    (v : Fin k → M) (xs : Fin n → M) :
    Br E (replacementMatrix φ x y c) v xs ↔
      Fr E φ (Sum.elim v (fun i => if i = 0 then xs x else xs y)) ∧
      (∀ z, E z (xs y) → E z (xs c)) := by
  let ρ : (Fin k ⊕ Fin 2) → (Fin k ⊕ Fin n) := Sum.map id (fun i => if i = 0 then x else y)
  change Br E (BoundedFormula.relabel ρ φ ⊓ subsetFormula y c) v xs ↔ _
  simp only [Br, BoundedFormula.realize_inf, subset_real, BoundedFormula.realize_relabel,
    Formula.boundedFormula_realize_eq_realize, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  have h : Sum.elim v xs ∘ ρ = Sum.elim v (fun i => if i = 0 then xs x else xs y) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => by_cases hi : i = 0 <;> simp [ρ, hi]
  rw [h]

theorem repl_real {k : ℕ} (φ : memLanguage.Formula (Fin k ⊕ Fin 2)) :
    @Sentence.Realize _ M (str E) (replacementAxiom φ) ↔
      ∀ (v : Fin k → M) (a c : M),
      let F (x y : M) := Fr E φ (Sum.elim v (fun i => if i = 0 then x else y)) ∧ ∀ z, E z y → E z c
      (∀ x, E x a → ∃! y, F x y) → ∃ r, ∀ y, E y r ↔ ∃ x, E x a ∧ F x y := by
  letI := str E
  let uniqueValue : BF (Fin k) 3 := .ex (replacementMatrix (n := 4) φ 2 3 1 ⊓
      BoundedFormula.all ((replacementMatrix (n := 5) φ 2 4 1).imp (varEq 4 3)))
  let inImage : BF (Fin k) 4 := .ex (varMem 4 0 ⊓ replacementMatrix (n := 5) φ 4 3 1)
  let body : BF (Fin k) 2 := (BoundedFormula.all ((varMem 2 0).imp uniqueValue)).imp
      (.ex (.all ((varMem 3 2).iff inImage)))
  let F (v : Fin k → M) (c x y : M) := Fr E φ (Sum.elim v (fun i => if i = 0 then x else y)) ∧ ∀ z, E z y → E z c
  let P (v : Fin k → M) (a c : M) := (∀ x, E x a → ∃! y, F v c x y) → ∃ r, ∀ y, E y r ↔ ∃ x, E x a ∧ F v c x y
  change Fr E (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) body).alls default ↔ ∀ v a c, P v a c
  unfold Fr
  rw [BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_relabel, Sum.elim_comp_inr]
  change (∀ xs : Fin (k+2) → M, Br E body (xs ∘ Fin.castAdd 2) (xs ∘ Fin.natAdd k)) ↔ _
  have hr (v : Fin k → M) (xs : Fin 2 → M) : Br E body v xs ↔ P v (xs 0) (xs 1) := by
    simp [Br, body, uniqueValue, inImage, P, F, Fin.snoc, ExistsUnique, and_assoc]
  simp only [hr]
  constructor
  · intro h v a c
    have he := h (Fin.append v ![a,c])
    have hv : Fin.append v ![a,c] ∘ Fin.castAdd 2 = v := funext (Fin.append_left _ _)
    rw [hv] at he
    simpa [Function.comp_def] using he
  · intro h xs
    apply h

end

namespace Ambient
variable {D : Ambient}

instance modelStr (D : Ambient) : memLanguage.Structure D.M := str E

instance (D : Ambient) : Nonempty D.M := ⟨ma (0,false)⟩

def aut (i : ℕ) : D.M ≃[memLanguage] D.M where
  toFun := sm i
  invFun := sm i
  left_inv := sm_inv i
  right_inv := sm_inv i
  map_fun' f := Empty.elim f
  map_rel' _ _ := sm_mem i _ _

theorem repl_holds {k : ℕ} (φ : memLanguage.Formula (Fin k ⊕ Fin 2)) : D.M ⊨ replacementAxiom φ := by
  apply (repl_real E φ).mpr
  intro v a c F h
  refine image_exists a c v F ?_ (fun _ _ h => h.2) h
  intro i hv hc x y hxy
  have hh := (aut (D := D) i).toElementaryEmbedding.map_formula φ (Sum.elim v (fun j => if j = 0 then x else y))
  have he : (aut (D := D) i).toElementaryEmbedding ∘ Sum.elim v (fun j : Fin 2 => if j = 0 then x else y) =
      Sum.elim v (fun j => if j = 0 then sm i x else sm i y) := by
    funext j
    rcases j with j | j
    · exact hv j
    · change sm i (if j = 0 then x else y) = (if j = 0 then sm i x else sm i y)
      by_cases hj : j = 0 <;> simp [hj]
  rw [he] at hh
  exact ⟨hh.mpr hxy.1, hc ▸ (sub_sw i y c).mpr hxy.2⟩

instance (D : Ambient) : D.M ⊨ fReR0 where
  realize_of_mem := by
    intro σ hs
    rcases hs with h|h|h|h|⟨k,φ,_,h⟩
    · subst σ
      exact (ext_real E).mpr fun a b h => mext (fun w => ⟨h.1 w,h.2 w⟩)
    · subst σ
      exact (empty_real E).mpr (empty_exists D)
    · subst σ
      exact (pair_axiom_real E).mpr pair_exists
    · subst σ
      exact (union_real E).mpr union_exists
    · subst σ
      exact repl_holds φ

theorem countermodel (D : Ambient) : (fReR0 ∪ {productSentence.not}).IsSatisfiable := by
  haveI : D.M ⊨ (fReR0 ∪ {productSentence.not}) := by
    constructor
    intro σ hs
    rcases hs with h | h
    · exact Theory.realize_sentence_of_mem fReR0 h
    · have he : σ = productSentence.not := h
      subst σ
      intro hh
      exact no_prod D ((prod_real E).mp hh)
  exact Theory.Model.isSatisfiable D.M

end Ambient
end OMA185143

open FirstOrder FirstOrder.Language OMA.S_mo_185143

theorem OMA.solution : type_of% @OMA.S_mo_185143.main := by
  intro h
  exact (Theory.models_iff_not_satisfiable productSentence).mp h (OMA185143.Ambient.countermodel OMA185143.ambient)
