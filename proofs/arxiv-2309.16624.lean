import OMAStatements.S_arxiv_2309_16624

namespace OMAMajority
open Finset SimpleGraph
open scoped Classical
variable {V C : Type*}

abbrev Paint (V C : Type*) := Sym2 V → Option C
noncomputable def hit (v : V) (e : Sym2 V) : ℤ := if v ∈ e then 1 else 0
noncomputable def mark (v x : V) : ℤ := if v = x then 1 else 0
noncomputable def bal (S : Finset (Sym2 V)) (p : Sym2 V → ℤ) (v : V) : ℤ := ∑ e ∈ S, p e * hit v e

def Aligned (x y : ℤ) := (0 ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ 0)

def Trail (S : Finset (Sym2 V)) (p : Sym2 V → ℤ) (x : V) (r : ℤ) (T : Finset (Sym2 V)) : Prop :=
  T ⊆ S ∧ (∃ z s, (s = 1 ∨ s = -1) ∧ ∀ v, bal T p v = r * mark v x + s * mark v z) ∧
  (∀ v, Aligned (bal T p v) (bal S p v)) ∧ 0 < r * bal T p x

lemma hit_pair (x y v : V) (h : x ≠ y) : hit v s(x,y) = mark v x + mark v y := by
  by_cases hx : v = x <;> by_cases hy : v = y <;> simp_all [hit, mark, Sym2.mem_iff]

lemma bal_add {S : Finset (Sym2 V)} {p : Sym2 V → ℤ} {x y : V}
    (hne : x ≠ y) (he : s(x,y) ∉ S) (v : V) :
    bal (insert s(x,y) S) p v = bal S p v + p s(x,y) * (mark v x + mark v y) := by
  rw [bal, sum_insert he, hit_pair _ _ _ hne, add_comm]
  rfl

lemma bal_diff {S T : Finset (Sym2 V)} (p : Sym2 V → ℤ) (ht : T ⊆ S) (v : V) :
    bal (S \ T) p v = bal S p v - bal T p v := by
  have h := sum_sdiff (f := fun e => p e * hit v e) ht
  dsimp [bal]
  omega

lemma bal_sign_edge {S : Finset (Sym2 V)} {p : Sym2 V → ℤ} {x : V}
    (hp : ∀ e ∈ S, p e = 1 ∨ p e = -1) (t : ℤ) (ht : t = 1 ∨ t = -1)
    (h : 0 < t * bal S p x) : ∃ e ∈ S, x ∈ e ∧ p e = t := by
  by_contra! hn
  have hh : ∑ e ∈ S, t * (p e * hit x e) ≤ ∑ _e ∈ S, (0 : ℤ) := by
    apply sum_le_sum
    intro e he
    by_cases hm : x ∈ e
    · have hne := hn e he hm
      rcases ht with rfl | rfl <;> rcases hp e he with hps | hps <;> simp_all [hit]
    · simp [hit, hm]
  rw [← mul_sum, sum_const_zero] at hh
  exact (not_lt_of_ge hh) h

lemma mem_pair {e : Sym2 V} {x : V} (hx : x ∈ e) (hn : ¬ e.IsDiag) : ∃ y, x ≠ y ∧ e = s(x,y) := by
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact ⟨y, by simpa using hn, rfl⟩

lemma trail_complete {S : Finset (Sym2 V)} {p : Sym2 V → ℤ}
    (hp : ∀ e ∈ S, (p e = 1 ∨ p e = -1) ∧ ¬e.IsDiag)
    {x : V} {r : ℤ} (hr : r = 1 ∨ r = -1) (hx : 0 < r * bal S p x) :
    ∀ n (T : Finset (Sym2 V)) (z : V) (t : ℤ), (S \ T).card = n → T ⊆ S →
      (t = 1 ∨ t = -1) → (∀ v, bal T p v = r * mark v x + t * mark v z) →
      ∃ U : Finset (Sym2 V), T ⊆ U ∧ Trail S p x r U := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T z t hn hT ht hbal
    by_cases ha : Aligned (bal T p z) (bal S p z) ∧ (z ≠ x ∨ t = r)
    · refine ⟨T, Subset.rfl, hT, ⟨z,t,ht,hbal⟩, fun v => ?_, ?_⟩
      · by_cases hv : v = z
        · simpa [hv] using ha.1
        by_cases hvx : v = x
        · subst v
          rw [hbal, mark, if_pos rfl, mark, if_neg hv, mul_one, mul_zero, add_zero]
          unfold Aligned
          rcases hr with rfl | rfl <;> simp at hx ⊢ <;> omega
        · rw [hbal]
          simp [mark, hv, hvx, Aligned]
          omega
      · rw [hbal]
        by_cases hz : x = z
        · have htr := ha.2.resolve_left (fun h => h hz.symm)
          rw [htr]
          rcases hr with rfl | rfl <;> simp [mark, hz]
        · rcases hr with rfl | rfl <;> simp [mark, hz]
    · have hh : 0 < (-t) * bal (S \ T) p z := by
        rw [bal_diff p hT, hbal]
        rw [hbal] at ha
        by_cases hz : z = x <;> rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;>
          simp [mark, hz, Aligned] at ha hx ⊢ <;> omega
      obtain ⟨e, he, hz, hs⟩ := bal_sign_edge (fun e he => (hp e (mem_sdiff.mp he).1).1)
        (-t) (by rcases ht with rfl | rfl <;> simp) hh
      obtain ⟨y, hy, rfl⟩ := mem_pair hz (hp e (mem_sdiff.mp he).1).2
      obtain ⟨heS, heT⟩ := mem_sdiff.mp he
      have hlt : (S \ insert s(z,y) T).card < n := by
        rw [← hn]
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro a ha
          exact mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1, fun ht => (mem_sdiff.mp ha).2 (mem_insert_of_mem ht)⟩
        · intro h
          have h' : s(z,y) ∈ S \ insert s(z,y) T := h.symm ▸ he
          exact (mem_sdiff.mp h').2 (mem_insert_self _ _)
      obtain ⟨U, hU, htrail⟩ := ih _ hlt (insert s(z,y) T) y (-t) rfl (insert_subset heS hT)
        (by rcases ht with rfl | rfl <;> simp) (fun v => by
          rw [bal_add hy heT, hbal, hs]
          ring)
      exact ⟨U, (subset_insert _ _).trans hU, htrail⟩

lemma take_trail {S : Finset (Sym2 V)} {p : Sym2 V → ℤ}
    (hp : ∀ e ∈ S, (p e = 1 ∨ p e = -1) ∧ ¬e.IsDiag)
    {x y : V} {r : ℤ} (he : s(x,y) ∈ S) (hcol : p s(x,y) = r)
    (hx : 0 < r * bal S p x) : ∃ U, s(x,y) ∈ U ∧ Trail S p x r U := by
  have hr : r = 1 ∨ r = -1 := hcol ▸ (hp _ he).1
  obtain ⟨U,hU,ht⟩ := trail_complete hp hr hx _ {s(x,y)} y r rfl
    (singleton_subset_iff.mpr he) hr (fun v => by
      have hne : x ≠ y := by simpa using (hp _ he).2
      simp [bal, hcol, hit_pair _ _ _ hne, mul_add])
  exact ⟨U, hU (mem_singleton_self _), ht⟩

lemma reserve {S : Finset (Sym2 V)} {p : Sym2 V → ℤ} {w u v : V} {e : Sym2 V}
    (heu : u ≠ w) (hev : v ≠ w) (huv : u ≠ v)
    (hu : 0 < bal S p u) (hv : 0 < bal S p v)
    (hfirst : ∃ T, e ∈ T ∧ Trail S p w (-1) T)
    (hp : ∀ e ∈ S, (p e = 1 ∨ p e = -1) ∧ ¬e.IsDiag) :
    ∃ U ⊆ S, e ∉ U ∧ (∀ x, Aligned (bal U p x) (bal S p x)) ∧
      bal U p w ≥ -1 ∧ (bal S p w = -1 → bal U p w = 0) ∧
      (0 < bal U p u ∨ (bal U p u = 0 ∧ 0 < bal U p v)) := by
  obtain ⟨T, heT, hT, ⟨z,s,hs,hbal⟩, ha, hpos⟩ := hfirst
  let R := S \ T
  have hR : R ⊆ S := sdiff_subset
  have hRbal (x : V) : bal R p x = bal S p x - bal T p x := bal_diff p hT x
  have hchoose : ∃ x, (x = u ∨ x = v) ∧ 0 < bal R p x := by
    by_cases hz : z = u
    · subst z
      refine ⟨v, Or.inr rfl, ?_⟩
      rw [hRbal, hbal]
      simpa [mark, hev, huv.symm] using hv
    · refine ⟨u, Or.inl rfl, ?_⟩
      rw [hRbal, hbal]
      simpa [mark, heu, Ne.symm hz] using hu
  obtain ⟨x,hx,hRx⟩ := hchoose
  have hxw : w ≠ x := by rcases hx with rfl | rfl <;> exact Ne.symm (by assumption)
  have hpR : ∀ e ∈ R, (p e = 1 ∨ p e = -1) ∧ ¬e.IsDiag := fun e he => hp e (hR he)
  obtain ⟨q,hq,hxq,hqcol⟩ := bal_sign_edge (fun e he => (hpR e he).1) 1 (Or.inl rfl) (by simpa using hRx)
  obtain ⟨y,_,rfl⟩ := mem_pair hxq (hpR q hq).2
  obtain ⟨U,_,hU,⟨t,r,hr,hUbal⟩,hal,hstart⟩ := take_trail hpR hq hqcol (by simpa using hRx)
  have hfin (q : V) : Aligned (bal U p q) (bal S p q) := by
    have h₁ := ha q
    have h₂ := hal q
    rw [hRbal] at h₂
    unfold Aligned at *
    omega
  refine ⟨U, hU.trans hR, fun he => (mem_sdiff.mp (hU he)).2 heT, hfin, ?_, ?_, ?_⟩
  · rw [hUbal, mark, if_neg hxw]
    rcases hr with rfl | rfl <;> by_cases ht : w = t <;> simp [mark, ht]
  · intro h
    have hh := hal w
    rw [hRbal, h] at hh
    have hh' := ha w
    rw [h] at hh'
    unfold Aligned at *
    omega
  · have hh := hfin u
    unfold Aligned at hh
    rcases hx with rfl | rfl <;> simp at hstart
    · exact Or.inl hstart
    · omega

inductive Route (r : V → V → Prop) : V → V → List V → Prop
  | nil (x) : Route r x x []
  | cons {x y z l} : r x y → Route r y z l → Route r x z (y :: l)

abbrev Reaches (r : V → V → Prop) (x y : V) : Prop := ∃ l, Route r x y l

lemma Route.suffix {r : V → V → Prop} {x z : V} {l : List V} (h : Route r x z l)
    (hn : (x::l).Nodup) {y : V} (hy : y ∈ x::l) : ∃ m, Route r y z m ∧ (y::m).Nodup := by
  induction h with
  | nil x => simp at hy; subst y; exact ⟨[], .nil x, hn⟩
  | @cons x t z l h₁ h₂ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, .cons h₁ h₂, hn⟩
    · exact ih (List.nodup_cons.mp hn).2 hy

lemma Route.simple {r : V → V → Prop} {x z : V} {l : List V} (h : Route r x z l) :
    ∃ m, Route r x z m ∧ (x::m).Nodup := by
  induction h with
  | nil x => exact ⟨[], .nil x, by simp⟩
  | @cons x t z l h₁ h₂ ih =>
    obtain ⟨m, hm, hn⟩ := ih
    by_cases hx : x ∈ t::m
    · exact hm.suffix hn hx
    · exact ⟨_, .cons h₁ hm, List.nodup_cons.mpr ⟨hx,hn⟩⟩

lemma Route.map {r r' : V → V → Prop} {x z : V} {l : List V} (h : Route r x z l)
    (hm : ∀ u v, u ∈ x::l → v ∈ l → r u v → r' u v) : Route r' x z l := by
  induction h with
  | nil x => exact .nil x
  | @cons x t z l h₁ h₂ ih =>
    exact .cons (hm x t (by simp) (by simp) h₁)
      (ih (fun u v hu hv => hm u v (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv)))

lemma Reaches.map {r r' : V → V → Prop} {x z : V} (h : Reaches r x z)
    (hm : ∀ u v, r u v → r' u v) : Reaches r' x z := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l, hl.map (fun u v _ _ huv => hm u v huv)⟩

lemma Route.append {r : V → V → Prop} {x y z : V} {l m : List V}
    (h : Route r x y l) (hm : Route r y z m) : Route r x z (l ++ m) := by
  induction h with
  | nil x => exact hm
  | cons ha _ ih => exact .cons ha (ih hm)

lemma Reaches.append {r : V → V → Prop} {x y z : V}
    (h : Reaches r x y) (hm : Reaches r y z) : Reaches r x z := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := hm
  exact ⟨_, hl.append hm⟩

lemma Route.end_mem {r : V → V → Prop} {x z : V} {l : List V} (hr : Route r x z l) : z ∈ x::l := by
  induction hr with
  | nil x => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

noncomputable def rotate (c : Paint V C) (w x y : V) (a : C) : Paint V C :=
  Function.update (Function.update c s(w,y) none) s(w,x) (some a)

lemma rotate_other {c : Paint V C} {w x y : V} {a : C} {e : Sym2 V}
    (h₁ : e ≠ s(w,x)) (h₂ : e ≠ s(w,y)) : rotate c w x y a e = c e := by
  simp [rotate, Function.update_of_ne, h₁, h₂]

variable [Fintype V]

noncomputable def load (c : Paint V C) (v : V) (a : C) : ℤ :=
  ∑ e : Sym2 V, if c e = some a then hit v e else 0

def Good (f : V → ℤ) (c : Paint V C) : Prop :=
  (∀ v, c s(v,v) = none) ∧ ∀ v a, load c v a ≤ f v

def gap (f : V → ℤ) (c : Paint V C) (v : V) (a : C) : Prop := load c v a < f v

def Extends (f : V → ℤ) (c d : Paint V C) (e : Sym2 V) : Prop :=
  Good f d ∧ ∀ p, d p ≠ none ↔ p = e ∨ c p ≠ none

noncomputable def two (c : Paint V C) (a b : C) : Finset (Sym2 V) :=
  univ.filter (fun e => c e = some a ∨ c e = some b)
noncomputable def sign (c : Paint V C) (b : C) (e : Sym2 V) : ℤ := if c e = some b then 1 else -1
noncomputable def flip (c : Paint V C) (a b : C) (U : Finset (Sym2 V)) (e : Sym2 V) : Option C :=
  if e ∈ U then (if c e = some b then some a else some b) else c e

lemma bal_two (c : Paint V C) {a b : C} (hab : a ≠ b) (v : V) :
    bal (two c a b) (sign c b) v = load c v b - load c v a := by
  simp only [bal, two, sum_filter, load, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ha : c e = some a
  · simp [ha,hab,sign]
  · by_cases hb : c e = some b <;> simp [ha,hb,hab.symm,sign]

lemma flip_load (c : Paint V C) {a b : C} (hab : a ≠ b) {U : Finset (Sym2 V)}
    (hU : U ⊆ two c a b) (v : V) (j : C) :
    load (flip c a b U) v j = load c v j +
      (if j = a then 1 else if j = b then -1 else 0) * bal U (sign c b) v := by
  let m : ℤ := if j = a then 1 else if j = b then -1 else 0
  change _ = _ + m * _
  have hu : univ.filter (fun e => e ∈ U) = U := by ext; simp
  rw [load, load, bal, mul_sum, ← hu, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ U
  · have hh : c e = some a ∨ c e = some b := (mem_filter.mp (hU he)).2
    rcases hh with ha | hb
    · by_cases hja : j = a
      · subst j; simp [flip, sign, m, he, ha, hab, hab.symm]
      by_cases hjb : j = b
      · subst j; simp [flip, sign, m, he, ha, hab, hab.symm]
      · simp [flip, sign, m, he, ha, hab, hja, hjb, Ne.symm hja, Ne.symm hjb]
    · by_cases hja : j = a
      · subst j; simp [flip, sign, m, he, hb, hab.symm]
      by_cases hjb : j = b
      · subst j; simp [flip, sign, m, he, hb, hab, hab.symm]
      · simp [flip, sign, m, he, hb, hja, hjb, Ne.symm hja, Ne.symm hjb]
  · simp [flip, he]

lemma flip_dom (c : Paint V C) (a b : C) {U : Finset (Sym2 V)}
    (hU : U ⊆ two c a b) (e : Sym2 V) : flip c a b U e ≠ none ↔ c e ≠ none := by
  by_cases he : e ∈ U
  · rcases (mem_filter.mp (hU he)).2 with h | h <;> simp [flip, he, h] <;> split <;> simp
  · simp [flip, he]

lemma flip_other {c : Paint V C} {a b j : C} {U : Finset (Sym2 V)}
    (hU : U ⊆ two c a b) (e : Sym2 V) (hj : j ≠ a ∧ j ≠ b) :
    flip c a b U e = some j ↔ c e = some j := by
  by_cases he : e ∈ U
  · rcases (mem_filter.mp (hU he)).2 with h | h <;>
      simp [flip, he, h, hj.1.symm, hj.2.symm] <;> split <;> simp [hj.1.symm, hj.2.symm]
  · simp [flip, he]

lemma flip_good {f : V → ℤ} {c : Paint V C} {a b : C} (hab : a ≠ b)
    (hc : Good f c) {U : Finset (Sym2 V)} (hU : U ⊆ two c a b)
    (hal : ∀ v, Aligned (bal U (sign c b) v) (bal (two c a b) (sign c b) v)) :
    Good f (flip c a b U) := by
  refine ⟨fun v => ?_, fun v j => ?_⟩
  · simpa [hc.1] using (not_congr (flip_dom c a b hU s(v,v))).mpr (by simp [hc.1])
  · have ha := hc.2 v a
    have hb := hc.2 v b
    have hh := hal v
    rw [bal_two c hab] at hh
    unfold Aligned at hh
    rw [flip_load c hab hU]
    by_cases hj : j = a
    · subst j; simp; omega
    by_cases hjb : j = b
    · subst j; simp [hab.symm]; omega
    · simp [hj,hjb,hc.2]

lemma load_update (c : Paint V C) (e : Sym2 V) (b : Option C) (v : V) (a : C) :
    load (Function.update c e b) v a = load c v a +
       (if b = some a then hit v e else 0) - (if c e = some a then hit v e else 0) := by
  let w (d : Paint V C) (p : Sym2 V) := if d p = some a then hit v p else 0
  change ∑ p, w (Function.update c e b) p = _
  have he : e ∈ (univ : Finset (Sym2 V)) := mem_univ e
  rw [← sum_erase_add _ _ he, load, ← sum_erase_add _ _ he]
  have hh : ∑ p ∈ univ.erase e, w (Function.update c e b) p = ∑ p ∈ univ.erase e, w c p := by
    apply sum_congr rfl
    intro p hp
    simp [w, Function.update_of_ne (ne_of_mem_erase hp)]
  rw [hh]
  simp [w]
  omega

lemma fill {f : V → ℤ} {c : Paint V C} {w x : V} {a : C} (hc : Good f c) (hwx : w ≠ x)
    (hw : gap f c w a) (hx : gap f c x a) : ∃ d, Extends f c d s(w,x) := by
  refine ⟨Function.update c s(w,x) (some a), ⟨?_, ?_⟩, ?_⟩
  · intro v
    have hn : s(v,v) ≠ s(w,x) := by simp; grind
    simpa [Function.update_of_ne hn] using hc.1 v
  · intro v b
    rw [load_update]
    have hh : 0 ≤ (if c s(w,x) = some b then hit v s(w,x) else 0) := by split <;> simp [hit, apply_ite]
    have hv := hc.2 v b
    by_cases hab : a = b
    · subst b
      by_cases hm : v ∈ s(w,x)
      · have hg : gap f c v a := by
          rcases Sym2.mem_iff.mp hm with rfl | rfl
          · exact hw
          · exact hx
        simp only [gap] at hg
        simp only [hit, if_pos hm] at hh ⊢
        omega
      · simp [hit, hm, hv]
    · simpa [hab] using show load c v b + 0 - (if c s(w,x) = some b then hit v s(w,x) else 0) ≤ f v by omega
  · intro e
    by_cases h : e = s(w,x) <;> simp [h, Function.update_of_ne]

lemma rotate_load {c : Paint V C} {w x y : V} {a : C} (h₀ : c s(w,x) = none)
    (hy : c s(w,y) = some a) (v : V) (b : C) :
    load (rotate c w x y a) v b = load c v b +
      (if a = b then hit v s(w,x) - hit v s(w,y) else 0) := by
  have hne : s(w,x) ≠ s(w,y) := by intro he; rw [he, hy] at h₀; simp at h₀
  rw [rotate, load_update, load_update]
  simp only [Function.update_of_ne hne, h₀, hy, reduceCtorEq, if_false, Option.some.injEq, sub_zero]
  split <;> omega

lemma rotate_center {c : Paint V C} {w x y : V} {a : C} (h₀ : c s(w,x) = none)
    (hy : c s(w,y) = some a) (b : C) : load (rotate c w x y a) w b = load c w b := by
  rw [rotate_load h₀ hy]
  simp [hit, Sym2.mem_iff]

lemma rotate_le {c : Paint V C} {w x y v : V} {a b : C} (h₀ : c s(w,x) = none)
    (hy : c s(w,y) = some a) (h : v ≠ x) :
    load (rotate c w x y a) v b ≤ load c v b := by
  by_cases hw : v = w
  · subst v; rw [rotate_center h₀ hy]
  rw [rotate_load h₀ hy]
  have hn : v ∉ s(w,x) := by simp [Sym2.mem_iff, h, hw]
  simp only [hit, if_neg hn]
  split <;> (try split) <;> omega

lemma rotate_good {f : V → ℤ} {c : Paint V C} {w x y : V} {a : C} (hc : Good f c)
    (hwx : w ≠ x) (h₀ : c s(w,x) = none) (hy : c s(w,y) = some a) (hg : gap f c x a) :
    Good f (rotate c w x y a) := by
  have hwy : w ≠ y := by rintro rfl; simp [hc.1 w] at hy
  refine ⟨?_, fun v b => ?_⟩
  · intro v
    have h₁ : s(v,v) ≠ s(w,x) := by simp; grind
    have h₂ : s(v,v) ≠ s(w,y) := by simp; grind
    rw [rotate_other h₁ h₂, hc.1]
  · by_cases hv : v = x
    · subst v
      rw [rotate_load h₀ hy]
      have hh := hc.2 x b
      by_cases hab : a = b
      · subst b
        unfold gap at hg
        simp [hit, Sym2.mem_iff]
        split <;> omega
      · simpa [hab] using hh
    · exact (rotate_le h₀ hy hv).trans (hc.2 v b)

lemma rotate_dom {f : V → ℤ} {c : Paint V C} {w x y : V} {a : C} (hxy : x ≠ y)
    (hy : c s(w,y) = some a) (d : Paint V C) (hd : Extends f (rotate c w x y a) d s(w,y)) :
    Extends f c d s(w,x) := by
  refine ⟨hd.1, fun e => (hd.2 e).trans ?_⟩
  by_cases h₁ : e = s(w,x)
  · simp [h₁, rotate]
  by_cases h₂ : e = s(w,y)
  · simp [h₂, hxy.symm, hy]
  · simp [h₁, h₂, rotate_other h₁ h₂]

def Arc (f : V → ℤ) (c : Paint V C) (w : V) (P : C → Prop) (x y : V) : Prop :=
  ∃ a, P a ∧ c s(w,y) = some a ∧ gap f c x a

lemma Route.arc_ne {f : V → ℤ} {c : Paint V C} {w : V} {P : C → Prop} {x y : V} {l : List V}
    (h : Route (Arc f c w P) x y l) (hc : Good f c) : ∀ z ∈ l, z ≠ w := by
  induction h with
  | nil x => simp
  | @cons x t z l h₁ h₂ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · obtain ⟨a,_,ha,_⟩ := h₁
      rintro rfl
      simp [hc.1] at ha
    · exact ih v hv

lemma finishRoute {f : V → ℤ} {w x z : V} {l : List V} {c : Paint V C}
    (hr : Route (Arc f c w (fun _ => True)) x z l) (hn : (x::l).Nodup)
    (hc : Good f c) (hwx : w ≠ x) (hx : c s(w,x) = none) {b : C}
    (hbw : gap f c w b) (hbz : gap f c z b) : ∃ d, Extends f c d s(w,x) := by
  generalize hlen : l.length = n
  induction n generalizing l x c with
  | zero =>
    cases l with
    | nil => cases hr; exact fill hc hwx hbw hbz
    | cons y l => simp at hlen
  | succ n ih =>
    cases hr with
    | nil => exact fill hc hwx hbw hbz
    | @cons x y z l h₁ h₂ =>
      obtain ⟨a,_,ha,hga⟩ := h₁
      have hxy : x ≠ y := fun he => (List.nodup_cons.mp hn).1 (by simp [he])
      have hwy : w ≠ y := by rintro rfl; simp [hc.1] at ha
      let c' := rotate c w x y a
      have hn' := (List.nodup_cons.mp hn).2
      have hr' : Route (Arc f c' w (fun _ => True)) y z l := by
        apply h₂.map
        intro u t hu ht harp
        obtain ⟨b',_,htb,hgb⟩ := harp
        have hut : u ≠ x := by rintro rfl; exact (List.nodup_cons.mp hn).1 hu
        have htx : t ≠ x := by rintro rfl; exact (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem _ ht)
        have hty : t ≠ y := by rintro rfl; exact (List.nodup_cons.mp hn').1 ht
        exact ⟨b', trivial, (rotate_other (mt Sym2.congr_right.mp htx) (mt Sym2.congr_right.mp hty)).trans htb,
          (rotate_le hx ha hut).trans_lt hgb⟩
      have hzx : z ≠ x := by rintro rfl; exact (List.nodup_cons.mp hn).1 h₂.end_mem
      obtain ⟨d,hd⟩ := ih hr' hn' (rotate_good hc hwx hx ha hga) hwy
        (by simp [c', rotate, Function.update_of_ne (mt Sym2.congr_right.mp hxy.symm)])
        (by simpa [c', gap, rotate_center hx ha] using hbw)
        ((rotate_le hx ha hzx).trans_lt hbz) (by simpa using hlen)
      exact ⟨d, rotate_dom hxy ha d hd⟩

lemma finish {f : V → ℤ} {c : Paint V C} {w x z : V} {P : C → Prop} {b : C}
    (hc : Good f c) (hwx : w ≠ x) (hx : c s(w,x) = none) (h : Reaches (Arc f c w P) x z)
    (hw : gap f c w b) (hz : gap f c z b) : ∃ d, Extends f c d s(w,x) := by
  have hh : Reaches (Arc f c w (fun _ => True)) x z := h.map (fun _ _ ⟨a,_,ha,hga⟩ => ⟨a,trivial,ha,hga⟩)
  obtain ⟨l, hl⟩ := hh
  obtain ⟨m,hm,hn⟩ := hl.simple
  exact finishRoute hm hn hc hwx hx hw hz

lemma gap_edge {f : V → ℤ} {c : Paint V C} {v : V} {a : C} (hf : 0 < f v)
    (hn : ¬ gap f c v a) : ∃ y, c s(v,y) = some a := by
  by_contra! hh
  have hzero : load c v a = 0 := by
    unfold load
    apply sum_eq_zero
    intro e _
    by_cases hv : v ∈ e
    · obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hv
      simp [hh y]
    · simp [hit,hv]
  exact hn (by unfold gap; omega)

lemma fan_dup {f : V → ℤ} {c : Paint V C} {w x : V} {b : C}
    (hf : 0 < f w) (hgap : ∀ v, ∃ a, gap f c v a) (hx : c s(w,x) = none)
    (ha : ∀ v a, Reaches (Arc f c w (fun i => i ≠ b)) x v → gap f c v a → a ≠ b ∧ ¬ gap f c w a) :
    ∃ u v a, u ≠ v ∧ Reaches (Arc f c w (fun i => i ≠ b)) x u ∧
      Reaches (Arc f c w (fun i => i ≠ b)) x v ∧ gap f c u a ∧ gap f c v a := by
  let R := Arc f c w (fun i => i ≠ b)
  let S := univ.filter (fun v => Reaches R x v)
  have hmem (v : V) : v ∈ S ↔ Reaches R x v := by simp [S]
  have hxS : x ∈ S := (hmem x).mpr ⟨[], .nil x⟩
  choose a h_a using fun v : S => hgap v
  have hz (v : S) : ∃ y : S.erase x, c s(w,y.1) = some (a v) := by
    have hv := (hmem v).mp v.2
    have h := ha v (a v) hv (h_a v)
    obtain ⟨y,hy⟩ := gap_edge hf h.2
    have hyx : y ≠ x := by rintro rfl; simp [hx] at hy
    exact ⟨⟨y, mem_erase.mpr ⟨hyx, (hmem y).mpr (hv.append ⟨[y], .cons ⟨_,h.1,hy,h_a v⟩ (.nil y)⟩)⟩⟩,hy⟩
  choose y hy using hz
  by_contra hn
  have hinj : Function.Injective y := by
    intro v u h
    have hh : a v = a u := by injection (hy v).symm.trans (h ▸ hy u)
    apply Subtype.ext
    by_contra hne
    apply hn
    exact ⟨v,u,a v,hne,(hmem v).mp v.2,(hmem u).mp u.2,h_a v,hh ▸ h_a u⟩
  have hh := Fintype.card_le_of_injective y hinj
  rw [Fintype.card_coe, Fintype.card_coe, card_erase_of_mem hxS] at hh
  have hp : 0 < S.card := card_pos.mpr ⟨x,hxS⟩
  omega

lemma first_gap {f : V → ℤ} {c : Paint V C} {w x v : V} {b a : C} {l : List V}
    (h : Route (Arc f c w (fun i => i ≠ b)) x v l) (hg : gap f c v a) :
    ∃ u, Reaches (Arc f c w (fun i => i ≠ a ∧ i ≠ b)) x u ∧ gap f c u a := by
  induction h with
  | nil x => exact ⟨x, ⟨[], .nil x⟩, hg⟩
  | @cons x y z l h₁ h₂ ih =>
    obtain ⟨i,hib,hiy,hix⟩ := h₁
    by_cases hi : i = a
    · subst i; exact ⟨x, ⟨[], .nil x⟩, hix⟩
    · obtain ⟨u,⟨m,hm⟩,hu⟩ := ih hg
      exact ⟨u,⟨_, .cons ⟨i,⟨hi,hib⟩,hiy,hix⟩ hm⟩,hu⟩

lemma reserve_edge {f : V → ℤ} {c : Paint V C} {w x v : V} {b a : C} {l : List V}
    (h : Route (Arc f c w (fun i => i ≠ b)) x v l) :
    Reaches (Arc f c w (fun i => i ≠ a ∧ i ≠ b)) x v ∨
    ∃ y, c s(w,y) = some a ∧ Reaches (Arc f c w (fun i => i ≠ a ∧ i ≠ b)) y v := by
  induction h with
  | nil x => exact Or.inl ⟨[], .nil x⟩
  | @cons x y z l h₁ h₂ ih =>
    rcases ih with ⟨m,hm⟩ | hh
    · obtain ⟨i,hib,hiy,hix⟩ := h₁
      by_cases hi : i = a
      · subst i; exact Or.inr ⟨y,hiy,⟨m,hm⟩⟩
      · exact Or.inl ⟨_, .cons ⟨i,⟨hi,hib⟩,hiy,hix⟩ hm⟩
    · exact Or.inr hh

set_option maxHeartbeats 1000000 in
lemma extend (f : V → ℤ) (c : Paint V C) (hc : Good f c) (hf : ∀ v, 0 < f v)
    (hg : ∀ v, ∃ a, gap f c v a) (w x : V) (hwx : w ≠ x) (hx : c s(w,x) = none) :
    ∃ d, Extends f c d s(w,x) := by
  by_contra hbad
  obtain ⟨b,hbw⟩ := hg w
  let R := Arc f c w (fun i => i ≠ b)
  have ha (v : V) (a : C) (hr : Reaches R x v) (hg' : gap f c v a) : a ≠ b ∧ ¬ gap f c w a := by
    have hn : ¬ gap f c w a := fun h => hbad (finish hc hwx hx hr h hg')
    exact ⟨fun h => hn (h ▸ hbw), hn⟩
  have hbs (v : V) (hr : Reaches R x v) : load c v b = f v :=
    le_antisymm (hc.2 v b) (le_of_not_gt (fun hb => (ha v b hr hb).1 rfl))
  have hne (v : V) (hr : Reaches R x v) : v ≠ w := by
    obtain ⟨l,hl⟩ := hr
    rcases List.mem_cons.mp hl.end_mem with h | h
    · exact fun he => hwx (he.symm.trans h)
    · exact hl.arc_ne hc v h
  obtain ⟨v₁,v₂,a,h12,⟨l₁,hl₁⟩,hr₂,hg₁,hg₂⟩ := fan_dup (b := b) (hf w) hg hx ha
  let P := fun i : C => i ≠ a ∧ i ≠ b
  obtain ⟨u, (hu : Reaches (Arc f c w P) x u), hua⟩ := first_gap hl₁ hg₁
  have hur : Reaches R x u := hu.map (fun _ _ ⟨i,hi,hc,hh⟩ => ⟨i,hi.2,hc,hh⟩)
  have hpair : ∃ v, u ≠ v ∧ Reaches R x v ∧ gap f c v a := by
    by_cases h : u = v₁
    · exact ⟨v₂,h.trans_ne h12,hr₂,hg₂⟩
    · exact ⟨v₁,h,⟨l₁,hl₁⟩,hg₁⟩
  obtain ⟨v, huv, hvr, hva⟩ := hpair
  obtain ⟨hab, haws⟩ := ha u a hur hua
  have haw : load c w a = f w := le_antisymm (hc.2 w a) (le_of_not_gt haws)
  have hchoose : ∃ y, c s(w,y) = some a ∧ (Reaches (Arc f c w P) x v ∨ Reaches (Arc f c w P) y v) := by
    obtain ⟨l,hl⟩ := hvr
    rcases reserve_edge hl with h | ⟨y,hy,h⟩
    · obtain ⟨y,hy⟩ := gap_edge (hf w) haws
      exact ⟨y,hy,Or.inl h⟩
    · exact ⟨y,hy,Or.inr h⟩
  obtain ⟨y,hy,hpath⟩ := hchoose
  let S := two c a b
  let p := sign c b
  have hbal (t : V) : bal S p t = load c t b - load c t a := bal_two c hab t
  have hS (e : Sym2 V) (he : e ∈ S) : (p e = 1 ∨ p e = -1) ∧ ¬e.IsDiag := by
    refine ⟨by unfold p sign; split <;> simp, ?_⟩
    have hm : c e = some a ∨ c e = some b := (mem_filter.mp he).2
    obtain ⟨⟨s,t⟩,rfl⟩ := Sym2.mk_surjective e
    change c s(s,t) = some a ∨ c s(s,t) = some b at hm
    change ¬ (s(s,t)).IsDiag
    rw [Sym2.mk_isDiag_iff]
    rintro rfl
    simp [hc.1] at hm
  have hwy : s(w,y) ∈ S := mem_filter.mpr ⟨mem_univ _,Or.inl hy⟩
  have hsign : p s(w,y) = -1 := by simp [p, sign, hy, hab]
  have hw : 0 < (-1 : ℤ) * bal S p w := by rw [hbal, haw]; exact by unfold gap at hbw; omega
  have hu' : 0 < bal S p u := by rw [hbal, hbs u hur]; exact by unfold gap at hua; omega
  have hv' : 0 < bal S p v := by rw [hbal, hbs v hvr]; exact by unfold gap at hva; omega
  obtain ⟨U,hUS,hyU,hal,hwU,hwU₀,hUv⟩ := reserve (hne u hur) (hne v hvr) huv hu' hv'
    (take_trail hS hwy hsign hw) hS
  let d := flip c a b U
  have hd : Good f d := flip_good hab hc hUS hal
  have hdom (e : Sym2 V) : d e ≠ none ↔ c e ≠ none := flip_dom c a b hUS e
  have hda (z : V) : load d z a = load c z a + bal U p z := by
    simpa [d, p] using flip_load c hab hUS z a
  have hdb (z : V) : load d z b = load c z b - bal U p z := by
    simpa [d, p, hab.symm, sub_eq_add_neg] using flip_load c hab hUS z b
  have hwd : gap f d w b := by
    unfold gap at hbw ⊢
    rw [hdb]
    by_cases h : bal S p w = -1
    · rw [hwU₀ h]; omega
    · rw [hbal, haw] at h; omega
  have hmap {z t : V} (h : Reaches (Arc f c w P) z t) : Reaches (Arc f d w P) z t := by
    apply h.map
    rintro i j ⟨g,hg,hc',hga⟩
    refine ⟨g,hg,(flip_other hUS _ hg).mpr hc',?_⟩
    unfold gap at hga ⊢
    have he := flip_load c hab hUS i g
    simp only [if_neg hg.1, if_neg hg.2, zero_mul, add_zero] at he
    exact he.trans_lt hga
  have hmono {z t : V} (h : Reaches (Arc f d w P) z t) : Reaches (Arc f d w (fun i => i ≠ b)) z t :=
    h.map (fun _ _ ⟨i,hi,hc,hh⟩ => ⟨i,hi.2,hc,hh⟩)
  have hfail (z : V) (hr : Reaches (Arc f d w (fun i => i ≠ b)) x z) (hz : gap f d z b) : False := by
    have hx' : d s(w,x) = none := by by_contra h; exact (hdom _).mp h hx
    obtain ⟨q,hq⟩ := finish hd hwx hx' hr hwd hz
    exact hbad ⟨q,hq.1, fun e => (hq.2 e).trans (or_congr Iff.rfl (hdom e))⟩
  rcases hUv with huU | ⟨huU,hvU⟩
  · apply hfail u (hmono (hmap hu))
    unfold gap
    rw [hdb, hbs u hur]
    omega
  · have hra : Reaches (Arc f d w (fun i => i ≠ b)) x v := by
      rcases hpath with h | h
      · exact hmono (hmap h)
      · have hed : d s(w,y) = some a := by simp [d, flip, hyU, hy]
        have hua' : gap f d u a := by unfold gap at hua ⊢; rw [hda, huU, add_zero]; exact hua
        exact (hmono (hmap hu)).append
          ((show Reaches (Arc f d w (fun i => i ≠ b)) u y from ⟨[y], .cons ⟨a,hab,hed,hua'⟩ (.nil y)⟩).append
            (hmono (hmap h)))
    apply hfail v hra
    unfold gap
    rw [hdb, hbs v hvr]
    omega

lemma load_card [DecidableEq C] (c : Paint V C) (v : V) (a : C) :
    load c v a = ((univ.filter (fun e : Sym2 V => v ∈ e ∧ c e = some a)).card : ℤ) := by
  simp only [load, hit, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : c e = some a <;> simp [h]

lemma gap_exists [Fintype C] {f : V → ℤ} {c : Paint V C} (hc : Good f c) (v : V)
    (h : (∑ e : Sym2 V, if c e = none then 0 else hit v e) < (Fintype.card C : ℤ) * f v) :
    ∃ a, gap f c v a := by
  by_contra! hn
  have h₁ : ∑ a : C, load c v a = (Fintype.card C : ℤ) * f v := by
    have hh : ∀ a, load c v a = f v := fun a => le_antisymm (hc.2 v a) (le_of_not_gt (hn a))
    simp [hh]
  simp only [load] at h₁
  rw [sum_comm] at h₁
  have hh : (∑ e : Sym2 V, ∑ a : C, if c e = some a then hit v e else 0) =
      (∑ e : Sym2 V, if c e = none then 0 else hit v e) := by
    apply sum_congr rfl
    intro e _
    cases c e <;> simp
  rw [hh] at h₁
  omega

set_option maxHeartbeats 1000000 in
lemma complete [Fintype C] (G : SimpleGraph V) (f : V → ℤ) (hf : ∀ v, 0 < f v)
    (hd : ∀ v, (G.degree v : ℤ) < (Fintype.card C : ℤ) * f v) :
    ∃ c : Paint V C, Good f c ∧ ∀ e, c e ≠ none ↔ e ∈ G.edgeSet := by
  have aux : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset → ∃ c : Paint V C, Good f c ∧ ∀ e, c e ≠ none ↔ e ∈ S := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => none, ⟨fun _ => rfl, by intro v a; simpa [load] using (hf v).le⟩, by simp⟩
    | @insert e S he ih =>
      intro hS
      obtain ⟨c, hc, hdom⟩ := ih ((subset_insert _ _).trans hS)
      have hedge := hS (mem_insert_self e S)
      have hnd := G.not_isDiag_of_mem_edgeFinset hedge
      have hcn : c e = none := by by_contra hh; exact he ((hdom e).mp hh)
      have hgap (v : V) : ∃ a, gap f c v a := by
        apply gap_exists hc v
        apply lt_of_le_of_lt _ (hd v)
        calc
          (∑ e : Sym2 V, if c e = none then 0 else hit v e) ≤
              ∑ e : Sym2 V, if e ∈ G.incidenceFinset v then (1 : ℤ) else 0 := by
            apply sum_le_sum
            intro p _
            by_cases h : c p = none
            · simp [h, apply_ite]
            have hmem := hS (mem_insert_of_mem ((hdom p).mp h))
            by_cases hv : v ∈ p
            · have hi : p ∈ G.incidenceFinset v := by
                rw [G.incidenceFinset_eq_filter]
                exact mem_filter.mpr ⟨hmem,hv⟩
              simp [h, hit, hv, hi]
            · simp [h, hit, hv, apply_ite]
          _ = (G.degree v : ℤ) := by
            rw [← sum_filter]
            have hh : univ.filter (fun e => e ∈ G.incidenceFinset v) = G.incidenceFinset v := by ext; simp
            rw [hh]
            simp only [sum_const, nsmul_eq_mul, mul_one, card_incidenceFinset_eq_degree]
      obtain ⟨⟨w,x⟩,rfl⟩ := Sym2.mk_surjective e
      have hwx : w ≠ x := by simpa using hnd
      obtain ⟨d,hd⟩ := extend f c hc hf hgap w x hwx hcn
      refine ⟨d, hd.1, fun e => ?_⟩
      change d e ≠ none ↔ e ∈ insert s(w,x) S
      rw [hd.2, hdom, mem_insert]
  obtain ⟨c,hc,hs⟩ := aux G.edgeFinset Subset.rfl
  exact ⟨c,hc,fun e => (hs e).trans G.mem_edgeFinset⟩

lemma arith_cap (k d : ℕ) (hk : 2 ≤ k) (hd : k^2 ≤ d) :
    d < (k+1) * (d / k) := by
  have hpos : 0 < k := by omega
  have hkq : k ≤ d / k := by
    rw [Nat.le_div_iff_mul_le hpos]
    simpa [pow_two] using hd
  have hh := Nat.mod_add_div d k
  have hr := Nat.mod_lt d hpos
  rw [Nat.add_mul, one_mul]
  omega

end OMAMajority

open scoped Classical
open Finset SimpleGraph OMAMajority

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16624.main := by
  intro k n hk G inst hG
  let f (v : Fin n) : ℤ := (G.degree v / k : ℕ)
  have hcap (v : Fin n) := arith_cap k (G.degree v) hk (hG v)
  have hf (v : Fin n) : 0 < f v := by
    have hh := hcap v
    have hp : 0 < G.degree v / k := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hh
      omega
    exact Int.ofNat_lt.mpr hp
  have hd (v : Fin n) : (G.degree v : ℤ) < (Fintype.card (Fin (k+1)) : ℤ) * f v := by
    simpa only [f, Fintype.card_fin, Nat.cast_mul] using
      (show (G.degree v : ℤ) < (((k+1) * (G.degree v / k) : ℕ) : ℤ) by exact_mod_cast hcap v)
  obtain ⟨c,hc,hdom⟩ := complete (C := Fin (k+1)) (V := Fin n) G f hf (fun v => by
    have H (I J : Fintype ↥(G.neighborSet v)) : @SimpleGraph.degree _ G v I = @SimpleGraph.degree _ G v J :=
      congrArg (@SimpleGraph.degree _ G v) (Subsingleton.elim I J)
    convert hd v using 2
    apply H)
  let cc : Sym2 (Fin n) → Fin (k+1) := fun e => (c e).getD 0
  refine ⟨cc, fun v a => ?_⟩
  have hcast : (((G.neighborFinset v).filter (fun w => cc s(v,w) = a)).card : ℤ) ≤ load c v a := by
    rw [load_card, Int.ofNat_le]
    apply Finset.card_le_card_of_injOn (fun w : Fin n => s(v,w))
    · intro w hw
      obtain ⟨hw, ha⟩ := mem_filter.mp hw
      have he : s(v,w) ∈ G.edgeSet := G.mem_edgeSet.mpr ((G.mem_neighborFinset v w).mp hw)
      have hs := (hdom _).mpr he
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨Sym2.mem_iff.mpr (Or.inl rfl), ?_⟩
      cases h : c s(v,w) with
      | none => exact False.elim (hs h)
      | some i => have hi : i = a := by simpa [cc, h] using ha
                  exact congrArg some hi
    · exact fun _ _ _ _ h => Sym2.congr_right.mp h
  have hh : ((G.neighborFinset v).filter (fun w => cc s(v,w) = a)).card ≤ G.degree v / k :=
    Int.ofNat_le.mp (hcast.trans (hc.2 v a))
  exact (Nat.mul_le_mul_left k hh).trans (Nat.mul_div_le _ _)
