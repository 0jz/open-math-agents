import OMAStatements.S_mo_124337

namespace OMA.QuadricSearch

open OMA.S_mo_124337 (Admissible)

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

def IsQuad (f : M → A) : Prop :=
  (∀ (a : A) (x : M), f (a • x) = (a * a) • f x) ∧
  (∀ x x' y, QuadraticMap.polar f (x + x') y =
    QuadraticMap.polar f x y + QuadraticMap.polar f x' y) ∧
  (∀ (a : A) x y, QuadraticMap.polar f (a • x) y = a • QuadraticMap.polar f x y)

def Good (f : M → A) (S : Finset M) : Prop :=
  (∀ x, x ∈ S → f x = 0) ∧
  (∀ x y, x ∈ S → y ∈ S → x ≠ y → QuadraticMap.polar f x y ≠ 0)

instance [Fintype A] [Fintype M] [DecidableEq A] (f : M → A) : Decidable (IsQuad f) := by
  unfold IsQuad
  infer_instance

instance [Fintype M] [DecidableEq A] [DecidableEq M] (f : M → A) (S : Finset M) :
    Decidable (Good f S) := by
  unfold Good
  infer_instance

lemma isQuad_coe (q : QuadraticForm A M) : IsQuad (q : M → A) :=
  ⟨q.map_smul, q.polar_add_left, q.polar_smul_left⟩

def asForm (f : M → A) (h : IsQuad f) : QuadraticForm A M :=
  QuadraticMap.ofPolar f h.1 h.2.1 h.2.2

lemma good_iff (q : QuadraticForm A M) (S : Finset M) :
    Good (q : M → A) S ↔ Admissible q S := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro x hx y hy hxy
    exact h.2 x y hx hy hxy
  · intro h
    exact ⟨h.1, fun _ _ hx hy hxy => h.2 hx hy hxy⟩

lemma good_zero (q : QuadraticForm A M) : Good (q : M → A) {0} := by
  simp [Good]

def best {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (w : α → ℕ) : Finset α :=
  let s := Finset.univ.filter p
  s.filter fun a => w a = s.sup w

lemma best_spec {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (w : α → ℕ)
    (h : ∃ a, p a) : ∃ a ∈ best p w, p a ∧ ∀ b, p b → w b ≤ w a := by
  let s := Finset.univ.filter p
  have mem (a : α) : a ∈ s ↔ p a := by simp [s]
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image s w ⟨c, (mem c).2 hc⟩
  have he : w a = s.sup w := le_antisymm (Finset.le_sup ha) (Finset.sup_le hm)
  exact ⟨a, Finset.mem_filter.2 ⟨ha, he⟩, (mem a).1 ha, fun b hb => hm b ((mem b).2 hb)⟩

lemma fixed [Fintype M] [DecidableEq A] [DecidableEq M] (q : QuadraticForm A M) :
    ∃ S : Finset M, Admissible q S ∧ ∀ T : Finset M, Admissible q T → T.card ≤ S.card := by
  obtain ⟨S, _, hS, hmax⟩ := best_spec (Good (q : M → A)) Finset.card ⟨{0}, good_zero q⟩
  exact ⟨S, (good_iff q S).1 hS, fun T hT => hmax T ((good_iff q T).2 hT)⟩

lemma joint [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M] :
    ∃ (q : QuadraticForm A M) (S : Finset M), Admissible q S ∧
      ∀ (r : QuadraticForm A M) (T : Finset M), Admissible r T → T.card ≤ S.card := by
  let p (c : (M → A) × Finset M) := IsQuad c.1 ∧ Good c.1 c.2
  let : DecidablePred p := fun c => by dsimp [p]; infer_instance
  let q₀ : QuadraticForm A M := 0
  obtain ⟨⟨f, S⟩, _, hS, hmax⟩ := best_spec p (fun c => c.2.card)
    ⟨((q₀ : M → A), {0}), isQuad_coe q₀, good_zero q₀⟩
  have hf : IsQuad f := hS.1
  have hg : Good f S := hS.2
  let q := asForm f hf
  refine ⟨q, S, (good_iff q S).1 hg, ?_⟩
  intro r T hT
  exact hmax ((r : M → A), T) ⟨isQuad_coe r, (good_iff r T).2 hT⟩

end OMA.QuadricSearch

theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  intro A M _ _ _ _ _
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite M
  exact ⟨OMA.QuadricSearch.fixed, OMA.QuadricSearch.joint⟩
