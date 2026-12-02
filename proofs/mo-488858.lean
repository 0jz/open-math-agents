import OMAStatements.S_mo_488858
import Mathlib

namespace OMA.W265A

/-- Real line where each point carries an isolated twin lying in all its neighborhoods. -/
def Y : Type := ℝ × Bool

def mk (x : ℝ) (b : Bool) : Y := (x, b)

lemma mk_inj {x y : ℝ} {a b : Bool} : mk x a = mk y b ↔ x = y ∧ a = b := Prod.ext_iff

def pr (p : Y) : ℝ := Prod.fst (α := ℝ) (β := Bool) p

lemma pr_mk (x : ℝ) (b : Bool) : pr (mk x b) = x := rfl

instance topY : TopologicalSpace Y where
  IsOpen O := IsOpen {x : ℝ | mk x false ∈ O} ∧
    ∀ x : ℝ, mk x false ∈ O → mk x true ∈ O
  isOpen_univ := ⟨by simp, fun _ _ => trivial⟩
  isOpen_inter s t hs ht := ⟨by
      have : {x : ℝ | mk x false ∈ s ∩ t} =
        {x : ℝ | mk x false ∈ s} ∩ {x : ℝ | mk x false ∈ t} := rfl
      rw [this]; exact hs.1.inter ht.1,
    fun x hx => ⟨hs.2 x hx.1, ht.2 x hx.2⟩⟩
  isOpen_sUnion S hS := ⟨by
      have : {x : ℝ | mk x false ∈ ⋃₀ S} =
        ⋃ s ∈ S, {x : ℝ | mk x false ∈ s} := by
        ext x; exact ⟨fun ⟨t, ht, hx⟩ => Set.mem_biUnion ht hx, fun hx => by
          obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.1 hx; exact ⟨t, ht, hx⟩⟩
      rw [this]; exact isOpen_biUnion fun s hs => (hS s hs).1,
    fun x hx => by
      obtain ⟨s, hs, hxs⟩ := hx
      exact ⟨s, hs, (hS s hs).2 x hxs⟩⟩

lemma isOpen_iff (O : Set Y) : IsOpen O ↔ (IsOpen {x : ℝ | mk x false ∈ O} ∧
    ∀ x : ℝ, mk x false ∈ O → mk x true ∈ O) := Iff.rfl

lemma cases_Y (p : Y) : p = mk (pr p) false ∨ p = mk (pr p) true := by
  obtain ⟨x, b⟩ := (p : ℝ × Bool)
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma isOpen_true (x : ℝ) : IsOpen ({mk x true} : Set Y) := by
  rw [isOpen_iff]
  refine ⟨?_, fun y hy => ?_⟩
  · have : {y : ℝ | mk y false ∈ ({mk x true} : Set Y)} = ∅ := by
      ext y; simp [mk_inj]
    rw [this]; exact isOpen_empty
  · simp [mk_inj] at hy

lemma spec (x : ℝ) : mk x true ⤳ mk x false := by
  rw [specializes_iff_forall_open]
  intro s hs hx
  exact ((isOpen_iff s).1 hs).2 x hx

lemma cont_fst : Continuous (fun p : Y => pr p) := by
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff]
  exact ⟨hs, fun x hx => hx⟩

lemma cont_emb : Continuous (fun t : ℝ => mk t false) := by
  rw [continuous_def]
  intro s hs
  exact ((isOpen_iff s).1 hs).1

end OMA.W265A

open OMA.W265A in
theorem OMA.solution : type_of% @OMA.S_mo_488858.main := by
  refine ⟨Y, topY, ?_, ?_⟩
  · intro U hU f
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hneg, hpos⟩ hint
    have hle : f z ≤ 0 := by
      have : closure {x : U | f x < 0} ⊆ {x : U | f x ≤ 0} :=
        closure_minimal (fun x hx => by exact (show f x < 0 from hx).le) (isClosed_le f.continuous continuous_const)
      exact this hneg
    have hge : 0 ≤ f z := by
      have : closure {x : U | 0 < f x} ⊆ {x : U | 0 ≤ f x} :=
        closure_minimal (fun x hx => by exact (show 0 < f x from hx).le) (isClosed_le continuous_const f.continuous)
      exact this hpos
    have h0 : f z = 0 := le_antisymm hle hge
    obtain ⟨p, hzU⟩ := z
    set x := pr p
    -- the isolated twin point
    have htU : mk x true ∈ U := by
      rcases cases_Y p with hp | hp
      · rw [hp] at hzU; exact ((isOpen_iff U).1 hU).2 x hzU
      · rw [hp] at hzU; exact hzU
    set t : U := ⟨mk x true, htU⟩ with ht
    have topen : IsOpen ({t} : Set U) := by
      have : ({t} : Set U) = Subtype.val ⁻¹' ({mk x true} : Set Y) := by
        ext w; simp only [Set.mem_singleton_iff, Set.mem_preimage, t, Subtype.ext_iff]
      rw [this]; exact (isOpen_true x).preimage continuous_subtype_val
    have tspec : t ⤳ (⟨p, hzU⟩ : U) := by
      rw [ht, ← Topology.IsInducing.subtypeVal.specializes_iff]
      rcases cases_Y p with hp | hp
      · show mk x true ⤳ p
        rw [hp]; exact spec x
      · show mk x true ⤳ p
        rw [hp]
    have hft : f t = 0 := by
      have := (tspec.map f.continuous).eq
      rw [this]; exact h0
    have htmem : t ∈ closure {x : U | f x ≠ 0} :=
      interior_subset (tspec.mem_open isOpen_interior hint)
    rw [mem_closure_iff] at htmem
    obtain ⟨w, hw1, hw2⟩ := htmem {t} topen rfl
    rw [Set.mem_singleton_iff] at hw1
    subst hw1
    exact hw2 hft
  · intro h
    have hU := h Set.univ isOpen_univ
      ⟨fun p => pr p.1, cont_fst.comp continuous_subtype_val⟩
    let g : ℝ → (Set.univ : Set Y) := fun t => ⟨mk t false, trivial⟩
    have hg : Continuous g := cont_emb.subtype_mk _
    have hz : g 0 ∈ closure {x : (Set.univ : Set Y) | pr x.1 < 0} ∩
        closure {x : (Set.univ : Set Y) | 0 < pr x.1} := by
      constructor
      · apply mem_closure_of_tendsto ((hg.tendsto 0).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall (s := Set.Iio (0:ℝ)) fun t ht => ?_)
        exact ht
      · apply mem_closure_of_tendsto ((hg.tendsto 0).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall (s := Set.Ioi (0:ℝ)) fun t ht => ?_)
        exact ht
    have := hU ▸ hz
    exact this
