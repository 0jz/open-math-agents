import OMAStatements.S_mo_185741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_185741.main := by
  letI : TopologicalSpace (PowerSeries (ZMod 2)) := OMA.S_mo_185741.coeffTopology
  intro M _ _ _ _ _ _ hs N hN
  have hind : Topology.IsInducing
      (fun (f : PowerSeries (ZMod 2)) (n : ℕ) => PowerSeries.coeff n f) := ⟨rfl⟩
  have hsurj : Function.Surjective
      (fun (f : PowerSeries (ZMod 2)) (n : ℕ) => PowerSeries.coeff n f) :=
    fun c => ⟨PowerSeries.mk c, by funext n; simp⟩
  haveI : CompactSpace (PowerSeries (ZMod 2)) := ⟨by
    rw [hind.isCompact_iff, Set.image_univ, hsurj.range_eq]
    exact isCompact_univ⟩
  obtain ⟨s, hs⟩ := hs
  have hcomp : IsCompact (Submodule.span (PowerSeries (ZMod 2)) (↑s : Set M) : Set M) := by
    have hrange : (Submodule.span (PowerSeries (ZMod 2)) (↑s : Set M) : Set M)
        = Set.range (fun c : M → PowerSeries (ZMod 2) => ∑ a ∈ s, c a • a) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_range]
      constructor
      · intro hx
        obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hx
        exact ⟨f, hf⟩
      · rintro ⟨f, rfl⟩
        exact Submodule.sum_mem _ (fun a ha => Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_coe.mpr ha)))
    rw [hrange]
    exact isCompact_range (continuous_finsetSum s
      (fun a _ => (continuous_apply a).smul continuous_const))
  have htop : Submodule.span (PowerSeries (ZMod 2)) (↑s : Set M) = ⊤ := by
    rw [hcomp.isClosed.closure_eq] at hs
    exact SetLike.coe_injective (by simpa using hs)
  haveI : Module.Finite (PowerSeries (ZMod 2)) M := ⟨⟨s, htop⟩⟩
  have hfg : N.FG := IsNoetherian.noetherian N
  obtain ⟨t, ht⟩ := hfg
  exact ⟨t, by rw [ht, hN.closure_eq]⟩
