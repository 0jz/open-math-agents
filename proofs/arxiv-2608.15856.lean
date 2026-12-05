import OMAStatements.S_arxiv_2608_15856
import Mathlib

namespace OMA.Aux_arxiv_2608_15856

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedRing 𝒜]

/-- Degree `n` part of `c * x` for `x` homogeneous of positive degree: it is `b * x`
with `b` homogeneous of degree `< n`. -/
theorem step {x : A} {d : ℕ} (hx : x ∈ 𝒜 d) (hd : 1 ≤ d) (c : A) {n : ℕ} (hn : 1 ≤ n) :
    ∃ m, m < n ∧ ∃ b ∈ 𝒜 m, GradedRing.proj 𝒜 n (c * x) = b * x := by
  by_cases h : d ≤ n
  · refine ⟨n - d, by omega, DirectSum.decompose 𝒜 c (n - d), Submodule.coe_mem _, ?_⟩
    rw [GradedRing.proj_apply]
    exact DirectSum.coe_decompose_mul_of_right_mem_of_le 𝒜 hx h
  · refine ⟨0, by omega, 0, zero_mem _, ?_⟩
    rw [GradedRing.proj_apply, zero_mul]
    exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 hx h

/-- Finitely many homogeneous elements of positive degree generating the irrelevant left ideal. -/
theorem exists_gens [IsNoetherian A A] :
    ∃ s : Finset A, (∀ x ∈ s, ∃ d, 1 ≤ d ∧ x ∈ 𝒜 d) ∧
      ∀ n, 1 ≤ n → ∀ a ∈ 𝒜 n, ∃ f : A → A, ∑ x ∈ s, f x * x = a := by
  have hfg : (Submodule.span A {x : A | ∃ d, 1 ≤ d ∧ x ∈ 𝒜 d}).FG :=
    IsNoetherian.noetherian _
  obtain ⟨s, hsS, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  refine ⟨s, fun x hx => hsS hx, fun n hn a ha => ?_⟩
  have hmem : a ∈ Submodule.span A (s : Set A) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨n, hn, ha⟩
  rw [Submodule.mem_span_finset] at hmem
  obtain ⟨f, -, hf⟩ := hmem
  exact ⟨f, by simpa only [smul_eq_mul] using hf⟩

/-- A homogeneous element of degree `n ≥ 1` lies in every `k`-submodule containing all
`b * x` with `x` a generator and `b` homogeneous of smaller degree. -/
theorem key (s : Finset A) (hs : ∀ x ∈ s, ∃ d, 1 ≤ d ∧ x ∈ 𝒜 d)
    (hspan : ∀ n, 1 ≤ n → ∀ a ∈ 𝒜 n, ∃ f : A → A, ∑ x ∈ s, f x * x = a)
    (n : ℕ) (hn : 1 ≤ n) (a : A) (ha : a ∈ 𝒜 n) (T : Submodule k A)
    (hT : ∀ x ∈ s, ∀ m, m < n → ∀ b ∈ 𝒜 m, b * x ∈ T) : a ∈ T := by
  obtain ⟨f, hf⟩ := hspan n hn a ha
  have h1 : GradedRing.proj 𝒜 n a = a := by
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_same 𝒜 ha
  rw [← h1, ← hf, map_sum]
  refine Submodule.sum_mem _ (fun x hx => ?_)
  obtain ⟨d, hd, hxd⟩ := hs x hx
  obtain ⟨m, hm, b, hb, hbx⟩ := step 𝒜 hxd hd (f x) hn
  rw [hbx]
  exact hT x hx m hm b hb

end OMA.Aux_arxiv_2608_15856

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main := by
  intro k A _ _ _ 𝒜 _ _ h0
  obtain ⟨s, hs, hspan⟩ := OMA.Aux_arxiv_2608_15856.exists_gens 𝒜
  have hkey := OMA.Aux_arxiv_2608_15856.key 𝒜 s hs hspan
  constructor
  · have hmem : ∀ n, ∀ a ∈ 𝒜 n, a ∈ Algebra.adjoin k (s : Set A) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro a ha
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have ha' : a ∈ (𝒜 0 : Set A) := ha
          rw [h0] at ha'
          obtain ⟨r, rfl⟩ := ha'
          exact Subalgebra.algebraMap_mem _ r
        · exact hkey n hn a ha (Subalgebra.toSubmodule (Algebra.adjoin k (s : Set A)))
            (fun x hx m hm b hb =>
              Subalgebra.mul_mem _ (ih m hm b hb) (Algebra.subset_adjoin hx))
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    intro a _
    classical
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    exact Subalgebra.sum_mem _ (fun i _ => hmem i _ (Submodule.coe_mem _))
  · intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : 𝒜 0 = LinearMap.range (Algebra.linearMap k A) := by
          apply SetLike.coe_injective
          rw [h0]
          ext y
          simp
        rw [h1]
        infer_instance
      · haveI : ∀ m : Fin n, FiniteDimensional k (𝒜 m) := fun m => ih m m.2
        have hle : 𝒜 n ≤ ⨆ x : s, ⨆ m : Fin n,
            (𝒜 m).map (LinearMap.mulRight k (x : A)) := by
          intro a ha
          apply hkey n hn a ha
          intro x hx m hm b hb
          exact Submodule.mem_iSup_of_mem ⟨x, hx⟩
            (Submodule.mem_iSup_of_mem ⟨m, hm⟩ ⟨b, hb, rfl⟩)
        exact Submodule.finiteDimensional_of_le hle
