import OMAStatements.S_arxiv_2608_15856

universe u v

def OMA.StepGen {k A : Type*} [Field k] [Ring A] [Algebra k A] (G : ℕ → Submodule k A) (s : Finset A) : Prop := ∀ n, G (n+1) ≤ ⨆ i : Fin (n+1), ⨆ x : s, (G i).map (LinearMap.mulRight k (x : A))

theorem OMA.finPosGens {k A : Type*} [Field k] [Ring A] [Algebra k A] (G : ℕ → Submodule k A) [IsNoetherian A A] : ∃ s : Finset A, (↑s : Set A) ⊆ {x | ∃ m, x ∈ G (m+1)} ∧ Submodule.span A {x | ∃ m, x ∈ G (m+1)} = Submodule.span A (↑s : Set A) := by
  apply (Submodule.fg_span_iff_fg_span_finset_subset _).mp

  exact IsNoetherian.noetherian _

theorem OMA.fg_iff_fd_submodule {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (G : ℕ → Submodule k A) (n : ℕ) :
    (G n).FG ↔ FiniteDimensional k (G n) := by
  exact Submodule.fg_iff_finiteDimensional (G n)

theorem OMA.FG.finiteDimensional {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {G : ℕ → Submodule k A} {n : ℕ} (h : (G n).FG) : FiniteDimensional k (G n) := by
  exact (OMA.fg_iff_fd_submodule G n).mp h

theorem OMA.step_fg {k A : Type*} [Field k] [Ring A] [Algebra k A] {G : ℕ → Submodule k A} {s : Finset A} (h : OMA.StepGen G s) (h0 : (G 0).FG) (n : ℕ) : (G n).FG := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      apply Submodule.FG.of_le _ (h n)
      apply Submodule.fg_iSup
      intro i
      exact Submodule.fg_iSup _ (fun x => Submodule.FG.map _ (ih i i.isLt))

theorem OMA.step_adjoin {k A : Type*} [Field k] [Ring A] [Algebra k A] {G : ℕ → Submodule k A} {s : Finset A} (h : OMA.StepGen G s) (h0 : (G 0 : Set A) = Set.range (algebraMap k A)) (n : ℕ) : G n ≤ (Algebra.adjoin k (↑s : Set A)).toSubmodule := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro x hx
      obtain ⟨r,rfl⟩ := h0 ▸ (show x ∈ (G 0 : Set A) from hx)
      exact Subalgebra.algebraMap_mem _ _
    | succ n =>
      refine le_trans (h n) (iSup_le fun i => iSup_le fun x => ?_)
      rintro _ ⟨a,ha,rfl⟩
      exact Subalgebra.mul_mem _ (ih i i.isLt ha) (Algebra.subset_adjoin x.property)

theorem OMA.fromStep {k A : Type*} [Field k] [Ring A] [Algebra k A] {G : ℕ → Submodule k A} [GradedRing G] {s : Finset A} (h : OMA.StepGen G s) (h0 : (G 0 : Set A) = Set.range (algebraMap k A)) : Algebra.FiniteType k A ∧ ∀ n, FiniteDimensional k (G n) := by
  constructor
  · refine ⟨s, eq_top_iff.mpr ?_⟩
    have hi := (DirectSum.Decomposition.isInternal G).submodule_iSup_eq_top
    have hl := iSup_le (OMA.step_adjoin h h0)
    rw [hi] at hl
    exact fun x _ => hl (Submodule.mem_top : x ∈ (⊤ : Submodule k A))
  · intro n
    apply OMA.FG.finiteDimensional (OMA.step_fg h _ n)
    have he : G 0 = LinearMap.range (Algebra.linearMap k A) := SetLike.coe_injective h0
    rw [he]
    exact Module.Finite.iff_fg.mp inferInstance

theorem OMA.proj_mul_hom {k A : Type*} [Field k] [Ring A] [Algebra k A] {G : ℕ → Submodule k A} [GradedRing G] {s : Finset A} {x : A} (hx : x ∈ s) {j : ℕ} (hj : x ∈ G (j+1)) (n : ℕ) (a : A) : (DirectSum.decompose G (a*x) (n+1) : A) ∈ (⨆ i : Fin (n+1), ⨆ y : s, (G i).map (LinearMap.mulRight k (y : A)) : Submodule k A) := by
  let T := (⨆ i : Fin (n+1), ⨆ y : s, (G i).map (LinearMap.mulRight k (y : A)) : Submodule k A)
  let f := (GradedAlgebra.proj G (n+1)).comp (LinearMap.mulRight k x)
  change a ∈ T.comap f
  suffices h : (⊤ : Submodule k A) ≤ T.comap f from h Submodule.mem_top
  rw [← (DirectSum.Decomposition.isInternal G).submodule_iSup_eq_top]
  refine iSup_le fun i b hb => ?_
  have hm := SetLike.mul_mem_graded hb hj
  change (DirectSum.decompose G (b*x) (n+1) : A) ∈ T
  by_cases he : i + (j+1) = n+1
  · have hmem : b*x ∈ G (n+1) := he ▸ hm
    rw [DirectSum.decompose_of_mem_same G hmem]
    have hle : (G i).map (LinearMap.mulRight k x) ≤ T := le_iSup_of_le (⟨i,by omega⟩ : Fin (n+1)) (le_iSup_of_le (⟨x,hx⟩ : s) le_rfl)
    exact hle ⟨b,hb,rfl⟩
  · rw [DirectSum.decompose_of_mem_ne G hm he]
    exact T.zero_mem

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main := by
  intro k A _ _ _ G _ _ h0
  obtain ⟨s,hs,he⟩ := OMA.finPosGens G
  apply OMA.fromStep (s := s) _ h0
  intro n x hx
  have hspan : x ∈ Submodule.span A (↑s : Set A) := he ▸ Submodule.subset_span (show x ∈ {y | ∃ j, y ∈ G (j+1)} from ⟨n,hx⟩)
  let T := (⨆ i : Fin (n+1), ⨆ y : s, (G i).map (LinearMap.mulRight k (y : A)) : Submodule k A)
  have aux : ∀ a : A, GradedAlgebra.proj G (n+1) (a*x) ∈ T := by
    clear hx
    induction hspan using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,hj⟩ := hs hy
      exact fun a => OMA.proj_mul_hom hy hj n a
    | zero => simp [T]
    | add y z _ _ hy hz => exact fun a => by simpa [mul_add] using T.add_mem (hy a) (hz a)
    | smul r y _ hy => exact fun a => by simpa [smul_eq_mul,mul_assoc] using hy (a*r)
  have hp := aux 1
  simp only [one_mul] at hp
  change (DirectSum.decompose G x (n+1) : A) ∈ T at hp
  rwa [DirectSum.decompose_of_mem_same G hx] at hp
