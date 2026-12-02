import OMAStatements.S_mo_301111
import Mathlib

namespace OMA.W227

open Matrix OMA.S_mo_301111
open scoped Pointwise

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

def q (x : Fin n → ℤ) : ℤ := dotProduct x (A.mulVec x)

theorem q_par (x y : Fin n → ℤ) : q A (x - y) + q A (x + y) = 2 * q A x + 2 * q A y := by
  simp only [q, mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct, sub_dotProduct,
    dotProduct_sub]
  ring

theorem q_smul (c : ℤ) (z : Fin n → ℤ) : q A (c • z) = c ^ 2 * q A z := by
  simp only [q, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem q_pos (hA : A.PosDef) {x : Fin n → ℤ} (hx : x ≠ 0) : 0 < q A x := by
  have := hA.dotProduct_mulVec_pos hx
  simpa [q] using this

theorem shell_finite (hA : A.PosDef) (d : ℤ) : {x : Fin n → ℤ | q A x = d}.Finite := by
  let N : ℕ := 4 * d.toNat + 1
  apply Set.Finite.of_injOn (f := fun (x : Fin n → ℤ) (i : Fin n) => ((x i : ℤ) : ZMod N))
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro x hx y hy hxy
  by_contra hne
  have hdiv : ∀ i, (N : ℤ) ∣ x i - y i := fun i => by
    have := congrFun hxy i
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this.symm
  choose z hz using hdiv
  have hxy' : x - y = (N : ℤ) • z := by
    ext i
    simp [hz i]
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hne
    have : x - y = 0 := by simpa using hxy'
    exact sub_eq_zero.1 this
  have h1 := q_pos A hA hz0
  have h2 := q_par A x y
  have h3 := q_smul A (N : ℤ) z
  have h4 : 0 ≤ q A (x + y) := by
    by_cases h : x + y = 0
    · simp [h, q]
    · exact (q_pos A hA h).le
  rw [← hxy'] at h3
  have hx' : q A x = d := hx
  have hy' : q A y = d := hy
  have hN : (N : ℤ) = 4 * d.toNat + 1 := by simp [N]
  have h5 : d ≤ d.toNat := Int.self_le_toNat d
  have h6 : (0 : ℤ) ≤ d.toNat := Int.natCast_nonneg _
  have h7 : (N : ℤ) ^ 2 ≤ (N : ℤ) ^ 2 * q A z := by nlinarith
  have h8 : (N : ℤ) ≤ (N : ℤ) ^ 2 := by nlinarith
  linarith

theorem finite_orth (hA : A.PosDef) : Finite (orthGroup A) := by
  have hfin : ∀ i : Fin n, Finite {x : Fin n → ℤ // q A x = q A (Pi.single i 1)} := fun i =>
    (shell_finite A hA _).to_subtype
  let f : orthGroup A → (∀ i : Fin n, {x : Fin n → ℤ // q A x = q A (Pi.single i 1)}) :=
    fun g i => ⟨g.1 (Pi.single i 1), g.2 _⟩
  apply Finite.of_injective f
  intro g h hgh
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.pi_ext
  intro i c
  have := congrArg Subtype.val (congrFun hgh i)
  have hc : (Pi.single i c : Fin n → ℤ) = c • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  simp only [LinearEquiv.coe_coe]
  rw [hc, map_smul, map_smul]
  exact congrArg _ this

theorem exists_free (hn : 0 < n) [Finite (orthGroup A)] :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ ∀ g : orthGroup A, g.1 x = x → g = 1 := by
  classical
  have := Fintype.ofFinite (orthGroup A)
  let K : orthGroup A → AddSubgroup (Fin n → ℤ) := fun g =>
    (LinearMap.ker ((g.1 : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) - LinearMap.id)).toAddSubgroup
  let H : Option (orthGroup A) → AddSubgroup (Fin n → ℤ) := fun o =>
    match o with
    | none => ⊥
    | some g => if g = 1 then ⊥ else K g
  by_contra hcon
  push Not at hcon
  have hcov : ⋃ i ∈ (Finset.univ : Finset (Option (orthGroup A))),
      ((fun _ => 0 : Option (orthGroup A) → (Fin n → ℤ)) i) +ᵥ (H i : Set (Fin n → ℤ)) =
        Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    simp only [Set.mem_iUnion, zero_vadd]
    by_cases hx : x = 0
    · exact ⟨none, Finset.mem_univ _, by simp [H, hx]⟩
    · obtain ⟨g, hg, hg1⟩ := hcon x hx
      refine ⟨some g, Finset.mem_univ _, ?_⟩
      simp [H, hg1, K, hg]
  obtain ⟨k, -, hk⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover hcov
  obtain ⟨m, hm, key⟩ : ∃ m : ℕ, m ≠ 0 ∧ ∀ x : Fin n → ℤ, m • x ∈ H k :=
    ⟨_, hk.index_ne_zero, fun x => AddSubgroup.nsmul_index_mem _ x⟩
  have hne : H k ≠ ⊥ := by
    intro hb
    have h1 := key (Pi.single ⟨0, hn⟩ 1)
    rw [hb, AddSubgroup.mem_bot] at h1
    have h2 := congrFun h1 ⟨0, hn⟩
    simp at h2
    exact hm h2
  rcases k with _ | g
  · exact hne rfl
  · by_cases hg : g = 1
    · exact hne (by simp [H, hg])
    · have hHk : H (some g) = K g := by simp [H, hg]
      apply hg
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      have h1 := key x
      rw [hHk] at h1
      have h2 : g.1 (m • x) = m • x := by
        simpa [K, sub_eq_zero] using h1
      rw [map_nsmul] at h2
      show g.1 x = x
      exact smul_right_injective _ hm h2

theorem aux.{u} : ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℤ),
    A.PosDef → ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ (orthGroup A) V) [ρ.IsIrreducible],
    ∀ D : ℕ, ∃ d : ℕ, D < d ∧
      ∃ F : V →ₗ[ℂ] (shell A d → ℂ), Function.Injective F ∧
        ∀ (g : orthGroup A) (v : V) (x : shell A d),
          F (ρ g v) (shellAction g x) = F v x := by
  intro n hn A hA V _ _ _ ρ _ D
  classical
  have := finite_orth A hA
  obtain ⟨x1, hx1, hfree1⟩ := exists_free A hn
  let x0 : Fin n → ℤ := ((D : ℤ) + 1) • x1
  have hq1 := q_pos A hA hx1
  have hq0 : q A x0 = ((D : ℤ) + 1) ^ 2 * q A x1 := q_smul A _ _
  let d : ℕ := (q A x0).toNat
  have hd : (d : ℤ) = q A x0 := Int.toNat_of_nonneg (by rw [hq0]; positivity)
  have hDd : D < d := by
    zify
    rw [hd, hq0]
    nlinarith
  have hfree : ∀ g : orthGroup A, g.1 x0 = x0 → g = 1 := by
    intro g hg
    apply hfree1
    simp only [x0, map_smul] at hg
    exact smul_right_injective _ (by positivity : (D : ℤ) + 1 ≠ 0) hg
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ v0).1 h)
  let N : Subrepresentation ρ := ⟨⨅ k : orthGroup A, LinearMap.ker (φ ∘ₗ ρ k), by
    intro g v hv
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hv ⊢
    intro k
    have := hv (k * g)
    rwa [map_mul] at this⟩
  have hN : N = ⊥ := by
    rcases eq_bot_or_eq_top N with h | h
    · exact h
    · exfalso
      have h1 : v0 ∈ (⊤ : Subrepresentation ρ) := Submodule.mem_top
      rw [← h] at h1
      have h2 := (Submodule.mem_iInf _).1 h1 1
      simp at h2
      exact hφ h2
  have hNmem : ∀ v, (∀ k : orthGroup A, φ (ρ k v) = 0) → v = 0 := by
    intro v hv
    have h1 : v ∈ N := (Submodule.mem_iInf _).2 (fun k => by simpa using hv k)
    rw [hN] at h1
    exact (Submodule.mem_bot ℂ).1 h1
  let F : V →ₗ[ℂ] (shell A d → ℂ) := LinearMap.pi fun x =>
    if h : ∃ k : orthGroup A, k.1 x0 = x.1 then φ ∘ₗ ρ (Classical.choose h)⁻¹ else 0
  have hF : ∀ (k : orthGroup A) (x : shell A d), k.1 x0 = x.1 → ∀ v, F v x = φ (ρ k⁻¹ v) := by
    intro k x hk v
    have h : ∃ k : orthGroup A, k.1 x0 = x.1 := ⟨k, hk⟩
    have hc := Classical.choose_spec h
    have hck : Classical.choose h = k := by
      have h1 : (k⁻¹ * Classical.choose h) = 1 := hfree _ (by
        show k.1.symm ((Classical.choose h).1 x0) = x0
        rw [hc, ← hk]
        exact k.1.symm_apply_apply x0)
      exact (inv_mul_eq_one.1 h1).symm
    simp only [F, LinearMap.pi_apply, dif_pos h]
    rw [hck]
    rfl
  refine ⟨d, hDd, F, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    apply hNmem
    intro k
    have h1 := hF k⁻¹ ⟨k⁻¹.1 x0, (k⁻¹.2 x0).trans hd.symm⟩ rfl v
    have h2 : F v ⟨k⁻¹.1 x0, (k⁻¹.2 x0).trans hd.symm⟩ = 0 := by
      rw [hv]
      rfl
    rw [h2] at h1
    simpa using h1.symm
  · intro g v x
    by_cases h : ∃ k : orthGroup A, k.1 x0 = x.1
    · obtain ⟨k, hk⟩ := h
      have hgk : (g * k).1 x0 = (shellAction g x).1 := by
        show g.1 (k.1 x0) = g.1 x.1
        rw [hk]
      rw [hF k x hk v, hF (g * k) (shellAction g x) hgk (ρ g v)]
      have h1 : ρ (g * k)⁻¹ (ρ g v) = ρ ((g * k)⁻¹ * g) v := by
        rw [map_mul]
        rfl
      rw [h1]
      congr 3
      group
    · have h' : ¬ ∃ k : orthGroup A, k.1 x0 = (shellAction g x).1 := by
        rintro ⟨k, hk⟩
        apply h
        refine ⟨g⁻¹ * k, ?_⟩
        show g.1.symm (k.1 x0) = x.1
        rw [hk]
        exact g.1.symm_apply_apply x.1
      simp only [F, LinearMap.pi_apply, dif_neg h, dif_neg h']
      rfl

end OMA.W227

theorem OMA.solution : type_of% @OMA.S_mo_301111.main := OMA.W227.aux
