import OMAStatements.S_mo_180229
import Mathlib

namespace OMA.W261Q

open Filter Topology

noncomputable def U : Ultrafilter ℕ := Filter.hyperfilter ℕ

theorem tend {𝕜 : Type*} [RCLike 𝕜] (y : ℕ → 𝕜) (C : ℝ) (hC : ∀ n, ‖y n‖ ≤ C) :
    Tendsto y (U : Filter ℕ) (𝓝 (limUnder (U : Filter ℕ) y)) := by
  apply tendsto_nhds_limUnder
  have hK : IsCompact (Metric.closedBall (0 : 𝕜) C) := isCompact_closedBall 0 C
  obtain ⟨a, -, ha⟩ := hK.ultrafilter_le_nhds (U.map y) (by
    rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    apply Filter.univ_mem'
    intro m
    simpa using hC m)
  exact ⟨a, ha⟩

noncomputable def e : (ℕ → (ℕ → Bool)) ≃ (ℕ → Bool) :=
  (Equiv.curry ℕ ℕ Bool).symm.trans (Equiv.arrowCongr Nat.pairEquiv (Equiv.refl Bool))

noncomputable def F {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : (ℕ → Bool) => 𝕜) ⊤)
    (γ : ℕ → Bool) : 𝕜 := by
  classical
  exact if Function.Injective (e.symm γ) then
    limUnder (U : Filter ℕ) (fun n => x (e.symm γ n)) else 0

theorem tendF {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : (ℕ → Bool) => 𝕜) ⊤) (γ : ℕ → Bool) :
    Tendsto (fun n => x (e.symm γ n)) (U : Filter ℕ)
      (𝓝 (limUnder (U : Filter ℕ) (fun n => x (e.symm γ n)))) :=
  tend _ ‖x‖ (fun n => lp.norm_apply_le_norm ENNReal.top_ne_zero x _)

theorem normF {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : (ℕ → Bool) => 𝕜) ⊤) (γ : ℕ → Bool) :
    ‖F x γ‖ ≤ ‖x‖ := by
  unfold F
  split_ifs
  · have h := (tendF x γ).norm
    exact le_of_tendsto' h (fun n => lp.norm_apply_le_norm ENNReal.top_ne_zero x _)
  · simp

theorem memF {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : (ℕ → Bool) => 𝕜) ⊤) :
    Memℓp (F x) ⊤ := by
  rw [memℓp_infty_iff]
  exact ⟨‖x‖, by rintro _ ⟨γ, rfl⟩; exact normF x γ⟩

theorem F_add {𝕜 : Type*} [RCLike 𝕜] (x y : lp (fun _ : (ℕ → Bool) => 𝕜) ⊤) (γ : ℕ → Bool) :
    F (x + y) γ = F x γ + F y γ := by
  unfold F
  split_ifs
  · have h := (tendF x γ).add (tendF y γ)
    simp only [lp.coeFn_add, Pi.add_apply]
    exact h.limUnder_eq
  · simp

theorem F_smul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (x : lp (fun _ : (ℕ → Bool) => 𝕜) ⊤)
    (γ : ℕ → Bool) : F (c • x) γ = c * F x γ := by
  unfold F
  split_ifs
  · have h := (tendF x γ).const_mul c
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact h.limUnder_eq
  · simp

noncomputable def TL (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : (ℕ → Bool) => 𝕜) ⊤ →ₗ[𝕜] lp (fun _ : (ℕ → Bool) => 𝕜) ⊤ where
  toFun x := ⟨F x, memF x⟩
  map_add' x y := by
    ext γ
    simp only [lp.coeFn_add, Pi.add_apply]
    exact F_add x y γ
  map_smul' c x := by
    ext γ
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact F_smul c x γ

noncomputable def T (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : (ℕ → Bool) => 𝕜) ⊤ →L[𝕜] lp (fun _ : (ℕ → Bool) => 𝕜) ⊤ :=
  (TL 𝕜).mkContinuous 1 (fun x => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg _) (fun γ => normF x γ))

theorem T_apply {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : (ℕ → Bool) => 𝕜) ⊤) (γ : ℕ → Bool) :
    (T 𝕜 x) γ = F x γ := rfl

end OMA.W261Q

open OMA.W261Q in
theorem OMA.solution : type_of% @OMA.S_mo_180229.main := by
  intro 𝕜 _
  have hunc : Uncountable (ℕ → Bool) := by
    refine ⟨fun h => ?_⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    apply Function.cantor_surjective (fun n => {k | f n k = true})
    intro S
    classical
    obtain ⟨n, hn⟩ := hf (fun k => decide (k ∈ S))
    exact ⟨n, by ext k; simp [hn]⟩
  refine ⟨ℕ → Bool, hunc, T 𝕜, ?_, ?_⟩
  · intro x hx
    ext γ
    rw [T_apply]
    unfold F
    split_ifs with hinj
    · have h1 : Filter.Tendsto (fun n => x (e.symm γ n)) (U : Filter ℕ) (nhds 0) :=
        (hx.comp hinj.tendsto_cofinite).mono_left (Filter.hyperfilter_le_cofinite)
      rw [h1.limUnder_eq]; rfl
    · rfl
  · rintro ⟨M, hM, hT⟩
    have hinf : M.Infinite := fun h => hM h.countable
    let s : ℕ → (ℕ → Bool) := fun n => (hinf.natEmbedding M n : ℕ → Bool)
    have hs : Function.Injective s := by
      intro a b hab
      exact (hinf.natEmbedding M).injective (Subtype.ext hab)
    have hsM : ∀ n, s n ∈ M := fun n => (hinf.natEmbedding M n).2
    classical
    let x : lp (fun _ : (ℕ → Bool) => 𝕜) ⊤ :=
      ⟨fun i => if i ∈ M then 1 else 0, by
        have : Memℓp (fun i => if i ∈ M then (1 : 𝕜) else 0) ⊤ := by
          rw [memℓp_infty_iff]
          refine ⟨1, ?_⟩
          rintro _ ⟨i, rfl⟩
          dsimp only
          split_ifs <;> simp
        exact this⟩
    have hx0 : ∀ i ∉ M, x i = 0 := by
      intro i hi
      show (if i ∈ M then (1 : 𝕜) else 0) = 0
      rw [if_neg hi]
    have h := congrArg (fun z : lp (fun _ : (ℕ → Bool) => 𝕜) ⊤ => z (e s)) (hT x hx0)
    simp only [T_apply] at h
    unfold F at h
    rw [Equiv.symm_apply_apply, if_pos hs] at h
    have hc : (fun n => x (s n)) = fun _ => (1 : 𝕜) := by
      funext n
      show (if s n ∈ M then (1 : 𝕜) else 0) = 1
      rw [if_pos (hsM n)]
    rw [hc, tendsto_const_nhds.limUnder_eq] at h
    exact one_ne_zero h
