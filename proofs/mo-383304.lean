import OMAStatements.S_mo_383304

open Filter OMA.S_mo_383304
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  have hev : ∀ a : nullSequences G, ∀ k, ∀ᶠ n in atTop, a.1 n k = 0 := by
    intro a k
    have h : Tendsto (fun n => a.1 n k) atTop (𝓝 0) :=
      tendsto_pi_nhds.1 (show Tendsto (a : ℕ → ℕ → G) atTop (𝓝 0) from a.2) k
    rw [nhds_discrete, tendsto_pure] at h
    exact h
  have hfin : ∀ a : nullSequences G, ∀ k, (Function.support fun n => a.1 n k).Finite := by
    intro a k
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev a k)
    refine (Set.finite_Iio N).subset ?_
    intro n hn
    by_contra h
    exact hn (hN n (not_lt.1 h))
  have hinv : ∀ F : ℕ → ℕ →₀ G, (fun n k => F k n) ∈ nullSequences G := by
    intro F
    show Tendsto (fun n k => F k n) atTop (𝓝 0)
    rw [tendsto_pi_nhds]
    intro k
    rw [nhds_discrete, tendsto_pure, eventually_atTop]
    refine ⟨(F k).support.sup id + 1, fun n hn => ?_⟩
    by_contra h
    have hm : n ∈ (F k).support := Finsupp.mem_support_iff.2 h
    have := Finset.le_sup (f := id) hm
    simp only [id] at this
    omega
  exact ⟨{ toFun := fun a k => Finsupp.ofSupportFinite (fun n => a.1 n k) (hfin a k)
           invFun := fun F => ⟨fun n k => F k n, hinv F⟩
           left_inv := fun a => Subtype.ext rfl
           right_inv := fun F => funext fun k => Finsupp.ext fun n => by
             simp [Finsupp.ofSupportFinite_coe]
           map_add' := fun a b => funext fun k => Finsupp.ext fun n => by
             simp [Finsupp.ofSupportFinite_coe] }⟩
