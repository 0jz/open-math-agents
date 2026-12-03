import OMAStatements.S_arxiv_2606_25641
import Mathlib

open OMA.S_arxiv_2606_25641

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_25641.main := by
  intro R _ _ n
  classical
  constructor
  · intro v hv
    obtain ⟨i,u,hu⟩ := hv
    let f := LinearMap.toSpanSingleton R (Fin n → R) v
    let g : (Fin n → R) →ₗ[R] R := (↑u⁻¹ : R) • LinearMap.proj i
    have hg (a : R) : g (f a) = a := by
      change (↑u⁻¹ : R) * (a * v i) = a
      rw [← hu, mul_left_comm]; simp
    rw [ProjectiveLine, ← LinearMap.range_toSpanSingleton]
    let e := LinearEquiv.ofInjective f (Function.LeftInverse.injective hg)
    refine ⟨⟨e⟩, (e.toLinearMap.comp g).ker, LinearMap.isCompl_of_proj ?_⟩
    rintro ⟨_, a, rfl⟩
    apply Subtype.ext
    change f (g (f a)) = f a
    rw [hg]
  constructor
  · intro P hP
    obtain ⟨⟨e⟩, Q, hQ⟩ := hP
    let v : Fin n → R := (e 1 : (Fin n → R))
    let g := e.symm.toLinearMap.comp (P.projectionOnto Q hQ)
    have hg : g v = 1 := by simp [g,v]
    refine ⟨v, ?_, le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr (e 1).property) ?_⟩
    · by_contra hn
      have hsum : (∑ i, v i • Pi.single i (1:R)) = v := by ext j; simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
      have hm : g v ∈ IsLocalRing.maximalIdeal R := by
        rw [← hsum, map_sum]
        apply Submodule.sum_mem
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm]
        apply Ideal.mul_mem_left
        exact fun hi => hn ⟨i, hi⟩
      rw [hg] at hm
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hm)
    · intro x hx
      obtain ⟨r,hr⟩ := e.surjective ⟨x,hx⟩
      apply Submodule.mem_span_singleton.mpr
      refine ⟨r, ?_⟩
      have h : r • e 1 = (⟨x,hx⟩ : P) := by rw [← e.map_smul, smul_eq_mul, mul_one, hr]
      exact congrArg Subtype.val h
  · intro v w hv hw
    obtain ⟨i,hi⟩ := hv
    obtain ⟨j,hj⟩ := hw
    constructor
    · intro h
      have hm : w ∈ Submodule.span R {v} := h ▸ Submodule.mem_span_singleton_self w
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
      have hau : IsUnit a := isUnit_of_mul_isUnit_left (x := a) (y := v j) (by simpa [← ha] using hj)
      obtain ⟨u,rfl⟩ := hau
      refine ⟨u,ha,?_⟩
      intro b hb
      apply Units.ext
      apply hi.mul_right_cancel
      exact congr_fun (hb.trans ha.symm) i
    · rintro ⟨u,hu,_⟩
      rw [← hu, Submodule.span_singleton_smul_eq u.isUnit]
