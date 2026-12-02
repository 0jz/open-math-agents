import OMAStatements.S_mo_278909
import Mathlib

theorem OMA.aux278 {S : Type*} [Ring S] {N : Type*} {K : Type*}
    [AddCommGroup N] [Module S N] [AddCommGroup K] [Module S K]
    (hB : OMA.S_mo_278909.IsBaer S N)
    (i : N →ₗ[S] K) (r : K →ₗ[S] N) (hri : ∀ n, r (i n) = n)
    (j : K →ₗ[S] N) (s : N →ₗ[S] K) (hsj : ∀ k, s (j k) = k) :
    Nonempty (N ≃ₗ[S] K) := by
  let φ : Module.End S N := j.comp i
  let ψ : Module.End S N := r.comp s
  have hφ : ∀ n, φ n = j (i n) := fun n => rfl
  have hψ : ∀ n, ψ n = r (s n) := fun n => rfl
  have hsucc : ∀ (k : ℕ) (b : N), (φ ^ (k + 1)) b = φ ((φ ^ k) b) := by
    intro k b; rw [pow_succ']; rfl
  let G : Set N := {m | ∃ k : ℕ, ∃ b, s b = 0 ∧ m = (φ ^ k) b}
  obtain ⟨V, hV⟩ := hB (Submodule.span S G)
  have h1 : (1 : Module.End S N) ∈ OMA.S_mo_278909.annihilator (Submodule.span S G) ⊔ V := by
    rw [hV.sup_eq_top]; trivial
  obtain ⟨a, ha, v, hv, hav⟩ := Submodule.mem_sup.mp h1
  have key : ∀ f ∈ OMA.S_mo_278909.annihilator (Submodule.span S G), ∀ m, f (a m) = f m := by
    intro f hf m
    have hfv : f * v ∈ V := V.smul_mem f hv
    have hfv2 : f * v ∈ OMA.S_mo_278909.annihilator (Submodule.span S G) := by
      have e : f * v = f - f • a := by
        rw [smul_eq_mul]
        calc f * v = f * (a + v) - f * a := by rw [mul_add]; abel
          _ = f - f * a := by rw [hav, mul_one]
      rw [e]
      exact Submodule.sub_mem _ hf (Submodule.smul_mem _ f ha)
    have h0 : f * v = 0 := Submodule.disjoint_def.mp hV.disjoint _ hfv2 hfv
    have h2 : f = f * a := by
      calc f = f * 1 := (mul_one f).symm
        _ = f * (a + v) := by rw [hav]
        _ = f * a := by rw [mul_add, h0, add_zero]
    calc f (a m) = (f * a) m := rfl
      _ = f m := by rw [← h2]
  have hmem : ∀ f : Module.End S N, (∀ (k : ℕ) (b : N), s b = 0 → f ((φ ^ k) b) = 0) →
      f ∈ OMA.S_mo_278909.annihilator (Submodule.span S G) := by
    intro f hf x hx
    have hle : Submodule.span S G ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro m ⟨k, b, hb, rfl⟩
      exact LinearMap.mem_ker.mpr (hf k b hb)
    exact LinearMap.mem_ker.mp (hle hx)
  have ha' : ∀ (k : ℕ) (b : N), s b = 0 → a ((φ ^ k) b) = 0 :=
    fun k b hb => ha _ (Submodule.subset_span ⟨k, b, hb, rfl⟩)
  have haa : ∀ m, a (a m) = a m := key a ha
  have F1 : ∀ b, s b = 0 → a b = 0 := by
    intro b hb
    have := ha' 0 b hb
    simpa using this
  have F2 : ∀ e, a e = 0 → a (φ e) = 0 := by
    intro e he
    have hm : a * φ ∈ OMA.S_mo_278909.annihilator (Submodule.span S G) := by
      apply hmem
      intro k b hb
      show a (φ ((φ ^ k) b)) = 0
      rw [← hsucc]
      exact ha' (k + 1) b hb
    have := key (a * φ) hm e
    rw [he, map_zero] at this
    exact this.symm
  have F3 : ∀ m, a m = 0 → ∃ b e', s b = 0 ∧ a e' = 0 ∧ m = b + φ e' := by
    intro m hm
    have hq : (j.comp ((LinearMap.id - i.comp r).comp s) : Module.End S N) ∈
        OMA.S_mo_278909.annihilator (Submodule.span S G) := by
      apply hmem
      intro k b hb
      rcases k with _ | k
      · simp [hb]
      · rw [hsucc]
        simp [hφ, hsj, hri]
    have hq2 := key _ hq m
    rw [hm, map_zero] at hq2
    have hq3 : s m = i (r (s m)) := by
      have h := congrArg s hq2
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hsj, map_zero] at h
      exact sub_eq_zero.mp h.symm
    have hh : φ * a * ψ ∈ OMA.S_mo_278909.annihilator (Submodule.span S G) := by
      apply hmem
      intro k b hb
      rcases k with _ | k
      · show φ (a (ψ ((φ ^ 0) b))) = 0
        simp [hψ, hb]
      · show φ (a (ψ ((φ ^ (k + 1)) b))) = 0
        rw [hsucc, hψ, hφ ((φ ^ k) b), hsj, hri, ha' k b hb, map_zero]
    have hh2 := key _ hh m
    rw [hm, map_zero] at hh2
    have hh3 : a (ψ m) = 0 := by
      have h : φ (a (ψ m)) = 0 := hh2.symm
      have h' := congrArg ψ h
      rw [hψ, hφ, hsj, hri, map_zero] at h'
      exact h'
    refine ⟨m - φ (ψ m), ψ m, ?_, hh3, by abel⟩
    rw [map_sub, hφ, hψ, hsj, ← hq3, sub_self]
  let Θ : N →ₗ[S] K := s.comp (φ.comp (LinearMap.id - a) + a)
  have hΘ : ∀ n, Θ n = s (φ (n - a n) + a n) := fun n => rfl
  have hinj : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    rw [hΘ] at hn
    have h1 := F1 _ hn
    have h2 : a (n - a n) = 0 := by rw [map_sub, haa, sub_self]
    have h3 := F2 _ h2
    rw [map_add, h3, haa, zero_add] at h1
    rw [h1, sub_zero, add_zero, hφ, hsj] at hn
    have := congrArg r hn
    rw [hri, map_zero] at this
    exact this
  have hsurj : Function.Surjective Θ := by
    intro k
    have h2 : a (j k - a (j k)) = 0 := by rw [map_sub, haa, sub_self]
    obtain ⟨b, e', hb, he', hdec⟩ := F3 _ h2
    refine ⟨e' + a (j k), ?_⟩
    rw [hΘ, map_add a, he', haa, zero_add, add_sub_cancel_right]
    have h3 : j k = b + φ e' + a (j k) := by rw [← hdec]; abel
    have h4 := congrArg s h3
    rw [hsj, add_assoc, map_add s, hb, zero_add] at h4
    exact h4.symm
  exact ⟨LinearEquiv.ofBijective Θ ⟨hinj, hsurj⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_278909.main := by
  intro R _ N K _ _ _ _ hN _ hNK hKN
  obtain ⟨i, r, hri⟩ := hNK
  obtain ⟨j, s, hsj⟩ := hKN
  exact OMA.aux278 hN i r (fun n => LinearMap.congr_fun hri n) j s
    (fun k => LinearMap.congr_fun hsj k)
