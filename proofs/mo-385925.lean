import OMAStatements.S_mo_385925

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ h
  intro D
  have hcomm : ∀ x y : L, ⁅x, y⁆ ∈ D := fun x y =>
    Submodule.subset_span ⟨(x, y), rfl⟩
  have hcen : ∀ x d : L, d ∈ D → ⁅x, d⁆ = 0 := by
    intro x d hd
    induction hd using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, rfl⟩ := hz
      exact h x p.1 p.2
    | zero => simp
    | add a b _ _ ha hb => rw [lie_add, ha, hb, add_zero]
    | smul c a _ ha => rw [lie_smul, ha, smul_zero]
  have hcen' : ∀ d x : L, d ∈ D → ⁅d, x⁆ = 0 := by
    intro d x hd
    rw [← lie_skew, hcen x d hd, neg_zero]
  have hz : ∀ d : L, d ∈ D → D.mkQ d = 0 := by
    intro d hd
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hd
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.mkQ (Submodule.range_mkQ D)
  have hs' : ∀ q, D.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  have hmem : ∀ x : L, x - s (D.mkQ x) ∈ D := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have := hs' (D.mkQ x)
    simp only [Submodule.mkQ_apply] at this ⊢
    rw [this, sub_self]
  let g : L →ₗ[k] D := LinearMap.codRestrict D (LinearMap.id - s ∘ₗ D.mkQ) (fun x => hmem x)
  let f : L →ₗ[k] ((L ⧸ D) × D) := LinearMap.prod D.mkQ g
  let finv : ((L ⧸ D) × D) →ₗ[k] L := LinearMap.coprod s D.subtype
  have h1 : f ∘ₗ finv = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨q, d⟩
    have hq : D.mkQ (s q + (d : L)) = q := by
      rw [map_add, hs', hz _ d.2, add_zero]
    refine Prod.ext ?_ ?_
    · simp [f, finv, hq]
    · apply Subtype.ext
      change s q + (d : L) - s (D.mkQ (s q + (d : L))) = d
      rw [hq]
      abel
  have h2 : finv ∘ₗ f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp [f, finv, g]
  let e : L ≃ₗ[k] ((L ⧸ D) × D) := LinearEquiv.ofLinear f finv h1 h2
  refine ⟨s, e, hs', fun x => rfl, fun x y => ⟨?_, ?_⟩⟩
  · show D.mkQ ⁅x, y⁆ = 0
    exact hz _ (hcomm x y)
  · show ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = ⁅s (D.mkQ x), s (D.mkQ y)⁆
    rw [hz _ (hcomm x y)]
    have hx := hmem x
    have hy := hmem y
    generalize hdx : x - s (D.mkQ x) = a at hx
    generalize hdy : y - s (D.mkQ y) = b at hy
    have ex : s (D.mkQ x) = x - a := by rw [← hdx]; abel
    have ey : s (D.mkQ y) = y - b := by rw [← hdy]; abel
    rw [map_zero, sub_zero, ex, ey, sub_lie, lie_sub, lie_sub,
      hcen x _ hy, hcen' _ y hx, hcen' _ _ hx]
    abel
