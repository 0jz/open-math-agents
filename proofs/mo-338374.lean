import OMAStatements.S_mo_338374

open OMA.S_mo_338374

private def splitIso {G S : GrpCat.{0}} (p : G →* S) (s : S →* G)
    (hsp : Function.RightInverse s p) :
    let φ : S →* MulAut (GrpCat.of p.ker) :=
      { toFun := fun x =>
          { toFun := fun n =>
              ⟨s x * n.1 * (s x)⁻¹, by
                simp [MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.mem_ker.mp n.2]⟩
            invFun := fun n =>
              ⟨(s x)⁻¹ * n.1 * s x, by
                simp [MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.mem_ker.mp n.2]⟩
            left_inv := fun n => by
              ext
              group
            right_inv := fun n => by
              ext
              group
            map_mul' := fun a b => by
              ext
              change s x * (a.1 * b.1) * (s x)⁻¹ = (s x * a.1 * (s x)⁻¹) * (s x * b.1 * (s x)⁻¹)
              group }
        map_one' := by
          ext n
          simp
        map_mul' := fun x y => by
          ext n
          change s (x * y) * n.1 * (s (x * y))⁻¹ = s x * (s y * n.1 * (s y)⁻¹) * (s x)⁻¹
          rw [map_mul]
          group }
    (GrpCat.of (GrpCat.of p.ker ⋊[φ] S)) ≃* G := by
  intro φ
  refine
    { toFun := fun x => x.left.1 * s x.right
      invFun := fun g =>
        ⟨⟨g * (s (p g))⁻¹, by
          simp [MonoidHom.mem_ker, map_mul, map_inv, hsp (p g)]⟩, p g⟩
      left_inv := fun x => by
        rcases x with ⟨⟨n, hn⟩, y⟩
        have hpy : p (n * s y) = y := by
          rw [map_mul, MonoidHom.mem_ker.mp hn, one_mul, hsp y]
        ext
        · change (n * s y) * (s (p (n * s y)))⁻¹ = n
          rw [hpy]
          group
        · exact hpy
      right_inv := fun g => by
        change g * (s (p g))⁻¹ * s (p g) = g
        group
      map_mul' := fun a b => by
        rcases a with ⟨⟨n₁, hn₁⟩, x₁⟩
        rcases b with ⟨⟨n₂, hn₂⟩, x₂⟩
        change (n₁ * (s x₁ * n₂ * (s x₁)⁻¹)) * s (x₁ * x₂) = (n₁ * s x₁) * (n₂ * s x₂)
        rw [map_mul]
        group }

private lemma hasSplitSeries_semidirect {K : GrpCat.{0}} (hK : HasSplitSeries K) :
    ∀ (H : GrpCat.{0}) (φ : K →* MulAut H),
      HasSplitSeries H → HasSplitSeries (GrpCat.of (H ⋊[φ] K)) := by
  induction hK with
  | simple K hfin hsimp =>
    intro H φ hH
    let p : GrpCat.of (H ⋊[φ] K) →* K := SemidirectProduct.rightHom
    let s : K →* GrpCat.of (H ⋊[φ] K) := SemidirectProduct.inr
    have hsp : Function.RightInverse s p := fun k => rfl
    have e : H ≃* GrpCat.of p.ker :=
      { toFun := fun h => ⟨SemidirectProduct.inl h, rfl⟩
        invFun := fun x => x.1.left
        left_inv := fun h => rfl
        right_inv := fun x => by
          rcases x with ⟨⟨h, k⟩, hk⟩
          have hk1 : k = 1 := hk
          subst hk1
          rfl
        map_mul' := fun a b => Subtype.ext (map_mul SemidirectProduct.inl a b) }
    exact HasSplitSeries.peel p s hsp hfin hsimp (HasSplitSeries.iso e hH)
  | @iso K₁ K₂ e hK₁ ih =>
    intro H φ hH
    let φ₁ : K₁ →* MulAut H := φ.comp e.toMonoidHom
    have h1 : HasSplitSeries (GrpCat.of (H ⋊[φ₁] K₁)) := ih H φ₁ hH
    have isoSD : GrpCat.of (H ⋊[φ₁] K₁) ≃* GrpCat.of (H ⋊[φ] K₂) :=
      { toFun := fun x => ⟨x.left, e x.right⟩
        invFun := fun y => ⟨y.left, e.symm y.right⟩
        left_inv := fun ⟨h, k⟩ => by simp
        right_inv := fun ⟨h, k⟩ => by simp
        map_mul' := fun ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ => by
          ext
          · rfl
          · exact map_mul e k₁ k₂ }
    exact HasSplitSeries.iso isoSD h1
  | @peel K S p s hsp hfin hsimp hker ih =>
    intro H φ hH
    let P : GrpCat.of (H ⋊[φ] K) →* S := p.comp SemidirectProduct.rightHom
    let sec : S →* GrpCat.of (H ⋊[φ] K) := SemidirectProduct.inr.comp s
    have hPsec : Function.RightInverse sec P := fun x => hsp x
    let ψ : GrpCat.of p.ker →* MulAut H := φ.comp p.ker.subtype
    have h1 : HasSplitSeries (GrpCat.of (H ⋊[ψ] GrpCat.of p.ker)) := ih H ψ hH
    have eKer : GrpCat.of (H ⋊[ψ] GrpCat.of p.ker) ≃* GrpCat.of P.ker :=
      { toFun := fun x => ⟨⟨x.left, x.right.1⟩, x.right.2⟩
        invFun := fun y => ⟨y.1.left, ⟨y.1.right, y.2⟩⟩
        left_inv := fun ⟨h, ⟨k, hk⟩⟩ => rfl
        right_inv := fun ⟨⟨h, k⟩, hk⟩ => rfl
        map_mul' := fun ⟨h₁, ⟨k₁, hk₁⟩⟩ ⟨h₂, ⟨k₂, hk₂⟩⟩ => rfl }
    exact HasSplitSeries.peel P sec hPsec hfin hsimp (HasSplitSeries.iso eKer h1)

theorem OMA.solution : type_of% @OMA.S_mo_338374.main := by
  intro G
  constructor
  · intro hG
    induction hG with
    | simple G hfin hsimp => exact HasSplitSeries.simple G hfin hsimp
    | iso e _ ih => exact HasSplitSeries.iso e ih
    | semidirect φ _ _ ihH ihK => exact hasSplitSeries_semidirect ihK _ φ ihH
  · intro hG
    induction hG with
    | simple G hfin hsimp => exact Generated.simple G hfin hsimp
    | iso e _ ih => exact Generated.iso e ih
    | @peel G S p s hsp hfin hsimp _ ih =>
      exact Generated.iso (splitIso p s hsp)
        (Generated.semidirect _ ih (Generated.simple S hfin hsimp))
