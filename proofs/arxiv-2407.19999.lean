import OMAStatements.S_arxiv_2407_19999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  constructor
  · rintro ⟨n, a, b, h⟩
    constructor
    · refine ⟨n, a.comp (LinearMap.inl R M N), (LinearMap.fst R M N).comp b, ?_⟩
      intro x
      simpa using congrArg Prod.fst (h (x, 0))
    · refine ⟨n, a.comp (LinearMap.inr R M N), (LinearMap.snd R M N).comp b, ?_⟩
      intro x
      simpa using congrArg Prod.snd (h (0, x))
  · rintro ⟨⟨n, a, b, h⟩, ⟨k, c, d, g⟩⟩
    let A : M × N →ₗ[R] (Fin (n+k) → R) :=
      { toFun := fun x => Fin.append (a x.1) (c x.2)
        map_add' := by intro x y; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
        map_smul' := by intro s x; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }
    let B : (Fin (n+k) → R) →ₗ[R] M × N :=
      { toFun := fun f => (b (fun j => f (Fin.castAdd k j)), d (fun j => f (Fin.natAdd n j)))
        map_add' := by intro x y; change (b (_ + _), d (_ + _)) = _; simp
        map_smul' := by intro s x; change (b (s • _), d (s • _)) = _; simp }
    refine ⟨n+k, A, B, ?_⟩
    intro x
    simp [A, B, h, g]
    norm_cast
