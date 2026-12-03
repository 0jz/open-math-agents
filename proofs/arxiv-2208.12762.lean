import OMAStatements.S_arxiv_2208_12762
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12762.main := by
  intro S _ F T s φ hT hF
  let e := (φ.prodCongr φ).mapSubgroup
  have hc : φ.mapSubgroup (Subgroup.closure {(s : S)}) = Subgroup.closure {φ s} := by
    simp [MulEquiv.coe_mapSubgroup, MonoidHom.map_closure]
  have hu (P : Subgroup S) := (φ.mapSubgroup.map_sup P (Subgroup.closure {(s : S)})).trans (congrArg (φ.mapSubgroup P ⊔ ·) hc)
  have hm (R : Subgroup (S × S)) : (φ s, φ s) ∈ e R ↔ ((s : S), (s : S)) ∈ R := by
    change (φ.prodCongr φ) ((s : S), (s : S)) ∈ R.map (φ.prodCongr φ).toMonoidHom ↔ _
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
  constructor
  · intro P Q R
    have hp : e (P.prod Q) = (φ.mapSubgroup P).prod (φ.mapSubgroup Q) := by
      ext x
      simp only [e, MulEquiv.coe_mapSubgroup, Subgroup.mem_map_equiv, Subgroup.mem_prod]
      rfl
    unfold OMA.S_arxiv_2208_12762.centralizerGraph
    apply and_congr (hF P Q R)
    constructor
    · rintro ⟨E, hE, hs, hr⟩
      obtain ⟨A, rfl⟩ := e.surjective E
      refine ⟨A, (hF _ _ _).mp ?_, (hm A).mp hs, e.injective ?_⟩
      · simpa only [hu] using hE
      · rw [e.map_inf, hp]; exact hr
    · rintro ⟨A, ha, hs, rfl⟩
      refine ⟨e A, ?_, (hm A).mpr hs, ?_⟩
      · simpa only [hu] using (hF _ _ _).mpr ha
      · exact (e.map_inf _ _).trans (congrArg (e A ⊓ ·) hp)
  · intro R
    have he : (e R).map (MonoidHom.snd S S) = φ.mapSubgroup (R.map (MonoidHom.snd S S)) := by
      simp only [e, MulEquiv.coe_mapSubgroup, Subgroup.map_map]
      rfl
    unfold OMA.S_arxiv_2208_12762.weylStabilizerGraph
    apply and_congr (by simpa only [hT] using hF T T R)
    apply and_congr _ (hm R)
    change (e R).map _ = T ↔ _
    rw [he, ← hT, φ.mapSubgroup.injective.eq_iff, hT]
