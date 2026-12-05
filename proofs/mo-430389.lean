import OMAStatements.S_mo_430389

open Set OMA.S_mo_430389

namespace OMA

lemma mo430389_select {X : Type*} [TopologicalSpace X] (F : ℕ → Set X)
    (hc : ∀ n, IsClosed (F n)) (hm : Monotone F) (he : ∀ x, ∃ n, x ∈ F n) :
    ∃ Ψ : X → ℕ, LowerSemicontinuous Ψ ∧ ∀ x, x ∈ F (Ψ x) := by
  classical
  let Ψ : X → ℕ := fun x => Nat.find (he x)
  have hs (x : X) : x ∈ F (Ψ x) := Nat.find_spec (he x)
  refine ⟨Ψ, lowerSemicontinuous_iff_isClosed_preimage.mpr ?_, hs⟩
  intro n
  have h : Ψ ⁻¹' Iic n = F n := by
    ext x
    change Ψ x ≤ n ↔ x ∈ F n
    exact ⟨fun hx => hm hx (hs x), fun hx => Nat.find_min' (he x) hx⟩
  rw [h]
  exact hc n

def mo430389_stage (u : ℕ → I → I) (n : ℕ) : Set (I × I) :=
  {p | (p.2 : ℝ) = 0} ∪
    {p | ∀ i ≥ n, ∀ j ≥ n, dist (u i p.1) (u j p.1) ≤ (p.2 : ℝ) / 2}

lemma mo430389_stage_closed (u : ℕ → I → I) (hu : ∀ n, Continuous (u n)) (n : ℕ) :
    IsClosed (mo430389_stage u n) := by
  have ht : Continuous (fun p : I × I => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  unfold mo430389_stage
  apply (isClosed_eq ht continuous_const).union
  have he : {p : I × I | ∀ i ≥ n, ∀ j ≥ n,
      dist (u i p.1) (u j p.1) ≤ (p.2 : ℝ) / 2} =
      ⋂ (i : ℕ) (_ : n ≤ i) (j : ℕ) (_ : n ≤ j),
        {p : I × I | dist (u i p.1) (u j p.1) ≤ (p.2 : ℝ) / 2} := by
    ext p
    simp
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_le (((hu i).comp continuous_fst).dist ((hu j).comp continuous_fst))
    (ht.div_const 2)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_430389.main := by
  intro u f hu hf
  have hm : Monotone (OMA.mo430389_stage u) := by
    intro a b hab p hp
    rcases hp with hz | ht
    · exact Or.inl hz
    · exact Or.inr (fun i hi j hj => ht i (hab.trans hi) j (hab.trans hj))
  have he (p : I × I) : ∃ n, p ∈ OMA.mo430389_stage u n := by
    rcases eq_or_lt_of_le p.2.property.1 with hz | ht
    · exact ⟨0, Or.inl hz.symm⟩
    · obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (hf p.1) ((p.2 : ℝ) / 4) (by linarith)
      refine ⟨n, Or.inr ?_⟩
      intro i hi j hj
      have h := dist_triangle (u i p.1) (f p.1) (u j p.1)
      rw [dist_comm (f p.1) (u j p.1)] at h
      linarith [hn i hi, hn j hj]
  obtain ⟨Ψ, hsc, hstage⟩ := OMA.mo430389_select _ (OMA.mo430389_stage_closed u hu) hm he
  refine ⟨Ψ, hsc, ?_⟩
  intro x ε hp m hm'
  rcases hstage (x, ε) with hz | ht
  · exact (hp.ne' hz).elim
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hf x) ((ε : ℝ) / 2) (by linarith)
    let j := max N m
    have hclose := hN j (le_max_left N m)
    have htail := ht m hm' j (hm'.trans (le_max_right N m))
    change dist (u m x) (u j x) ≤ (ε : ℝ) / 2 at htail
    linarith [dist_triangle (u m x) (u j x) (f x)]
