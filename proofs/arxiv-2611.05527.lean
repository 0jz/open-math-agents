import OMAStatements.S_arxiv_2611_05527
import Mathlib

private lemma tangent_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} (h : Differentiable ℝ G) (hc : ConvexOn ℝ Set.univ G) (x y : E) :
    fderiv ℝ G x (y-x) ≤ G y - G x := by
  let p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hd : HasDerivAt (⇑p) (y-x) 0 := by
    rw [show (⇑p) = (fun t : ℝ => t • (y-x) + x) by
      funext t; simp [p, AffineMap.lineMap_apply_module']]
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (y-x)).add_const x)
  have hh := (h (p 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hb := (hc.comp_affineMap p).le_slope_of_hasDerivAt (Set.mem_univ (p 0)) (Set.mem_univ (p 1)) zero_lt_one hh
  simpa [slope_def_field, p] using hb

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05527.main := by
  intro d F G L c hF hG hc x y
  have hd := (((hF x).hasFDerivAt.add (hG x).hasFDerivAt).add (L.hasFDerivAt.add_const c)).fderiv
  have hd' : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) => F z + G z + (L z + c)) x =
      fderiv ℝ F x + fderiv ℝ G x + L := hd
  have hb := tangent_bound hG hc x y
  dsimp only [OMA.S_arxiv_2611_05527.divergence]
  rw [hd']
  simp only [add_apply, map_sub] at hb ⊢
  constructor <;> linarith
