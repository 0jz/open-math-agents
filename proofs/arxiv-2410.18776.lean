import OMAStatements.S_arxiv_2410_18776
import Mathlib
open Set
open OMA.S_arxiv_2410_18776
private lemma rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hc : Convex ℝ K) {x w : E} (hx : x ∈ K) (hw : w ∈ K) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : 0 < t) : ∃ u ∈ K, r • (w-x) = t • (u-x) := by
  refine ⟨(1-r/t) • x + (r/t) • w, hc hx hw (sub_nonneg.mpr ((div_le_one ht).mpr hrt)) (by positivity) (by ring), ?_⟩
  rw [sub_smul, one_smul, show x - (r/t) • x + (r/t) • w - x = (r/t) • (w-x) by rw [smul_sub]; abel, smul_smul, show t * (r/t) = r by field_simp]

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L _ _ c d y hy z hz
  have H : radial (K ×ˢ L) (y,z) = radial K y ×ˢ radial L z := by
    ext v
    constructor
    · rintro ⟨w, ⟨a,b⟩, r, hr, rfl⟩
      exact ⟨⟨w.1,a,r,hr,rfl⟩, ⟨w.2,b,r,hr,rfl⟩⟩
    · rintro ⟨⟨w,hw,r,hr,hv⟩,⟨u,hu,s,hs,huv⟩⟩
      obtain ⟨a,ha,ea⟩ := rescale c hy hw hr (show r ≤ r+s+1 by linarith) (by positivity)
      obtain ⟨b,hb,eb⟩ := rescale d hz hu hs (show s ≤ r+s+1 by linarith) (by positivity)
      exact ⟨(a,b),⟨ha,hb⟩,r+s+1,by positivity,Prod.ext (hv.trans ea) (huv.trans eb)⟩
  refine ⟨H, ?_, ?_⟩
  · rw [H]; exact closure_prod_eq
  · intro μ
    constructor
    · intro h
      constructor <;> intro a ha
      · simpa [Prod.mk_sub_mk] using h (a,z) ⟨ha,hz⟩
      · simpa [Prod.mk_sub_mk] using h (y,a) ⟨hy,ha⟩
    · rintro ⟨h,k⟩ ⟨a,b⟩ ⟨ha,hb⟩
      have A : μ (a-y,0) ≤ 0 := h a ha
      have B : μ (0,b-z) ≤ 0 := k b hb
      simpa [← map_add, Prod.mk_add_mk] using add_nonpos A B
