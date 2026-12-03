import OMAStatements.S_arxiv_2610_05838
import Mathlib

private def line (v : Bool) (c t : ℝ) : ℝ × ℝ := if v then (t,c) else (c,t)

private lemma line_seg (v : Bool) (c a b : ℝ) :
    segment ℝ (line v c a) (line v c b) = line v c '' Set.uIcc a b := by
  rw [← segment_eq_uIcc]
  ext z
  constructor
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    refine ⟨s • a + t • b, ⟨s,t,hs,ht,hst,rfl⟩, ?_⟩
    cases v <;> simp [line, Prod.smul_mk, smul_eq_mul, ← add_mul, hst]
  · rintro ⟨_,⟨s,t,hs,ht,hst,rfl⟩,rfl⟩
    refine ⟨s,t,hs,ht,hst,?_⟩
    cases v <;> simp [line, Prod.smul_mk, smul_eq_mul, ← add_mul, hst]

private lemma line_open (v : Bool) {a b t : ℝ} (c : ℝ)
    (h : min a b < t ∧ t < max a b) :
    line v c t ∈ openSegment ℝ (line v c a) (line v c b) := by
  have ht : t ∈ openSegment ℝ a b := by
    rcases lt_trichotomy a b with hab|rfl|hba
    · rw [openSegment_eq_Ioo hab]; simpa [min_eq_left hab.le,max_eq_right hab.le] using h
    · simp at h; linarith [h.1,h.2]
    · rw [openSegment_symm, openSegment_eq_Ioo hba]; simpa [min_eq_right hba.le,max_eq_left hba.le] using h
  obtain ⟨s,r,hs,hr,hsr,rfl⟩ := ht
  refine ⟨s,r,hs,hr,hsr,?_⟩
  cases v <;> simp [line, Prod.smul_mk, smul_eq_mul, ← add_mul, hsr]

private def box (a b p : ℝ × ℝ) : Prop :=
  p.1 ∈ Set.uIcc a.1 b.1 ∧ p.2 ∈ Set.uIcc a.2 b.2

private lemma mem_box {a b p : ℝ × ℝ} (h : a.1 = b.1 ∨ a.2 = b.2) :
    p ∈ segment ℝ a b ↔ box a b p := by
  obtain ⟨x,y⟩ := a; obtain ⟨z,w⟩ := b; obtain ⟨u,v⟩ := p
  rcases h with h|h
  · change x = z at h; subst z
    rw [show segment ℝ (x,y) (x,w) = _ from line_seg false x y w]
    simp [line,box]; grind
  · change y = w at h; subst w
    rw [show segment ℝ (x,y) (z,y) = _ from line_seg true y x z]
    simp [line,box]; grind

private lemma meet {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ)
    (h : ∀ i j, min (a i) (b i) ≤ max (a j) (b j)) : ∃ t, ∀ i, t ∈ Set.uIcc (a i) (b i) := by
  classical
  let f := fun i => min (a i) (b i)
  refine ⟨Finset.univ.sup' Finset.univ_nonempty f, fun i => ⟨?_,?_⟩⟩
  · exact Finset.le_sup' f (Finset.mem_univ i)
  · exact Finset.sup'_le Finset.univ_nonempty f fun j _ => h j i

private lemma common {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ × ℝ)
    (ax : ∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2)
    (touch : ∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty) :
    ∃ p, ∀ i, p ∈ segment ℝ (a i) (b i) := by
  have h i j : ∃ p, box (a i) (b i) p ∧ box (a j) (b j) p := by
    by_cases e : i = j
    · subst j; exact ⟨a i, by simp [box], by simp [box]⟩
    · obtain ⟨p,hp,hq⟩ := touch i j e
      exact ⟨p,(mem_box (ax i)).mp hp,(mem_box (ax j)).mp hq⟩
  obtain ⟨x,hx⟩ := meet (fun i => (a i).1) (fun i => (b i).1) (by
    intro i j; obtain ⟨p,hi,hj⟩ := h i j; exact hi.1.1.trans hj.1.2)
  obtain ⟨y,hy⟩ := meet (fun i => (a i).2) (fun i => (b i).2) (by
    intro i j; obtain ⟨p,hi,hj⟩ := h i j; exact hi.2.1.trans hj.2.2)
  exact ⟨(x,y),fun i => (mem_box (ax i)).mpr ⟨hx i,hy i⟩⟩

private lemma middle {p q a b : ℝ × ℝ} (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) (ne : p ≠ q) :
    (2:ℝ)⁻¹ • (p + q) ∈ openSegment ℝ a b := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hp
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hq
  have hsu : 0 < s+u := by
    by_contra! hh
    have : s = 0 := by linarith
    have : u = 0 := by linarith
    have : t = 1 := by linarith
    have : v = 1 := by linarith
    simp_all
  have htv : 0 < t+v := by
    by_contra! hh
    have : t = 0 := by linarith
    have : v = 0 := by linarith
    have : s = 1 := by linarith
    have : u = 1 := by linarith
    simp_all
  refine ⟨(s+u)/2,(t+v)/2,by positivity,by positivity,by linarith,?_⟩
  module

private lemma uniquePt {ι : Type*} {a b : ι → ℝ × ℝ} {i j : ι} {p q : ℝ × ℝ}
    (dj : Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j)))
    (hp : ∀ k, p ∈ segment ℝ (a k) (b k)) (hq : ∀ k, q ∈ segment ℝ (a k) (b k)) : q = p := by
  by_contra hn
  exact Set.disjoint_left.mp dj (middle (hq i) (hp i) hn) (middle (hq j) (hp j) hn)

private def coord (v : Bool) (p : ℝ × ℝ) := if v then p.1 else p.2
private def loc (v : Bool) (p : ℝ × ℝ) := line v (coord (!v) p)
private def uses (s : Bool) (l r t : ℝ) : Prop := if s then t < max l r else min l r < t

private lemma reprSeg {p a b : ℝ × ℝ} (ax : a.1 = b.1 ∨ a.2 = b.2) (hp : p ∈ segment ℝ a b) :
    ∃ v : Bool, a = loc v p (coord v a) ∧ b = loc v p (coord v b) ∧ coord v p ∈ Set.uIcc (coord v a) (coord v b) := by
  obtain ⟨hx,hy⟩ := (mem_box ax).mp hp
  rcases ax with h|h
  · rw [h] at hx; simp at hx
    exact ⟨false, Prod.ext (h.trans hx.symm) rfl, Prod.ext hx.symm rfl,hy⟩
  · rw [h] at hy; simp at hy
    exact ⟨true, Prod.ext rfl (h.trans hy.symm), Prod.ext rfl hy.symm,hx⟩

private lemma conflict {p : ℝ × ℝ} {v s : Bool} {l r L R : ℝ}
    (h : coord v p ∈ Set.uIcc l r) (H : coord v p ∈ Set.uIcc L R)
    (u : uses s l r (coord v p)) (U : uses s L R (coord v p)) :
    ¬Disjoint (openSegment ℝ (loc v p l) (loc v p r)) (openSegment ℝ (loc v p L) (loc v p R)) := by
  intro dj
  have lo := h.1; have hi := h.2; have Lo := H.1; have Hi := H.2
  cases s
  · change min l r < coord v p at u; change min L R < coord v p at U
    obtain ⟨t,ht,ht'⟩ := exists_between (max_lt u U)
    exact Set.disjoint_left.mp dj (line_open v _ ⟨(le_max_left _ _).trans_lt ht,ht'.trans_le hi⟩) (line_open v _ ⟨(le_max_right _ _).trans_lt ht,ht'.trans_le Hi⟩)
  · change coord v p < max l r at u; change coord v p < max L R at U
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min u U)
    exact Set.disjoint_left.mp dj (line_open v _ ⟨lo.trans_lt ht,ht'.trans_le (min_le_left _ _)⟩) (line_open v _ ⟨Lo.trans_lt ht,ht'.trans_le (min_le_right _ _)⟩)

private lemma four {a b : Fin 4 → ℝ × ℝ} {p : ℝ × ℝ} (nd : ∀ i, a i ≠ b i)
    (ax : ∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2)
    (dj : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j)))
    (hp : ∀ i, p ∈ segment ℝ (a i) (b i)) : ∀ i, p = a i ∨ p = b i := by
  classical
  choose v ha hb h using fun i => reprSeg (ax i) (hp i)
  let l i := coord (v i) (a i)
  let r i := coord (v i) (b i)
  let t i := coord (v i) p
  have diff i : l i ≠ r i := by
    intro he; exact nd i ((ha i).trans ((congrArg (loc (v i) p) he).trans (hb i).symm))
  have avail i : ∃ s, uses s (l i) (r i) (t i) := by
    by_cases hh : t i < max (l i) (r i)
    · exact ⟨true,hh⟩
    · refine ⟨false,?_⟩; change min (l i) (r i) < t i
      have hh' := diff i
      grind
  choose s hs using avail
  let f (i : Fin 4) : Bool × Bool := (v i,s i)
  have collision i j z (hv : v i = v j) (ui : uses z (l i) (r i) (t i)) (uj : uses z (l j) (r j) (t j)) : i = j := by
    by_contra ne
    have dis := dj i j ne
    have dis' : Disjoint (openSegment ℝ (loc (v i) p (l i)) (loc (v i) p (r i))) (openSegment ℝ (loc (v j) p (l j)) (loc (v j) p (r j))) := by simpa only [← ha i, ← hb i, ← ha j, ← hb j, l,r] using dis
    have hi : t i ∈ Set.uIcc (l i) (r i) := h i
    have hj : t j ∈ Set.uIcc (l j) (r j) := h j
    change uses z (l i) (r i) (coord (v i) p) at ui
    change coord (v i) p ∈ _ at hi
    rw [hv] at ui hi dis'
    exact conflict hi hj ui uj dis'
  have inj : Function.Injective f := by
    intro i j e
    have ev := congrArg Prod.fst e
    have es : s i = s j := congrArg Prod.snd e
    exact collision i j (s i) ev (hs i) (es ▸ hs j)
  have sur : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by decide⟩ |>.2
  intro i
  have ep : t i = l i ∨ t i = r i := by
    by_contra! hn
    obtain ⟨j,hj⟩ := sur (v i,!(s i))
    have hv : v j = v i := congrArg Prod.fst hj
    have es : s j = !(s i) := congrArg Prod.snd hj
    have hh : t i ∈ Set.uIcc (l i) (r i) := h i
    have ui : uses (s j) (l i) (r i) (t i) := by
      rw [Set.mem_uIcc] at hh
      cases s j <;> simp [uses] <;> grind
    have he := collision j i (s j) hv (hs j) ui
    subst j
    cases hsi : s i <;> simp [hsi] at es
  have restore : loc (v i) p (t i) = p := by cases e : v i <;> simp [t,e,loc,line,coord]
  rcases ep with e|e
  · exact Or.inl (restore.symm.trans ((congrArg (loc (v i) p) e).trans (ha i).symm))
  · exact Or.inr (restore.symm.trans ((congrArg (loc (v i) p) e).trans (hb i).symm))

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_05838.main := by
  constructor <;> intro a b nd ax touch dj <;> obtain ⟨p,hp⟩ := common a b ax touch
  · exact ⟨p,hp, fun q hq => uniquePt (dj 0 1 (by decide)) hp hq⟩
  · exact ⟨p,fun i => ⟨hp i,four nd ax dj hp i⟩,fun q hq => uniquePt (dj 0 1 (by decide)) hp hq⟩
