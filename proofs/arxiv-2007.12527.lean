import OMAStatements.S_arxiv_2007_12527

namespace OMA.S_arxiv_2007_12527

variable {E : Type*}

abbrev Vec (E : Type*) := E → SignType
def Fits (X Y : Vec E) : Prop := ∀ f, X f ≠ 0 → X f = Y f
def Away (X Y : Vec E) (f : E) : Prop := f ∉ separator X Y
def Elim (L : Set (Vec E)) (X Y : Vec E) (f : E) : Prop :=
  ∃ Z ∈ L, Z f = 0 ∧ ∀ g, Away X Y g → Z g = signCompose X Y g

lemma at_away {X Y : Vec E} {f : E} : Away X Y f ↔
    X f = 0 ∨ Y f = 0 ∨ X f = Y f := by
  unfold Away separator
  change (¬ (X f ≠ 0 ∧ X f = -Y f)) ↔ _
  cases X f <;> cases Y f <;> decide

lemma away_sym {X Y : Vec E} {f : E} : Away X Y f ↔ Away Y X f := by
  simp only [at_away, eq_comm (a := X f) (b := Y f)]
  tauto

lemma compose_sym {X Y : Vec E} {f : E} (h : Away X Y f) :
    signCompose X Y f = signCompose Y X f := by
  rcases at_away.mp h with h | h | h <;> simp [signCompose, h] <;> aesop

lemma fits_comp (X Y : Vec E) : Fits X (signCompose X Y) := by
  intro f hf
  simp [signCompose, hf]

lemma fits_tr {X Y Z : Vec E} (h : Fits X Y) (k : Fits Y Z) : Fits X Z :=
  fun f hf => (h f hf).trans (k f (fun h0 => hf ((h f hf).trans h0)))

lemma low_away {X Y U V : Vec E} {f : E} (hu : Fits U X) (hv : Fits V Y)
    (h : Away X Y f) : Away U V f := by
  by_cases h0 : U f = 0
  · exact at_away.mpr (Or.inl h0)
  by_cases h1 : V f = 0
  · exact at_away.mpr (Or.inr (Or.inl h1))
  apply at_away.mpr
  rw [hu f h0, hv f h1]
  exact at_away.mp h

lemma lower_comp {X Y U V : Vec E} {f : E} (hu : Fits U X) (hv : Fits V Y)
    (h : Away X Y f) (hn : signCompose U V f ≠ 0) :
    signCompose U V f = signCompose X Y f := by
  by_cases h0 : U f = 0
  · have hV : V f ≠ 0 := by simpa [signCompose, h0] using hn
    have hY : Y f ≠ 0 := fun hz => hV ((hv f hV).trans hz)
    rw [compose_sym h]
    simpa [signCompose, h0, hY] using hv f hV
  · have hX : X f ≠ 0 := fun hz => h0 ((hu f h0).trans hz)
    simpa [signCompose, h0, hX] using hu f h0

lemma fits_refl (X : Vec E) : Fits X X := fun _ _ => rfl

lemma fits_output {X Y W Z : Vec E} {f : E}
    (hz : Z f = signCompose X Y f) (hw : W f ≠ 0 → W f = signCompose X Y f) :
    signCompose W Z f = signCompose X Y f := by
  by_cases h : W f = 0
  · simpa only [signCompose, if_pos h] using hz
  · simpa only [signCompose, if_neg h] using hw h

lemma comp_mem {L : Set (Vec E)} (hL : IsCOM L) {X Y : Vec E}
    (hx : X ∈ L) (hy : Y ∈ L) : signCompose X Y ∈ L := by
  have hm := hL.2.1 X hx (signCompose X (-Y)) (hL.2.1 X hx Y hy)
  convert hm using 1
  funext f
  by_cases hz : X f = 0 <;> simp [signCompose, hz]

lemma elim_get {L : Set (Vec E)} (hL : IsCOM L) {X Y : Vec E} (hx : X ∈ L)
    (hy : Y ∈ L) {f : E} (hf : ¬ Away X Y f) : Elim L X Y f := by
  have hh : f ∈ separator X Y := Classical.not_not.mp hf
  exact hL.2.2 X hx Y hy f hh

lemma sep_neg_pos {X Y : Vec E} {f : E} (hf : ¬ Away X Y f) :
    (X f = SignType.pos ∧ Y f = SignType.neg) ∨
      (X f = SignType.neg ∧ Y f = SignType.pos) := by
  rw [at_away] at hf
  cases hX : X f <;> cases hY : Y f <;> simp_all

lemma elim_sym {L : Set (Vec E)} {X Y : Vec E} {f : E} (h : Elim L X Y f) :
    Elim L Y X f := by
  obtain ⟨Z, hz, hz0, hh⟩ := h
  exact ⟨Z, hz, hz0, fun g hg => (hh g (away_sym.mpr hg)).trans (compose_sym hg).symm⟩

def Wall (L : Set (Vec E)) (e : E) (X : Vec E) : Prop :=
  ∃ W ∈ L, W e = 0 ∧ Fits W X

def Plus (L : Set (Vec E)) (e : E) (X : Vec E) : Prop := X e = SignType.pos ∨ Wall L e X

lemma wall_up {L : Set (Vec E)} {e : E} {X Y : Vec E} (hx : Wall L e X) (h : Fits X Y) :
    Wall L e Y := by
  obtain ⟨W, hw, hw0, hwX⟩ := hx
  exact ⟨W, hw, hw0, fits_tr hwX h⟩

lemma plus_up {L : Set (Vec E)} {e : E} {X Y : Vec E} (hx : Plus L e X) (h : Fits X Y) :
    Plus L e Y := by
  rcases hx with hx | hx
  · exact Or.inl ((h e (by simp [hx])).symm.trans hx)
  · exact Or.inr (wall_up hx h)

lemma lower_at {X Y W : Vec E} {g : E} (h : Fits W X) (_hg : Away X Y g)
    (hn : W g ≠ 0) : W g = signCompose X Y g := by
  have hx : X g ≠ 0 := fun hx => hn ((h g hn).trans hx)
  simpa [signCompose, hx] using h g hn

lemma wall_filler {L : Set (Vec E)} (hL : IsCOM L) (e : E) {X Y : Vec E}
    (hx : Wall L e X) (hy : Wall L e Y) {f : E} (hf : ¬ Away X Y f) :
    ∃ W ∈ L, W e = 0 ∧ W f = 0 ∧
      ∀ g, Away X Y g → W g ≠ 0 → W g = signCompose X Y g := by
  classical
  obtain ⟨U, hu, hue, huX⟩ := hx
  obtain ⟨V, hv, hve, hvY⟩ := hy
  by_cases hU : U f = 0
  · exact ⟨U, hu, hue, hU, fun _ hg => lower_at huX hg⟩
  by_cases hV : V f = 0
  · exact ⟨V, hv, hve, hV, fun _ hg hn =>
      (lower_at hvY (away_sym.mp hg) hn).trans (compose_sym hg).symm⟩
  have hUV : ¬ Away U V f := by
    intro ha
    apply hf
    rcases at_away.mp ha with hz | hz | he
    · exact (hU hz).elim
    · exact (hV hz).elim
    · exact at_away.mpr (Or.inr (Or.inr ((huX _ hU).symm.trans (he.trans (hvY _ hV)))))
  obtain ⟨W, hw, hwf, hW⟩ := elim_get hL hu hv hUV
  refine ⟨W, hw, ?_, hwf, fun g hg hn => ?_⟩
  · rw [hW e (at_away.mpr (Or.inl hue))]
    simp [signCompose, hue, hve]
  · rw [hW g (low_away huX hvY hg)] at hn ⊢
    exact lower_comp huX hvY hg hn

lemma wall_elim {L : Set (Vec E)} (hL : IsCOM L) (e : E) {X Y : Vec E}
    (hX : X ∈ L) (hY : Y ∈ L) (hx : Wall L e X) (hy : Wall L e Y)
    {f : E} (hf : ¬ Away X Y f) : Elim {Z ∈ L | Wall L e Z} X Y f := by
  obtain ⟨Z, hZ, hz0, hz⟩ := elim_get hL hX hY hf
  obtain ⟨W, hW, hWe, hWf, hw⟩ := wall_filler hL e hx hy hf
  exact ⟨signCompose W Z, ⟨comp_mem hL hW hZ, ⟨W, hW, hWe, fits_comp _ _⟩⟩,
    by simp [signCompose, hWf, hz0], fun g hg => fits_output (hz g hg) (hw g hg)⟩

lemma mixed_elim {L : Set (Vec E)} (hL : IsCOM L) (e : E) {X Y : Vec E}
    (hX : X ∈ L) (hY : Y ∈ L) (hx : X e = SignType.pos) (hy : Wall L e Y)
    {f : E} (hf : ¬ Away X Y f) : Elim {Z ∈ L | Plus L e Z} X Y f := by
  classical
  obtain ⟨V, hV, hVe, hvY⟩ := hy
  by_cases hvf : V f = 0
  · let U := signCompose V X
    have hU : U ∈ L := comp_mem hL hV hX
    have hfu : ¬ Away U Y f := by simpa [at_away, U, signCompose, hvf] using hf
    obtain ⟨Z, hZ, hz0, hz⟩ := wall_elim hL e hU hY ⟨V, hV, hVe, fits_comp _ _⟩
      ⟨V, hV, hVe, hvY⟩ hfu
    refine ⟨Z, ⟨hZ.1, Or.inr hZ.2⟩, hz0, fun g hg => ?_⟩
    have heq : signCompose U Y g = signCompose X Y g := by
      by_cases hv0 : V g = 0
      · simp [U, signCompose, hv0]
      · have hu : U g = V g := by simp [U, signCompose, hv0]
        rw [compose_sym hg]
        have hy0 : Y g ≠ 0 := fun h => hv0 ((hvY g hv0).trans h)
        simp [signCompose, hu, hy0, hvY g hv0]
    apply (hz g ?_).trans heq
    by_cases hv0 : V g = 0
    · simpa [at_away, U, signCompose, hv0] using hg
    · apply at_away.mpr
      exact Or.inr (Or.inr ((by simp [U, signCompose, hv0] : U g = V g).trans (hvY g hv0)))
  · have hfv : ¬ Away X V f := by
      simpa [at_away, hvY f hvf] using hf
    obtain ⟨W, hW, hWf, hw⟩ := elim_get hL hX hV hfv
    obtain ⟨Z, hZ, hZf, hz⟩ := elim_get hL hX hY hf
    refine ⟨signCompose W Z, ⟨comp_mem hL hW hZ, Or.inl ?_⟩,
      by simp [signCompose, hWf, hZf], fun g hg => ?_⟩
    · have he := hw e (at_away.mpr (Or.inr (Or.inl hVe)))
      simp [signCompose, hx] at he
      simp [signCompose, he]
    · have hav := low_away (fits_refl X) hvY hg
      apply fits_output (hz g hg)
      rw [hw g hav]
      exact lower_comp (fits_refl X) hvY hg

lemma plus_elim {L : Set (Vec E)} (hL : IsCOM L) (e : E) {X Y : Vec E}
    (hX : X ∈ L) (hY : Y ∈ L) (hx : Plus L e X) (hy : Plus L e Y)
    {f : E} (hf : ¬ Away X Y f) : Elim {Z ∈ L | Plus L e Z} X Y f := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨Z, hZ, hZf, hz⟩ := elim_get hL hX hY hf
    have hZe : Z e = SignType.pos := by
      simpa [signCompose, hx] using hz e (at_away.mpr (Or.inr (Or.inr (hx.trans hy.symm))))
    exact ⟨Z, ⟨hZ, Or.inl hZe⟩, hZf, hz⟩
  · exact mixed_elim hL e hX hY hx hy hf
  · exact elim_sym (mixed_elim hL e hY hX hy hx (fun h => hf (away_sym.mp h)))
  · obtain ⟨Z, hZ, hZf, hz⟩ := wall_elim hL e hX hY hx hy hf
    exact ⟨Z, ⟨hZ.1, Or.inr hZ.2⟩, hZf, hz⟩

open SignType Finset

def Eligible (L : Set (Vec E)) (e : E) (s : SignType) (X : Vec E) : Prop :=
  X ∈ L ∧ match s with
  | neg => X e = neg
  | zero => X e = neg ∧ Wall L e X
  | pos => Plus L e X

def Pert (L : Set (Vec E)) (e : E) : Set (Vec E) :=
  {Y | ∃ X, Eligible L e (Y e) X ∧ ∀ g ≠ e, Y g = X g}

lemma eligible_zero_any {L : Set (Vec E)} {e : E} {s : SignType} {X : Vec E}
    (hx : Eligible L e 0 X) : Eligible L e s X := by
  change X ∈ L ∧ X e = neg ∧ Wall L e X at hx
  cases s
  · exact hx
  · exact ⟨hx.1, hx.2.1⟩
  · exact ⟨hx.1, Or.inr hx.2.2⟩

lemma eligible_self {L : Set (Vec E)} {e : E} {X : Vec E} (hx : X ∈ L) :
    Eligible L e (if X e = 0 then pos else X e) X := by
  cases he : X e with
  | zero => exact ⟨hx, Or.inr ⟨X, hx, he, fun _ _ => rfl⟩⟩
  | neg => simpa [Eligible, he] using hx
  | pos => simpa [Eligible, he, Plus] using hx

lemma eligible_up {L : Set (Vec E)} {e : E} {s : SignType} {X Y : Vec E}
    (hx : Eligible L e s X) (hY : Y ∈ L) (h : Fits X Y) : Eligible L e s Y := by
  refine ⟨hY, ?_⟩
  cases s
  · exact ⟨(h e (by simp [hx.2.1])).symm.trans hx.2.1, wall_up hx.2.2 h⟩
  · exact (h e (by simp [hx.2])).symm.trans hx.2
  · exact plus_up hx.2 h

lemma eligible_elim {L : Set (Vec E)} (hL : IsCOM L) {e : E} {s : SignType} {X Y : Vec E}
    (hx : Eligible L e s X) (hy : Eligible L e s Y) {f : E} (hf : ¬ Away X Y f) :
    Elim {Z | Eligible L e s Z} X Y f := by
  cases s
  · have hx' : X e = neg ∧ Wall L e X := hx.2
    have hy' : Y e = neg ∧ Wall L e Y := hy.2
    obtain ⟨Z, hZ, hzf, hz⟩ := wall_elim hL e hx.1 hy.1 hx'.2 hy'.2 hf
    have he := hz e (at_away.mpr (Or.inr (Or.inr (hx'.1.trans hy'.1.symm))))
    exact ⟨Z, ⟨hZ.1, by simpa [signCompose, hx'.1] using he, hZ.2⟩, hzf, hz⟩
  · have hx' : X e = neg := hx.2
    have hy' : Y e = neg := hy.2
    obtain ⟨Z, hZ, hzf, hz⟩ := elim_get hL hx.1 hy.1 hf
    have he := hz e (at_away.mpr (Or.inr (Or.inr (hx'.trans hy'.symm))))
    exact ⟨Z, ⟨hZ, by simpa [signCompose, hx'] using he⟩, hzf, hz⟩
  · exact plus_elim hL e hx.1 hy.1 hx.2 hy.2 hf

lemma eligible_cross {L : Set (Vec E)} (hL : IsCOM L) {e : E} {X Y : Vec E}
    (hx : Eligible L e pos X) (hy : Eligible L e neg Y) :
    ∃ Z, Eligible L e 0 Z ∧ ∀ g, Away X Y g → Z g = signCompose X Y g := by
  have hy' : Y e = neg := hy.2
  have hx' : Plus L e X := hx.2
  rcases hx' with hpos | ⟨W, hW, hWe, hWX⟩
  · have hne : ¬ Away X Y e := by simp [at_away, hpos, hy']
    obtain ⟨W, hW, hWe, hw⟩ := elim_get hL hx.1 hy.1 hne
    let Z := signCompose W Y
    have hZe : Z e = neg := by simp [Z, signCompose, hWe, hy']
    refine ⟨Z, ⟨comp_mem hL hW hy.1, hZe, ⟨W, hW, hWe, fits_comp _ _⟩⟩, fun g hg => ?_⟩
    have hh := hw g hg
    by_cases h0 : W g = 0
    · simp [Z, signCompose, h0]
      rw [h0] at hh
      by_cases h1 : X g = 0
      · simp [h1]
      · simp [signCompose, h1] at hh
        exact (h1 hh.symm).elim
    · simpa [Z, signCompose, h0] using hh
  · let V := signCompose Y X
    let Z := signCompose W V
    have hZe : Z e = neg := by simp [Z, V, signCompose, hWe, hy']
    refine ⟨Z, ⟨comp_mem hL hW (comp_mem hL hy.1 hx.1), hZe,
      ⟨W, hW, hWe, fits_comp _ _⟩⟩, fun g hg => ?_⟩
    exact fits_output (compose_sym hg).symm (lower_at hWX hg)

lemma eligible_join {L : Set (Vec E)} {e : E} {X Y U V : Vec E}
    (hx : Eligible L e (X e) U) (hy : Eligible L e (Y e) V) (he : Away X Y e) :
    Eligible L e (signCompose X Y e) U ∧ Eligible L e (signCompose X Y e) V := by
  rcases at_away.mp he with h | h | h
  · have hx0 : Eligible L e 0 U := h ▸ hx
    rw [show signCompose X Y e = Y e by simp [signCompose, h]]
    exact ⟨eligible_zero_any hx0, hy⟩
  · have hy0 : Eligible L e 0 V := h ▸ hy
    rw [compose_sym he, show signCompose Y X e = X e by simp [signCompose, h]]
    exact ⟨hx, eligible_zero_any hy0⟩
  · by_cases h0 : X e = 0
    · have h1 : Y e = 0 := h.symm.trans h0
      simp only [signCompose, if_pos h0, h1]
      exact ⟨h0 ▸ hx, h1 ▸ hy⟩
    · simp only [signCompose, if_neg h0]
      exact ⟨hx, h.symm ▸ hy⟩

variable [DecidableEq E]

lemma pert_mem {L : Set (Vec E)} {e : E} {s : SignType} {X : Vec E}
    (hx : Eligible L e s X) : Function.update X e s ∈ Pert L e :=
  ⟨X, by simpa using hx, fun g hg => Function.update_of_ne hg _ _⟩

lemma pert_lift {L : Set (Vec E)} {e : E} {X : Vec E} (hx : X ∈ L) :
    ∃ Y ∈ Pert L e, (∀ g ≠ e, Y g = X g) ∧ (∀ g, X g ≠ 0 → Y g = X g) := by
  let s := if X e = 0 then pos else X e
  refine ⟨Function.update X e s, pert_mem (eligible_self hx),
    fun g hg => Function.update_of_ne hg _ _, ?_⟩
  intro g hg
  by_cases he : g = e
  · subst g; simp [s, hg]
  · simp [Function.update_of_ne he]

lemma pert_com {L : Set (Vec E)} (hL : IsCOM L) (e : E) : IsCOM (Pert L e) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX⟩ := hL.1
    obtain ⟨Y, hY, _, _⟩ := pert_lift (e := e) hX
    exact ⟨Y, hY⟩
  · intro X hX Y hY
    obtain ⟨U, hU, hu⟩ := hX
    obtain ⟨V, hV, hv⟩ := hY
    refine ⟨signCompose U (-V), eligible_up ?_ (hL.2.1 U hU.1 V hV.1) (fits_comp _ _), ?_⟩
    · by_cases h0 : X e = 0
      · exact eligible_zero_any (h0 ▸ hU)
      · simpa only [signCompose, if_neg h0] using hU
    · intro g hg
      simp [signCompose, hu g hg, hv g hg]
  · intro X hX Y hY f hf
    obtain ⟨U, hU, hu⟩ := hX
    obtain ⟨V, hV, hv⟩ := hY
    have apart (g : E) (hg : g ≠ e) : Away X Y g ↔ Away U V g := by
      simp [at_away, hu g hg, hv g hg]
    have hc (g : E) (hg : g ≠ e) : signCompose X Y g = signCompose U V g := by
      simp [signCompose, hu g hg, hv g hg]
    by_cases hfe : f = e
    · subst f
      have hs : ¬ Away X Y e := fun h => h hf
      rcases sep_neg_pos hs with ⟨hp, hn⟩ | ⟨hn, hp⟩
      · obtain ⟨Z, hZ, hz⟩ := eligible_cross hL (hp ▸ hU) (hn ▸ hV)
        refine ⟨Function.update Z e 0, pert_mem hZ, by simp, fun g hg => ?_⟩
        have hge : g ≠ e := fun he => hs (he ▸ hg)
        rw [Function.update_of_ne hge, hc g hge]
        exact hz g ((apart g hge).mp hg)
      · obtain ⟨Z, hZ, hz⟩ := eligible_cross hL (hp ▸ hV) (hn ▸ hU)
        refine ⟨Function.update Z e 0, pert_mem hZ, by simp, fun g hg => ?_⟩
        have hge : g ≠ e := fun he => hs (he ▸ hg)
        rw [Function.update_of_ne hge, hc g hge]
        exact (hz g (away_sym.mp ((apart g hge).mp hg))).trans
          (compose_sym (away_sym.mp ((apart g hge).mp hg)))
    · have hs : ¬ Away U V f := fun h => (apart f hfe).mpr h hf
      by_cases he : Away X Y e
      · obtain ⟨hUr, hVr⟩ := eligible_join hU hV he
        obtain ⟨Z, hZ, hzf, hz⟩ := eligible_elim hL hUr hVr hs
        refine ⟨Function.update Z e (signCompose X Y e), pert_mem hZ, by simpa [hfe] using hzf,
          fun g hg => ?_⟩
        by_cases hge : g = e
        · subst g; simp
        · rw [Function.update_of_ne hge, hc g hge]
          exact hz g ((apart g hge).mp hg)
      · obtain ⟨Z, hZ, hzf, hz⟩ := elim_get hL hU.1 hV.1 hs
        obtain ⟨T, hT, ht, _⟩ := pert_lift (e := e) hZ
        refine ⟨T, hT, (ht f hfe).trans hzf, fun g hg => ?_⟩
        have hge : g ≠ e := fun eq => he (eq ▸ hg)
        rw [ht g hge, hc g hge]
        exact hz g ((apart g hge).mp hg)

def pattern (B : Finset E) (g : E) : SignType := if g ∈ B then pos else neg

lemma pattern_ne_zero (B : Finset E) (g : E) : pattern B g ≠ 0 := by
  unfold pattern
  split <;> simp

lemma pattern_neg [Fintype E] (B : Finset E) (g : E) : -(pattern (univ \ B) g) = pattern B g := by
  by_cases h : g ∈ B <;> simp [pattern, h]

def Realizes (L : Set (Vec E)) (S : Finset E) : Prop :=
  ∀ B : Finset E, ∃ X ∈ L, ∀ g ∈ S, X g = pattern B g

def Slice (L : Set (Vec E)) (e : E) (s : SignType) : Set (Vec E) :=
  {X ∈ L | X e = s}

lemma slice_com {L : Set (Vec E)} (hL : IsCOM L) (e : E) (s : SignType)
    (h : (Slice L e s).Nonempty) : IsCOM (Slice L e s) := by
  refine ⟨h, ?_, ?_⟩
  · intro X hX Y hY
    have hx : X e = s := hX.2
    have hy : Y e = s := hY.2
    refine ⟨hL.2.1 X hX.1 Y hY.1, ?_⟩
    by_cases h0 : s = 0 <;> simp [signCompose, hx, hy, h0]
  · intro X hX Y hY f hf
    have hx : X e = s := hX.2
    have hy : Y e = s := hY.2
    obtain ⟨Z, hZ, hzf, hz⟩ := elim_get hL hX.1 hY.1 (fun hh => hh hf)
    have hZe := hz e (at_away.mpr (Or.inr (Or.inr (hx.trans hy.symm))))
    exact ⟨Z, ⟨hZ, by simp [signCompose, hx, hy] at hZe; exact hZe⟩, hzf, hz⟩

lemma realizes_slice {L : Set (Vec E)} {T : Finset E} {e : E} (he : e ∉ T)
    (h : Realizes L (insert e T)) {s : SignType} (hs : s ≠ 0) : Realizes (Slice L e s) T := by
  intro B
  let B' := if s = pos then insert e B else B.erase e
  obtain ⟨X, hX, hXs⟩ := h B'
  refine ⟨X, ⟨hX, ?_⟩, ?_⟩
  · have hh := hXs e (mem_insert_self _ _)
    change X e = s
    cases s
    · exact (hs rfl).elim
    · simpa [B', pattern] using hh
    · simpa [B', pattern] using hh
  · intro g hg
    have hge : g ≠ e := fun hge => he (hge ▸ hg)
    have hh := hXs g (mem_insert_of_mem hg)
    by_cases hsp : s = pos
    · simp only [B', if_pos hsp] at hh
      simpa [pattern, hge, Ne.symm hge] using hh
    · simp only [B', if_neg hsp] at hh
      simpa [pattern, hge, Ne.symm hge] using hh

lemma realizes_nonempty {L : Set (Vec E)} {S : Finset E} (h : Realizes L S) : L.Nonempty := by
  obtain ⟨X, hX, _⟩ := h ∅
  exact ⟨X, hX⟩

lemma realizes_zero {L : Set (Vec E)} (hL : IsCOM L) {S : Finset E} (h : Realizes L S) :
    ∃ X ∈ L, ∀ g ∈ S, X g = 0 := by
  induction S using Finset.induction_on generalizing L with
  | empty =>
    obtain ⟨X, hX⟩ := hL.1
    exact ⟨X, hX, by simp⟩
  | @insert e T he ih =>
    have hp := realizes_slice he h (s := pos) (by decide)
    have hn := realizes_slice he h (s := neg) (by decide)
    obtain ⟨X, hX, hXp⟩ := ih (slice_com hL e pos (realizes_nonempty hp)) hp
    obtain ⟨Y, hY, hYn⟩ := ih (slice_com hL e neg (realizes_nonempty hn)) hn
    have hxe : X e = pos := hX.2
    have hye : Y e = neg := hY.2
    have hf : ¬ Away X Y e := by simp [at_away, hxe, hye]
    obtain ⟨Z, hZ, hZe, hz⟩ := elim_get hL hX.1 hY.1 hf
    refine ⟨Z, hZ, fun g hg => ?_⟩
    rcases mem_insert.mp hg with rfl | hg
    · exact hZe
    · simpa [signCompose, hXp g hg, hYn g hg] using hz g (at_away.mpr (Or.inl (hXp g hg)))

lemma eligible_com {L : Set (Vec E)} (hL : IsCOM L) (e : E) (s : SignType)
    (he : {X | Eligible L e s X}.Nonempty) : IsCOM {X | Eligible L e s X} := by
  refine ⟨he, ?_, ?_⟩
  · intro X hX Y hY
    exact eligible_up hX (hL.2.1 X hX.1 Y hY.1) (fits_comp _ _)
  · intro X hX Y hY f hf
    exact eligible_elim hL hX hY (fun h => h hf)

lemma realizes_pert_back [Fintype E] {L : Set (Vec E)} (hL : IsCOM L) {e : E} {S : Finset E}
    (h : Realizes (Pert L e) S) : Realizes L S := by
  classical
  by_cases he : e ∈ S
  · rw [← Finset.insert_erase he] at h ⊢
    let T := S.erase e
    change Realizes (Pert L e) (insert e T) at h
    change Realizes L (insert e T)
    have heT : e ∉ T := notMem_erase _ _
    let D : Set (Vec E) := {X | Eligible L e 0 X}
    have hD : Realizes D T := by
      intro B
      obtain ⟨X, hX, hx⟩ := realizes_slice heT h (s := pos) (by decide) B
      obtain ⟨Y, hY, hy⟩ := realizes_slice heT h (s := neg) (by decide) B
      have hxpos : X e = pos := hX.2
      have hyneg : Y e = neg := hY.2
      have hf : ¬ Away X Y e := by simp [at_away, hxpos, hyneg]
      obtain ⟨Z, hZ, hZe, hz⟩ := elim_get (pert_com hL e) hX.1 hY.1 hf
      obtain ⟨V, hV, hv⟩ := hZ
      refine ⟨V, ?_, fun g hg => ?_⟩
      · change Eligible L e 0 V
        simpa only [hZe] using hV
      have hge : g ≠ e := fun hh => heT (hh ▸ hg)
      rw [← hv g hge, hz g (at_away.mpr (Or.inr (Or.inr ((hx g hg).trans (hy g hg).symm))))]
      simp [signCompose, hx g hg, hy g hg]
    obtain ⟨U, hU, hu⟩ := realizes_zero (eligible_com hL e 0 (realizes_nonempty hD)) hD
    obtain ⟨W, hW, hw0, hwU⟩ := hU.2.2
    have hwT (g : E) (hg : g ∈ T) : W g = 0 := by
      by_contra hh
      exact hh ((hwU g hh).trans (hu g hg))
    intro B
    by_cases hB : e ∈ B
    · obtain ⟨Y, hY, hy⟩ := hD ((univ : Finset E) \ B)
      have hyneg : Y e = neg := hY.2.1
      refine ⟨signCompose W (-Y), hL.2.1 W hW Y hY.1, fun g hg => ?_⟩
      rcases mem_insert.mp hg with rfl | hg
      · simp [signCompose, hw0, hyneg, pattern, hB]
      · simpa [signCompose, hwT g hg, hy g hg] using pattern_neg B g
    · obtain ⟨Y, hY, hy⟩ := hD B
      have hyneg : Y e = neg := hY.2.1
      refine ⟨signCompose W Y, comp_mem hL hW hY.1, fun g hg => ?_⟩
      rcases mem_insert.mp hg with rfl | hg
      · simp [signCompose, hw0, hyneg, pattern, hB]
      · simp [signCompose, hwT g hg, hy g hg]
  · intro B
    obtain ⟨Y, hY, hy⟩ := h B
    obtain ⟨X, hX, hx⟩ := hY
    exact ⟨X, hX.1, fun g hg => (hx g (fun eq => he (eq ▸ hg))).symm.trans (hy g hg)⟩

lemma realizes_pert {L : Set (Vec E)} {e : E} {S : Finset E} (h : Realizes L S) :
    Realizes (Pert L e) S := by
  intro B
  obtain ⟨X, hX, hx⟩ := h B
  obtain ⟨Y, hY, _, hy⟩ := pert_lift (e := e) hX
  exact ⟨Y, hY, fun g hg => (hy g (hx g hg ▸ pattern_ne_zero B g)).trans (hx g hg)⟩

def FreeAt (L : Set (Vec E)) (e : E) : Prop :=
  ∀ X ∈ L, X e = 0 → ∀ s : SignType, Function.update X e s ∈ L

lemma pert_free_self (L : Set (Vec E)) (e : E) : FreeAt (Pert L e) e := by
  intro X hX hx s
  obtain ⟨U, hU, hu⟩ := hX
  have hU0 : Eligible L e 0 U := hx ▸ hU
  exact ⟨U, by simpa using (eligible_zero_any (s := s) hU0), fun g hg => by
    rw [Function.update_of_ne hg]; exact hu g hg⟩

lemma pert_free_prev {L : Set (Vec E)} {e f : E} (hef : e ≠ f) (hfree : FreeAt L f) :
    FreeAt (Pert L e) f := by
  intro X hX hxf s
  obtain ⟨U, hU, hu⟩ := hX
  have hUf : U f = 0 := (hu f hef.symm).symm.trans hxf
  let V := Function.update U f s
  have hV : V ∈ L := hfree U hU.1 hUf s
  have hVe : V e = U e := Function.update_of_ne hef _ _
  have hw (hW : Wall L e U) : Wall L e V := by
    obtain ⟨W, hW, hWe, hWU⟩ := hW
    refine ⟨W, hW, hWe, fun g hg => ?_⟩
    have hgf : g ≠ f := by
      intro hh; subst g
      exact hg ((hWU f hg).trans hUf)
    simpa only [V, Function.update_of_ne hgf] using hWU g hg
  refine ⟨V, ?_, ?_⟩
  · rw [Function.update_of_ne hef]
    refine ⟨hV, ?_⟩
    cases h : X e with
    | zero =>
      have hU' : U e = neg ∧ Wall L e U := by simpa only [h] using hU.2
      exact ⟨hVe.trans hU'.1, hw hU'.2⟩
    | neg =>
      have hU' : U e = neg := by simpa only [h] using hU.2
      exact hVe.trans hU'
    | pos =>
      have hU' : Plus L e U := by simpa only [h] using hU.2
      rcases hU' with hh | hh
      · exact Or.inl (hVe.trans hh)
      · exact Or.inr (hw hh)
  · intro g hge
    by_cases hgf : g = f
    · subst g; simp [V]
    · simpa [Function.update_of_ne hgf, V] using hu g hge

variable [Fintype E]

lemma iter_pert (L : Set (Vec E)) (hL : IsCOM L) (T : Finset E) :
    ∃ M : Set (Vec E), IsCOM M ∧ (∀ X ∈ L, ∃ Y ∈ M, Fits X Y) ∧
      (∀ S, Realizes M S ↔ Realizes L S) ∧ (∀ e ∈ T, FreeAt M e) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨L, hL, fun X hX => ⟨X, hX, fun _ _ => rfl⟩, fun _ => Iff.rfl, by simp⟩
  | @insert e T he ih =>
    obtain ⟨M, hM, hs, hr, hf⟩ := ih
    refine ⟨Pert M e, pert_com hM e, ?_, fun S => ?_, ?_⟩
    · intro X hX
      obtain ⟨Y, hY, hy⟩ := hs X hX
      obtain ⟨Z, hZ, _, hz⟩ := pert_lift (e := e) hY
      exact ⟨Z, hZ, fits_tr hy (fun g hg => (hz g hg).symm)⟩
    · exact ⟨fun h => (hr S).mp (realizes_pert_back hM h), fun h => realizes_pert ((hr S).mpr h)⟩
    · intro f hf'
      rcases mem_insert.mp hf' with rfl | ht
      · exact pert_free_self M f
      · exact pert_free_prev (fun hh => he (hh ▸ ht)) (hf f ht)

lemma support_extend {L : Set (Vec E)} (hL : IsCOM L) (hlive : ∀ e, ∃ X ∈ L, X e ≠ 0)
    {X : Vec E} (hX : X ∈ L) (S : Finset E) :
    ∃ Y ∈ L, Fits X Y ∧ ∀ e ∈ S, Y e ≠ 0 := by
  induction S using Finset.induction_on generalizing X with
  | empty => exact ⟨X, hX, fun _ _ => rfl, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨Z, hZ, hz⟩ := hlive i
    let W := signCompose X Z
    have hW : W ∈ L := comp_mem hL hX hZ
    have hWi : W i ≠ 0 := by
      by_cases h : X i = 0 <;> simp [W, signCompose, h, hz]
    obtain ⟨Y, hY, hy, hYT⟩ := ih hW
    refine ⟨Y, hY, fits_tr (fun g hg => by simp [W, signCompose, hg]) hy, fun g hg => ?_⟩
    rcases mem_insert.mp hg with rfl | ht
    · rw [← hy g hWi]; exact hWi
    · exact hYT g ht

def posSet (X : Vec E) : Finset E := (univ : Finset E).filter fun g => X g = pos

lemma pattern_posSet {X : Vec E} {g : E} (hg : X g ≠ 0) : pattern (posSet X) g = X g := by
  cases hx : X g <;> simp_all [pattern, posSet]

lemma topes_iff {L : Set (Vec E)} {T : Finset E} : T ∈ topes L ↔ pattern T ∈ L := by
  classical
  unfold topes pattern
  exact mem_filter.trans (and_iff_right (mem_powerset.mpr (subset_univ T)))

lemma realizes_iff_shatters {L : Set (Vec E)} (hL : IsCOM L)
    (hlive : ∀ e, ∃ X ∈ L, X e ≠ 0) (S : Finset E) :
    Realizes L S ↔ (topes L).Shatters S := by
  constructor
  · intro h B hB
    obtain ⟨X, hX, hx⟩ := h B
    obtain ⟨Y, hY, hy, hyt⟩ := support_extend hL hlive hX univ
    have hf (g : E) := pattern_posSet (hyt g (mem_univ _))
    refine ⟨posSet Y, topes_iff.mpr (show pattern (posSet Y) ∈ L from (funext hf).symm ▸ hY), ?_⟩
    ext g
    constructor
    · intro hg
      obtain ⟨hgs, hgy⟩ := mem_inter.mp hg
      have hh := (hy g (hx g hgs ▸ pattern_ne_zero B g)).symm.trans (hx g hgs)
      by_contra hn
      simp [posSet, hh, pattern, hn] at hgy
    · intro hg
      have hgs := hB hg
      have hh := (hy g (hx g hgs ▸ pattern_ne_zero B g)).symm.trans (hx g hgs)
      exact mem_inter.mpr ⟨hgs, by simp [posSet, hh, pattern, hg]⟩
  · intro h B
    obtain ⟨T, hT, hTb⟩ := h (inter_subset_right (s₁ := B) (s₂ := S))
    refine ⟨pattern T, topes_iff.mp hT, fun g hg => ?_⟩
    have hh : g ∈ T ↔ g ∈ B := by
      have h := congrArg (fun X : Finset E => g ∈ X) hTb
      simpa [hg] using h
    simp [pattern, hh]

lemma free_fill {L : Set (Vec E)} (hf : ∀ e, FreeAt L e) {X : Vec E} (hX : X ∈ L)
    (S : Finset E) (hzero : ∀ g ∈ S, X g = 0) (B : Finset E) :
    ∃ Z ∈ L, (∀ g ∈ S, Z g = pattern B g) ∧ (∀ g ∉ S, Z g = X g) := by
  induction S using Finset.induction_on generalizing X with
  | empty => exact ⟨X, hX, by simp, fun _ _ => rfl⟩
  | @insert e T he ih =>
    let Y := Function.update X e (pattern B e)
    have hY : Y ∈ L := hf e X hX (hzero e (mem_insert_self _ _)) _
    have hYT (g : E) (hg : g ∈ T) : Y g = 0 := by
      have hge : g ≠ e := fun hh => he (hh ▸ hg)
      simp [Y, Function.update_of_ne hge, hzero g (mem_insert_of_mem hg)]
    obtain ⟨Z, hZ, hz, hz'⟩ := ih hY hYT
    refine ⟨Z, hZ, fun g hg => ?_, fun g hg => ?_⟩
    · rcases mem_insert.mp hg with rfl | hg
      · simpa [Y] using hz' g he
      · exact hz g hg
    · have hne : g ≠ e := fun hh => hg (hh ▸ mem_insert_self e T)
      rw [hz' g (fun h => hg (mem_insert_of_mem h))]
      exact Function.update_of_ne hne _ _

lemma free_ample {L : Set (Vec E)} (hL : IsCOM L) (hlive : ∀ e, ∃ X ∈ L, X e ≠ 0)
    (hf : ∀ e, FreeAt L e) (S : Finset E) (h : (topes L).Shatters S) :
    StronglyShatters (topes L) S := by
  obtain ⟨X, hX, hx⟩ := realizes_zero hL ((realizes_iff_shatters hL hlive S).mpr h)
  obtain ⟨Y, hY, hy, hyt⟩ := support_extend hL hlive hX univ
  let A := posSet Y \ S
  refine ⟨A, ?_, fun B hB => ?_⟩
  · exact disjoint_sdiff_self_left
  obtain ⟨Z, hZ, hz, hz'⟩ := free_fill hf hX S hx B
  have hcomp := comp_mem hL hZ hY
  apply topes_iff.mpr
  suffices signCompose Z Y = pattern (A ∪ B) from this ▸ hcomp
  funext g
  by_cases hg : g ∈ S
  · have hAg : g ∉ A := by simp [A, hg]
    rw [signCompose, hz g hg, if_neg (pattern_ne_zero B g)]
    simp [pattern, hAg]
  · have hBg : g ∉ B := fun hh => hg (hB hh)
    have hp : pattern (A ∪ B) g = Y g := by
      have hh : g ∈ A ∪ B ↔ g ∈ posSet Y := by simp [A, hg, hBg]
      simpa only [pattern, hh] using (pattern_posSet (hyt g (mem_univ _)))
    rw [hp, signCompose, hz' g hg]
    by_cases hn : X g = 0
    · simp [hn]
    · simp [hy g hn]

end OMA.S_arxiv_2007_12527

open OMA.S_arxiv_2007_12527

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_12527.main := by
  intro E instF instD L hL hS d hd
  classical
  obtain ⟨M, hM, hm, hr, hf⟩ := iter_pert L hL Finset.univ
  have hlive : ∀ e, ∃ X ∈ L, X e ≠ 0 := by
    intro e
    obtain ⟨X, hX, hx⟩ := hS.1 e SignType.pos
    exact ⟨X, hX, by simp [hx]⟩
  have hmlive : ∀ e, ∃ X ∈ M, X e ≠ 0 := by
    intro e
    obtain ⟨X, hX, hx⟩ := hlive e
    obtain ⟨Y, hY, hy⟩ := hm X hX
    exact ⟨Y, hY, (hy e hx) ▸ hx⟩
  refine ⟨topes M, ?_, ?_, fun S h => free_ample hM hmlive (fun e => hf e (Finset.mem_univ _)) S h⟩
  · intro T hT
    obtain ⟨Y, hY, hy⟩ := hm (pattern T) (topes_iff.mp hT)
    have hh : pattern T = Y := funext fun g => hy g (pattern_ne_zero _ _)
    exact topes_iff.mpr (hh.symm ▸ hY)
  · have hh : (topes M).shatterer = (topes L).shatterer := by
      ext S
      simp only [Finset.mem_shatterer, ← realizes_iff_shatters hL hlive, ← realizes_iff_shatters hM hmlive]
      exact hr S
    simpa only [Finset.vcDim, hh] using hd
