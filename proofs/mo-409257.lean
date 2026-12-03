import OMAStatements.S_mo_409257

namespace OMA.X_mo_409257

open OMA.S_mo_409257
open scoped Classical

noncomputable section

variable {K : Type} [Field K]

def shifted (g : Bin) (x : Fin 3 → K) := g.run (x 1 - x 0) (x 2 - x 0) + x 0

def sw : Equiv.Perm K := Equiv.swap 0 1

def twisted (g : Bin) (x : Fin 3 → K) :=
  if x 0 = 0 then g.run (x 1) (x 2)
  else if x 0 = 1 then sw (g.run (sw (x 1)) (sw (x 2)))
  else x 1

def variant (f : Bin → (Fin 3 → K) → K) : Presentation K where
  Symbol := Option Bin
  finiteSymbols := inferInstance
  arity := fun i => i.elim 4 (fun _ => 3)
  act := fun i => match i with
    | none => selectEq
    | some g => f g

variable {V : Type}

def choiceTerm (S : Presentation K) (i : S.Symbol) (h : S.arity i = 4)
    (a b c d : Term S V) : Term S V :=
  .app i (fun j => ![a,b,c,d] (Fin.cast h j))

def fld (g : Bin) (a b : Term (fieldPresentation K) V) : Term (fieldPresentation K) V :=
  .app (some g) ![a,b]

def cond (a b c d : Term (fieldPresentation K) V) : Term (fieldPresentation K) V :=
  choiceTerm _ none rfl a b c d

def swapTerm (a : Term (fieldPresentation K) V) : Term (fieldPresentation K) V :=
  cond a (.param 0) (.param 1) (cond a (.param 1) (.param 0) a)

theorem fld_eval (v : V → K) (g : Bin) (a b : Term (fieldPresentation K) V) :
    (fld g a b).eval v = g.run (a.eval v) (b.eval v) := rfl

theorem cond_eval (v : V → K) (a b c d : Term (fieldPresentation K) V) :
    (cond a b c d).eval v = if a.eval v = b.eval v then c.eval v else d.eval v := rfl

theorem swap_eval (v : V → K) (a : Term (fieldPresentation K) V) :
    (swapTerm a).eval v = sw (a.eval v) := by
  by_cases h : a.eval v = 0 <;> by_cases h' : a.eval v = 1 <;>
    simp [swapTerm, cond_eval, Term.eval, sw, Equiv.swap_apply_def, h, h']

theorem term_defines {S : Presentation K} {n} {f : (Fin n → K) → K}
    (t : Term S (Option (Fin n)))
    (h : ∀ x z, t.eval (fun i => i.elim z x) = f x) : Defines S f :=
  ⟨.eq (.var none) t, fun x z => by simp [Formula.holds, Term.eval, h]⟩

theorem basic_defines {S : Presentation K} (i : S.Symbol) : Defines S (S.act i) :=
  term_defines (.app i (fun j => .var (some j))) (fun _ _ => rfl)

theorem of_frame (f : Bin → (Fin 3 → K) → K)
    (hf : ∀ g (a b : K), f g ![0,a,b] = g.run a b) :
    ∀ i, Defines (variant f) ((fieldPresentation K).act i) := by
  intro i
  cases i with
  | none => exact basic_defines (S := variant f) none
  | some g =>
    change Defines (variant f) (fun (x : Fin 2 → K) => g.run (x 0) (x 1))
    apply term_defines (.app (some g) ![.param 0, .var (some 0), .var (some 1)])
    intro x z
    change f g _ = _
    rw [← hf g (x 0) (x 1)]
    congr 1
    funext j
    fin_cases j <;> rfl

theorem shifted_equiv : EquivWithParams (fieldPresentation K) (variant shifted) := by
  refine ⟨?_, of_frame _ (by intro g a b; simp [shifted])⟩
  intro i
  cases i with
  | none => exact basic_defines (S := fieldPresentation K) none
  | some g =>
    let v (j : Fin 3) : Term (fieldPresentation K) (Option (Fin 3)) := .var (some j)
    apply term_defines (fld .plus (fld g (fld .minus (v 1) (v 0)) (fld .minus (v 2) (v 0))) (v 0))
    intro x z
    rfl

theorem twisted_equiv : EquivWithParams (fieldPresentation K) (variant twisted) := by
  refine ⟨?_, of_frame _ (by intro g a b; simp [twisted])⟩
  intro i
  cases i with
  | none => exact basic_defines (S := fieldPresentation K) none
  | some g =>
    let v (j : Fin 3) : Term (fieldPresentation K) (Option (Fin 3)) := .var (some j)
    apply term_defines (cond (v 0) (.param 0) (fld g (v 1) (v 2))
      (cond (v 0) (.param 1) (swapTerm (fld g (swapTerm (v 1)) (swapTerm (v 2)))) (v 1)))
    intro x z
    simp [cond_eval, fld_eval, swap_eval, v, Term.eval, variant, twisted]

def termParams {S : Presentation K} {V} : Term S V → Finset K
  | .var _ => ∅
  | .param c => {c}
  | .app _ args => Finset.univ.biUnion (fun j => termParams (args j))

def formulaParams {S : Presentation K} : {V : Type} → Formula S V → Finset K
  | _, .eq a b => termParams a ∪ termParams b
  | _, .neg p => formulaParams p
  | _, .conj p q => formulaParams p ∪ formulaParams q
  | _, .all p => formulaParams p

theorem term_respects {S : Presentation K} (e : Equiv.Perm K) (he : e ∈ Automorphisms S)
    {V} (t : Term S V) (v : V → K) (hf : ∀ c ∈ termParams t, e c = c) :
    t.eval (fun i => e (v i)) = e (t.eval v) := by
  induction t with
  | var i => rfl
  | param c => exact (hf c (by simp [termParams])).symm
  | app i args ih =>
    simp only [Term.eval, he i]
    congr 1
    funext j
    apply ih j
    intro c hc
    apply hf
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hc⟩

theorem formula_respects {S : Presentation K} (e : Equiv.Perm K) (he : e ∈ Automorphisms S)
    {V} (p : Formula S V) (v : V → K) (hf : ∀ c ∈ formulaParams p, e c = c) :
    p.holds (fun i => e (v i)) ↔ p.holds v := by
  induction p with
  | eq a b =>
    simp only [Formula.holds]
    rw [term_respects e he a v (fun c hc => hf c (Finset.mem_union_left _ hc)),
        term_respects e he b v (fun c hc => hf c (Finset.mem_union_right _ hc)), e.injective.eq_iff]
  | neg p ih => exact not_congr (ih v hf)
  | conj p q ip iq =>
    exact and_congr (ip v (fun c hc => hf c (Finset.mem_union_left _ hc)))
      (iq v (fun c hc => hf c (Finset.mem_union_right _ hc)))
  | all p ih =>
    have h (k : K) : p.holds (fun i : Option _ => i.elim (e k) (fun j => e (v j))) ↔
        p.holds (fun i => i.elim k v) := by
      convert ih (fun i => i.elim k v) hf using 2
      funext i
      cases i <;> rfl
    constructor
    · exact fun hx k => (h k).mp (hx (e k))
    · intro hx k
      obtain ⟨l, rfl⟩ := e.surjective k
      exact (h l).mpr (hx l)

def tr (k : K) : Equiv.Perm K where
  toFun := (· + k)
  invFun := (· - k)
  left_inv := fun _ => add_sub_cancel_right _ _
  right_inv := fun _ => sub_add_cancel _ _

theorem select_preserved (e : Equiv.Perm K) (x : Fin 4 → K) :
    e (selectEq x) = selectEq (fun j => e (x j)) := by
  by_cases h : x 0 = x 1 <;> simp [selectEq, e.injective.eq_iff, h]

theorem tr_mem (k : K) : tr k ∈ Automorphisms (variant shifted) := by
  intro i x
  cases i with
  | none => exact select_preserved _ _
  | some g =>
    change Fin 3 → K at x
    change (g.run (x 1 - x 0) (x 2 - x 0) + x 0) + k =
      g.run ((x 1 + k) - (x 0 + k)) ((x 2 + k) - (x 0 + k)) + (x 0 + k)
    simp [add_assoc]

theorem sw_mem : (sw : Equiv.Perm K) ∈ Automorphisms (variant twisted) := by
  intro i x
  cases i with
  | none => exact select_preserved _ _
  | some g =>
    change Fin 3 → K at x
    change sw (twisted g x) = twisted g (fun j => sw (x j))
    by_cases h : x 0 = 0
    · simp [twisted, sw, h]
    by_cases h' : x 0 = 1
    · simp [twisted, sw, h']
    simp [twisted, sw, h, h', Equiv.swap_apply_of_ne_of_ne]

theorem trans_mem {S : Presentation K} {e d : Equiv.Perm K}
    (he : e ∈ Automorphisms S) (hd : d ∈ Automorphisms S) :
    e.trans d ∈ Automorphisms S := fun i x => by
  change d (e (S.act i x)) = _
  rw [he i, hd i]
  rfl

theorem translated_sw {S : Presentation K} (ht : ∀ k : K, tr k ∈ Automorphisms S)
    (hs : sw ∈ Automorphisms S) (k : K) :
    Equiv.swap k (k+1) ∈ Automorphisms S := by
  have hh := trans_mem (trans_mem (ht (-k)) hs) (ht k)
  have he : (((tr (-k)).trans sw).trans (tr k)) = Equiv.swap k (k+1) := by
    ext x
    by_cases hx : x = k
    · subst x; simp [tr, sw, add_comm]
    by_cases hx' : x = k+1
    · subst x; simp [tr, sw, add_assoc, add_comm, add_left_comm]
    have h0 : x + -k ≠ 0 := by intro h; apply hx; linear_combination h
    have h1 : x + -k ≠ 1 := by intro h; apply hx'; linear_combination h
    simp [tr, sw, Equiv.swap_apply_of_ne_of_ne, hx, hx', h0, h1]
  rwa [he] at hh

theorem nondirected (K : Type) [Field K] [CharZero K] :
    ¬ DirectedSpectrum (fieldPresentation K) := by
  intro h
  obtain ⟨U, hU, ht, hw⟩ := h _ _ shifted_equiv twisted_equiv
  obtain ⟨p, hp⟩ := hU.2 (some Bin.plus)
  change Formula U (Option (Fin 2)) at p
  change ∀ (x : Fin 2 → K) z, p.holds (fun i => i.elim z x) ↔ z = x 0 + x 1 at hp
  let B : Finset K := insert 2 (formulaParams p)
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (B ∪ B.image (· - 1))
  have hk0 : k ∉ B := fun h => hk (Finset.mem_union_left _ h)
  have hk1 : k+1 ∉ B := by
    intro h
    apply hk
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨k+1, h, by ring⟩
  let e := Equiv.swap k (k+1)
  have hfix (c : K) (hc : c ∈ B) : e c = c :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hk0 (h ▸ hc)) (fun h => hk1 (h ▸ hc))
  have he : e ∈ Automorphisms U := translated_sw (fun j => ht (tr_mem j)) (hw sw_mem) k
  let x : Fin 2 → K := ![k,2]
  have hxy := (hp x (k+2)).mpr (by rfl)
  have hpres := (formula_respects e he p (fun i => i.elim (k+2) x)
    (fun c hc => hfix c (Finset.mem_insert_of_mem hc))).mpr hxy
  have henv : (fun i : Option (Fin 2) => e (i.elim (k+2) x)) =
      (fun i => i.elim (e (k+2)) (fun j => e (x j))) := by funext i; cases i <;> rfl
  rw [henv] at hpres
  have hsum := (hp (fun j => e (x j)) (e (k+2))).mp hpres
  change e (k+2) = e k + e 2 at hsum
  have ha : e k = k+1 := Equiv.swap_apply_left _ _
  have hb : e (k+2) = k+2 := Equiv.swap_apply_of_ne_of_ne
    (by intro hh; exact (by norm_num : (2:K) ≠ 0) (by linear_combination hh))
    (by intro hh; exact (one_ne_zero : (1:K) ≠ 0) (by linear_combination hh))
  rw [ha, hb, hfix 2 (Finset.mem_insert_self _ _)] at hsum
  have : (1:K) = 0 := by linear_combination -hsum
  exact one_ne_zero this

end
end OMA.X_mo_409257

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409257.main) := by
  have hd := And.intro (OMA.X_mo_409257.nondirected ℚ) (OMA.X_mo_409257.nondirected ℝ)
  exact fun h => hd.1 h.1

