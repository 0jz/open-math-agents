import OMAStatements.S_mo_189231

namespace OMA.S_mo_189231
open Computable
open Nat.Partrec (Code)

abbrev bits (d : ℕ) : Set ℕ := finiteSet d

lemma bit_mem {i d : ℕ} : i ∈ bits d ↔ d.testBit i := by
  simp [bits, finiteSet]

lemma app_mono {A B C D : Set ℕ} (h₁ : A ⊆ C) (h₂ : B ⊆ D) :
    graphApp A B ⊆ graphApp C D := by
  rintro n ⟨d, hd, hs⟩
  exact ⟨d, h₁ hd, hs.trans h₂⟩

lemma fin_cover {F : ℕ → Set ℕ} (hf : Monotone F) (s : Finset ℕ)
    (hs : (s : Set ℕ) ⊆ ⋃ k, F k) : ∃ k, (s : Set ℕ) ⊆ F k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (by simp : x ∈ (↑(insert x s) : Set ℕ)))
    obtain ⟨j, hj⟩ := ih (fun y hy => hs (by simp [hy]))
    refine ⟨max i j, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hf (le_max_left _ _) hi
    · exact hf (le_max_right _ _) (hj hy)

lemma app_sup {F G : ℕ → Set ℕ} (hf : Monotone F) (hg : Monotone G) :
    graphApp (⋃ k, F k) (⋃ k, G k) = ⋃ k, graphApp (F k) (G k) := by
  ext n
  constructor
  · rintro ⟨d, hd, hs⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hd
    obtain ⟨j, hj⟩ := fin_cover hg (finiteSet d) hs
    exact Set.mem_iUnion.mpr ⟨max i j, d, hf (le_max_left _ _) hi,
      hj.trans (hg (le_max_right _ _))⟩
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact app_mono (Set.subset_iUnion F i) (Set.subset_iUnion G i) hi

def cut (A : Set ℕ) (k : ℕ) : Set ℕ := {x | x ∈ A ∧ x < k}

lemma cut_mono (A : Set ℕ) : Monotone (cut A) :=
  fun _ _ h _ hx => ⟨hx.1, hx.2.trans_le h⟩

lemma cut_sup (A : Set ℕ) : (⋃ k, cut A k) = A := by
  ext n
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    exact hk.1
  · intro h
    exact Set.mem_iUnion.mpr ⟨n+1, h, Nat.lt_succ_self n⟩

lemma cut_code (A : Set ℕ) (k : ℕ) : ∃ d, bits d = cut A k := by
  classical
  let s := (Finset.range k).filter (fun n => n ∈ A)
  obtain ⟨d, hd⟩ := Finset.equivBitIndices.surjective s
  have he : finiteSet d = s := by simpa [finiteSet] using hd
  refine ⟨d, ?_⟩
  change (finiteSet d : Set ℕ) = _
  rw [he]
  ext n
  simp [s, cut, and_comm]

def kComb : Set ℕ := {p | p.unpair.1.unpair.1 ∈ bits p.unpair.2}
def sBody (A B C : Set ℕ) : Set ℕ := graphApp (graphApp A C) (graphApp B C)
def sComb : Set ℕ := {p | p.unpair.1.unpair.1.unpair.1 ∈
    sBody (bits p.unpair.2) (bits p.unpair.1.unpair.2) (bits p.unpair.1.unpair.1.unpair.2)}

lemma k_law (A B : Set ℕ) : graphApp (graphApp kComb A) B = A := by
  ext n
  constructor
  · rintro ⟨e, ⟨a, h, ha⟩, _⟩
    exact ha (by simpa [kComb] using h)
  · intro hn
    have hsingle : bits (2^n) = {n} := by simp [bits, finiteSet]
    refine ⟨0, ⟨2^n, ?_, ?_⟩, ?_⟩
    · simp [kComb, finiteSet]
    · simpa [hsingle] using hn
    · simp [finiteSet]

lemma s_law (A B C : Set ℕ) : graphApp (graphApp (graphApp sComb A) B) C = sBody A B C := by
  have hF : Monotone (fun k => graphApp (cut A k) (cut C k)) :=
    fun _ _ h => app_mono (cut_mono A h) (cut_mono C h)
  have hG : Monotone (fun k => graphApp (cut B k) (cut C k)) :=
    fun _ _ h => app_mono (cut_mono B h) (cut_mono C h)
  have hsup : (⋃ k, sBody (cut A k) (cut B k) (cut C k)) = sBody A B C := by
    conv_rhs => rw [sBody, ← cut_sup A, ← cut_sup B, ← cut_sup C,
      app_sup (cut_mono A) (cut_mono C), app_sup (cut_mono B) (cut_mono C), app_sup hF hG]
    rfl
  ext n
  constructor
  · rintro ⟨c, ⟨b, ⟨a, h, ha⟩, hb⟩, hc⟩
    exact app_mono (app_mono ha hc) (app_mono hb hc) (by simpa [sComb, sBody] using h)
  · intro hn
    have hn' : n ∈ ⋃ k, sBody (cut A k) (cut B k) (cut C k) := hsup.symm ▸ hn
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn'
    obtain ⟨a, ha⟩ := cut_code A k
    obtain ⟨b, hb⟩ := cut_code B k
    obtain ⟨c, hc⟩ := cut_code C k
    refine ⟨c, ⟨b, ⟨a, ?_, ?_⟩, ?_⟩, ?_⟩
    · simpa [sComb, ha, hb, hc] using hk
    · change bits a ⊆ A
      rw [ha]; exact fun _ h => h.1
    · change bits b ⊆ B
      rw [hb]; exact fun _ h => h.1
    · change bits c ⊆ C
      rw [hc]; exact fun _ h => h.1

lemma re_pre {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop} {f : α → β}
    (hp : REPred p) (hf : Computable f) : REPred (fun x => p (f x)) :=
  Partrec.comp hp hf

lemma re_bool {α : Type} [Primcodable α] {f : α → Bool} (hf : Computable f) :
    REPred (fun x => f x) :=
  (ComputablePred.computable_iff.mpr ⟨f, hf, rfl⟩).to_re

@[local simp] lemma assert_unit_dom (P : Prop) : (Part.assert P fun _ => Part.some ()).Dom ↔ P := by
  change (∃ _ : P, True) ↔ P
  simp

lemma re_and {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun x => p x ∧ q x) := by
  have hh : Partrec (fun a : α => (Part.assert (p a) fun _ => Part.some ()).bind
      (fun _ => Part.assert (q a) fun _ => Part.some ())) :=
    Partrec.bind hp (Partrec.comp hq Computable.fst)
  refine hh.dom_re.of_eq fun a => ?_
  simp [Part.bind_dom]

lemma re_guard {α : Type} [Primcodable α] {c : α → Bool} (hc : Computable c)
    {p : α → Prop} (hp : REPred p) : REPred (fun a => c a → p a) := by
  refine (Partrec.cond hc hp (Computable.const ()).partrec).dom_re.of_eq fun a => ?_
  cases c a <;> simp

lemma re_all {α : Type} [Primcodable α] {q : α → ℕ → Prop} {lim : α → ℕ}
    (hq : REPred (fun z : α × ℕ => q z.1 z.2)) (hl : Computable lim) :
    REPred (fun a => ∀ i < lim a, q a i) := by
  let step (a : α) (z : ℕ × Unit) := Part.assert (q a z.1) (fun _ => Part.some ())
  have hstep : Partrec₂ step := (Partrec.comp hq
    (Computable.fst.pair (Computable.fst.comp Computable.snd))).to₂
  have hrec := Partrec.nat_rec hl (Computable.const () : Computable (fun _ : α => ())).partrec hstep
  apply hrec.dom_re.of_eq
  intro a
  generalize lim a = m
  induction m with
  | zero => simp
  | succ n ih =>
    change ((Nat.rec (motive := fun _ => Part Unit) (Part.some ())
      (fun y IH => IH.bind fun i => step a (y, i)) n).bind (fun i => step a (n, i))).Dom ↔ _
    simp only [Part.bind_dom, step, assert_unit_dom]
    constructor
    · rintro ⟨h₁, h₂⟩ i hi
      rcases (show i < n ∨ i = n by omega) with h | rfl
      · exact ih.mp h₁ i h
      · exact h₂
    · exact fun h => ⟨ih.mpr (fun i hi => h i (by omega)), h n (by omega)⟩

lemma re_code {α : Type} [Primcodable α] {p : α → Prop} (h : REPred p) :
    ∃ c : Code, ∀ a, p a ↔ (c.eval (Encodable.encode a)).Dom := by
  unfold REPred at h
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.bind_decode₂_iff.mp h)
  refine ⟨c, fun a => ?_⟩
  rw [hc]
  simp

lemma unpair_comp : Computable (Nat.unpair : ℕ → ℕ × ℕ) := Primrec.unpair.to_comp

lemma re_ex {α : Type} [Primcodable α] {q : α → ℕ → Prop}
    (hq : REPred (fun z : α × ℕ => q z.1 z.2)) : REPred (fun a => ∃ i, q a i) := by
  obtain ⟨c, hc⟩ := re_code hq
  let f (a : α) (s : ℕ) := c.evaln s.unpair.2 (Encodable.encode (a, s.unpair.1))
  have h₁ : Computable (fun z : α × ℕ => z.2.unpair.1) := fst.comp (unpair_comp.comp snd)
  have h₂ : Computable (fun z : α × ℕ => z.2.unpair.2) := snd.comp (unpair_comp.comp snd)
  have hf : Computable₂ f := (Code.primrec_evaln.to_comp.comp
    ((h₂.pair (Computable.const c)).pair (Computable.encode.comp (fst.pair h₁)))).to₂
  refine (Partrec.rfindOpt hf).dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨s, x, hx⟩
    exact ⟨s.unpair.1, (hc _).mpr (Part.dom_iff_mem.mpr ⟨x, Code.evaln_complete.mpr ⟨_, hx⟩⟩)⟩
  · rintro ⟨i, hi⟩
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp ((hc (a,i)).mp hi)
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    exact ⟨Nat.pair i k, x, by simpa [f] using hk⟩

lemma bit_prim : Primrec₂ Nat.testBit := by
  have hp : Primrec (fun i : ℕ => 2^i) :=
    (Primrec.nat_rec₁ (1 : ℕ) (f := fun _ n => n * 2)
      (Primrec.nat_mul.comp₂ Primrec₂.right (Primrec₂.const 2))).of_eq (by
        intro n; induction n with
        | zero => rfl
        | succ n ih => exact congrArg (· * 2) ih |>.trans (pow_succ 2 n).symm)
  have hdiv : Primrec (fun z : ℕ × ℕ => z.1 / 2^z.2) :=
    Primrec.nat_div.comp Primrec.fst (hp.comp Primrec.snd)
  refine (Primrec.nat_bodd.comp hdiv).of_eq ?_
  rintro ⟨d,i⟩
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp [Nat.bodd]

lemma bits_re {α : Type} [Primcodable α] {d n : α → ℕ}
    (hd : Computable d) (hn : Computable n) : REPred (fun a => n a ∈ bits (d a)) :=
  (re_bool (bit_prim.to_comp.comp hd hn)).of_eq (fun _ => bit_mem.symm)

set_option maxHeartbeats 2000000 in
lemma app_re {F G : ℕ → Set ℕ}
    (hF : REPred (fun z : ℕ × ℕ => z.2 ∈ F z.1))
    (hG : REPred (fun z : ℕ × ℕ => z.2 ∈ G z.1)) :
    REPred (fun z : ℕ × ℕ => z.2 ∈ graphApp (F z.1) (G z.1)) := by
  let α := (ℕ × ℕ) × ℕ
  have ha : REPred (fun p : α => Nat.pair p.1.2 p.2 ∈ F p.1.1) :=
    re_pre (f := fun p : α => (p.1.1, Nat.pair p.1.2 p.2)) hF
      ((fst.comp fst).pair (Primrec₂.pair.to_comp.comp (snd.comp fst) snd))
  have hb : REPred (fun z : α × ℕ => z.2 ∈ G z.1.1.1) :=
    re_pre (f := fun z : α × ℕ => (z.1.1.1, z.2)) hG ((fst.comp (fst.comp fst)).pair snd)
  have ht : Computable (fun z : α × ℕ => z.1.2.testBit z.2) :=
    bit_prim.to_comp.comp (snd.comp fst) snd
  have hbounded : REPred (fun p : α => ∀ i < p.2, p.2.testBit i → i ∈ G p.1.1) :=
    re_all (q := fun (p : α) i => p.2.testBit i → i ∈ G p.1.1) (re_guard ht hb) snd
  have hsub : REPred (fun p : α => bits p.2 ⊆ G p.1.1) := by
    refine hbounded.of_eq (fun p => ⟨?_, ?_⟩)
    · intro h i hi
      have hmem : i ∈ p.2.bitIndices := by simpa [bits, finiteSet] using hi
      exact h i (Nat.lt_two_pow_self.trans_le (Nat.two_pow_le_of_mem_bitIndices hmem)) (bit_mem.mp hi)
    · exact fun h i _ hi => h (bit_mem.mpr hi)
  exact re_ex (q := fun (p : ℕ × ℕ) d => Nat.pair p.2 d ∈ F p.1 ∧ bits d ⊆ G p.1) (re_and ha hsub)

lemma ce_closed : GraphClosed ceSets := by
  intro A hA B hB
  have hh := app_re (F := fun _ => A) (G := fun _ => B) (re_pre hA snd) (re_pre hB snd)
  exact re_pre (f := fun n : ℕ => (0,n)) hh ((Computable.const 0).pair Computable.id)

lemma k_ce : kComb ∈ ceSets := by
  have h₁ : Computable (fun p : ℕ => p.unpair.1) := fst.comp unpair_comp
  have h₂ : Computable (fun p : ℕ => p.unpair.2) := snd.comp unpair_comp
  exact bits_re h₂ (h₁.comp h₁)

set_option maxHeartbeats 2000000 in
lemma s_ce : sComb ∈ ceSets := by
  have h₁ : Computable (fun p : ℕ => p.unpair.1) := fst.comp unpair_comp
  have h₂ : Computable (fun p : ℕ => p.unpair.2) := snd.comp unpair_comp
  let F (p : ℕ) := bits p.unpair.2
  let G (p : ℕ) := bits p.unpair.1.unpair.2
  let H (p : ℕ) := bits p.unpair.1.unpair.1.unpair.2
  have hA : REPred (fun p : ℕ × ℕ => p.2 ∈ F p.1) := bits_re (h₂.comp fst) snd
  have hB : REPred (fun p : ℕ × ℕ => p.2 ∈ G p.1) := bits_re (h₂.comp (h₁.comp fst)) snd
  have hC : REPred (fun p : ℕ × ℕ => p.2 ∈ H p.1) := bits_re (h₂.comp (h₁.comp (h₁.comp fst))) snd
  have hh := app_re (F := fun p => graphApp (F p) (H p)) (G := fun p => graphApp (G p) (H p))
    (app_re (F := F) (G := H) hA hC) (app_re (F := G) (G := H) hB hC)
  exact re_pre (f := fun p : ℕ => (p, p.unpair.1.unpair.1.unpair.1)) hh
    (Computable.id.pair (h₁.comp (h₁.comp h₁)))

lemma diagonal : ∃ X : Set ℕ, X ∉ ceSets := by
  let X : Set ℕ := {n | ¬ ((Denumerable.ofNat Code n).eval n).Dom}
  refine ⟨X, fun h => ?_⟩
  obtain ⟨c, hc⟩ := re_code (show REPred (fun n => n ∈ X) from h)
  have hh := hc (Encodable.encode c)
  simp [X, Denumerable.ofNat_encode] at hh

lemma oracle_base (X : Set ℕ) : ceSets ⊆ adjoinOracle X := by
  intro A hA
  apply Set.mem_sInter.mpr
  intro C hC
  exact hC.1 hA

lemma oracle_mem (X : Set ℕ) : X ∈ adjoinOracle X := by
  apply Set.mem_sInter.mpr
  intro C hC
  exact hC.2.1

lemma oracle_closed (X : Set ℕ) : GraphClosed (adjoinOracle X) := by
  intro A hA B hB
  apply Set.mem_sInter.mpr
  intro C hC
  exact hC.2.2 A (Set.mem_sInter.mp hA C hC) B (Set.mem_sInter.mp hB C hC)

lemma graph_tca {C : Set (Set ℕ)} (hsub : ceSets ⊆ C) (hclosed : GraphClosed C) :
    IsNontrivialGraphTCA C kComb sComb := by
  have he : (∅ : Set ℕ) ∈ ceSets :=
    (re_bool (Computable.const false)).of_eq (fun _ => by simp)
  have hu : (Set.univ : Set ℕ) ∈ ceSets :=
    (re_bool (Computable.const true)).of_eq (fun _ => by simp)
  refine ⟨⟨∅, hsub he, Set.univ, hsub hu, ?_⟩, hclosed, hsub k_ce, hsub s_ce,
    fun A _ B _ => k_law A B, fun A _ B _ D _ => s_law A B D⟩
  intro h
  have hh : (0 : ℕ) ∈ (∅ : Set ℕ) := by rw [h]; exact Set.mem_univ 0
  exact hh

end OMA.S_mo_189231

open OMA.S_mo_189231

theorem OMA.solution : type_of% @OMA.S_mo_189231.main := by
  refine ⟨kComb, sComb, graph_tca (fun _ h => h) ce_closed, ?_, ?_⟩
  · exact fun X => ⟨oracle_base X, oracle_mem X, graph_tca (oracle_base X) (oracle_closed X)⟩
  · obtain ⟨X, hX⟩ := diagonal
    refine ⟨X, lt_of_le_of_ne (oracle_base X) (fun h => hX ?_)⟩
    rw [h]
    exact oracle_mem X
