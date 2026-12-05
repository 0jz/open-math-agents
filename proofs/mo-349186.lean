import OMAStatements.S_mo_349186
open OMA.S_mo_349186
namespace MO349
abbrev WO := ComputableWellOrder
abbrev D (A : WO) := A.val.1
abbrev R (A : WO) := A.val.2
lemma trueC : ComputablePred (fun _ : ℕ => True) := ⟨fun _ => isTrue trivial, Computable.const true⟩
def clock : WO :=
  ⟨(Set.univ, (· < ·)), trueC, PrimrecPred.computablePred Primrec.nat_lt, by
    change IsWellOrder (Set.univ : Set ℕ) (· < ·)
    infer_instance⟩
def Gap (A : WO) (u v : ℕ) : Prop := ∃ a ∈ D A, R A u a ∧ ¬ R A v a ∧
  ∀ z ∈ D A, R A z a → ∃ w ∈ D A, R A z w ∧ R A w a
def Red (A B : WO) : Prop := ∃ f : (ℕ × ℕ) → Part (ℕ × ℕ), Partrec f ∧
  ∀ u ∈ D A, ∃ s ∈ D B, ∀ v ∈ D A, ∃ t ∈ D B, (s,t) ∈ f (u,v) ∧
    (Gap A v u ↔ Gap B t s) ∧ (R A v u ↔ R B t s)
abbrev Wins (A B : WO) (σ : ReplyProcedure) := ∀ h, Follows clock A B σ h →
  (∀ m, LegalChallenge clock A B h m → ∃ n, n ∈ σ (h, m) ∧ LegalReply A B m n) ∧
  ((¬ ∃ m, LegalChallenge clock A B h m) → TuplesAgree A B h)
abbrev Pairs := List (ℕ × ℕ)
def Ok (A B : WO) (l : Pairs) := ∀ p ∈ l, ∀ q ∈ l, R A p.1 q.1 ↔ R B p.2 q.2
def BF (A B : WO) : ℕ → Pairs → Prop
  | 0,l => Ok A B l
  | n+1,l => Ok A B l ∧ (∀ a ∈ D A, ∃ b ∈ D B, BF A B n ((a,b)::l)) ∧
    (∀ b ∈ D B, ∃ a ∈ D A, BF A B n ((a,b)::l))
lemma ok_of {A B : WO} {σ} (hw : Wins A B σ) {h} (fh : Follows clock A B σ h) : Ok A B (h.map matchedPair) := by
  have hag : TuplesAgree A B h := by
    by_cases ht : ∃ m, LegalChallenge clock A B h m
    · obtain ⟨m, _, hclock, hm⟩ := ht
      let m' : Challenge := (0, m.2)
      have hl : LegalChallenge clock A B h m' :=
        ⟨Set.mem_univ _, fun r hr => Nat.zero_lt_of_lt (hclock r hr), hm⟩
      obtain ⟨n, hn, hr⟩ := (hw h fh).1 m' hl
      let r' : Round := (m',n)
      have hf' : Follows clock A B σ (r' :: h) := ⟨fh, hl, hr, hn⟩
      have hag := (hw _ hf').2 (by
        rintro ⟨m2, _, h2, _⟩
        exact Nat.not_lt_zero _ (h2 r' List.mem_cons_self))
      intro r hr s hs
      exact hag r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs)
    · exact (hw h fh).2 ht
  rintro p hp q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
  exact (hag r hr s hs).2
lemma bf_of {A B : WO} {σ} (hw : Wins A B σ) (n) {h : List Round} (hf : Follows clock A B σ h)
    (hc : ∀ r ∈ h, n ≤ r.1.1) : BF A B n (h.map matchedPair) := by
  induction n generalizing h with
  | zero => exact ok_of hw hf
  | succ n ih =>
    refine ⟨ok_of hw hf, ?_, ?_⟩
    · intro a ha
      let m : Challenge := (n,.inl a)
      have hl : LegalChallenge clock A B h m := ⟨Set.mem_univ _,hc,ha⟩
      obtain ⟨b,hb,hr⟩ := (hw h hf).1 m hl
      refine ⟨b,hr,?_⟩
      apply ih (h := (m,b)::h) ⟨hf,hl,hr,hb⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hh
      · exact le_rfl
      · exact (hc r hh).trans' (Nat.le_succ _)
    · intro b hb
      let m : Challenge := (n,.inr b)
      have hl : LegalChallenge clock A B h m := ⟨Set.mem_univ _,hc,hb⟩
      obtain ⟨a,ha,hr⟩ := (hw h hf).1 m hl
      refine ⟨a,hr,?_⟩
      apply ih (h := (m,a)::h) ⟨hf,hl,hr,ha⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hh
      · exact le_rfl
      · exact (hc r hh).trans' (Nat.le_succ _)
lemma gap_transfer {A B : WO} {u v s t : ℕ} (h : BF A B 3 [(v,t),(u,s)]) : Gap A v u ↔ Gap B t s := by
  constructor
  · rintro ⟨a,ha,ua,va,W⟩
    obtain ⟨b,hb,K⟩ := h.2.1 _ ha
    refine ⟨b,hb,(K.1 (v,t) (by simp) (a,b) (by simp)).1 ua, mt (K.1 (u,s) (by simp) (a,b) (by simp)).2 va,?_⟩
    intro z hz zb
    obtain ⟨c,hc,J⟩ := K.2.2 _ hz
    obtain ⟨w,hw,cw,wa⟩ := W _ hc ((J.1 (c,z) (by simp) (a,b) (by simp)).2 zb)
    obtain ⟨d,hd,I⟩ := J.2.1 _ hw
    exact ⟨d,hd,(I (c,z) (by simp) (w,d) (by simp)).1 cw,(I (w,d) (by simp) (a,b) (by simp)).1 wa⟩
  · rintro ⟨b,hb,sb,tb,W⟩
    obtain ⟨a,ha,K⟩ := h.2.2 _ hb
    refine ⟨a,ha,(K.1 (v,t) (by simp) (a,b) (by simp)).2 sb,mt (K.1 (u,s) (by simp) (a,b) (by simp)).1 tb,?_⟩
    intro c hc ca
    obtain ⟨z,hz,J⟩ := K.2.1 _ hc
    obtain ⟨d,hd,zd,db⟩ := W _ hz ((J.1 (c,z) (by simp) (a,b) (by simp)).1 ca)
    obtain ⟨w,hw,I⟩ := J.2.2 _ hd
    exact ⟨w,hw,(I (c,z) (by simp) (w,d) (by simp)).2 zd,(I (w,d) (by simp) (a,b) (by simp)).2 db⟩
lemma from_game {A B : WO} (h : HasComputableWinningStrategy clock A B) : Red A B := by
  obtain ⟨σ,hσ,hw⟩ := h
  let ch (n x : ℕ) : Challenge := (n,.inl x)
  have cc (n : ℕ) : Computable (ch n) := (Computable.const n).pair Computable.sumInl
  let f (p : ℕ × ℕ) := σ ([],ch 4 p.1)
  let g (p : ℕ × ℕ) (b : ℕ) := σ ([(ch 4 p.1,b)],ch 3 p.2)
  have cf : Partrec f := hσ.comp ((Computable.const []).pair ((cc 4).comp Computable.fst))
  have cg : Partrec₂ g := hσ.comp <| (Computable.list_cons.comp ((((cc 4).comp (Computable.fst.comp Computable.fst)).pair Computable.snd)) (Computable.const [])).pair ((cc 3).comp (Computable.snd.comp Computable.fst))
  refine ⟨fun p => (f p).bind fun b => (g p b).map fun t => (b,t), cf.bind ?_,?_⟩
  · exact cg.map (((Computable.snd.comp Computable.fst).pair Computable.snd).to₂)
  intro u hu
  have hl : LegalChallenge clock A B [] (ch 4 u) := ⟨Set.mem_univ _,by simp,hu⟩
  obtain ⟨s,hs,hs'⟩ := (hw [] trivial).1 _ hl
  refine ⟨s,hs',fun v hv => ?_⟩
  have hf : Follows clock A B σ [(ch 4 u,s)] := ⟨trivial,hl,hs',hs⟩
  have hl' : LegalChallenge clock A B [(ch 4 u,s)] (ch 3 v) := ⟨Set.mem_univ _,by simp [clock,ch],hv⟩
  obtain ⟨t,ht,ht'⟩ := (hw _ hf).1 _ hl'
  have bh : BF A B 3 [(v,t),(u,s)] := bf_of hw 3 (h := [(ch 3 v,t),(ch 4 u,s)]) ⟨hf,hl',ht',ht⟩ (by simp [ch])
  exact ⟨t,ht',Part.mem_bind hs (Part.mem_map _ ht),gap_transfer bh,bh.1 (v,t) (by simp) (u,s) (by simp)⟩

lemma red_id (A : WO) : Red A A := ⟨fun x => Part.some x, Computable.id.partrec, fun u hu =>
  ⟨u,hu,fun v hv => ⟨v,hv,Part.mem_some _,Iff.rfl,Iff.rfl⟩⟩⟩
lemma red_comp {A B C : WO} (h : Red A B) (h' : Red B C) : Red A C := by
  obtain ⟨f,hf,H⟩ := h
  obtain ⟨g,hg,G⟩ := h'
  refine ⟨fun x => (f x).bind g, hf.bind ((hg.comp Computable.snd).to₂), ?_⟩
  intro u hu
  obtain ⟨s,hs,F⟩ := H u hu
  obtain ⟨p,hp,K⟩ := G s hs
  refine ⟨p,hp,fun v hv => ?_⟩
  obtain ⟨t,ht,ht',ht'',htl⟩ := F v hv
  obtain ⟨q,hq,hq',hq'',hql⟩ := K t ht
  exact ⟨q,hq,Part.mem_bind_iff.mpr ⟨_,ht',hq'⟩,ht''.trans hq'',htl.trans hql⟩
lemma minimum (C H : WO) (high : ∀ B, Red H B → orderType C < orderType B) :
    ∃ A, orderType C < orderType A ∧ Unsimplifiable clock A := by
  have gen : ∀ o : Ordinal, ∀ A : WO, orderType A = o → Red H A →
      ∃ A, orderType C < orderType A ∧ Unsimplifiable clock A := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro A ha hr
      by_cases hu : Unsimplifiable clock A
      · exact ⟨A,high A hr,hu⟩
      · obtain ⟨B,hb,hs⟩ := Classical.not_not.mp hu
        exact ih _ (ha ▸ hb) _ rfl (red_comp hr (from_game hs))
  exact gen _ _ rfl (red_id H)

open Nat.Partrec (Code)
def ev (e k : ℕ) : Prop := Code.evaln k.unpair.2 (Denumerable.ofNat Code e) (Nat.pair e k.unpair.1) = some 0
def clean (e n : ℕ) := ∀ k < n, ¬ev e k
def ix (k : ℕ) := k.unpair.1.unpair.1
def jx (k : ℕ) := k.unpair.1.unpair.2
abbrev block (x : ℕ) := x.unpair.1
abbrev body (x : ℕ) := x.unpair.2
abbrev idx (x : ℕ) := (body x).pred.unpair.1
abbrev tail (x : ℕ) := (body x).pred.unpair.2
abbrev st (x : ℕ) := (tail x).pred.unpair.1
def valid (C : WO) (x : ℕ) := body x = 0 ∨ idx x ∈ D C ∧
  ((tail x = 0 ∧ clean (block x) (idx x)) ∨
  (tail x ≠ 0 ∧ ev (block x) (st x) ∧ clean (block x) (st x) ∧ idx x = jx (st x)))
def cmp (C : WO) (x y : ℕ) := block x < block y ∨ block x = block y ∧ body x ≠ 0 ∧
  (body y = 0 ∨ R C (idx x) (idx y) ∨ idx x = idx y ∧ tail x ≠ 0 ∧ (tail y = 0 ∨ tail x < tail y))
section
variable {α β : Type} [Primcodable α] [Primcodable β]
lemma pccomp {f : α → β} {p : β → Prop} (h : ComputablePred p) (hf : Computable f) : ComputablePred fun a => p (f a) := by
  obtain ⟨d,hp⟩ := h
  exact ⟨fun a => d _,hp.comp hf⟩
lemma pcand {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∧ q a := by
  classical
  exact Computable.computablePred <| (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq (by simp)
lemma pcor {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∨ q a := by
  classical
  exact Computable.computablePred <| (Primrec.or.to_comp.comp hp.decide hq.decide).of_eq (by simp)
lemma pceq {f g : α → β} (hf : Computable f) (hg : Computable g) : ComputablePred fun a => f a = g a := pccomp (PrimrecPred.computablePred Primrec.eq) (hf.pair hg)
lemma pclt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : ComputablePred fun a => f a < g a := pccomp (PrimrecPred.computablePred Primrec.nat_lt) (hf.pair hg)
lemma cfleft {f : α → ℕ} (h : Computable f) : Computable fun a => (f a).unpair.1 := (Computable.fst.comp Computable.unpair).comp h
lemma cfright {f : α → ℕ} (h : Computable f) : Computable fun a => (f a).unpair.2 := (Computable.snd.comp Computable.unpair).comp h
lemma cfpred {f : α → ℕ} (h : Computable f) : Computable fun a => (f a).pred := Computable.pred.comp h
lemma pcev {e k : α → ℕ} (he : Computable e) (hk : Computable k) : ComputablePred fun a => ev (e a) (k a) := by
  exact pceq (Code.primrec_evaln.to_comp.comp <| ((cfright hk).pair ((Primrec.ofNat Code).to_comp.comp he)).pair (Primrec₂.natPair.to_comp.comp he (cfleft hk))) (Computable.const _)
lemma pcclean {e k : α → ℕ} (he : Computable e) (hk : Computable k) : ComputablePred fun a => clean (e a) (k a) := by
  classical
  let f (x n : ℕ) : Bool := Nat.rec true (fun j b => b && decide (¬ev x j)) n
  have hf : Computable₂ f := Computable.nat_rec Computable.snd (Computable.const true) ((Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd) ((pcev (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)).not.decide)).to₂)
  apply (pceq (hf.comp he hk) (Computable.const true)).of_eq
  intro a
  suffices ∀ n, f (e a) n = true ↔ clean (e a) n from this _
  intro n
  induction n with
  | zero => simp [f,clean]
  | succ n ih =>
    change (_ && _) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, ih]
    simp only [clean,Nat.lt_succ_iff_lt_or_eq]
    grind
lemma pcdom (C : WO) {f : α → ℕ} (h : Computable f) : ComputablePred fun a => f a ∈ D C := pccomp C.property.1 h
lemma pccmp (C : WO) {f g : α → ℕ} (h : Computable f) (h' : Computable g) : ComputablePred fun a => R C (f a) (g a) := pccomp C.property.2.1 (h.pair h')
lemma cb {f : α → ℕ} (h : Computable f) : Computable fun a => block (f a) := cfleft h
lemma cd {f : α → ℕ} (h : Computable f) : Computable fun a => body (f a) := cfright h
lemma ci {f : α → ℕ} (h : Computable f) : Computable fun a => idx (f a) := cfleft (cfpred (cd h))
lemma ct {f : α → ℕ} (h : Computable f) : Computable fun a => tail (f a) := cfright (cfpred (cd h))
lemma cs {f : α → ℕ} (h : Computable f) : Computable fun a => st (f a) := cfleft (cfpred (ct h))
end
lemma cv (C : WO) : ComputablePred (valid C) :=
  pcor (pceq (cd Computable.id) (Computable.const 0)) (pcand (pcdom C (ci Computable.id))
  (pcor (pcand (pceq (ct Computable.id) (Computable.const 0)) (pcclean (cb Computable.id) (ci Computable.id)))
    (pcand (pceq (ct Computable.id) (Computable.const 0)).not (pcand (pcev (cb Computable.id) (cs Computable.id)) (pcand (pcclean (cb Computable.id) (cs Computable.id)) (pceq (ci Computable.id) (cfright (cfleft (cs Computable.id)))))))))
lemma cr (C : WO) : ComputablePred (fun p : ℕ × ℕ => cmp C p.1 p.2) :=
  pcor (pclt (cb Computable.fst) (cb Computable.snd)) (pcand (pceq (cb Computable.fst) (cb Computable.snd)) (pcand (pceq (cd Computable.fst) (Computable.const 0)).not (pcor (pceq (cd Computable.snd) (Computable.const 0)) (pcor (pccmp C (ci Computable.fst) (ci Computable.snd)) (pcand (pceq (ci Computable.fst) (ci Computable.snd)) (pcand (pceq (ct Computable.fst) (Computable.const 0)).not (pcor (pceq (ct Computable.snd) (Computable.const 0)) (pclt (ct Computable.fst) (ct Computable.snd)))))))))

def anch (e : ℕ) := Nat.pair e 0
def node (e i t : ℕ) := Nat.pair e (Nat.pair i t).succ
lemma isAnch (x : ℕ) (h : body x = 0) : x = anch (block x) := by simp [anch, ← h]
lemma isNode (x : ℕ) (h : body x ≠ 0) : x = node (block x) (idx x) (tail x) := by
  simp [node,show body x - 1 + 1 = body x by omega]
lemma orderOK (C : WO) : IsWellOrder {x // valid C x} (fun x y => cmp C x y) := by
  classical
  letI : IsWellOrder _ (restrictedLT C.val) := C.property.2.2
  let Q := (D C × (ℕ ⊕ Unit)) ⊕ Unit
  let rr : Q → Q → Prop := Sum.Lex (Prod.Lex (restrictedLT C.val) (Sum.Lex (· < ·) emptyRelation)) emptyRelation
  let g (x : {x // valid C x}) : ℕ × Q := (block x, if h : body x = 0 then Sum.inr () else
    Sum.inl (⟨idx x, ((x.property.resolve_left h).1)⟩, if tail x = 0 then Sum.inr () else Sum.inl (tail x)))
  have GI {x y : {x // valid C x}} (h : g x = g y) : x = y := by
    have he := congrArg Prod.fst h
    have hd := congrArg Prod.snd h
    change block x = block y at he
    apply Subtype.ext
    by_cases hx : body x = 0 <;> by_cases hy : body y = 0
    · rw [isAnch x hx,isAnch y hy,he]
    · simp [g,hx,hy] at hd
    · simp [g,hx,hy] at hd
    · by_cases tx : tail x = 0 <;> by_cases ty : tail y = 0 <;> simp [g,hx,hy,tx,ty] at hd
      all_goals rw [isNode x hx,isNode y hy,he]; grind
  have GM {x y : {x // valid C x}} : Prod.Lex (· < ·) rr (g x) (g y) ↔ cmp C x y := by
    by_cases hx : body x = 0 <;> by_cases hy : body y = 0 <;> by_cases tx : tail x = 0 <;> by_cases ty : tail y = 0 <;>
      simp [g,rr,Prod.lex_def,hx,hy,tx,ty,cmp,restrictedLT,emptyRelation]
  let E : (fun x y : {x // valid C x} => cmp C x y) ↪r Prod.Lex (· < ·) rr := ⟨⟨g,fun _ _ h => GI h⟩,GM⟩
  exact E.isWellOrder

def build (C : WO) : WO := ⟨({x | valid C x},cmp C),cv C,cr C,orderOK C⟩
@[simp] lemma ba (e) : block (anch e) = e := by simp [block,anch]
@[simp] lemma da (e) : body (anch e) = 0 := by simp [body,anch]
@[simp] lemma bn (e i t) : block (node e i t) = e := by simp [block,node]
@[simp] lemma dn (e i t) : body (node e i t) ≠ 0 := by simp [body,node]
@[simp] lemma ni (e i t) : idx (node e i t) = i := by simp [idx,body,node]
@[simp] lemma nt (e i t) : tail (node e i t) = t := by simp [tail,body,node]
lemma ranks (C : WO) : ∃ f : ℕ → Ordinal.{0}, ∀ a ∈ D C, ∀ b ∈ D C, R C a b ↔ f a < f b := by
  classical
  letI : IsWellOrder _ (restrictedLT C.val) := C.property.2.2
  refine ⟨fun a => if h : a ∈ D C then Ordinal.typein (restrictedLT C.val) (⟨a,h⟩ : D C) else 0,?_⟩
  intro a ha b hb
  simp only [dif_pos ha, dif_pos hb,Ordinal.typein_lt_typein]; rfl
lemma gap_sep {B : WO} {x y s : ℕ} (hx : x ∈ D B) (hy : y ∈ D B) (hg : Gap B x s) (hn : ¬Gap B y s) : R B x y := by
  obtain ⟨f,H⟩ := ranks B
  obtain ⟨a,ha,xa,sa,W⟩ := hg
  by_contra hn'
  apply hn
  exact ⟨a,ha,(H _ hy _ ha).2 <| lt_of_le_of_lt (not_lt.mp (mt (H _ hx _ hy).2 hn')) ((H _ hx _ ha).1 xa),sa,W⟩
lemma noGapFin {H : WO} {u v : ℕ} (hu : u ∈ D H) (hv : v ∈ D H)
    (hfin : Set.Finite {z | z ∈ D H ∧ ¬R H z u ∧ R H z v}) : ¬Gap H u v := by
  obtain ⟨f,F⟩ := ranks H
  rintro ⟨a,ha,ua,va,W⟩
  let S : Set ℕ := {z | z ∈ D H ∧ ¬R H z u ∧ R H z a}
  have fin : S.Finite := hfin.subset fun z hz => ⟨hz.1,hz.2.1,(F _ hz.1 _ hv).2 <| lt_of_lt_of_le ((F _ hz.1 _ ha).1 hz.2.2) (not_lt.mp (mt (F _ hv _ ha).2 va))⟩
  have hn : S.Nonempty := ⟨u,hu,mt (F _ hu _ hu).1 (lt_irrefl _),ua⟩
  obtain ⟨z,hz,hmax⟩ := Set.exists_max_image S f fin hn
  obtain ⟨w,hw,zw,wa⟩ := W _ hz.1 hz.2.2
  have hz' := (F _ hz.1 _ hw).1 zw
  exact hz'.not_ge (hmax w ⟨hw, mt (F _ hw _ hu).1 (not_lt.mpr <| (not_lt.mp (mt (F _ hz.1 _ hu).2 hz.2.1)).trans hz'.le),wa⟩)
lemma clean_eq {e k l : ℕ} (ek : ev e k) (ck : clean e k) (el : ev e l) (cl : clean e l) : k = l := by
  rcases lt_trichotomy k l with h|h|h
  · exact (cl k h ek).elim
  · exact h
  · exact (ck l h el).elim
lemma cutAt {C H : WO} (hD : D H = {x | valid C x}) (hR : R H = cmp C) {e k : ℕ}
    (E : ev e k) (N : clean e k) (hj : jx k ∈ D C) (ltij : R C (ix k) (jx k)) :
    Gap H (node e (ix k) 0) (anch e) ∧ ¬Gap H (node e (jx k) 0) (anch e) := by
  have jle : jx k ≤ k := (Nat.unpair_right_le _).trans (Nat.unpair_left_le _)
  have vj : node e (jx k) 0 ∈ D H := by
    rw [hD]; change valid C _; simp [valid]; exact ⟨hj,fun n hn => N n (lt_of_lt_of_le hn jle)⟩
  have vtop : anch e ∈ D H := by rw [hD]; change valid C _; simp [valid]
  constructor
  · refine ⟨node e (jx k) 0,vj,?_,?_,?_⟩
    · simp [hR,cmp,ltij]
    · simp [hR,cmp]
    intro z hz hzj
    let t := (Nat.pair k (tail z)).succ
    have hbig : tail z < t := Nat.lt_succ_of_le (Nat.right_le_pair ..)
    refine ⟨node e (jx k) t,?_,?_,?_⟩
    · rw [hD]; change valid C _; simp [valid,st,t,E,N,hj]
    · simp [hR,cmp] at hzj ⊢
      tauto
    · simp [hR,cmp,t]
  · apply noGapFin vj vtop
    apply (((Set.finite_Iic k).image (fun i => node e i 0))).subset
    intro z hz
    have vz' : z ∈ D H := hz.1
    rw [hD] at vz'
    have vz : valid C z := vz'
    have hl := hz.2.1
    have hu := hz.2.2
    simp [hR,cmp] at hl
    simp [hR,cmp] at hu
    have be : block z = e := by omega
    have bz : body z ≠ 0 := by rcases hu with h|⟨_,h⟩; omega; exact h
    obtain ⟨hzC,hcases⟩ := vz.resolve_left bz
    rcases hcases with ⟨ht,hc⟩ | ⟨ht,es,ns,eq⟩
    · refine ⟨idx z,?_,?_⟩
      · change idx z ≤ k
        by_contra! h
        exact hc k h (be ▸ E)
      · simpa [be,ht] using (isNode z bz).symm
    · rw [be] at es ns
      have sk := clean_eq es ns E N
      exact False.elim (hz.2.1 (by simp [hR,cmp,be,bz,ht,eq,sk]))

def Bad (C B : WO) (f : (ℕ × ℕ) → Part (ℕ × ℕ)) (e i j : ℕ) :=
  ∃ p ∈ f (anch e,node e i 0), ∃ q ∈ f (anch e,node e j 0), i ∈ D C ∧ j ∈ D C ∧ R C i j ∧ ¬R B p.2 q.2
lemma adv (C B : WO) (f : (ℕ × ℕ) → Part (ℕ × ℕ)) (hf : Partrec f) :
  ∃ e, ∀ i j, (∃ t, ev e (Nat.pair (Nat.pair i j) t)) ↔ Bad C B f e i j := by
  classical
  let arg (e i : ℕ) := (anch e,node e i 0)
  let I (x : ℕ) := x.unpair.2.unpair.1
  let J (x : ℕ) := x.unpair.2.unpair.2
  let F (x : ℕ) := f (arg (block x) (I x))
  let G (x : ℕ) := f (arg (block x) (J x))
  let P (x : ℕ) (p q : ℕ × ℕ) := I x ∈ D C ∧ J x ∈ D C ∧ R C (I x) (J x) ∧ ¬R B p.2 q.2
  let Z (x : ℕ) := (F x).bind fun p => (G x).map fun q => if P x p q then 0 else 1
  have cb' : Computable block := Computable.fst.comp Computable.unpair
  have cd' : Computable body := Computable.snd.comp Computable.unpair
  have ci' : Computable I := cb'.comp cd'
  have cj' : Computable J := cd'.comp cd'
  have ca : Computable₂ arg := (Primrec₂.natPair.to_comp.comp Computable.fst (Computable.const 0)).pair (Primrec₂.natPair.to_comp.comp Computable.fst (Computable.succ.comp (Primrec₂.natPair.to_comp.comp Computable.snd (Computable.const 0))))
  have cF : Partrec F := hf.comp (ca.comp cb' ci')
  have cG : Partrec G := hf.comp (ca.comp cb' cj')
  let K (r : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) := P r.1.1 r.1.2 r.2
  have hK : Computable (fun r => decide (K r)) := by
    have x : Computable (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1) := Computable.fst.comp Computable.fst
    have b1 := C.property.1.decide.comp (ci'.comp x)
    have b2 := C.property.1.decide.comp (cj'.comp x)
    have b3 := C.property.2.1.decide.comp ((ci'.comp x).pair (cj'.comp x))
    have b4 := B.property.2.1.not.decide.comp (((Computable.snd.comp (Computable.snd.comp Computable.fst))).pair (Computable.snd.comp Computable.snd) : Computable (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => (r.1.2.2,r.2.2)))
    exact (Primrec.and.to_comp.comp b1 (Primrec.and.to_comp.comp b2 (Primrec.and.to_comp.comp b3 b4))).of_eq (by simp [K,P])
  have hZ : Partrec Z := cF.bind <| (cG.comp Computable.fst).map <| (hK.cond (Computable.const 0) (Computable.const 1)).to₂.of_eq (by simp [K,Bool.cond_decide])
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hZ)
  refine ⟨Encodable.encode c,fun i j => ?_⟩
  have h0 := Code.evaln_complete (c := c) (n := Nat.pair (Encodable.encode c) (Nat.pair i j)) (x := 0)
  simpa [ev, hc, Z, F, G, I, J, arg, P, block, Bad, Part.mem_bind_iff, Part.mem_map_iff, ite_eq_left_iff] using h0.symm
lemma larger {C H B : WO} (hd : D H = {x | valid C x}) (hr : R H = cmp C) (red : Red H B) : orderType C < orderType B := by
  classical
  obtain ⟨f,hf,rel⟩ := red
  obtain ⟨e,E⟩ := adv C B f hf
  obtain ⟨s,hs,rep⟩ := rel (anch e) (by rw [hd]; change valid C _; simp [valid])
  have nv : ∀ i ∈ D C, clean e i → node e i 0 ∈ D H := by
    intro i hi h; rw [hd]; change valid C _; simp [valid,hi,h]
  have no : ¬∃ k, ev e k := by
    intro h
    let k := Nat.find h
    have ek : ev e k := Nat.find_spec h
    have ck : clean e k := fun n hn => Nat.find_min h hn
    have b : Bad C B f e (ix k) (jx k) := (E _ _).mp ⟨k.unpair.2,by simpa only [ix,jx,Nat.pair_unpair] using ek⟩
    obtain ⟨p,hp,q,hq,h1,h2,ltij,hn⟩ := b
    have ile : ix k ≤ k := (Nat.unpair_left_le _).trans (Nat.unpair_left_le _)
    have jle : jx k ≤ k := (Nat.unpair_right_le _).trans (Nat.unpair_left_le _)
    obtain ⟨t,ht,hp',hg,_⟩ := rep _ (nv _ h1 (fun n hh => ck n (lt_of_lt_of_le hh ile)))
    obtain ⟨v,hv,hq',hg',_⟩ := rep _ (nv _ h2 (fun n hh => ck n (lt_of_lt_of_le hh jle)))
    obtain rfl := Part.mem_unique hp' hp
    obtain rfl := Part.mem_unique hq' hq
    have L := cutAt hd hr ek ck h2 ltij
    exact hn (gap_sep ht hv (hg.mp L.1) (mt hg'.mpr L.2))
  have N (i : ℕ) : clean e i := fun n _ h => no ⟨n,h⟩
  choose t ht hp hg hl using fun i : D C => rep _ (nv i i.property (N i))
  letI : IsWellOrder _ (restrictedLT B.val) := B.property.2.2
  letI : IsWellOrder _ (restrictedLT C.val) := C.property.2.2
  let top : D B := ⟨s,hs⟩
  let sub := Subrel (restrictedLT B.val) (fun x => restrictedLT B.val x top)
  let g (i : D C) : {x : D B // restrictedLT B.val x top} := ⟨⟨t i,ht i⟩,(hl i).1 (by simp [hr,cmp])⟩
  have em : restrictedLT C.val ↪r sub := RelEmbedding.ofMonotone g (by
    intro i j hij
    change R B (t i) (t j)
    by_contra hn
    have b : Bad C B f e i j := ⟨_,hp i,_,hp j,i.property,j.property,hij,hn⟩
    obtain ⟨w,hw⟩ := (E _ _).mpr b
    exact no ⟨_,hw⟩)
  exact em.ordinal_type_le.trans_lt (Ordinal.typein_lt_type _ top)
end MO349
open MO349

theorem OMA.solution : type_of% @OMA.S_mo_349186.main := by
  refine ⟨clock,fun C => minimum C (build C) (fun B h => ?_)⟩
  exact larger (H := build C) rfl rfl h