import OMAStatements.S_mo_180510

open CategoryTheory CategoryTheory.Limits
universe u v
namespace OMA.S_mo_180510

abbrev A := LowerSet (ULift.{u} ℕ)ᵒᵈ
abbrev L := LowerSet (ULift.{u} (Fin 2))
abbrev B := ℕ → L.{u}
abbrev C := Set PUnit.{u+1}
abbrev E := Set (ULift.{u} ℕ)

lemma enough (F G H I : Frm.{u}) (f : F ⟶ G) (g : F ⟶ H)
    (p : G ⟶ I) (q : H ⟶ I) (hf : IsRegularMono f) (hp : IsPushout f g p q)
    (hq : ¬ Mono q) :
    ¬ (∀ (X Y Z P : Locale.{u}) (f : X ⟶ Y) (g : Z ⟶ Y)
      (p : P ⟶ X) (q : P ⟶ Z), IsRegularEpi f → IsPullback p q f g → Epi q) := by
  intro h
  obtain ⟨⟨r⟩⟩ := hf
  have hr : IsRegularEpi f.op := ⟨⟨r.op⟩⟩
  exact hq ((op_epi_iff q).mp (h _ _ _ _ f.op g.op p.op q.op hr hp.op.flip))

noncomputable def lowPre {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    (k : α → β) (hk : Monotone k) : FrameHom (LowerSet β) (LowerSet α) where
  toFun s := ⟨k ⁻¹' (s : Set β), fun _ _ hab hb => s.lower (hk hab) hb⟩
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by
    apply LowerSet.ext
    ext a
    change k a ∈ sSup S ↔ a ∈ sSup ((fun s : LowerSet β => (⟨k ⁻¹' (s : Set β), _⟩ : LowerSet α)) '' S)
    simp [LowerSet.mem_sSup_iff]
    rfl

noncomputable def edge (n : ℕ) : FrameHom A.{u} L.{u} :=
  lowPre (fun i : ULift.{u} (Fin 2) => (show (ULift.{u} ℕ)ᵒᵈ from (⟨n + 1 - i.down.val⟩ : ULift.{u} ℕ))) (by
    intro a b h
    change a.down.val ≤ b.down.val at h
    change n + 1 - b.down.val ≤ n + 1 - a.down.val
    omega)

noncomputable def ins : FrameHom A.{u} B.{u} where
  toFun s n := edge n s
  map_inf' a b := by funext n; exact map_inf (edge n) a b
  map_top' := by funext n; exact map_top (edge n)
  map_sSup' S := by
    funext n
    change edge n (sSup S) = _
    rw [map_sSup, sSup_image, sSup_image]
    simp only [iSup_apply]

@[simp] lemma ins_mem (s : A.{u}) (n : ℕ) (i : Fin 2) :
    ULift.up i ∈ ins s n ↔ (show (ULift.{u} ℕ)ᵒᵈ from (⟨n + 1 - i.val⟩ : ULift.{u} ℕ)) ∈ s := Iff.rfl

noncomputable def evSets {α : Type u} (n : α → ℕ) (i : α → Fin 2) : FrameHom B.{u} (Set α) where
  toFun b := {x | ULift.up (i x) ∈ b (n x)}
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by
    ext x
    change ULift.up (i x) ∈ (⨆ b : S, (b : B) (n x)) ↔
      x ∈ ⋃₀ ((fun b : B => {z : α | ULift.up (i z) ∈ b (n z)}) '' S)
    simp [LowerSet.mem_iSup_iff]

noncomputable def leftEdge : FrameHom B.{u} E.{u} := evSets ULift.down (fun _ => 0)
noncomputable def rightEdge : FrameHom B.{u} E.{u} := evSets (fun x => x.down + 1) (fun _ => 1)

lemma ins_injective : Function.Injective (ins.{u} : A.{u} → B.{u}) := by
  intro a b h
  apply LowerSet.ext
  apply Set.ext
  intro x
  have hh := congrFun h x.down
  have he := congrArg (fun t : L.{u} => ((ULift.up (1 : Fin 2) : ULift.{u} (Fin 2)) ∈ t)) hh
  change ((show (ULift.{u} ℕ)ᵒᵈ from ULift.up (x.down + 1 - (1 : Fin 2).val)) ∈ a) =
    ((show (ULift.{u} ℕ)ᵒᵈ from ULift.up (x.down + 1 - (1 : Fin 2).val)) ∈ b) at he
  have hn : x.down + 1 - (1 : Fin 2).val = x.down := Nat.add_sub_cancel x.down 1
  rw [hn] at he
  exact Iff.of_eq he

lemma ins_range (b : B.{u}) (h : leftEdge b = rightEdge b) : ∃ a : A, ins a = b := by
  have he (n : ℕ) : ULift.up (0 : Fin 2) ∈ b n ↔ ULift.up (1 : Fin 2) ∈ b (n + 1) :=
    Set.ext_iff.mp h (ULift.up n)
  let a : A.{u} := ⟨{x | ULift.up (1 : Fin 2) ∈ b x.down}, by
    intro x y hxy hx
    change x.down ≤ y.down at hxy
    change ULift.up (1 : Fin 2) ∈ b x.down at hx
    change ULift.up (1 : Fin 2) ∈ b y.down
    exact Nat.le_induction hx (fun n hn ih => (he n).1 ((b n).lower (by decide) ih)) _ hxy⟩
  refine ⟨a, ?_⟩
  funext n
  apply LowerSet.ext
  ext ⟨i⟩
  change ULift.up i ∈ ins a n ↔ ULift.up i ∈ b n
  fin_cases i
  · exact (he n).symm
  · rfl

noncomputable def liftIns {T : Frm.{u}} (k : T ⟶ Frm.of B.{u})
    (h : ∀ x, leftEdge (k x) = rightEdge (k x)) : T ⟶ Frm.of A.{u} := by
  classical
  let l : T → A.{u} := fun x => (ins_range (k x) (h x)).choose
  have hl (x : T) : ins (l x) = k x := (ins_range (k x) (h x)).choose_spec
  apply Frm.ofHom
  refine ⟨⟨⟨l, ?_⟩, ?_⟩, ?_⟩
  · intro x y
    apply ins_injective
    simp [hl, map_inf k.hom]
  · apply ins_injective
    simp [hl, map_top k.hom]
  · intro S
    apply ins_injective
    change ins (l (sSup S)) = ins (sSup (l '' S))
    rw [hl, map_sSup ins, Set.image_image]
    change k.hom (sSup S) = _
    rw [map_sSup]
    congr 1
    exact Set.image_congr (fun x _ => (hl x).symm)

lemma regIns : IsRegularMono (Frm.ofHom ins.{u}) := by
  let f := Frm.ofHom ins.{u}
  let r := Frm.ofHom leftEdge.{u}
  let s := Frm.ofHom rightEdge.{u}
  have w : f ≫ r = f ≫ s := by
    apply Frm.ext
    intro x
    ext ⟨n⟩
    change ULift.up (0 : Fin 2) ∈ ins x n ↔ ULift.up (1 : Fin 2) ∈ ins x (n + 1)
    simp
  refine ⟨⟨⟨Frm.of E.{u}, r, s, w, ?_⟩⟩⟩
  apply Fork.IsLimit.mk'
  intro t
  have ht (x : t.pt) : leftEdge (t.ι x) = rightEdge (t.ι x) :=
    congrArg (fun k : t.pt ⟶ Frm.of E.{u} => k x) t.condition
  let l := liftIns t.ι ht
  have hl : l ≫ f = t.ι := by
    apply Frm.ext
    intro x
    exact (ins_range (t.ι x) (ht x)).choose_spec
  refine ⟨l, hl, ?_⟩
  intro m hm
  apply Frm.ext
  intro x
  apply ins_injective
  exact congrArg (fun k : t.pt ⟶ Frm.of B.{u} => k x) (hm.trans hl.symm)

noncomputable def hit : FrameHom A.{u} C.{u} where
  toFun a := fun _ => ∃ n : (ULift.{u} ℕ)ᵒᵈ, n ∈ a
  map_inf' a b := by
    ext x
    change (∃ n : (ULift.{u} ℕ)ᵒᵈ, n ∈ a ⊓ b) ↔
      (∃ n : (ULift.{u} ℕ)ᵒᵈ, n ∈ a) ∧ (∃ n : (ULift.{u} ℕ)ᵒᵈ, n ∈ b)
    simp only [LowerSet.mem_inf_iff]
    constructor
    · rintro ⟨n, ha, hb⟩
      exact ⟨⟨n, ha⟩, ⟨n, hb⟩⟩
    · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      let k : (ULift.{u} ℕ)ᵒᵈ := (⟨max m.down n.down⟩ : ULift.{u} ℕ)
      have hkm : k ≤ m := show m.down ≤ max m.down n.down from le_max_left _ _
      have hkn : k ≤ n := show n.down ≤ max m.down n.down from le_max_right _ _
      exact ⟨k, a.lower hkm hm, b.lower hkn hn⟩
  map_top' := by
    ext x
    change (∃ n : (ULift.{u} ℕ)ᵒᵈ, n ∈ (⊤ : A.{u})) ↔ True
    simp
  map_sSup' S := by
    ext x
    change (∃ n : (ULift.{u} ℕ)ᵒᵈ, n ∈ sSup S) ↔
      x ∈ ⋃₀ ((fun a : A => (fun _ => ∃ n : (ULift.{u} ℕ)ᵒᵈ, n ∈ a : C.{u})) '' S)
    simp only [LowerSet.mem_sSup_iff, Set.mem_sUnion]
    constructor
    · rintro ⟨n, a, ha, hn⟩
      exact ⟨_, ⟨a, ha, rfl⟩, ⟨n, hn⟩⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, hn⟩
      obtain ⟨n, hn⟩ := hn
      exact ⟨n, a, ha, hn⟩

noncomputable def tail (n : ℕ) : A.{u} := ⟨{a | n + 2 ≤ a.down}, by
  intro x y h ha
  change x.down ≤ y.down at h
  exact Nat.le_trans ha h⟩

lemma hit_tail (n : ℕ) : hit.{u} (tail n) = ⊤ := by
  apply Set.eq_univ_of_forall
  intro x
  refine ⟨(⟨n+2⟩ : ULift.{u} ℕ), ?_⟩
  change n + 2 ≤ n + 2
  rfl

noncomputable def piece (n : ℕ) : B.{u} := fun k => if k = n then ⊤ else ⊥

lemma piece_tail (n : ℕ) : piece.{u} n ⊓ ins (tail n) = ⊥ := by
  funext k
  change piece n k ⊓ ins (tail n) k = (⊥ : L.{u})
  by_cases hk : k = n
  · subst k
    have hn : piece.{u} n n = ⊤ := if_pos rfl
    rw [hn, top_inf_eq]
    apply LowerSet.ext
    ext ⟨i⟩
    change ULift.up i ∈ ins (tail n) n ↔ ULift.up i ∈ (⊥ : L.{u})
    rw [ins_mem]
    change (n + 2 ≤ n + 1 - i.val) ↔ False
    exact ⟨fun h => (Nat.not_succ_le_self (n + 1)) (Nat.le_trans h (Nat.sub_le _ _)), False.elim⟩
  · simp [piece, hk]

lemma piece_cover : (⨆ n, piece.{u} n) = ⊤ := by
  funext k
  rw [iSup_apply]
  apply top_unique
  exact le_iSup_of_le k (by simp [piece])

lemma collapse {T : Frm.{u}} (s : Frm.of B.{u} ⟶ T) (t : Frm.of C.{u} ⟶ T)
    (h : Frm.ofHom ins.{u} ≫ s = Frm.ofHom hit.{u} ≫ t) : (⊤ : T) = ⊥ := by
  have hs (n : ℕ) : s (ins (tail n)) = ⊤ := by
    have hh := congrArg (fun k : Frm.of A.{u} ⟶ T => k (tail n)) h
    change s (ins (tail n)) = t (hit (tail n)) at hh
    rw [hh, hit_tail]
    exact map_top t.hom
  have hb (n : ℕ) : s (piece n) = ⊥ := calc
    s (piece n) = s (piece n) ⊓ s (ins (tail n)) := by rw [hs, inf_top_eq]
    _ = s (piece n ⊓ ins (tail n)) := (map_inf s.hom _ _).symm
    _ = ⊥ := by rw [piece_tail]; exact map_bot s.hom
  calc
    ⊤ = s (⊤ : B) := (map_top s.hom).symm
    _ = s (⨆ n, piece n) := by rw [piece_cover]
    _ = ⊥ := by
      change s.hom (⨆ n, piece n) = _
      rw [map_iSup]
      simp [hb]

noncomputable def toTriv (T : Frm.{u}) : T ⟶ Frm.of PUnit.{u+1} :=
  Frm.ofHom ⟨⟨⟨fun _ => PUnit.unit, fun _ _ => Subsingleton.elim _ _⟩,
    Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

lemma pushTriv : IsPushout (Frm.ofHom ins.{u}) (Frm.ofHom hit.{u})
    (toTriv (Frm.of B.{u})) (toTriv (Frm.of C.{u})) := by
  apply IsPushout.mk'
  · exact Frm.ext (fun _ => Subsingleton.elim _ _)
  · intro T a b h₁ h₂
    apply Frm.ext
    intro x
    cases x
    exact congrArg (fun f : Frm.of C.{u} ⟶ T => f ⊤) h₂
  · intro T s t h
    have hh := collapse s t h
    have : Subsingleton T := ⟨fun a b => le_antisymm
      (le_top.trans (hh.le.trans bot_le)) (le_top.trans (hh.le.trans bot_le))⟩
    let l : Frm.of PUnit.{u+1} ⟶ T := Frm.ofHom
      ⟨⟨⟨fun _ => ⊤, fun _ _ => Subsingleton.elim _ _⟩, rfl⟩, fun _ => Subsingleton.elim _ _⟩
    exact ⟨l, Frm.ext (fun _ => Subsingleton.elim _ _), Frm.ext (fun _ => Subsingleton.elim _ _)⟩

lemma notMonoTriv : ¬ Mono (toTriv (Frm.of C.{u})) := by
  intro hm
  let l := Frm.ofHom (evSets (fun _ : PUnit.{u+1} => 0) (fun _ => 0))
  let r := Frm.ofHom (evSets (fun _ : PUnit.{u+1} => 0) (fun _ => 1))
  have h : l = r := (cancel_mono (toTriv (Frm.of C.{u}))).1
    (Frm.ext (fun _ => Subsingleton.elim _ _))
  let b : B.{u} := fun _ => ⟨Set.Iic (ULift.up (0 : Fin 2)), fun _ _ h₁ h₂ => le_trans h₁ h₂⟩
  have hb := Set.ext_iff.mp (congrArg (fun k : Frm.of B.{u} ⟶ Frm.of C.{u} => k b) h) PUnit.unit
  change (0 : Fin 2) ≤ 0 ↔ (1 : Fin 2) ≤ 0 at hb
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (hb.mp le_rfl)

end OMA.S_mo_180510

open OMA.S_mo_180510 in
theorem OMA.solution : type_of% @OMA.S_mo_180510.main := by
  exact enough _ _ _ _ _ _ _ _ regIns pushTriv notMonoTriv
