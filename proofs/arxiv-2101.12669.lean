import OMAStatements.S_arxiv_2101_12669

open OMA.S_arxiv_2101_12669 MeasureTheory Filter Set
open scoped ENNReal

namespace OMA

lemma dense_blocks {S : Set ℕ} (hS : upperBanachDensity S = 1) (L : ℕ) :
    ∃ k : ℕ, Ioc k (k + L) ⊆ S := by
  classical
  by_contra hh
  have h (k : ℕ) : ∃ i ∈ Ioc k (k+L), i ∉ S := Set.not_subset.mp (not_exists.mp hh k)
  have hL : 0 < L := by
    obtain ⟨i, hi, _⟩ := h 0
    have := hi.1; have := hi.2; omega
  have cardI (k n : ℕ) : (Ioc k (k+n)).ncard = n := by simp
  have small (k : ℕ) : (S ∩ Ioc k (k+L)).ncard < L := by
    obtain ⟨i, hi, hi'⟩ := h k
    calc
      _ < (Ioc k (k+L)).ncard := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun he => hi' (show i ∈ S from (show i ∈ S ∩ Ioc k (k+L) from he.symm ▸ hi).1)⟩) (Set.finite_Ioc _ _)
      _ = L := cardI k L
  have count (n : ℕ) : ∀ k : ℕ, (S ∩ Ioc k (k+n)).ncard * L + n ≤ n*L + L := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k
      by_cases hn : L ≤ n
      · have he : S ∩ Ioc k (k+n) = (S ∩ Ioc k (k+L)) ∪ (S ∩ Ioc (k+L) (k+L+(n-L))) := by
          apply Set.ext
          intro i
          change (i ∈ S ∧ k < i ∧ i ≤ k+n) ↔ ((i ∈ S ∧ k < i ∧ i ≤ k+L) ∨ (i ∈ S ∧ k+L < i ∧ i ≤ k+L+(n-L)))
          constructor
          · rintro ⟨hs, hki, hin⟩
            by_cases hki' : i ≤ k+L
            · exact Or.inl ⟨hs, hki, hki'⟩
            · exact Or.inr ⟨hs, by omega, by omega⟩
          · rintro (⟨hs, hki, hil⟩ | ⟨hs, hki, hil⟩) <;> exact ⟨hs, by omega, by omega⟩
        have hau := Set.ncard_union_le (S ∩ Ioc k (k+L)) (S ∩ Ioc (k+L) (k+L+(n-L)))
        rw [← he] at hau
        have hmul := Nat.mul_le_mul_right L hau
        rw [Nat.add_mul] at hmul
        have hh := ih (n-L) (by omega) (k+L)
        have hc' : ((S ∩ Ioc k (k+L)).ncard + 1) * L ≤ L * L := Nat.mul_le_mul_right L (small k)
        rw [Nat.add_mul, Nat.one_mul] at hc'
        have hn' : n * L = (n-L)*L + L*L := by rw [← Nat.add_mul, Nat.sub_add_cancel hn]
        omega
      · have hh : (S ∩ Ioc k (k+n)).ncard ≤ n := (Set.ncard_le_ncard inter_subset_right (Set.finite_Ioc k (k+n))).trans_eq (cardI k n)
        have hm := Nat.mul_le_mul_right L hh
        omega
  have bound (m : ℕ) (hm : 2*L ≤ m+1) (k : ℕ) :
      ((S ∩ Ioc k (k+(m+1))).ncard : ℝ) / ((m : ℝ) + 1) ≤ 1 - 1 / (2 * (L : ℝ)) := by
    have hc := count (m+1) k
    have hcc : ((S ∩ Ioc k (k+(m+1))).ncard : ℝ) * (L : ℝ) + ((m : ℝ)+1) ≤ ((m : ℝ)+1)*L + L := by exact_mod_cast hc
    have hh : 2*(L : ℝ) ≤ (m : ℝ)+1 := by exact_mod_cast hm
    have hLp : 0 < (L : ℝ) := by exact_mod_cast hL
    have hmp : 0 < (m : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hmp]
    apply le_of_mul_le_mul_right _ (show 0 < 2 * (L : ℝ) by positivity)
    have he : (1 - 1 / (2 * (L : ℝ))) * ((m : ℝ)+1) * (2 * (L : ℝ)) = ((m : ℝ)+1) * (2*(L : ℝ)) - ((m : ℝ)+1) := by field_simp
    rw [he]
    linarith
  have hb : ∀ᶠ m : ℕ in atTop, (⨆ k : ℕ, ((S ∩ Ioc k (k+(m+1))).ncard : ℝ) / ((m : ℝ)+1)) ≤ 1 - 1 / (2 * (L : ℝ)) :=
    (eventually_ge_atTop (2*L)).mono fun m hm => ciSup_le (bound m (by omega))
  have hf (m : ℕ) : 0 ≤ (⨆ k : ℕ, ((S ∩ Ioc k (k+(m+1))).ncard : ℝ) / ((m : ℝ)+1)) := by
    have bdd : BddAbove (range fun k : ℕ => ((S ∩ Ioc k (k+(m+1))).ncard : ℝ) / ((m : ℝ)+1)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      rw [div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast ((Set.ncard_le_ncard (s := S ∩ Ioc k (k+(m+1))) inter_subset_right (Set.finite_Ioc k (k+(m+1)))).trans_eq (cardI k (m+1)))
    exact (by positivity : 0 ≤ ((S ∩ Ioc 0 (0+(m+1))).ncard : ℝ) / ((m : ℝ)+1)).trans (le_ciSup bdd 0)
  have hl := Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop hf) hb
  change upperBanachDensity S ≤ _ at hl
  rw [hS] at hl
  have hp : 0 < 1 / (2 * (L : ℝ)) := by positivity
  linarith

variable {A : Type*}

def mov (t : ℤ) (x : ℤ → A) (i : ℤ) := x (i+t)
@[simp] lemma mov_zero (x : ℤ → A) : mov 0 x = x := by funext i; simp [mov]
lemma mov_add (s t : ℤ) (x : ℤ → A) : mov s (mov t x) = mov (s+t) x := by
  funext i; simp [mov, add_assoc]
lemma mov_translate (t : ℤ) : mov (-t) = (translate t : (ℤ → A) → _) := by
  funext x i
  simp [mov, translate, sub_eq_add_neg]
lemma mov_mem {X : Set (ℤ → A)} (hp : MapsTo (mov 1) X X) (hm : MapsTo (mov (-1)) X X)
    (t : ℤ) : MapsTo (mov t) X X := by
  intro x hx
  induction t using Int.induction_on with
  | zero => simpa
  | succ n hn => simpa only [mov_add, add_comm (1 : ℤ)] using hp hn
  | pred n hn => simpa only [mov_add, add_comm (-1 : ℤ), sub_eq_add_neg] using hm hn

def submov {X : Set (ℤ → A)} (hs : ∀ t : ℤ, MapsTo (mov t) X X) (t : ℤ) (x : X) : X := ⟨mov t x.val, hs t x.property⟩
lemma submov_add {X : Set (ℤ → A)} (hs : ∀ t : ℤ, MapsTo (mov t) X X) (s t : ℤ) (x : X) :
    submov hs s (submov hs t x) = submov hs (s+t) x := Subtype.ext (mov_add s t x.val)
@[simp] lemma submov_zero {X : Set (ℤ → A)} (hs : ∀ t : ℤ, MapsTo (mov t) X X) (x : X) :
    submov hs 0 x = x := Subtype.ext (mov_zero x.val)
lemma commute_all {X : Set (ℤ → A)} (hs : ∀ t : ℤ, MapsTo (mov t) X X) (e : X → X)
    (he : Function.Commute e (submov hs 1)) (t : ℤ) : Function.Commute e (submov hs t) := by
  have hm : Function.Commute e (submov hs (-1)) := by
    intro x
    have hh := he (submov hs (-1) x)
    rw [submov_add, show (1 : ℤ) + -1 = 0 by decide, submov_zero] at hh
    rw [hh, submov_add, show (-1 : ℤ) + 1 = 0 by decide, submov_zero]
  induction t using Int.induction_on with
  | zero => intro x; simp
  | succ n hn =>
    intro x
    rw [← submov_add, hn, he, submov_add]
  | pred n hn =>
    intro x
    rw [sub_eq_add_neg, ← submov_add, hn, hm, submov_add]

def block (x : ℤ → A) (i : ℤ) (n : ℕ) : List A := List.ofFn fun j : Fin n => x (i+j.val)
@[simp] lemma block_length (x : ℤ → A) (i : ℤ) (n : ℕ) : (block x i n).length = n := by simp [block]
lemma block_eq_iff (x y : ℤ → A) (i j : ℤ) (n : ℕ) :
    block x i n = block y j n ↔ ∀ k : ℕ, k < n → x (i+k) = y (j+k) := by
  constructor
  · intro h k hk
    have hh := List.getElem_of_eq h (i := k) (by simpa using hk)
    simpa [block] using hh
  · intro h
    apply List.ext_getElem
    · simp
    intro k hk _
    simpa [block] using h k (by simpa using hk)
lemma occurs_block_iff {X : Set (ℤ → A)} (hs : ∀ t : ℤ, MapsTo (mov t) X X) (x : ℤ → A) (i : ℤ) (n : ℕ) :
    WordOccurs X (block x i n) ↔ ∃ y ∈ X, EqOn x y (Ico i (i+n)) := by
  simp only [WordOccurs, block_length]
  constructor
  · rintro ⟨y, hy, j, hj⟩
    refine ⟨mov (j-i) y, hs _ hy, ?_⟩
    intro k hk
    have hk' : k ∈ Ico i (i+n) := hk
    let l : ℕ := (k-i).toNat
    have hl : (l : ℤ) = k-i := Int.toNat_of_nonneg (by have := hk'.1; omega)
    have he := (block_eq_iff y x j i n).mp hj l (by have := hk'.2; omega)
    unfold mov
    rw [hl] at he
    convert he.symm using 2 <;> omega
  · rintro ⟨y, hy, he⟩
    refine ⟨y, hy, i, (block_eq_iff y x i i n).mpr ?_⟩
    intro k hk
    exact (he (show i + (k : ℤ) ∈ Ico i (i+n) from ⟨by omega, by omega⟩)).symm
lemma infix_block {x : ℤ → A} {i : ℤ} {n : ℕ} {u : List A} (h : u.IsInfix (block x i n)) :
    ∃ j : ℤ, u = block x j u.length := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨i+a.length, ?_⟩
  apply List.ext_getElem
  · simp
  intro k hk _
  have hlo : a.length+k < (a ++ u ++ b).length := by simp; omega
  have hh := List.getElem_of_eq hab (i := a.length+k) hlo
  rw [List.getElem_append_left (by simp; omega)] at hh
  rw [List.getElem_append_right (by omega)] at hh
  simpa [block, add_assoc] using hh
lemma minimal_block {X : Set (ℤ → A)} {x : ℤ → A} {i : ℤ} {n : ℕ}
    (h : ¬WordOccurs X (block x i n)) :
    ∃ m ≤ n, ∃ j : ℤ, IsMinimalForbidden X (block x j m) := by
  classical
  let P := fun m : ℕ => ∃ j : ℤ, ¬WordOccurs X (block x j m)
  have hP : ∃ m, P m := ⟨n, i, h⟩
  obtain ⟨j, hj⟩ := Nat.find_spec hP
  refine ⟨Nat.find hP, Nat.find_min' hP ⟨i, h⟩, j, hj, ?_⟩
  intro u hu hlen
  obtain ⟨l, hl⟩ := infix_block hu
  by_contra hh
  exact Nat.find_min hP (by simpa using hlen) ⟨l, by simpa only [← hl]⟩
def cover (X : Set (ℤ → A)) (n : ℕ) : Set (ℤ → A) := {x | ∀ i : ℤ, WordOccurs X (block x i n)}
lemma cover_mono {X : Set (ℤ → A)} (hs : ∀ t : ℤ, MapsTo (mov t) X X) {m n : ℕ} (hm : m ≤ n) : cover X n ⊆ cover X m := by
  intro x hx i
  obtain ⟨y, hy, he⟩ := (occurs_block_iff hs x i n).mp (hx i)
  have hsub : Ico i (i+(m : ℤ)) ⊆ Ico i (i+(n : ℤ)) := Ico_subset_Ico_right (by omega)
  exact (occurs_block_iff hs x i m).mpr ⟨y, hy, he.mono hsub⟩
lemma cover_stable {X : Set (ℤ → A)} (hs : ∀ t : ℤ, MapsTo (mov t) X X) {k n : ℕ}
    (h : ∀ m ∈ Ioc k n, ¬∃ w : List A, w.length = m ∧ IsMinimalForbidden X w) : cover X k ⊆ cover X n := by
  intro x hx i
  by_contra hh
  obtain ⟨m, hm, j, hj⟩ := minimal_block hh
  have hkm : k < m := by
    by_contra! hkm
    exact hj.1 (cover_mono hs hkm hx j)
  exact h m ⟨hkm, hm⟩ ⟨block x j m, block_length _ _ _, hj⟩
lemma cover_agree {X : Set (ℤ → A)} (hs : ∀ t : ℤ, MapsTo (mov t) X X) {x : ℤ → A}
    {n : ℕ} (hx : x ∈ cover X n) {l u : ℤ} (hu : u < l+n) :
    ∃ y : X, EqOn x y.val (Icc l u) := by
  obtain ⟨y, hy, he⟩ := (occurs_block_iff hs x l n).mp (hx l)
  refine ⟨⟨y, hy⟩, ?_⟩
  intro j hj
  exact he (show j ∈ Ico l (l+n) from ⟨hj.1, hj.2.trans_lt hu⟩)

lemma cover_closed [TopologicalSpace A] [DiscreteTopology A] (X : Set (ℤ → A)) (n : ℕ) : IsClosed (cover X n) := by
  unfold cover
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  change IsClosed ((fun x : ℤ → A => fun j : Fin n => x (i+j.val)) ⁻¹' {f | WordOccurs X (List.ofFn f)})
  exact (isClosed_discrete _).preimage (continuous_pi fun j => continuous_apply _)

lemma cover_inter [TopologicalSpace A] {X : Set (ℤ → A)} (hc : IsClosed X) (hs : ∀ t : ℤ, MapsTo (mov t) X X) :
    (⋂ n, cover X n) = X := by
  ext x
  constructor
  · intro hx
    by_contra h
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hc.isOpen_compl x h
    let R := I.sup Int.natAbs
    have hx' := (mem_iInter.mp hx (2*R+1)) (- (R : ℤ))
    obtain ⟨y, hy, he⟩ := (occurs_block_iff hs x _ _).mp hx'
    apply hsub (a := y) _ hy
    intro i hi
    have hR : i.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) hi
    have hi' : i ∈ Ico (-(R : ℤ)) (-(R : ℤ) + ((2*R+1 : ℕ) : ℤ)) := ⟨by omega, by omega⟩
    rw [← he hi']
    exact (hu i hi).2
  · intro hx
    exact mem_iInter.mpr fun n i => ⟨x, hx, i, by simp [block]⟩

def per (Y : Set (ℤ → A)) (d : ℕ) : Set (ℤ → A) := {x ∈ Y | Function.Periodic x (d : ℤ)}
lemma periodic_mod {x : ℤ → A} {d : ℤ} (h : Function.Periodic x d) (i : ℤ) : x (i % d) = x i := by
  have hh := (h.int_mul (i / d)) (i % d)
  change x (i % d + (i / d) * d) = x (i % d) at hh
  rw [Int.emod_add_ediv_mul] at hh
  exact hh.symm
lemma perFinite [Finite A] (Y : Set (ℤ → A)) {d : ℕ} (hd : 0 < d) : (per Y d).Finite := by
  have hfin : Finite (per Y d) := by
    apply Finite.of_injective (fun x : per Y d => fun i : Fin d => x.val (i.val : ℤ))
    intro x y h
    apply Subtype.ext
    funext i
    let j : Fin d := ⟨(i % (d : ℤ)).toNat, by have := Int.emod_lt_of_pos i (show 0 < (d : ℤ) by omega); omega⟩
    have hj : (j.val : ℤ) = i % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hh := congrFun h j
    change x.val (j.val : ℤ) = y.val (j.val : ℤ) at hh
    rw [hj, periodic_mod x.property.2, periodic_mod y.property.2] at hh
    exact hh
  exact Set.toFinite _

lemma cover_periodic [Finite A] {X : Set (ℤ → A)} (hne : X.Nonempty) (n : ℕ) :
    ∃ d > 0, (per (cover X n) d).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, q, hpq, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun p : ℕ => fun j : Fin n => x ((p : ℤ)+j.val))
  wlog hlt : p < q generalizing p q
  · exact this q p (Ne.symm hpq) he.symm (by omega)
  let d := q-p
  have hd : 0 < d := by omega
  have hpd : (p : ℤ) + (d : ℤ) = q := by omega
  have key (m : ℕ) : m < d+n → x ((p : ℤ) + m) = x ((p : ℤ) + (m % d : ℕ)) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hh : m < d
      · rw [Nat.mod_eq_of_lt hh]
      · have hmd : m-d < n := by omega
        have ht := congrFun he (⟨m-d, hmd⟩ : Fin n)
        change x ((p : ℤ)+↑(m-d)) = x ((q : ℤ)+↑(m-d)) at ht
        have hr : (q : ℤ)+↑(m-d) = (p : ℤ)+m := by omega
        calc
          _ = x ((p : ℤ)+↑(m-d)) := hr ▸ ht.symm
          _ = _ := by rw [ih (m-d) (by omega) (by omega), ← Nat.mod_eq_sub_mod (by omega : d ≤ m)]
  let y : ℤ → A := fun i => x ((p : ℤ) + i % (d : ℤ))
  refine ⟨d, hd, y, ?_, ?_⟩
  · intro i
    let r : ℕ := (i % (d : ℤ)).toNat
    have hr : (r : ℤ) = i % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hrd : r < d := by have := Int.emod_lt_of_pos i (show 0 < (d : ℤ) by omega); omega
    refine ⟨x, hx, (p : ℤ)+r, ?_⟩
    rw [block_length]
    change block x ((p : ℤ)+r) n = block y i n
    apply (block_eq_iff _ _ _ _ _).mpr
    intro j hj
    have hj' := key (r+j) (by omega)
    push_cast at hj'
    have hm : (i+(j : ℤ)) % (d : ℤ) = ((r : ℤ) + j) % (d : ℤ) := by rw [hr, Int.emod_add_emod]
    simpa only [y, hm, add_assoc] using hj'
  · intro i
    simp [y]

lemma finite_window [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {X : Set (ℤ → A)} (hc : IsClosed X) (f : X → A) (hf : Continuous f) :
    ∃ r : ℕ, ∀ x y : X, EqOn x.val y.val (Icc (-(r : ℤ)) (r : ℤ)) → f x = f y := by
  classical
  let : CompactSpace X := isCompact_iff_compactSpace.mp hc.isCompact
  let bad : ℕ → Set (X × X) := fun r => {p | f p.1 ≠ f p.2 ∧ EqOn p.1.val p.2.val (Icc (-(r : ℤ)) (r : ℤ))}
  have hcl (r : ℕ) : IsClosed (bad r) := by
    change IsClosed ({p : X × X | f p.1 ≠ f p.2} ∩ {p : X × X | EqOn p.1.val p.2.val (Icc (-(r : ℤ)) (r : ℤ))})
    apply IsClosed.inter
    · exact (isClosed_discrete {p : A × A | p.1 ≠ p.2}).preimage ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))
    · rw [show {p : X × X | EqOn p.1.val p.2.val (Icc (-(r : ℤ)) (r : ℤ))} = ⋂ i : Icc (-(r : ℤ)) (r : ℤ), {p : X × X | p.1.val i = p.2.val i} by ext p; simp [EqOn]]
      refine isClosed_iInter fun i => isClosed_eq ?_ ?_
      · exact (continuous_apply i.val).comp (continuous_subtype_val.comp continuous_fst)
      · exact (continuous_apply i.val).comp (continuous_subtype_val.comp continuous_snd)
  by_contra! hn
  have hne (r : ℕ) : (bad r).Nonempty := by obtain ⟨x, y, hxy, hne⟩ := hn r; exact ⟨(x,y), hne, hxy⟩
  have hstep (r : ℕ) : bad (r+1) ⊆ bad r := by
    rintro ⟨x,y⟩ ⟨hn, he⟩
    exact ⟨hn, fun i hi => he (show i ∈ Icc (-(↑(r+1) : ℤ)) ↑(r+1) from ⟨by have := hi.1; omega, by have := hi.2; omega⟩)⟩
  obtain ⟨⟨x,y⟩, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed bad hstep hne (hcl 0).isCompact hcl
  have he : x = y := by
    apply Subtype.ext
    funext i
    exact ((mem_iInter.mp hp) i.natAbs).2 (show i ∈ Icc (-(i.natAbs : ℤ)) (i.natAbs : ℤ) from ⟨by omega, by omega⟩)
  exact ((mem_iInter.mp hp) 0).1 (congrArg f he)

def window (r : ℕ) (x : ℤ → A) (i : ℤ) (j : Fin (2*r+1)) := x (i-r+j.val)
lemma window_eq {r : ℕ} {x y : ℤ → A} {i : ℤ} :
    window r x i = window r y i ↔ EqOn x y (Icc (i-r) (i+r)) := by
  constructor
  · intro h j hj
    let k : Fin (2*r+1) := ⟨(j-(i-r)).toNat, by have := hj.1; have := hj.2; omega⟩
    have hk : i-r+(k.val : ℤ) = j := by dsimp [k]; have := hj.1; omega
    simpa only [window, hk] using congrFun h k
  · intro h
    funext j
    apply h
    exact ⟨by omega, by have := j.isLt; omega⟩

def code (r : ℕ) (f : (Fin (2*r+1) → A) → A) (x : ℤ → A) (i : ℤ) := f (window r x i)
lemma code_continuous [TopologicalSpace A] [DiscreteTopology A] (r : ℕ) (f : (Fin (2*r+1) → A) → A) :
    Continuous (code r f) := continuous_pi fun i => continuous_of_discreteTopology.comp (continuous_pi fun j => continuous_apply (i-r+j.val))
lemma code_local {r : ℕ} (f : (Fin (2*r+1) → A) → A) {x y : ℤ → A} {i : ℤ}
    (h : EqOn x y (Icc (i-r) (i+r))) : code r f x i = code r f y i := congrArg f (window_eq.mpr h)

lemma extend_code [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {X : Set (ℤ → A)} (hc : IsClosed X) (hne : X.Nonempty)
    (hs : ∀ t : ℤ, MapsTo (mov t) X X) (e : X → X) (hcont : Continuous e)
    (he : Function.Commute e (submov hs 1)) :
    ∃ (r : ℕ) (f : (Fin (2*r+1) → A) → A),
      ∀ x : X, code r f x.val = (e x).val := by
  classical
  obtain ⟨x0, _⟩ := hne
  let f0 : X → A := fun x => (e x).val 0
  obtain ⟨r, hr⟩ := finite_window hc f0 ((continuous_apply 0).comp (continuous_subtype_val.comp hcont))
  let f : (Fin (2*r+1) → A) → A := fun w => if h : ∃ x : X, window r x.val 0 = w then f0 h.choose else x0 0
  have hf (x : X) : f (window r x.val 0) = f0 x := by
    have h : ∃ y : X, window r y.val 0 = window r x.val 0 := ⟨x, rfl⟩
    simp only [f, dif_pos h]
    exact hr _ _ (by simpa using window_eq.mp h.choose_spec)
  refine ⟨r, f, fun x => ?_⟩
  funext i
  change f (window r x.val i) = _
  have hw : window r (submov hs i x).val 0 = window r x.val i := by
    funext j
    change x.val ((0 - (r : ℤ) + j.val)+i) = x.val (i-r+j.val)
    exact congrArg x.val (by omega)
  rw [← hw, hf]
  change (e (submov hs i x)).val 0 = _
  rw [commute_all hs e he i x]
  simp [submov, mov]

lemma finite_bij {B : Type*} {P : Set B} {f : B → B} (hfin : P.Finite) (hmaps : MapsTo f P P) (hinj : InjOn f P) : BijOn f P P := by
  refine ⟨hmaps, hinj, ?_⟩
  intro b hb
  obtain ⟨a, ha, he⟩ := Set.surj_on_of_inj_on_of_ncard_le (fun a _ => f a) (fun _ ha => hmaps ha) (fun _ _ ha ha' h => hinj ha ha' h) (le_refl P.ncard) hfin b hb
  exact ⟨a, ha, he.symm⟩

lemma code_perm [Finite A] {X : Set (ℤ → A)} {k n d r s : ℕ} (hd : 0 < d)
    (hs : ∀ t : ℤ, MapsTo (mov t) X X) (hcov : cover X k = cover X n) (hpad : k+2*(r+s)+1 ≤ n)
    (f : (Fin (2*r+1) → A) → A) (g : (Fin (2*s+1) → A) → A)
    (e : X ≃ X) (hf : ∀ y : X, code r f y.val = (e y).val)
    (hg : ∀ y : X, code s g y.val = (e.symm y).val) :
    BijOn (code r f) (per (cover X n) d) (per (cover X n) d) := by
  let P := per (cover X n) d
  have hmaps : MapsTo (code r f) P P := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [← hcov]
      intro i
      apply (occurs_block_iff hs _ i k).mpr
      obtain ⟨y, hy⟩ := cover_agree hs hx.1 (l := i-r) (u := i+(k : ℤ)+r) (by omega)
      refine ⟨(e y).val, (e y).property, ?_⟩
      intro j hj
      rw [← hf y]
      apply code_local
      intro l hl
      exact hy (show l ∈ Icc (i-(r : ℤ)) (i+(k : ℤ)+r) from ⟨by have := hl.1; have := hj.1; omega, by have := hl.2; have := hj.2; omega⟩)
    · intro i
      apply congrArg f
      funext j
      change x (i+(d : ℤ)-r+j.val) = x (i-r+j.val)
      rw [show i+(d : ℤ)-r+j.val = (i-r+j.val)+(d : ℤ) by omega]
      exact hx.2 _
  have hleft : ∀ x ∈ P, code s g (code r f x) = x := by
    intro x hx
    funext i
    obtain ⟨y, hy⟩ := cover_agree hs hx.1 (l := i-r-s) (u := i+r+s) (by omega)
    have hloc : code s g (code r f x) i = code s g (code r f y.val) i := by
      apply code_local
      intro j hj
      apply code_local
      intro l hl
      exact hy (show l ∈ Icc (i-(r : ℤ)-s) (i+(r : ℤ)+s) from ⟨by have := hl.1; have := hj.1; omega, by have := hl.2; have := hj.2; omega⟩)
    rw [hloc, hf y, hg (e y), e.symm_apply_apply]
    exact (hy (show i ∈ Icc (i-(r : ℤ)-s) (i+(r : ℤ)+s) from ⟨by omega, by omega⟩)).symm
  have hinj : InjOn (code r f) P := by
    intro x hx y hy h
    rw [← hleft x hx, ← hleft y hy, h]
  exact finite_bij (perFinite (cover X n) hd) hmaps hinj

section
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
lemma uniform_points [T1Space B] {S Y : Set B} (hfin : S.Finite) (hne : S.Nonempty) (hsub : S ⊆ Y) :
    ∃ μ : ProbabilityMeasure B, (μ : Measure B) Yᶜ = 0 ∧
      ∀ f : B → B, Measurable f → Set.BijOn f S S → Measure.map f (μ : Measure B) = (μ : Measure B) := by
  classical
  let : Fintype S := hfin.fintype
  let c : ℝ≥0∞ := (Fintype.card S : ℝ≥0∞)⁻¹
  let m : Measure B := c • ∑ a : S, Measure.dirac a.val
  have hc : (S.ncard : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hne.ncard_pos hfin).ne'
  refine ⟨⟨m, ⟨?_⟩⟩, ?_, ?_⟩
  · simp [m, c, Measure.finsetSum_apply, ENNReal.inv_mul_cancel hc]
  · change m Yᶜ = 0
    rw [show m Yᶜ = c * (∑ a : S, Measure.dirac a.val) Yᶜ by rfl, Measure.finsetSum_apply]
    suffices hzero : ∀ a : S, Measure.dirac a.val Yᶜ = 0 by simp [hzero]
    intro a
    simp [Measure.dirac_apply, hsub a.property]
  · intro f hf hb
    change Measure.map f m = m
    rw [Measure.map_smul, Measure.map_finset_sum hf.aemeasurable]
    simp only [Measure.map_dirac' hf]
    congr 1
    let e : S ≃ S := hb.equiv
    exact e.sum_comp (fun a : S => Measure.dirac a.val)

lemma support_transfer {X : Set B} (hc : IsClosed X) (μ : ProbabilityMeasure B) (hμ : (μ : Measure B) Xᶜ = 0) :
    letI : MeasurableSpace X := borel _
    ∃ ν : ProbabilityMeasure X, Measure.map (Subtype.val : X → B) (ν : Measure X) = (μ : Measure B) := by
  let : MeasurableSpace X := borel _
  let : BorelSpace X := ⟨rfl⟩
  have hmb : MeasurableEmbedding (Subtype.val : X → B) := hc.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hh := hmb.map_comap (μ : Measure B)
  rw [Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)] at hh
  refine ⟨⟨Measure.comap (Subtype.val : X → B) (μ : Measure B), ⟨?_⟩⟩, hh⟩
  simpa [Measure.map_apply hmb.measurable MeasurableSet.univ] using congrArg (fun m : Measure B => m univ) hh

lemma support_closed [T2Space B] [T2Space (ProbabilityMeasure B)] {Y : Set B} (hc : IsCompact Y) : IsClosed {μ : ProbabilityMeasure B | (μ : Measure B) Yᶜ = 0} := by
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hc
  have hm : MeasurableEmbedding (Subtype.val : Y → B) := hc.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
  have he : {μ : ProbabilityMeasure B | (μ : Measure B) Yᶜ = 0} = range (fun ν : ProbabilityMeasure Y => ν.map hm.measurable.aemeasurable) := by
    ext μ
    constructor
    · intro hμ
      obtain ⟨ν, hν⟩ := support_transfer hc.isClosed μ hμ
      exact ⟨ν, ProbabilityMeasure.toMeasure_injective hν⟩
    · rintro ⟨ν, rfl⟩
      change Measure.map (Subtype.val : Y → B) (ν : Measure Y) Yᶜ = 0
      rw [Measure.map_apply hm.measurable hc.isClosed.measurableSet.compl]
      rw [show (Subtype.val : Y → B) ⁻¹' Yᶜ = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun y hy => hy y.property]
      simp
  rw [he]
  exact (isCompact_range (ProbabilityMeasure.continuous_map (continuous_subtype_val : Continuous (Subtype.val : Y → B)))).isClosed
end

lemma tail_limit {B : Type*} [TopologicalSpace B] [CompactSpace B] (u : ℕ → B) :
    ∃ p : B, ∀ s : Set B, IsClosed s → (∀ᶠ n in atTop, u n ∈ s) → p ∈ s := by
  let t (n : ℕ) := closure (u '' Ici n)
  have hcl (n) : IsClosed (t n) := isClosed_closure
  have hne (n) : (t n).Nonempty := ⟨u n, subset_closure ⟨n, show n ∈ Ici n from Nat.le_refl n, rfl⟩⟩
  have hstep (n) : t (n+1) ⊆ t n := closure_mono (image_mono (Ici_subset_Ici.mpr (Nat.le_succ n)))
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hstep hne (hcl 0).isCompact hcl
  refine ⟨p, fun s hsc hs => ?_⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp hs
  apply closure_minimal _ hsc (mem_iInter.mp hp n)
  rintro _ ⟨i, hi, rfl⟩
  exact hn i hi

end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_12669.main := by
  classical
  intro A hA tA dA X hne hc hs ht hl
  dsimp only
  let : MeasurableSpace (ℤ → A) := borel _
  let : BorelSpace (ℤ → A) := ⟨rfl⟩
  let : MeasurableSpace X := borel _
  let : BorelSpace X := ⟨rfl⟩
  have hshift : ∀ t : ℤ, MapsTo (mov t) X X := mov_mem (by simpa only [← mov_translate, neg_neg] using hs) (by rwa [mov_translate])
  have hb (j : ℕ) : ∃ k : ℕ, cover X k = cover X (k+(j+1)) := by
    obtain ⟨k, hk⟩ := dense_blocks hl (j+1)
    exact ⟨k, (cover_stable hshift (fun m hm => (hk hm).2)).antisymm (cover_mono hshift (by omega))⟩
  choose k hk using hb
  let n (j : ℕ) := k j + (j+1)
  have hn (j : ℕ) : j ≤ n j := by dsimp [n]; omega
  choose d hd hp using fun j : ℕ => cover_periodic hne (n j)
  have hμ (j : ℕ) : ∃ μ : ProbabilityMeasure (ℤ → A), (μ : Measure (ℤ → A)) (cover X (n j))ᶜ = 0 ∧
      ∀ f : (ℤ → A) → (ℤ → A), Measurable f → BijOn f (per (cover X (n j)) (d j)) (per (cover X (n j)) (d j)) →
        Measure.map f (μ : Measure (ℤ → A)) = (μ : Measure (ℤ → A)) :=
    uniform_points (perFinite _ (hd j)) (hp j) (fun _ hy => hy.1)
  choose μ hμs hμi using hμ
  obtain ⟨p, hp⟩ := tail_limit μ
  have hps (m : ℕ) : (p : Measure (ℤ → A)) (cover X m)ᶜ = 0 := by
    apply hp {q | (q : Measure (ℤ → A)) (cover X m)ᶜ = 0} (support_closed (cover_closed X m).isCompact)
    filter_upwards [eventually_ge_atTop m] with j hj
    exact measure_mono_null (compl_subset_compl.mpr (cover_mono hshift (hj.trans (hn j)))) (hμs j)
  have hpX : (p : Measure (ℤ → A)) Xᶜ = 0 := by
    rw [← cover_inter hc hshift, compl_iInter]
    exact measure_iUnion_null hps
  obtain ⟨ν, hν⟩ := support_transfer hc p hpX
  refine ⟨ν, ?_⟩
  intro e he
  have he' : Function.Commute (e : X → X) (submov hshift 1) := by
    have h : submov hshift 1 = Set.MapsTo.restrict (translate (-1 : ℤ)) X X hs := by
      funext x
      apply Subtype.ext
      exact congrFun (by simpa only [neg_neg] using (mov_translate (A := A) (-1))) x.val
    rwa [h]
  have hei : Function.Commute (e.symm : X → X) (submov hshift 1) := by
    intro x
    apply e.injective
    simpa only [Homeomorph.apply_symm_apply] using (he' (e.symm x)).symm
  obtain ⟨r, f, hf⟩ := extend_code hc hne hshift e e.continuous he'
  obtain ⟨s, g, hg⟩ := extend_code hc hne hshift e.symm e.symm.continuous hei
  have hF := code_continuous r f
  have hinv : p.map hF.measurable.aemeasurable = p := by
    apply hp {q | q.map hF.measurable.aemeasurable = q} (isClosed_eq (ProbabilityMeasure.continuous_map hF) continuous_id)
    filter_upwards [eventually_ge_atTop (2*(r+s))] with j hj
    apply ProbabilityMeasure.toMeasure_injective
    have hpad : k j + 2*(r+s)+1 ≤ n j := by change k j + 2*(r+s)+1 ≤ k j + (j+1); omega
    exact hμi j _ hF.measurable (code_perm (hd j) hshift (hk j) hpad f g e.toEquiv hf hg)
  have hmb : MeasurableEmbedding (Subtype.val : X → (ℤ → A)) := hc.isClosedEmbedding_subtypeVal.measurableEmbedding
  apply hmb.map_injective
  rw [Measure.map_map hmb.measurable e.continuous.measurable, hν, show (Subtype.val : X → (ℤ → A)) ∘ e = code r f ∘ Subtype.val from funext fun x => (hf x).symm,
    ← Measure.map_map hF.measurable hmb.measurable, hν]
  exact congrArg ProbabilityMeasure.toMeasure hinv
