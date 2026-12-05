import OMAStatements.S_arxiv_2001_08315

open OMA.S_arxiv_2001_08315
open Finset BigOperators
open scoped Pointwise Classical
namespace OMAWork

def gaps (S : AddSubmonoid ℕ) : Set ℕ := {n | n ∉ S}
noncomputable def genus (S : AddSubmonoid ℕ) : ℕ := (gaps S).ncard

def IsHyperelliptic (p γ : ℕ) (S : AddSubmonoid ℕ) : Prop :=
  (gaps S).Finite ∧ ({n : ℕ | 0 < n ∧ n ≤ 2*γ*p ∧ n ∈ S}).ncard = γ ∧
  (∀ n : ℕ, n ∈ {n : ℕ | 0 < n ∧ n ≤ 2*γ*p ∧ n ∈ S} → p ∣ n) ∧
  2*γ*p ∈ S ∧ (2*γ+1)*p ∈ S

lemma hyper_iff (p γ : ℕ) (S : AddSubmonoid ℕ) (hf : (gaps S).Finite) :
    hyperelliptic S p γ ↔ IsHyperelliptic p γ S := by
  classical
  have he : ({n : ℕ | 0 < n ∧ n ≤ 2*γ*p ∧ n ∈ S}) = ↑((Icc 1 (2*γ*p)).filter fun n => n ∈ S) := by
    ext n
    simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero, and_assoc]
  unfold hyperelliptic IsHyperelliptic
  rw [he, Set.ncard_coe_finset]
  simp [hf]

lemma twice_indices (k : ℕ) : 2 * (∑ i ∈ range k, (i : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, Nat.cast_succ]; linarith only [ih]
lemma sumFin {p : ℕ} (f : ℕ → ℤ) : (∑ i : Fin p, f i.val) = ∑ i ∈ range p, f i := Fin.sum_univ_eq_sum_range f p

lemma arithmetic_extreme (n : ℕ) (a : ℕ → ℤ) (u : ℤ) (hu : 0 < u)
    (h0 : a 0 = 0) (hm : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    (ha : ∀ i j, i + j < n → a (i+j) ≤ a i + a j)
    (hs : (∑ i ∈ range n, a i) = ∑ i ∈ range n, (i : ℤ)*u) :
    (∀ i < n, a i = (i : ℤ)*u) ∨
    u ≤ (∑ i ∈ range n, ((i : ℤ)*u)^2) - ∑ i ∈ range n, (a i)^2 := by
  let B (k : ℕ) := ∑ i ∈ range k, (i : ℤ)*u
  let D (k : ℕ) := (∑ i ∈ range k, a i) - B k
  have bform (k : ℕ) : 2 * B k = (k : ℤ)*((k : ℤ)-1)*u := by
    dsimp [B]
    rw [← sum_mul, ← mul_assoc, twice_indices]
  have ds (k : ℕ) : D (k+1) = D k + (a k - (k : ℤ)*u) := by
    simp only [D, B, sum_range_succ]; ring
  have d0 : D 0 = 0 := by simp [D, B]
  have dn : D n = 0 := sub_eq_zero.mpr hs
  have step (k : ℕ) (hk : k < n) : ((k : ℤ)-1) * D (k+1) ≤ ((k : ℤ)+1) * D k := by
    have hpair : (∑ i ∈ range (k+1), a k) ≤ ∑ i ∈ range (k+1), (a i + a (k-i)) := by
      apply sum_le_sum
      intro i hi
      have h : i + (k-i) = k := by simp at hi; omega
      have hh := ha i (k-i) (by omega)
      rwa [h] at hh
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hpair
    have hreflect : (∑ i ∈ range (k+1), a (k-i)) = ∑ i ∈ range (k+1), a i := by
      simpa using (Finset.sum_range_reflect a (k+1))
    rw [hreflect, sum_range_succ, Nat.cast_add, Nat.cast_one] at hpair
    have hb : ((k : ℤ)-1) * B (k+1) = ((k : ℤ)+1) * B k := by
      have h1 := bform k
      have h2 := bform (k+1)
      push_cast at h2
      nlinarith only [congrArg (fun x : ℤ => (-(k : ℤ)-1)*x) h1, congrArg (fun x : ℤ => ((k : ℤ)-1)*x) h2]
    calc
      _ = ((k : ℤ)-1) * ((∑ i ∈ range k, a i) + a k) - ((k : ℤ)-1) * B (k+1) := by
        simp only [D, sum_range_succ]; ring
      _ ≤ ((k : ℤ)+1) * (∑ i ∈ range k, a i) - ((k : ℤ)+1) * B k := by
        rw [hb]; linarith only [hpair]
      _ = _ := by simp only [D]; ring
  have hd (k : ℕ) (hk : k ≤ n) : 0 ≤ D k := by
    by_contra! h
    have hk2 : 2 ≤ k := by
      by_contra! hh
      interval_cases k
      · omega
      · rw [show 1 = 0+1 by rfl, ds, d0, h0] at h; simp at h
    have negs (j : ℕ) (hj : k ≤ j) (hjn : j ≤ n) : D j < 0 := by
      induction j, hj using Nat.le_induction with
      | base => exact h
      | succ j hj ih =>
        have hz := step j (by omega)
        have hneg := mul_neg_of_pos_of_neg (show 0 < (j : ℤ)+1 by positivity) (ih (by omega))
        by_contra! hh
        have hpos := mul_nonneg (show 0 ≤ (j : ℤ)-1 by omega) hh
        linarith only [hz,hneg,hpos]
    have := negs n hk le_rfl
    omega
  let R (i : ℕ) := a i + (i : ℤ)*u
  have telesc (k : ℕ) :
      (∑ i ∈ range k, (((i : ℤ)*u)^2 - (a i)^2)) =
      (∑ i ∈ range k, D (i+1)*(R (i+1)-R i)) - D k * R k := by
    induction k with
    | zero => simp [d0]
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, ih, ds k]
      dsimp [R]
      ring
  by_cases he : ∀ i < n, a i = (i : ℤ)*u
  · exact Or.inl he
  · right
    have hx : ∃ i < n, 0 < D (i+1) := by
      by_contra! hh
      apply he
      intro i hi
      have h1 : D i = 0 := by
        cases i with
        | zero => exact d0
        | succ i => exact le_antisymm (hh i (by omega)) (hd _ (by omega))
      have h2 : D (i+1) = 0 := le_antisymm (hh i hi) (hd _ (by omega))
      linarith only [ds i, h1, h2]
    rw [← sum_sub_distrib, telesc, dn, zero_mul, sub_zero]
    obtain ⟨i, hi, hp⟩ := hx
    have hin : i+1 < n := by
      by_contra! h
      have heq : i+1 = n := by omega
      rw [heq,dn] at hp
      omega
    have hincr (j : ℕ) (hj : j+1 < n) : u ≤ R (j+1)-R j := by
      have := hm j (j+1) (by omega) hj
      dsimp [R]; linarith
    refine le_trans ?_ (single_le_sum (f := fun j => D (j+1)*(R (j+1)-R j)) ?_ (mem_range.mpr hi))
    · nlinarith [mul_le_mul_of_nonneg_left (hincr i hin) (hd (i+1) (by omega)), mul_le_mul_of_nonneg_right (show 1 ≤ D (i+1) by omega) hu.le]
    · intro j hj
      have hj' := mem_range.mp hj
      by_cases h : j+1 < n
      · exact mul_nonneg (hd _ (by omega)) (hu.le.trans (hincr j h))
      · have : j+1 = n := by omega
        rw [this, dn, zero_mul]

lemma exists_out (s : Finset ℕ) : ∃ n, n ∉ s := by
  refine ⟨s.sup id + 1, fun h => ?_⟩
  have : s.sup id + 1 ≤ s.sup id := le_sup (f := id) h
  omega
noncomputable def cut (s : Finset ℕ) : ℕ := Nat.find (exists_out s)
lemma cut_out (s : Finset ℕ) : cut s ∉ s := Nat.find_spec (exists_out s)
lemma cut_sub (s : Finset ℕ) : range (cut s) ⊆ s := by
  intro i hi
  by_contra h
  have := Nat.find_min' (exists_out s) h
  change cut s ≤ i at this
  simp at hi
  omega
lemma cut_le (s : Finset ℕ) : cut s ≤ s.card := by simpa using card_le_card (cut_sub s)
lemma cut_pack (s : Finset ℕ) (h : s.card ≤ cut s) : s = range s.card := by
  have he := le_antisymm h (cut_le s)
  exact (eq_of_subset_of_card_le (cut_sub s) (by simpa)).symm.trans (congrArg range he.symm)
lemma shift_card (s t : Finset ℕ) (d : ℕ) (h : ∀ k, d + k ∈ s → k ∈ t) : s.card ≤ d + t.card := by
  let e : ℕ ↪ ℕ := ⟨fun k => d+k, by intro i j hh; change d+i = d+j at hh; omega⟩
  have hsub : s ⊆ range d ∪ t.map e := by
    intro n hn
    by_cases hh : n < d
    · exact mem_union_left _ (mem_range.mpr hh)
    · apply mem_union_right
      have he : d + (n-d) = n := by omega
      exact mem_map.mpr ⟨n-d, h _ (by rwa [he]), he⟩
  exact (card_le_card hsub).trans (by simpa using (card_union_le (s := range d) (t := t.map e)))
lemma sum_pack_bound (s : Finset ℕ) (b : ℕ) (hb : s ⊆ range (cut s+b)) :
    (∑ k ∈ s, (k : ℤ)) ≤ (∑ k ∈ range s.card, (k : ℤ)) + (b : ℤ)^2 := by
  let m := cut s
  have hm : range m ⊆ s := cut_sub s
  have hc : m ≤ s.card := cut_le s
  have hcb : s.card ≤ m+b := by simpa using card_le_card hb
  have su := sum_sdiff (f := fun k : ℕ => (k : ℤ)) hm
  have sv := sum_sdiff (f := fun k : ℕ => (k : ℤ)) (range_mono hc)
  have h1 : (∑ k ∈ s \ range m, (k : ℤ)) ≤ ((s.card : ℤ)-m)*((m : ℤ)+b) := by
    calc
      _ ≤ ∑ _k ∈ s \ range m, ((m : ℤ)+b) := by
        apply sum_le_sum
        intro k hk
        have := mem_range.mp (hb (mem_sdiff.mp hk).1)
        change k < m+b at this
        omega
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hm, card_range, Nat.cast_sub hc]
  have h2 : ((s.card : ℤ)-m)*m ≤ ∑ k ∈ range s.card \ range m, (k : ℤ) := by
    calc
      _ = ∑ _k ∈ range s.card \ range m, (m : ℤ) := by
        rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset (range_mono hc), card_range, card_range, Nat.cast_sub hc]
      _ ≤ _ := by
        apply sum_le_sum
        intro k hk
        have := (mem_sdiff.mp hk).2
        simp only [mem_range, not_lt] at this
        exact_mod_cast this
  have hh := mul_le_mul_of_nonneg_right (show (s.card : ℤ) - m ≤ b by omega) (show (0 : ℤ) ≤ b by positivity)
  linarith only [h1,h2,hh,su,sv]

lemma npos (p : ℕ) [NeZero p] : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
def pack {p : ℕ} (r : ZMod p) (k : ℕ) : ℕ := r.val + p*k
lemma pack_inj {p : ℕ} [NeZero p] (r : ZMod p) : Function.Injective (pack r) := by
  intro k l h
  exact Nat.eq_of_mul_eq_mul_left (npos p) (Nat.add_left_cancel h)
lemma pack_le {p : ℕ} [NeZero p] (r : ZMod p) (k l : ℕ) : pack r k ≤ pack r l ↔ k ≤ l := by
  simp only [pack, Nat.add_le_add_iff_left]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (npos p), Nat.mul_le_mul_left p⟩
@[simp] lemma cast_pack {p : ℕ} [NeZero p] (r : ZMod p) (k : ℕ) : (pack r k : ZMod p) = r := by simp [pack]
lemma pack_div {p : ℕ} [NeZero p] (r : ZMod p) (k : ℕ) : pack r k / p = k := by
  simp [pack, Nat.add_mul_div_left _ _ (npos p), Nat.div_eq_of_lt r.val_lt]
lemma pack_decode {p : ℕ} [NeZero p] (n : ℕ) : pack (n : ZMod p) (n/p) = n := by
  simp only [pack, ZMod.val_natCast]
  exact Nat.mod_add_div n p
noncomputable def fiber {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite) (r : ZMod p) : Finset ℕ :=
  hf.toFinset.preimage (pack r) (pack_inj r).injOn
@[simp] lemma mem_fiber {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite) (r : ZMod p) (k : ℕ) :
    k ∈ fiber hf r ↔ pack r k ∉ S := by simp [fiber, gaps]
lemma fiber_sum {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite)
    {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ n ∈ hf.toFinset, f n = ∑ r : ZMod p, ∑ k ∈ fiber hf r, f (pack r k) := by
  classical
  rw [sum_sigma']
  apply sum_bij (fun (n : ℕ) _ => (⟨(n : ZMod p), n/p⟩ : Sigma (fun _ : ZMod p => ℕ)))
  · intro n hn
    simp [pack_decode, gaps] at hn ⊢
    exact hn
  · intro a ha b hb h
    have he : pack (a : ZMod p) (a/p) = pack (b : ZMod p) (b/p) := congrArg (fun q : Sigma (fun _ : ZMod p => ℕ) => pack q.1 q.2) h
    simpa only [pack_decode] using he
  · rintro ⟨r,k⟩ hk
    simp only [mem_sigma, mem_univ, true_and, mem_fiber] at hk
    refine ⟨pack r k, by simpa [gaps] using hk, ?_⟩
    simp [pack_div]
  · intro n hn
    rw [pack_decode]
lemma fiber_genus {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite) :
    genus S = ∑ r : ZMod p, (fiber hf r).card := by
  have he := fiber_sum (p := p) hf (fun _ => (1 : ℕ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at he
  exact (Set.ncard_eq_toFinset_card _ hf).trans he
noncomputable def level {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite) (r : ZMod p) : ℕ :=
  if r = 0 then 0 else pack r (fiber hf r).card
lemma level_cast {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite) (r : ZMod p) :
    (level hf r : ZMod p) = r := by by_cases h : r = 0 <;> simp [level,h]
lemma level_shift {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite) {r t : ZMod p} {m : ℕ}
    (ht : t ≠ 0) (ht' : r+t ≠ 0) (hm : pack r m ∈ S) :
    level hf (r+t) ≤ pack r m + level hf t := by
  let c := (r.val + t.val)/p
  have hc : (r+t).val + p*c = r.val+t.val := by
    simpa only [pack, Nat.cast_add, ZMod.natCast_zmod_val] using pack_decode (p := p) (r.val+t.val)
  have he (k : ℕ) : pack (r+t) ((c+m)+k) = pack r m + pack t k := by
    dsimp only [pack]; linarith only [hc, Nat.mul_add p (c+m) k, Nat.mul_add p c m]
  have hh : (fiber hf (r+t)).card ≤ (c+m) + (fiber hf t).card := by
    apply shift_card
    intro k hk
    simp only [mem_fiber, he] at hk ⊢
    exact fun h => hk (S.add_mem hm h)
  simp only [level, if_neg ht, if_neg ht']
  rw [← he]
  exact (pack_le _ _ _).mpr hh
lemma level_subadd {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite) (r t : ZMod p) :
    level hf (r+t) ≤ level hf r + level hf t := by
  by_cases hr : r = 0
  · simp [hr,level]
  by_cases ht : t = 0
  · simp [ht,level]
  by_cases hh : r+t = 0
  · simp [hh,level]
  have hm : pack r (cut (fiber hf r)) ∈ S := by simpa using (cut_out (fiber hf r))
  apply (level_shift hf ht hh hm).trans
  apply Nat.add_le_add_right
  rw [level,if_neg hr,pack_le]
  exact cut_le _

lemma sorted_subadd {p : ℕ} (hp : p.Prime) [NeZero p] (L : ZMod p → ℕ)
    (hi : Function.Injective L) (hs : ∀ r t, L (r+t) ≤ L r + L t)
    (e : Fin p ↪o ℕ) (he : (univ : Finset (Fin p)).map e.toEmbedding = univ.image L)
    (i j : ℕ) (hij : i+j < p) :
    e ⟨i+j,hij⟩ ≤ e ⟨i,by omega⟩ + e ⟨j,by omega⟩ := by
  classical
  let A (k : Fin p) := (univ : Finset (ZMod p)).filter (fun r => L r ≤ e k)
  have hc (k : Fin p) : (A k).card = k.val+1 := by
    let B := (univ : Finset (Fin p)).filter (fun l => l ≤ k)
    have hB : B = Iic k := by ext l; simp [B]
    have hbe : B.map e.toEmbedding = (A k).image L := by
      ext x
      simp only [B,A,mem_map,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨l, hl, rfl⟩
        have hx : e l ∈ univ.image L := by rw [← he]; exact mem_map.mpr ⟨l,mem_univ _,rfl⟩
        obtain ⟨r,_,hr⟩ := mem_image.mp hx
        exact ⟨r, hr ▸ e.monotone hl, hr⟩
      · rintro ⟨r, hr, rfl⟩
        have hx : L r ∈ (univ : Finset (Fin p)).map e.toEmbedding := by rw [he]; exact mem_image_of_mem _ (mem_univ _)
        obtain ⟨l,_,hl⟩ := mem_map.mp hx
        exact ⟨l, e.le_iff_le.mp (hl ▸ hr), hl⟩
    have hh := congrArg Finset.card hbe
    rw [card_map, card_image_of_injective _ hi, hB, Fin.card_Iic] at hh
    exact hh.symm
  let I : Fin p := ⟨i,by omega⟩
  let J : Fin p := ⟨j,by omega⟩
  let K : Fin p := ⟨i+j,hij⟩
  have hcd := ZMod.cauchy_davenport hp (card_pos.mp (by rw [hc]; omega : 0 < (A I).card)) (card_pos.mp (by rw [hc]; omega : 0 < (A J).card))
  rw [hc,hc] at hcd
  have hcd' : i+j+1 ≤ (A I + A J).card := by change min p ((i+1)+(j+1)-1) ≤ _ at hcd; omega
  by_contra! h
  have hsub : A I + A J ⊆ (univ : Finset (ZMod p)).filter (fun r => L r < e K) := by
    intro r hr
    obtain ⟨s,hs',t,ht',rfl⟩ := mem_add.mp hr
    simp only [A,mem_filter,mem_univ,true_and] at hs' ht' ⊢
    exact (hs s t).trans_lt ((Nat.add_le_add hs' ht').trans_lt h)
  have hlt : (univ.filter (fun r => L r < e K)).card < (A K).card := by
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    refine ⟨fun r hr => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2.le⟩,?_⟩
    have hx : e K ∈ univ.image L := by rw [← he]; exact mem_map.mpr ⟨K,mem_univ _,rfl⟩
    obtain ⟨r,_,hr⟩ := mem_image.mp hx
    intro hh
    have hh' : r ∈ A K := mem_filter.mpr ⟨mem_univ _,hr.le⟩
    rw [← hh] at hh'
    exact (lt_irrefl _ (hr ▸ (mem_filter.mp hh').2))
  have hh := (card_le_card hsub).trans_lt hlt
  rw [hc] at hh
  change _ < i+j+1 at hh
  omega

def oddG (γ : ℕ) : Finset ℕ := (range γ).image fun k => 2*k+1
lemma mem_oddG (γ k : ℕ) : k ∈ oddG γ ↔ k % 2 = 1 ∧ k < 2*γ := by
  simp only [oddG, mem_image, mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · intro h; exact ⟨k/2, by omega, by omega⟩
lemma not_mem_oddG (γ k : ℕ) : k ∉ oddG γ ↔ ∃ a b : ℕ, k = 2*a+(2*γ+1)*b := by
  rw [mem_oddG]
  constructor
  · intro h
    by_cases hp : k % 2 = 0
    · exact ⟨k/2,0,by simp; omega⟩
    · refine ⟨(k-(2*γ+1))/2,1,?_⟩
      simp only [mul_one]; omega
  · rintro ⟨a,b,rfl⟩ ⟨hh,hl⟩
    cases b with
    | zero => simp at hh
    | succ b => rw [Nat.mul_succ] at hl; omega
lemma odd_card (γ : ℕ) : (oddG γ).card = γ := by
  rw [oddG,card_image_of_injective,card_range]
  intro a b h
  dsimp at h; omega
lemma odd_sum (γ : ℕ) : (∑ k ∈ oddG γ, (k : ℤ)) = (γ : ℤ)^2 := by
  rw [oddG,sum_image]
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
    nlinarith only [twice_indices γ]
  · intro a ha b hb h
    dsimp at h; omega

lemma reflection_bound (s : Finset ℕ)
    (hs : ∀ a b, a ∉ s → b ∉ s → a+b ∉ s) (n : ℕ) (hn : n ∈ s) :
    n+1 ≤ 2*(s ∩ range (n+1)).card := by
  have hc : (range (n+1) \ s).card ≤ (s ∩ range (n+1)).card := by
    apply card_le_card_of_injOn (fun k : ℕ => n-k)
    · intro k hk
      simp only [mem_coe,mem_sdiff,mem_range] at hk
      rw [mem_coe, mem_inter, mem_range]
      change n-k ∈ s ∧ n-k < n+1
      refine ⟨?_, by omega⟩
      by_contra h
      have := hs k (n-k) hk.2 h
      have he : k+(n-k)=n := by omega
      exact this (he.symm ▸ hn)
    · intro a ha b hb h
      simp only [mem_coe,mem_sdiff,mem_range] at ha hb
      change n-a=n-b at h
      omega
  have := card_sdiff_add_card_inter (range (n+1)) s
  rw [card_range, inter_comm] at this
  omega

lemma gap_finset {S : AddSubmonoid ℕ} (hf : (gaps S).Finite) {g : ℕ} (hg : genus S = g) :
    hf.toFinset = (Icc 1 (2*g)).filter (fun n => n ∉ S) := by
  classical
  have hc : hf.toFinset.card = g := (Set.ncard_eq_toFinset_card _ hf).symm.trans hg
  ext n
  simp only [Set.Finite.mem_toFinset,mem_filter,mem_Icc]
  change n ∉ S ↔ (1 ≤ n ∧ n ≤ 2*g) ∧ n ∉ S
  refine ⟨fun hn => ⟨⟨?_,?_⟩,hn⟩,fun h => h.2⟩
  · by_contra! he
    have : n = 0 := by omega
    exact hn (this ▸ S.zero_mem)
  · have h := reflection_bound hf.toFinset (by
      intro a b ha hb
      simp only [Set.Finite.mem_toFinset] at ha hb ⊢
      exact fun hh => hh (S.add_mem (not_not.mp ha) (not_not.mp hb))) n (hf.mem_toFinset.mpr hn)
    have hl : (hf.toFinset ∩ range (n+1)).card ≤ hf.toFinset.card :=
      card_le_card (fun _ hk => (mem_inter.mp hk).1)
    omega

lemma weight_strict {S T : AddSubmonoid ℕ} {g : ℕ} (hs : (gaps S).Finite) (ht : (gaps T).Finite)
    (hgs : genus S = g) (hgt : genus T = g)
    (hlt : (∑ n ∈ hs.toFinset, (n : ℤ)) < ∑ n ∈ ht.toFinset, (n : ℤ)) :
    weight S g < weight T g := by
  classical
  have hc : hs.toFinset.card = g := (Set.ncard_eq_toFinset_card _ hs).symm.trans hgs
  let e := hs.toFinset.orderEmbOfFin hc
  have hor (j : ℕ) : ∀ l : Fin g, l.val = j → l.val + 1 ≤ e l := by
    induction j with
    | zero =>
      intro l hl
      rw [hl]
      have h := hs.mem_toFinset.mp (hs.toFinset.orderEmbOfFin_mem hc l)
      change e l ∉ S at h
      by_contra! hz
      have he : e l = 0 := by omega
      exact h (he ▸ S.zero_mem)
    | succ j ih =>
      intro l hl
      let k : Fin g := ⟨j,by have := l.isLt; omega⟩
      have hlk : k < l := by change j < l.val; omega
      have hi := ih k rfl
      have hk := e.strictMono hlk
      change j+1 ≤ e k at hi
      omega
  have hl : (∑ i : Fin g, (i.val+1)) ≤ ∑ n ∈ hs.toFinset, n := by
    rw [← hs.toFinset.map_orderEmbOfFin_univ hc, sum_map]
    exact sum_le_sum (fun i _ => hor i.val i rfl)
  have hsum : (∑ i : Fin g, (i.val+1)) = g*(g+1)/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i+1)]
    have he : 2*(∑ i ∈ range g, (i+1)) = g*(g+1) := by
      zify
      simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
      linarith only [twice_indices g]
    rw [← he]
    omega
  rw [hsum] at hl
  have hlt' : (∑ n ∈ hs.toFinset, n) < ∑ n ∈ ht.toFinset, n := by
    rw [← Nat.cast_lt (α := ℤ)]
    push_cast
    exact hlt
  unfold weight
  rw [← gap_finset hs hgs, ← gap_finset ht hgt]
  omega

lemma base_tail (s : Finset ℕ) (γ : ℕ) (hγ : (s ∩ range (2*γ+1)).card = γ)
    (hh : ∀ a b, a ∉ s → b ∉ s → a+b ∉ s) (hnext : 2*γ+1 ∉ s) :
    s ⊆ range (2*γ+1) := by
  intro n hn
  by_contra h
  have hx : ∃ m, 2*γ+1 ≤ m ∧ m ∈ s := ⟨n, by simpa using h, hn⟩
  let m := Nat.find hx
  have hm : 2*γ+1 ≤ m ∧ m ∈ s := Nat.find_spec hx
  have hm' : 2*γ+1 < m := lt_of_le_of_ne hm.1 (fun he => hnext (he.symm ▸ hm.2))
  have he : s ∩ range (m+1) = insert m (s ∩ range (2*γ+1)) := by
    ext k
    simp only [mem_inter, mem_range, mem_insert]
    constructor
    · rintro ⟨hk,hk'⟩
      by_cases hkk : k < 2*γ+1
      · exact Or.inr ⟨hk,hkk⟩
      · exact Or.inl (by have hkmin := Nat.find_min' hx ⟨not_lt.mp hkk,hk⟩; change m ≤ k at hkmin; omega)
    · rintro (rfl|⟨hk,hk'⟩)
      · exact ⟨hm.2,by omega⟩
      · exact ⟨hk,by omega⟩
  have hl := reflection_bound s hh m hm.2
  rw [he,card_insert_of_notMem,hγ] at hl
  · omega
  · simp only [mem_inter,mem_range,not_and]; omega

lemma base_max (s : Finset ℕ) (γ : ℕ) (hc : s.card = γ)
    (hs : ∀ a b, a ∉ s → b ∉ s → a+b ∉ s) :
    (∑ k ∈ s, (k : ℤ)) ≤ (γ : ℤ)^2 ∧ ((∑ k ∈ s, (k : ℤ)) = (γ : ℤ)^2 → s = oddG γ) := by
  let e := s.orderEmbOfFin hc
  have eb (i : Fin γ) : e i ≤ 2*i.val+1 := by
    have h := reflection_bound s hs (e i) (s.orderEmbOfFin_mem hc i)
    have he : (Iic i).map e.toEmbedding = s ∩ range (e i+1) := by
      ext x
      simp only [mem_map, mem_Iic, mem_inter, mem_range]
      constructor
      · rintro ⟨j,hj,rfl⟩
        refine ⟨s.orderEmbOfFin_mem hc j, ?_⟩
        change e j < e i + 1
        have := e.monotone hj
        omega
      · rintro ⟨hx,hx'⟩
        rw [← s.map_orderEmbOfFin_univ hc] at hx
        obtain ⟨j,_,rfl⟩ := mem_map.mp hx
        change e j < e i + 1 at hx'
        exact ⟨j,e.le_iff_le.mp (by omega),rfl⟩
    rw [← he,card_map,Fin.card_Iic] at h
    omega
  have sumO : (∑ i : Fin γ, (2*(i.val : ℤ)+1)) = (γ : ℤ)^2 := by
    rw [sumFin (fun i => 2*(i : ℤ)+1)]
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
    nlinarith only [twice_indices γ]
  have sumS : (∑ i : Fin γ, (e i : ℤ)) = ∑ k ∈ s, (k : ℤ) := by
    rw [← s.map_orderEmbOfFin_univ hc]
    exact (sum_map _ e.toEmbedding fun k : ℕ => (k : ℤ)).symm
  have hle (i : Fin γ) : (e i : ℤ) ≤ 2*(i.val : ℤ)+1 := by exact_mod_cast eb i
  refine ⟨by rw [← sumS, ← sumO]; exact sum_le_sum (fun i _ => hle i),?_⟩
  intro h
  have he (i : Fin γ) : e i = 2*i.val+1 := by
    by_contra! hh
    have hl := lt_of_le_of_ne (eb i) hh
    have hlt : (e i : ℤ) < 2*(i.val : ℤ)+1 := by exact_mod_cast hl
    have := sum_lt_sum (fun i _ => hle i) ⟨i, mem_univ _, hlt⟩
    rw [sumS,sumO,h] at this
    exact lt_irrefl _ this
  apply eq_of_subset_of_card_le
  · intro x hx
    rw [← s.map_orderEmbOfFin_univ hc] at hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_image.mpr ⟨i,mem_range.mpr i.isLt,(he i).symm⟩
  · rw [odd_card,hc]

lemma low_count {p γ : ℕ} [NeZero p] (S : AddSubmonoid ℕ) (hf : (gaps S).Finite)
    (h : ∀ n : ℕ, 0 < n → n ≤ 2*γ*p → n ∈ S → p ∣ n) :
    ({n : ℕ | 0 < n ∧ n ≤ 2*γ*p ∧ n ∈ S}).ncard = 2*γ - (fiber hf (0 : ZMod p) ∩ range (2*γ+1)).card := by
  let K := fiber hf (0 : ZMod p)
  let L := range (2*γ+1) \ K
  let e : ℕ ↪ ℕ := ⟨pack (0 : ZMod p),pack_inj 0⟩
  have he : ({n : ℕ | 0 < n ∧ n ≤ 2*γ*p ∧ n ∈ S}) = ↑((L.erase 0).map e) := by
    ext n
    constructor
    · rintro ⟨hn,hn',hs⟩
      obtain ⟨k,rfl⟩ := h n hn hn' hs
      have hk : k ≤ 2*γ := Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm (2*γ) p] using hn') (npos p)
      apply mem_map.mpr
      refine ⟨k, ?_, by simp [e,pack]⟩
      simp only [L,K,mem_erase,mem_sdiff,mem_range,mem_fiber,not_not,pack,ZMod.val_zero,zero_add]
      exact ⟨by rintro rfl; simp at hn,by omega,hs⟩
    · intro hn
      obtain ⟨k,hk,rfl⟩ := mem_map.mp (show n ∈ (L.erase 0).map e from hn)
      simp only [L,K,mem_erase,mem_sdiff,mem_range,mem_fiber,not_not,pack,ZMod.val_zero,zero_add] at hk
      change 0 < pack (0 : ZMod p) k ∧ pack (0 : ZMod p) k ≤ 2*γ*p ∧ pack (0 : ZMod p) k ∈ S
      simp only [pack,ZMod.val_zero,zero_add]
      exact ⟨Nat.mul_pos (npos p) (Nat.pos_of_ne_zero hk.1), by rw [Nat.mul_comm (2*γ) p]; exact Nat.mul_le_mul_left _ (by omega),hk.2.2⟩
  rw [he, Set.ncard_coe_finset,card_map,card_erase_of_mem (show 0 ∈ L by simp [L,K,pack])]
  have hc := card_sdiff_add_card_inter (range (2*γ+1)) K
  rw [card_range,inter_comm] at hc
  change L.card + (fiber hf (0 : ZMod p) ∩ range (2*γ+1)).card = 2*γ+1 at hc
  omega

lemma base_data {p γ : ℕ} [NeZero p] {S : AddSubmonoid ℕ}
    (hS : IsHyperelliptic p γ S) :
    (fiber hS.1 (0 : ZMod p)).card = γ ∧
    (∀ k ≥ 2*γ, p*k ∈ S) ∧
    (∑ k ∈ fiber hS.1 (0 : ZMod p), (k : ℤ)) ≤ (γ : ℤ)^2 ∧
    ((∑ k ∈ fiber hS.1 (0 : ZMod p), (k : ℤ)) = (γ : ℤ)^2 → fiber hS.1 (0 : ZMod p) = oddG γ) := by
  let s := fiber hS.1 (0 : ZMod p)
  have hm (k : ℕ) : k ∉ s ↔ p*k ∈ S := by simp [s,pack]
  have hs (a b : ℕ) (ha : a ∉ s) (hb : b ∉ s) : a+b ∉ s := by
    rw [hm,Nat.mul_add]; exact S.add_mem ((hm a).mp ha) ((hm b).mp hb)
  have hc := hS.2.1.symm.trans (low_count S hS.1 (fun n hn hn' hs => hS.2.2.1 n ⟨hn,hn',hs⟩))
  change γ = 2*γ - (s ∩ range (2*γ+1)).card at hc
  have hz : (s ∩ range (2*γ+1)).card ≤ 2*γ := by
    have haux : s ∩ range (2*γ+1) ⊆ (range (2*γ+1)).erase 0 := by
      intro k hk
      obtain ⟨h1,h2⟩ := mem_inter.mp hk
      exact mem_erase.mpr ⟨fun h => (hm 0).mpr (by simp) (h ▸ h1),h2⟩
    simpa using card_le_card haux
  have hcard : (s ∩ range (2*γ+1)).card = γ := by omega
  have hnext : 2*γ+1 ∉ s := (hm _).mpr (by simpa only [Nat.mul_comm p (2*γ+1)] using hS.2.2.2.2)
  have htail := base_tail s γ hcard hs hnext
  have hcard' : s.card = γ := by simpa only [inter_eq_left.mpr htail] using hcard
  refine ⟨hcard',fun k hk => (hm _).mp ?_, (base_max s γ hcard' hs)⟩
  intro hh
  have hl := mem_range.mp (htail hh)
  have he : k = 2*γ := by omega
  exact (hm _).mpr (by simpa only [he,Nat.mul_comm p (2*γ)] using hS.2.2.2.1) hh

noncomputable def residues (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun r := ⟨r.val,r.val_lt⟩
  left_inv i := by apply Fin.ext; simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
  right_inv r := ZMod.natCast_zmod_val r
noncomputable def multiplier (p u : ℕ) [Fact p.Prime] (hu : (u : ZMod p) ≠ 0) : Fin p ≃ ZMod p :=
  (residues p).trans (Equiv.mulRight₀ (u : ZMod p) hu)
noncomputable def boundN {p : ℕ} [Fact p.Prime] (u : ℕ) (r : ZMod p) : ℕ := (r / (u : ZMod p)).val * u
lemma bound_cast {p u : ℕ} [Fact p.Prime] (hu : (u : ZMod p) ≠ 0) (r : ZMod p) :
    (boundN u r : ZMod p) = r := by simp [boundN, div_mul_cancel₀ _ hu]
lemma bound_mult {p u : ℕ} [Fact p.Prime] (hu : (u : ZMod p) ≠ 0) (i : Fin p) :
    boundN u (multiplier p u hu i) = i.val*u := by
  change ((i.val : ZMod p) * (u : ZMod p) / (u : ZMod p)).val * u = _
  simp [mul_div_cancel_right₀ _ hu, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
lemma bound_le {p u : ℕ} [Fact p.Prime] (r t : ZMod p) :
    boundN u (r+t) ≤ boundN u r + boundN u t := by
  simp only [boundN, add_div, ← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have h := pack_decode (p := p) ((r / (u : ZMod p)).val + (t / (u : ZMod p)).val)
  simpa only [pack, Nat.cast_add, ZMod.natCast_zmod_val] using (Nat.le_trans (Nat.le_add_right _ _) h.le)
lemma small_iff {p u : ℕ} [Fact p.Prime] (hu : (u : ZMod p) ≠ 0) {n : ℕ} (hn : (n : ZMod p) ≠ 0) :
    boundN u (n : ZMod p) ≤ n ↔ ∃ i k : ℕ, 1 ≤ i ∧ i < p ∧ n = i*u + k*p := by
  constructor
  · intro h
    let i := ((n : ZMod p) / (u : ZMod p)).val
    have hi : i ≠ 0 := by
      intro hi
      apply hn
      have h' := bound_cast hu (n : ZMod p)
      change ((i*u : ℕ) : ZMod p) = _ at h'
      simpa [hi] using h'.symm
    have hm : n ∈ {m : ℕ | (m : ZMod p) = ((i*u : ℕ) : ZMod p) ∧ i*u ≤ m} := ⟨(bound_cast hu (n : ZMod p)).symm,h⟩
    rw [← Nat.range_mul_add p (i*u)] at hm
    obtain ⟨k,hk⟩ := hm
    exact ⟨i,k,Nat.pos_of_ne_zero hi,ZMod.val_lt _,by simpa [Nat.add_comm,Nat.mul_comm] using hk.symm⟩
  · rintro ⟨i,k,h1,h2,rfl⟩
    have hh : ((i*u+k*p : ℕ) : ZMod p) = (i : ZMod p) * (u : ZMod p) := by simp
    simp only [hh,boundN,mul_div_cancel_right₀ _ hu,ZMod.val_natCast,Nat.mod_eq_of_lt h2]
    exact Nat.le_add_right _ _
lemma small_ne {p u i k : ℕ} [Fact p.Prime] (hu : (u : ZMod p) ≠ 0)
    (hi : 1 ≤ i) (hip : i < p) : ((i*u+k*p : ℕ) : ZMod p) ≠ 0 := by
  have hni : (i : ZMod p) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    simp [ZMod.val_natCast,Nat.mod_eq_of_lt hip] at this
    omega
  simpa using mul_ne_zero hni hu

noncomputable def model {p : ℕ} [Fact p.Prime] (γ u : ℕ) (hu : (u : ZMod p) ≠ 0) (hu' : 2*γ*p < u) :
    AddSubmonoid ℕ where
  carrier := {n | if (n : ZMod p) = 0 then n/p ∉ oddG γ else boundN u (n : ZMod p) ≤ n}
  zero_mem' := by simp [mem_oddG]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    have hla : boundN u (a : ZMod p) ≤ a := by by_cases h : (a : ZMod p) = 0 <;> simp_all [boundN]
    have hlb : boundN u (b : ZMod p) ≤ b := by by_cases h : (b : ZMod p) = 0 <;> simp_all [boundN]
    by_cases hab : (a : ZMod p) + (b : ZMod p) = 0
    · rw [if_pos hab]
      by_cases haz : (a : ZMod p) = 0
      · have hbz : (b : ZMod p) = 0 := by simpa [haz] using hab
        have hda : a = p*(a/p) := by simpa [haz,pack] using (pack_decode (p := p) a).symm
        have hdb : b = p*(b/p) := by simpa [hbz,pack] using (pack_decode (p := p) b).symm
        have hd : (a+b)/p = a/p+b/p := by
          have he : a+b = p*(a/p+b/p) := by linarith only [hda,hdb,Nat.mul_add p (a/p) (b/p)]
          conv_lhs => rw [he]
          exact Nat.mul_div_cancel_left _ (npos p)
        simp only [if_pos haz,if_pos hbz,not_mem_oddG] at ha hb
        obtain ⟨i,j,ha⟩ := ha
        obtain ⟨k,l,hb⟩ := hb
        rw [hd,not_mem_oddG]
        exact ⟨i+k,j+l,by rw [ha,hb]; ring⟩
      · have h : 0 < ((a : ZMod p) / (u : ZMod p)).val := by
          by_contra! h
          have hz := bound_cast hu (a : ZMod p)
          simp [boundN,show ((a : ZMod p)/(u : ZMod p)).val=0 by omega] at hz
          exact haz hz.symm
        have hua : u ≤ a := (by simpa [boundN] using (Nat.mul_le_mul_right u (show 1 ≤ ((a : ZMod p) / (u : ZMod p)).val by omega)) : u ≤ boundN u (a : ZMod p)).trans hla
        have hge : 2*γ ≤ (a+b)/p := by
          apply (Nat.le_div_iff_mul_le (npos p)).mpr
          omega
        simp [mem_oddG,not_lt.mpr hge]
    · rw [if_neg hab]
      exact (bound_le _ _).trans (Nat.add_le_add hla hlb)
lemma model_mem {p : ℕ} [Fact p.Prime] {γ u : ℕ} {hu : (u : ZMod p) ≠ 0} {hb : 2*γ*p < u} {n : ℕ} :
    n ∈ model γ u hu hb ↔ (if (n : ZMod p) = 0 then n/p ∉ oddG γ else boundN u (n : ZMod p) ≤ n) := Iff.rfl
lemma model_carrier {p : ℕ} [Fact p.Prime] {γ u : ℕ} (hu : (u : ZMod p) ≠ 0) (hb : 2*γ*p < u) (n : ℕ) :
    n ∈ model γ u hu hb ↔
      (∃ a b : ℕ, n = p*(2*a+(2*γ+1)*b)) ∨ (∃ i k : ℕ, 1 ≤ i ∧ i < p ∧ n = i*u+k*p) := by
  rw [model_mem]
  by_cases h : (n : ZMod p) = 0
  · rw [if_pos h, not_mem_oddG]
    constructor
    · rintro ⟨a,b,hh⟩
      have hd := pack_decode (p := p) n
      rw [h] at hd
      exact Or.inl ⟨a,b,by simpa [pack,hh] using hd.symm⟩
    · rintro (⟨a,b,rfl⟩ | ⟨i,k,hi,hik,rfl⟩)
      · exact ⟨a,b,Nat.mul_div_cancel_left _ (npos p)⟩
      · exact False.elim (small_ne hu hi hik h)
  · rw [if_neg h,small_iff hu h]
    constructor
    · exact Or.inr
    · rintro (⟨a,b,rfl⟩ | hh)
      · exact False.elim (h (by simp))
      · exact hh
lemma model_finite {p : ℕ} [Fact p.Prime] {γ u : ℕ} (hu : (u : ZMod p) ≠ 0) (hb : 2*γ*p < u) :
    (gaps (model γ u hu hb)).Finite := by
  apply ((range (p*u+2*γ*p) : Finset ℕ).finite_toSet).subset
  intro n hn
  simp only [gaps, Set.mem_ofPred_eq, model_mem] at hn
  simp only [Finset.mem_coe,mem_range]
  by_contra! h
  apply hn
  by_cases hz : (n : ZMod p) = 0
  · rw [if_pos hz,mem_oddG]
    have : 2*γ ≤ n/p := (Nat.le_div_iff_mul_le (npos p)).mpr (by omega)
    omega
  · rw [if_neg hz]
    exact (Nat.mul_le_mul_right u (ZMod.val_le _)).trans (by omega)
lemma model_base {p : ℕ} [Fact p.Prime] {γ u : ℕ} (hu : (u : ZMod p) ≠ 0) (hb : 2*γ*p < u) :
    fiber (model_finite hu hb) (0 : ZMod p) = oddG γ := by
  ext k
  simp [model_mem,pack_div]
lemma model_other {p : ℕ} [Fact p.Prime] {γ u : ℕ} (hu : (u : ZMod p) ≠ 0) (hb : 2*γ*p < u)
    (r : ZMod p) (hr : r ≠ 0) : fiber (model_finite hu hb) r = range (boundN u r / p) := by
  ext k
  simp only [mem_fiber, model_mem, cast_pack, if_neg hr, not_le, mem_range]
  have h := pack_decode (p := p) (boundN u r)
  rw [bound_cast hu] at h
  calc
    boundN u r > pack r k ↔ pack r (boundN u r / p) > pack r k := by rw [h]
    _ ↔ ¬ pack r (boundN u r / p) ≤ pack r k := lt_iff_not_ge
    _ ↔ ¬ boundN u r / p ≤ k := not_congr (pack_le r _ _)
    _ ↔ k < boundN u r / p := lt_iff_not_ge.symm
lemma model_level {p : ℕ} [Fact p.Prime] {γ u : ℕ} (hu : (u : ZMod p) ≠ 0) (hb : 2*γ*p < u)
    (r : ZMod p) : level (model_finite hu hb) r = boundN u r := by
  by_cases hr : r = 0
  · simp [hr,level,boundN]
  · rw [level,if_neg hr,model_other hu hb r hr,card_range]
    have h := pack_decode (p := p) (boundN u r)
    rwa [bound_cast hu] at h
lemma model_hyper {p : ℕ} [Fact p.Prime] {γ u : ℕ} (hu : (u : ZMod p) ≠ 0) (hb : 2*γ*p < u) :
    IsHyperelliptic p γ (model γ u hu hb) := by
  have hd (n : ℕ) (_ : 0 < n) (hn : n ≤ 2*γ*p) (hs : n ∈ model γ u hu hb) : p ∣ n := by
    by_contra h
    have hc : (n : ZMod p) ≠ 0 := fun hz => h ((ZMod.natCast_eq_zero_iff n p).mp hz)
    rw [model_mem,if_neg hc,small_iff hu hc] at hs
    obtain ⟨i,k,hi,_,rfl⟩ := hs
    have hm : u ≤ i*u := by simpa using Nat.mul_le_mul_right u hi
    omega
  have ht := low_count _ (model_finite hu hb) hd
  rw [model_base,inter_eq_left.mpr (show oddG γ ⊆ range (2*γ+1) from fun k hk => mem_range.mpr (by have := (mem_oddG _ _).mp hk; omega)),odd_card] at ht
  have hm (k : ℕ) (hk : 2*γ ≤ k) : k*p ∈ model γ u hu hb := by
    rw [model_mem,if_pos (by simp),Nat.mul_div_cancel _ (npos p),mem_oddG]
    omega
  exact ⟨model_finite hu hb, ht.trans (by omega), fun n hn => hd n hn.1 hn.2.1 hn.2.2, hm _ le_rfl, hm _ (by omega)⟩

lemma closure_model (p γ g u : ℕ) (hu : u = 2*(g-γ)/(p-1)+1)
    (T : AddSubmonoid ℕ) (hT : ∀ n : ℕ, n ∈ T ↔
      (∃ a b : ℕ, n = p*(2*a+(2*γ+1)*b)) ∨ (∃ i k : ℕ, 1 ≤ i ∧ i < p ∧ n = i*u+k*p))
    (hp : 3 ≤ p) : T = candidate p γ g := by
  let V := candidate p γ g
  have gen {n : ℕ} (hn : n ∈ ({2*p,(2*γ+1)*p,u,u+p} : Set ℕ)) : n ∈ V := by
    apply AddSubmonoid.subset_closure
    simpa only [hu] using hn
  have h1 : 2*p ∈ V := gen (by simp)
  have h2 : (2*γ+1)*p ∈ V := gen (by simp)
  have h3 : u ∈ V := gen (by simp)
  have h4 : u+p ∈ V := gen (by simp)
  have mulmem {n : ℕ} (h : n ∈ V) (k : ℕ) : k*n ∈ V := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using V.nsmul_mem h k
  apply le_antisymm
  · intro n hn
    rcases (hT n).mp hn with ⟨a,b,rfl⟩ | ⟨i,k,hi,_,rfl⟩
    · have he : p*(2*a+(2*γ+1)*b) = a*(2*p)+b*((2*γ+1)*p) := by ring
      rw [he]
      exact V.add_mem (mulmem h1 _) (mulmem h2 _)
    · have h : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
      rcases h with h|h
      · have he : i*u+k*p = i*u+(k/2)*(2*p) := by
          calc
            _ = i*u+(2*(k/2))*p := congrArg (fun j => i*u+j*p) h
            _ = _ := by ring
        rw [he]
        exact V.add_mem (mulmem h3 _) (mulmem h1 _)
      · have he : i*u+k*p = ((i-1)*u+(u+p))+(k/2)*(2*p) := by
          have h' : i-1+1=i := by omega
          calc
            _ = (i-1+1)*u+(2*(k/2)+1)*p := by rw [h',← h]
            _ = _ := by ring
        rw [he]
        exact V.add_mem (V.add_mem (mulmem h3 _) h4) (mulmem h1 _)
  · apply AddSubmonoid.closure_le.mpr
    rw [← hu, Set.insert_subset_iff, Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(hT _).mpr (Or.inl ⟨1,0,by ring⟩), (hT _).mpr (Or.inl ⟨0,1,by ring⟩),
         (hT _).mpr (Or.inr ⟨1,0,by omega,by omega,by ring⟩),
         (hT _).mpr (Or.inr ⟨1,1,by omega,by omega,by ring⟩)⟩

noncomputable def active {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite) (r : ZMod p) : ℕ :=
  if r = 0 then 0 else (fiber hf r).card
noncomputable def err {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite) (r : ZMod p) : ℤ :=
  (∑ k ∈ fiber hf r, (k : ℤ)) - ∑ k ∈ range (active hf r), (k : ℤ)
lemma sum_zero_part {p : ℕ} [NeZero p] (f : ZMod p → ℤ) : (∑ r : ZMod p, f r) = f 0 + ∑ r ∈ univ.erase 0, f r := by
  classical
  exact (add_sum_erase _ _ (mem_univ _)).symm
lemma active_sum {p γ : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite)
    (hc : (fiber hf (0 : ZMod p)).card = γ) :
    (∑ r : ZMod p, (active hf r : ℤ)) = (genus S : ℤ) - γ := by
  have hgi : (genus S : ℤ) = ∑ r : ZMod p, ((fiber hf r).card : ℤ) := by exact_mod_cast fiber_genus (p := p) hf
  rw [sum_zero_part, hgi, sum_zero_part]
  simp only [active,if_true, Nat.cast_zero,hc,zero_add,add_sub_cancel_left]
  apply sum_congr rfl
  intro r hr
  rw [if_neg (mem_erase.mp hr).1]
lemma level_pack {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite) (r : ZMod p) :
    level hf r = pack r (active hf r) := by
  by_cases hr : r=0 <;> simp [level,active,hr,pack]
lemma level_sum {p γ : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite)
    (hc : (fiber hf (0 : ZMod p)).card = γ) :
    (∑ r : ZMod p, (level hf r : ℤ)) = (∑ i ∈ range p, (i : ℤ)) + p*((genus S : ℤ)-γ) := by
  simp only [level_pack,pack,Nat.cast_add,Nat.cast_mul,sum_add_distrib, ← mul_sum,active_sum hf hc]
  congr 1
  rw [← sumFin (fun i => (i : ℤ)), ← (residues p).sum_comp (fun r => (r.val : ℤ))]
  apply sum_congr rfl
  intro i hi
  change ((ZMod.val (i.val : ZMod p)) : ℤ) = _
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
lemma gap_score {p γ : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite)
    (hc : (fiber hf (0 : ZMod p)).card = γ) :
    2*(p : ℤ)*(∑ n ∈ hf.toFinset, (n : ℤ)) =
    (∑ r : ZMod p, (level hf r : ℤ)^2) - (∑ r : ZMod p, (r.val : ℤ)^2)
    - (p : ℤ)^2*((genus S : ℤ)-γ) + 2*(p : ℤ)^2*(∑ r : ZMod p, err hf r) := by
  classical
  have he (r : ZMod p) : 2*(p : ℤ)*(∑ k ∈ fiber hf r, (pack r k : ℤ)) =
      (level hf r : ℤ)^2 - (r.val : ℤ)^2 - (p : ℤ)^2*(active hf r : ℤ) + 2*(p : ℤ)^2*err hf r := by
    rw [level_pack]
    simp only [err,pack,Nat.cast_add,Nat.cast_mul,sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hh : ((fiber hf r).card : ℤ) * (r.val : ℤ) = (active hf r : ℤ) * (r.val : ℤ) := by
      by_cases hr : r = 0 <;> simp [active,hr]
    rw [hh]
    have hh' := twice_indices (active hf r)
    linear_combination (p : ℤ)^2 * hh'
  rw [fiber_sum (p := p) hf,mul_sum]
  simp only [he,sum_add_distrib,sum_sub_distrib, ← mul_sum,active_sum hf hc]
lemma sum_ready (p γ g u : ℕ) (hp : 1 ≤ p) (hg : γ ≤ g)
    (hd : (p-1) ∣ 2*(g-γ)) (hu : u = 1+2*(g-γ)/(p-1)) :
    (∑ i ∈ range p, (i : ℤ)*u) = (∑ i ∈ range p, (i : ℤ)) + p*((g : ℤ)-γ) := by
  have hx : (u-1)*(p-1) = 2*(g-γ) := by
    rw [hu,Nat.add_sub_cancel_left,Nat.div_mul_cancel hd]
  have hy : ((u : ℤ)-1)*((p : ℤ)-1) = 2*((g : ℤ)-γ) := by
    have hu' : 1 ≤ u := by rw [hu]; exact Nat.le_add_right _ _
    exact_mod_cast hx
  rw [← sum_mul]
  nlinarith only [congrArg (fun x : ℤ => (p : ℤ)*x) hy, congrArg (fun x : ℤ => ((u : ℤ)-1)*x) (twice_indices p)]
lemma bound_sum {p u : ℕ} [Fact p.Prime] (hu : (u : ZMod p) ≠ 0) (f : ℕ → ℤ) :
    (∑ r : ZMod p, f (boundN u r)) = ∑ i ∈ range p, f (i*u) := by
  rw [← (multiplier p u hu).sum_comp (fun r => f (boundN u r)), ← sumFin (fun i => f (i*u))]
  simp only [bound_mult hu]

lemma level_extreme {p u : ℕ} [Fact p.Prime] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite)
    (hu : (u : ZMod p) ≠ 0) (hu' : 0 < u)
    (hs : (∑ r : ZMod p, (level hf r : ℤ)) = ∑ r : ZMod p, (boundN u r : ℤ)) :
    level (p := p) hf = boundN u ∨ (u : ℤ) ≤ (∑ r : ZMod p, (boundN u r : ℤ)^2) - ∑ r : ZMod p, (level hf r : ℤ)^2 := by
  classical
  let L : ZMod p → ℕ := level hf
  have hi : Function.Injective L := by
    intro r t h
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) h
    change (level hf r : ZMod p) = (level hf t : ZMod p) at hh
    simpa only [level_cast] using hh
  let K := univ.image L
  have hc : K.card = p := by rw [show K = univ.image L by rfl,card_image_of_injective _ hi,card_univ,ZMod.card]
  let e := K.orderEmbOfFin hc
  have he : (univ : Finset (Fin p)).map e.toEmbedding = K := K.map_orderEmbOfFin_univ hc
  let a (i : ℕ) : ℤ := if h : i < p then (e ⟨i,h⟩ : ℤ) else 0
  have ae (i : ℕ) (h : i < p) : a i = (e ⟨i,h⟩ : ℤ) := dif_pos h
  have a0 : a 0 = 0 := by
    rw [ae 0 (npos p)]
    have hx : 0 ∈ K := mem_image.mpr ⟨0,mem_univ _,by simp [L,level]⟩
    rw [← he] at hx
    obtain ⟨i,_,h⟩ := mem_map.mp hx
    have hl := e.monotone (show (⟨0,npos p⟩ : Fin p) ≤ i from Nat.zero_le _)
    change e i = 0 at h
    exact_mod_cast Nat.eq_zero_of_le_zero (hl.trans h.le)
  have am (i j : ℕ) (hij : i ≤ j) (hj : j < p) : a i ≤ a j := by
    rw [ae i (lt_of_le_of_lt hij hj),ae j hj]
    exact_mod_cast e.monotone (show (⟨i,lt_of_le_of_lt hij hj⟩ : Fin p) ≤ ⟨j,hj⟩ from hij)
  have aa (i j : ℕ) (hij : i+j < p) : a (i+j) ≤ a i + a j := by
    rw [ae (i+j) hij,ae i (by omega),ae j (by omega)]
    exact_mod_cast sorted_subadd Fact.out L hi (level_subadd hf) e he i j hij
  have sums (f : ℤ → ℤ) : (∑ i ∈ range p, f (a i)) = ∑ r : ZMod p, f (L r) := by
    rw [← sumFin (fun i => f (a i))]
    calc
      _ = ∑ i : Fin p, f (e i) := sum_congr rfl (fun i _ => by rw [ae i i.isLt])
      _ = ∑ x ∈ K, f (x : ℤ) := by rw [← he]; exact (sum_map _ e.toEmbedding (fun x : ℕ => f (x : ℤ))).symm
      _ = _ := sum_image (fun x _ y _ h => hi h)
  have hsa : (∑ i ∈ range p, a i) = ∑ i ∈ range p, (i : ℤ)*u := by
    rw [show (∑ i ∈ range p, a i) = ∑ r : ZMod p, (L r : ℤ) from sums id]
    simpa only [Nat.cast_mul] using hs.trans (bound_sum hu (fun x => (x : ℤ)))
  rcases arithmetic_extreme p a u (by exact_mod_cast hu') a0 am aa hsa with h|h
  · left
    funext r
    have hx : L r ∈ K := mem_image_of_mem L (mem_univ r)
    rw [← he] at hx
    obtain ⟨i,_,hi'⟩ := mem_map.mp hx
    change e i = L r at hi'
    have hz := h i.val i.isLt
    rw [ae _ i.isLt,hi'] at hz
    have hz' : L r = i.val*u := by exact_mod_cast hz
    have hh := bound_mult hu i
    have hre : r = multiplier p u hu i := by
      have e' := congrArg (fun n : ℕ => (n : ZMod p)) (hz'.trans hh.symm)
      change (level hf r : ZMod p) = (boundN u (multiplier p u hu i) : ZMod p) at e'
      simpa only [level_cast,bound_cast hu] using e'
    exact hz'.trans (by rw [hre,hh])
  · right
    have hsq := sums (fun x => x^2)
    have hb := bound_sum hu (fun x => (x : ℤ)^2)
    push_cast at hb
    change (u : ℤ) ≤ (∑ r : ZMod p, (boundN u r : ℤ)^2) - ∑ r : ZMod p, (L r : ℤ)^2
    rwa [← hsq, hb]

lemma exact_packed {p u : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {S : AddSubmonoid ℕ} (hf : (gaps S).Finite)
    (hu : (u : ZMod p) ≠ 0) (he : level (p := p) hf = boundN u)
    (r : ZMod p) (hr : r ≠ 0) : fiber hf r = range (fiber hf r).card := by
  let F (i : ℕ) : ZMod p := ((i*u : ℕ) : ZMod p)
  have hF (i : ℕ) (hi : i < p) : F i = multiplier p u hu ⟨i,hi⟩ := by
    change ((i*u : ℕ) : ZMod p) = (i : ZMod p) * (u : ZMod p)
    simp
  have hFn (i : ℕ) (hi : 1 ≤ i) (hip : i < p) : F i ≠ 0 := by
    simpa [F] using (small_ne (k := 0) hu hi hip)
  have hL (i : ℕ) (hi : i < p) : level hf (F i) = i*u := by rw [he,hF i hi,bound_mult]
  have hFadd (i j : ℕ) : F (i+j) = F i + F j := by simp [F,add_mul]
  have hEarly (i : ℕ) (hi : 1 ≤ i) (hi' : i+1 < p) : fiber hf (F i) = range (fiber hf (F i)).card := by
    apply cut_pack
    let m := cut (fiber hf (F i))
    have hm : pack (F i) m ∈ S := by simpa using cut_out (fiber hf (F i))
    have h := level_shift hf (r := F i) (hFn 1 (by omega) (by omega)) (by rw [← hFadd]; exact hFn _ (by omega) hi') hm
    rw [← hFadd,hL _ hi',hL 1 (by omega)] at h
    have h' : level hf (F i) ≤ pack (F i) m := by
      rw [hL _ (by omega)]
      linarith only [h, Nat.add_mul i 1 u]
    rw [level,if_neg (hFn i hi (by omega)),pack_le] at h'
    exact h'
  have hMem (i : ℕ) (hi : 1 ≤ i) (hi' : i+1 < p) (n : ℕ) (hn : (n : ZMod p) = F i)
      (hn' : i*u ≤ n) : n ∈ S := by
    have hd := pack_decode (p := p) n
    rw [hn] at hd
    by_contra hnot
    have hk := (mem_fiber hf (F i) (n/p)).mpr (by rwa [hd])
    rw [hEarly i hi hi', mem_range] at hk
    have h : pack (F i) (fiber hf (F i)).card ≤ pack (F i) (n/p) := by
      rw [hd]
      simpa only [level, if_neg (hFn i hi (by omega))] using (hL i (by omega)).le.trans hn'
    exact (not_lt_of_ge ((pack_le _ _ _).mp h)) hk
  obtain ⟨i, rfl⟩ := (multiplier p u hu).surjective r
  rw [← hF i.val i.isLt] at hr ⊢
  have hi : 1 ≤ i.val := by
    by_contra! h
    apply hr
    have hz : i.val = 0 := by omega
    simp [F,hz]
  by_cases hp' : i.val+1 < p
  · exact hEarly i.val hi hp'
  apply eq_of_subset_of_card_le _ (by simp)
  intro k hk
  rw [mem_range]
  by_contra! hkc
  let j := i.val-1
  have hj : j+1 = i.val := by dsimp [j]; omega
  have hj' : 1 ≤ j := by dsimp [j]; omega
  let c := (fiber hf (F i.val)).card
  have hpc : pack (F i.val) c = i.val*u := by
    have h := hL i.val i.isLt
    simpa only [level,if_neg hr] using h
  have hd : pack (F i.val) k = (j*u+p*(k-c))+1*u := by
    calc
      _ = pack (F i.val) (c+(k-c)) := by congr 1; change c ≤ k at hkc; omega
      _ = _ := by rw [pack,Nat.mul_add,← Nat.add_assoc, ← pack,hpc, ← hj,Nat.add_mul]; ac_rfl
  have mem1 : 1*u ∈ S := hMem 1 (by omega) (by omega) _ rfl le_rfl
  have memj : j*u+p*(k-c) ∈ S := hMem j hj' (by omega) _ (by simp [F]) (Nat.le_add_right _ _)
  apply (mem_fiber hf _ _).mp hk
  rw [hd]
  exact S.add_mem memj mem1

lemma err_exact {p : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hf : (gaps S).Finite)
    (h : ∀ r : ZMod p, r ≠ 0 → fiber hf r = range (fiber hf r).card) :
    (∑ r : ZMod p, err hf r) = ∑ k ∈ fiber hf (0 : ZMod p), (k : ℤ) := by
  have hz : (∑ r ∈ univ.erase (0 : ZMod p), err hf r) = 0 := by
    apply sum_eq_zero
    intro r hr
    have hn := (mem_erase.mp hr).1
    simp only [err,active,if_neg hn]
    nth_rw 1 [h r hn]
    ring
  rw [sum_zero_part (fun r : ZMod p => err hf r), hz, add_zero]
  simp [err,active]
lemma err_bound {p γ : ℕ} [NeZero p] {S : AddSubmonoid ℕ} (hS : IsHyperelliptic p γ S) :
    (∑ r : ZMod p, err hS.1 r) ≤ (γ : ℤ)^2 + p*(2*(γ : ℤ))^2 := by
  obtain ⟨_,ht,hb,_⟩ := base_data hS
  rw [sum_zero_part]
  have hz : err hS.1 (0 : ZMod p) ≤ (γ : ℤ)^2 := by simpa [err,active] using hb
  apply add_le_add hz
  have hc : (univ.erase (0 : ZMod p)).card ≤ p := by
    simpa only [card_univ,ZMod.card] using card_le_card (erase_subset (0 : ZMod p) univ)
  calc
    _ ≤ ∑ _r ∈ univ.erase (0 : ZMod p), (2*(γ : ℤ))^2 := by
      apply sum_le_sum
      intro r hr
      let A := fiber hS.1 r
      let m := cut A
      have hm : pack r m ∈ S := by simpa [m,A] using cut_out A
      have hA : A ⊆ range (cut A + 2*γ) := by
        intro k hk
        rw [mem_range]
        by_contra! hh
        have he : pack r k = pack r m + p*(k-m) := by
          have h := Nat.mul_add p m (k-m)
          rw [show m+(k-m) = k by change cut A + 2*γ ≤ k at hh; omega] at h
          simp only [pack]; omega
        apply (mem_fiber hS.1 r k).mp hk
        rw [he]
        exact S.add_mem hm (ht _ (by change cut A + 2*γ ≤ k at hh; dsimp [m]; omega))
      have hh := sum_pack_bound A (2*γ) hA
      simp only [err,active,if_neg (mem_erase.mp hr).1]
      push_cast at hh
      dsimp [A] at hh
      linarith only [hh]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)

lemma equal_fibers {p : ℕ} [NeZero p] {S T : AddSubmonoid ℕ} (hs : (gaps S).Finite) (ht : (gaps T).Finite)
    (h : ∀ r : ZMod p, fiber hs r = fiber ht r) : S = T := by
  ext n
  have he := Finset.ext_iff.mp (h (n : ZMod p)) (n/p)
  simp only [mem_fiber,pack_decode] at he
  exact not_iff_not.mp he

lemma admissible (p γ g : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : (p-1)/2 ∣ g-γ) (hr : (2*(g-γ)/(p-1)) % p ≠ p-1) :
    (p-1) ∣ 2*(g-γ) ∧ ¬ p ∣ (1+2*(g-γ)/(p-1)) := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hh : 2*((p-1)/2) = p-1 := by omega
  constructor
  · obtain ⟨k,hk⟩ := hd
    exact ⟨k, by rw [hk, ← Nat.mul_assoc, hh]⟩
  · intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod] at hz
    have ho : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [ho] at hz
    have hlt := Nat.mod_lt (2*(g-γ)/(p-1)) (show 0 < p by omega)
    have hle : 1 + (2*(g-γ)/(p-1)) % p < p := by omega
    rw [Nat.mod_eq_of_lt hle] at hz
    omega

end OMAWork

open OMAWork
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_08315.main := by
  intro p γ hp hp3
  haveI : Fact p.Prime := ⟨hp⟩
  let B := 2*p^3*(2*γ)^2
  let M := B+2*γ*p+1
  refine ⟨γ+(p-1)*M,by omega,?_⟩
  intro g hg hd' hr
  obtain ⟨hd,hu⟩ := admissible p γ g hp hp3 hd' hr
  let u := 1+2*(g-γ)/(p-1)
  have hγ : γ ≤ g := by omega
  have hMG : (p-1)*M ≤ g-γ := by omega
  have hMu : M ≤ 2*(g-γ)/(p-1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm M]
    omega
  have hb : 2*γ*p < u := by dsimp [M] at hMu; dsimp [u]; omega
  have hB : (2 : ℤ)*(p : ℤ)^2*(p : ℤ)*(2*(γ : ℤ))^2 < (u : ℤ) := by
    have hl : B < u := by dsimp [M] at hMu; dsimp [u]; omega
    have hh : (B : ℤ) < (u : ℤ) := by exact_mod_cast hl
    dsimp [B] at hh
    push_cast at hh
    nlinarith only [hh]
  have hu0 : (u : ZMod p) ≠ 0 := fun h => hu ((ZMod.natCast_eq_zero_iff u p).mp h)
  let T := model γ u hu0 hb
  have hfT := model_finite hu0 hb
  have hcT : (fiber hfT (0 : ZMod p)).card = γ := by rw [model_base,odd_card]
  have hL (r : ZMod p) : level hfT r = boundN u r := model_level hu0 hb r
  have hbsum : (∑ r : ZMod p, (boundN u r : ℤ)) = (∑ i ∈ range p, (i : ℤ)) + p*((g : ℤ)-γ) := by
    rw [bound_sum hu0 (fun x => (x : ℤ))]
    push_cast
    exact sum_ready p γ g u (by omega) hγ hd rfl
  have hgT : genus T = g := by
    have he := level_sum hfT hcT
    simp only [hL, hbsum] at he
    change _ = _ + (p : ℤ)*((genus T : ℤ)-γ) at he
    have hh := (add_left_cancel he : (p : ℤ)*((g : ℤ)-γ) = (p : ℤ)*((genus T : ℤ)-γ))
    have hpos : (p : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    have := mul_left_cancel₀ hpos hh
    omega
  have hTc : T = candidate p γ g := closure_model p γ g u (Nat.add_comm _ _) T (model_carrier hu0 hb) hp3
  rw [← hTc]
  refine ⟨⟨hfT,hgT⟩,(hyper_iff p γ T hfT).mpr (model_hyper hu0 hb),?_⟩
  intro S hgS' hS' hne
  have hgS : genus S = g := hgS'.2
  have hS := (hyper_iff p γ S hgS'.1).mp hS'
  apply weight_strict hS.1 hfT hgS hgT
  obtain ⟨hcS,_,hbS,hbEq⟩ := base_data hS
  have hTpack (r : ZMod p) (hr : r ≠ 0) : fiber hfT r = range (fiber hfT r).card := by
    rw [model_other hu0 hb r hr,card_range]
  have hTe : (∑ r : ZMod p, err hfT r) = (γ : ℤ)^2 := by rw [err_exact hfT hTpack,model_base,odd_sum]
  have hSS := gap_score hS.1 hcS
  have hTT := gap_score hfT hcT
  rw [hgS] at hSS
  change 2*(p : ℤ)*(∑ n ∈ hfT.toFinset, (n : ℤ)) = _ - _ - (p : ℤ)^2*((genus T : ℤ)-γ) + _ at hTT
  rw [hgT, hTe] at hTT
  simp only [hL] at hTT
  have hlev : (∑ r : ZMod p, (level hS.1 r : ℤ)) = ∑ r : ZMod p, (boundN u r : ℤ) := by
    rw [level_sum hS.1 hcS,hgS,hbsum]
  have hpZ : (0 : ℤ) < p := by exact_mod_cast npos p
  have hpos := mul_pos (show (0:ℤ)<2 by norm_num) hpZ
  have hpos' := mul_pos (show (0:ℤ)<2 by norm_num) (pow_pos hpZ 2)
  rcases level_extreme hS.1 hu0 (by omega) hlev with he|he
  · have hpack := exact_packed hp3 hS.1 hu0 he
    rw [err_exact hS.1 hpack, he] at hSS
    have hlt : (∑ k ∈ fiber hS.1 (0 : ZMod p), (k : ℤ)) < (γ : ℤ)^2 := by
      apply lt_of_le_of_ne hbS
      intro heq
      apply hne
      apply equal_fibers (p := p) hS.1 hfT
      intro r
      by_cases hr : r=0
      · subst r
        exact (hbEq heq).trans (model_base hu0 hb).symm
      · have hs : level hS.1 r = level hfT r := (congrFun he r).trans (hL r).symm
        simp only [level,if_neg hr] at hs
        rw [hpack r hr,hTpack r hr]
        exact congrArg range (pack_inj r hs)
    have hm := mul_lt_mul_of_pos_left hlt hpos'
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [hSS,hTT,hm]
  · have hx := mul_le_mul_of_nonneg_left (err_bound hS) hpos'.le
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [hSS,hTT,hx,he,hB]
