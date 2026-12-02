import OMAStatements.S_mo_161249
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Logic.Denumerable

open Set Filter OMA.S_mo_161249
open scoped Topology

namespace Q161

inductive Letter where
  | idle | right | left | flip
  deriving DecidableEq, Inhabited

instance : Finite Letter := by
  refine Finite.of_injective (fun a : Letter => match a with | .idle => (0 : Fin 4) | .right => 1 | .left => 2 | .flip => 3) ?_
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

instance : TopologicalSpace Letter := ⊥
instance : DiscreteTopology Letter := ⟨rfl⟩
instance : CompactSpace Letter := Finite.compactSpace

abbrev Seq (A : Type) := ℤ → A
abbrev Fiber := Seq Bool

def slide (n : ℤ) : Equiv.Perm Fiber where
  toFun x i := x (n + i)
  invFun x i := x (-n + i)
  left_inv x := by ext i; show x (n + (-n + i)) = x i; congr 1; omega
  right_inv x := by ext i; show x (-n + (n + i)) = x i; congr 1; omega

def toggle (j : ℤ) : Equiv.Perm Fiber where
  toFun x i := if i = j then !x i else x i
  invFun x i := if i = j then !x i else x i
  left_inv x := by ext i; change (if i = j then !(if i = j then !x i else x i) else (if i = j then !x i else x i)) = x i; by_cases h : i = j <;> simp [h]
  right_inv x := by ext i; change (if i = j then !(if i = j then !x i else x i) else (if i = j then !x i else x i)) = x i; by_cases h : i = j <;> simp [h]

@[simp] lemma slide_apply (n : ℤ) (x : Fiber) (i : ℤ) : slide n x i = x (n+i) := rfl
@[simp] lemma toggle_apply (j : ℤ) (x : Fiber) (i : ℤ) : toggle j x i = if i = j then !x i else x i := rfl
@[simp] lemma slide_zero : slide 0 = 1 := by ext x i; exact congrArg x (zero_add i)

lemma slide_add (n m : ℤ) : slide (n + m) = slide n * slide m := by
  ext x i; change x (n + m + i) = x (m + (n + i)); congr 1; omega

def gen : Letter → Equiv.Perm Fiber
  | .idle => 1
  | .right => slide 1
  | .left => slide (-1)
  | .flip => toggle 0

@[simp] lemma gen_idle : gen .idle = 1 := rfl

def revLetter : Letter → Letter
  | .idle => .idle
  | .right => .left
  | .left => .right
  | .flip => .flip

@[simp] lemma gen_rev (a : Letter) : gen (revLetter a) = (gen a)⁻¹ := by cases a <;> rfl

def readWord : List Letter → Equiv.Perm Fiber
  | [] => 1
  | a :: l => readWord l * gen a

@[simp] lemma read_nil : readWord [] = 1 := rfl
@[simp] lemma read_cons (a : Letter) (l : List Letter) : readWord (a :: l) = readWord l * gen a := rfl

@[simp] lemma read_append (l m : List Letter) : readWord (l ++ m) = readWord m * readWord l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_assoc]

lemma read_rev (l : List Letter) : readWord (l.reverse.map revLetter) = (readWord l)⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.reverse_cons, List.map_append, read_append, List.map_cons, List.map_nil, read_cons, read_nil, one_mul, gen_rev, ih, mul_inv_rev]

lemma read_replicate (a : Letter) (k : ℤ) (ha : gen a = slide k) (m : ℕ) :
      readWord (List.replicate m a) = slide (m * k) := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ, read_cons, ih, ha, ← slide_add]; congr 1; push_cast; ring

lemma words_slide (n : ℤ) : ∃ w, readWord w = slide n := by
  cases n with
  | ofNat m => exact ⟨_, by simpa using read_replicate .right 1 rfl m⟩
  | negSucc m => exact ⟨_, by simpa [Int.negSucc_eq, Int.natCast_succ] using read_replicate .left (-1) rfl (m+1)⟩

lemma words_toggle (j : ℤ) : ∃ w, readWord w = toggle j := by
  obtain ⟨l, hl⟩ := words_slide j
  obtain ⟨m, hm⟩ := words_slide (-j)
  refine ⟨l ++ [.flip] ++ m, ?_⟩
  simp only [read_append, read_cons, read_nil, one_mul, hl, hm]
  ext x i
  change (if -j + i = 0 then !x (j + (-j + i)) else x (j + (-j + i))) = _
  simp [show -j + i = 0 ↔ i = j by omega, show j + (-j + i) = i by omega]

lemma words_universal (s : Finset ℤ) : ∃ L : List (List Letter), ∀ x y : Fiber,
    ∃ w ∈ L, ∀ i ∈ s, readWord w x i = y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[[]], fun x y => ⟨[], by simp⟩⟩
  | insert j s hj ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨m, hm⟩ := words_toggle j
    refine ⟨L ++ L.map (fun w => w ++ m), fun x y => ?_⟩
    obtain ⟨l, hlL, hl⟩ := hL x y
    by_cases he : readWord l x j = y j
    · refine ⟨l, List.mem_append_left _ hlL, ?_⟩
      simpa [Finset.mem_insert, or_imp, forall_and] using And.intro he hl
    refine ⟨l ++ m, List.mem_append_right _ (List.mem_map_of_mem hlL), ?_⟩
    intro i hi
    rw [read_append, hm, Equiv.Perm.mul_apply, toggle_apply]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [if_pos rfl]; cases h : readWord l x i <;> cases h' : y i <;> simp_all
    · rw [if_neg (by intro hh; subst i; exact hj hi), hl i hi]

lemma read_agree (l : List Letter) (x y : Fiber) (R : ℤ)
    (h : ∀ i : ℤ, -R - l.length ≤ i → i ≤ R + l.length → x i = y i) :
    ∀ i : ℤ, -R ≤ i → i ≤ R → readWord l x i = readWord l y i := by
  induction l generalizing x y with
  | nil => simpa using h
  | cons a l ih =>
    simp only [read_cons, Equiv.Perm.mul_apply]
    apply ih
    intro i hi₁ hi₂
    simp only [List.length_cons, Nat.cast_succ] at h
    cases a with
    | idle => exact h i (by omega) (by omega)
    | right => exact h (1+i) (by omega) (by omega)
    | left => exact h (-1+i) (by omega) (by omega)
    | flip => simp only [gen, toggle_apply, h i (by omega) (by omega)]

def off (x y : Fiber) (j : ℤ) : Prop := ∀ i : ℤ, i ≠ j → x i = y i

lemma off_gen (a : Letter) {x y : Fiber} {j : ℤ} (h : off x y j) : ∃ k, off (gen a x) (gen a y) k := by
  cases a with
  | idle => exact ⟨j,h⟩
  | right => exact ⟨j-1, fun i hi => h (1+i) (by omega)⟩
  | left => exact ⟨j+1, fun i hi => h (-1+i) (by omega)⟩
  | flip => exact ⟨j, fun i hi => by simp only [gen, toggle_apply, h i hi]⟩

-- Execute each control and undo it before starting the next one.
def rounds (L : List (List Letter)) : List Letter := L.flatMap (fun w => w ++ w.reverse.map revLetter ++ [.idle])

@[simp] lemma read_rounds (L : List (List Letter)) : readWord (rounds L) = 1 := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    change readWord ((w ++ w.reverse.map revLetter ++ [.idle]) ++ rounds L) = 1
    simp only [read_append, ih, read_rev, read_cons, read_nil, gen_idle, one_mul, inv_mul_cancel]

lemma rounds_prefix {L : List (List Letter)} {w : List Letter} (hw : w ∈ L) :
    ∃ p q, rounds L = p ++ q ∧ readWord p = readWord w := by
  induction L with
  | nil => simp at hw
  | cons u L ih =>
    change ∃ p q, (u ++ u.reverse.map revLetter ++ [.idle]) ++ rounds L = p ++ q ∧ readWord p = readWord w
    rcases List.mem_cons.mp hw with hu | hw
    · subst u
      exact ⟨w, w.reverse.map revLetter ++ [.idle] ++ rounds L, by simp [List.append_assoc], rfl⟩
    · obtain ⟨p,q,hpq,hread⟩ := ih hw
      refine ⟨(u ++ u.reverse.map revLetter ++ [.idle]) ++ p, q, ?_, ?_⟩
      · rw [hpq]; simp only [List.append_assoc]
      · simp only [read_append, hread, read_rev, read_cons, read_nil, gen_idle, inv_mul_cancel, mul_one]

lemma mem_rounds {L : List (List Letter)} {a : Letter} (h : [a] ∈ L) : a ∈ rounds L := by
  exact List.mem_flatMap.mpr ⟨[a],h, by simp⟩

section Tiles
variable {A : Type}

def matchWord (b : Seq A) (t : ℤ) (w : List A) : Prop :=
  ∀ (i : ℕ) (hi : i < w.length), b (t + i) = w[i]

lemma match_append (b : Seq A) (t : ℤ) (l m : List A) :
    matchWord b t (l ++ m) ↔ matchWord b t l ∧ matchWord b (t + l.length) m := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h' := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at h'
    · have h' := h (l.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega : l.length ≤ l.length + i)] at h'
      simpa [Int.natCast_add, add_assoc] using h'
  · rintro ⟨h₁,h₂⟩ i hi
    by_cases h : i < l.length
    · rw [List.getElem_append_left h]; exact h₁ i h
    · rw [List.getElem_append_right (by omega : l.length ≤ i)]
      have h' := h₂ (i - l.length) (by simp at hi; omega)
      convert h' using 2 <;> omega

lemma match_single (b : Seq A) (t : ℤ) (a : A) : matchWord b t [a] ↔ b t = a := by
  constructor
  · intro h; simpa using h 0 (by simp)
  · intro h i hi; have : i = 0 := by simpa using hi
    subst i; simpa using h

def blocks (w l : List A) : List A := l.flatMap fun a => w ++ [a]

@[simp] lemma blocks_nil (w : List A) : blocks w [] = [] := rfl
@[simp] lemma blocks_cons (w : List A) (a : A) (l : List A) :
    blocks w (a :: l) = (w ++ [a]) ++ blocks w l := rfl
@[simp] lemma blocks_app (w l m : List A) : blocks w (l ++ m) = blocks w l ++ blocks w m := by
  simp [blocks]

@[simp] lemma blocks_len (w l : List A) : (blocks w l).length = (w.length + 1) * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_succ, add_comm, add_assoc]

lemma match_expand (b : Seq A) (t : ℤ) (w l : List A) (h : matchWord b t (blocks w l ++ w)) :
    ∀ i : ℕ, i ≤ l.length → matchWord b (t + (w.length + 1 : ℤ) * i) w := by
  induction l generalizing t with
  | nil =>
    intro i hi
    have hz : i = 0 := by simpa using hi
    subst i
    simpa using h
  | cons a l ih =>
    rw [blocks_cons, List.append_assoc (w ++ [a])] at h
    obtain ⟨h₁,h₂⟩ := (match_append ..).mp h
    intro i hi
    cases i with
    | zero => simpa using ((match_append ..).mp h₁).1
    | succ i =>
      have h' := ih _ h₂ i (by simpa using hi)
      have he : t + (w.length + 1 : ℤ) * (i+1 : ℕ) = t + ((w ++ [a]).length : ℕ) + (w.length + 1 : ℤ) * i := by
        simp [Nat.cast_succ]; ring
      rw [he]; exact h'

def tiled (w : List A) : Set (Seq A) :=
  {b | ∃ r : Fin (w.length + 1), ∀ n : ℤ, matchWord b (r.val + (w.length + 1 : ℤ) * n) w}

lemma tiled_periodic [Inhabited A] (w : List A) (a : A) :
    (fun i : ℤ => (w ++ [a])[(i % (w.length + 1 : ℤ)).toNat]!) ∈ tiled w := by
  refine ⟨⟨0, by omega⟩, fun n i hi => ?_⟩
  simp only [Int.ofNat_zero, zero_add, Int.add_emod, Int.mul_emod_right, Int.emod_emod]
  have hm : (i : ℤ) % (w.length + 1 : ℤ) = i := Int.emod_eq_of_lt (by omega) (by omega)
  have he : ((i : ℤ) % (w.length + 1 : ℤ)).toNat = i := congrArg Int.toNat hm
  have h' : i < (w ++ [a]).length := by simp; omega
  rw [he, getElem!_pos (w ++ [a]) i h', List.getElem_append_left hi]

lemma tiled_expand (w l : List A) : tiled (blocks w l ++ w) ⊆ tiled w := by
  intro b hb
  obtain ⟨r,hr⟩ := hb
  let P : ℤ := w.length + 1
  let M : ℤ := l.length + 1
  have hP : 0 < P := by dsimp [P]; omega
  have hM : 0 < M := by dsimp [M]; omega
  have hp : ((blocks w l ++ w).length : ℤ) + 1 = P * M := by
    simp [P,M,Nat.cast_add]; ring
  let R : ℤ := (r.val : ℤ) % P
  have hR₀ : 0 ≤ R := Int.emod_nonneg _ (by omega)
  have hR₁ : R < P := Int.emod_lt_of_pos _ hP
  refine ⟨⟨R.toNat, by omega⟩, ?_⟩
  intro n
  let z : ℤ := n - (r.val : ℤ) / P
  let j : ℤ := z % M
  have hj₀ : 0 ≤ j := Int.emod_nonneg _ (by omega)
  have hj₁ : j < M := Int.emod_lt_of_pos _ hM
  have h := match_expand b _ w l (hr (z/M)) j.toNat (by omega)
  have hj' : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj₀
  have hR' : (R.toNat : ℤ) = R := Int.toNat_of_nonneg hR₀
  change matchWord b ((R.toNat : ℤ) + P * n) w
  rw [hR']
  change matchWord b ((r.val : ℤ) + (((blocks w l ++ w).length : ℤ) + 1) * (z/M) + P * j.toNat) w at h
  rw [hp, hj'] at h
  have h₁ := Int.emod_add_mul_ediv z M
  have h₂ := Int.emod_add_mul_ediv (r.val : ℤ) P
  change j + M * (z / M) = z at h₁
  change R + P * ((r.val : ℤ) / P) = r.val at h₂
  have he : R + P * n = (r.val : ℤ) + P * M * (z / M) + P * j := by
    have hz : n = z + (r.val : ℤ) / P := by dsimp [z]; omega
    rw [hz]
    linear_combination h₂ - P * h₁
  rw [he]; exact h

lemma tiled_shift (w : List A) {b : Seq A} (hb : b ∈ tiled w) (n : ℤ) :
    (fun i => b (n+i)) ∈ tiled w := by
  obtain ⟨r,hr⟩ := hb
  let P : ℤ := w.length + 1
  have hP : 0 < P := by dsimp [P]; omega
  let s : ℤ := (r.val : ℤ) - n
  let R : ℤ := s % P
  have hR₀ : 0 ≤ R := Int.emod_nonneg _ (by omega)
  have hR₁ : R < P := Int.emod_lt_of_pos _ hP
  refine ⟨⟨R.toNat, by omega⟩, ?_⟩
  intro m i hi
  change b (n + ((R.toNat : ℤ) + P * m + i)) = w[i]
  rw [← hr (m - s / P) i hi]
  congr 1
  have h := Int.emod_add_mul_ediv s P
  change R + P * (s/P) = (r.val : ℤ) - n at h
  rw [Int.toNat_of_nonneg hR₀]
  change n + (R + P * m + i) = (r.val : ℤ) + P * (m - s/P) + i
  rw [mul_sub]
  omega

lemma match_closed [TopologicalSpace A] [T2Space A] (t : ℤ) (w : List A) :
    IsClosed {b : Seq A | matchWord b t w} := by
  have he : {b : Seq A | matchWord b t w} = ⋂ (i : ℕ) (hi : i < w.length), {b : Seq A | b (t+i) = w[i]} := by ext b; simp [matchWord]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun hi => isClosed_eq (continuous_apply _) continuous_const

lemma tiled_closed [TopologicalSpace A] [T2Space A] (w : List A) : IsClosed (tiled w) := by
  have he : tiled w = ⋃ (r : Fin (w.length+1)), ⋂ n : ℤ, {b : Seq A | matchWord b (r.val + (w.length + 1 : ℤ) * n) w} := by ext b; simp [tiled]
  rw [he]
  exact isClosed_iUnion_of_finite fun r => isClosed_iInter fun n => match_closed _ _

lemma tiled_window (w : List A) {b : Seq A} (hb : b ∈ tiled w) (R : ℤ) (_hR : 0 ≤ R) (hw : 2*R < w.length) :
    ∃ t : ℤ, ∃ a : A, t ≤ -R ∧ R < t + ((w ++ [a] ++ w).length : ℕ) ∧ matchWord b t (w ++ [a] ++ w) := by
  obtain ⟨r,hr⟩ := hb
  let P : ℤ := w.length + 1
  let z : ℤ := -R - r.val
  let j : ℤ := z / P
  let t : ℤ := r.val + P * j
  let a := b (t + w.length)
  have hP : 0 < P := by dsimp [P]; omega
  have h₁ := Int.emod_nonneg z (show P ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos z hP
  have h₃ := Int.emod_add_mul_ediv z P
  have ht : z % P + t = -R := by dsimp [t,z,j] at *; omega
  have ht' : t + ((w ++ [a]).length : ℕ) = r.val + P * (j+1) := by simp [P,t,Nat.cast_add,mul_add,add_assoc]
  refine ⟨t,a,by omega, ?_, ?_⟩
  · have hl : (((w ++ [a] ++ w).length : ℕ) : ℤ) = 2*(w.length : ℤ)+1 := by simp [Nat.cast_add]; ring
    rw [hl]
    change z % P < (w.length : ℤ)+1 at h₂
    omega
  · apply (match_append ..).mpr
    refine ⟨(match_append ..).mpr ⟨hr j, (match_single ..).mpr rfl⟩, ?_⟩
    rw [ht']; exact hr (j+1)

lemma match_mimic (b c : Seq A) (s t : ℤ) (w : List A) (hb : matchWord b s w) (hc : matchWord c t w) :
    ∀ i : ℤ, s ≤ i → i < s + w.length → c (t + (i-s)) = b i := by
  intro i hi h'i
  let j := (i-s).toNat
  have hj : (j : ℤ) = i-s := Int.toNat_of_nonneg (by omega)
  have hj' : j < w.length := by omega
  rw [← hj, hc j hj', ← hb j hj']
  congr 1; omega

lemma blocks_subword (w l : List A) (a : A) (h : a ∈ l) :
    ∃ p q : List A, blocks w l ++ w = p ++ (w ++ [a] ++ w) ++ q := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · cases l with
      | nil => exact ⟨[], [], by simp⟩
      | cons d l => exact ⟨[], [d] ++ blocks w l ++ w, by simp [List.append_assoc]⟩
    · obtain ⟨p,q,hpq⟩ := ih h
      exact ⟨(w++[c])++p,q, by rw [blocks_cons,List.append_assoc,hpq]; simp [List.append_assoc]⟩

end Tiles

lemma compact_inter {X : Type} [TopologicalSpace X] [CompactSpace X]
    (C : ℕ → Set X) (hc : ∀ n, IsClosed (C n)) (hd : Antitone C)
    (hn : ∀ n, (C n).Nonempty) : (⋂ n, C n).Nonempty := by
  exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hd.directed_ge hn (fun n => (hc n).isCompact) hc

lemma read_blocks (w l : List Letter) (hw : readWord w = 1) : readWord (blocks w l) = readWord l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, hw]

noncomputable def controls (k : ℕ) (w : List Letter) : List (List Letter) :=
  [[.idle], [.right], [.left], [.flip], List.replicate (2*k+1) .right] ++
    (words_universal (Finset.Icc (-((k : ℤ)+w.length)) ((k : ℤ)+w.length))).choose

-- The previous word acts trivially on the fiber, so it can be inserted between controls.
noncomputable def word : ℕ → List Letter
  | 0 => [.idle]
  | k+1 => blocks (word k) (rounds (controls k (word k))) ++ word k

lemma in_rounds (k : ℕ) (w : List Letter) (a : Letter) : a ∈ rounds (controls k w) := by
  apply mem_rounds
  cases a <;> simp [controls]

lemma word_neutral (k : ℕ) : readWord (word k) = 1 := by
  induction k with
  | zero => simp [word]
  | succ k ih => simp [word, read_blocks _ _ ih, ih]

lemma word_len (k : ℕ) : k < (word k).length := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    have h : 0 < (rounds (controls k (word k))).length := by
      have h' := in_rounds k (word k) .idle
      cases he : rounds (controls k (word k)) with
      | nil => simp [he] at h'
      | cons a l => simp
    have hp : 0 < ((word k).length + 1) * (rounds (controls k (word k))).length := Nat.mul_pos (by omega) h
    simp only [word, List.length_append, blocks_len]
    omega

def baseSet : Set (Seq Letter) := ⋂ k, tiled (word k)
abbrev Base := ↥baseSet
abbrev Space := Base × Fiber

lemma base_closed : IsClosed baseSet := isClosed_iInter fun k => tiled_closed (word k)

instance : CompactSpace Base := isCompact_iff_compactSpace.mp base_closed.isCompact

lemma base_nonempty : Nonempty Base := by
  have hd : Antitone (fun k => tiled (word k)) := antitone_nat_of_succ_le fun k => by
    change tiled (blocks (word k) (rounds (controls k (word k))) ++ word k) ⊆ tiled (word k)
    exact tiled_expand ..
  have hh := compact_inter (fun k => tiled (word k)) (fun k => tiled_closed _)
    hd (fun k => ⟨_, tiled_periodic (word k) Letter.idle⟩)
  obtain ⟨b,hb⟩ := hh
  exact ⟨⟨b,hb⟩⟩

lemma tile (b : Base) (k : ℕ) : b.val ∈ tiled (word k) := mem_iInter.mp b.property k

lemma tile_occ (b : Base) (k : ℕ) : ∃ t : ℤ, matchWord b.val t (word k) := by
  obtain ⟨r,hr⟩ := tile b k
  exact ⟨r.val, by simpa using hr 0⟩

def baseShift (n : ℤ) (b : Base) : Base :=
  ⟨fun i => b.val (n+i), mem_iInter.mpr fun k => tiled_shift _ (tile b k) n⟩

lemma baseShift_cont (n : ℤ) : Continuous (baseShift n) := by
  have hc : Continuous (fun b : Base => b.val) := continuous_subtype_val
  have hs : Continuous (fun b : Base => fun i : ℤ => b.val (n+i)) := by
    apply continuous_pi
    intro i
    exact (continuous_apply (n+i) : Continuous (fun b : Seq Letter => b (n+i))).comp hc
  exact hs.subtype_mk _

lemma gen_cont (a : Letter) : Continuous (gen a : Fiber → Fiber) := by
  apply continuous_pi
  intro i
  cases a with
  | idle => exact continuous_apply i
  | right => exact continuous_apply (1+i)
  | left => exact continuous_apply (-1+i)
  | flip =>
    change Continuous (fun x : Fiber => if i = 0 then !x i else x i)
    by_cases h : i = 0
    · simp only [if_pos h]
      exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i)
    · simp only [if_neg h]
      exact continuous_apply i

lemma gen_cont_of {X : Type} [TopologicalSpace X] {a : X → Letter} {v : X → Fiber}
    (ha : Continuous a) (hv : Continuous v) : Continuous fun x => gen (a x) (v x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have he : ∀ᶠ y in 𝓝 x, a y = a x := ha.continuousAt ((isOpen_discrete ({a x} : Set Letter)).mem_nhds (mem_singleton _))
  exact ((gen_cont (a x)).comp hv).continuousAt.congr (he.mono fun y hy => by
    change gen (a x) (v y) = gen (a y) (v y)
    rw [hy])

def step : Space ≃ₜ Space where
  toFun x := (baseShift 1 x.1, gen (x.1.val 0) x.2)
  invFun x := (baseShift (-1) x.1, gen (revLetter (x.1.val (-1))) x.2)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact congrArg x.1.val (show 1 + (-1+i) = i by omega)
    · change gen (revLetter (x.1.val (1 + -1))) (gen (x.1.val 0) x.2) = x.2
      rw [show (1 : ℤ) + -1 = 0 by norm_num, gen_rev]
      exact (gen (x.1.val 0)).symm_apply_apply x.2
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact congrArg x.1.val (show -1 + (1+i) = i by omega)
    · change gen (x.1.val (-1 + 0)) (gen (revLetter (x.1.val (-1))) x.2) = x.2
      rw [add_zero, gen_rev]
      exact (gen (x.1.val (-1))).apply_symm_apply x.2
  continuous_toFun := ((baseShift_cont 1).comp continuous_fst).prodMk
    (gen_cont_of ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)) continuous_snd)
  continuous_invFun := ((baseShift_cont (-1)).comp continuous_fst).prodMk
    (gen_cont_of ((continuous_of_discreteTopology (f := revLetter)).comp
      ((continuous_apply (-1)).comp (continuous_subtype_val.comp continuous_fst))) continuous_snd)

def F (n : ℤ) (x : Space) : Space := (step.toEquiv ^ n) x

lemma F_add (n m : ℤ) (x : Space) : F (n+m) x = F m (F n x) := by
  unfold F; rw [add_comm, zpow_add, Equiv.Perm.mul_apply]

@[simp] lemma F_zero (x : Space) : F 0 x = x := by simp [F]
@[simp] lemma F_one (x : Space) : F 1 x = step x := by simp [F]
@[simp] lemma F_neg_one (x : Space) : F (-1) x = step.symm x := by simp [F]

lemma F_base (n : ℤ) (x : Space) (i : ℤ) : (F n x).1.val i = x.1.val (n+i) := by
  induction n using Int.induction_on generalizing i with
  | zero => simp
  | succ n hn =>
    rw [F_add, F_one]
    change (F n x).1.val (1+i) = _
    rw [hn]
    exact congrArg x.1.val (by omega)
  | pred n hn =>
    rw [sub_eq_add_neg, F_add, F_neg_one]
    change (F (-(n : ℤ)) x).1.val (-1+i) = _
    rw [hn]
    exact congrArg x.1.val (by omega)

lemma run_match (x : Space) (t : ℤ) (l : List Letter) (h : matchWord x.1.val t l) :
    (F (t + l.length) x).2 = readWord l (F t x).2 := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    change matchWord x.1.val t ([a] ++ l) at h
    obtain ⟨ha, hl⟩ := (match_append ..).mp h
    have ha' := (match_single ..).mp ha
    have hstep : (F (t+1) x).2 = gen a (F t x).2 := by
      rw [F_add, F_one]
      change gen ((F t x).1.val 0) (F t x).2 = _
      rw [F_base, add_zero, ha']
    have he : t + ((a :: l).length : ℕ) = t + 1 + l.length := by simp; omega
    rw [he, ih (t+1) hl, hstep, read_cons, Equiv.Perm.mul_apply]

lemma F_off (x y : Space) (n : ℤ) (hb : x.1 = y.1) (h : ∃ j, off x.2 y.2 j) :
    ∃ j, off (F n x).2 (F n y).2 j := by
  induction n using Int.induction_on with
  | zero => simpa using h
  | succ n hn =>
    rw [F_add, F_add, F_one, F_one]
    change ∃ j, off (gen ((F n x).1.val 0) (F n x).2) (gen ((F n y).1.val 0) (F n y).2) j
    have he : (F n x).1.val 0 = (F n y).1.val 0 := by rw [F_base, F_base, hb]
    rw [← he]
    obtain ⟨j,hj⟩ := hn
    exact off_gen _ hj
  | pred n hn =>
    rw [sub_eq_add_neg, F_add, F_add, F_neg_one, F_neg_one]
    let m : ℤ := -(n : ℤ)
    change ∃ j, off (gen (revLetter ((F m x).1.val (-1))) (F m x).2) (gen (revLetter ((F m y).1.val (-1))) (F m y).2) j
    have he : (F m x).1.val (-1) = (F m y).1.val (-1) := by rw [F_base, F_base, hb]
    rw [← he]
    obtain ⟨j,hj⟩ := hn
    exact off_gen _ hj

lemma control_run (x : Space) (k : ℕ) (t : ℤ) (h : matchWord x.1.val t (word (k+1)))
    (v : List Letter) (hv : v ∈ controls k (word k)) :
    ∃ s : ℤ, matchWord x.1.val s (word k) ∧ (F s x).2 = readWord v (F t x).2 := by
  obtain ⟨p,q,hpq,hr⟩ := rounds_prefix hv
  change matchWord x.1.val t (blocks (word k) (rounds (controls k (word k))) ++ word k) at h
  rw [hpq, blocks_app, List.append_assoc] at h
  obtain ⟨hp,hq⟩ := (match_append ..).mp h
  refine ⟨t + (blocks (word k) p).length, ?_, ?_⟩
  · simpa using match_expand _ _ _ _ hq 0 (Nat.zero_le _)
  · rw [run_match x t _ hp, read_blocks _ _ (word_neutral k), hr]

lemma hit (x y : Space) (R : ℤ) (hR : 0 ≤ R) : ∃ n : ℤ,
    (∀ i : ℤ, -R ≤ i → i ≤ R → (F n x).1.val i = y.1.val i) ∧
    (∀ i : ℤ, -R ≤ i → i ≤ R → (F n x).2 i = y.2 i) := by
  let k := (2*R).toNat
  have hk : 2*R = (k : ℤ) := (Int.toNat_of_nonneg (by omega : 0 ≤ 2*R)).symm
  obtain ⟨u,a,hu,hu',hy⟩ := tiled_window (word k) (tile y.1 k) R hR (by have h := word_len k; omega)
  obtain ⟨p,q,hpq⟩ := blocks_subword (word k) _ a (in_rounds k (word k) a)
  change word (k+1) = p ++ (word k ++ [a] ++ word k) ++ q at hpq
  let d := (p.length : ℤ) - u
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hd' : d ≤ (word (k+1)).length := by
    have hh := congrArg List.length hpq
    rw [List.length_append, List.length_append] at hh
    dsimp only [d]
    omega
  let l := (word (k+1)).take d.toNat
  have hdl : (l.length : ℤ) = d := by
    dsimp [l]
    rw [List.length_take, min_eq_left (by omega)]
    omega
  obtain ⟨t,ht⟩ := tile_occ x.1 (k+2)
  let v := (readWord l)⁻¹ y.2
  let B : ℤ := ((k+1 : ℕ) : ℤ) + (word (k+1)).length
  obtain ⟨c,hc,hcv⟩ := (words_universal (Finset.Icc (-B) B)).choose_spec (F t x).2 v
  have hcm : c ∈ controls (k+1) (word (k+1)) := List.mem_append_right _ hc
  obtain ⟨s,hs,hcs⟩ := control_run x (k+1) t ht c hcm
  have hs_take : matchWord x.1.val s l := by
    have he : (word (k+1)).take d.toNat ++ (word (k+1)).drop d.toNat = word (k+1) := List.take_append_drop _ _
    rw [← he] at hs
    exact ((match_append ..).mp hs).1
  refine ⟨s+d, ?_, ?_⟩
  · intro i hi hj
    rw [F_base]
    rw [hpq, List.append_assoc p] at hs
    have hsub := ((match_append ..).mp ((match_append ..).mp hs).2).1
    rw [show s+d+i = (s+p.length) + (i-u) by dsimp [d]; omega]
    exact match_mimic _ _ _ _ _ hy hsub i (by omega) (by omega)
  · intro i hi hj
    rw [← hdl, run_match x s l hs_take]
    have he := read_agree l (F s x).2 v R (by
      intro j h₁ h₂
      rw [hcs]
      apply hcv
      apply Finset.mem_Icc.mpr
      dsimp only [B]
      constructor <;> omega) i hi hj
    exact he.trans (congrArg (fun b : Fiber => b i) ((readWord l).apply_symm_apply y.2))

lemma approach (x : Space) : ∃ y : Space, y ≠ x ∧ ∀ R : ℕ, ∃ n : ℤ,
    (∀ i : ℤ, (F n y).1.val i = (F n x).1.val i) ∧
    ∀ i : ℤ, -(R : ℤ) ≤ i → i ≤ R → (F n y).2 i = (F n x).2 i := by
  let y : Space := (x.1, toggle 0 x.2)
  refine ⟨y, ?_, fun R => ?_⟩
  · intro he
    have he' := congrArg (fun z : Space => z.2 0) he
    change (!x.2 0) = x.2 0 at he'
    cases h : x.2 0 <;> simp_all
  obtain ⟨t,ht⟩ := tile_occ x.1 (R+1)
  have hv : List.replicate (2*R+1) Letter.right ∈ controls R (word R) := by simp [controls]
  have hb (n i : ℤ) : (F n y).1.val i = (F n x).1.val i := by rw [F_base,F_base]
  obtain ⟨j,hj⟩ := F_off y x t rfl ⟨0, fun i hi => if_neg hi⟩
  by_cases h : -(R : ℤ) ≤ j ∧ j ≤ R
  · obtain ⟨p,q,hpq,hread⟩ := rounds_prefix hv
    change matchWord x.1.val t (blocks (word R) (rounds (controls R (word R))) ++ word R) at ht
    rw [hpq, blocks_app, List.append_assoc] at ht
    have hx := ((match_append ..).mp ht).1
    have hy : matchWord y.1.val t (blocks (word R) p) := hx
    refine ⟨t + (blocks (word R) p).length, hb _, fun i hi₁ hi₂ => ?_⟩
    rw [run_match y t _ hy, run_match x t _ hx, read_blocks _ _ (word_neutral R), hread, read_replicate _ 1 rfl, mul_one, slide_apply, slide_apply]
    apply hj
    push_cast
    omega
  · exact ⟨t, hb t, fun i hi hj' => hj i (by rintro rfl; exact h ⟨hi,hj'⟩)⟩

lemma cylinder_nhds {A : Type} [TopologicalSpace A] (x : Seq A) (s : Set (Seq A)) (hs : s ∈ 𝓝 x) :
    ∃ R : ℤ, 0 ≤ R ∧ ∀ y : Seq A, (∀ i : ℤ, -R ≤ i → i ≤ R → y i = x i) → y ∈ s := by
  rw [nhds_pi] at hs
  rcases Filter.mem_pi.mp hs with ⟨d, hd, f, hf, hfs⟩
  let R : ℕ := hd.toFinset.sup Int.natAbs
  refine ⟨R, by omega, fun y hy => hfs ?_⟩
  intro i hi
  have hle : i.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) (by simpa using hi)
  have he := hy i (by omega) (by omega)
  simpa [he] using mem_of_mem_nhds (hf i)

lemma prod_cyl (x : Space) (U : Set Space) (hU : U ∈ 𝓝 x) :
    ∃ R : ℤ, 0 ≤ R ∧ ∀ y : Space,
      (∀ i : ℤ, -R ≤ i → i ≤ R → y.1.val i = x.1.val i) →
      (∀ i : ℤ, -R ≤ i → i ≤ R → y.2 i = x.2 i) → y ∈ U := by
  rw [nhds_prod_eq] at hU
  obtain ⟨V,hV,W,hW,hVW⟩ := Filter.mem_prod_iff.mp hU
  rw [nhds_subtype] at hV
  obtain ⟨T,hT,hTV⟩ := Filter.mem_comap.mp hV
  obtain ⟨r,hr,hTr⟩ := cylinder_nhds _ _ hT
  obtain ⟨s,hs,hWs⟩ := cylinder_nhds _ _ hW
  refine ⟨max r s, by omega, fun y hy hz => hVW ⟨hTV (hTr y.1.val ?_), hWs y.2 ?_⟩⟩
  · exact fun i h₁ h₂ => hy i (by omega) (by omega)
  · exact fun i h₁ h₂ => hz i (by omega) (by omega)

lemma minimal_step (x : Space) : DenseRange (fun n : ℤ => F n x) := by
  intro y
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨R,hR,hc⟩ := prod_cyl y U hU
  obtain ⟨n,hb,hf⟩ := hit x y R hR
  exact ⟨F n x, hc _ hb hf, mem_range_self n⟩

lemma cont_horo : Continuous horocycleElement := by
  apply continuous_quot_mk.comp
  apply Continuous.subtype_mk
  fun_prop

lemma not_horo_fiber {X : Type} [TopologicalSpace X] (f : X ≃ₜ X)
    (p : X → Fiber) (hp : Continuous p) (hmove : ∃ x i, p (f x) i ≠ p x i) :
    ¬ IsHorocycleTimeMap f := by
  rintro ⟨Γ, hd, hc, t, ht, h, he⟩
  obtain ⟨x,i,hi⟩ := hmove
  have hsur : Function.Surjective (QuotientGroup.mk : PSL2 → PSL2 ⧸ Γ) := QuotientGroup.mk_surjective
  obtain ⟨g,hg⟩ := hsur (h.symm x)
  have hx : h (QuotientGroup.mk g) = x := by rw [hg, h.apply_symm_apply]
  have hcont : Continuous (fun s : ℝ => p (h (QuotientGroup.mk (horocycleElement s * g))) i) := by
    exact (continuous_apply i).comp (hp.comp (h.continuous.comp (continuous_quot_mk.comp (cont_horo.mul continuous_const))))
  have hzero : horocycleElement 0 = 1 := by
    unfold horocycleElement
    change QuotientGroup.mk' _ _ = QuotientGroup.mk' _ 1
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hconst := (isPreconnected_range hcont).subsingleton (mem_range_self t) (mem_range_self 0)
  apply hi
  rw [← hx, he]
  simpa [hzero] using hconst

lemma step_moves : ∃ (x : Space) (i : ℤ), (step x).2 i ≠ x.2 i := by
  obtain ⟨b⟩ := base_nonempty
  obtain ⟨t,ht⟩ := tile_occ b 1
  obtain ⟨p,q,hpq⟩ := blocks_subword (word 0) _ .flip (in_rounds 0 (word 0) .flip)
  change word 1 = p ++ (word 0 ++ [.flip] ++ word 0) ++ q at hpq
  rw [hpq, List.append_assoc p] at ht
  have hsub := ((match_append ..).mp ((match_append ..).mp ht).2).1
  rw [List.append_assoc] at hsub
  have ha := (match_single ..).mp ((match_append ..).mp ((match_append ..).mp hsub).2).1
  refine ⟨(baseShift (t + p.length + (word 0).length) b, fun _ => false), 0, ?_⟩
  change gen (b.val (t + p.length + (word 0).length + 0)) (fun _ => false) 0 ≠ false
  rw [add_zero, ha]
  simp [gen]

lemma metric_piZ (A : Type) [TopologicalSpace A] [DiscreteTopology A] : TopologicalSpace.MetrizableSpace (Seq A) := by
  let hp : (ℤ → A) ≃ₜ (ℕ → A) := Homeomorph.piCongrLeft (Y := fun _ : ℕ => A) (Denumerable.eqv ℤ)
  letI : MetricSpace (ℕ → A) := PiNat.metricSpace
  exact hp.isEmbedding.metrizableSpace

noncomputable def metric : MetricSpace Space := by
  letI := metric_piZ Letter
  letI := metric_piZ Bool
  exact TopologicalSpace.metrizableSpaceMetric _

lemma dist_closed {X : Type} [t : TopologicalSpace X] (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = t) (ε : ℝ) :
    IsClosed {p : X × X | ε ≤ @dist X m.toDist p.1 p.2} := by
  subst t
  letI : MetricSpace X := m
  exact isClosed_le continuous_const continuous_dist

lemma uniform_cyl (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ x y : Space,
      (∀ i : ℤ, -(R : ℤ) ≤ i → i ≤ R → y.1.val i = x.1.val i) →
      (∀ i : ℤ, -(R : ℤ) ≤ i → i ≤ R → y.2 i = x.2 i) → @dist _ metric.toDist x y < ε := by
  let C (n : ℕ) : Set (Space × Space) := {p | ε ≤ @dist Space metric.toDist p.1 p.2 ∧
    ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → p.2.1.val i = p.1.1.val i ∧ p.2.2 i = p.1.2 i}
  have hc (n : ℕ) : IsClosed (C n) := by
    have he : C n = {p : Space × Space | ε ≤ @dist Space metric.toDist p.1 p.2} ∩
         ⋂ (i : ℤ) (_ : -(n : ℤ) ≤ i) (_ : i ≤ n),
           {p | p.2.1.val i = p.1.1.val i} ∩ {p | p.2.2 i = p.1.2 i} := by ext p; simp [C]
    rw [he]; apply (dist_closed metric rfl ε).inter
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    have ha : Continuous (fun x : Space => x.1.val i) := (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    have hb : Continuous (fun x : Space => x.2 i) := (continuous_apply i).comp continuous_snd
    exact (isClosed_eq (ha.comp continuous_snd) (ha.comp continuous_fst)).inter
      (isClosed_eq (hb.comp continuous_snd) (hb.comp continuous_fst))
  have hd : Antitone C := by
    intro n k hnk p hp
    exact ⟨hp.1, fun i hi hj => hp.2 i (by omega) (by omega)⟩
  by_contra! h
  have hn (n : ℕ) : (C n).Nonempty := by
    obtain ⟨x,y,hb,hf,hd⟩ := h n
    exact ⟨(x,y), hd, fun i hi hj => ⟨hb i hi hj,hf i hi hj⟩⟩
  obtain ⟨⟨x,y⟩,hxy⟩ := compact_inter C hc hd hn
  have hall (n : ℕ) : (x,y) ∈ C n := mem_iInter.mp hxy n
  have he (i : ℤ) := (hall i.natAbs).2 i (by omega) (by omega)
  have hEq : y = x := Prod.ext (Subtype.ext (funext fun i => (he i).1)) (funext fun i => (he i).2)
  have hle := (hall 0).1
  subst y
  letI : MetricSpace Space := metric
  change ε ≤ dist x x at hle
  rw [dist_self] at hle
  linarith

lemma proximal_step (x : Space) : ∃ y : Space, y ≠ x ∧
    ∀ ε : ℝ, 0 < ε → ∃ n : ℤ, @dist _ metric.toDist (F n x) (F n y) < ε := by
  obtain ⟨y,hy,h⟩ := approach x
  refine ⟨y,hy,fun ε hε => ?_⟩
  obtain ⟨R,hR⟩ := uniform_cyl ε hε
  obtain ⟨n,hb,hf⟩ := h R
  exact ⟨n,hR _ _ (fun i _ _ => hb i) hf⟩

end Q161

theorem OMA.solution : type_of% @OMA.S_mo_161249.main := by
  obtain ⟨b⟩ := Q161.base_nonempty
  refine ⟨Q161.Space, Q161.metric, ⟨(b,fun _ => false)⟩, ?_, Q161.step, ?_⟩
  · exact (inferInstance : CompactSpace Q161.Space)
  · exact ⟨Q161.minimal_step, Q161.proximal_step, Q161.not_horo_fiber Q161.step Prod.snd continuous_snd Q161.step_moves⟩