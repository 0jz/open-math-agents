import OMAStatements.S_oeis_a306384

/- Proof by @ilpoli. The two-window strategy is adapted from PianothShaveck's
   A323831 proof (https://github.com/lefttosolve2/open-math-agents/pull/139983).
   Here every digit pass is simultaneous and applied just once. The leading
   and trailing prefix tables certify descent of 100 * length + H + 20 * T
   on separated windows. Touching and overlapping windows are grouped by
   common boundary digits, then checked by packed, exact orbit iteration. -/


/-!
Digit rank for the single-pass doubling map.
The digit scan, its append and reversal lemmas, and decimal doubling below are from
PianothShaveck's A323831 proof at commit e37c8b30090de364875e50353a0be8e5a9fc76c1,
https://github.com/lefttosolve2/open-math-agents/pull/139983 .
-/
namespace SinglePass
open OMA.S_oeis_a306384
def scan (left : Option ℕ) (w : List ℕ) (right : Option ℕ) : List ℕ :=
  match w with
  | [] => []
  | a :: rest =>
    let next := rest.head?.or right
    let kept := scan (some a) rest right
    if left = some a ∨ next = some a then kept else a :: kept

theorem scan_append (left right : Option ℕ) (u v : List ℕ) :
    scan left (u ++ v) right =
      scan left u (v.head?.or right) ++ scan (u.getLast?.or left) v right := by
  induction u generalizing left with
  | nil => simp [scan, Option.or]
  | cons a u ih =>
    cases u with
    | nil =>
      simp only [List.cons_append, List.nil_append, scan, List.head?_nil,
        Option.none_or, List.getLast?_singleton, Option.some_or]
      split <;> rename_i h <;> simp only [h, if_true, if_false, List.nil_append, List.cons_append]
    | cons b u =>
      rw [List.cons_append, scan.eq_2 left right a, scan.eq_2 left (v.head?.or right) a, ih]
      simp only [List.cons_append, List.head?_cons, Option.some_or, List.getLast?_cons_cons]
      have same : (b :: u).getLast?.or (some a) = (b :: u).getLast?.or left := by
        cases e : (b :: u).getLast? <;> simp_all
      rw [same]
      let p := scan (some a) (b :: u) (v.head?.or right)
      let q := scan ((b :: u).getLast?.or left) v right
      change (if left = some a ∨ some b = some a then p ++ q else a :: (p ++ q)) =
        (if left = some a ∨ some b = some a then p else a :: p) ++ q
      by_cases h : left = some a ∨ some b = some a
      · simp only [if_pos h]
      · simp only [if_neg h, List.cons_append]

theorem scan_sublist (left right : Option ℕ) (u : List ℕ) :
    (scan left u right).Sublist u := by
  induction u generalizing left with
  | nil => simp [scan]
  | cons a u ih =>
    rw [scan]
    split
    · exact (ih (some a)).cons a
    · exact (ih (some a)).cons_cons a

def LastSingleton (u : List ℕ) (a : ℕ) : Prop :=
  ∃ r, u = r ++ [a] ∧ r.getLast? ≠ some a

theorem scan_change_right (left right : Option ℕ) (u : List ℕ) :
    scan left u right = scan left u none ∨
      ∃ v a, scan left u none = v ++ [a] ∧ LastSingleton u a ∧
        right = some a ∧ scan left u right = v := by
  induction u using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton u a ih =>
    rw [scan_append, scan_append]
    simp only [List.head?_cons, Option.some_or, scan, List.head?_nil, Option.or_none,
      Option.none_or]
    by_cases h : u.getLast?.or left = some a
    · left
      simp [h]
    · by_cases hr : right = some a
      · right
        refine ⟨scan left u (some a), a, ?_⟩
        have hs : u.getLast? ≠ some a := fun e => h (by simp [e])
        simp [h, hr, LastSingleton, hs]
      · left
        simp [h, hr]

def localPass (u : List ℕ) : List ℕ := scan none u none

theorem scan_reverse (left right : Option ℕ) (u : List ℕ) :
    scan right u.reverse left = (scan left u right).reverse := by
  induction u generalizing left right with
  | nil => simp [scan]
  | cons a u ih =>
    rw [List.reverse_cons, scan_append]
    simp only [List.head?_cons, Option.some_or, List.getLast?_reverse]
    rw [ih (some a) right, scan.eq_2 left right a, scan.eq_2 (u.head?.or right) left a]
    simp only [List.head?_nil, Option.none_or, scan.eq_1]
    by_cases h : left = some a ∨ u.head?.or right = some a
    · rw [if_pos h, if_pos (or_comm.mp h), List.append_nil]
    · rw [if_neg h, if_neg (fun hh => h (or_comm.mp hh)), List.reverse_cons]


theorem delRuns_some (w : List ℕ) (d c : ℕ) (hc : 0 < c) :
    delRuns (some (d,c)) w =
      (if c = 1 ∧ w.head? ≠ some d then [d] else []) ++ scan (some d) w none := by
  induction w generalizing d c with
  | nil => simp [delRuns, scan]
  | cons x w ih =>
    by_cases h : x = d
    · subst x
      simp [delRuns, scan, Option.or_none]
      simpa [show c ≠ 0 by omega] using ih d (c+1) (by omega)
    · simp [delRuns, h, Ne.symm h, ih _ _ (by decide : 0 < 1), scan, Option.or_none]
      split <;> simp_all

theorem delRuns_eq_scan (w : List ℕ) : delRuns none w = scan none w none := by
  cases w with
  | nil => rfl
  | cons x w =>
    rw [delRuns, delRuns_some w x 1 (by decide), scan.eq_2]
    simp only [true_and, Option.or_none, reduceCtorEq, false_or]
    split <;> simp_all

def doubleColumns (carry : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], carry)
  | d :: w =>
    let s := 2*d + carry
    let r := doubleColumns (s/10) w
    (s%10 :: r.1, r.2)

theorem doubleColumns_append (c : ℕ) (u v : List ℕ) :
    doubleColumns c (u ++ v) =
      ((doubleColumns c u).1 ++ (doubleColumns (doubleColumns c u).2 v).1,
        (doubleColumns (doubleColumns c u).2 v).2) := by
  induction u generalizing c with
  | nil => simp [doubleColumns]
  | cons d u ih => simp [doubleColumns, ih]

theorem doubleColumns_length (c : ℕ) (w : List ℕ) :
    (doubleColumns c w).1.length = w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons d w ih => simp [doubleColumns, ih]

theorem doubleColumns_digits (c : ℕ) (w : List ℕ) :
    ∀ a ∈ (doubleColumns c w).1, a < 10 := by
  induction w generalizing c with
  | nil => simp [doubleColumns]
  | cons d w ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ _ ha

theorem doubleColumns_carry {c : ℕ} (hc : c ≤ 1) {w : List ℕ}
    (hw : ∀ a ∈ w, a < 10) : (doubleColumns c w).2 ≤ 1 := by
  induction w generalizing c with
  | nil => exact hc
  | cons d w ih =>
    have hd := hw d (by simp)
    exact ih (by omega) (fun a ha => hw a (List.mem_cons_of_mem _ ha))

theorem doubleColumns_value (c : ℕ) (w : List ℕ) :
    Nat.ofDigits 10 (doubleColumns c w).1 + 10^w.length * (doubleColumns c w).2 =
      2*Nat.ofDigits 10 w + c := by
  induction w generalizing c with
  | nil => simp [doubleColumns]
  | cons d w ih =>
    have ihc := ih ((2*d+c)/10)
    have mod := Nat.mod_add_div (2*d+c) 10
    simp only [doubleColumns, Nat.ofDigits_cons, List.length_cons, pow_succ]
    simp only [Nat.mul_right_comm (10^w.length) 10]
    omega

def doubleHeadLE (c : ℕ) (w : List ℕ) : List ℕ :=
  let r := doubleColumns c w
  r.1 ++ if r.2 = 0 then [] else [r.2]

theorem doubleHeadLE_value (c : ℕ) (w : List ℕ) :
    Nat.ofDigits 10 (doubleHeadLE c w) = 2*Nat.ofDigits 10 w + c := by
  have h := doubleColumns_value c w
  by_cases z : (doubleColumns c w).2 = 0
  · simpa [doubleHeadLE, z] using h
  · simpa [doubleHeadLE, z, Nat.ofDigits_append, doubleColumns_length] using h

theorem doubleHeadLE_digits {c : ℕ} (hc : c ≤ 1) {w : List ℕ}
    (hw : ∀ a ∈ w, a < 10) : ∀ a ∈ doubleHeadLE c w, a < 10 := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact doubleColumns_digits _ _ _ h
  · have hb := doubleColumns_carry hc hw
    split at h
    · simp at h
    · simp only [List.mem_singleton] at h
      omega

theorem doubleHeadLE_append (c : ℕ) (u v : List ℕ) :
    doubleHeadLE c (u ++ v) =
      (doubleColumns c u).1 ++ doubleHeadLE (doubleColumns c u).2 v := by
  simp only [doubleHeadLE, doubleColumns_append, List.append_assoc]


theorem actual_step (n : ℕ) :
    f n = Nat.ofDigits 10 (scan none (Nat.digits 10 (2*n)) none) := by
  simp only [f, A321801, delRuns_eq_scan]

def hits (n : ℕ) : Prop := ∃ k : ℕ, f^[k] n = 0 ∨ f^[k] n = 1 ∨ f^[k] n = 5

theorem hits_of_progress (rank : ℕ → ℕ) (cut : ℕ)
    (base : ∀ n < cut, hits n)
    (progress : ∀ n, cut ≤ n → ∃ k, f^[k] n < cut ∨ rank (f^[k] n) < rank n) :
    ∀ n, hits n := by
  intro n
  induction n using (measure rank).wf.induction with
  | h n ih =>
    by_cases small : n < cut
    · exact base n small
    obtain ⟨k, hk⟩ := progress n (by omega)
    have rest : hits (f^[k] n) := hk.elim (base _) (ih _)
    obtain ⟨j,hj⟩ := rest
    refine ⟨j+k, ?_⟩
    simpa only [Function.iterate_add_apply] using hj

end SinglePass

namespace SinglePass
structure Table where
  root : Nat
  offset : Nat
  row : Nat → Nat

def child (t : Table) (node digit : Nat) : Nat :=
  ((t.row (node - t.offset)) >>> (10 + 13*digit)) % 8192

def ceiling (t : Table) (node : Nat) : Nat :=
  if node < t.offset then node else t.row (node - t.offset) % 1024

def readNode (t : Table) (node : Nat) : List Nat → Nat
  | [] => node
  | a::r => if node < t.offset then node else readNode t (child t node a) r

def worst (t : Table) (w : List Nat) : Nat := ceiling t (readNode t t.root w)

def localCheck (t : Table) (front : Bool) (value : Nat) (w : List Nat) : Bool :=
  let check := fun c =>
    let dbl := if front then (doubleHeadLE c w.reverse).reverse else (doubleColumns 0 w).1
    let retained := scan none dbl none
    let test := fun cut =>
      let kept := if cut then scan none dbl dbl.getLast? else retained
      let extra := if kept.length < retained.length then 1 else 0
      let piece := if front then kept.dropWhile (· == 0) else kept
      if front then decide (100*piece.length + worst t piece ≤ 100*(w.length + extra) + value + 19)
      else decide (5*piece.length + worst t piece + 1 ≤ 5*(w.length + extra) + value)
    test false && test true
  check 0 && (!front || check 1)

def validateAt (t : Table) (front : Bool) : Nat → Nat → List Nat → Bool
  | fuel, node, rev =>
    if node < t.offset then localCheck t front node rev.reverse
    else match fuel with
    | 0 => false
    | k+1 => (List.range 10).all fun d =>
        let next := child t node d
        decide (ceiling t next ≤ ceiling t node) && validateAt t front k next (d::rev)
def headGroup0 (i : ℕ) : ℕ := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x21810c086043021810c08609704b825c97 else 0x9400a02d000021810c0860630318c6) else (if i < 3 then 0x4c826413209905d005000c0000200000ba else 0x4580f807c01800c00c40b202d01680b48b)) else (if i < 6 then (if i < 5 then 0x2801400a00500280100080040020010050 else 0xc006003001800c006003001802e00985c) else (if i < 7 then 0x2f817c0ce0670338000000000000000067 else 0x1680b405a02d00c006003001802701384e))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x20000005602b01580ac05602b01580ac40 else 0x3f81fc0fe07f03f814c0a6053029814c7f) else (if i < 11 then 0x3501a8126093049824c126093049824c93 else 0x5582ac15601800c006003001800c0060ab)) else (if i < 14 then (if i < 13 then 0x3701b81840c206103081840c20610308c2 else 0x6203101880c406203941ca0e50728394e5) else (if i < 15 then 0x5b02d80d206903481700b805c02e0170b6 else 0x45022811408a0450248124092049024892)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x21810c0f207903c820c106083041820c83 else 0x2c01600b005802c01600b0058021810c58) else (if i < 19 then 0x15c0ae057033015866 else 0x1c00e009e04f027806c03601b00d806c4f)) else (if i < 22 then (if i < 21 then 0x6803401a00d00681640b20ad05682b4ad else 0x4b025812c09604b00641c20e104a0250e1) else (if i < 23 then 0x640fe07f03f81fc0fe07f03f81fc7f else 0x3701b80dc06e03702b815c0ae05702b8ae))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x4082041440a205102881440a20510288a2 else 0x6408200000a805441) else (if i < 27 then 0x2501284a else 0x11001c0000088000000000000000044)) else (if i < 30 then (if i < 29 then 0x5802c012804807a01d00000003d else 0x10018000000000011c09e04f030004c60) else (if i < 31 then 0x1b00d836 else 0x10008004002001018c0c606303d01e87a)))))
def headGroup1 (i : ℕ) : ℕ := (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x2b01580ac05602b02a81540aa05502a8aa else 0x4c826413209904c83641b20d906c8364d9) else (if i < 35 then 0x5602b01580ac05602b01580ac0668334cd else 0x2201100d806c015810008004002001006c)) else (if i < 38 then (if i < 37 then 0x4f02780a205102880ac05602b01580ac9e else 0x1580ac05602b01580ac0de06f01c80e46f) else (if i < 39 then 0x3901c80e407203901e80f407a03d01e87a else 0x1580ac05602b01580ac056061030818461))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x200100080040020010008004001580ac40 else 0x29814c02001000800f807c03e01f00f853) else (if i < 43 then 0x3e81f40fa07d03e829814c0a60530298a6 else 0x5f02f817c0be05f00ac05602b01580acbe)) else (if i < 46 then (if i < 45 then 0x40820410208104083541aa0d506a8354d5 else 0x64832419207c03e01f00f807c03e01f0c9) else (if i < 47 then 0x2b01580ac05602b023011808c04602308c else 0x3581ac0d606b03581580ac05602b01586b)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x3501a80d406a03501a80f207903481a479 else 0x25812c09604b02581880c4062031018862) else (if i < 51 then 0x3601b00d806c03603001800c00600300c0 else 0x1600b01e80f407a029c14e0a7053829cf4)) else (if i < 54 then (if i < 53 then 0x5801500a8248124092049024892 else 0x4a025012809404a02d416a0b505a82d4b5) else (if i < 55 then 0x3b01d80ec07603b023411a08d04682348d else 0x5f82fc17e0bf05f83801c00e00700380e0))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x2b815c0ae05702b81fc0fe07f01f00f87f else 0x5882c41620b105881900c80640320190b1) else (if i < 59 then 0x1f00f8104082041013009804c026013082 else 0x1f00f807c03e01f01d00e807403a01d074)) else (if i < 62 then (if i < 61 then 0x29814c0a605302980f807c03e01f00f853 else 0x3301980cc066033008c046023011808c66) else (if i < 63 then 0x6e03701b80dc06e023c11e08f047823cdc else 0x3e81f411808c04601f00f807c03e01f08c)))))
def headGroup2 (i : ℕ) : ℕ := (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 0x50028014041c20e107083841d07 else 0x49024812409204901440a2051028814492) else (if i < 67 then 0x2881440a2051028825412a09504a825495 else 0xd0025c12e09704b810015c0ae05702b0ae)) else (if i < 70 then (if i < 69 then 0x7683b43420c6028033419a0cd0668334ed else 0x100a002d03d03540800c20610308d5) else (if i < 71 then 0x6703380a00ce04c02643440ba05d02e8ce else 0x7283941ca0e507282d816c0720000110e5))) else (if i < 76 then (if i < 74 then (if i < 73 then 0x6a035021810c08603941ca0e507283950c else 0xa00500280500d200c434603b01d80ec8b) else (if i < 75 then 0x43821c10e08704381680b405a0d280a487 else 0x2c01600b005802c00c407a1a6000011067)) else (if i < 78 then (if i < 77 then 0x3401a00d006803401fc0fe07f026869c7f else 0x4d019c0ce02001000d806c03601b00d89a) else (if i < 79 then 0x24012009004802401400e408b04102088b else 0x1506a009804c026012c09604b025812c4c)))) else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 0x3702740001aa0d481740ba06003000009d else 0xb00100a004003d02a81540aa05502a8aa) else (if i < 83 then 0x33819c0ce0ad03b80580320400240050ad else 0x3301980cc066033005013c09e04a82549e)) else (if i < 86 then (if i < 85 then 0x3f01f80fc07e03f02101080840d58060ab else 0x2f01780bc05e02f01d00e807403a01d074) else (if i < 87 then 0x62831418a0c506280580320400240050c5 else 0x4d026813409a04d02b415a0ad05682b4ad))) else (if i < 92 then (if i < 90 then (if i < 89 then 0x6f03781bc0de04d012c09604b025812cde else 0x3d81ec14a0a5049827813c09e04f0278a5) else (if i < 91 then 0x65832c1960ba05d02e81740ba05d02e8cb else 0x71038816e05703f83b01d80ec07603b0ec)) else (if i < 94 then (if i < 93 then 0x4f027813c09e04f027813c09e0710388e2 else 0x65832c1960cb065847c23e11f08f847d1f) else (if i < 95 then 0xd81fc0a600302e80a009604b02001847f else 0x3a01d00e807403a00c8070049024812474)))))
def headGroup3 (i : ℕ) : ℕ := (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 0x6c83641b20d9028000014c0a605882c4d9 else 0x2800440dc1ac06103081840c20610308c2) else (if i < 99 then 0x5883c41f00f807c03e01f00f807c03e0f8 else 0x80040020010008003b41da0ed07683b500)) else (if i < 102 then (if i < 101 then 0xd683941ca0e507280000de07b0280000e5 else 0x83841c20e0f902c01ec1f20f9062031107) else (if i < 103 then 0x7083841c20e104e830c1860c3061830ce1 else 0xd701980cc066033027c13e09f04f827cb6))) else (if i < 108 then (if i < 106 then (if i < 105 then 0x2a01500a805402a01ec0f607b03580bc7b else 0x5902c81640b2059005c0de07b0280000b2) else (if i < 107 then 0x41820c10608304181a035e06f03781bc92 else 0x5502a81540aa05501e03621b0041820caa)) else (if i < 110 then (if i < 109 then 0x3d81ec16c0b605b02b415a0c50628248c5 else 0x4580ac0aa05502b01dc0ee07703b81dc8b) else (if i < 111 then 0x4c832019009505f02a811008b045822cc8 else 0x3581ac0e607300800bc05e02f03d81ec7b)))) else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 0x49024812409204902481b00d80510288d8 else 0x48824412209104882441220c90648324c9) else (if i < 115 then 0x5782bc15e0af05782bc15e0d6021810cd6 else 0x280274112089044822411208904482249d)) else (if i < 118 then (if i < 117 then 0x62831418a0c506283601b00d806c0360d8 else 0x4f827c13e09f04f80d806c03601b00d89f) else (if i < 119 then 0xd9015813c089044822411208904482249e else 0x20006000000010408204100c826c9b))) else (if i < 124 then (if i < 122 then (if i < 121 then 0x3e81f40fa06e0d9808c046023011808c7d else 0x1980cc06603301980cc0fe0d304e8274d3) else (if i < 123 then 0x7283941ca0e507283241920c90648324e5 else 0x1700b81ec0f607b03941ca0e50728394f6)) else (if i < 126 then (if i < 125 then 0x6d00f407a03d00cc06603301980ccad else 0x8b845c22e11705502c41620b105882c517) else (if i < 127 then 0x41009005c00804403881c411708b845d17 else 0x44022011008804401a80c603c006800088)))))
def headGroup4 (i : ℕ) : ℕ := (if i < 144 then (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then 0x4f827c13e09f04f81d00e807403501ec9f else 0x820410208104082041020810403d81ed04) else (if i < 131 then 0x3d81ec13209907683b41da0ed07683b4ed else 0x440220110088044037023811c091848d23)) else (if i < 134 then (if i < 133 then 0x53029814c0a605303bc1de0ef088044110 else 0x1c80e005000f039825812c1b504a0244e1) else (if i < 135 then 0x5302980f607b01586d80fe07f03f81fca6 else 0x5702b815c0ae05700940c40b505e8268bd))) else (if i < 140 then (if i < 138 then (if i < 137 then 0x6a83541aa0d506a820c36e0ae05702b8d5 else 0x7803c01e00f007802f417a0bd0140004f0) else (if i < 139 then 0x1c80e004a019039829814c0a60708384e1 else 0x5b02d810008004002043700a20510288b6)) else (if i < 142 then (if i < 141 then 0x7983cc18003b01c02d816c0b605b02d8f3 else 0x53029814c0a6053029814c0c406203ccf3) else (if i < 143 then 0x4f027813c05a02d01680b40a60530298a6 else 0x5e03d01e80f407a02f417a0bd05e82f4f4)))) else (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 0xdc807c044023007003400002d00301344d else 0x5408402c00000d43780000dd86e84a) else (if i < 147 then 0x100058000000020000000001901286f460 else 0x3401cc04a06701a808002a1be010802c73)) else (if i < 150 then (if i < 149 then 0x1702b818c0ac04004282348d else 0x4a817c0c4000000010403601900c826c9b) else (if i < 151 then 0x1f40ec06e027808c04002000800007d else 0xf813809604b01d80e005801503a821886))) else (if i < 156 then (if i < 154 then (if i < 153 then 0x3601b00d806c0498000000000000000093 else 0x410208104082041025412a09504a825495) else (if i < 155 then 0x3601b00d806c036031818c0c60410204c6 else 0x5882c41620b105880a40521bf0270138b1)) else (if i < 158 then (if i < 157 then 0x1582101b00a5052829414a0a50528294d8 else 0x2b815c0ae05702b818c0ac04404282348d) else (if i < 159 then 0x5102881440a205102540f608601d80e0a2 else 0x5982cc16608e04702881440a20510288b3)))))
def headGroup5 (i : ℕ) : ℕ := (if i < 176 then (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then 0x6503281940ca065027c13e09f04f827cca else 0x9784bc14c0a605302540f608601d80e12f) else (if i < 163 then 0x6203101880c4062046023011808c046118 else 0x5982cc1660b305982cc166107083841d07)) else (if i < 166 then (if i < 165 then 0x29814c1820c106083041820bf05f82fcc1 else 0x2b07001540aa05502a81540aa05502a8aa) else (if i < 167 then 0x80040020010008007041b20d9031814d00 else 0x7403a00a605302983541aa0d506a8354e8))) else (if i < 172 then (if i < 170 then (if i < 169 then 0x5602b03840cd066833419a0cd0668334cd else 0x7083841c20e1031814c1c20e105582ace1) else (if i < 171 then 0x648324192085042800000000000b80dcc9 else 0x73839c1ce0e708f847c23e11f08f847d1f)) else (if i < 174 then (if i < 173 then 0x2202343881c3025013809c04e02701389e else 0x13809c04e027013800006e063031814c63) else (if i < 175 then 0x3681b40da06d036815c0561c501e00ac6f else 0x2201100a00500e3000000000000b815c7a)))) else (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 0x49024812409204901800c00600e4071c92 else 0x2b40f407a03d00cc06603301980ccad) else (if i < 179 then 0x31815808808504f025412a09504a82549e else 0x800f439203e03a017c0be05f02f817c74)) else (if i < 182 then (if i < 181 then 0x3801c00e007003801cc0e6073000000073 else 0x4082041600b000000003940a60490198b0) else (if i < 183 then 0x3d01e80f407a03d00ac0560c00600228c0 else 0x13809c1620b105882a01500a805402a0b1))) else (if i < 188 then (if i < 186 then (if i < 185 then 0x4b825c12e09704b82f839602b01580acbe else 0x7883c41e20f107883c41e20f105682b4f1) else (if i < 187 then 0x2a02380f207903c81e40f207903c81e48e else 0x7a03d01e80f407a040c206103081840d03)) else (if i < 190 then (if i < 189 then 0x47023811c08e04702e01700b80600298c0 else 0x6f03781bc0de06f033419a0cd0668334de) else (if i < 191 then 0x7a83d41ea0ca065000000006a0490198f5 else 0x5882c41620b105881981ea0f507a83d4f5)))))
def headGroup6 (i : ℕ) : ℕ := (if i < 208 then (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then 0x1d81cc0bc05e02f014c0a605301f01d074 else 0x22811408a04b01681700b805c02e01705c) else (if i < 195 then 0x1200b905c83101880c40620310c4 else 0x7603b01d80ec07603b01d80ec025818cec)) else (if i < 198 then (if i < 197 then 0x29018c00000000002043980d506a8354d5 else 0x358310208104082042c21610b085842d0b) else (if i < 199 then 0x6b83e01f00f807c03e01f00f807c03e0f8 else 0x47023821810c086035c1ae0d706b835d0c))) else (if i < 204 then (if i < 202 then (if i < 201 then 0x8d046823411a08d043021810c02581ad1a else 0x7a03d01e80f407a03d01e80f405802c0f4) else (if i < 203 then 0xe681bc0f207903c81e40f207903c81e4c9 else 0x47023811c08e04702380fc07e00081088e)) else (if i < 206 then (if i < 205 then 0x3d81ec13a0a501f02081040820410208a5 else 0x45822c0d61cf0e7025812c09604b025896) else (if i < 207 then 0x6003001800c006003601b00d80528294d8 else 0x47023811c08e04703241920c90648324c9)))) else (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 0x4f027807c03e01f01a00d006803481a49e else 0x5e824413609b04d827813c09e04f0278bd) else (if i < 211 then 0x5602b01b60db06d80f807c0a80688344db else 0x210108084042021023811c08e04702388e)) else (if i < 214 then (if i < 213 then 0x3f01f80fc07e03f021810c086000008c86 else 0x5282941d60eb07582d416a0b505a82d4eb) else (if i < 215 then 0x5202901480a405203701b80dc06e0370dc else 0x6103081840c206103a40ac05602b0158e9))) else (if i < 220 then (if i < 218 then (if i < 217 then 0x29018c1600b0000027013809c04e0270b0 else 0x2801980dc06e03700e807403a000002c6e) else (if i < 219 then 0x3507400d2069058827013809c04e0270b1 else 0x2a01500a805402a00b005802c05702b8ae)) else (if i < 222 then (if i < 221 then 0x48024012009004801d81420810e880b8a1 else 0x2301180fa09207302c01600b005802c0e6) else (if i < 223 then 0x1b806c03201904d8424212109084842509 else 0x580000401d2045023411a08d0468234c0)))))
def headGroup7 (i : ℕ) : ℕ := (if i < 240 then (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then 0x9504a825412a09504a825412a04a82f52a else 0x7a83d41ea0f507a84a825412a09504a92a) else (if i < 227 then 0x43821c10e08704380000fa076047013c8e else 0x8b845c22e11708b823811c08e047023917)) else (if i < 230 then (if i < 229 then 0x47023811c08e04702b01580ac080040100 else 0x7783bc25e12f09784d826c13609b04d936) else (if i < 231 then 0x8104082041020810408246123091848d23 else 0x5482a41520a9054874c14e09a0520290f4))) else (if i < 236 then (if i < 234 then (if i < 233 then 0xea02481240920490248124092049024892 else 0x5c82e41720b905c823811c08e01f00f8b9) else (if i < 235 then 0x1c00b00da07504303201a00d005682b4d0 else 0x4b02581020c106083041820c10608304c1)) else (if i < 238 then (if i < 237 then 0x6803401a00d0068005002803b00a0050d0 else 0x5c82e41720b905c83d01e80f407a03d0f4) else (if i < 239 then 0x4a02503aa0b505a82d416a0b505a82d4b5 else 0x648324192069034824c126093049824cc9)))) else (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 0x83041820c0d3069807c09c04b02580ed06 else 0x5c82e41720b905c835c1ae0d7083041906) else (if i < 243 then 0x3681b40da06d03682e41720b905c82e4b9 else 0x5882c41620b105881b40da06d03681b4b1)) else (if i < 246 then (if i < 245 then 0x67833c20e107083841c20e107083841d07 else 0x6c83641b20d906c80f812a0a404a0250d9) else (if i < 247 then 0x1e00f007801400a87580b206103081848d else 0x1f00f809609707582e01700b805c02e0eb))) else (if i < 252 then (if i < 250 then (if i < 249 then 0x3b01d80d2066025815c08009805002c4b1 else 0x63031818c0c606302841420a10508284c6) else (if i < 251 then 0xa105082841420a102e41720b905c82e542 else 0x63031818c0c6063046823411a08d04691a)) else (if i < 254 then (if i < 253 then 0x6a03501a80d406903481a40d20690348d4 else 0x3301980cc06603303501a80d406a0350d4) else (if i < 255 then 0x3481a40d20bd05e82f417a0bd05e82f4bd else 0x5603b01d80ec07601d80ec069033018cec)))))
def headGroup8 (i : ℕ) : ℕ := (if i < 272 then (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then 0x7d83ec1f60fb07d81980cc0660330198fb else 0x5f82fc17e0bf05f875c1c00e00700380e0) else (if i < 259 then 0x33018c1e80f407a02f817c0be05f02f8f4 else 0x7a03d01e80f407a03d01e80f403b01d8f4)) else (if i < 262 then (if i < 261 then 0x6e03701b80dc06e026013009804c0260dc else 0x7d03e81f40fa07d03e81f40fa09904c932) else (if i < 263 then 0x2b81001300a00ec80f83b005302e8174b1 else 0x1805404a03501d80ec069033018c76))) else (if i < 268 then (if i < 266 then (if i < 265 then 0x35018c07c03e01f076809e03e01f00f882 else 0x2b815c0ae05702b818c0c606304282348d) else (if i < 267 then 0x3981cc0e6073039814c0a61dc01f076c74 else 0x580000400c0045023411a08d0468234c0)) else (if i < 270 then (if i < 269 then 0x11808c0a00500ee81440a2051024821c87 else 0x43021810c0860430000010000000000086) else (if i < 271 then 0x1200b905c81f414a04a03c81e4b9 else 0x4a025012809404a030c1860c30040000c3)))) else (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then 0x1f00f807c03e01f034c1a60d304e8274d3 else 0x1d00e807400000583101880c40620310c4) else (if i < 275 then 0x6883441a203e01f00f807c03e01f00f8d1 else 0x82041020810408203001800c0060030104)) else (if i < 278 then (if i < 277 then 0x33819c0ce0a105c023011808c0460230b8 else 0x65832c1960cb065802c1a60d305c82e4d3) else (if i < 279 then 0x84042021010808403741ba0dd06e837508 else 0x2501e42101080840420210108084042108))) else (if i < 284 then (if i < 282 then (if i < 281 then 0x2c01600b005802c01600b005e042810085 else 0x16008000028c1900cc0660330cc) else (if i < 283 then 0x7f83fc1fe0ff07f81940bc04b03b01f8ff else 0x4a02501280e807403a01d00e807403a0e8)) else (if i < 286 then (if i < 285 then 0x3b01f81ae0d708b845c22e11708b845d17 else 0x7503a8216057048842c21610b085842d0b) else (if i < 287 then 0x5082841420a1050847c23e11f08f847d1f else 0x8f847c23e11f08f81940bc04b03b01f91f)))))
def headGroup9 (i : ℕ) : ℕ := (if i < 304 then (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then 0x83841c20e107083830c1860c3061830d07 else 0xef023c10407e03f023011808c0460230dc) else (if i < 291 then 0x50828412209104880800100100018154a1 else 0x3481a40d206903b81e80f407a03d01e87a)) else (if i < 294 then (if i < 293 then 0x47023811c08e04702c01700b80288144b8 else 0x4f027813c09e04f01f80fc069034827c9f) else (if i < 295 then 0x7583ac1d60eb07582e01700b805c02e0eb else 0x3d81ec0f607b03d82440f807c03e01f091))) else (if i < 300 then (if i < 298 then (if i < 297 then 0x5882c41620b105881440a20510288144b1 else 0x6803401480a405202b815c0ae05702b8d0) else (if i < 299 then 0x2881440a205102882ec1c80e40720390e4 else 0x5f82fc17e0bf05f83b81dc0ee07703b8ee)) else (if i < 302 then (if i < 301 then 0x4c826413209904c800001000301a009c99 else 0x5c02e01700b805c03f81fc0fe07f03f8fe) else (if i < 303 then 0x7e03f00d206903481a40d206903481a4fc else 0x32817809607601b830c1860c30040000c3)))) else (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then 0x3e81f40fa1df03e006c00007c0620310c4 else 0x1f80fc07e03f01f80b81500c10608304c1) else (if i < 307 then 0x4482241680b404a005c0bc0750208040b4 else 0x49824c126093049826c1360ac03e817cac)) else (if i < 310 then (if i < 309 then 0x2c81640b205902c82401200a507c83e4f9 else 0xf000000000800000cc0fe0d304e8274d3) else (if i < 311 then 0x9e84f427a13d09e802015007206801b13d else 0x5f82fc17e0bf05f82fc226113089844d13))) else (if i < 316 then (if i < 314 then (if i < 313 then 0x81040820410208105082841420a1050942 else 0x8a845426c13609b04d826c13609b04d936) else (if i < 315 then 0xf002e81740ad05682dc16e0b705b82dd07 else 0x5082841420a105081440a20510288144a1)) else (if i < 318 then (if i < 317 then 0x6d836c1c60e307183001800c00600300e3 else 0x5482a41520a904a02501940d406a0350d4) else (if i < 319 then 0x53829c14e0a705383201900c80640320c8 else 0x6e03701b80dc06e01f00f807c03e01f0dc)))))
def headGroup10 (i : ℕ) : ℕ := (if i < 336 then (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then 0x8c846423211908c83981cc0e6073039919 else 0x7503a81d40ea075046423211908c846519) else (if i < 323 then 0x7103881c40e2071046823411a08d04691a else 0x2881441500a805b829c14e0a7053829cb7)) else (if i < 326 then (if i < 325 then 0x4482800d806c03601d00e807403a01d0a0 else 0x2881440a205102881780bc0aa07f03f8fe) else (if i < 327 then 0x73839c1ce0e7073839c1ce0e7099039532 else 0x3e01f00f807c03e01a81a00d00680340d0))) else (if i < 332 then (if i < 330 then (if i < 329 then 0x5f82fc1fe0ff07f83fc1fe0ff07f83fcff else 0x6903cc1e60f307983cc1e60f307983ccf3) else (if i < 331 then 0x1581e406607602f041c20e107083841d07 else 0x83841c20e107083802411208904481f107)) else (if i < 334 then (if i < 333 then 0x86843421a10d086851428a1450a2851545 else 0x2881440d41e103301c00e007003801c092) else (if i < 335 then 0x3301a80a600000882ac1660b306201dcc4 else 0x4822411208903e00fc0f203303b017889)))) else (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then 0xf1017c0c405102881440a2051028826c9b else 0x2881f40ec06e02881440a205102881447d) else (if i < 339 then 0x3b01d80ec07603b015c0a209805002c4b1 else 0x3301980cc06603301440a2051028821c87)) else (if i < 342 then (if i < 341 then 0x3201900c806403201700b805c04d02689a else 0x1b00d806c03601b018c0c606303c80d879) else (if i < 343 then 0xa005002801e00a000c00607d04b019496 else 0x48035c1420b801b01740ba08c0460230d7))) else (if i < 348 then (if i < 346 then (if i < 345 then 0x6b03581ac0d606b000001e01b0000000d6 else 0x7303981cc0e607302c01600b005802c0e6) else (if i < 347 then 0x7203901c80e407201440a20510288144e4 else 0x3d01e80f407a03d014c0a60b405a032ccb)) else (if i < 350 then (if i < 349 then 0xf00781cc0e6073028c1900cc0660330e6 else 0x2e817411808c046046c23611b08d846d1b) else (if i < 351 then 0x9d04e827413a09d00780e607f03081213a else 0x6e079817c1e506101ac1da1e407a878cf5)))))
def headGroup11 (i : ℕ) : ℕ := (if i < 368 then (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then 0x3f81301a81e80f3826023011808c046118 else 0x4b81e83d81eb0f507a40f40740660330cc) else (if i < 355 then 0xf882a81540aa05501e83e01ef0f707b4aa else 0xf01cc0fe06103d07d40fc1f40f987c8ad)) else (if i < 358 then (if i < 357 then 0x880440220110088044017c0dc06e037110 else 0x65832c1960cb06583c81e40f2084042108) else (if i < 359 then 0x7082581960cb065832c1960cb065832ce1 else 0x6482103f009a0fb87d81440a20510288de))) else (if i < 364 then (if i < 362 then (if i < 361 then 0x51828c1460a30518248218125092849525 else 0xfd027812c0960fc828c1460a3051828ccb) else (if i < 363 then 0x2e01fc16c1fd03083a428e0c50fe07ed47 else 0xff013013409a04d01fc0fe07f03f81fc9a)) else (if i < 366 then (if i < 365 then 0x2f01f815a0ad05682a81540aa05502a8ad else 0x7683b423011810101ec40220005287fd18) else (if i < 367 then 0xf01cc0fe06103d041c40a204074880d07 else 0x7b83dc1ee0f707b83fc1fe110103030d10)))) else (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then 0x61030814a20b105082441020704f827cc2 else 0x6a83541aa04403d883841a0761060248d5) else (if i < 371 then 0x3d884c1520a9109084442020f06a8354d8 else 0x7b03d81ec0f607b047423a11d08e84751d)) else (if i < 374 then (if i < 373 then 0x10a03c019a0cd066833419a0cd02081ecf0 else 0x3781bc0de06f03782bc15e0af0628314c5) else (if i < 375 then 0x3801d00be05b04f025409205304002209e else 0x3f824c10c21810b885842a05704302389f))) else (if i < 380 then (if i < 378 then (if i < 377 then 0x55034411808906202ec11a2190500164d3 else 0x5402a01680a706f03981cc0e602201ece6) else (if i < 379 then 0xd81cc0fe06103d023015e0af0520314c5 else 0x67033819c0ce067025409205304001a8ce)) else (if i < 382 then (if i < 381 then 0x4e827413a09d04e886c4340c90608304f6 else 0x64887843a0a503a027813c09e10e020917) else (if i < 383 then 0x5502a81c20f60a5045022811408a04514a else 0x6a83541aa0d506a83541aa0d510f81dcd5)))))
def headGroup12 (i : ℕ) : ℕ := (if i < 400 then (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then 0x11108841a00d011002a41520a906c036104 else 0x8a04ac23011808c02000e622309182992b) else (if i < 387 then 0x5502a81540aa05504c8264132112044132 else 0x91048825412a09504a827613b07703b93b)) else (if i < 390 then (if i < 389 then 0x113837444c22506502540920530400220e1 else 0x115828845422904f02a81da0ed06a88a0f0) else (if i < 391 then 0x4001ec200100080040020010011688b100 else 0x5302d01a80d406a036817822f06688b8f4))) else (if i < 396 then (if i < 394 then (if i < 393 then 0x11988c80de23102f88c00b803a018807873 else 0x2680780ae08604702480e805f02d88d092) else (if i < 395 then 0x54023408c05c023019847023711b08d4a8 else 0x7c03e01f00f807c03e01f00f80530298f8)) else (if i < 398 then (if i < 397 then 0x6d03681b40da06d03c01e00f0081846d1b else 0x45022811408a04503241920c903f01f8c9) else (if i < 399 then 0x5888ec09c23a05a03281042390568124ca else 0x67833c19e0cf06783541f80fc05b82dcfc)))) else (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then 0x69834c1a60d30698444222111088844511 else 0x6d03681b40da06d033c1e00f00568124f0) else (if i < 403 then 0x6403201900c808804401e80ec07603b110 else 0x6483241920c906488f015a0c80640320d8)) else (if i < 406 then (if i < 405 then 0x3781bc0f406f03783d021a14206e034142 else 0x3d01d00be07e11e8254092053040022095) else (if i < 407 then 0x800400200100080040020010011f88f900 else 0x12003501a80d406a040c206103081840d03))) else (if i < 412 then (if i < 410 then (if i < 409 then 0x4f090c29c14e068890825e241056819d4e else 0x8d04ec27e13f09f850c2861430a1850d43) else (if i < 411 then 0x3d01240a608004405742ba15d0ae85755d else 0x2f01f82001001230380210108122891108)) else (if i < 414 then (if i < 413 then 0x7783ac492248066834423624706a83551b else 0x5582ac25612b09584ac25612b09584ad2b) else (if i < 415 then 0x4901d00be05b04f039c4960f807c09291f else 0x126893010e08704381700b80df06f837cdf)))))
def headGroup13 (i : ℕ) : ℕ := (if i < 432 then (if i < 424 then (if i < 420 then (if i < 418 then (if i < 417 then 0x5502a811808c03d89400d624f04d0938aa else 0x4302384aa25412981780b62521288124b0) else (if i < 419 then 0x38821c12209104889600f225712b0234c0 else 0x91848c1a20d106883bc1de0ef07783bd23)) else (if i < 422 then (if i < 421 then 0x82841420a105082846c23611b08d846d1b else 0x7a03d01520a905483781bc0de06f0378f4) else (if i < 423 then 0x6c01d016a0b505a82d416a0b505a82d4d8 else 0x6e03704b409712c81780fc0ad0568300f1))) else (if i < 428 then (if i < 426 then (if i < 425 then 0x4901d00be05b04f03cc1e613b09d84ed3b else 0x7a03d01e80f407a03d04b60f307983cd03) else (if i < 427 then 0x52829423e11f08f84e027013809c04e138 else 0x12e83341620a505282a41520a912e02c4de)) else (if i < 430 then (if i < 429 then 0x7e03f02b415a068836016225f12f03fd5a else 0x3781bc12406f03783241bc13203981d132) else (if i < 431 then 0x3809800be05b04f02b415a0ad05682b4ad else 0x38810012206a05883001800c00600300c0)))) else (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then 0x4302384c80d513189881700860438984ec else 0x80040020010008004ac25612b132842d2b) else (if i < 435 then 0x8d04684d026713303f01f80fc08984011a else 0x89044822414a091848c4d20d606b03594a)) else (if i < 438 then (if i < 437 then 0x6282600ce26b13502c81640b205902c8c9 else 0x6a83541aa0b805c029817a26d04b09b0d5) else (if i < 439 then 0x13909c44e008a04482184de26e05281d0db else 0x7403a01d00e8074013403c0570430238e8))) else (if i < 444 then (if i < 442 then (if i < 441 then 0x5209d814a27513a09cc1d00e807403a0eb else 0x4302384f009c05902f01780bc06109dce9) else (if i < 443 then 0x7003801c00e0070013403c02a0430238e0 else 0x6c03ac20610304303801c00e0070038103)) else (if i < 446 then (if i < 445 then 0x6103081840c206104701b00d806c03611c else 0x54023408c05c0230198126086047026ca8) else (if i < 447 then 0x62020c10c08703901c408027903502c4c4 else 0x13d027016404900f01a81320360508244b2)))))
def headGroup14 (i : ℕ) : ℕ := (if i < 464 then (if i < 456 then (if i < 452 then (if i < 450 then (if i < 449 then 0x1d024814c09003082644f803606809ecd0 else 0x66035c1120cb055026813409a04d0268d7) else (if i < 451 then 0x67031c14007102309f416609203601a8e6 else 0x5e82f41c803100f027c13808c03e835ce4)) else (if i < 454 then (if i < 453 then 0x7c83e41f20f907c813403c0570430238f9 else 0x5d82ec1760bb05d831c1740a807483c4f1) else (if i < 455 then 0x4f835c1840c206102dc16e0b70510360d8 else 0x13f03e01f00dc06e03501a80d406a035109))) else (if i < 460 then (if i < 458 then (if i < 457 then 0x5882c41620b105882a04fe04604a8118c0 else 0x6e0370240281140031017009504381c92a) else (if i < 459 then 0x5e82f417a0bd05e83d01e81090ae85755d else 0x7403a01d00e807402f413609f0450228e8)) else (if i < 462 then (if i < 461 then 0x5e02f01780bc05e03ac1d60eb07583aceb else 0x142040022e283077838c1c60e30590a0917) else (if i < 463 then 0x33024c10c03704d8a1426c13605c82e536 else 0x93849c27c13e09584ac25612b09584ad3e)))) else (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then 0xa2851428a1450a2851417228609182b545 else 0x9e84f429c14e0a7047c20210108084054e) else (if i < 467 then 0x9a84d426a13509a84f427a13d09e84f53d else 0x608a281e00f01448a2017228706e8374f4)) else (if i < 470 then (if i < 469 then 0x4702f4200100080038c1c60e80740a2d00 else 0x1478a3816a0b405a0a3420628c04982c503) else (if i < 471 then 0x89844c22611308982e4172291148032513 else 0x33024c10c08e04d844c226113089844d13))) else (if i < 476 then (if i < 474 then (if i < 473 then 0x76845019e0cf14a03401a00e01498a4914 else 0x5c82e41720c7063839c1ce0e7073839ce7) else (if i < 475 then 0x85842c21610b08582e41720b905c82e50b else 0x81840c206103081840c22c11609704b92e)) else (if i < 478 then (if i < 477 then 0x6e03701b80dc06e02441220910488244dc else 0x6e837412a09504a82a018004602e0170dd) else (if i < 479 then 0x62031018829603081180fe29506e031cdc else 0x7403a021e10f08783281940ca06503290f)))))
def headGroup15 (i : ℕ) : ℕ := (if i < 496 then (if i < 488 then (if i < 484 then (if i < 482 then (if i < 481 then 0x71038820610308182a018005c02e011903 else 0x91848c20e0c004683fc1fe0ff07f83fd23) else (if i < 483 then 0x6d836c1b60db06d836c1b60db09a048d34 else 0x14b82e01800c0060036c1b60db06d836ceb)) else (if i < 486 then (if i < 485 then 0x83841c20e1200aa85541de0ef071838d55 else 0x62020c10c08703901c40800910350a60c4) else (if i < 487 then 0x89844c22611308983185320b505a82d513 else 0x6e82c81ce0e7073839c1ce0e7073839ce7))) else (if i < 492 then (if i < 490 then (if i < 489 then 0x6b84ac28414214d02a018004602e011942 else 0x5882c418c29b0b085842c2161072039161) else (if i < 491 then 0x7204b429c14e0a705482a41520a9054952 else 0x7603cc23611b08d839053c0bd14e8a711b)) else (if i < 494 then (if i < 493 then 0x38810012206a058844c2261130898a7d13 else 0x3b839025c12e15003a01d00e807403a12e) else (if i < 495 then 0x7204082620fe1518a885420e0070038131 else 0x5f02f817c0be05f04f827c13e09f04f93e)))) else (if i < 504 then (if i < 500 then (if i < 498 then (if i < 497 then 0x7d03e854a13207d842c21610b152039132 else 0x3781bc0de06f03783c81e40f207903c8f2) else (if i < 499 then 0x1d0a9c54c061045826813409a04d0268b1 else 0x528aa80be07e15482b415a0ad0400aa0ad)) else (if i < 502 then (if i < 501 then 0x5e82f417a0bd05e827c13e09f0430238bd else 0x3881004f206a14c02a055604602e0118c0) else (if i < 503 then 0x4c826407c0a11578ab81062ad15601c8c3 else 0x550ac811808915882ec11a2b00500164d3))) else (if i < 508 then (if i < 506 then (if i < 505 then 0x42021013409a04d02901480a40520290a4 else 0x9b04d826c13609b03901c80e4072039136) else (if i < 507 then 0x83841c20e10708382f01780bc05e02f107 else 0x7583ac10e08704383201900c80640320eb)) else (if i < 510 then (if i < 509 then 0x38813412206a05883001800c0069834cd3 else 0x7783bc1de0ef15a02301180aa0820acd04) else (if i < 511 then 0x83041820c106083053829c14e0a705394e else 0x83841c20e116071841820c106083041916)))))
def headGroup16 (i : ℕ) : ℕ := (if i < 528 then (if i < 520 then (if i < 516 then (if i < 514 then (if i < 513 then 0x5c02e01700b805c04c826413209904c932 else 0x5e02f01780bc05e02541422b506202e0d3) else (if i < 515 then 0x7883801c00e006202e01700b805c02e0f1 else 0x7583ac1880a50620adc56c0dd089044912)) else (if i < 518 then (if i < 517 then 0x87843c21e1020ab05b42da16d07203116d else 0x6e03701e20f10a282e410608604381c945) else (if i < 519 then 0x4201e80a603c052013403c07d0448310c4 else 0x15c835c1120cb04c82100f209a15c01bcd7))) else (if i < 524 then (if i < 522 then (if i < 521 then 0x35026406c0a10618aec1d00e807f8ae8ff else 0x9f04f827c13e09f04f857811e08f04793e) else (if i < 523 then 0x87843c21e10f0878178142126089844d26 else 0x9684b425a12d0968afc57c0ea15e842d2d)) else (if i < 526 then (if i < 525 then 0x9b04d820e2c004a83a41d20e907483a536 else 0x92849424a12509284942ba15d09b04d95d) else (if i < 527 then 0x6c03601560ab16181941422c21608230dc else 0x5c82e41a00d016282a41520a91620254d0)))) else (if i < 536 then (if i < 532 then (if i < 530 then (if i < 529 then 0x7403a01d00e8074032c1960cb065832ce8 else 0x4c82641420dc0698b18170087043821ceb) else (if i < 531 then 0x1658b285920b11640b1c13a09d04e0270ee else 0x2a82841f60fb07d83ec1f60fb07d83ecfb)) else (if i < 534 then (if i < 533 then 0x5b82dc16e0ef07302e059a0c80488b30fe else 0x67833c19e0cf067833c19e0d506a8b38fc) else (if i < 535 then 0x3502640be0a116782bc15e0af0628314c5 else 0x7583ac1fc0fe07f045822c116048826516))) else (if i < 540 then (if i < 538 then (if i < 537 then 0x9784bc1d609c04e03ac1d60eb07583ad2f else 0x3d01f41480ac02481180d00b40520358d6) else (if i < 539 then 0x16802bc15e0a406281800b803a0188078c5 else 0x2f0b4c1462d202480d81c60b70338b44e3)) else (if i < 542 then (if i < 541 then 0x26807814a08c04902e41ae0a303a01c4d7 else 0x7c837c1d409f04e013404e0de03a02f4f9) else (if i < 543 then 0x2c813008c07b05d831c1740a407483c4f1 else 0x16a030c18c05c02602940fe07d03e83fcff)))))
def headGroup17 (i : ℕ) : ℕ := (if i < 560 then (if i < 552 then (if i < 548 then (if i < 546 then (if i < 545 then 0x2c83841b40d2059821c10808403a0164e1 else 0x4182c815e0af04f827012007906c83a8ea) else (if i < 547 then 0x6803401a00d007b81800b803a0188078f7 else 0x6d036819a0ca05782ec1480fc082045515)) else (if i < 550 then (if i < 549 then 0x5a03281a40d2069027813c09e02001bcd2 else 0x6503281940ca06502d416a0b505683aceb) else (if i < 551 then 0x5182c81440ea06703541aa0d506a8354ea else 0x8e047021610b08583bc1de0ef07783bd1c))) else (if i < 556 then (if i < 554 then (if i < 553 then 0x5d82345aa0a002c81380de05c02c813cd3 else 0x66035c1120cb04c82100f209a04281bcd7) else (if i < 555 then 0x7783bc1de0ef09984cc21013d09e8b593d else 0x83841c20e10708384702381700b805c170)) else (if i < 558 then (if i < 557 then 0x68029015c09c059027413a09d04e8274d0 else 0x7b03d81ec0f607b031418a0c504d0284f6) else (if i < 559 then 0x508b5c22611308984a82540a107b84092a else 0x16c05242921490a483301980cc066033149)))) else (if i < 568 then (if i < 564 then (if i < 562 then (if i < 561 then 0x9d04e827413a09d05442a215109f04f951 else 0xac056019814a08a8b6426c136060028558) else (if i < 563 then 0x9904c822811408a045022811408a045132 else 0xa805402a01500a805842c21610b0858561)) else (if i < 566 then (if i < 565 then 0x5282941980cc05e0b6816e0f007803c107 else 0x6a03501722dc060040c2061030660b6d03) else (if i < 567 then 0x7b03d81ec0f607b03ec1f60fb16e8350fb else 0x4c828406c0d0057044c226113089844d13))) else (if i < 572 then (if i < 570 then (if i < 569 then 0x66041c20e116071809c0f20a6062018516 else 0x16f82985bc0c8064031c18e0c7063831cdc) else (if i < 571 then 0x6603301980cc0660b845c010f06e037119 else 0x71838c1c612907982f0188080040033129)) else (if i < 574 then (if i < 573 then 0x80040020012704a03881c40e2171046927 else 0x6603301980cc06602841b40da06d0368da) else (if i < 575 then 0x8b045825212909485042821410a0850541 else 0x7803c01e008704382a01500a805402a0f0)))))
def headGroup18 (i : ℕ) : ℕ := (if i < 592 then (if i < 584 then (if i < 580 then (if i < 578 then (if i < 577 then 0x2c81501240920760b8c1de0da06d0368ef else 0x6b835c1ae0d706b833819c2e403a01d0d7) else (if i < 579 then 0x6f03781bc0de06f021010808406803b8ee else 0x7d83ec1f60fb07d8488244122091048922)) else (if i < 582 then (if i < 581 then 0x7a83d41ea0f507a845822c11608b045916 else 0x9b04d826c11a08d02ec11a0d3050016536) else (if i < 583 then 0x7703b81dc0ee07701fc28e14709b04d947 else 0x172832c196084050034c1a60d3069834cfe))) else (if i < 588 then (if i < 586 then (if i < 585 then 0xb405a020410208103d81ec0f607b03d968 else 0x8d046823411a08d034c1401330b405a168) else (if i < 587 then 0x6c83641b20b402f03201900c80640320d9 else 0x7803c018a0c506603e81f40fa07d03e8fa)) else (if i < 590 then (if i < 589 then 0x6603a827c13e09f05542aa1550aa833155 else 0xba05d02e81740ba03dc1ee0f707b83dd74) else (if i < 591 then 0x6203101880c406203641b212d0b685d174 else 0x7b83dc2801400b085842c21610b0858561)))) else (if i < 600 then (if i < 596 then (if i < 594 then (if i < 593 then 0x7b83305ce0d006802280f20e7173039532 else 0x7f83fc1fe10608704b825c12e09704b92e) else (if i < 595 then 0x93049824c126093049824c12617403fd26 else 0x4501e41ee0f7099050428214108701e541)) else (if i < 598 then (if i < 597 then 0x17503441a42e907983cc1e60f307983cd07 else 0x7b83dc1ee1150a205102221070838bad44) else (if i < 599 then 0x8f047823c11e08f03bc1de0ab07b83dd1e else 0x86843421a10d0868bb028a145087043945))) else (if i < 604 then (if i < 602 then (if i < 601 then 0x26806c0fa2ef1770bb40e805f03f0278c4 else 0x6003001800c006001981260861788bc0c0) else (if i < 603 then 0x6202e010c2f303901c40a20910350bc8c4 else 0x5902c81640b205901a813203605081f8b2)) else (if i < 606 then (if i < 605 then 0x15c8bdc1122f604c82105ea2f404281bcd7 else 0x5602b01580ac05601440d00b40538be0d6) else (if i < 607 then 0x67031c1400710288be416609203601a8e6 else 0x5e82f45f4051028827c13808c03e835ce4)))))
def headGroup19 (i : ℕ) : ℕ := (if i < 624 then (if i < 616 then (if i < 612 then (if i < 610 then (if i < 609 then 0x4b825c12e09704b82b415a0ad05682b4ad else 0x7f03f81fc0fe07f026813409a04d0268fe) else (if i < 611 then 0x69834c1a60d3069834c1a60e60730398e6 else 0x4f827c13e09f04f82f417a11708b834d17)) else (if i < 614 then (if i < 613 then 0x810408204102081040820410217d827d02 else 0x8d046823411a08d03542520f607b03d929) else (if i < 615 then 0x5402a01680a706f0bf01ae0890658264e6 else 0x8204101e60f307983cc1e60f306b823104))) else (if i < 620 then (if i < 618 then (if i < 617 then 0x17e846c2360f0078049424a125092849525 else 0x7f03f81fc0fe07f02e01700b805c035cfe) else (if i < 619 then 0xc006003001800c006001ee0f706b82e180 else 0x910488244122091045422a1150b485a569)) else (if i < 622 then (if i < 621 then 0x7783bc1de0ef07784102081040ac056158 else 0x1838c1860a3041818c0860230017f8bf93a) else (if i < 623 then 0x1880c3c61c30d1860c2c61411b1848c2147 else 0x18b020862a31407b0c4c2761071890c453b)))) else (if i < 632 then (if i < 628 then (if i < 626 then (if i < 625 then 0x18d02c06320a418c022c1a00cb0630c5ce6 else 0x1910c8464031f0550c7863a31c0680c6d4a) else (if i < 627 then 0x620ca865207f1940c9c64c3251920c8d3b else 0x7d83ec1e20f11970cb41660ad1960cad1b)) else (if i < 630 then (if i < 629 then 0x7d83e415a33106d8cc019e32f07302b511 else 0x19d0ce467033719b0cd41163341998cc95d) else (if i < 631 then 0x5e8d0468033f19f0cf467833b0a6855555 else 0x1a38d1868a0de06f0d102463430778d0923))) else (if i < 636 then (if i < 634 then (if i < 633 then 0x1a48d2024c126093046c23611b08304f13c else 0x1a7024869a34c09704ac6960b605b0d295a) else (if i < 635 then 0x1aa8d502143530ab0d486a23501a782f556 else 0x8484c029c14e08d02f46b23581ab8d594e)) else (if i < 638 then (if i < 637 then 0x1af0d7413c0950410d706b635a08484251c else 0x4f035c1c60c506f0d841480d91b00d7ce3) else (if i < 639 then 0x6a0d981860bf1b28d9015a0b71b18d88f9 else 0x1b5049c6d23680580d9c1c60e1070858d63)))))
def headGroup20 (i : ℕ) : ℕ := (if i < 656 then (if i < 648 then (if i < 644 then (if i < 642 then (if i < 641 then 0x5e8dc06de36e1b68db01d036b06c02f545 else 0x1bc8de06ee3761ba8dd06e60dd1b90dc54e) else (if i < 643 then 0x4e8df018c0c006002b41da37b0858de92e else 0x87043821c10e08704102081041bf0df50e)) else (if i < 646 then (if i < 645 then 0x7304901c40e20710dfc1f20de06002f524 else 0x87043821810c06002f41da38007703b90e) else (if i < 647 then 0x1c2826c13c0950410e101b83831c10e0555 else 0x7405c07141561c48e2070e1160898e1970))) else (if i < 652 then (if i < 650 then (if i < 649 then 0x1c784f871c38d1c60e2c2101600b405e579 else 0x62034072c3951ca0e4c7243910890e4132) else (if i < 651 then 0x8c04b826c1361cc84082041021cc0e5d36 else 0x1ce8e707360c81cd03c41e20f107883c507)) else (if i < 654 then (if i < 653 then 0x9704b825c12e0970464232119088853d4f else 0x838e7c20c39e09904e427213909c84e54e) else (if i < 655 then 0x9f04f87443a106303241920c91d0052d4b else 0x58830013c0950410e947483a30a085056d)))) else (if i < 664 then (if i < 660 then (if i < 658 then (if i < 657 then 0x1d58ea82263a91d40e9c74c0d306802c93e else 0x1d80ebc75c0c508e834075a3ac0b485a569) else (if i < 659 then 0x62034076c3b51da0ecc1f60fb1d90ec4fe else 0x8e04702861430ac85842c216109684b561)) else (if i < 662 then (if i < 661 then 0x6a8ee076e0f307984c823811c08e047132 else 0x1de82b416e0d707602087783bb1dd0ee4f9) else (if i < 663 then 0x5882081760ea07903d81b00c305f8ef8f6 else 0x8603c41540c005503287843c11e00efd0c))) else (if i < 668 then (if i < 666 then (if i < 665 then 0x94039c78c3c506b03541483c40670f0d28 else 0x1e3839c1ec0f407a03d01e80f40bb05d976) else (if i < 667 then 0x680f2c2741161e50f241883c8062030d70 else 0x6783f81f60fb07d8f301d60eb0680340fe)) else (if i < 670 then (if i < 669 then 0x6203402b03d11e804f82d23cf1e70f3569 else 0x1eb8f587aa3d407805202901501e98f4961) else (if i < 671 then 0x1ee83e87b83db093049824c3da1ec8f6129 else 0xa3851c28e1470a3851c28e1470b705b96e)))))
def headGroup21 (i : ℕ) : ℕ := (if i < 688 then (if i < 680 then (if i < 676 then (if i < 674 then (if i < 673 then 0x60031020010008b0f7823c11e08f033141 else 0x6282c01de0a406c834c1a60d3069834cef) else (if i < 675 then 0x8b845c22e11708b83907c23e01ef835d17 else 0x1f183742183e207883981880d3068030d22)) else (if i < 678 then (if i < 677 then 0x7c83e026e13706603d41ea0f507a83d537 else 0x6203401ba1001f20404202101080840516) else (if i < 679 then 0x908484242121090847c23e11f052034d21 else 0x1f48fa01de0ef1f383b81dc3e61f2844968))) else (if i < 684 then (if i < 682 then (if i < 681 then 0x1f604847d60fa094849824c1260930fa955 else 0x7d83ec3061831f785942d21691f70fb583) else (if i < 683 then 0x1f88fc02360a406c85cc2f617b0c604fd8c else 0x6885442a21511fa8fd07e60fb09f0fc951)) else (if i < 686 then (if i < 685 then 0x1fd0fe47f00ad041041424a1251fb8fd945 else 0x4f035c1c60c51fe8ff01483c80680fece3) else (if i < 687 then 0x8a845422a11508a83e48000b71ff8ff915 else 0x9584ac2821410b605242921490a483dd6c)))) else (if i < 696 then (if i < 692 then (if i < 690 then (if i < 689 then 0x202100c236402200836c1b60db08d033d1b else 0x9604b025812c09604902481240b1058962) else (if i < 691 then 0x8d046880a11908c84642321610a284f561 else 0x6e03701b80e606e032c1961450af04b55e)) else (if i < 694 then (if i < 693 then 0xa885442a2151203832c19e406052036551 else 0x206067c81640a204902024a1540aa05519f) else (if i < 695 then 0x20a9050826412208904081e40e09490355d else 0x20f107483841b20d106483012720b90595a))) else (if i < 700 then (if i < 698 then (if i < 697 then 0x213909884a42421190882b6421210107d70 else 0x21790b885a42c09d04e485642a21490a179) else (if i < 699 then 0x21c10dc86c43506210d086643221890c169 else 0x220910087e15821f10f487843b21d10e576)) else (if i < 702 then (if i < 701 then 0x2249120336447223111488844309091099b else 0xa605088a0104227913889a44c22591298c) else (if i < 703 then 0xca11548a845322905302824510a684dd9f else 0x22f11748b845b22d11648b045722b00019f)))))
def headRows (i : ℕ) : ℕ := (if i < 352 then (if i < 160 then (if i < 64 then (if i < 32 then headGroup0 i else headGroup1 i) else (if i < 96 then headGroup2 i else (if i < 128 then headGroup3 i else headGroup4 i))) else (if i < 256 then (if i < 192 then headGroup5 i else (if i < 224 then headGroup6 i else headGroup7 i)) else (if i < 288 then headGroup8 i else (if i < 320 then headGroup9 i else headGroup10 i)))) else (if i < 512 then (if i < 416 then (if i < 384 then headGroup11 i else headGroup12 i) else (if i < 448 then headGroup13 i else (if i < 480 then headGroup14 i else headGroup15 i))) else (if i < 608 then (if i < 544 then headGroup16 i else (if i < 576 then headGroup17 i else headGroup18 i)) else (if i < 640 then headGroup19 i else (if i < 672 then headGroup20 i else headGroup21 i)))))
def head : Table := ⟨1119, 416, headRows⟩
def tailGroup0 (i : ℕ) : ℕ := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x6804801000b0058034024008005802c12 else 0x28028016003001801401400b001800c0b) else (if i < 3 then 0x18014000000000000c00a000000000005 else 0x4803800a007003802401c005003801c0e)) else (if i < 6 then (if i < 5 then 0x38024004004002001c012002002001009 else 0x38030014011005001c01800a008802811) else (if i < 7 then 0x8018006008001800400c003004000c08 else 0x4001801a006002002000c00d00300100d))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x5801000c00c002002c00800600600100c else 0x200040020060008010002001003000406) else (if i < 11 then 0x70024018009006003801200c00480300e else 0x5001801000f004002800c00800780200f)) else (if i < 14 then (if i < 13 then 0x4000c00a0000028020006005000001408 else 0x30040016009004801802000b004802410) else (if i < 15 then 0x1c00a002001000000e005001000807 else 0x6001c00a005001803000e005002800c0c)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x48048016008008802403800b004004412 else 0x1801c016005004000c00e00b00280200b) else (if i < 19 then 0x1000c0100080040008006008004002008 else 0x78024018007005803c01200c003802c0f)) else (if i < 22 then (if i < 21 then 0x4804c0120100058024026009008002c13 else 0x800c01000b004000400600800580200b) else (if i < 23 then 0x18020016003004000c01000b00180200b else 0x28014000007000801400a000003800407))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x80060000000000004003000000003 else 0xc0010000000000006000800006) else (if i < 27 then 0x2001c000000000001000e000000000007 else 0x18004000000000800c002000000000403)) else (if i < 30 then (if i < 29 then 0x4800c00a0070018024006005003800c09 else 0x18034006009004800c03a00300480240d) else (if i < 31 then 0x400a0020008000002005001000405 else 0x100000000000000008000000000000002)))))
def tailGroup1 (i : ℕ) : ℕ := (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x400a01e0000000002005002800005 else 0x3803000a007006001c01800500380300c) else (if i < 35 then 0x100000080040020008000004002001004 else 0x400040080040020020002004002001008)) else (if i < 38 then (if i < 37 then 0x2000c00a0070028010006005003801407 else 0x3803400e005005801c01a007002802c0d) else (if i < 39 then 0x6803400a01f003803401a005007001c0e else 0x80240120040058004012009002002c0b))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x18024002004002800c040001002001409 else 0x4002001e012005002001000f009002812) else (if i < 43 then 0x2802001400a002801401000a00500140a else 0x4001c042010005002000e011008002811)) else (if i < 46 then (if i < 45 then 0x3800400c008004001c002006004002008 else 0x5801c004007003802c00e002003801c0b) else (if i < 47 then 0x500080080060038028004004003001c0a else 0x7001801000a005803800c008005002c0e)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x18004006006001800c002003003000c06 else 0x40010006008005002000800300400280a) else (if i < 51 then 0x18018004004002000c00c002002001006 else 0x1801c006000001800c00e003000000c07)) else (if i < 54 then (if i < 53 then 0x1000c0440040000008006008002000008 else 0xc0060030018000006003001800c03) else (if i < 55 then 0x3001800800c005001800c00400600280c else 0x2003001a00c003001001802300600180d))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x2001000c00b0058010008006005802c0b else 0x2001800c00b005801000c006005802c0b) else (if i < 59 then 0x3002002000d0060018010010006803010 else 0x20030004009004801001800200480240c)) else (if i < 62 then (if i < 61 then 0x20030012009002001001800900480100c else 0x40020040008000002001002000404) else (if i < 63 then 0x80080020000008004004001000000402 else 0x100000080010010008000004000800804)))))
def tailGroup2 (i : ℕ) : ℕ := (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 0x280040020080008014002001004000408 else 0x3002000c0010010018010006000800808) else (if i < 67 then 0x80000040020018004000002001000c03 else 0x20020014006002001001000a00300100a)) else (if i < 70 then (if i < 69 then 0x2001001400c005001000800a01200280c else 0x18004002001000800c002001000800403) else (if i < 71 then 0x10094002000000800800c001000000406 else 0x800000c0080000004000006004000008))) else (if i < 76 then (if i < 74 then (if i < 73 then 0x500300120260048028018009009802413 else 0x20030012008003001001800900400180c) else (if i < 75 then 0x50028018014008802801400c00a004414 else 0x4001801a003004002000c00d00180200d)) else (if i < 78 then (if i < 77 then 0x2002000a0060030010010005003001808 else 0x4801400a000002802400a005000001409) else (if i < 79 then 0x7009c00a006004003801e00500300200f else 0x40020018005003002001000c00280180c)))) else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 0x20008000028002801000400000500140a else 0x1002801800a002800801400c00500140c) else (if i < 83 then 0x3804401a009007001c02200d004803811 else 0x280040000000018014002000000000c05)) else (if i < 86 then (if i < 85 then 0x80000040070008004000002003800407 else 0x6803c01600a005003401e00b00500280f) else (if i < 87 then 0x6802400a00a0038034012005005001c0d else 0x5805401600d009002c02a00b006804815))) else (if i < 92 then (if i < 90 then (if i < 89 then 0x48038012007002002401c00900380100e else 0x8001c01e00600480a400e00f003002410) else (if i < 91 then 0x2801800e009003801400c007004801c09 else 0x5001800c006000802800c00600300040a)) else (if i < 94 then (if i < 93 then 0x1802400a001003000c012005000801809 else 0x10014000002001000800a000001000805) else (if i < 95 then 0x3801c006009001001c00e003004800809 else 0x80080060050018004004003002800c05)))))
def tailGroup3 (i : ℕ) : ℕ := (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 0x1002400c0020010008012006001000809 else 0x200080040020010010004002001000804) else (if i < 99 then 0x3800400600200100a8002003001000807 else 0x2802c00a009002801401600500480140b)) else (if i < 102 then (if i < 101 then 0x2802c016005015801401600b00280340d else 0x1802800a00a002800c01400500500140a) else (if i < 103 then 0x2800c01400d005001400600a00680280d else 0x1800c00c00b005800c006006005802c0b))) else (if i < 108 then (if i < 106 then (if i < 105 then 0x6003002600c0070030018013006003813 else 0x100000080060000008000004003000006) else (if i < 107 then 0x4003001a006003802001800d003001c0d else 0x300200000020000018010000001000008)) else (if i < 110 then (if i < 109 then 0x20020014002003001001000a00100180a else 0x50030004006002002801800200300100c) else (if i < 111 then 0x4800c0020070028024006001003801409 else 0x802400a00b0018004012005005800c0b)))) else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 0x801c006005000000400e003002800007 else 0x6801c01200e004003400e00900700200e) else (if i < 115 then 0x38004002009001801c002001004800c09 else 0x4800c00a0030038024006005001801c09)) else (if i < 118 then (if i < 117 then 0x5800c00a003003802c006005001801c0b else 0x40018004004000002000c002002000008) else (if i < 119 then 0x28010002002000001400800100100a else 0x70028012008002803801400900400140e))) else (if i < 124 then (if i < 122 then (if i < 121 then 0x300040020010008018002001000800406 else 0x48028016009008002401400b004804010) else (if i < 123 then 0x48034012006003002401a00900300180d else 0x18030004009004800c01800200480240c)) else (if i < 126 then (if i < 125 then 0x4002001600d016002001000b006804812 else 0x1802c00600b005800c016003005802c0b) else (if i < 127 then 0x4002c01000d0018020016008006800c0d else 0x2001c00a003001801000e005001800c07)))))
def tailGroup4 (i : ℕ) : ℕ := (if i < 144 then (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then 0x2002c010008004001001600800400200b else 0x48020010003005802401000800180b40b) else (if i < 131 then 0x5801400a007004002c00a00500380200b else 0x17001c012009002803000e00900480140c)) else (if i < 134 then (if i < 133 then 0x2801c00a008005801400e005004002c0b else 0x3004000c00d0068018020006006803410) else (if i < 135 then 0x28024016009004801401200b00480240b else 0x38014018006004801c00a00c00300240c))) else (if i < 140 then (if i < 138 then (if i < 137 then 0x7801c00e00f003803c00e007007801c0f else 0x6001c00e00c007803000e007006003c0f) else (if i < 139 then 0x380bc01a00c006001c01e00d00600300f else 0x6003000a00f006003001800500780300f)) else (if i < 142 then (if i < 141 then 0x6802c012006005003401600900300280d else 0x240060030030000012003001801809) else (if i < 143 then 0x9804402000900580c0022010004802c13 else 0x200000020000000010000001000000004)))) else (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 0x8014006009002800400a003004801409 else 0x5800c00403200580c4006002005802c0b) else (if i < 147 then 0x801c006001002800400e003000801407 else 0x38004008004003801c002004002001c07)) else (if i < 150 then (if i < 149 then 0x2800c0000000008014006000000000405 else 0x100080010008000008004000800404) else (if i < 151 then 0x200080020000000010004001000000004 else 0x38024000006019801c012000003001c09))) else (if i < 156 then (if i < 154 then (if i < 153 then 0xd00060020008000006003001000403 else 0x3802000c03700380d8010035001801c08) else (if i < 155 then 0x1c803400a003002803407000500180140d else 0x6001400e003002003000a00700180100c)) else (if i < 158 then (if i < 157 then 0x740020010000000005001000805 else 0x14002000001800000a001000000c05) else (if i < 159 then 0x800c00003b0000004006000001000003 else 0x1000a001000000000803c000800005)))))
def tailGroup5 (i : ℕ) : ℕ := (if i < 176 then (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then 0x18008012004003000c004009002001809 else 0x48014016005002802400a00b00280140b) else (if i < 163 then 0x3003000a00c003801807a005006001c0c else 0x400200060050028020010003002801408)) else (if i < 166 then (if i < 165 then 0x4000400a0040020020002005002001008 else 0x1800c008004002800c006004002001405) else (if i < 167 then 0x2802c00e005004801401600700280240b else 0x30014008004004001800a004002002008))) else (if i < 172 then (if i < 170 then (if i < 169 then 0x28014000008004001400a000004002008 else 0x18010002004004800c008001002002409) else (if i < 171 then 0x1801c00e006000800c07c007003000407 else 0x8020006005020000407e003002801c08)) else (if i < 174 then (if i < 173 then 0x1001000e0030018008008007001800c07 else 0x70034012007004810808200900380240e) else (if i < 175 then 0x4800c0080070020024006004003801009 else 0x5802c006004005010c01600300200280b)))) else (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 0x280100080080220014008004004002409 else 0x801000e0000018004008007000000c07) else (if i < 179 then 0x200100000070020010008000003801007 else 0x78114010010005003c024008008002812)) else (if i < 182 then (if i < 181 then 0x5002001400a005002801000a00500280a else 0x280000000000000014000000000000005) else (if i < 183 then 0x780200100090078118010008004803c0f else 0x40038018005004002001c00c00280200e))) else (if i < 188 then (if i < 186 then (if i < 185 then 0x2002400e0080008010012007004000409 else 0x5800801000b004002c00400800580200b) else (if i < 187 then 0x5001c01800c008802800e00c006011c11 else 0x38030014002003801c01800a001001c0c)) else (if i < 190 then (if i < 189 then 0x1000801400a005000800400a00500280a else 0x24802800c004004002c09000600200200b) else (if i < 191 then 0x2002800c0040038010014006002001c0a else 0x2001c00c00a002001000e00600500100a)))))
def tailGroup6 (i : ℕ) : ℕ := (if i < 208 then (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then 0x1801c014007003800c00e00a003801c0a else 0x2000c00e0060010010006007003000807) else (if i < 195 then 0x300080040000020018004002000001006 else 0x4000800e00a0038020004007025001c0a)) else (if i < 198 then (if i < 197 then 0x300040040060028018002002003001406 else 0x4003001e00a004802001800f00500240f) else (if i < 199 then 0x3002000a0080028018010005004001408 else 0x58038016010005802c01c00b008002c10))) else (if i < 204 then (if i < 202 then (if i < 201 then 0x58040016010007002c02000b008003810 else 0x3003001e00c002801801800f00600140f) else (if i < 203 then 0x5802c02000e003002c016010007001810 else 0x3003801c006003001801c00e00300180e)) else (if i < 206 then (if i < 205 then 0x4002c010004004002001600800200200b else 0x30014008008005801800a004004002c0b) else (if i < 207 then 0x50038010008004002801c00800400200e else 0x6001801604b005803000c00b007002c0e)))) else (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 0x5803801600b002802c01c00b00580140e else 0x5801401600c003002c00a00b00600180c) else (if i < 211 then 0x1000c0060080000008006003004000008 else 0x1802000c002001800c010006001000c08)) else (if i < 214 then (if i < 213 then 0x60020010006003003001000800300180c else 0x3000800a04c0020018004005003001006) else (if i < 215 then 0x1013400600a004800801400300500240a else 0x80080060020030004004003001001806))) else (if i < 220 then (if i < 218 then (if i < 217 then 0x18008004001001000c004002000800803 else 0x1000800804f003000800400400501380a) else (if i < 219 then 0x1801000e003004000c008007001814008 else 0x288018006003000001400c003001800006)) else (if i < 222 then (if i < 221 then 0x2980180a4008004003800c00c00400200e else 0x2001c006000001801000e003000000c07) else (if i < 223 then 0x4000c0040040018020006002002000c08 else 0x280380aa00600200140a800b00300100e)))))
def tailGroup7 (i : ℕ) : ℕ := (if i < 240 then (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then 0x50020008004002002801000400200100a else 0x3001000800a004001800800400500200a) else (if i < 227 then 0x5001c008007002002800e00400380100a else 0x18014006004003800c00a003002001c07)) else (if i < 230 then (if i < 229 then 0x2001c008007000001000e004003800007 else 0x40034014006003802001a00a003001c0d) else (if i < 231 then 0x400400100080040020020008004002010 else 0x8003401000e006815801a008007003410))) else (if i < 236 then (if i < 234 then (if i < 233 then 0x6804001a006006803402000d003003410 else 0x8803800e007007004401c007003803811) else (if i < 235 then 0x280080020050010014004001002800805 else 0x1800400a002000800c002005001000405)) else (if i < 238 then (if i < 237 then 0x40014010002002802000a008001001408 else 0x20160018003006001001805700180300c) else (if i < 239 then 0x1001000c0060010008008006003000806 else 0x1001000c0080010008008006004000808)))) else (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 0x300040040000008018002002000000406 else 0x2000c0000040010164006000002000804) else (if i < 243 then 0x100b800700400000b600802d002008 else 0x4000401000a003802000205d005001c0a)) else (if i < 246 then (if i < 245 then 0x300040020000020018002001000001006 else 0x8178006001001800400c003000800c06) else (if i < 247 then 0x30001800c00a002003800c00602f80100e else 0x2002000a0060020010010005003001008))) else (if i < 252 then (if i < 250 then (if i < 249 then 0x201840040010008010006002000800404 else 0x280080020060008014004001031000406) else (if i < 251 then 0x6802800c007004003401400600380200d else 0x300100060630018018008003004000c08)) else (if i < 254 then (if i < 253 then 0x3001c01000a001801800e008005000c0a else 0x80040020010000004002001000802) else (if i < 255 then 0x2001001800c006001000800c00600300c else 0x4802400800c007002401200400600380e)))))
def tailGroup8 (i : ℕ) : ℕ := (if i < 272 then (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then 0x480300c80090070024018013004803813 else 0x6002400a009004803001200500480240c) else (if i < 259 then 0x48010014009032802400800a00480300c else 0x4002400c006006002001200600300300c)) else (if i < 262 then (if i < 261 then 0x60018012006003003000c00900300180c else 0x4802800c008005002401400600400280a) else (if i < 263 then 0x5802801400c003802c01400a006001c0c else 0x2000c01400d005001000600a00680280d))) else (if i < 268 then (if i < 266 then (if i < 265 then 0x900280cc00a0060048014014005003014 else 0x5003000c006003002801800600300180c) else (if i < 267 then 0x3801800c067006801c00c00600680340d else 0x280080060080020014004003004001008)) else (if i < 270 then (if i < 269 then 0x200200040050038010010002002801c08 else 0x100100100690030008008068004801809) else (if i < 271 then 0x200100080040000010008004002008 else 0x5001400a004004002800a00500200200a)))) else (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then 0x7002001e00a005003801006a00500280f else 0x3002801406b004001801400a00700200e) else (if i < 275 then 0x280040040080020014002002004001008 else 0x2802000a0010028014010005000801408)) else (if i < 278 then (if i < 277 then 0x300140d8005000001800a00a00280000a else 0x4801800a002002802400c005001001409) else (if i < 279 then 0x30020014006003001801000a00300180a else 0x3001400e002004801800a007001002409))) else (if i < 284 then (if i < 282 then (if i < 281 then 0x300000120060048018000009003002409 else 0x600140da004001003000a00c00200080c) else (if i < 283 then 0x200080000050028010004000002801405 else 0x3801c01200b004001c00e00900580200b)) else (if i < 286 then (if i < 285 then 0x480240120110048024012009008802411 else 0x7003c0dc009003803801e011004801c11) else (if i < 287 then 0x7003801c007003803801c00e003801c0e else 0x78020010008007803c010008004003c0f)))))
def tailGroup9 (i : ℕ) : ℕ := (if i < 304 then (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then 0x8014010000002000400a06f000001008 else 0x2802400e00400200140e0007002001009) else (if i < 291 then 0x7001c01200b004003800e00900580200e else 0x5005001e00d00500280e200f006802814)) else (if i < 294 then (if i < 293 then 0x5002801a004005002801400d00200280d else 0x5002c01a005005002801607200280280d) else (if i < 295 then 0x50034014005007802801a00a002803c0f else 0x2801401a005006801400a00d00280340d))) else (if i < 300 then (if i < 298 then (if i < 297 then 0x3801c01a00a003801c00e00d005001c0d else 0x1801400e004005000c00a00700200280a) else (if i < 299 then 0x4801c01a007003802400e00d003801c0d else 0x2802c016004007001401600b00200380e)) else (if i < 302 then (if i < 301 then 0x9805401a00b005804c0e600d005802c15 else 0x381d0010007007001c01c00800380380e) else (if i < 303 then 0x5801c00800d003802c00e004006801c0d else 0x30004016006004801800200b00300240b)))) else (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then 0x80240120090048004012009004802409 else 0x4802c00c010005802401600603a802c10) else (if i < 307 then 0x1802400c004002800c012006002001409 else 0x281dc0060760038014014003004801c0a)) else (if i < 310 then (if i < 309 then 0x2800c0060090030014006003004801809 else 0x5803400e00b004802c01a00700580240d) else (if i < 311 then 0x4800800c0060030024004006003001809 else 0x3000c00a0020008018006005001000406))) else (if i < 316 then (if i < 314 then (if i < 313 then 0x3802c002006003001c0f000100300180b else 0x38028014001003801c01400a000801c0a) else (if i < 315 then 0x3000c00e008005001800600700400280a else 0x2001400a001001801000a079000800c05)) else (if i < 318 then (if i < 317 then 0x1000401207a0040008002009004802009 else 0x100000020010028008000001000801405) else (if i < 319 then 0x802401200500180040f800903d800c09 else 0x3e800800a0000010010004005000000805)))))
def tailGroup10 (i : ℕ) : ℕ := (if i < 336 then (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then 0x30008004003003801800400200181f807 else 0x1000400e0020028008002007001001407) else (if i < 323 then 0x200080040040020010004002002001004 else 0x3802c01e007002801c01600f00380140f)) else (if i < 326 then (if i < 325 then 0x40001c00a00703f803400e005003802c0d else 0x1801800c002001800c00c006001000c06) else (if i < 327 then 0x1000c0080060010008006004003000806 else 0x1000c0000060010008006000003000806))) else (if i < 332 then (if i < 330 then (if i < 329 then 0x3800c004002000801c006002001000407 else 0x1802400c006001800c012006003000c09) else (if i < 331 then 0x6801000a082006820400800500680340d else 0x280240060070018014012003003800c09)) else (if i < 334 then (if i < 333 then 0x3800c014006003001c00600a00300180a else 0x6820c006006002803401a00300300140d) else (if i < 335 then 0x2001c010001003801000e008000801c08 else 0x6001c01c004003003000e00e00200180e)))) else (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then 0xa0038018084006005001c00c00b003016 else 0x8018014006000800400c00a00300040a) else (if i < 339 then 0x3002001c006005001801000e00300280e else 0x3001801400b005001800c00a00580280b)) else (if i < 342 then (if i < 341 then 0x9002801c00a006004801400e005003012 else 0x60058018012007003002c00c009003816) else (if i < 343 then 0x2802001400e006001401000a00700300e else 0x4002801e008004002001400f00400200f))) else (if i < 348 then (if i < 346 then (if i < 345 then 0x400200080090030020010004004801809 else 0x2001800e004000801000c007002000407) else (if i < 347 then 0x10014010004001000800a008002000808 else 0x40028004003001002001400200180080a)) else (if i < 350 then (if i < 349 then 0x400100080020030020008004001021408 else 0x6802001400c004003401000a00600200d) else (if i < 351 then 0x4004001000c006002010c008006003010 else 0x14012005001800000a009002800c09)))))
def tailGroup11 (i : ℕ) : ℕ := (if i < 368 then (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then 0x38010008000002001c008004000001007 else 0x10010014087000800800800a00400040a) else (if i < 355 then 0x8018006001000800400c003000800406 else 0x6003801200c006003001c00900600300e)) else (if i < 358 then (if i < 357 then 0x100080100050040008004008002802008 else 0x4001800c004003002000c006002001808) else (if i < 359 then 0x6001000c007003003000800600380180c else 0x4001801400c004002000c08800600200c))) else (if i < 364 then (if i < 362 then (if i < 361 then 0x20030018008006801001800c00400340d else 0x20030004006004001011200200300200c) else (if i < 363 then 0x5001c008005002802800e00400280140a else 0x5802c022015006802c01601100a803415)) else (if i < 366 then (if i < 365 then 0x5801401200b005802c00a009005802c0b else 0x7802800a009004803c01400500480240f) else (if i < 367 then 0x5001400a000004802800a00500000240a else 0x6801400a007004803400a00500380240d)))) else (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then 0x8802401200b0068044012009005803411 else 0x3800400800a003801c002004005001c0a) else (if i < 371 then 0x5802400e00b006002c01200700580300c else 0x3802c00a007045001c01600500380240b)) else (if i < 374 then (if i < 373 then 0x2801c010005002801400e008002801408 else 0x2802c00c005002801401600600280140b) else (if i < 375 then 0x18014116007000800c00a00b00380040b else 0x4801000c0040018024008006002000c09))) else (if i < 380 then (if i < 378 then (if i < 377 then 0xc00e0070038000006007003801c07 else 0x3003c01e00f005801801e00f007802c0f) else (if i < 379 then 0x4002001600f006802001000b00780340f else 0x4002c01600d005802001600b006802c0d)) else (if i < 382 then (if i < 381 then 0x4802c02600f0068024016013007803413 else 0x4803c00c00b006802401e00600580340f) else (if i < 383 then 0x4804001200b0048024020009005802410 else 0x1400a008001000000a005004000808)))))
def tailGroup12 (i : ℕ) : ℕ := (if i < 400 then (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then 0x30014006003001801800a003001800c06 else 0x2800c0120050038014006009002823009) else (if i < 387 then 0x4800c00600b002002400600300580100b else 0x480280120050038024014009002801c0a)) else (if i < 390 then (if i < 389 then 0x80000080060030004000004003001806 else 0x4802401a00e006802401200d04680340e) else (if i < 391 then 0x4001400a005000802000a005002800408 else 0x282380060010010014012003000800809))) else (if i < 396 then (if i < 394 then (if i < 393 then 0x38004004004001001c002002002000807 else 0x3803c016009003801c01e00b004801c0f) else (if i < 395 then 0x6803401e017009803401a00f00b804c17 else 0x6802801a007006803401400d00380340d)) else (if i < 398 then (if i < 397 then 0x3803401200b004801c01a00904780240d else 0x6801c00e003004003400e00700180200d) else (if i < 399 then 0x2800c0060900038014006003006801c0d else 0x1801400c008003000c00a006004001808)))) else (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then 0x2803401c00d004801401a00e00680240e else 0x5005001c00c008002802800e006004014) else (if i < 403 then 0x3001400c002001001800a006001000806 else 0x38014004002004001c00a002001002008)) else (if i < 406 then (if i < 405 then 0x8002801000c0040040014008006002010 else 0x7006001c01000a003803000e008005018) else (if i < 407 then 0x4002801400e005002001400a00700280e else 0x70020012008002003801000900400100e))) else (if i < 412 then (if i < 410 then (if i < 409 then 0x2003000c004004001001800600200200c else 0x300240000060018018012000003000c09) else (if i < 411 then 0x5002801000b003002801400800580180b else 0x2001800c00a004001000c00600502440a)) else (if i < 414 then (if i < 413 then 0x20030014004002801001800a00200140c else 0x38010008006002001c008004003001007) else (if i < 415 then 0x48018004006003002400c002003001809 else 0x5000800c0040018248004006002000c0a)))))
def tailGroup13 (i : ℕ) : ℕ := (if i < 432 then (if i < 424 then (if i < 420 then (if i < 418 then (if i < 417 then 0x4000c0060020028020006003001001408 else 0x4003801c00a049802001c00e005003c0f) else (if i < 419 then 0x3803001400a005001c01800a00500280c else 0x5001c01c010006002800e00e008003010)) else (if i < 422 then (if i < 421 then 0x3001801400e007001800c00a00700380e else 0x7803c02a00f008803c01e015007804415) else (if i < 423 then 0x6003002201100a0030018011008805014 else 0x8802802800c0088044014014006004414))) else (if i < 428 then (if i < 426 then (if i < 425 then 0x8002c02000b0098040016010005804c13 else 0x8002c01e010009804001600f008004c13) else (if i < 427 then 0x5801801a003006002c00c00d00180300d else 0x5802c018008004802c01600c00400240c)) else (if i < 430 then (if i < 429 then 0x4a001400c009002801800a006004801409 else 0x7804001800d004803c02000c006802410) else (if i < 431 then 0x48028018007004802401400c00380240c else 0x4801c012009004802400e009004802409)))) else (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then 0x38034012096008001c01a009007825410 else 0x2802c010006005001401600800300280b) else (if i < 435 then 0x30028018006004001801409700300200c else 0x1002400a0060028008012005003001409)) else (if i < 438 then (if i < 437 then 0x7804801c00f005803c13000e007802c12 else 0x5826801200a004026401a00900500200d) else (if i < 439 then 0x4e803000e00804e002c01800704d802c0c else 0x7003c01600f004003801e00b00780200f))) else (if i < 444 then (if i < 442 then (if i < 441 then 0x7802014000b04f803c01000b04f00300f else 0x2800c00c00c0038014006006006001c0c) else (if i < 443 then 0x3001401200a006801800a00900500340d else 0x4801c00c006003802400e006003001c09)) else (if i < 446 then (if i < 445 then 0x4801801a006005002400c00d00300280d else 0x48018018006007002400c00c00300380e) else (if i < 447 then 0x50802800c00a0070040014006005003810 else 0x7003001e007006003801800f00380300f)))))
def tailGroup14 (i : ℕ) : ℕ := (if i < 464 then (if i < 456 then (if i < 452 then (if i < 450 then (if i < 449 then 0x7803c00e0a3006028801e00700600300f else 0x6801c01600b007803400e00b005803c0f) else (if i < 451 then 0x7829401800e006029002200c007003011 else 0x6803001800f006003401800c00780300f)) else (if i < 454 then (if i < 453 then 0x5802c14e00f006002c01600f05300300f else 0x3001c012007005801800e009003802c0b) else (if i < 455 then 0x4801c014010005802400e00a054002c10 else 0x3001800c008004801800c006004002409))) else (if i < 460 then (if i < 458 then (if i < 457 then 0x50018012009003802800c009004801c0a else 0x5000c00e00600302a400600700300180a) else (if i < 459 then 0x7804c01600d004803c02600b006802413 else 0x78024026010007803c0120aa008003c13)) else (if i < 462 then (if i < 461 then 0x3802802000b005001c014010005802810 else 0x7003401400a005003801a00a00500280e) else (if i < 463 then 0x182ac008000002800c008004000001405 else 0x57002c008009005001c15a00405600280b)))) else (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then 0x102bc01200b004000800e00900580200b else 0x3801400e009002801c160007004801409) else (if i < 467 then 0x81620070000000004004003800007 else 0x1001400e0030000008164007001800007)) else (if i < 470 then (if i < 469 then 0x302d401200300202d00100b3001801009 else 0x5b800c00e00d003003000600705b00180d) else (if i < 471 then 0x1800c00a007002800c0060b900382e007 else 0x5d801000c00605d0024008006003000c09))) else (if i < 476 then (if i < 474 then (if i < 473 then 0x602f00100060018030014008003000c0c else 0x3802c010007001801c016008003800c0b) else (if i < 475 then 0x3801c00c002004001c00e006001002008 else 0x98030024013007804c018012009803c13)) else (if i < 478 then (if i < 477 then 0x50030014005003002801800a00280180c else 0x5004400e0070078028022007003803c11) else (if i < 479 then 0x3802c00e00b006801c01600700580340d else 0x4002400a00b05f002001200505e803c0f)))))
def tailGroup15 (i : ℕ) : ℕ := (if i < 496 then (if i < 488 then (if i < 484 then (if i < 482 then (if i < 481 then 0x2801801600d002801400c0bf00680140d else 0x4001000a0070040020008005003830008) else (if i < 483 then 0x60801401a009002802400a00d00480140d else 0x2802c01e008004801418400f00400240f)) else (if i < 486 then (if i < 485 then 0x2000801000b00380100040c3005801c0b else 0x20018188002002001000c008001001008) else (if i < 487 then 0x3801800e007062801c00c007003802409 else 0x5802c00e0c8003831c01600700383180b))) else (if i < 492 then (if i < 490 then (if i < 489 then 0x648028016007005803c01400b003802c0f else 0x3801c012007003001c00e0ca003801809) else (if i < 491 then 0x3801000e00b005801c008007005832c0b else 0x3801c19c009004001c19a007066002009)) else (if i < 494 then (if i < 493 then 0x50038018012004002801c00c009002012 else 0x7003c01000e067803801e008007004812) else (if i < 495 then 0x78048014012007803c1a000a009003c12 else 0x7803c014012007003c01e00a009003812)))) else (if i < 504 then (if i < 500 then (if i < 498 then (if i < 497 then 0x680240120100068034012009008003410 else 0x68040018009004803402000c004802410) else (if i < 499 then 0x78018014009004803c00c00a00480240f else 0x78048020009006003c024010004803012)) else (if i < 502 then (if i < 501 then 0x40018012008005802000c009004002c0b else 0x28344010004002001400a008002001008) else (if i < 503 then 0x40020018008004002001000c00400200c else 0x5803801800f004002c1a600c06900200f))) else (if i < 508 then (if i < 506 then (if i < 505 then 0x3803801c00a006801c01c00e00500340e else 0x3801000a00a005801c00800500503500b) else (if i < 507 then 0x5801400a009003835400a005004801c0b else 0x28014010004002001400a008002001008)) else (if i < 510 then (if i < 509 then 0x600280100050058030014008002802c0c else 0x6803801c0d6005003401c00e008802811) else (if i < 511 then 0x5802801c00a004002c01400e00500200e else 0x403600120d70038020014009006001c0c)))))
def tailGroup16 (i : ℕ) : ℕ := (if i < 528 then (if i < 520 then (if i < 516 then (if i < 514 then (if i < 513 then 0x7002800e00b06d80381b400706c80280e else 0x3837c00e00b00503780180dd00583700c) else (if i < 515 then 0x2802400800c004001401200400600200c else 0x4001400c009002802000a006070001409)) else (if i < 518 then (if i < 517 then 0x3002400c0100070018012006008003810 else 0x40014016005005002000a00b00280280b) else (if i < 519 then 0x4001400c006005002000a00600300280a else 0x4802001e00607100240100e100300280f))) else (if i < 524 then (if i < 522 then (if i < 521 then 0x2801400e005004001400a007002802008 else 0x72003802200b009038c01c011005804812) else (if i < 523 then 0x88048024015007004402401200a803815 else 0x72802401200d002803c01200900680140f)) else (if i < 526 then (if i < 525 then 0x6002000a005004803001000500280240c else 0x5802000a00e006802c01000500700340e) else (if i < 527 then 0x7380341cc00b005803801a010005802c10 else 0x603a801600e005803001c0e9074002c0e)))) else (if i < 536 then (if i < 532 then (if i < 530 then (if i < 529 then 0x503b401400b07600281d600a00580380e else 0x4802401a00b002802401200d00580140d) else (if i < 531 then 0x4002c01c00c004002001600e00600200e else 0x3001800c005077801800c00600283b808)) else (if i < 534 then (if i < 533 then 0x30028014010003001801400a078001810 else 0x303d41e800a00300180140f307903c40a) else (if i < 535 then 0x3002001200707b80181ec009003801809 else 0x503e000c009005002801c00600480280e))) else (if i < 540 then (if i < 538 then (if i < 537 then 0x38018006007002001c00c00307c801007 else 0x7d0020008004006002001000400200300c) else (if i < 539 then 0x2001c1fa008007001000e0fc00403ec0e else 0x5002c01800500203f801600c00280100c)) else (if i < 542 then (if i < 541 then 0x1802800200607f800c014001003001c0a else 0x1800400a003080000c002005001801c07) else (if i < 543 then 0x48010016004005802400800b002002c0b else 0x80404018008006804001a00c004003410)))))
def tailGroup17 (i : ℕ) : ℕ := (if i < 560 then (if i < 552 then (if i < 548 then (if i < 546 then (if i < 545 then 0x8002002000d0068040010102006803410 else 0x6004001a00c008003020800d006040c10) else (if i < 547 then 0x3801c014007004801c00e00a00380240a else 0x58028010007005002c01400800380280b)) else (if i < 550 then (if i < 549 then 0x2001c014008001001000e00a00400080a else 0x2003400c007004001001a00600380200d) else (if i < 551 then 0x4001c014007004002000e00a00380200a else 0x3801401c006005801c00a00e003002c0e))) else (if i < 556 then (if i < 554 then (if i < 553 then 0x50038016007003802801c00b003801c0e else 0x8801c00e00b005841400e007005802c11) else (if i < 555 then 0x4003001c00c008002001800e006004010 else 0x6804001c00d006803402000e006803410)) else (if i < 558 then (if i < 557 then 0x4002000e00a006002001000700500300c else 0x5002c018007007002801600c00380380e) else (if i < 559 then 0x8014002003004000420c001001802008 else 0x18020002005002000c010001083801008)))) else (if i < 568 then (if i < 564 then (if i < 562 then (if i < 561 then 0x4002400800c004002001200400600200c else 0x2800400800500300e8002004002801806) else (if i < 563 then 0x84003000600a004802001800300500240c else 0x85801400400c085002000a00208480280c)) else (if i < 566 then (if i < 565 then 0x1002000c10c005000801000600300280a else 0x4801000810f002843800810d00500140a) else (if i < 567 then 0x200200080060888010010004088001808 else 0x89802000e004089003401000700200380e))) else (if i < 572 then (if i < 570 then (if i < 569 then 0x300100080050038454008114002801c07 else 0x5001c01a009002002800e00d00480100d) else (if i < 571 then 0x2000c00c0080020010006006004001008 else 0x50024006006004002801200300300200a)) else (if i < 574 then (if i < 573 then 0x1801800a005001800c00c005002800c06 else 0x3001c01000408c001800e11700204580d) else (if i < 575 then 0x8c801c00c006005001c00e00600300280a else 0x80034014011007004001a00a008803811)))))
def tailGroup18 (i : ℕ) : ℕ := (if i < 592 then (if i < 584 then (if i < 580 then (if i < 578 then (if i < 577 then 0x5003401400b004002801a00a00580200d else 0x8d802c234009004803801600c00480240e) else (if i < 579 then 0x8003c01811c008004001e00c009804013 else 0x6002001800d004047801011d00680200d)) else (if i < 582 then (if i < 581 then 0x80030242009090004023e00d004803010 else 0x3801001800e006801c00800c00700340e) else (if i < 583 then 0x7003801000a008803801c008005048811 else 0x5801c00e123004802c00e00700680240d))) else (if i < 588 then (if i < 586 then (if i < 585 then 0x3002401600c001801801200b006000c0c else 0x1801800c00a003800c00c006005001c0a) else (if i < 587 then 0x500280200140080028014010092004014 else 0x80030014014007004001800a00a003814)) else (if i < 590 then (if i < 589 then 0x58030010009005802c018008004802c0c else 0x7002401e00b005803801200f005802c0f) else (if i < 591 then 0x500300120060080028018009003004010 else 0x3803800c009003001c01c00600480180e)))) else (if i < 600 then (if i < 596 then (if i < 594 then (if i < 593 then 0x4801824c00a092802400c00d00500300d else 0x3003800c006005001801c00600300280e) else (if i < 595 then 0x60020252006094003024e00900300200c else 0x4001801012b00384a800c008005001c0a)) else (if i < 598 then (if i < 597 then 0x96803001800b00404b001800c00580200f else 0x40020012008098002025e00909700280a) else (if i < 599 then 0x30020014009001801801000a004800c0a else 0x1801800c003004000c00c006001802008))) else (if i < 604 then (if i < 602 then (if i < 601 then 0x280200120060988014010009003002409 else 0x30018014132004801800c00a00600240c) else (if i < 603 then 0x1803000a009004000c01800509980200c else 0x184d000a007001800c012005003800c09)) else (if i < 606 then (if i < 605 then 0x28030010008006001401800800404d40c else 0x4002026c007003002001000a00380180a) else (if i < 607 then 0x4802c012008004002401600900400200b else 0x7002402200d00704dc012011006803811)))))
def tailGroup19 (i : ℕ) : ℕ := (if i < 624 then (if i < 616 then (if i < 612 then (if i < 610 then (if i < 609 then 0x48038022138007002401c011008803811 else 0x8803401a00e008804401a00d00704e411) else (if i < 611 then 0x4803802213a006802401c011008803411 else 0x7002000a007004803801000500380240e)) else (if i < 614 then (if i < 613 then 0x40030024008006002001813b004003012 else 0x5803001000f004002c01800800780200f) else (if i < 615 then 0x4801401200a006802400a00900500340d else 0x40028016004002802001400b00200140b))) else (if i < 620 then (if i < 618 then (if i < 617 then 0x4003001600b004802001800b00580240c else 0x38020008004002801c278004002001408) else (if i < 619 then 0x1801c016008003800c00e00b004001c0b else 0x2803c01000d002801401e00800680140f)) else (if i < 622 then (if i < 621 then 0x5001c016004004802800e00b00200240b else 0x4001400e00909f002000a00709e80380e) else (if i < 623 then 0x2801c00a004004801400e005002002409 else 0x200100080070030010008004003801807)))) else (if i < 632 then (if i < 628 then (if i < 626 then (if i < 625 then 0x20024016008002801001200b00400140b else 0x7004802200b0078038024011005803c12) else (if i < 627 then 0x804fc02200d0088040028011006804414 else 0x4803828200d004802401c00d0a000240e)) else (if i < 630 then (if i < 629 then 0x7850c01400c005050801a00a00600280f else 0x5002c01a146005051401614400680280d) else (if i < 631 then 0x4051c018008005002001c00c00400280e else 0x5003400e00c002002801a00700600100d))) else (if i < 636 then (if i < 634 then (if i < 633 then 0x3802c008007004001c01600400380200b else 0x60020014008002003001000a00400100c) else (if i < 635 then 0x6805402200b007803402a011005803c15 else 0x5804402200b0a4002c022011005805415)) else (if i < 638 then (if i < 637 then 0x5003001e010006002801800f008003010 else 0x3801c00e007005801c00e007003802c0b) else (if i < 639 then 0x4001c00e00f005002000e00700780280f else 0x50038294007005802829200d003802c0e)))))
def tailGroup20 (i : ℕ) : ℕ := (if i < 656 then (if i < 648 then (if i < 644 then (if i < 642 then (if i < 641 then 0x3802c008009005001c01600400480280b else 0x6801c01600a008803400e00b005004411) else (if i < 643 then 0x3802c298009004001c29600900480200b else 0x6803002000d004803401814d006802410)) else (if i < 646 then (if i < 645 then 0x680282a0009003803429e0090a7001c0d else 0x7801c01200d006054400e00900680300f) else (if i < 647 then 0x380282a80090a9801c01400b0a900240b else 0xaa8020008006002002801000400300100a))) else (if i < 652 then (if i < 650 then (if i < 649 then 0x20018012003005001000c00900185580a else 0x7002000a006004803801000500300240e) else (if i < 651 then 0x4003c018006003802001e00c003001c0f else 0x4002001000b005002001000800580280b)) else (if i < 654 then (if i < 653 then 0x2002401600b004001001200b00580200b else 0x6803401200f008803401a009007804411) else (if i < 655 then 0x7003c01c007007003801e00e00380380f else 0x2802c2b40050ac80142b00090ab80140b)))) else (if i < 664 then (if i < 660 then (if i < 658 then (if i < 657 then 0x280182b8005004001400c0070ad802008 else 0x2801400e009003801400a15e004857409) else (if i < 659 then 0x480202c0009002802401015f00480140f else 0x1000800000600200080040000b0801006)) else (if i < 662 then (if i < 661 then 0x800a0090030000004005004858809 else 0x1001800c005003800800c163002801c07) else (if i < 663 then 0x48590006007005802400e003003802c0b else 0xb28010014003005802400800a001802c0b))) else (if i < 668 then (if i < 666 then (if i < 665 then 0x4800c00e006006859c00600700305980d else 0x38010008007003801c008004003801c07) else (if i < 667 then 0x3802c00e00b005001c01600700580280b else 0x300280140090038018014168004801c0a)) else (if i < 670 then (if i < 669 then 0x6802400c0090b4803401200600480340d else 0x4801800e009004002400c007004802009) else (if i < 671 then 0x2002c01400a007001001600a00500380e else 0x7004001c00a004003802000e005002010)))))
def tailGroup21 (i : ℕ) : ℕ := (if i < 688 then (if i < 680 then (if i < 676 then (if i < 674 then (if i < 673 then 0x6002401400a004803001200a00500240c else 0x78018014009003803c00c00a004801c0f) else (if i < 675 then 0x38034010010003801c01a008008001c10 else 0x48024016005006002401200b00280300c)) else (if i < 678 then (if i < 677 then 0x5801800e00b004002c00c0070b500200b else 0x7001c01c00a004003800e16b00500200e) else (if i < 679 then 0x70048020016006003802401000b003016 else 0x600482d80120060030024016009003016))) else (if i < 684 then (if i < 682 then (if i < 681 then 0x5804001a00d005802c02000d006802c10 else 0x6803c02200e008803401e011007004411) else (if i < 683 then 0x8003002600e0080040018013007004013 else 0x4000800a0020018020004005001000c08)) else (if i < 686 then (if i < 685 then 0x6003802000d00a003001c010006805014 else 0x6803c01a00a005003401e00d00500280f) else (if i < 687 then 0x1802c00c008001000c01600600400080b else 0x40010016006004002000800b00300200b)))) else (if i < 696 then (if i < 692 then (if i < 690 then (if i < 689 then 0x4004001000e0050020020008007002810 else 0x5003c016012004002801e00b009002012) else (if i < 691 then 0x40028014006003002001400a00300180a else 0x4003c01800c004802001e00c00600240f)) else (if i < 694 then (if i < 693 then 0xb68018010008002002c00c00800400100b else 0x5802c012006007002c01600900305b80e) else (if i < 695 then 0x8002001400a006004001000a005003010 else 0xb7802c01800c004004001600c006002010))) else (if i < 700 then (if i < 698 then (if i < 697 then 0x4002c01000c0080020016008006004010 else 0x28028018006004001401400c00300200c) else (if i < 699 then 0x5002001a00a002002801000d00500100d else 0x78028018006003803c01400c003001c0f)) else (if i < 702 then (if i < 701 then 0x6003002800c0090030018014006004814 else 0x5003001e00c006002801800f00600300f) else (if i < 703 then 0x70030020014006003801801000a003014 else 0x6003001000f005003001800800780280f)))))
def tailGroup22 (i : ℕ) : ℕ := (if i < 720 then (if i < 712 then (if i < 708 then (if i < 706 then (if i < 705 then 0x90030018014006004801800c00a003014 else 0x7803001800e009803c01800c007004c13) else (if i < 707 then 0x505c001e00f006802802400f007803412 else 0x80034012013008004001a009009804013)) else (if i < 710 then (if i < 709 then 0x20038010006005801001c008003002c0e else 0xb004c02600d00705c4026013006803816) else (if i < 711 then 0x9003802800e008004801c014007004014 else 0x3002c01000e004801801600800700240e))) else (if i < 716 then (if i < 714 then (if i < 713 then 0x7002000c17300585c8010006007802c0f else 0x300300100050038018018008002801c0c) else (if i < 715 then 0x60018012006006003000c00900300300c else 0x5001c008003002802800e00400180140a)) else (if i < 718 then (if i < 717 then 0x480200100060030024010008003001809 else 0x5801c00e004003002c00e00700200180b) else (if i < 719 then 0x500300080080ba002801800400400240c else 0x205d4010006003001000e008003001808)))) else (if i < 728 then (if i < 724 then (if i < 722 then (if i < 721 then 0x5003001017800605dc01817600400300c else 0xbd004801400800500402f200a004002812) else (if i < 723 then 0x88030016008004004401800b004002011 else 0x200082f60050028010004009002801409)) else (if i < 726 then (if i < 725 then 0x1802800a002003800c014005001001c0a else 0x100080100050030008004008002801808) else (if i < 727 then 0x3001c00817c000801800e004003800407 else 0x802001417e001800401017d003000c0a))) else (if i < 732 then (if i < 730 then (if i < 729 then 0x3801801c009005001c00c00e00480280e else 0x3000c01a008004801800600d00400240d) else (if i < 731 then 0x58024020009004802c012010004802410 else 0x5003801201000600282fe009008003010)) else (if i < 734 then (if i < 733 then 0x6802800e00a005003401400700500280d else 0x3001c010007004801800e008003802409) else (if i < 735 then 0x48040018009005802402000c004802c10 else 0x7803001200d004803c01800900680240f)))))
def tailGroup23 (i : ℕ) : ℕ := (if i < 752 then (if i < 744 then (if i < 740 then (if i < 738 then (if i < 737 then 0x5802c01000a007802c016008005003c0f else 0x3001800c007007001800c00600380380e) else (if i < 739 then 0x3002c01800a003001830000c00500180c else 0x3003000e0090c180183040070c080300c)) else (if i < 742 then (if i < 741 then 0x30020018005003801801000c002801c0c else 0x8004401c00a007004002200e005003811) else (if i < 743 then 0x7001800c00b003803800c006005801c0e else 0x60010014006003003000800a00300180c))) else (if i < 748 then (if i < 746 then (if i < 745 then 0x6803800c008006061001c00600400300e else 0xc3001c00a00c0c2802800e00500600300c) else (if i < 747 then 0x30020014004003001801000a00200180a else 0x4001400800b004002000a00400580200b)) else (if i < 750 then (if i < 749 then 0x9061c018012006804802a00c009003415 else 0x8805c01a00f009804402e00d007804c17) else (if i < 751 then 0x5801c012007007002c00e00900380380e else 0x7803401e00f007803c01a00f007803c0f)))) else (if i < 760 then (if i < 756 then (if i < 754 then (if i < 753 then 0x9003c01a00b007804801e00d005803c12 else 0x38004002002002001c002001001001007) else (if i < 755 then 0x7802c01800d009803c01600c006804c13 else 0x6004c01c009006003002600e004803013)) else (if i < 758 then (if i < 757 then 0x5003801a00e004002801c00d00700200e else 0x1001c014005002800800e00a00280140a) else (if i < 759 then 0x5001c00a003003802800e005001801c0a else 0x4804401c007005002402200e003802811))) else (if i < 764 then (if i < 762 then (if i < 761 then 0x3801c01a00f004801c00e00d00780240f else 0xc4803c014009005803c31000a004802c0f) else (if i < 763 then 0x4803c012007005802401e009003802c0f else 0x3802c01400f003801c01600a007801c0f)) else (if i < 766 then (if i < 765 then 0x3802c01c008005801c01600e004002c0e else 0x4801c016009002802400e00b00480140b) else (if i < 767 then 0xc5001c00a003003802800e005001801c0a else 0x5001401400d004002800a00a0c580200d)))))
def tailGroup24 (i : ℕ) : ℕ := (if i < 784 then (if i < 776 then (if i < 772 then (if i < 770 then (if i < 769 then 0x5801000a009003802c008005004801c0b else 0x600240120070018030012009003800c0c) else (if i < 771 then 0x70014012006005803800a009003002c0e else 0x3802c01c00b004801c01600e00580240e)) else (if i < 774 then (if i < 773 then 0x5802c016011009802c01600b008804c13 else 0x7003402a012005803801a015009002c15) else (if i < 775 then 0x5804402600b005802c022013005802c13 else 0x5803c01a009005802c01e00d004802c0f))) else (if i < 780 then (if i < 778 then (if i < 777 then 0x6804c01600b007803402600b005803c13 else 0x7004c01600b005803802600b005802c13) else (if i < 779 then 0x7002401c18c006003801200e008803011 else 0x7804801800f004803c02400c007802412)) else (if i < 782 then (if i < 781 then 0x7002401800e004803801200c00700240e else 0x2801800a00d002801400c00500680140d) else (if i < 783 then 0x28034014005003001401a00a00280180d else 0x58014010005004802c00a00800280240b)))) else (if i < 792 then (if i < 788 then (if i < 786 then (if i < 785 then 0x8003401a009005804001a00d004802c10 else 0x5801401218d004802c00a00900500240b) else (if i < 787 then 0x2863800e00d0058014018007006802c0d else 0x2801000e0060058014008007003002c0b)) else (if i < 790 then (if i < 789 then 0x3801800a005002001c00c005002801007 else 0x30014010191005801800a190006863c0d) else (if i < 791 then 0x2064c016006005801001200b00306480b else 0xca00280080070018028014004003800c0a))) else (if i < 796 then (if i < 794 then (if i < 793 then 0xca802402000d0068040012010006803410 else 0x6801800c008003803400c006004001c0d) else (if i < 795 then 0x4804432e00b004002432c00d005802011 else 0x70030016008004003801800b00400200e)) else (if i < 798 then (if i < 797 then 0x78028010008004003c01400800400200f else 0x5802001000f005002c01000800780280f) else (if i < 799 then 0x78030012009004803c01800900480240f else 0x58024016006003002c01200b00300180b)))))
def tailGroup25 (i : ℕ) : ℕ := (if i < 816 then (if i < 808 then (if i < 804 then (if i < 802 then (if i < 801 then 0x3802801200a007001c01400900500380e else 0x5805401e011006802c02a00f008803415) else (if i < 803 then 0x6804001a009006803402000d004803410 else 0x6805401a00d006803402a00d006803415)) else (if i < 806 then (if i < 805 then 0x98040016010007066002000b008003813 else 0x7005002200a0088038028011005004414) else (if i < 807 then 0x2802401800f003801401200c007801c0f else 0x4802c016005002802401600b00280140b))) else (if i < 812 then (if i < 810 then (if i < 809 then 0x3003401200b003801801a009005801c0d else 0x3803401000b003801c01a008005801c0d) else (if i < 811 then 0x6802c02600d0068034016013006803413 else 0x40014018008003802000a00c004001c0c)) else (if i < 814 then (if i < 813 then 0x5002400e009002002801200700480100a else 0x38038014004004801c01c00a00200240e) else (if i < 815 then 0x6802801a007003803401400d003801c0d else 0x4866801e0070060024020199003803010)))) else (if i < 824 then (if i < 820 then (if i < 818 then (if i < 817 then 0x3802401400c003001c01200a00600180c else 0x3002401000d003001801200800680180d) else (if i < 819 then 0x5801400c004002002c00a00600200100b else 0x4001c008009003866c00e004004801c09)) else (if i < 822 then (if i < 821 then 0x2002433c009006801033a00b0ce00340d else 0x5801401400d004802c00a19f00680240d) else (if i < 823 then 0x5800c008003004002c00600400180200b else 0x2868000c003003001401400600180180a))) else (if i < 828 then (if i < 826 then (if i < 825 then 0x1802400e003003000c012007001801809 else 0xd0802c01600e004804401600b007002411) else (if i < 827 then 0x4803001200d004802401800900680240d else 0x4068800e0050010020010007002800808)) else (if i < 830 then (if i < 829 then 0x4801c00400b00200243480020d180100b else 0x18018008003001800c00c004001800c06) else (if i < 831 then 0x480300120050038024018009002801c0c else 0x48024016011007802401200b008803c11)))))
def tailGroup26 (i : ℕ) : ℕ := (if i < 848 then (if i < 840 then (if i < 836 then (if i < 834 then (if i < 833 then 0x58030012010009802c018009008004c13 else 0x8003401200d005004001a009006802810) else (if i < 835 then 0x6001c01800a0d2803000e00c005003c0f else 0x5801c00a007004802c00e00500380240b)) else (if i < 838 then (if i < 837 then 0x60034012009008803001a009004804411 else 0x8802c01a009004804401600d004802411) else (if i < 839 then 0x6003401200c006803001a00900600340d else 0x7803801a011005803c01c00d008802c11))) else (if i < 844 then (if i < 842 then (if i < 841 then 0x600240080070018030012004003800c0c else 0xa003834c00d007805001c017006803c17) else (if i < 843 then 0x6004401400a004803002200a005002411 else 0x580280121a7008802c014009007804411)) else (if i < 846 then (if i < 845 then 0x4801400e00d004002400a00700680200d else 0x3803400e009005801c01a007004802c0d) else (if i < 847 then 0x3802001a1a9004801c0101a800680240d else 0x2801c01a00b003801400e00d005801c0d)))) else (if i < 856 then (if i < 852 then (if i < 850 then (if i < 849 then 0x7801c010007006003c00e00800380300f else 0x9002c02200f0078048016011007803c12) else (if i < 851 then 0x4801400e00b003802400a007005801c0b else 0x30030012005004801801800900280240c)) else (if i < 854 then (if i < 853 then 0xd58018354008001802c00c00d004000c0d else 0x2803401c007005001401a00e00380280e) else (if i < 855 then 0x6803802000a005003401c010005002810 else 0x5003401800a005002801a00c00500280d))) else (if i < 860 then (if i < 858 then (if i < 857 then 0x6002c018008008003001600c004004010 else 0x78024358007003803c01200e003801c0f) else (if i < 859 then 0x3801c00a007004001c00e005003802008 else 0x5004000c00d0040028020006006802010)) else (if i < 862 then (if i < 861 then 0x6004001c016009003002000e00b004816 else 0x8802801c00e006004401400e007003011) else (if i < 863 then 0x7003801c016007003801c00e00b003816 else 0x8804435a00c0058044022014006002c14)))))
def tailGroup27 (i : ℕ) : ℕ := (if i < 880 then (if i < 872 then (if i < 868 then (if i < 866 then (if i < 865 then 0x7804802400b005803c024012005802c12 else 0x2801401000b005001400a00800580280b) else (if i < 867 then 0x58018010004004002c00c00800200200b else 0x2002801800300480100141af00186b80c)) else (if i < 870 then (if i < 869 then 0x70038022008005803801c011004002c11 else 0x68034020008005803401a1b0004002c10) else (if i < 871 then 0x6801801400a004003400c00a00500200d else 0x6804401800a00a003402200c005005014))) else (if i < 876 then (if i < 874 then (if i < 873 then 0x5002802000a0090028014010005004812 else 0x6002802400e0050030014012007002812) else (if i < 875 then 0x6802802400a0050034014012005002812 else 0x6801400800a004003400a00400500200d)) else (if i < 878 then (if i < 877 then 0xa806002000f0070054362010007803818 else 0x5803801800a009002c01c00c005004812) else (if i < 879 then 0x6802c0100120058034016008009002c12 else 0x3001801600e004001800c00b00700200e)))) else (if i < 888 then (if i < 884 then (if i < 882 then (if i < 881 then 0x40018020009006802000c010004803410 else 0x30038010008006001801c00800400300e) else (if i < 883 then 0x600400120120080030020009009004012 else 0x30038014008004801801c00a00400240e)) else (if i < 886 then (if i < 885 then 0x486cc0101b2005002401c00800700280e else 0x4002000c00e005002001000600700280e) else (if i < 887 then 0x6801800e00a005003400c00700500280d else 0x50020010006002002801000800300100a))) else (if i < 892 then (if i < 890 then (if i < 889 then 0x48038008007004802436800400380240e else 0x6002401a00d008803001200d006804411) else (if i < 891 then 0x7003000e00a004003801800700500200e else 0x4002801200400400200141b500200200a)) else (if i < 894 then (if i < 893 then 0x300100181b6005001800800c00580280c else 0x3001000a003005001800800500180280a) else (if i < 895 then 0x2803001c00a0dc801437000e0db801c0e else 0xdd0018012002001802400c009001000c09)))))
def tailGroup28 (i : ℕ) : ℕ := (if i < 912 then (if i < 904 then (if i < 900 then (if i < 898 then (if i < 897 then 0x5000c00a1bc005002800600500406ec0a else 0x20010018005004801000800c00280240c) else (if i < 899 then 0x3801000c007003801c008006003801c07 else 0x500100080080038028008004004001c0a)) else (if i < 902 then (if i < 901 then 0x6003c02400c005003001e012006002812 else 0xde803001400c007803c01800a006003c0f) else (if i < 903 then 0x3002401200d004001801200900680200d else 0x50028016008002802801400b00400140b))) else (if i < 908 then (if i < 906 then (if i < 905 then 0x6001c00a006002803000e00500300140c else 0x4003801000b004002001c00800580200e) else (if i < 907 then 0x880200141bf00686f801000a008003411 else 0x5003401000b003802801a008005801c0d)) else (if i < 910 then (if i < 909 then 0x5003800e009003802801c007004801c0e else 0x7802c01c008005803c01600e004002c0f) else (if i < 911 then 0x8070001000a004004001e008005002010 else 0x6802c01e007004803401600f00380240f)))) else (if i < 920 then (if i < 916 then (if i < 914 then (if i < 913 then 0x7802c022009004803c016011004802411 else 0xb004401e1c1008005802200f00c804019) else (if i < 915 then 0x6002802400e0070030014012007003812 else 0x5870c02800c00a002c0281c2006005014)) else (if i < 918 then (if i < 917 then 0x6002802000e0060030014010007003010 else 0x8003401a010006804001a00d008003410) else (if i < 919 then 0x40014016008004802000a00b00400240b else 0x4803801000c005002401c00800600280e))) else (if i < 924 then (if i < 922 then (if i < 921 then 0x5002c38a0130e20028016013009804c13 else 0x8802c01a010006804401600d008003411) else (if i < 923 then 0x5803401200b007802c01a009005803c0f else 0x4802001600d004802401000b0e300240d)) else (if i < 926 then (if i < 925 then 0x4004801a00f006802002400d0e3803412 else 0xe6072c0121ca005872401a1c8006002c10) else (if i < 927 then 0xe7803001600c005802439c00b0e6802c0c else 0x6875001a00b0e9874801e1d1005874012)))))
def tailGroup29 (i : ℕ) : ℕ := (if i < 944 then (if i < 936 then (if i < 932 then (if i < 930 then (if i < 929 then 0xeb80343ac00e0ea802801a00d00700300e else 0x6003c3aa00d0ed00303b200c0ec004010) else (if i < 931 then 0x607803be1de00780303ba1dc0ed803c11 else 0x4879001000b006078c3c40080f0803010)) else (if i < 934 then (if i < 933 then 0x28024016007005001401200b00387940b else 0x5804c0161e7009802c02600b009879813) else (if i < 935 then 0x5802802000d008802c014010006804411 else 0x500480201e900880280241e8008804412))) else (if i < 940 then (if i < 938 then (if i < 937 then 0x4802c01e00d007802401600f006803c0f else 0x4002c01a009004002001600d00480200d) else (if i < 939 then 0xf680143d80070f580243d400b003802c0b else 0x407bc012006003802000e00900307b809)) else (if i < 942 then (if i < 941 then 0x500343e60090f900283e20090f8001c0d else 0x380200160040fa001c01000b00200300c) else (if i < 943 then 0x300100161f600400180081f500500200b else 0x78058020013008803c3ee010009804416)))) else (if i < 952 then (if i < 948 then (if i < 946 then (if i < 945 then 0x7803c01800e006003c01e00c0fc00300f else 0x6003c02200d006003001e1f9006803011) else (if i < 947 then 0x8004c02200c0098040026011006004c13 else 0x580383f400a006802c01c011005003411)) else (if i < 950 then (if i < 949 then 0x6801c3fe1fe0fe87f000e1fb00680200f else 0x1008030400007005002001800b00380280c) else (if i < 951 then 0x7003000e0080078038018007004003c0f else 0x7881c40c2050038810014203101001c0f))) else (if i < 956 then (if i < 954 then (if i < 953 then 0x6003402600f009003001a013007804813 else 0x7805001400f007003c02800a007803814) else (if i < 955 then 0x80024014009007004001200a004803810 else 0x8003c01400c006004001e00a006003010)) else (if i < 958 then (if i < 957 then 0x500280240120090028014209009082012 else 0x5003c01e010008802801e00f008004411) else (if i < 959 then 0x5002801800e004002801400c00700200e else 0x5003001c010007802801800e008003c10)))))
def tailGroup30 (i : ℕ) : ℕ := (if i < 976 then (if i < 968 then (if i < 964 then (if i < 962 then (if i < 961 then 0x9004802400a009082c024012005082812 else 0x78040022013107003c41a011106003c13) else (if i < 963 then 0x6003801820f007803001c00c009803c13 else 0x109804042400a108803c42000c005002010)) else (if i < 966 then (if i < 965 then 0x38020014008006001c01000a00400300c else 0x8002001800a007085001000c005003810) else (if i < 967 then 0x10b802c42c00a005002042a00b00500280b else 0x50020018007004002801021800380200c))) else (if i < 972 then (if i < 970 then (if i < 969 then 0x10e802843801110d803001421a10c803011 else 0x6087c01a00c007087801200d00600380e) else (if i < 971 then 0x5803001c00c110002c01800e006004010 else 0x112002844600c003802044400f110801c0f)) else (if i < 974 then (if i < 973 then 0x78038024226008003c01c012112804015 else 0x7002c0182290078038016228007089c0f) else (if i < 975 then 0x60030016008005003001800b00400280c else 0x7002c02022c00708ac01622a007803810)))) else (if i < 984 then (if i < 980 then (if i < 978 then (if i < 977 then 0x5803801a00e005802c01c22d007002c0e else 0x8004001400b009004002000a00588b812) else (if i < 979 then 0x119802846400d11888c045e009006803010 else 0x708dc01800600408d801823500308d00e)) else (if i < 982 then (if i < 981 then 0x3802801600a003001c01400b00500180b else 0x48034018006005002401a00c00300280d) else (if i < 983 then 0x508e400c00b00488e000e00600580240b else 0x3003400e00b007001801a00700580380e))) else (if i < 988 then (if i < 986 then (if i < 985 then 0x3002801a00a006801801400d00500340d else 0x5003400e23a004802801a00700700240e) else (if i < 987 then 0x4803801c013006802401c00e009803413 else 0x11e8048010010008004047800811d804012)) else (if i < 990 then (if i < 989 then 0x11f802047c009006802c01000a00480340d else 0x4002000c00c005802001000600609000c) else (if i < 991 then 0x5090c01a00e007890801c241007003c0f else 0x6803448a00f1220034482011007803811)))))
def tailGroup31 (i : ℕ) : ℕ := (if i < 1008 then (if i < 1000 then (if i < 996 then (if i < 994 then (if i < 993 then 0x68040020010008003448e010123004010 else 0x5002401a249006002801200d008892011) else (if i < 995 then 0x58038018011009002c01c00c008804812 else 0x3002001400c002801801000a00600140c)) else (if i < 998 then (if i < 997 then 0x125801c012005125002000e009002802009 else 0x2802400e24c004801401200700600240c) else (if i < 999 then 0x128003049e006004002849c00c12680200c else 0x58950010253005002c01425200709440e))) else (if i < 1004 then (if i < 1002 then (if i < 1001 then 0x4003001a009002802001825500480140d else 0x38030012005005801c018009002802c0c) else (if i < 1003 then 0x6003801c00f005803001c00e007802c0f else 0x7802002000d004803c010010006802410)) else (if i < 1006 then (if i < 1005 then 0x12c80204b000512b80344ac00600280280d else 0x509704b625a006002801a011005003011) else (if i < 1007 then 0x13000304be00e12f004001800d12e804c13 else 0x50030014009007002801800a00489840e)))) else (if i < 1016 then (if i < 1012 then (if i < 1010 then (if i < 1009 then 0x8802801200e0068988014009007003411 else 0x132802401800d132002801200c13180300d) else (if i < 1011 then 0x48038020010006002401c010008003010 else 0xa005001800c13380504cc00c006005014)) else (if i < 1014 then (if i < 1013 then 0x9803c016011009004c4d200b134004813 else 0x409b401c26c004802001c26b135002410) else (if i < 1015 then 0x13880284e000c00400284de010137002010 else 0x6802000c005005003401000600289c80d))) else (if i < 1020 then (if i < 1018 then (if i < 1017 then 0x709d4012008004003802027400409cc10 else 0x13b803001600800400244ec00b00400200c) else (if i < 1019 then 0x8003001000b13c80404f0008005802810 else 0x880300220090078044018011004803c11)) else (if i < 1022 then (if i < 1021 then 0x48034012007005802401a009003802c0d else 0x4803c01600e006802401e00b00709e80f) else (if i < 1023 then 0x13f002402201100889f401201113e09ec11 else 0x7004850200e008003850000f13f804012)))))
def tailGroup32 (i : ℕ) : ℕ := (if i < 1040 then (if i < 1032 then (if i < 1028 then (if i < 1026 then (if i < 1025 then 0x4803400e00b002802401a00700580140d else 0x50a0800a008005002801a00500400280d) else (if i < 1027 then 0x2802801200e003001401400914180180e else 0x70a180162850068a1001600b00500340e)) else (if i < 1030 then (if i < 1029 then 0x6802801600b007803401400b0058a1c0f else 0x1460a2c01628a0030a2400e28800480180e) else (if i < 1031 then 0x5804801a00e005802c51a00d007002c12 else 0x148803802800d148004451e28e006803c14))) else (if i < 1036 then (if i < 1034 then (if i < 1033 then 0x5803401a00a14a8a5001a2930050a480e else 0xa803402a297006805401a29600a803415) else (if i < 1035 then 0xa0030026010006805001801314c003414 else 0x78a6c01229a0038a6401c009007801c0f)) else (if i < 1038 then (if i < 1037 then 0x58034016007004802c01a00b00380240d else 0x4801800e00714e002400c007003802c0b) else (if i < 1039 then 0x4803c01400f008802401e00a0078a7411 else 0x1510a8401200b150002c53e00914f003410)))) else (if i < 1048 then (if i < 1044 then (if i < 1042 then (if i < 1041 then 0x7001c016009003003800e00b00480180e else 0x500300122a40048a8c01800900680240d) else (if i < 1043 then 0x153003c4f400e008003c01e00b152804010 else 0x154002c01c009005003054e00e00480280e)) else (if i < 1046 then (if i < 1045 then 0x700240222aa00880380120110088aa411 else 0x3002401200c005001801200900600280c) else (if i < 1047 then 0x40ab80182ad0058ab001e00c0048aac0f else 0x158002855e008002802401400900400140a))) else (if i < 1052 then (if i < 1050 then (if i < 1049 then 0x58ad000a2b30038ac801a0050068ac40d else 0x2802801800d003001401400c00680180d) else (if i < 1051 then 0x6802401e2b70048ad801200f0050ad40f else 0x8801c57200d006004400e00b15c003011)) else (if i < 1054 then (if i < 1053 then 0x700240160060058ae801200b003002c0e else 0x5002000c00e006002801000600700300e) else (if i < 1055 then 0x3002800e00b006001801400700580300c else 0x4004001e012009002002000f0090aec12)))))
def tailGroup33 (i : ℕ) : ℕ := (if i < 1072 then (if i < 1064 then (if i < 1060 then (if i < 1058 then (if i < 1057 then 0x15f003002201015e8040578011008003c11 else 0x6003c0162bf005003001e00b00600280f) else (if i < 1059 then 0x5002c018008004002858000c00400200c else 0x9002801a008160804801400d004003812)) else (if i < 1062 then (if i < 1061 then 0x70b0c02c2c2007003802c01600b003816 else 0xa803001c00d162005401800e006804415) else (if i < 1063 then 0x8804402601400c0044022013162806018 else 0x9803c02e01100a804c01e017008805417))) else (if i < 1068 then (if i < 1066 then (if i < 1065 then 0x9004c02600e0080048026013007004013 else 0x9004002601000b80480202c6008005c17) else (if i < 1067 then 0x9004002401400b004802001200a005816 else 0x5003c01800a007002801e00c00500380f)) else (if i < 1070 then (if i < 1069 then 0x5003801a00e008802801c00d007004411 else 0x163802c01400c004002001600a00600200c) else (if i < 1071 then 0x6803802200a007003401c011005003811 else 0x6002801c00d007003001400e00680380e)))) else (if i < 1080 then (if i < 1076 then (if i < 1074 then (if i < 1073 then 0x5004c01a2c900a002802600d00a0b2014 else 0x5804001a00b007802c02000d005803c10) else (if i < 1075 then 0x5804002000b006802c020010005803410 else 0x480300100081650024018008004002c0c)) else (if i < 1078 then (if i < 1077 then 0x80b3401600d0058b3002400b0068b2c12 else 0x16880405a000c167803802000b167003c10) else (if i < 1079 then 0x9002c5a80101698048016010169004012 else 0x5002001600e005002801000b00700280e))) else (if i < 1084 then (if i < 1082 then (if i < 1081 then 0x5802401e00e008002c01200f007004010 else 0x7002801a00800600380142d60040b540e) else (if i < 1083 then 0x16b803402000a006003c01a010005003010 else 0x7802802200d009803c014011006804c13)) else (if i < 1086 then (if i < 1085 then 0x8803c5b000c007004401e014006003814 else 0xa0b6801800e0078b6402800c007003c14) else (if i < 1087 then 0x7803001c00e009803c01800e007004c13 else 0xa0b7401c0110078b7002c00e0088b6c16)))))
def tailGroup34 (i : ℕ) : ℕ := (if i < 1104 then (if i < 1096 then (if i < 1092 then (if i < 1090 then (if i < 1089 then 0x8003801e014008004001c00f00a004014 else 0x700385be012007003801c01316f003813) else (if i < 1091 then 0x5002001400c006802801000a00600340d else 0x7802001c00e006003c01000e00700300f)) else (if i < 1094 then (if i < 1093 then 0x7002001400a0040b8001000a00500200e else 0x98060020012007004c030010009003818) else (if i < 1095 then 0x9003802c012009004801c2e1009004816 else 0x9004c01c2e2008004802600e00c004018))) else (if i < 1100 then (if i < 1098 then (if i < 1097 then 0x8004002200e0070040020011007003811 else 0x40018012006003802000c009003001c09) else (if i < 1099 then 0x172803c00c00e00680305c800617180340f else 0x30b98018010006801801800c008003410)) else (if i < 1102 then (if i < 1101 then 0x6802801a00c00500345ce00d00600280d else 0x3002001000c002801801000800600140c) else (if i < 1103 then 0x4003001a00900280205d200d17400140d else 0x58bb001a0080040bac0182ea00400200d)))) else (if i < 1112 then (if i < 1108 then (if i < 1106 then (if i < 1105 then 0x1770020018012004004401000c176802012 else 0x40bc401400c00480200102f00060bbc0c) else (if i < 1107 then 0x179802001600a179002c01000b00500240b else 0x80bd001a00b003804001e00d005801c10)) else (if i < 1110 then (if i < 1109 then 0x580280122f5004002c01400900680200d else 0x5803c016009003802c01e00b004801c0f) else (if i < 1111 then 0x4802c0120070058024016009003802c0b else 0x7804401e00a005003c02200f005002811))) else (if i < 1116 then (if i < 1114 then (if i < 1113 then 0x60040018010008803002000c008004411 else 0x5003c01201017b802801e00917b004812) else (if i < 1115 then 0x4802802001000500240142f8008002810 else 0x6802801400c005003401400a00600280d)) else (if i < 1118 then (if i < 1117 then 0x17c802802000e0050038014010007002810 else 0x5004002600a17d80285f4013005003c13) else (if i < 1119 then 0x4801c01e011006002400e2fc008803011 else 0x50030018007004802801800c00380240c)))))
def tailGroup35 (i : ℕ) : ℕ := (if i < 1136 then (if i < 1128 then (if i < 1124 then (if i < 1122 then (if i < 1121 then 0x6002401800c17e803001200c00600380e else 0x700380183000060bfc01c00c0060bf80e) else (if i < 1123 then 0x180803002000c0080044018010006004011 else 0x60c0c01c00a004803001830200500240e)) else (if i < 1126 then (if i < 1125 then 0x60020014010007003001000a0080c1010 else 0x6002860e00c006003060c00b18280300c) else (if i < 1127 then 0x78048022017006803c02401100b803417 else 0x8804401a011184004402200d008805415))) else (if i < 1132 then (if i < 1130 then (if i < 1129 then 0x8805c02400f0090044612012007804817 else 0xa004802000d0068050024010006803414) else (if i < 1131 then 0x5802401230a006802c012009008803411 else 0x8805c01e016186004461600f00b004817)) else (if i < 1134 then (if i < 1133 then 0x9004402e0120078048022017009003c17 else 0x8804c01e015008804402600f00a804415) else (if i < 1135 then 0x7804c01e00d008003c02600f006804013 else 0x6002401a00d008003001200d006804010)))) else (if i < 1144 then (if i < 1140 then (if i < 1138 then (if i < 1137 then 0x48c3401600a003802400e00b005001c0b else 0x5803002200d006802c018011006803411) else (if i < 1139 then 0x6804c024013006003461e012187003013 else 0x6002801400f009003001400a0078c4012)) else (if i < 1142 then (if i < 1141 then 0x7802801400f006003c01400a00780300f else 0x4801c01600a003802400e00b188801c0b) else (if i < 1143 then 0x7803c01a007007003c01e00d00380380f else 0x7804c026013007803c026013009803c13))) else (if i < 1148 then (if i < 1146 then (if i < 1145 then 0x50c50018313005002801e00c0088c4811 else 0x8803c01400f18b804462c00a18a803c11) else (if i < 1147 then 0x50c6c01600f0070c6801e3190078c600f else 0x5003401000f007002801a00800780380f)) else (if i < 1150 then (if i < 1149 then 0x6801c01200d18e803400e00918e00300d else 0x680240200070078034012010003803c10) else (if i < 1151 then 0x7003402200b006803801a011005803411 else 0x48024016007006002401200b00380300c)))))
def tailGroup36 (i : ℕ) : ℕ := (if i < 1168 then (if i < 1160 then (if i < 1156 then (if i < 1154 then (if i < 1153 then 0x78c7801200c005803c01c009006002c0f else 0x80038018013009004001c00c009804813) else (if i < 1155 then 0x191004064200e0068c8002001518f803415 else 0x78c9401a324007003c02600d191803813)) else (if i < 1158 then (if i < 1157 then 0x68ca001a00d193803464c00d006804812 else 0x70038026010004803801c013008002413) else (if i < 1159 then 0x60034026012005803001a013009002c13 else 0x5802c656008195002c01600b0040ca40d))) else (if i < 1164 then (if i < 1162 then (if i < 1161 then 0x5803c01e013005802c01e00f196002c13 else 0x58cc466000d005802c01e32f1970cb40f) else (if i < 1163 then 0x5802c01a00b199802c66400d00580280d else 0x78cd001600b007803c02000b005803c10)) else (if i < 1166 then (if i < 1165 then 0x6002c012009004803001600900480240c else 0x19a8034012009007803401a009004803c0f) else (if i < 1167 then 0x4802467200e009002401233819b8cd812 else 0x7804001e0090048ce802000f004802410)))) else (if i < 1176 then (if i < 1172 then (if i < 1170 then (if i < 1169 then 0x4004000c00c19e002002000619d803810 else 0x48018016008005802400c00b004002c0b) else (if i < 1171 then 0x8002c01e00b008004001600f005804010 else 0xa803c02000d0080cf401e010006804015)) else (if i < 1174 then (if i < 1173 then 0xa003402a00f008005001a33f0078cf815 else 0x7805001e00f009803c68200f0078d0014) else (if i < 1175 then 0x5802c01c009006802c01600e00480340e else 0x8003c01a009007804001e00d004803c10))) else (if i < 1180 then (if i < 1178 then (if i < 1177 then 0x4802c68400b003802401600f005801c0f else 0x4803c01600c005802401e00b006002c0f) else (if i < 1179 then 0x5802401e00e1a2002c01200f1a180340f else 0x6002402200a0078030012011005003c11)) else (if i < 1182 then (if i < 1181 then 0x5803802001200a002c01c010009005014 else 0x1a2804401a00e005804002200d007002c11) else (if i < 1183 then 0x6803c02000f00a003401e010007805014 else 0x78054022010008803c02a011008004415)))))
def tailGroup37 (i : ℕ) : ℕ := (if i < 1200 then (if i < 1192 then (if i < 1188 then (if i < 1186 then (if i < 1185 then 0x90d1801e010006804802a00f008003415 else 0xa005402600f008805002a013007804415) else (if i < 1187 then 0x3802400c009006801c01200600480340d else 0x4803800c00c1a4002401c0061a380280e)) else (if i < 1190 then (if i < 1189 then 0x58d2401800a003002c01c00c00500180e else 0x600300100100050030018008008002810) else (if i < 1191 then 0x3801c01200a004001c00e00900500200a else 0x1a5004400e00d0070034022007006803811))) else (if i < 1196 then (if i < 1194 then (if i < 1193 then 0x1a6801c00e0101a6003400e0071a5803c10 else 0x3803801634e006801c01c00b00580340e) else (if i < 1195 then 0x680240123510048d4001234f00680240d else 0x1aa003401200b1a9802401a0091a900280d)) else (if i < 1198 then (if i < 1197 then 0x1ab00340120091aa804801a009004804c13 else 0x580240100090058d60012357004802c0b) else (if i < 1199 then 0x7803002200e004003c018011007002011 else 0x7803800e00b006803c01c00700580340f)))) else (if i < 1208 then (if i < 1204 then (if i < 1202 then (if i < 1201 then 0x38028012009003801c014009004801c0a else 0x58030016009007802c01800b004803c0f) else (if i < 1203 then 0x1ac802c01200c006802401600900600340d else 0x7004801e00f005803802400f007802c12)) else (if i < 1206 then (if i < 1205 then 0x1ae00386b600b1ad004c01c011005803013 else 0x78d7c0200110058d7801835d008802c11) else (if i < 1207 then 0x980446c400c1b0804c6c0011006004413 else 0x7803c01600e009003c01e00b007004812))) else (if i < 1212 then (if i < 1210 then (if i < 1209 then 0xa004001600e00a805002000b0070d8c15 else 0x88030018011007004401800c008803811) else (if i < 1211 then 0x60038020011005003001c010008802811 else 0x5002401800d004802801236400680240d)) else (if i < 1214 then (if i < 1213 then 0x7803c026017009803c01e0131b2804c17 else 0xa004401e019009805002200f00c804c19) else (if i < 1215 then 0x8004401600a009804002200b005004c13 else 0x5804401400e005802c02200a007002c11)))))
def tailGroup38 (i : ℕ) : ℕ := (if i < 1232 then (if i < 1224 then (if i < 1220 then (if i < 1218 then (if i < 1217 then 0x580286ce0101b3002c014011008004411 else 0x5004401600b007802802200b005803c11) else (if i < 1219 then 0x780346d40081b4803c6d000d00400340f else 0x6802001a36c0050dac01000d00780280f)) else (if i < 1222 then (if i < 1221 then 0x9004402200d0068db4022011006803412 else 0x6803001a00b1b800346de00d1b700340d) else (if i < 1223 then 0x580346e200c002802c01a00f00600140f else 0x5803401c00b005802c01a00e005802c0e))) else (if i < 1228 then (if i < 1226 then (if i < 1225 then 0x58028020373005802c014372008802c11 else 0x40048014010006802002400a1ba003412) else (if i < 1227 then 0x4003401400d004002001a00a00680200d else 0x4804401a00b007802402200d0058dd411)) else (if i < 1230 then (if i < 1229 then 0x680346ec00a004003401a00f00500200f else 0x5004001000c00600286ee008006003010) else (if i < 1231 then 0x800386f0011008804001c016008804416 else 0x7004002a37a008803802001500b0de416)))) else (if i < 1240 then (if i < 1236 then (if i < 1234 then (if i < 1233 then 0xa804002001000a00540200100080dec15 else 0xb00440220100070058022011008003816) else (if i < 1235 then 0x7004002837c008003802001400a804015 else 0x7804c01801100a803c02600c008805415)) else (if i < 1238 then (if i < 1237 then 0x70038018012007803801c00c009003c12 else 0x7802c01800d0038df401600c006801c0f) else (if i < 1239 then 0x6802401600d008803401200b006804411 else 0x6803c020008004803401e010004002410))) else (if i < 1244 then (if i < 1242 then (if i < 1241 then 0x6004001e010006003002000f008003010 else 0x6003000c00b00400306fe0061bf00200c) else (if i < 1243 then 0x3802801c00c006801c01400e00600340e else 0x78030020008007003c018010004003810)) else (if i < 1246 then (if i < 1245 then 0x6802801800c008003401400c006004010 else 0x4001801000b005002000c00800580280b) else (if i < 1247 then 0x6004870201100600300240101c0003012 else 0xa0e1001a00f0060e0c024382007803014)))))
def tailGroup39 (i : ℕ) : ℕ := (if i < 1264 then (if i < 1256 then (if i < 1252 then (if i < 1250 then (if i < 1249 then 0x60038024386006803001c385009003412 else 0x7804801a011005803c02400d008802c12) else (if i < 1251 then 0x50038016387005002801c00b00680280e else 0x9003401e00d004004801a00f006802012)) else (if i < 1254 then (if i < 1253 then 0x9006802a01000a004803401500800501a else 0x800500280101c40040028014008006018) else (if i < 1255 then 0x5003001600c008002801800b006004010 else 0x6002c018012007803001600c009003c12))) else (if i < 1260 then (if i < 1258 then (if i < 1257 then 0x6004871400b0088030712012005804412 else 0x60e2c00c00e006803001e00600700340f) else (if i < 1259 then 0x9002c02200c00a0048016011006005014 else 0x4804071a00e005802471800e007002c10)) else (if i < 1262 then (if i < 1261 then 0x90038026012007004801c38e009003813 else 0x8003872200e004804072000e1c7802410) else (if i < 1263 then 0x9802401c012007004c01200e009003813 else 0x4803872800d1c9802401c00e1c900300e)))) else (if i < 1272 then (if i < 1268 then (if i < 1266 then (if i < 1265 then 0x7003801200b004803801c00900580240e else 0x4802c01c009008802401600e0048e5411) else (if i < 1267 then 0x8003401400a006004001a00a005003010 else 0x6004001c00a0060030020396005003010)) else (if i < 1270 then (if i < 1269 then 0x6804802000a0058034024010005002c12 else 0x6002801800f007003001400c00780380f) else (if i < 1271 then 0x48038020010005002401c010008002810 else 0x8004001c01100a804002000e008805415))) else (if i < 1276 then (if i < 1274 then (if i < 1273 then 0xa00440260100070050022013008003814 else 0x8004802400c0088040024012006004412) else (if i < 1275 then 0x5003873400a1cc802873000e1cb80280e else 0x50028738009006002801400c1cd80300c)) else (if i < 1278 then (if i < 1277 then 0x5002801600e0060e7c01439e0070e740e else 0x7002874200e00500380143a0007002812) else (if i < 1279 then 0x4001c00a00a005002000e00500500280a else 0x2801c01600f006801400e3a30078e880f)))))
def tailGroup40 (i : ℕ) : ℕ := (if i < 1296 then (if i < 1288 then (if i < 1284 then (if i < 1282 then (if i < 1281 then 0x4002c01000a004802001600800500240b else 0x78e9001000c007003c01800800600380f) else (if i < 1283 then 0x1d2802001e008007003801000f00400380f else 0x7002001a0080088ea00103a70040e9811)) else (if i < 1286 then (if i < 1285 then 0x58038018011006002c01c00c1d4803011 else 0x6003c01800e006003001e00c00700300f) else (if i < 1287 then 0x9003001400e1d5004801800a007004012 else 0x7002401200e0058038012009007002c0e))) else (if i < 1292 then (if i < 1290 then (if i < 1289 then 0x6003801800d004003001c00c00680200e else 0x4003801c00c009002001c00e006004812) else (if i < 1291 then 0x8804802200f0068044024011007803412 else 0x8802c01a00f006804401600d1d5803411)) else (if i < 1294 then (if i < 1293 then 0x8802c01a00e005804401600d007002c11 else 0x58044018013005802c02200c009802c13) else (if i < 1295 then 0x6803401e00a008003401a00f005004010 else 0x8002801a00d006804001400d006803410)))) else (if i < 1304 then (if i < 1300 then (if i < 1298 then (if i < 1297 then 0x6003401a00f008003001a00d007804010 else 0x5003c01e00a006002801e00f00500300f) else (if i < 1299 then 0x9802c02200d005004c0163ac006802813 else 0x9805802a01b008804c02c01500d80441b)) else (if i < 1302 then (if i < 1301 then 0x8805475a015008804402a01900a804419 else 0x1d8004875e013006804075c014009803414) else (if i < 1303 then 0x1d900507620110090034028010008804814 else 0x6803001200d007003401800900680380e))) else (if i < 1308 then (if i < 1306 then (if i < 1305 then 0x8004876600e008004002400e007004012 else 0x98ed80243b50060ed001e012008803013) else (if i < 1307 then 0x1dd803477400c1dc8ee076e00c006004412 else 0x88f000203bf0078ef80183bd0080ef011)) else (if i < 1310 then (if i < 1309 then 0x6003801e00c007003001c00f00600380f else 0x1e18f0801a013007805002200d1e0803c14) else (if i < 1311 then 0x780340220111e2803c01a0111e2003411 else 0x68f280123c90070f200183c70068f180e)))))
def tailGroup41 (i : ℕ) : ℕ := (if i < 1328 then (if i < 1320 then (if i < 1316 then (if i < 1314 then (if i < 1313 then 0x780340203ce1e68f3001a0101e5804416 else 0x7803001800f1e98f487a200c1e80f3c11) else (if i < 1315 then 0xa803c7a800c008805401e013006004415 else 0x7805002600e007003c7aa013007003814)) else (if i < 1318 then (if i < 1317 then 0x70f580200110070038022010008803811 else 0x1ee8f707b63da0060f647b03d7007003013) else (if i < 1319 then 0x80f7801e00c007804002600f006003c13 else 0x70f900183e30080f887c200c1f00f7c11))) else (if i < 1324 then (if i < 1322 then (if i < 1321 then 0x1f60fac7d40100078fa47d03e71f30f9415 else 0x7803c02400e007003c01e3ed007003812) else (if i < 1323 then 0x1f980387e43f11f800387de00b1f7003410 else 0x6802402000b0080fd0012010005804010)) else (if i < 1326 then (if i < 1325 then 0x580307ea008008002c01800e004004010 else 0x700347ec00d009003801a013006804813) else (if i < 1327 then 0x60ff47f83fb1fd0fe47f03f7008803c12 else 0x9005002a00e0080ff8028015007004015)))) else (if i < 1336 then (if i < 1332 then (if i < 1330 then (if i < 1329 then 0x202901080600a201100401a00e2000ffc0e else 0x6804080e00d2030034020010006804812) else (if i < 1331 then 0x207103481840b006902801a409007102013 else 0x9803801a01200a104001c00d009103c14)) else (if i < 1334 then (if i < 1333 then 0x6803482c41520a104c01a412006904410 else 0x8003c020013007804001e01020b803c13) else (if i < 1335 then 0x88040020014006004402001000a003014 else 0x9106c01a41a0081064024418009804013))) else (if i < 1340 then (if i < 1338 then (if i < 1337 then 0x7002c01a00f006907801641d00790700f else 0x212003c846422210803884001420f803814) else (if i < 1339 then 0x7804c84c00e212803c026014007005415 else 0x710b485842b215003801a429214109c11)) else (if i < 1342 then (if i < 1341 then 0x690c002042f006003402242e007003011 else 0x21a803c86800c219803486400d21880280f) else (if i < 1343 then 0x8804801800e007804402400c007003c12 else 0x610dc02200e0070030022436007003811)))))
def tailGroup42 (i : ℕ) : ℕ := (if i < 1360 then (if i < 1352 then (if i < 1348 then (if i < 1346 then (if i < 1345 then 0x6004087400e21c803002000f21c003810 else 0x910f401c43c00690ec01e00e008803412) else (if i < 1347 then 0x21f803c01a010007804801e00d21f003c12 else 0x8110402c00c007804002a440006003c16)) else (if i < 1350 then (if i < 1349 then 0x8803c02e014009004401e01700a004817 else 0x7910c03001100a003c02e442008805018) else (if i < 1351 then 0x8803802a010008804401c015008004415 else 0xa803c020015009005401e01000a804815))) else (if i < 1356 then (if i < 1354 then (if i < 1353 then 0x6804c018010007003402600c008003813 else 0x9005001c01300a804802800e009805415) else (if i < 1355 then 0x7004088c0182228038020016222006018 else 0xb0040026015008805802001300a804416)) else (if i < 1358 then (if i < 1357 then 0x8004801a01000a004088e00d008005014 else 0x6802c01e010006803401600f008003410) else (if i < 1359 then 0x58054020012009002c02a010009004815 else 0x226112c01844a0080050024449224004014)))) else (if i < 1368 then (if i < 1364 then (if i < 1362 then (if i < 1361 then 0x227804001c013008003089c00e226804013 else 0x8114802400e00a1144024450007005014) else (if i < 1363 then 0x22a80488a80122298038024010009003812 else 0x7805001c01000a003c8ae00e22b005014)) else (if i < 1366 then (if i < 1365 then 0x711748b845b00900388b445922c004816 else 0x6917c01800f008917802400c007804412) else (if i < 1367 then 0x4803002000c0070024018010006118010 else 0x7004002000a0060038020010005003010))) else (if i < 1372 then (if i < 1370 then (if i < 1369 then 0x8005802046200c004002c01000b118418 else 0x8005c8c600e00b004002e018007005818) else (if i < 1371 then 0x8003802a01100b004001c015008805816 else 0x7005c02446400c003802e01200a006018)) else (if i < 1374 then (if i < 1373 then 0x6003c02400d005803001e012006802c12 else 0x23400248ce00b23300348ca010005804010) else (if i < 1375 then 0x611a801c00a006003001a00e00511a40e else 0x700488dc00e23680388d800b235803012)))))
def tailGroup43 (i : ℕ) : ℕ := (if i < 1392 then (if i < 1384 then (if i < 1380 then (if i < 1378 then (if i < 1377 then 0x5803001c008237802c01800e004004010 else 0x5002001e472006802801047100691c00f) else (if i < 1379 then 0xa005001c014007805002800e239803c14 else 0x800488e800e0080040024014007004014)) else (if i < 1382 then (if i < 1381 then 0x880308f247823b91d8018475008003413 else 0x23d80408f400c0070030020011006003811) else (if i < 1383 then 0x8920490047f00511f801c47d23e002811 else 0x80064024018008004003201200c004019))) else (if i < 1388 then (if i < 1386 then (if i < 1385 then 0x8004803001300b8040024018009805c18 else 0x9006002001600c804803001000b006419) else (if i < 1387 then 0x9005c01a01400a004802e00d00a005017 else 0xa805001e010009005402800f008004815)) else (if i < 1390 then (if i < 1389 then 0x7803c02c015242003c01e48300a920817 else 0x7804402401300b003c022012009921416) else (if i < 1391 then 0x7803c90c013006003c01e011009803013 else 0x7804002401500a003c02001200a805015)))) else (if i < 1400 then (if i < 1396 then (if i < 1394 then (if i < 1393 then 0xb005402e00f00b922402a488007921c17 else 0x9004c02c017008804891401600b804417) else (if i < 1395 then 0x8804c01e01700a004402600f00b805017 else 0x247004c91a00f246004c916011007802c13)) else (if i < 1398 then (if i < 1397 then 0x5803001c00b008802c01800e005804411 else 0x248804892000f006802c91e00f007803412) else (if i < 1399 then 0x7003002000b0060038018492005803010 else 0x24b003492a01424a003c01a011249804414))) else (if i < 1404 then (if i < 1402 then (if i < 1401 then 0x5803802201000a802c01c011008005415 else 0x79260022011009925c01a011008804c13) else (if i < 1403 then 0x24d8038934011005803001c01124c802c11 else 0x9803801e49d009804c01c49c009804c13)) else (if i < 1406 then (if i < 1405 then 0x9803402a4a0008927c01a49e009804415 else 0x6804c02601300700340264a1009803813) else (if i < 1407 then 0x9804c01e01000a804c02600f008128815 else 0x253803c94c011252929094600d008803c13)))))
def tailGroup44 (i : ℕ) : ℕ := (if i < 1424 then (if i < 1416 then (if i < 1412 then (if i < 1410 then (if i < 1409 then 0x7803402000f005803c01a010007802c10 else 0x912ac02000b00612a80204a900592a012) else (if i < 1411 then 0x5803401c00f005802c01a00e007802c0f else 0x6804401e00b007803402200f005803c11)) else (if i < 1414 then (if i < 1413 then 0x812b401600f00692b001600b007803410 else 0x7003c02200f008803801e011007804411) else (if i < 1415 then 0x8804801e011007804402400f008803c12 else 0x8005001a4ae007804002800d00a803c15))) else (if i < 1420 then (if i < 1418 then (if i < 1417 then 0x60044026016009803002201300b004c16 else 0x258805c01a015009805096000d257804c17) else (if i < 1419 then 0x259803496400d009004001a00e006804812 else 0x68034014011007803401a00a00892d011)) else (if i < 1422 then (if i < 1421 then 0x792dc01e01300992d80224b5009804c13 else 0x8003c02a01425c804001e01525c004415) else (if i < 1423 then 0x7805402601425e003c97601325d005415 else 0x70034024013008003801a012009804013)))) else (if i < 1432 then (if i < 1428 then (if i < 1426 then (if i < 1425 then 0x7804802201600b803c02401100b005c17 else 0x8806402e018007804497a01700c003c19) else (if i < 1427 then 0x5003001c011004802801800e008802411 else 0x25f802c01a00925f003801600d00480340e)) else (if i < 1430 then (if i < 1429 then 0x480300164c1007002401800b008130010 else 0x262804498800a0060038986010261003011) else (if i < 1431 then 0x7932401a4c8007003c0184c7009931813 else 0x6003c02200d004803001e4ca006802411))) else (if i < 1436 then (if i < 1434 then (if i < 1433 then 0x880480220130078044024011009803c13 else 0x2668030998009265803c01800a004803c0f) else (if i < 1435 then 0x7933c02a4ce008803c024015006804415 else 0x8805001a00f008804402800d007804414)) else (if i < 1438 then (if i < 1437 then 0x269003c9a201300a804c01e011268005415 else 0xa8034018013009135001a00c009934c15) else (if i < 1439 then 0x26b803002201126b003401801126a804411 else 0xb805c02201126c805c9b0011008806419)))))
def tailGroup45 (i : ℕ) : ℕ := (if i < 1456 then (if i < 1448 then (if i < 1444 then (if i < 1442 then (if i < 1441 then 0xc004801e01300c806002400f009806419 else 0x693740224dc00700340224db26d003813) else (if i < 1443 then 0x270803c9c000f00580349be01226f002c12 else 0x78030014009007803c01800a00493880f)) else (if i < 1446 then (if i < 1445 then 0x9139001c00d00580480284e3006802c14 else 0x273004801e00b00680349ca00f005803412) else (if i < 1447 then 0x9004401600f27400489ce00b007803c12 else 0x7804401801200b003c02200c009005816))) else (if i < 1452 then (if i < 1450 then (if i < 1449 then 0xa004402800c00a0050022014006005014 else 0x7004801c00b274803802400e005804012) else (if i < 1451 then 0x7005001e013008803802800f009804414 else 0x277003802801627693b001c01427593a816)) else (if i < 1454 then (if i < 1453 then 0x880589e001000a804402c01200813bc16 else 0x6804801600f005003402400b007802812) else (if i < 1455 then 0x693c801400c007803402200a00613c411 else 0x5003801a012005002801c00d279802812)))) else (if i < 1464 then (if i < 1460 then (if i < 1458 then (if i < 1457 then 0x993d80204f500913d001c010006004813 else 0x813e402000d00513e00164f7006802810) else (if i < 1459 then 0x80058024013007004002c012009803816 else 0x27e004802c01027d80509f4016008005016)) else (if i < 1462 then (if i < 1461 then 0x7004802400d27f93f80244fd006804812 else 0xc0048034501009006002450000c00481a) else (if i < 1463 then 0xc804003401300a006402001a00980501a else 0x9141001c503005940802400e009002c12))) else (if i < 1468 then (if i < 1466 then (if i < 1465 then 0x8004001c00b006004002000e005803010 else 0x6802801600b282803401400b005804010) else (if i < 1467 then 0x9802c01c010007004c01600e008003813 else 0x7004801e01200a003802400f009141814)) else (if i < 1470 then (if i < 1469 then 0x28594280180102848038a1000c283804013 else 0x8002c02000d0050040016010006802810) else (if i < 1471 then 0x7004001c50d006143002000e009803013 else 0x2880050a1e01000a0048028010287005014)))))
def tailGroup46 (i : ℕ) : ℕ := (if i < 1488 then (if i < 1480 then (if i < 1476 then (if i < 1474 then (if i < 1473 then 0x289003c02600e0070044a22013007003813 else 0x8003802c51500a804001c51400b144c16) else (if i < 1475 then 0x50038018010006802801c00c008003410 else 0x61464020518007145c028010007145814)) else (if i < 1478 then (if i < 1477 then 0x28d8038a3400c005003c01c00e00600280f else 0x7947c01451e005947402200a009147012) else (if i < 1479 then 0x8002801e00d00a004001400f006805014 else 0x90038026521006148001c013007803013))) else (if i < 1484 then (if i < 1482 then (if i < 1481 then 0x9802ca46012008004c016010291004013 else 0x9003401c00b008149401a00e005949012) else (if i < 1483 then 0x70030016013008003801800b009804013 else 0x5803801600f008802c01c00b007804411)) else (if i < 1486 then (if i < 1485 then 0x6804c02201500b003402601100a949816 else 0x294804402a015294004ca4e01500a804415) else (if i < 1487 then 0x8805001e52a007804402800f008003c14 else 0x78040a5800c006803ca56012006003412)))) else (if i < 1496 then (if i < 1492 then (if i < 1490 then (if i < 1489 then 0xa003c02200c2970050a5a011006004c14 else 0x994c003252f009804c03201900d804c1b) else (if i < 1491 then 0xd004402a01100a006802201500880501a else 0xb94d002053300a14c802401000714c417)) else (if i < 1494 then (if i < 1493 then 0x29e94f0a7653a29c94e0a6e00e29b14d416 else 0x80038a8001629f804001c01329f005016) else (if i < 1495 then 0x71518a8a54400a00380205432a1150415 else 0x9004401e548008004802200f008951c12))) else (if i < 1500 then (if i < 1498 then (if i < 1497 then 0x2a8003ca9e0122a71534a9854b2a5152415 else 0x7804c02a0112a9003caa2015008805015) else (if i < 1499 then 0x2ad8054ab45592ac155caac5552aa154c15 else 0x9004c02455f008157802655d00b157016)) else (if i < 1502 then (if i < 1501 then 0x2b1005cac20160078054ac001900b003c19 else 0x78064ac601600a803c03201500b005419) else (if i < 1503 then 0x9004401e011008004802200f008804012 else 0xb0054ac801300b005802a013009805816)))))
def tailGroup47 (i : ℕ) : ℕ := (if i < 1520 then (if i < 1512 then (if i < 1508 then (if i < 1506 then (if i < 1505 then 0xc15a002e567008159802856500b004018 else 0x2b68044ad80102b595a8ad2013008005015) else (if i < 1507 then 0xb15c802857100a15c002056f00915b816 else 0x8004802601100900400240132b9804813)) else (if i < 1510 then (if i < 1509 then 0x2bb95d802457500a006002c0122ba005018 else 0xa80480280152bc005402401400a804815) else (if i < 1511 then 0x915f401e57c00815ec02257a00895e412 else 0xa004802a01800a15f802401500c005018))) else (if i < 1516 then (if i < 1514 then (if i < 1513 then 0x980440200132c1004cb020102c015fc14 else 0x2c28050b0801000b160c028018008005819) else (if i < 1515 then 0x9805c02c01200a804cb0c016009005417 else 0x98054028015009004c02a01400a804815)) else (if i < 1518 then (if i < 1517 then 0x2c69630b1658a0089624b10587009804417 else 0x99638026011008804c02e013008804417) else (if i < 1519 then 0xa164c02259200996440280112c8163c14 else 0xa80440240130081650022012009804015)))) else (if i < 1528 then (if i < 1524 then (if i < 1522 then (if i < 1521 then 0x2cc966002201300a165c02e596009965417 else 0x9804402a014008804c02259a00a004415) else (if i < 1523 then 0x9004cb4059f2cf0048b3a59c2cd804413 else 0x9803c02a01100a968401e015008805415)) else (if i < 1526 then (if i < 1525 then 0x88048b4600e00b0044b44015007005816 else 0x8003802a014009004001c01500a004815) else (if i < 1527 then 0x90044b4801400a804802201600a005416 else 0x896acb545a92d4169cb4c5a500a804c17))) else (if i < 1532 then (if i < 1530 then (if i < 1529 then 0xb96b403201300a96b0032019009805419 else 0x816ccb6400f2d896c00220132d796b813) else (if i < 1531 then 0x900500280112da0048028014008805415 else 0xa96e8b7201100796e0b6e5b600896d415)) else (if i < 1534 then (if i < 1533 then 0xc804c01e01700c96f002600f00b96ec19 else 0x78044b845c12e016fc0225be00916f414) else (if i < 1535 then 0x9005002c01300880480285c3009804416 else 0x90054028016009004802a0142e2004816)))))
def tailGroup48 (i : ℕ) : ℕ := (if i < 1548 then (if i < 1542 then (if i < 1539 then (if i < 1537 then 0xa0050024018008005002801200c004018 else (if i < 1538 then 0xa17200245c700a171802c5c500c005018 else 0x90040022014009172c0205ca00a172414)) else (if i < 1540 then 0x2e80048b9e5ce2e680480240162e6004016 else (if i < 1541 then 0xa0060ba40102e8805003001a00800681a else 0x91768bb25d82eb8048bac5d52ea174c14))) else (if i < 1545 then (if i < 1543 then 0x917740285dc008004802c5db009804016 else (if i < 1544 then 0x89788bc20102f00044bbe0122ef003c14 else 0x8179002a01200980400265e3009004c15)) else (if i < 1546 then 0x88054bce0122f3004402a0132f2804c15 else (if i < 1547 then 0xb97a80265e900897a002801300a804417 else 0x2f6004c02201400a00500260112f5805014)))) else (if i < 1554 then (if i < 1551 then (if i < 1549 then 0xa97b803601100880540365ed00880441b else (if i < 1550 then 0x2fb97d8bea5f42f997c8be25f02f7804817 else 0xc97ec0285fa00c97e402c01400917e019)) else (if i < 1552 then 0x302180cc0460130017fcbfc0122fe97f018 else (if i < 1553 then 0xa0048c0e01a3030050024016302805c1a else 0x91838c1a60c00c8048c1660a304982019))) else (if i < 1557 then (if i < 1555 then 0xb984402661000c005c02c01300b983c18 else (if i < 1556 then 0x30c804cc3001730b9858c2a614309984819 else 0x9805803401630e004cc3601a30d00601a)) else (if i < 1558 then 0x312006802c6233111884c4061f30f18741a else (if i < 1559 then 0xb005c02e62800a989c02e62600d98941b else 0x31918c4c6062f31718b4c5862b31518a41b)))))
def tailRows (i : ℕ) : ℕ := (if i < 768 then (if i < 384 then (if i < 192 then (if i < 96 then (if i < 32 then tailGroup0 i else (if i < 64 then tailGroup1 i else tailGroup2 i)) else (if i < 128 then tailGroup3 i else (if i < 160 then tailGroup4 i else tailGroup5 i))) else (if i < 288 then (if i < 224 then tailGroup6 i else (if i < 256 then tailGroup7 i else tailGroup8 i)) else (if i < 320 then tailGroup9 i else (if i < 352 then tailGroup10 i else tailGroup11 i)))) else (if i < 576 then (if i < 480 then (if i < 416 then tailGroup12 i else (if i < 448 then tailGroup13 i else tailGroup14 i)) else (if i < 512 then tailGroup15 i else (if i < 544 then tailGroup16 i else tailGroup17 i))) else (if i < 672 then (if i < 608 then tailGroup18 i else (if i < 640 then tailGroup19 i else tailGroup20 i)) else (if i < 704 then tailGroup21 i else (if i < 736 then tailGroup22 i else tailGroup23 i))))) else (if i < 1152 then (if i < 960 then (if i < 864 then (if i < 800 then tailGroup24 i else (if i < 832 then tailGroup25 i else tailGroup26 i)) else (if i < 896 then tailGroup27 i else (if i < 928 then tailGroup28 i else tailGroup29 i))) else (if i < 1056 then (if i < 992 then tailGroup30 i else (if i < 1024 then tailGroup31 i else tailGroup32 i)) else (if i < 1088 then tailGroup33 i else (if i < 1120 then tailGroup34 i else tailGroup35 i)))) else (if i < 1344 then (if i < 1248 then (if i < 1184 then tailGroup36 i else (if i < 1216 then tailGroup37 i else tailGroup38 i)) else (if i < 1280 then tailGroup39 i else (if i < 1312 then tailGroup40 i else tailGroup41 i))) else (if i < 1440 then (if i < 1376 then tailGroup42 i else (if i < 1408 then tailGroup43 i else tailGroup44 i)) else (if i < 1504 then (if i < 1472 then tailGroup45 i else tailGroup46 i) else (if i < 1536 then tailGroup47 i else tailGroup48 i))))))
def tail : Table := ⟨1587, 28, tailRows⟩
end SinglePass

namespace SinglePass
theorem expand_valid (t : Table) (front : Bool) (k node : Nat) (rev : List Nat)
    (internal : t.offset ≤ node)
    (mx : (List.range 10).all (fun d => decide (ceiling t (child t node d) ≤ ceiling t node)) = true)
    (subs : ∀ d ∈ List.range 10, validateAt t front k (child t node d) (d::rev) = true) :
    validateAt t front (k+1) node rev = true := by
  rw [validateAt, if_neg (by omega)]
  apply List.all_eq_true.mpr
  intro d hd
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp mx _ hd, subs _ hd⟩


def digitChunk (t : Table) (front : Bool) (k d start : ℕ) :=
  (List.range' start 5).all fun e => validateAt t front k (child t (child t t.root d) e) [e,d]

theorem fromChunks (t : Table) (front : Bool) (k d : ℕ)
    (internal : t.offset ≤ child t t.root d)
    (mx : (List.range 10).all (fun e => decide (ceiling t (child t (child t t.root d) e) ≤ ceiling t (child t t.root d))) = true)
    (lo : digitChunk t front k d 0 = true) (hi : digitChunk t front k d 5 = true) :
    validateAt t front (k+1) (child t t.root d) [d] = true := by
  apply expand_valid _ _ _ _ _ internal mx
  intro e he
  have eb := List.mem_range.mp he
  by_cases sm : e < 5
  · exact List.all_eq_true.mp lo e (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  · exact List.all_eq_true.mp hi e (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC1_0 : (digitChunk head true 4 1 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC1_5 : PLift (digitChunk head true 4 1 5 = true) := ⟨by decide +kernel⟩
theorem headDigit1 : validateAt head true 5 (child head head.root 1) [1] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC1_0 headC1_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC2_0 : (digitChunk head true 4 2 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC2_5 : PLift (digitChunk head true 4 2 5 = true) := ⟨by decide +kernel⟩
theorem headDigit2 : validateAt head true 5 (child head head.root 2) [2] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC2_0 headC2_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC3_0 : (digitChunk head true 4 3 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC3_5 : PLift (digitChunk head true 4 3 5 = true) := ⟨by decide +kernel⟩
theorem headDigit3 : validateAt head true 5 (child head head.root 3) [3] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC3_0 headC3_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC4_0 : (digitChunk head true 4 4 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC4_5 : PLift (digitChunk head true 4 4 5 = true) := ⟨by decide +kernel⟩
theorem headDigit4 : validateAt head true 5 (child head head.root 4) [4] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC4_0 headC4_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC5_0 : (digitChunk head true 4 5 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC5_5 : PLift (digitChunk head true 4 5 5 = true) := ⟨by decide +kernel⟩
theorem headDigit5 : validateAt head true 5 (child head head.root 5) [5] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC5_0 headC5_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC6_0 : (digitChunk head true 4 6 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC6_5 : PLift (digitChunk head true 4 6 5 = true) := ⟨by decide +kernel⟩
theorem headDigit6 : validateAt head true 5 (child head head.root 6) [6] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC6_0 headC6_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC7_0 : (digitChunk head true 4 7 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC7_5 : PLift (digitChunk head true 4 7 5 = true) := ⟨by decide +kernel⟩
theorem headDigit7 : validateAt head true 5 (child head head.root 7) [7] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC7_0 headC7_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC8_0 : (digitChunk head true 4 8 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC8_5 : PLift (digitChunk head true 4 8 5 = true) := ⟨by decide +kernel⟩
theorem headDigit8 : validateAt head true 5 (child head head.root 8) [8] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC8_0 headC8_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC9_0 : (digitChunk head true 4 9 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC9_5 : PLift (digitChunk head true 4 9 5 = true) := ⟨by decide +kernel⟩
theorem headDigit9 : validateAt head true 5 (child head head.root 9) [9] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC9_0 headC9_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC0_0 : (digitChunk tail false 7 0 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC0_5 : PLift (digitChunk tail false 7 0 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit0 : validateAt tail false 8 (child tail tail.root 0) [0] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC0_0 tailC0_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC1_0 : (digitChunk tail false 7 1 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC1_5 : PLift (digitChunk tail false 7 1 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit1 : validateAt tail false 8 (child tail tail.root 1) [1] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC1_0 tailC1_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC2_0 : (digitChunk tail false 7 2 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC2_5 : PLift (digitChunk tail false 7 2 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit2 : validateAt tail false 8 (child tail tail.root 2) [2] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC2_0 tailC2_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC3_0 : (digitChunk tail false 7 3 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC3_5 : PLift (digitChunk tail false 7 3 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit3 : validateAt tail false 8 (child tail tail.root 3) [3] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC3_0 tailC3_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC4_0 : (digitChunk tail false 7 4 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC4_5 : PLift (digitChunk tail false 7 4 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit4 : validateAt tail false 8 (child tail tail.root 4) [4] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC4_0 tailC4_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC5_0 : (digitChunk tail false 7 5 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC5_5 : PLift (digitChunk tail false 7 5 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit5 : validateAt tail false 8 (child tail tail.root 5) [5] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC5_0 tailC5_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC6_0 : (digitChunk tail false 7 6 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC6_5 : PLift (digitChunk tail false 7 6 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit6 : validateAt tail false 8 (child tail tail.root 6) [6] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC6_0 tailC6_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC7_0 : (digitChunk tail false 7 7 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC7_5 : PLift (digitChunk tail false 7 7 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit7 : validateAt tail false 8 (child tail tail.root 7) [7] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC7_0 tailC7_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC8_0 : (digitChunk tail false 7 8 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC8_5 : PLift (digitChunk tail false 7 8 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit8 : validateAt tail false 8 (child tail tail.root 8) [8] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC8_0 tailC8_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC9_0 : (digitChunk tail false 7 9 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC9_5 : PLift (digitChunk tail false 7 9 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit9 : validateAt tail false 8 (child tail tail.root 9) [9] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC9_0 tailC9_5.down
end SinglePass

namespace SinglePass

-- A bounded certified path ends at a leaf. Digits after a leaf cannot change its value.
theorem read_leaf (t : Table) {node : ℕ} (leaf : node < t.offset) (w : List ℕ) :
    readNode t node w = node := by
  cases w <;> simp [readNode, leaf]

theorem read_join (t : Table) (node : ℕ) (u v : List ℕ) :
    readNode t node (u++v) = readNode t (readNode t node u) v := by
  induction u generalizing node with
  | nil => simp [readNode]
  | cons a u ih =>
    by_cases leaf : node < t.offset
    · simp [readNode, leaf, read_leaf t leaf]
    · simp [readNode, leaf, ih]

theorem certified_leaf (t : Table) (front : Bool) (k node : ℕ) (rev suffix : List ℕ)
    (ok : validateAt t front k node rev = true) (digits : ∀ a ∈ suffix, a < 10)
    (long : k ≤ suffix.length) :
    ∃ u v, suffix = u++v ∧ u.length ≤ k ∧
      let leaf := readNode t node u
      leaf < t.offset ∧ localCheck t front leaf (rev.reverse++u) = true := by
  induction k generalizing node rev suffix with
  | zero =>
    by_cases h : node < t.offset
    · refine ⟨[],suffix,by simp,by simp,?_⟩
      simpa [validateAt,h,readNode] using And.intro h ok
    · simp [validateAt,h] at ok
  | succ k ih =>
    by_cases h : node < t.offset
    · refine ⟨[],suffix,by simp,by simp,?_⟩
      simpa [validateAt,h,readNode] using And.intro h ok
    · cases suffix with
      | nil => simp at long
      | cons a rest =>
        have aa := digits a (by simp)
        have chk : validateAt t front k (child t node a) (a::rev) = true := by
          rw [validateAt,if_neg h] at ok
          exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok a (List.mem_range.mpr aa))).2
        obtain ⟨u,v,eq,sz,leaf,pass⟩ := ih _ _ rest chk (fun b hb => digits b (by simp [hb])) (by simpa using long)
        refine ⟨a::u,v,by simp [eq],by simpa using sz,?_,?_⟩
        · simpa [readNode,h] using leaf
        · simpa [readNode,h,List.append_assoc] using pass

theorem certified_ceiling (t : Table) (front : Bool) (k node : ℕ) (rev suffix : List ℕ)
    (ok : validateAt t front k node rev = true) (digits : ∀ a ∈ suffix, a < 10) :
    ceiling t (readNode t node suffix) ≤ ceiling t node := by
  induction k generalizing node rev suffix with
  | zero =>
    by_cases h : node < t.offset
    · simp [read_leaf t h]
    · simp [validateAt,h] at ok
  | succ k ih =>
    by_cases h : node < t.offset
    · simp [read_leaf t h]
    · cases suffix with
      | nil => simp [readNode]
      | cons a r =>
        rw [validateAt,if_neg h] at ok
        have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok a (List.mem_range.mpr (digits a (by simp))))
        simp only [readNode,if_neg h]
        exact (ih _ _ r pair.2 (fun b hb => digits b (by simp [hb]))).trans (of_decide_eq_true pair.1)

end SinglePass

namespace SinglePass

-- A singleton erased at a window boundary consumes the adjacent middle position.
def charge (l r : Option ℕ) : ℕ := if l.isSome && l == r then 1 else 0

theorem charge_le_one (l r : Option ℕ) : charge l r ≤ 1 := by
  unfold charge
  split <;> omega

theorem scan_first_charge (l r : Option ℕ) (d : ℕ) (w : List ℕ) :
    (scan l (d::w) r).length + charge l (some d) ≤ w.length+1 := by
  have bound := (scan_sublist (some d) r w).length_le
  by_cases eq : l = some d
  · subst l
    simp [scan, charge]
    omega
  · have no : charge l (some d) = 0 := by
      cases l <;> simp_all [charge]
    rw [no, Nat.add_zero]
    exact (scan_sublist _ _ _).length_le

theorem scan_middle (l r : Option ℕ) (x y : ℕ) (m : List ℕ) :
    (scan l ((x::m) ++ [y]) r).length + charge l (some x) + charge r (some y)
      ≤ m.length + 2 := by
  rw [scan_append, List.length_append]
  have left := scan_first_charge l (([y] : List ℕ).head?.or r) x m
  have right : (scan ((x::m).getLast?.or l) [y] r).length + charge r (some y) ≤ 1 := by
    have e := congrArg List.length (scan_reverse r ((x::m).getLast?.or l) [y])
    simp only [List.reverse_singleton, List.length_reverse] at e
    rw [e]
    exact scan_first_charge r _ y []
  omega

theorem right_window_loss (left : Option ℕ) (w : List ℕ) (r : Option ℕ) :
    (if (scan left w r).length < (scan left w none).length then 1 else 0) ≤
      charge r w.getLast? := by
  obtain h | ⟨v,a,uncut,⟨u,wu,hu⟩,hr,cut⟩ := scan_change_right left r w
  · simp [h]
  · subst w
    subst r
    simp [charge, cut, uncut]

theorem total_length (h m t : List ℕ) (hm : 2 ≤ m.length) :
    (scan none (h ++ m ++ t) none).length +
      charge h.getLast? m.head? + charge t.head? m.getLast? ≤
      (scan none h m.head?).length + m.length + (scan m.getLast? t none).length := by
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (show m ≠ [] by rintro rfl; simp at hm)
  subst m
  cases xs using List.reverseRecOn with
  | nil => simp at hm
  | append_singleton ys y =>
    have mid : x :: (ys ++ [y]) = (x::ys) ++ [y] := rfl
    have H := scan_middle h.getLast? t.head? x y ys
    let midWord := (x :: ys) ++ [y]
    have first : midWord.head? = some x := rfl
    have last : midWord.getLast? = some y := by simp only [midWord, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have firstAll : (midWord ++ t).head? = some x := rfl
    change (scan none (h ++ midWord ++ t) none).length + charge h.getLast? midWord.head? +
      charge t.head? midWord.getLast? ≤ (scan none h midWord.head?).length + midWord.length +
      (scan midWord.getLast? t none).length
    rw [List.append_assoc, scan_append, scan_append (h.getLast?.or none) none midWord t]
    simp only [first, last, firstAll, Option.some_or, Option.or_none, List.length_append]
    change (scan none h (some x)).length + ((scan h.getLast? midWord t.head?).length +
      (scan (some y) t none).length) + charge h.getLast? (some x) + charge t.head? (some y)
      ≤ (scan none h (some x)).length + midWord.length + (scan (some y) t none).length
    have length : midWord.length = ys.length+2 := by simp [midWord]
    change (scan h.getLast? midWord t.head?).length + _ + _ ≤ _ at H
    omega

end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384
theorem canonical_prefix (w : List ℕ) (digits : ∀ a ∈ w, a < 10) :
    Nat.digits 10 (Nat.ofDigits 10 w) <+: w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    by_cases ha : a = 0
    · subst a
      rw [Nat.ofDigits_append_zero]
      exact (ih (fun a h => digits a (List.mem_append_left _ h))).trans ⟨[0], rfl⟩
    · rw [Nat.digits_ofDigits 10 (by decide) _ digits (by simpa using ha)]

theorem digits_double (n : ℕ) :
    Nat.digits 10 (2*n) = doubleHeadLE 0 (Nat.digits 10 n) := by
  let w := Nat.digits 10 n
  have hd : ∀ a ∈ w, a < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have val : Nat.ofDigits 10 (doubleHeadLE 0 w) = 2*n := by
    simp [doubleHeadLE_value, w, Nat.ofDigits_digits]
  rw [← val]
  by_cases z : (doubleColumns 0 w).2 = 0
  · have pref := canonical_prefix _ (doubleHeadLE_digits (c := 0) (by decide) hd)
    apply pref.eq_of_length_le
    rw [val]
    have le := Nat.le_length_digits_le 10 n (2*n) (by omega)
    have len : (doubleHeadLE 0 w).length = w.length := by
      simp [doubleHeadLE, z, doubleColumns_length]
    rw [len]
    exact le
  · apply Nat.digits_ofDigits 10 (by decide) _ (doubleHeadLE_digits (c := 0) (by decide) hd)
    simp [doubleHeadLE, z]

def trimLeading (w : List ℕ) : List ℕ := w.dropWhile (· == 0)

theorem trimLeading_prefix {u v : List ℕ} (h : u <+: v) :
    trimLeading u <+: trimLeading v := by
  obtain ⟨w, rfl⟩ := h
  unfold trimLeading
  rw [List.dropWhile_append]
  split
  · rename_i hempty
    rw [List.isEmpty_iff.mp hempty]
    exact List.nil_prefix
  · exact List.prefix_append _ _

theorem trimLeading_length (w : List ℕ) : (trimLeading w).length ≤ w.length :=
  (List.dropWhile_suffix (l := w) (· == 0)).length_le

theorem digits_of_bigEndian (w : List ℕ) (hd : ∀ a ∈ w, a < 10) :
    (Nat.digits 10 (Nat.ofDigits 10 w.reverse)).reverse = trimLeading w := by
  induction w with
  | nil => simp [trimLeading]
  | cons a w ih =>
    by_cases ha : a = 0
    · subst a
      simp only [List.reverse_cons, Nat.ofDigits_append_zero, trimLeading,
        List.dropWhile_cons, beq_self_eq_true, if_true]
      exact ih (fun a h => hd a (List.mem_cons_of_mem _ h))
    · have h : Nat.digits 10 (Nat.ofDigits 10 (a :: w).reverse) = (a :: w).reverse := by
        apply Nat.digits_ofDigits 10 (by decide)
        · intro l hl
          exact hd l (List.mem_reverse.mp hl)
        · simpa using ha
      rw [h, List.reverse_reverse]
      simp [trimLeading, ha]

-- Put a single-pass operation in big-endian order to remove leading zeros.
theorem next_word (n : ℕ) :
    (Nat.digits 10 (f n)).reverse =
      trimLeading (scan none (doubleHeadLE 0 (Nat.digits 10 n)).reverse none) := by
  let w := Nat.digits 10 (2*n)
  have bd : ∀ a ∈ scan none w.reverse none, a < 10 := by
    intro a ha
    exact Nat.digits_lt_base (by decide : 2 ≤ 10)
      (List.mem_reverse.mp ((scan_sublist none none w.reverse).subset ha))
  have rev := scan_reverse none none w
  have E := digits_of_bigEndian (scan none w.reverse none) bd
  rw [rev,List.reverse_reverse] at E
  simpa only [actual_step, ←digits_double, rev, w] using E


theorem trim_append_bound (u v : List ℕ) :
    (trimLeading (u++v)).length ≤ (trimLeading u).length + v.length := by
  simp only [trimLeading, List.dropWhile_append]
  split
  · have := List.length_dropWhile_le (p := (· == 0)) v
    omega
  · simp

theorem charge_comm (a b : Option ℕ) : charge a b = charge b a := by
  cases a with
  | none => cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      by_cases h : x = y
      · subst y; rfl
      · simp [charge, h, Ne.symm h]

def lostSingleton (w : List ℕ) (r : Option ℕ) : ℕ :=
  if (scan none w r).length < (scan none w none).length then 1 else 0

theorem separated_length (h m t : List ℕ) (hm : 2 ≤ m.length) :
    (trimLeading (scan none (h ++ m ++ t) none)).length +
      lostSingleton h m.head? + lostSingleton t.reverse m.getLast? ≤
      (trimLeading (scan none h m.head?)).length + m.length +
        (scan m.getLast? t none).length := by
  have hc := right_window_loss none h m.head?
  have tc := right_window_loss none t.reverse m.getLast?
  rw [charge_comm] at hc tc
  simp only [List.getLast?_reverse] at tc
  have mid := total_length h m t hm
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (show m ≠ [] by rintro rfl; simp at hm)
  have last : ∃ y, (x::xs).getLast? = some y := by
    cases e : (x::xs).getLast? with
    | none => simp at e
    | some y => exact ⟨y,rfl⟩
  obtain ⟨y,hy⟩ := last
  have dec : scan none (h ++ (x::xs) ++ t) none =
      scan none h (some x) ++ (scan h.getLast? (x::xs) t.head? ++ scan (some y) t none) := by
    rw [List.append_assoc, scan_append, scan_append (h.getLast?.or none) none (x::xs) t]
    simp only [List.cons_append, List.head?_cons, Option.or_none, Option.some_or, hy]
  rw [dec] at mid ⊢
  have tr := trim_append_bound (scan none h (some x))
    (scan h.getLast? (x::xs) t.head? ++ scan (some y) t none)
  simp only [List.length_append, List.head?_cons, hy, lostSingleton] at *
  omega

end SinglePass

namespace SinglePass
def doubledPiece (front : Bool) (carry : ℕ) (w : List ℕ) : List ℕ :=
  if front then (doubleHeadLE carry w.reverse).reverse else (doubleColumns 0 w).1

def retainedPiece (front : Bool) (dbl : List ℕ) (r : Option ℕ) : List ℕ :=
  let v := scan none dbl r
  if front then trimLeading v else v

def boundPiece (t : Table) (front : Bool) (v : ℕ) (w dbl : List ℕ) (r : Option ℕ) : Bool :=
  let piece := retainedPiece front dbl r
  let extra := lostSingleton dbl r
  if front then decide (100*piece.length + worst t piece ≤ 100*(w.length + extra) + v + 19)
  else decide (5*piece.length + worst t piece + 1 ≤ 5*(w.length + extra) + v)

theorem boundary_modes (w : List ℕ) (r : Option ℕ) :
    scan none w r = scan none w none ∨ r = w.getLast? := by
  obtain eq | ⟨v,a,_,⟨u,wu,_⟩,hr,_⟩ := scan_change_right none r w
  · exact Or.inl eq
  · right
    rw [wu,hr,List.getLast?_append,List.getLast?_singleton,Option.some_or]

theorem check_piece (t : Table) (front : Bool) (v : ℕ) (w : List ℕ) (carry : ℕ)
    (hc : carry = 0 ∨ (front = true ∧ carry = 1)) (r : Option ℕ)
    (check : localCheck t front v w = true) :
    boundPiece t front v w (doubledPiece front carry w) r = true := by
  let good := fun c =>
    let dbl := doubledPiece front c w
    boundPiece t front v w dbl none && boundPiece t front v w dbl dbl.getLast?
  change (good 0 && (!front || good 1)) = true at check
  have pair : good carry = true := by
    rcases hc with rfl | ⟨eq,rfl⟩
    · exact (Bool.and_eq_true_iff.mp check).1
    · simpa [eq] using (Bool.and_eq_true_iff.mp check).2
  obtain same | eq := boundary_modes (doubledPiece front carry w) r
  · have g := (Bool.and_eq_true_iff.mp pair).1
    change boundPiece t front v w (doubledPiece front carry w) none = true at g
    unfold boundPiece retainedPiece lostSingleton
    rw [same]
    exact g
  · rw [eq]
    exact (Bool.and_eq_true_iff.mp pair).2

end SinglePass

namespace SinglePass
inductive Bounded (t : Table) : ℕ → Prop where
  | leaf {n} (lt : n < t.offset) : Bounded t n
  | branch {n} (le : t.offset ≤ n)
      (bound : ∀ d < 10, ceiling t (child t n d) ≤ ceiling t n)
      (next : ∀ d < 10, Bounded t (child t n d)) :
      Bounded t n

theorem bounded_of_valid {t : Table} {front : Bool} {k n : ℕ} {rev : List ℕ}
    (ok : validateAt t front k n rev = true) : Bounded t n := by
  induction k generalizing n rev with
  | zero =>
    by_cases h : n < t.offset
    · exact .leaf h
    · simp [validateAt,h] at ok
  | succ k ih =>
    by_cases h : n < t.offset
    · exact .leaf h
    · rw [validateAt,if_neg h] at ok
      have p (d : ℕ) (hd : d < 10) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok d (List.mem_range.mpr hd))
      exact .branch (by omega) (fun d hd => of_decide_eq_true (p d hd).1) (fun d hd => ih (p d hd).2)

theorem bounded_read {t : Table} {n : ℕ} (b : Bounded t n) (w : List ℕ)
    (dw : ∀ d ∈ w, d < 10) :
    Bounded t (readNode t n w) ∧ ceiling t (readNode t n w) ≤ ceiling t n := by
  induction w generalizing n with
  | nil => exact ⟨b,le_rfl⟩
  | cons a w ih =>
    cases b with
    | leaf lt => rw [read_leaf t lt]; exact ⟨.leaf lt,le_rfl⟩
    | branch le bound next =>
      have hle := bound a (dw a (by simp))
      have sub := next a (dw a (by simp))
      rw [readNode,if_neg (by omega)]
      obtain ⟨b,h⟩ := ih sub (fun d hd => dw d (by simp [hd]))
      exact ⟨b,h.trans hle⟩

theorem worst_prefix {t : Table} (b : Bounded t t.root) {u v : List ℕ}
    (pref : u <+: v) (dv : ∀ d ∈ v, d < 10) : worst t v ≤ worst t u := by
  obtain ⟨w,rfl⟩ := pref
  unfold worst
  rw [read_join]
  have sub := (bounded_read b u (fun d h => dv d (List.mem_append_left _ h))).1
  exact (bounded_read sub w (fun d h => dv d (List.mem_append_right _ h))).2

theorem head_valid (d : ℕ) (nz : 0 < d) (hd : d < 10) :
    validateAt head true 5 (child head head.root d) [d] = true := by
  match d with
  | 0 => omega
  | 1 => exact headDigit1
  | 2 => exact headDigit2
  | 3 => exact headDigit3
  | 4 => exact headDigit4
  | 5 => exact headDigit5
  | 6 => exact headDigit6
  | 7 => exact headDigit7
  | 8 => exact headDigit8
  | 9 => exact headDigit9
  | k+10 => omega

theorem tail_valid (d : ℕ) (hd : d < 10) :
    validateAt tail false 8 (child tail tail.root d) [d] = true := by
  match d with
  | 0 => exact tailDigit0
  | 1 => exact tailDigit1
  | 2 => exact tailDigit2
  | 3 => exact tailDigit3
  | 4 => exact tailDigit4
  | 5 => exact tailDigit5
  | 6 => exact tailDigit6
  | 7 => exact tailDigit7
  | 8 => exact tailDigit8
  | 9 => exact tailDigit9
  | k+10 => omega

theorem head_bounds : Bounded head head.root := by
  apply Bounded.branch (by decide)
  · intro d hd
    have h : (List.range 10).all (fun i => decide (ceiling head (child head head.root i) ≤ ceiling head head.root)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h d (List.mem_range.mpr hd))
  · intro d hd
    by_cases z : d = 0
    · subst d; exact .leaf (by decide)
    · exact bounded_of_valid (head_valid d (by omega) hd)

theorem tail_bounds : Bounded tail tail.root := by
  apply Bounded.branch (by decide)
  · intro d hd
    have h : (List.range 10).all (fun i => decide (ceiling tail (child tail tail.root i) ≤ ceiling tail tail.root)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h d (List.mem_range.mpr hd))
  · intro d hd
    exact bounded_of_valid (tail_valid d hd)

def padded (w : List ℕ) : List ℕ := w ++ List.replicate 9 0
def rank (n : ℕ) : ℕ :=
  let w := Nat.digits 10 n
  100*w.length + worst head (padded w.reverse) + 20*worst tail (padded w)
end SinglePass

namespace SinglePass
theorem window_of_cert {t : Table} {front : Bool} {k d : ℕ} (r : List ℕ)
    (root : t.offset ≤ t.root)
    (cert : validateAt t front k (child t t.root d) [d] = true)
    (digits : ∀ a ∈ r, a < 10) (len : k ≤ r.length) :
    ∃ u, u <+: d::r ∧ u.length ≤ k+1 ∧ localCheck t front (worst t (padded (d::r))) u = true := by
  obtain ⟨u,v,eq,sz,leaf,pass⟩ := certified_leaf t front k (child t t.root d) [d] r cert digits len
  subst r
  refine ⟨d::u,⟨v,rfl⟩,by simpa using sz,?_⟩
  have E : worst t (padded (d::(u++v))) = readNode t (child t t.root d) u := by
    unfold worst padded
    simp only [List.cons_append, readNode,if_neg (show ¬t.root < t.offset by omega),List.append_assoc]
    rw [read_join,read_leaf t leaf]
    simp [ceiling,leaf]
  simpa only [E,List.reverse_singleton,List.singleton_append] using pass

theorem large_windows (n : ℕ) (large : 17 ≤ (Nat.digits 10 n).length) :
    let w := Nat.digits 10 n
    ∃ h m t, w = t++m++h.reverse ∧ 2 ≤ m.length ∧ t.length ≤ 9 ∧
      localCheck head true (worst head (padded w.reverse)) h = true ∧
      localCheck tail false (worst tail (padded w)) t = true := by
  dsimp only
  let w := Nat.digits 10 n
  have digit : ∀ a ∈ w, a < 10 := fun a ha => Nat.digits_lt_base (by decide : 2 ≤ 10) ha
  have long : 17 ≤ w.length := large
  obtain ⟨d,r,er⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by rintro eq; simp [eq] at long)
  obtain ⟨a,s,es⟩ := List.exists_cons_of_ne_nil (show w.reverse ≠ [] by simpa using (show w ≠ [] by rintro eq; simp [eq] at long))
  have top : a ≠ 0 := by
    have nz : n ≠ 0 := by rintro rfl; simp [w] at long
    have ne := Nat.getLast_digit_ne_zero 10 nz
    have eqw := List.reverse_eq_iff.mp es
    change w.getLast _ ≠ 0 at ne
    simpa [eqw] using ne
  have ds (b : ℕ) (hb : b ∈ a::s) : b < 10 := digit b (List.mem_reverse.mp (es ▸ hb))
  have dr (b : ℕ) (hb : b ∈ d::r) : b < 10 := digit b (er ▸ hb)
  have ls := congrArg List.length es
  have lr := congrArg List.length er
  simp only [List.length_reverse,List.length_cons] at ls lr
  obtain ⟨h,hp,hlen,hchk⟩ := window_of_cert s (by decide : head.offset ≤ head.root)
    (head_valid a (by omega) (ds a (by simp))) (fun b hb => ds b (by simp [hb])) (by omega)
  obtain ⟨t,tp,tlen,tchk⟩ := window_of_cert r (by decide : tail.offset ≤ tail.root)
    (tail_valid d (dr d (by simp))) (fun b hb => dr b (by simp [hb])) (by omega)
  rw [←es] at hp hchk
  rw [←er] at tp tchk
  obtain ⟨rest,ew⟩ := tp
  have hs : h.reverse <:+ w := by simpa using hp.reverse
  have rs : rest <:+ w := ⟨t,ew⟩
  have len := congrArg List.length ew
  simp only [List.length_append] at len
  obtain ⟨m,em⟩ := List.suffix_of_suffix_length_le hs rs (by simp; omega)
  refine ⟨h,m,t,?_,?_,tlen,hchk,tchk⟩
  · simpa only [List.append_assoc] using ew.symm.trans (congrArg (t++·) em.symm)
  · have := congrArg List.length em
    simp only [List.length_append,List.length_reverse] at this
    omega
end SinglePass

namespace SinglePass
theorem trim_zeros (w : List ℕ) :
    ∃ k, w = List.replicate k 0 ++ trimLeading w := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons a r ih =>
    by_cases hz : a = 0
    · subst a
      obtain ⟨k,h⟩ := ih
      exact ⟨k+1,by simpa [List.replicate_succ,trimLeading] using congrArg (0::·) h⟩
    · exact ⟨0,by simp [trimLeading,hz]⟩

theorem suffix_after_trim {u w : List ℕ} (pref : u <+: w.reverse) (width : u.length ≤ 9) :
    u <+: (trimLeading w).reverse ++ List.replicate 9 0 := by
  obtain ⟨k,h⟩ := trim_zeros w
  have E := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_replicate] at E
  let v := (trimLeading w).reverse
  change w.reverse = v ++ List.replicate k 0 at E
  rw [E] at pref
  change u <+: v ++ List.replicate 9 0
  have extend (a b : ℕ) (ab : a ≤ b) : v ++ List.replicate a 0 <+: v ++ List.replicate b 0 := by
    refine ⟨List.replicate (b-a) 0,?_⟩
    rw [List.append_assoc,←List.replicate_add,show a+(b-a)=b by omega]
  by_cases hk : k ≤ 9
  · exact pref.trans (extend _ _ hk)
  · apply List.prefix_of_prefix_length_le pref (extend _ _ (by omega))
    simp; omega

theorem separated_pieces (h m t : List ℕ) (hm : 0 < m.length) :
    let full := scan none (h ++ m ++ t) none
    trimLeading (scan none h m.head?) <+: trimLeading full ∧
    scan none t.reverse m.getLast? <+: full.reverse := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (show m ≠ [] by rintro rfl; simp at hm)
  obtain ⟨y,hy⟩ : ∃ y, (x::xs).getLast? = some y := by
    cases e : (x::xs).getLast? <;> simp_all
  dsimp only
  rw [List.append_assoc,scan_append,scan_append (h.getLast?.or none) none (x::xs) t]
  simp only [List.cons_append,List.head?_cons,Option.or_none,Option.some_or,hy]
  constructor
  · exact trimLeading_prefix (List.prefix_append _ _)
  · rw [scan_reverse, List.reverse_append, List.reverse_append]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384

theorem padded_digits (w : List ℕ) (valid : ∀ a ∈ w, a < 10) :
    ∀ a ∈ padded w, a < 10 := by
  intro a ha
  obtain hw | hz := List.mem_append.mp ha
  · exact valid a hw
  · have eq : a = 0 := (List.mem_replicate.mp hz).2
    omega

theorem window_descent (n : ℕ) (h m t : List ℕ)
    (ew : Nat.digits 10 n = t ++ m ++ h.reverse)
    (gap : 2 ≤ m.length) (tw : t.length ≤ 9)
    (headOK : localCheck head true (worst head (padded (Nat.digits 10 n).reverse)) h = true)
    (tailOK : localCheck tail false (worst tail (padded (Nat.digits 10 n))) t = true) :
    rank (f n) < rank n := by
  let tc := doubleColumns 0 t
  let mc := doubleColumns tc.2 m
  let hd := (doubleHeadLE mc.2 h.reverse).reverse
  let md := mc.1.reverse
  let td := tc.1.reverse
  have valid : ∀ a ∈ t++m++h.reverse, a < 10 := fun a ha =>
    Nat.digits_lt_base (by decide : 2 ≤ 10) (ew ▸ ha)
  have carryT : tc.2 ≤ 1 := doubleColumns_carry (by decide) (fun d ht => valid d (by simp [ht]))
  have carryM : mc.2 ≤ 1 := doubleColumns_carry carryT (fun d hm => valid d (by simp [hm]))
  have dbl : (doubleHeadLE 0 (Nat.digits 10 n)).reverse = hd ++ md ++ td := by
    rw [ew,List.append_assoc,doubleHeadLE_append,doubleHeadLE_append]
    simp only [List.reverse_append,hd,md,td,tc,mc]
  let full := scan none (hd++md++td) none
  let hout := trimLeading (scan none hd md.head?)
  let tout := scan none td.reverse md.getLast?
  have out : (Nat.digits 10 (f n)).reverse = trimLeading full := by
    rw [next_word,dbl]
  have ls : md.length = m.length := by simp [md,mc,doubleColumns_length]
  have lt : td.length = t.length := by simp [td,tc,doubleColumns_length]
  have plen : (Nat.digits 10 (f n)).length = (trimLeading full).length := by simpa using congrArg List.length out
  have parts := separated_pieces hd md td (by omega)
  have hr : hout <+: padded (Nat.digits 10 (f n)).reverse :=
    (show hout <+: (Nat.digits 10 (f n)).reverse by rw [out]; exact parts.1).trans (List.prefix_append _ _)
  have tlen : tout.length ≤ 9 := by
    have := (scan_sublist none md.getLast? td.reverse).length_le
    simp only [List.length_reverse] at this
    exact this.trans (lt ▸ tw)
  have tr : tout <+: padded (Nat.digits 10 (f n)) := by
    have rev := List.reverse_eq_iff.mp out
    unfold padded
    rw [rev]
    exact suffix_after_trim parts.2 tlen
  have vd : ∀ a ∈ Nat.digits 10 (f n), a < 10 := fun a ha => Nat.digits_lt_base (by decide) ha
  have hmax := worst_prefix head_bounds hr (padded_digits _ (fun d h => vd _ (List.mem_reverse.mp h)))
  have tmax := worst_prefix tail_bounds tr (padded_digits _ vd)
  have hh := check_piece head true _ h mc.2 (by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp carryM with z | o; exact Or.inl z; exact Or.inr ⟨rfl,o⟩) md.head? headOK
  have tt := check_piece tail false _ t 0 (Or.inl rfl) md.getLast? tailOK
  change decide (100*hout.length + worst head hout ≤ 100*(h.length + lostSingleton hd md.head?) +
    worst head (padded (Nat.digits 10 n).reverse) + 19) = true at hh
  have tdeq : td.reverse = (doubleColumns 0 t).1 := by simp [td,tc]
  have tineq : 5*tout.length + worst tail tout + 1 ≤ 5*(t.length + lostSingleton td.reverse md.getLast?) +
    worst tail (padded (Nat.digits 10 n)) := by
    simpa only [tout,tdeq,boundPiece,retainedPiece,doubledPiece,Bool.false_eq_true,if_false,decide_eq_true_eq] using tt
  have hineq := of_decide_eq_true hh
  have loss := separated_length hd md td (by omega)
  have revscan := congrArg List.length (scan_reverse md.getLast? none td)
  simp only [List.length_reverse] at revscan
  change (scan none td.reverse md.getLast?).length = _ at revscan
  change (trimLeading full).length + _ + _ ≤ hout.length + md.length + _ at loss
  change tout.length = _ at revscan
  have inlen := congrArg List.length ew
  simp only [List.length_append,List.length_reverse] at inlen
  dsimp only [rank]
  omega

theorem large_descent (n : ℕ) (long : 17 ≤ (Nat.digits 10 n).length) : rank (f n) < rank n := by
  obtain ⟨h,m,t,ew,gap,tw,hc,tc⟩ := large_windows n long
  exact window_descent n h m t ew gap tw hc tc
end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384

def lowBound (t : Table) (u : List ℕ) : ℕ :=
  let n := readNode t t.root u
  if n < t.offset then n else 0

theorem low_prefix (t : Table) {u v : List ℕ} (pref : u <+: v) :
    lowBound t u ≤ worst t v := by
  obtain ⟨s,rfl⟩ := pref
  unfold lowBound worst
  dsimp only
  rw [read_join]
  split
  · rename_i h
    rw [read_leaf t h]
    simp [ceiling,h]
  · omega

def headKept (h t : List ℕ) : List ℕ :=
  scan none (doubledPiece true (doubleColumns 0 t).2 h) (doubledPiece false 0 t).getLast?

def tailKept (h t : List ℕ) : List ℕ :=
  scan none (doubledPiece false 0 t) (doubledPiece true (doubleColumns 0 t).2 h).getLast?

theorem next_halves (n : ℕ) (h t : List ℕ) (raw : Nat.digits 10 n = t ++ h.reverse) :
    (Nat.digits 10 (f n)).reverse = trimLeading (headKept h t ++ (tailKept h t).reverse) := by
  rw [next_word,raw,doubleHeadLE_append,List.reverse_append,scan_append]
  simp only [List.head?_reverse,Option.or_none]
  unfold headKept tailKept doubledPiece
  simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false]
  rw [←scan_reverse]

def cutHeadGain (h hx : List ℕ) (inward output : List ℕ) : ℤ :=
  (100*h.length + lowBound head (h++inward) : ℕ) -
    (100*(trimLeading hx).length + worst head (trimLeading (hx++output)) : ℕ)
def cutTailGain (t tx : List ℕ) (output : List ℕ) : ℤ :=
  (100*t.length + 20*lowBound tail t : ℕ) -
    (100*tx.length + 20*worst tail ((tx++output).take 9) : ℕ)

theorem cut_descent (n : ℕ) (h t inward hi lo : List ℕ) (raw : Nat.digits 10 n = t++h.reverse)
    (ih : inward <+: t.reverse) (oh : hi <+: (tailKept h t).reverse)
    (ot : lo <+: (headKept h t).reverse)
    (ok : 0 < cutHeadGain h (headKept h t) inward hi + cutTailGain t (tailKept h t) lo) :
    rank (f n) < rank n := by
  let hx := headKept h t
  let tx := tailKept h t
  have full := next_halves n h t raw
  change _ = trimLeading (hx++tx.reverse) at full
  have hprefix (a : List ℕ) {u v : List ℕ} (p : u <+: v) : a++u <+: a++v := by
    obtain ⟨s,rfl⟩ := p
    exact ⟨s,List.append_assoc _ _ _⟩
  have hb : lowBound head (h++inward) ≤ worst head (padded (Nat.digits 10 n).reverse) := by
    apply low_prefix
    rw [raw,List.reverse_append,List.reverse_reverse]
    exact (hprefix _ ih).trans (List.prefix_append _ _)
  have tb : lowBound tail t ≤ worst tail (padded (Nat.digits 10 n)) := by
    apply low_prefix
    rw [raw]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have vd : ∀ a ∈ Nat.digits 10 (f n), a < 10 := fun a ha => Nat.digits_lt_base (by decide) ha
  have ho : worst head (padded (Nat.digits 10 (f n)).reverse) ≤ worst head (trimLeading (hx++hi)) := by
    apply worst_prefix head_bounds _ (padded_digits _ (fun d hd => vd _ (List.mem_reverse.mp hd)))
    rw [full]
    exact (trimLeading_prefix (hprefix hx oh)).trans (List.prefix_append _ _)
  have tailpr : (tx++lo).take 9 <+: (hx++tx.reverse).reverse := by
    simp only [List.reverse_append,List.reverse_reverse]
    exact (List.take_prefix 9 _).trans (hprefix tx ot)
  have to' : worst tail (padded (Nat.digits 10 (f n))) ≤ worst tail ((tx++lo).take 9) := by
    apply worst_prefix tail_bounds _ (padded_digits _ vd)
    unfold padded
    rw [List.reverse_eq_iff.mp full]
    exact suffix_after_trim tailpr (by simp)
  have ol := trim_append_bound hx tx.reverse
  have olen : (Nat.digits 10 (f n)).length = (trimLeading (hx++tx.reverse)).length := by simpa using congrArg List.length full
  simp only [List.length_reverse] at ol
  have il := congrArg List.length raw
  simp only [List.length_reverse,List.length_append] at il
  change 0 < cutHeadGain h hx inward hi + cutTailGain t tx lo at ok
  simp only [cutHeadGain,cutTailGain,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ok
  dsimp only [rank]
  omega

end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384

theorem no_extra {w : List ℕ} {r : Option ℕ} (h : w.getLast? ≠ r) :
    lostSingleton w r = 0 := by
  obtain same | other := boundary_modes w r
  · simp [lostSingleton,same]
  · exact (h other.symm).elim

theorem one_length (h t : List ℕ) (x : ℕ)
    (diff : h.getLast? ≠ some x ∨ t.head? ≠ some x) :
    (trimLeading (scan none (h ++ [x] ++ t) none)).length +
      lostSingleton h (some x) + lostSingleton t.reverse (some x) ≤
      (trimLeading (scan none h (some x))).length + [x].length +
        (scan (some x) t none).length := by
  have eh := right_window_loss none h (some x)
  have et := right_window_loss none t.reverse (some x)
  change lostSingleton h (some x) ≤ _ at eh
  change lostSingleton t.reverse (some x) ≤ _ at et
  rw [List.getLast?_reverse] at et
  have mid : (scan h.getLast? [x] t.head?).length + lostSingleton h (some x) +
      lostSingleton t.reverse (some x) ≤ 1 := by
    rcases diff with hl | hr
    · have h0 := no_extra hl
      by_cases eq : t.head? = some x
      · have hb := et.trans (charge_le_one _ _)
        simp [scan,eq,Option.or_none,h0]; omega
      · have t0 := no_extra (show t.reverse.getLast? ≠ some x by simpa using eq)
        simp [scan,hl,eq,Option.or_none,h0,t0]
    · have t0 := no_extra (show t.reverse.getLast? ≠ some x by simpa using hr)
      by_cases eq : h.getLast? = some x
      · have hb := eh.trans (charge_le_one _ _)
        simp [scan,eq,t0]; omega
      · simp [scan,eq,hr,Option.or_none,t0,no_extra eq]
  have dec : scan none (h ++ [x] ++ t) none = scan none h (some x) ++
      (scan h.getLast? [x] t.head? ++ scan (some x) t none) := by
    rw [List.append_assoc,scan_append,scan_append (h.getLast?.or none) none [x] t]
    simp
  rw [dec]
  have tr := trim_append_bound (scan none h (some x)) (scan h.getLast? [x] t.head? ++ scan (some x) t none)
  simp only [List.length_append,List.length_cons,List.length_nil] at *
  omega
end SinglePass

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/139983 (PianothShaveck).
-- The packed doubling and single-pass digit compaction are reused here.
namespace SinglePass
def indexedPass (left right : Option ℕ) (u : List ℕ) : List ℕ :=
  ((List.range u.length).filter fun i => decide (
    (if i = 0 then left ≠ some (u.getD i 0) else u.getD (i - 1) 0 ≠ u.getD i 0) ∧
    (if i + 1 = u.length then right ≠ some (u.getD i 0) else u.getD (i + 1) 0 ≠ u.getD i 0)
  )).map fun i => u.getD i 0

theorem indexedPass_cons (left right : Option ℕ) (a : ℕ) (u : List ℕ) :
    indexedPass left right (a :: u) =
      if left = some a ∨ u.head?.or right = some a then indexedPass (some a) right u
      else a :: indexedPass (some a) right u := by
  have prev (i : ℕ) :
      ((a :: u).getD i 0 ≠ u.getD i 0) =
        (if i = 0 then some a ≠ some (u.getD i 0) else u.getD (i - 1) 0 ≠ u.getD i 0) := by
    cases i <;> simp [List.getD]
  have first :
      (if 0 = u.length then right ≠ some a else u.getD 0 0 ≠ a) =
        (u.head?.or right ≠ some a) := by
    cases u <;> simp [List.getD]
  unfold indexedPass
  simp only [List.length_cons, List.range_succ_eq_map (n := u.length),
    List.filter_cons, List.filter_map, List.getD_cons_zero, List.getD_cons_succ,
    first, Function.comp_def, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
    Nat.succ_eq_add_one, Nat.add_left_inj, prev, ite_true]
  by_cases h : left = some a ∨ u.head?.or right = some a
  · have hn : ¬(left ≠ some a ∧ u.head?.or right ≠ some a) := by tauto
    rw [if_pos h, if_neg (fun hh => hn (of_decide_eq_true hh)), List.map_map]
    rfl
  · have hp : left ≠ some a ∧ u.head?.or right ≠ some a := not_or.mp h
    rw [if_neg h, if_pos (decide_eq_true hp), List.map_cons, List.map_map]
    rfl

theorem indexedPass_eq_scan (left right : Option ℕ) (u : List ℕ) :
    indexedPass left right u = scan left u right := by
  induction u generalizing left with
  | nil => simp [indexedPass, scan]
  | cons a u ih =>
    rw [indexedPass_cons, scan.eq_2 left right a, ih]

def indexedSingle (L : List ℕ) : List ℕ :=
  ((List.range L.length).filter fun i =>
      (i = 0 ∨ L.getD (i - 1) 0 ≠ L.getD i 0) ∧ (i + 1 = L.length ∨ L.getD (i + 1) 0 ≠ L.getD i 0)).map
    fun i => L.getD i 0
theorem localPass_eq_pass (w : List ℕ) : localPass w = indexedSingle w := by
  rw [localPass, ← indexedPass_eq_scan]
  unfold indexedPass indexedSingle
  congr 1
  apply congrArg (fun f => List.filter f (List.range w.length))
  funext i
  by_cases h₁ : i = 0 <;> by_cases h₂ : i + 1 = w.length <;> simp [h₁, h₂]
end SinglePass
section

namespace SinglePass.Packed


structure State where
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  occupied : ℕ
  deriving Inhabited

abbrev index (l j : ℕ) : ℕ := 17*l+j

def nibble (a b c d : Bool) : ℕ :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

def State.digit (s : State) (i : ℕ) : ℕ :=
  nibble (s.b0.testBit i) (s.b1.testBit i) (s.b2.testBit i) (s.b3.testBit i)



def Represents (s : State) (l : ℕ) (slot : ℕ → Option ℕ) : Prop :=
  ∀ j < 17, s.occupied.testBit (index l j) = (slot j).isSome ∧
    s.digit (index l j) = (slot j).getD 0

def Dense (s : State) (l : ℕ) (w : List ℕ) : Prop :=
  w.length ≤ 17 ∧ Represents s l (fun j => w[j]?)

theorem slotOcc (w : List ℕ) (j : ℕ) : (w[j]?).isSome = decide (j < w.length) := by
  by_cases h : j < w.length
  · simp [h]
  · simp [h]

def diff (a b : ℕ) : ℕ := a &&& (a ^^^ b)

@[simp] theorem diff_testBit (a b i : ℕ) :
    (diff a b).testBit i = (a.testBit i && !b.testBit i) := by
  simp only [diff, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl



private def tileRef : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, p => p ||| (tileRef n p <<< 17)

private theorem tileRef_bit {p : ℕ} (hp : p < 2^17) (n l j : ℕ) (hj : j < 17) :
    (tileRef n p).testBit (index l j) = (decide (l < n) && p.testBit j) := by
  induction n generalizing l with
  | zero => simp [tileRef]
  | succ n ih =>
    rw [tileRef, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases l with
    | zero =>
      simp [index, show ¬17 ≤ j by omega]
    | succ l =>
      have idx : 17*(l+1)+j-17 = 17*l+j := by omega
      have large : 17 ≤ 17*(l+1)+j := by omega
      have z := Nat.testBit_lt_two_pow (i := 17*(l+1)+j)
        (hp.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      simpa [index, idx, large, z] using ih l

private def cellsRecursive : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+2^17*cellsRecursive n

private theorem cells_mul (n : ℕ) :
    cellsRecursive n*(2^17-1)+1 = (2^17)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      cellsRecursive (n+1)*(2^17-1)+1 =
          2^17*(cellsRecursive n*(2^17-1)) + ((2^17-1)+1) := by
            rw [cellsRecursive]
            ring
      _ = 2^17*(cellsRecursive n*(2^17-1)+1) := by
        rw [show ((2:ℕ)^17-1)+1=2^17 by decide]
        ring
      _ = (2^17)^(n+1) := by rw [ih, pow_succ (2^17) n]; ac_rfl


def tile (lanes p : ℕ) : ℕ := p * ((2^(17*lanes)-1)/(2^17-1))

private theorem tile_eq_ref {p : ℕ} (small : p < 2^17) (lanes : ℕ) :
    tile lanes p = tileRef lanes p := by
  have eq : 2^(17*lanes)-1 = cellsRecursive lanes*(2^17-1) := by
    have e := cells_mul lanes
    rw [← pow_mul] at e
    omega
  unfold tile
  rw [eq, Nat.mul_div_cancel _ (by decide : 0 < (2:ℕ)^17-1)]
  clear eq
  induction lanes with
  | zero => simp [tileRef,cellsRecursive]
  | succ n ih =>
    rw [cellsRecursive, tileRef, ← ih, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 17) small, Nat.shiftLeft_eq]
    ring

theorem tile_bit {p : ℕ} (hp : p < 2^17) (n l j : ℕ) (hj : j < 17) :
    (tile n p).testBit (index l j) = (decide (l < n) && p.testBit j) := by
  rw [tile_eq_ref hp]
  exact tileRef_bit hp n l j hj

def column (lanes j : ℕ) : ℕ := tile lanes (2^j)

@[simp] theorem column_bit {lanes l j k : ℕ} (hj : j < 17) (hk : k < 17) :
    (column lanes k).testBit (index l j) = (decide (l < lanes) && decide (k = j)) := by
  unfold column
  rw [tile_bit (Nat.pow_lt_pow_right (by decide : 1 < 2) hk) _ _ _ hj, Nat.testBit_two_pow]

def carry (s : State) : ℕ := s.b3 ||| (s.b2 &&& (s.b1 ||| s.b0))

private theorem decimal_table (a b c d e : Bool) :
    nibble a b c d < 10 →
    (d || (c && (b || a))).toNat = (2*nibble a b c d+e.toNat)/10 ∧
    nibble e (a ^^ (d || (c && (b || a))))
      (b ^^ (!a && (d || (c && (b || a)))))
      (c ^^ ((a || b) && (d || (c && (b || a))))) =
      (2*nibble a b c d+e.toNat)%10 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem carry_at {s : State} {i : ℕ} (h : s.digit i < 10) (e : Bool) :
    ((carry s).testBit i).toNat = (2*s.digit i + e.toNat)/10 := by
  simpa [carry, State.digit] using
    (decimal_table (s.b0.testBit i) (s.b1.testBit i)
      (s.b2.testBit i) (s.b3.testBit i) e h).1

def incoming (lanes : ℕ) (s : State) : ℕ := diff (carry s <<< 1) (column lanes 0)

theorem incoming_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17) (s : State) :
    (incoming lanes s).testBit (index l j) =
      if j = 0 then false else (carry s).testBit (index l (j-1)) := by
  unfold incoming
  rw [diff_testBit, column_bit hj (by decide : 0 < 17), Nat.testBit_shiftLeft]
  by_cases z : j = 0
  · simp [z, hl]
  · have ge : 1 ≤ index l j := by dsimp [index]; omega
    have idx : index l j - 1 = index l (j - 1) := by dsimp [index]; omega
    simp [z, Ne.symm z, hl, ge, idx]

def doubled (lanes : ℕ) (s : State) : State :=
  let c := carry s
  let e := incoming lanes s
  ⟨e, s.b0 ^^^ c, s.b1 ^^^ diff c s.b0,
    s.b2 ^^^ ((s.b0 ||| s.b1) &&& c), s.occupied ||| e⟩

theorem doubled_digit {s : State} {i lanes : ℕ} (valid : s.digit i < 10) :
    (doubled lanes s).digit i =
      (2*s.digit i + ((incoming lanes s).testBit i).toNat)%10 := by
  have h := (decimal_table (s.b0.testBit i) (s.b1.testBit i)
    (s.b2.testBit i) (s.b3.testBit i) ((incoming lanes s).testBit i) valid).2
  simpa [doubled, State.digit, carry, Bool.and_comm] using h

@[simp] theorem doubled_occ (s : State) (lanes i : ℕ) :
    (doubled lanes s).occupied.testBit i =
      (s.occupied.testBit i || (incoming lanes s).testBit i) := by
  simp [doubled]

def overflow (lanes : ℕ) (s : State) : ℕ := carry s &&& column lanes 16

@[simp] theorem overflow_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17) (s : State) :
    (overflow lanes s).testBit (index l j) =
      ((carry s).testBit (index l j) && decide (16 = j)) := by
  simp [overflow, column_bit hj (by decide : 16 < 17), hl]

def twice (lanes : ℕ) (s : State) : Option State :=
  if overflow lanes s = 0 then some (doubled lanes s) else none

theorem overflow_detected {lanes l : ℕ} (hl : l < lanes) {s : State}
    (h : (carry s).testBit (index l 16) = true) : twice lanes s = none := by
  have b := overflow_bit hl (by decide : 16 < 17) s
  have nz : overflow lanes s ≠ 0 := by
    intro z
    simp [z, h] at b
  simp [twice, nz]

end SinglePass.Packed



namespace SinglePass.Packed

private theorem nibble_inj (a b c d e f g h : Bool) :
    (nibble a b c d == nibble e f g h) =
      (!(a ^^ e) && !(b ^^ f) && !(c ^^ g) && !(d ^^ h)) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> decide

theorem nibble_zero (a b c d : Bool) (h : nibble a b c d = 0) :
    a = false ∧ b = false ∧ c = false ∧ d = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [nibble] at h ⊢

def rightMask (lanes : ℕ) : ℕ := tile lanes (2^16-1)

@[simp] theorem rightMask_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17) :
    (rightMask lanes).testBit (index l j) = decide (j < 16) := by
  unfold rightMask
  rw [tile_bit (by decide) _ _ _ hj, Nat.testBit_two_pow_sub_one]
  simp [hl]

def matchRight (lanes : ℕ) (s : State) : ℕ :=
  diff (s.occupied &&& (s.occupied >>> 1) &&& rightMask lanes)
    ((s.b0 ^^^ (s.b0 >>> 1)) ||| (s.b1 ^^^ (s.b1 >>> 1)) |||
     (s.b2 ^^^ (s.b2 >>> 1)) ||| (s.b3 ^^^ (s.b3 >>> 1)))

private theorem matchRight_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17) (s : State) :
    (matchRight lanes s).testBit (index l j) =
      (s.occupied.testBit (index l j) && s.occupied.testBit (index l (j+1)) &&
        decide (j < 16) && (s.digit (index l j) == s.digit (index l (j+1)))) := by
  simp only [matchRight, diff_testBit, Nat.testBit_and, Nat.testBit_shiftRight, rightMask_bit hl hj,
    Nat.testBit_or, Nat.testBit_xor, State.digit, nibble_inj, Bool.not_or, Bool.and_assoc]
  rw [show 1 + index l j = index l (j+1) by dsimp [index]; omega]

def pairAt (w : List ℕ) (j : ℕ) : Bool :=
  (w[j]?).isSome && (w[j+1]?).isSome && ((w[j]?).getD 0 == (w[j+1]?).getD 0)

theorem matchRight_dense {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17)
    {s : State} {w : List ℕ} (r : Dense s l w) :
    (matchRight lanes s).testBit (index l j) = pairAt w j := by
  rw [matchRight_bit hl hj]
  by_cases h : j < 16
  · obtain ⟨occ, a⟩ := r.2 j hj
    obtain ⟨occ', b⟩ := r.2 (j+1) (by omega)
    rw [occ, occ', a, b]
    simp [h, pairAt]
  · have len : w.length ≤ j+1 := by have := r.1; omega
    simp [pairAt, h, List.getElem?_eq_none_iff.mpr len]

def deleted (lanes : ℕ) (s : State) : ℕ :=
  let m := matchRight lanes s
  m ||| (m <<< 1)

def eraseMask (s : State) (m : ℕ) : State :=
  ⟨diff s.b0 m, diff s.b1 m, diff s.b2 m, diff s.b3 m, diff s.occupied m⟩

def keptSlot (w : List ℕ) (j : ℕ) : Option ℕ :=
  if pairAt w j || (if j=0 then false else pairAt w (j-1))
  then none else w[j]?

private theorem deleted_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17)
    {s : State} {w : List ℕ} (r : Dense s l w) :
    (deleted lanes s).testBit (index l j) =
      (pairAt w j || (if j=0 then false else pairAt w (j-1))) := by
  simp only [deleted, Nat.testBit_or, matchRight_dense hl hj r, Nat.testBit_shiftLeft]
  by_cases z : j=0
  · subst j
    cases l with
    | zero => simp
    | succ l =>
      have idx : index (l+1) 0 - 1 = index l 16 := by dsimp [index]; omega
      have hl' : l < lanes := by omega
      have noCross := matchRight_bit hl' (by decide : 16 < 17) s
      simp only [show ¬(16:ℕ)<16 by decide, decide_false, Bool.and_false, Bool.false_and] at noCross
      rw [idx, noCross]
      simp
  · have ge : 1 ≤ index l j := by dsimp [index]; omega
    have idx : index l j - 1 = index l (j-1) := by dsimp [index]; omega
    simp [ge, idx, z, matchRight_dense hl (show j-1 < 17 by omega) r]



theorem erase_represents {lanes l : ℕ} (hl : l < lanes)
    {s : State} {w : List ℕ} (r : Dense s l w) :
    Represents (eraseMask s (deleted lanes s)) l (keptSlot w) := by
  intro j hj
  have mask := deleted_bit hl hj r
  obtain ⟨occ,val⟩ := r.2 j hj
  unfold keptSlot
  cases eq : (pairAt w j || if j=0 then false else pairAt w (j-1))
  · simp only [eq, Bool.false_eq_true, if_false] at *
    constructor
    · simp [eraseMask, mask, occ]
    · simpa [eraseMask, mask, State.digit] using val
  · have clear := mask.trans eq
    simp only [if_true, eraseMask, State.digit, diff_testBit, clear,
      Bool.not_true, Bool.and_false, Option.isSome_none, Option.getD_none]
    decide

end SinglePass.Packed



namespace SinglePass.Packed



def spread : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => let p := spread k x; p ||| (p <<< (2^k))

private theorem spread_bit {x : ℕ}
    (stripe : ∀ l j, j < 17 → x.testBit (index l j) =
      (decide (j=0) && x.testBit (index l 0)))
    {k : ℕ} (hk : k ≤ 4) (l j : ℕ) (hj : j < 17) :
    (spread k x).testBit (index l j) =
      (decide (j < 2^k) && x.testBit (index l 0)) := by
  induction k generalizing l j with
  | zero =>
    rw [spread, stripe l j hj]
    simp only [pow_zero, Nat.lt_one_iff]
  | succ k ih =>
    have hk' : k ≤ 3 := by omega
    have lo : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    have hi : 2^k ≤ 8 := Nat.pow_le_pow_right (by decide) hk'
    rw [spread, Nat.testBit_or, Nat.testBit_shiftLeft, ih (by omega) l j hj, pow_succ]
    by_cases a : 2^k ≤ j
    · have loc : index l j - 2^k = index l (j-2^k) := by dsimp [index]; omega
      have global : 2^k ≤ index l j := by dsimp [index]; omega
      rw [loc, ih (by omega) l (j-2^k) (by omega)]
      have iff : j-2^k < 2^k ↔ j < 2^k*2 := by omega
      simp [global, Nat.not_lt.mpr a, iff]
    · have len : j < 2^k*2 := by omega
      have lt : j < 2^k := by omega
      cases l with
      | zero => simp [index, lt, len, a]
      | succ l =>
        have loc : index (l+1) j - 2^k = index l (17+j-2^k) := by dsimp [index]; omega
        have prev : 17+j-2^k < 17 := by omega
        have b : ¬17+j-2^k < 2^k := by omega
        rw [loc, ih (by omega) l _ prev]
        simp [lt, len, b]

def fullSpread (x : Nat) := spread 4 x ||| (x <<< 16)

private theorem fullSpread_bit {x : Nat}
    (stripe : ∀ l j, j < 17 → x.testBit (index l j) =
      (decide (j=0) && x.testBit (index l 0)))
    (l j : Nat) (hj : j < 17) :
    (fullSpread x).testBit (index l j) = x.testBit (index l 0) := by
  rw [fullSpread,Nat.testBit_or,spread_bit stripe (by decide) l j hj,Nat.testBit_shiftLeft]
  by_cases last : j=16
  · subst j
    have a : 16 ≤ index l 16 := by dsimp [index]; omega
    have b : index l 16 - 16 = index l 0 := by dsimp [index]; omega
    simp [a,b]
  · have before : j < 16 := by omega
    have inside : j < 2^4 := by omega
    cases l with
    | zero =>
      have below : ¬16 ≤ index 0 j := by dsimp [index]; omega
      simp [before,below]
    | succ l =>
      have a : 16 ≤ index (l+1) j := by dsimp [index]; omega
      have b : index (l+1) j - 16 = index l (j+1) := by dsimp [index]; omega
      rw [b,stripe l (j+1) (by omega)]
      simp [before,a]



def isolate (lanes c p : ℕ) : ℕ := (p &&& column lanes c) >>> c

private theorem isolate_bit {lanes c l j : ℕ} (hc : c < 17) (hj : j < 17) (p : ℕ) :
    (isolate lanes c p).testBit (index l j) =
      (decide (j = 0) && (decide (l < lanes) && p.testBit (index l c))) := by
  unfold isolate
  rw [Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases small : j+c < 17
  · have eq : c + index l j = index l (j+c) := by dsimp [index]; omega
    rw [eq, column_bit small hc]
    by_cases z : j=0
    · simp [z, Bool.and_comm]
    · have neq : ¬c=j+c := by omega
      simp [z]
  · have eq : c + index l j = index (l+1) (j+c-17) := by dsimp [index]; omega
    have jx : j+c-17 < 17 := by omega
    have neq : ¬c = j+c-17 := by omega
    have z : j≠0 := by omega
    rw [eq, column_bit jx hc]
    simp [neq, z]

def broadcast (lanes c p : ℕ) : ℕ := fullSpread (isolate lanes c p)

theorem broadcast_bit {lanes c l j : ℕ} (hl : l < lanes) (hc : c < 17)
    (hj : j < 17) (p : ℕ) :
    (broadcast lanes c p).testBit (index l j) = p.testBit (index l c) := by
  unfold broadcast
  have stripe l j (h : j < 17) :
      (isolate lanes c p).testBit (index l j) =
        (decide (j=0) && (isolate lanes c p).testBit (index l 0)) := by
    rw [isolate_bit hc h, isolate_bit hc (by decide : 0 < 17)]
    simp
  rw [fullSpread_bit stripe l j hj, isolate_bit hc (by decide : 0 < 17)]
  simp [hl, hj]

def firstFree (lanes : ℕ) (s : State) : ℕ :=
  diff ((s.occupied <<< 1) ||| column lanes 0) s.occupied

private theorem firstFree_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17)
    {s : State} {w : List ℕ} (r : Dense s l w) :
    (firstFree lanes s).testBit (index l j) = decide (j = w.length) := by
  have cur : s.occupied.testBit (index l j) = decide (j < w.length) := by
    exact ((r.2 j hj).1).trans (slotOcc w j)
  simp only [firstFree, diff_testBit, Nat.testBit_or, cur, column_bit hj (by decide : 0 < 17)]
  by_cases z : j=0
  · subst j
    by_cases nil : w.length=0 <;> simp [hl, nil, eq_comm, Nat.pos_of_ne_zero]
  · have pos : 1 ≤ index l j := by dsimp [index]; omega
    have eq : index l j - 1 = index l (j-1) := by dsimp [index]; omega
    have prev : s.occupied.testBit (index l (j-1)) = decide (j-1 < w.length) := by
      exact ((r.2 (j-1) (by omega)).1).trans (slotOcc w (j-1))
    rw [Nat.testBit_shiftLeft, eq, prev]
    have no : decide (0 = j) = false := by simp [Ne.symm z]
    have yes : decide (index l j ≥ 1) = true := by simp only [pos, decide_true]
    simp only [no, yes, Bool.true_and, Bool.and_false, Bool.or_false]
    by_cases eqLen : j = w.length
    · subst j
      have less : w.length - 1 < w.length := by omega
      simp [less]
    · by_cases lt : j < w.length
      · simp [lt, eqLen]
      · have notPrev : ¬j-1 < w.length := by omega
        simp [notPrev, eqLen]


def appendColumn (lanes c : ℕ) (source current : State) : State :=
  let live := firstFree lanes current &&& broadcast lanes c source.occupied
  let set := fun old p => old ||| (live &&& broadcast lanes c p)
  ⟨set current.b0 source.b0, set current.b1 source.b1,
    set current.b2 source.b2, set current.b3 source.b3, current.occupied ||| live⟩

private theorem appendColumn_dense {lanes l c : ℕ} (hl : l < lanes) (hc : c < 17)
    {source current : State} {slot : ℕ → Option ℕ} {w : List ℕ}
    (sourceRep : Represents source l slot) (cur : Dense current l w) (sz : w.length < 17) :
    Dense (appendColumn lanes c source current) l (w ++ (slot c).toList) := by
  have live c' (hj : c' < 17) :
      (firstFree lanes current &&& broadcast lanes c source.occupied).testBit (index l c') =
        (decide (c' = w.length) && (slot c).isSome) := by
    rw [Nat.testBit_and, firstFree_bit hl hj cur, broadcast_bit hl hc hj, (sourceRep c hc).1]
  obtain ⟨oc, dc⟩ := sourceRep c hc
  cases sx : slot c with
  | none =>
    simp only [Option.toList_none, List.append_nil]
    refine ⟨cur.1, fun j hj => ?_⟩
    simpa only [appendColumn, State.digit, Nat.testBit_or, Nat.testBit_and, live j hj, sx,
      Option.isSome_none, Bool.and_false, Bool.false_and, Bool.or_false] using cur.2 j hj
  | some x =>
    simp only [Option.toList_some]
    refine ⟨by simp; omega, fun j hj => ?_⟩
    have lj := live j hj
    rw [sx, Option.isSome_some, Bool.and_true] at lj
    by_cases z : j=w.length
    · subst j
      have old := (cur.2 w.length sz).2
      change current.digit (index l w.length) = (w[w.length]?).getD 0 at old
      have zero : current.digit (index l w.length) = 0 := by simpa using old
      unfold State.digit at zero
      obtain ⟨a,b,c',d⟩ := nibble_zero _ _ _ _ zero
      change _ = ((w ++ [x])[w.length]?).isSome ∧ _ = ((w ++ [x])[w.length]?).getD 0
      simp [appendColumn, State.digit, lj, a, b, c', d, broadcast_bit hl hc sz]
      simpa only [State.digit, sx, Option.getD_some] using dc
    · have eq : (w ++ [x])[j]? = w[j]? := by
        rw [List.getElem?_append]
        by_cases small : j < w.length
        · simp [small]
        · have lt : 0 < j-w.length := by omega
          have ne : j-w.length ≠ 0 := by omega
          simp [small, ne]
      change _ = ((w ++ [x])[j]?).isSome ∧ _ = ((w ++ [x])[j]?).getD 0
      rw [eq]
      simpa only [appendColumn, State.digit, Nat.testBit_or, Nat.testBit_and, lj, z,
        decide_false, Bool.false_and, Bool.or_false] using cur.2 j hj



def compactPrefix (lanes : ℕ) (s : State) : ℕ → State
  | 0 => ⟨0,0,0,0,0⟩
  | j+1 => appendColumn lanes j s (compactPrefix lanes s j)

def compact (lanes : ℕ) (s : State) : State := compactPrefix lanes s 17

def sparseDigits (len : ℕ) (slot : ℕ → Option ℕ) : List ℕ :=
  (List.range len).filterMap slot

theorem compactPrefix_dense {lanes l : ℕ} (hl : l < lanes) {s : State}
    {slot : ℕ → Option ℕ} (r : Represents s l slot) {j : ℕ} (hj : j ≤ 17) :
    Dense (compactPrefix lanes s j) l (sparseDigits j slot) := by
  induction j with
  | zero => exact ⟨by simp [sparseDigits], fun _ _ => by simp [compactPrefix, sparseDigits, State.digit, nibble]⟩
  | succ j ih =>
    have h : j < 17 := by omega
    have size : (sparseDigits j slot).length < 17 :=
      lt_of_le_of_lt (by simpa [sparseDigits] using List.length_filterMap_le (f := slot) (l := List.range j)) h
    have step := appendColumn_dense hl h r (ih (by omega)) size
    have eq : sparseDigits (j+1) slot = sparseDigits j slot ++ (slot j).toList := by
      unfold sparseDigits
      rw [List.range_succ, List.filterMap_append]
      cases e : slot j <;> simp [e]
    rw [eq]
    exact step

theorem compact_dense {lanes l : ℕ} (hl : l < lanes) {s : State}
    {slot : ℕ → Option ℕ} (r : Represents s l slot) :
    Dense (compact lanes s) l (sparseDigits 17 slot) :=
  compactPrefix_dense hl r le_rfl


theorem spread_lane_bit {x l j : ℕ}
    (stripe : ∀ a b, b < 17 → b ≠ 0 → x.testBit (index a b) = false)
    (hj : j < 17) : (fullSpread x).testBit (index l j) = x.testBit (index l 0) := by
  have h a b (hb : b < 17) : x.testBit (index a b) =
      (decide (b=0) && x.testBit (index a 0)) := by
    by_cases z : b=0
    · simp [z]
    · simp [z, stripe a b hb z]
  exact fullSpread_bit h l j hj

end SinglePass.Packed



namespace SinglePass.Packed

open SinglePass

private theorem filterMap_guard {α β : Type*} (p : α → Bool) (f : α → β) (ls : List α) :
    ls.filterMap (fun x => if p x then some (f x) else none) = (ls.filter p).map f := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    cases h : p x <;> simp [h, ih]

private theorem keptSlot_none {w : List ℕ} {j : ℕ} (h : w.length ≤ j) :
    keptSlot w j = none := by
  unfold keptSlot
  rw [List.getElem?_eq_none_iff.mpr h]
  simp

private theorem keptSlot_from_condition {w : List ℕ} {j : ℕ} (h : j < w.length) :
    keptSlot w j =
      if (j=0 ∨ w.getD (j-1) 0 ≠ w.getD j 0) ∧
        (j+1=w.length ∨ w.getD (j+1) 0 ≠ w.getD j 0) then some (w.getD j 0) else none := by
  have elem : w[j]? = some (w.getD j 0) := by
    rw [List.getElem?_eq_getElem h, List.getD_eq_getElem w 0 h]
  have nex : j+1 < w.length ↔ j+1 ≠ w.length := by omega
  have right : pairAt w j = true ↔ j+1 < w.length ∧ w.getD j 0 = w.getD (j+1) 0 := by
    simp [pairAt, slotOcc, h, List.getD]
  have left (z : j ≠ 0) :
      pairAt w (j-1) = true ↔ w.getD (j-1) 0 = w.getD j 0 := by
    have prev : j-1 < w.length := by omega
    have idx : j-1+1 = j := by omega
    simp [pairAt, h, prev, idx, List.getD]
  let keep := (j=0 ∨ w.getD (j-1) 0 ≠ w.getD j 0) ∧
    (j+1=w.length ∨ w.getD (j+1) 0 ≠ w.getD j 0)
  have rightNeg : pairAt w j = true ↔ ¬(j+1=w.length ∨ w.getD (j+1) 0 ≠ w.getD j 0) := by
    rw [right, nex, not_or, not_not]
    exact and_congr_right (fun _ => eq_comm)
  have test : (pairAt w j || (if j=0 then false else pairAt w (j-1))) = true ↔ ¬ keep := by
    by_cases z : j=0
    · rw [if_pos z, Bool.or_false, rightNeg]
      unfold keep
      simp only [z, true_or, true_and]
    · rw [if_neg z, Bool.or_eq_true, rightNeg, left z]
      unfold keep
      simp only [z, false_or]
      tauto
  unfold keptSlot
  change (if _ then none else _) = if keep then _ else _
  by_cases good : keep
  · rw [if_neg (fun h => test.mp h good), if_pos good]
    exact elem
  · rw [if_pos (test.mpr good), if_neg good]

theorem sparsePass_eq {w : List ℕ} (len : w.length ≤ 17) :
    sparseDigits 17 (keptSlot w) = localPass w := by
  rw [localPass_eq_pass]
  unfold sparseDigits indexedSingle
  have parts : List.range 17 =
      List.range w.length ++ (List.range (17-w.length)).map (w.length + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le len]
  rw [parts, List.filterMap_append]
  have tail : ((List.range (17-w.length)).map (w.length + ·)).filterMap (keptSlot w) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact keptSlot_none (by omega)
  rw [tail, List.append_nil, ← filterMap_guard]
  apply List.filterMap_congr
  intro j hj
  rw [keptSlot_from_condition (List.mem_range.mp hj)]
  simp only [decide_eq_true_eq]

private theorem sparseDense_eq {w : List ℕ} (len : w.length ≤ 17) :
    sparseDigits 17 (fun i => w[i]?) = w := by
  unfold sparseDigits
  have parts : List.range 17 =
      List.range w.length ++ (List.range (17-w.length)).map (w.length + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le len]
  rw [parts, List.filterMap_append]
  have tail : ((List.range (17-w.length)).map (w.length + ·)).filterMap (fun i => w[i]?) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact List.getElem?_eq_none_iff.mpr (by omega)
  rw [tail, List.append_nil]
  have all (v : List ℕ) : (List.range v.length).filterMap (fun i => v[i]?) = v := by
    induction v with
    | nil => rfl
    | cons d v ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
      exact congrArg (d::·) ih
  exact all w


def passPacked (lanes : ℕ) (s : State) : State :=
  compact lanes (eraseMask s (deleted lanes s))

theorem passPacked_dense {lanes l : ℕ} (hl : l < lanes) {s : State} {w : List ℕ}
    (r : Dense s l w) : Dense (passPacked lanes s) l (localPass w) := by
  have h := compact_dense hl (erase_represents hl r)
  rwa [sparsePass_eq r.1] at h

end SinglePass.Packed
namespace SinglePass.Packed
open SinglePass (doubleColumns doubleHeadLE)

private theorem getDigit_lt {w : List ℕ} (valid : ∀ d ∈ w, d < 10) (j : ℕ) :
    (w[j]?).getD 0 < 10 := by
  cases e : w[j]? with
  | none => simp
  | some d => simpa [e] using valid d (List.mem_of_getElem? e)

private theorem doubleHeadLE_cons (c a : ℕ) (w : List ℕ) :
    doubleHeadLE c (a::w) =
      (2*a+c)%10 :: doubleHeadLE ((2*a+c)/10) w := by
  simp [doubleHeadLE, doubleColumns]
  rfl

private def columnCarry (c : ℕ) (w : List ℕ) (j : ℕ) : ℕ :=
  if j=0 then c else (w[j-1]?).getD 0 / 5

private theorem doubleHeadLE_slot {c : ℕ} (hc : c ≤ 1) {w : List ℕ}
    (valid : ∀ d ∈ w, d < 10) (j : ℕ) :
    (doubleHeadLE c w)[j]? =
      if j < w.length ∨ columnCarry c w j ≠ 0
      then some ((2*(w[j]?).getD 0 + columnCarry c w j)%10)
      else none := by
  induction w generalizing c j with
  | nil =>
    cases j with
    | zero =>
      have hm : c%10 = c := Nat.mod_eq_of_lt (by omega)
      by_cases z : c = 0 <;> simp [doubleHeadLE, doubleColumns, columnCarry, z, hm]
    | succ j =>
      by_cases z : c = 0 <;> simp [doubleHeadLE, doubleColumns, columnCarry, z]
  | cons a w ih =>
    have ha := valid a (by simp)
    have hv (d : ℕ) (hm : d ∈ w) := valid d (by simp [hm])
    have carry : (2*a+c)/10 ≤ 1 := by omega
    rw [doubleHeadLE_cons]
    cases j with
    | zero => simp [columnCarry]
    | succ j =>
      simp only [List.getElem?_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
      rw [ih carry hv]
      cases j with
      | zero =>
        have e : (2*a+c)/10 = a/5 := by omega
        simp [columnCarry, e]
      | succ j => simp [columnCarry]

private theorem lane_carry {s : State} {l : ℕ} {w : List ℕ}
    (r : Dense s l w) (valid : ∀ d ∈ w, d < 10) {j : ℕ} (hj : j < 17) (e : Bool) :
    ((carry s).testBit (index l j)).toNat = (w[j]?).getD 0 / 5 := by
  have digit := (r.2 j hj).2
  have hd := getDigit_lt valid j
  change s.digit (index l j) = (w[j]?).getD 0 at digit
  rw [carry_at (by rw [digit]; exact hd) e, digit]
  have : e.toNat ≤ 1 := by cases e <;> decide
  omega

private theorem lane_incoming {s : State} {lanes l : ℕ} {w : List ℕ}
    (hl : l < lanes) (r : Dense s l w) (valid : ∀ d ∈ w, d < 10) {j : ℕ} (hj : j < 17) :
    ((incoming lanes s).testBit (index l j)).toNat = columnCarry 0 w j := by
  rw [incoming_bit hl hj, columnCarry]
  by_cases z : j=0
  · simp [z]
  · simp only [z, if_false]
    exact lane_carry r valid (by omega) false



theorem lane_overflow {s : State} {lanes l : ℕ} {w : List ℕ}
    (hl : l < lanes) (r : Dense s l w) (valid : ∀ d ∈ w, d < 10)
    (h : 5 ≤ (w[16]?).getD 0) :
    twice lanes s = none := by
  apply overflow_detected hl
  have hc := lane_carry r valid (j := 16) (by decide) false
  have nz : (w[16]?).getD 0 / 5 ≠ 0 := by omega
  cases e : (carry s).testBit (index l 16)
  · exact (nz (by simpa only [e, Bool.toNat_false] using hc.symm)).elim
  · rfl



theorem twice_dense {s out : State} {lanes l : ℕ} {w : List ℕ}
    (hl : l < lanes) (r : Dense s l w) (valid : ∀ d ∈ w, d < 10)
    (step : twice lanes s = some out) :
    Dense out l (doubleHeadLE 0 w) := by
  unfold twice at step
  split at step
  · rename_i noOverflow
    cases step
    have last : (w[16]?).getD 0 / 5 = 0 := by
      have bit := overflow_bit hl (by decide : 16 < 17) s
      rw [noOverflow] at bit
      have carryZero : (carry s).testBit (index l 16) = false := by simpa using bit.symm
      simpa [carryZero] using (lane_carry r valid (j := 16) (by decide) false).symm
    constructor
    · apply List.getElem?_eq_none_iff.mp
      rw [doubleHeadLE_slot (by decide : 0 ≤ 1) valid 17]
      have hlen : ¬17 < w.length := by have := r.1; omega
      simp [hlen, columnCarry, last]
    · intro j hj
      obtain ⟨occ,dig⟩ := r.2 j hj
      change s.occupied.testBit (index l j) = (w[j]?).isSome at occ
      change s.digit (index l j) = (w[j]?).getD 0 at dig
      change _ = ((doubleHeadLE 0 w)[j]?).isSome ∧ _ = ((doubleHeadLE 0 w)[j]?).getD 0
      have e := lane_incoming hl r valid hj
      have hd := getDigit_lt valid j
      have digit := doubled_digit (lanes := lanes) (s := s) (i := index l j) (by rw [dig]; exact hd)
      rw [dig, e] at digit
      rw [doubleHeadLE_slot (by decide : 0 ≤ 1) valid j]
      rw [slotOcc] at occ
      by_cases p : j < w.length ∨ columnCarry 0 w j ≠ 0
      · rw [if_pos p]
        refine ⟨?_, digit⟩
        rw [doubled_occ, occ]
        rcases p with h | h
        · simp [h]
        · have nz : (incoming lanes s).testBit (index l j) = true := by
            cases he : (incoming lanes s).testBit (index l j)
            · exact (h (by simpa only [he, Bool.toNat_false] using e.symm)).elim
            · rfl
          simp [nz]
      · rw [if_neg p]
        have hlen : w.length ≤ j := by omega
        have hcol : columnCarry 0 w j = 0 := by tauto
        have hzero : (w[j]?).getD 0 = 0 := by simp [List.getElem?_eq_none_iff.mpr hlen]
        have incZero : (incoming lanes s).testBit (index l j) = false := by
          cases he : (incoming lanes s).testBit (index l j)
          · rfl
          · rw [he, Bool.toNat_true, hcol] at e
            contradiction
        constructor
        · simp [occ, incZero, show ¬j < w.length by omega]
        · simp [digit, hzero, hcol]
  · contradiction

end SinglePass.Packed

namespace SinglePass
open OMA.S_oeis_a306384

theorem pass_append_zero_value (w : List ℕ) :
    Nat.ofDigits 10 (localPass (w++[0])) = Nat.ofDigits 10 (localPass w) := by
  unfold localPass
  rw [scan_append]
  simp only [List.head?_cons, Option.or_none]
  have dropRight : Nat.ofDigits 10 (scan none w (some 0)) = Nat.ofDigits 10 (scan none w none) := by
    obtain same | ⟨v,a,old,_,right,new⟩ := scan_change_right none (some 0) w
    · rw [same]
    · have h : a = 0 := (Option.some.inj right).symm
      rw [old,new,h,Nat.ofDigits_append_zero]
  rw [← dropRight]
  cases h : w.getLast? <;> simp [scan]
  split <;> simp

theorem pass_canonical_value (w : List ℕ) (valid : ∀ a ∈ w, a < 10) :
    Nat.ofDigits 10 (localPass w) = Nat.ofDigits 10 (localPass (Nat.digits 10 (Nat.ofDigits 10 w))) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    by_cases hz : a = 0
    · subst a
      rw [pass_append_zero_value,Nat.ofDigits_append_zero]
      exact ih (fun a h => valid a (List.mem_append_left _ h))
    · rw [Nat.digits_ofDigits 10 (by decide) _ valid (by simpa using hz)]

namespace Packed
def step (lanes : ℕ) (s : State) : Option State :=
  (twice lanes s).map (passPacked lanes)

def RepresentsNat (s : State) (lane n : ℕ) : Prop :=
  ∃ w, Dense s lane w ∧ (∀ d ∈ w, d < 10) ∧ Nat.ofDigits 10 w = n

theorem step_represents {lanes lane n : ℕ} {s out : State} (hl : lane < lanes)
    (rep : RepresentsNat s lane n) (ok : step lanes s = some out) :
    RepresentsNat out lane (f n) := by
  obtain ⟨w,dense,valid,rfl⟩ := rep
  cases ht : twice lanes s with
  | none => simp [step,ht] at ok
  | some doubled =>
    simp [step,ht] at ok
    subst out
    let dw := doubleHeadLE 0 w
    have dv : ∀ d ∈ dw, d < 10 := doubleHeadLE_digits (by decide) valid
    refine ⟨localPass dw,passPacked_dense hl (twice_dense hl dense valid ht),?_,?_⟩
    · intro d hd
      exact dv d ((scan_sublist none none dw).subset hd)
    · rw [pass_canonical_value dw dv,actual_step]
      simp only [dw,doubleHeadLE_value,Nat.add_zero,localPass]

end Packed
end SinglePass

/- The packed compaction, lane joining and decimal enumeration are adapted from PianothShaveck, PR 139983. -/
namespace SinglePass.Packed

def clip (lanes mv : ℕ) : ℕ := mv &&& (2^(17*lanes)-1)

def safeMove (lanes stage : ℕ) (s : State) (mv : ℕ) : Bool :=
  let k := 2^stage
  let unmoved := diff s.occupied mv
  (diff mv s.occupied == 0) &&
    ((mv &&& tile lanes (2^k-1)) == 0) &&
    ((mv &&& (spread stage unmoved <<< 1)) == 0)

def moveBits (k mv p : ℕ) : ℕ :=
  diff p mv ||| ((p &&& mv) >>> k)

def moveState (k mv : ℕ) (s : State) : State :=
  ⟨moveBits k mv s.b0, moveBits k mv s.b1, moveBits k mv s.b2, moveBits k mv s.b3,
    moveBits k mv s.occupied⟩

def tryMove (lanes stage : ℕ) (s : State) (hint : ℕ) : Option State :=
  let mv := clip lanes hint
  if safeMove lanes stage s mv then some (moveState (2^stage) mv s) else none


structure MoveConditions (slot : ℕ → Option ℕ) (k : ℕ) (moving : ℕ → Bool) : Prop where
  occupied : ∀ j < 17, moving j = true → (slot j).isSome = true
  inside : ∀ j < 17, moving j = true → k ≤ j
  noOvertake : ∀ i j, i < j → j < 17 → (slot i).isSome = true →
    moving i = false → moving j = true → i + k < j

private theorem spread_covers {x i r : ℕ} (h : x.testBit i = true) (stage : ℕ)
    (hr : r < 2^stage) : (spread stage x).testBit (i+r) = true := by
  induction stage generalizing r with
  | zero =>
    have z : r=0 := by simpa using hr
    simpa [spread,z] using h
  | succ stage ih =>
    rw [pow_succ] at hr
    by_cases b : r < 2^stage
    · have prev := ih b
      simp [spread, prev]
    · have d : r - 2^stage < 2^stage := by omega
      have dist : i+r-2^stage = i+(r-2^stage) := by omega
      have lower : 2^stage ≤ i+r := by omega
      have prev := ih d
      simp [spread, dist, lower, prev]

theorem safeMove_local {lanes stage l : ℕ} (hl : l < lanes) (hs : stage < 5)
    {s : State} {mv : ℕ} {slot : ℕ → Option ℕ} (rep : Represents s l slot)
    (ok : safeMove lanes stage s mv = true) :
    MoveConditions slot (2^stage) (fun j => mv.testBit (index l j)) := by
  have khalf : 2^stage ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (show stage ≤ 4 by omega)
  simp only [safeMove, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨subset,border⟩,blocked⟩ := ok
  constructor
  · intro j hj move
    have b := congrArg (fun v : ℕ => v.testBit (index l j)) subset
    have occ := (rep j hj).1
    simp only [diff_testBit, move, Bool.true_and, Nat.zero_testBit] at b
    cases e : s.occupied.testBit (index l j) <;> simp_all
  · intro j hj move
    have b := congrArg (fun v : ℕ => v.testBit (index l j)) border
    rw [Nat.testBit_and, move, Bool.true_and, tile_bit _ _ _ _ hj, Nat.testBit_two_pow_sub_one] at b
    · simpa [hl] using b
    · have e : 2^stage ≤ 17 := by omega
      exact (Nat.sub_lt (by positivity) (by decide)).trans_le
        (Nat.pow_le_pow_right (by decide) e)
  · intro i j ij hj occ unmoved moving
    by_contra! le
    have hi : i < 17 := by omega
    have u : (diff s.occupied mv).testBit (index l i) = true := by
      simp [(rep i hi).1, occ, unmoved]
    have r : j-i-1 < 2^stage := by omega
    have sbit := spread_covers u stage r
    have exactIdx : index l j - 1 = index l i + (j-i-1) := by dsimp [index]; omega
    have ge : 1 ≤ index l j := by dsimp [index]; omega
    have b := congrArg (fun v : ℕ => v.testBit (index l j)) blocked
    simp only [Nat.testBit_and, moving, Bool.true_and, Nat.zero_testBit,
      Nat.testBit_shiftLeft, exactIdx, sbit] at b
    simp [ge] at b

def destination (k : ℕ) (moving : ℕ → Bool) (j : ℕ) : ℕ :=
  if moving j then j-k else j

theorem destination_strict {slot : ℕ → Option ℕ} {k : ℕ} {moving : ℕ → Bool}
    (g : MoveConditions slot k moving) {i j : ℕ} (ij : i < j) (hj : j < 17)
    (hiLive : (slot i).isSome = true) :
    destination k moving i < destination k moving j := by
  unfold destination
  cases mi : moving i <;> cases mj : moving j <;> simp only [Bool.false_eq_true,
    if_true,if_false]
  · exact ij
  · have c := g.noOvertake i j ij hj hiLive mi mj
    omega
  · omega
  · have bound := g.inside i (by omega) mi
    omega

end SinglePass.Packed



namespace SinglePass.Packed

def movedSlot (slot : ℕ → Option ℕ) (k : ℕ) (moving : ℕ → Bool) (j : ℕ) : Option ℕ :=
  (if moving j then none else slot j).or
    (if j+k < 17 ∧ moving (j+k) = true then slot (j+k) else none)

private def positions (slot : ℕ → Option ℕ) (n : ℕ := 17) : List ℕ :=
  (List.range n).filter fun j => (slot j).isSome

private theorem mem_positions {slot : ℕ → Option ℕ} {j : ℕ} :
    j ∈ positions slot ↔ j < 17 ∧ (slot j).isSome = true := by
  simp [positions, List.mem_range]

private theorem extract_from_positions (slot : ℕ → Option ℕ) (ls : List ℕ) :
    ls.filterMap slot =
      (ls.filter fun j => (slot j).isSome).map fun j => (slot j).getD 0 := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    cases h : slot i <;> simp [h, ih]

private theorem destination_lt (k : ℕ) (moving : ℕ → Bool) {j : ℕ} (h : j < 17) :
    destination k moving j < 17 := by
  unfold destination
  split <;> omega

private theorem movedSlot_at {slot : ℕ → Option ℕ} {moving : ℕ → Bool} {k : ℕ}
    (hk : 0 < k) (g : MoveConditions slot k moving)
    {j : ℕ} (hj : j < 17) (live : (slot j).isSome = true) :
    movedSlot slot k moving (destination k moving j) = slot j := by
  unfold destination movedSlot
  cases m : moving j
  · cases e : slot j <;> simp_all
  · simp only [if_true]
    let u := j-k
    have add : u+k = j := Nat.sub_add_cancel (g.inside j hj m)
    have lo : u < j := by omega
    change (if moving u = true then none else slot u).or
      (if u+k < 17 ∧ moving (u+k) = true then slot (u+k) else none) = _
    rw [add]
    simp only [hj,m,and_self,if_true]
    cases a : moving u
    · have zero : slot u = none := by
        cases hs : slot u
        · rfl
        · have contra := g.noOvertake u j lo hj (by simp [hs]) a m
          omega
      simp [zero]
    · simp

private theorem movedSlot_from {slot : ℕ → Option ℕ} {moving : ℕ → Bool} {k j x : ℕ}
    (hj : j < 17) (h : movedSlot slot k moving j = some x) :
    ∃ i < 17, slot i = some x ∧ destination k moving i = j := by
  unfold movedSlot at h
  by_cases move : moving j = true
  · simp only [move, if_true, Option.none_or] at h
    split at h
    · rename_i accepted
      exact ⟨j+k, accepted.1, h, by simp [destination, accepted.2]⟩
    · contradiction
  · rw [if_neg move] at h
    cases e : slot j with
    | some d =>
      simp only [e, Option.some_or] at h
      exact ⟨j, hj, e.trans h, by simp [destination, move]⟩
    | none =>
      simp only [e, Option.none_or] at h
      split at h
      · rename_i accepted
        exact ⟨j+k, accepted.1, h, by simp [destination, accepted.2]⟩
      · contradiction



theorem movedSlot_order {slot : ℕ → Option ℕ} {moving : ℕ → Bool} {k : ℕ}
    (hk : 0 < k) (g : MoveConditions slot k moving) :
    sparseDigits 17 (movedSlot slot k moving) = sparseDigits 17 slot := by
  let dest := destination k moving
  let out := movedSlot slot k moving
  have left : List.Pairwise (· < ·) (positions out) := List.pairwise_lt_range.filter _
  have right : List.Pairwise (· < ·) ((positions slot).map dest) := by
    rw [List.pairwise_map]
    apply (List.pairwise_lt_range.filter (fun j => (slot j).isSome)).imp_of_mem
    intro i j hi hj ij
    exact destination_strict g ij (mem_positions.mp hj).1 (mem_positions.mp hi).2
  have pos : positions out = (positions slot).map dest := by
    apply left.eq_of_mem_iff right
    intro j
    rw [mem_positions, List.mem_map]
    constructor
    · rintro ⟨hj, live⟩
      cases h : out j with
      | none => simp [h] at live
      | some x =>
        obtain ⟨i, hi, eq, destEq⟩ := movedSlot_from hj h
        exact ⟨i, mem_positions.mpr ⟨hi, by simp [eq]⟩, destEq⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨less, live⟩ := mem_positions.mp hi
      refine ⟨destination_lt _ _ less, ?_⟩
      change (movedSlot slot k moving (destination k moving i)).isSome = true
      rwa [movedSlot_at hk g less live]
  change sparseDigits 17 out = sparseDigits 17 slot
  unfold sparseDigits
  rw [extract_from_positions, extract_from_positions]
  change (positions out).map _ = (positions slot).map _
  rw [pos, List.map_map]
  apply List.map_congr_left
  intro j mem
  obtain ⟨hj,live⟩ := mem_positions.mp mem
  simp only [Function.comp_apply]
  change (movedSlot slot k moving (destination k moving j)).getD 0 = _
  rw [movedSlot_at hk g hj live]

end SinglePass.Packed



namespace SinglePass.Packed

private theorem low_guard {lanes stage l j : ℕ} (hstage : stage < 5) (hl : l < lanes)
    (hi : j < 2^stage) {s : State} {mv : ℕ} (ok : safeMove lanes stage s mv = true) :
    mv.testBit (index l j) = false := by
  have k : 2^stage ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (show stage ≤ 4 by omega)
  have hj : j < 17 := by omega
  have maskBound : 2^(2^stage) - 1 < 2^17 :=
    (Nat.sub_lt (by positivity) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (show 2^stage ≤ 17 by omega))
  simp only [safeMove, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨_, forbidden⟩,_⟩ := ok
  have bits := congrArg (fun x : ℕ => x.testBit (index l j)) forbidden
  simpa only [Nat.testBit_and, tile_bit maskBound _ _ _ hj, Nat.testBit_two_pow_sub_one,
    hl,hi,decide_true,Bool.and_true,Nat.zero_testBit] using bits

private theorem clip_outside {lanes l j hint : ℕ} (h : lanes ≤ l) :
    (clip lanes hint).testBit (index l j) = false := by
  have bound : ¬index l j < 17*lanes := by dsimp [index]; omega
  simp [clip, bound]

private theorem moveBits_bit {lanes stage l j hint : ℕ} (hs : stage < 5) (hj : j < 17)
    {s : State} (ok : safeMove lanes stage s (clip lanes hint) = true) (p : ℕ) :
    (moveBits (2^stage) (clip lanes hint) p).testBit (index l j) =
      ((!((clip lanes hint).testBit (index l j)) && p.testBit (index l j)) ||
        if j+2^stage < 17 ∧ (clip lanes hint).testBit (index l (j+2^stage)) = true
        then p.testBit (index l (j+2^stage)) else false) := by
  let k := 2^stage
  have ksmall : k ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (show stage ≤ 4 by omega)
  unfold moveBits
  simp only [Nat.testBit_or, diff_testBit, Nat.testBit_shiftRight, Nat.testBit_and]
  change (_ || (p.testBit (k+index l j) && (clip lanes hint).testBit (k+index l j))) =
    (_ || if j+k < 17 ∧ (clip lanes hint).testBit (index l (j+k)) = true
      then p.testBit (index l (j+k)) else false)
  by_cases noCross : j+k < 17
  · have eq : k+index l j = index l (j+k) := by dsimp [index]; omega
    rw [eq]
    cases e : (clip lanes hint).testBit (index l (j+k)) <;> simp [noCross,Bool.and_comm]
  · have eq : k+index l j = index (l+1) (j+k-17) := by dsimp [index]; omega
    have n : j+k-17 < k := by omega
    have z : (clip lanes hint).testBit (index (l+1) (j+k-17)) = false := by
      by_cases h : l+1 < lanes
      · exact low_guard hs h n ok
      · exact clip_outside (Nat.le_of_not_lt h)
    rw [eq, z]
    simp [noCross,Bool.and_comm]



theorem tryMove_rep {lanes stage l hint : ℕ} (hs : stage < 5) (hl : l < lanes)
    {s out : State} {slot : ℕ → Option ℕ} (r : Represents s l slot)
    (ok : tryMove lanes stage s hint = some out) :
    Represents out l (movedSlot slot (2^stage) (fun j => (clip lanes hint).testBit (index l j))) := by
  unfold tryMove at ok
  dsimp only at ok
  split at ok
  · rename_i checked
    cases ok
    let k := 2^stage
    let mv := clip lanes hint
    let f := fun j => mv.testBit (index l j)
    have g : MoveConditions slot k f := safeMove_local hl hs r checked
    have kp : 0<k := by dsimp [k]; positivity
    intro j hj
    have bit (p : ℕ) :
        (moveBits (2^stage) (clip lanes hint) p).testBit (index l j) =
          ((!f j && p.testBit (index l j)) ||
            if j+k < 17 ∧ f (j+k) = true then p.testBit (index l (j+k)) else false) :=
      moveBits_bit hs hj checked p
    obtain ⟨occ,val⟩ := r j hj
    change _ = (movedSlot slot k f j).isSome ∧ _ = (movedSlot slot k f j).getD 0
    by_cases incoming : j+k < 17 ∧ f (j+k) = true
    · have oldNone : (if f j then none else slot j) = none := by
        cases stay : f j
        · cases e : slot j with
          | none => simp
          | some a =>
            have contra := g.noOvertake j (j+k) (by omega) incoming.1 (by simp [e]) stay incoming.2
            omega
        · simp
      have slotEq : movedSlot slot k f j = slot (j+k) := by
        unfold movedSlot
        rw [oldNone, if_pos incoming]
        rfl
      have src := r (j+k) incoming.1
      rw [slotEq]
      cases atJ : f j
      · have none : slot j = none := by simpa [atJ] using oldNone
        have ho : s.occupied.testBit (index l j) = false := by simpa only [none, Option.isSome_none] using occ
        have hv : s.digit (index l j) = 0 := by simpa only [none, Option.getD_none] using val
        unfold State.digit at hv
        obtain ⟨b0,b1,b2,b3⟩ := nibble_zero _ _ _ _ hv
        simpa only [moveState, State.digit, bit, incoming, and_self, if_true, atJ, Bool.not_false,
          Bool.true_and, ho, b0,b1,b2,b3, Bool.false_or] using src
      · simpa only [moveState, State.digit, bit, incoming, and_self, if_true, atJ, Bool.not_true,
          Bool.false_and, Bool.false_or] using src
    · unfold movedSlot
      cases atJ : f j
      · simpa only [moveState, State.digit, bit, incoming, if_false, atJ, Bool.not_false,
          Bool.true_and, Bool.or_false, Bool.false_eq_true, Option.or_none] using r j hj
      · simp [moveState, State.digit, bit, incoming, atJ, nibble]
  · contradiction

theorem tryMove_order {lanes stage l hint : ℕ} (hs : stage < 5) (hl : l < lanes)
    {s out : State} {slot : ℕ → Option ℕ} (r : Represents s l slot)
    (ok : tryMove lanes stage s hint = some out) :
    ∃ new, Represents out l new ∧ sparseDigits 17 new = sparseDigits 17 slot := by
  have checked : safeMove lanes stage s (clip lanes hint) = true := by
    unfold tryMove at ok
    dsimp only at ok
    split at ok
    · assumption
    · contradiction
  exact ⟨_, tryMove_rep hs hl r ok,
    movedSlot_order (by positivity) (safeMove_local hl hs r checked)⟩

end SinglePass.Packed



namespace SinglePass.Packed

def densityCheck (lanes : ℕ) (s : State) : Bool :=
  diff s.occupied ((s.occupied <<< 1) ||| column lanes 0) == 0

private theorem denseIfPrefix {s : State} {l : ℕ} {slot : ℕ → Option ℕ} (r : Represents s l slot)
    (prefixLive : ∀ j < 17, (slot j).isSome = true → ∀ i ≤ j, (slot i).isSome = true) :
    Dense s l (sparseDigits 17 slot) := by
  classical
  let P := fun i : ℕ => 17 ≤ i ∨ slot i = none
  have hex : ∃ i, P i := ⟨17,Or.inl le_rfl⟩
  let n := Nat.find hex
  have bound : n ≤ 17 := Nat.find_min' hex (Or.inl le_rfl)
  have start (j : ℕ) (h : j<n) : (slot j).isSome = true := by
    have no := Nat.find_min hex h
    cases e : slot j
    · exact (no (Or.inr e)).elim
    · rfl
  have rest (j : ℕ) (h : n≤j) (hj : j<17) : slot j = none := by
    have none : slot n = none := by
      rcases Nat.find_spec hex with b | b
      · omega
      · exact b
    cases eq : slot j
    · rfl
    · have bad := prefixLive j hj (by rw [eq]; rfl) n h
      simp [none] at bad
  have decomposition : List.range 17 = List.range n ++ (List.range (17-n)).map (n+·) := by
    rw [← List.range_add, Nat.add_sub_of_le bound]
  have model : sparseDigits 17 slot = (List.range n).map (fun j => (slot j).getD 0) := by
    unfold sparseDigits
    rw [decomposition,List.filterMap_append]
    have suffix : ((List.range (17-n)).map (n+·)).filterMap slot = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact rest _ (by omega) (by have := List.mem_range.mp hx; omega)
    rw [suffix,List.append_nil,← List.filterMap_eq_map']
    apply List.filterMap_congr
    intro a ha
    have live := start a (List.mem_range.mp ha)
    cases e : slot a
    · simp [e] at live
    · rfl
  have len : (sparseDigits 17 slot).length = n := by simp [model]
  refine ⟨by simpa only [len] using bound, fun j hj => ?_⟩
  have eq : (sparseDigits 17 slot)[j]? = slot j := by
    by_cases less : j<n
    · have h : j < (sparseDigits 17 slot).length := by omega
      rw [List.getElem?_eq_getElem h]
      have elem : (sparseDigits 17 slot)[j] = (slot j).getD 0 := by
        simp [model,List.getElem_range]
      rw [elem]
      have live := start j less
      cases e : slot j
      · simp [e] at live
      · rfl
    · rw [List.getElem?_eq_none_iff.mpr (by omega), rest _ (by omega) hj]
  change _ = ((sparseDigits 17 slot)[j]?).isSome ∧ _ = ((sparseDigits 17 slot)[j]?).getD 0
  rw [eq]
  exact r j hj

theorem densityCheck_dense {lanes l : ℕ} (_hl : l < lanes)
    {s : State} {slot : ℕ → Option ℕ} (rep : Represents s l slot)
    (ok : densityCheck lanes s = true) : Dense s l (sparseDigits 17 slot) := by
  apply denseIfPrefix rep
  have packed := beq_iff_eq.mp ok
  have prev {j : ℕ} (hj : j+1<17) (live : (slot (j+1)).isSome = true) :
      (slot j).isSome = true := by
    have b := congrArg (fun p : ℕ => p.testBit (index l (j+1))) packed
    have atJ := (rep (j+1) hj).1.trans live
    have above : 1 ≤ index l (j+1) := by dsimp [index]; omega
    have indexSub : index l (j+1)-1 = index l j := rfl
    simp only [diff_testBit, Nat.testBit_or, Nat.testBit_shiftLeft,
      column_bit hj (by decide : 0<17), indexSub, atJ, Nat.zero_testBit] at b
    have bit : s.occupied.testBit (index l j) = true := by simpa [above] using b
    exact ((rep j (by omega)).1).symm.trans bit
  intro j
  induction j with
  | zero =>
    intro _ live i hi
    have eq : i=0 := by omega
    exact eq ▸ live
  | succ j ih =>
    intro hj live i hi
    by_cases h : i=j+1
    · exact h ▸ live
    · exact ih (by omega) (prev hj live) i (by omega)

def checkedMoves (lanes : ℕ) : List ℕ → ℕ → State → Option State
  | [], _, s => some s
  | hint::tail, j, s =>
    if j < 5 then (tryMove lanes j s hint).bind (checkedMoves lanes tail (j+1)) else none

theorem checkedMoves_order {lanes l : ℕ} (hl : l < lanes)
    {hints : List ℕ} {j : ℕ} {s out : State} {slot : ℕ → Option ℕ} (r : Represents s l slot)
    (ok : checkedMoves lanes hints j s = some out) :
    ∃ next, Represents out l next ∧ sparseDigits 17 next = sparseDigits 17 slot := by
  induction hints generalizing j s slot with
  | nil =>
    have eq : s=out := Option.some.inj ok
    exact ⟨slot, eq ▸ r, rfl⟩
  | cons hint tail ih =>
    rw [checkedMoves] at ok
    split at ok
    · rename_i h
      cases e : tryMove lanes j s hint with
      | none => simp [e] at ok
      | some middle =>
        obtain ⟨slot', r', eq⟩ := tryMove_order h hl r e
        simp only [e, Option.bind_some] at ok
        obtain ⟨f,rep,done⟩ := ih r' ok
        exact ⟨f,rep,done.trans eq⟩
    · contradiction

def checkedCompact (lanes : ℕ) (hints : List ℕ) (s : State) : Option State :=
  (checkedMoves lanes hints 0 s).bind fun done =>
    if densityCheck lanes done then some done else none



theorem checkedCompact_dense {lanes l : ℕ} (hl : l < lanes)
    {hints : List ℕ} {s out : State} {slot : ℕ → Option ℕ} (r : Represents s l slot)
    (ok : checkedCompact lanes hints s = some out) :
    Dense out l (sparseDigits 17 slot) := by
  cases e : checkedMoves lanes hints 0 s with
  | none => simp [checkedCompact,e] at ok
  | some done =>
    obtain ⟨next,rep,eq⟩ := checkedMoves_order hl r e
    simp only [checkedCompact,e,Option.bind_some] at ok
    split at ok
    · cases ok
      simpa only [eq] using densityCheck_dense hl rep (by assumption)
    · contradiction

end SinglePass.Packed



namespace SinglePass.Packed

open SinglePass
open OMA.S_oeis_a306384

def passChecked (lanes : ℕ) (hints : State → List ℕ) (s : State) : Option State :=
  let sparse := eraseMask s (deleted lanes s)
  checkedCompact lanes (hints sparse) sparse

theorem passChecked_dense {lanes l : ℕ} (hl : l < lanes)
    {hints : State → List ℕ} {s out : State} {w : List ℕ}
    (r : Dense s l w) (ok : passChecked lanes hints s = some out) :
    Dense out l (localPass w) := by
  have checked := checkedCompact_dense hl (erase_represents hl r) ok
  rwa [sparsePass_eq r.1] at checked

end SinglePass.Packed

namespace SinglePass.Packed

private def wordPlane (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a::w => (f a).toNat ||| (wordPlane f w <<< 1)

private theorem wordPlane_bit (f : ℕ → Bool) (w : List ℕ) (j : ℕ) :
    (wordPlane f w).testBit j = ((w[j]?).map f).getD false := by
  induction w generalizing j with
  | nil => simp [wordPlane]
  | cons a w ih =>
    rw [wordPlane, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases j with
    | zero => cases e : f a <;> simp [e]
    | succ j =>
      have z : ((f a).toNat).testBit (j+1) = false := by
        apply Nat.testBit_lt_two_pow
        have p : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j+1 by omega)
        cases f a <;> simp
      rw [z]
      simpa using ih j

private def batchPlane (f : ℕ → Bool) : List (List ℕ) → ℕ
  | [] => 0
  | w::ws => wordPlane f w ||| (batchPlane f ws <<< 17)

private theorem batchPlane_bit (f : ℕ → Bool) (ws : List (List ℕ))
    (sizes : ∀ w ∈ ws, w.length ≤ 17) (l j : ℕ) (hj : j < 17) :
    (batchPlane f ws).testBit (index l j) =
      ((((ws[l]?).getD [])[j]?).map f).getD false := by
  induction ws generalizing l with
  | nil => simp [batchPlane]
  | cons w ws ih =>
    rw [batchPlane, Nat.testBit_or, Nat.testBit_shiftLeft, wordPlane_bit]
    cases l with
    | zero => simp [index, show ¬17 ≤ j by omega]
    | succ l =>
      have idx : index (l+1) j - 17 = index l j := by dsimp [index]; omega
      have big : 17 ≤ index (l+1) j := by dsimp [index]; omega
      have len := sizes w (by simp)
      have z := List.getElem?_eq_none_iff.mpr (by dsimp [index]; omega :
        w.length ≤ index (l+1) j)
      rw [idx, z]
      have sub := ih (fun v hv => sizes v (by simp [hv])) l
      simpa [big] using sub



def pack (words : List (List ℕ)) : State :=
  ⟨batchPlane (·.testBit 0) words, batchPlane (·.testBit 1) words,
    batchPlane (·.testBit 2) words, batchPlane (·.testBit 3) words,
    batchPlane (fun _ => true) words⟩

private theorem digit_roundtrip {x : ℕ} (h : x < 16) :
    nibble (x.testBit 0) (x.testBit 1) (x.testBit 2) (x.testBit 3) = x := by
  let x' : Fin 16 := ⟨x,h⟩
  have table : ∀ a : Fin 16,
      nibble (a.val.testBit 0) (a.val.testBit 1) (a.val.testBit 2) (a.val.testBit 3) = a.val := by
    decide
  exact table x'

theorem pack_dense {words : List (List ℕ)}
    (sizes : ∀ w ∈ words, w.length ≤ 17)
    (digits : ∀ w ∈ words, ∀ d ∈ w, d < 10)
    {l : ℕ} (hl : l < words.length) : Dense (pack words) l words[l] := by
  have mem := List.getElem_mem hl
  refine ⟨sizes _ mem, fun j hj => ?_⟩
  have bit (f : ℕ → Bool) :
      (batchPlane f words).testBit (index l j) = ((words[l][j]?).map f).getD false := by
    simpa only [List.getElem?_eq_getElem hl, Option.getD_some] using
      batchPlane_bit f words sizes l j hj
  change _ = (words[l][j]?).isSome ∧ _ = (words[l][j]?).getD 0
  simp only [pack, State.digit, bit]
  cases e : words[l][j]? with
  | none => exact ⟨rfl,rfl⟩
  | some d =>
    have hd := digits _ mem _ (List.mem_of_getElem? e)
    exact ⟨rfl, digit_roundtrip (by omega)⟩

end SinglePass.Packed
namespace SinglePass.Packed

open OMA.S_oeis_a306384



def padDigits (digits lo : ℕ) : List ℕ :=
  let w := Nat.digits 10 lo
  w ++ List.replicate (digits-w.length) 0

theorem padDigits_length {d lo : ℕ} (h : lo < 10^d) :
    (padDigits d lo).length = d := by
  have len := (Nat.digits_length_le_iff (by decide : 1<10) lo).mpr h
  simp [padDigits, Nat.add_sub_of_le len]

theorem padDigits_decimal (d lo : ℕ) : ∀ a ∈ padDigits d lo, a < 10 := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact Nat.digits_lt_base (by decide) h
  · have zero := List.eq_of_mem_replicate h
    simp [zero]

theorem digits_joined {d hi lo : ℕ} (hp : 0 < hi) (small : lo < 10^d) :
    padDigits d lo ++ Nat.digits 10 hi = Nat.digits 10 (10^d*hi+lo) := by
  have len := (Nat.digits_length_le_iff (by decide : 1<10) lo).mpr small
  unfold padDigits
  rw [Nat.digits_append_zeroes_append_digits (by decide : 1<10) hp,
    Nat.add_sub_of_le len, Nat.add_comm lo]

private def upperSlots (lanes width : ℕ) : ℕ :=
  diff (2^(17*lanes)-1) (tile lanes (2^width-1))

private theorem upperSlots_bit {lanes l j d : ℕ} (hl : l < lanes) (hj : j < 17)
    (hd : d ≤ 17) : (upperSlots lanes d).testBit (index l j) = decide (d ≤ j) := by
  have small : 2^d-1 < 2^17 :=
    (Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) hd)
  have indexSmall : index l j < 17*lanes := by dsimp [index]; omega
  simp only [upperSlots, diff_testBit, Nat.testBit_two_pow_sub_one,
    tile_bit small lanes l j hj, indexSmall, hl, decide_true, Bool.true_and]
  by_cases top : d ≤ j
  · simp [top, Nat.not_lt.mpr top]
  · simp [top, Nat.lt_of_not_ge top]

def joinPlane (lanes width lo hi : ℕ) : ℕ :=
  lo ||| ((hi <<< width) &&& upperSlots lanes width)




def joinPacked (lanes width : ℕ) (lo hi : State) : State :=
  let both := joinPlane lanes width
  ⟨both lo.b0 hi.b0,both lo.b1 hi.b1,both lo.b2 hi.b2,both lo.b3 hi.b3,
    both lo.occupied hi.occupied⟩

theorem joinPlane_bit {lanes width l j : ℕ} (hl : l < lanes) (hj : j < 17)
    (hd : width ≤ 17) (lo hi : ℕ) :
    (joinPlane lanes width lo hi).testBit (index l j) =
      (lo.testBit (index l j) ||
        if width ≤ j then hi.testBit (index l (j-width)) else false) := by
  simp only [joinPlane, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    upperSlots_bit hl hj hd]
  by_cases low : width ≤ j
  · have idx : index l j-width = index l (j-width) := by dsimp [index]; omega
    have hiIdx : width ≤ index l j := by dsimp [index]; omega
    simp [low,hiIdx,idx]
  · simp [low]

theorem joinPacked_dense {lanes width l : ℕ} (hl : l < lanes)
    {lo hi : State} {tail head : List ℕ}
    (rlo : Dense lo l tail) (rhi : Dense hi l head)
    (tailLen : tail.length = width) (fit : width + head.length ≤ 17) :
    Dense (joinPacked lanes width lo hi) l (tail ++ head) := by
  refine ⟨by simpa [tailLen] using fit, fun j hj => ?_⟩
  have d : width ≤ 17 := by omega
  have bit := joinPlane_bit hl hj d
  change _ = ((tail++head)[j]?).isSome ∧ _ = ((tail++head)[j]?).getD 0
  rw [List.getElem?_append]
  by_cases isLow : j < width
  · have target : j < tail.length := by omega
    have below : ¬width≤j := by omega
    rw [if_pos target]
    simpa only [joinPacked, State.digit, bit, if_neg below, Bool.or_false] using rlo.2 j hj
  · have ht : tail.length ≤ j := by omega
    have hh : j-width <17 := by omega
    have hz : tail[j]? = none := List.getElem?_eq_none_iff.mpr ht
    obtain ⟨occ,val⟩ := rlo.2 j hj
    have oz : lo.occupied.testBit (index l j) = false := by
      simpa only [hz,Option.isSome_none] using occ
    have dz : lo.digit (index l j) = 0 := by
      simpa only [hz,Option.getD_none] using val
    unfold State.digit at dz
    obtain ⟨a,b,c,e⟩ := nibble_zero _ _ _ _ dz
    rw [if_neg (Nat.not_lt.mpr ht), tailLen]
    simpa only [joinPacked, State.digit, bit, if_pos (Nat.le_of_not_gt isLow),
      oz, a,b,c,e,Bool.false_or] using rhi.2 (j-width) hh

end SinglePass.Packed
namespace SinglePass.Packed

end SinglePass.Packed
namespace SinglePass.Packed

open SinglePass.Packed


def forceNat (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] theorem forceNat_eq (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

def forceState (s : State) (k : State → α) : α :=
  forceNat s.b0 fun b0 => forceNat s.b1 fun b1 => forceNat s.b2 fun b2 =>
    forceNat s.b3 fun b3 => forceNat s.occupied fun o => k ⟨b0,b1,b2,b3,o⟩

@[simp] theorem forceState_eq (s : State) (k : State → α) : forceState s k = k s := by
  cases s
  simp [forceState]

private def prefixParity (cells : ℕ) (gaps : ℕ) :=
  forceNat (gaps ^^^ ((gaps &&& (65535*cells)) <<< 1)) fun a =>
  forceNat (a ^^^ ((a &&& (32767*cells)) <<< 2)) fun b =>
  forceNat (b ^^^ ((b &&& (8191*cells)) <<< 4)) fun c =>
  forceNat (c ^^^ ((c &&& (511*cells)) <<< 8)) fun d =>
  d ^^^ ((d &&& cells) <<< 16)

private def suggestStages (cells : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0,_,_,_ => []
  | k+1,shift,occ,gaps =>
    if diff occ ((occ <<< 1) ||| cells) = 0 then [] else
    forceNat (prefixParity cells gaps) fun parity =>
    forceNat (parity &&& occ) fun moved =>
    moved :: (forceNat (moveBits shift moved occ) fun next =>
      forceNat (diff gaps parity) fun gap => suggestStages cells k (2*shift) next gap)

def hackerHints (lanes : ℕ) (s : State) : List ℕ :=
  forceNat (column lanes 0) fun cells =>
    suggestStages cells 5 1 s.occupied (diff (131070*cells) (s.occupied <<< 1))

def strictMoves (lanes : Nat) : List Nat → Nat → State → Option State
  | [], _, s => some s
  | hint :: rest, j, s =>
    if j < 5 then
      forceNat hint fun h =>
        (tryMove lanes j s h).bind fun next => forceState next (strictMoves lanes rest (j+1))
    else none

theorem strictMoves_eq (lanes : Nat) (hints : List Nat) (j : Nat) (s : State) :
    strictMoves lanes hints j s = checkedMoves lanes hints j s := by
  induction hints generalizing j s with
  | nil => rfl
  | cons a rest ih => simp only [strictMoves, checkedMoves, forceNat_eq, forceState_eq, ih]

def strictPass (lanes : Nat) (hints : State → List Nat) (s : State) : Option State :=
  forceNat (deleted lanes s) fun mask => forceState (eraseMask s mask) fun sparse =>
    (strictMoves lanes (hints sparse) 0 sparse).bind fun done =>
      if densityCheck lanes done then some done else none

theorem strictPass_eq (lanes : Nat) (hints : State → List Nat) (s : State) :
    strictPass lanes hints s = passChecked lanes hints s := by
  simp only [strictPass, forceNat_eq, forceState_eq, strictMoves_eq, passChecked, checkedCompact]

end SinglePass.Packed
namespace SinglePass.Packed
open SinglePass.Packed
def mergePlane (width lo hi : Nat) : Nat :=
  (lo % 2^(17*width)) ||| (hi <<< (17*width))

private def merge (width : Nat) (lo hi : State) : State :=
  ⟨mergePlane width lo.b0 hi.b0, mergePlane width lo.b1 hi.b1,
    mergePlane width lo.b2 hi.b2, mergePlane width lo.b3 hi.b3,
    mergePlane width lo.occupied hi.occupied⟩

theorem mergePlane_bit (width lo hi l j : Nat) (hj : j < 17) :
    (mergePlane width lo hi).testBit (index l j) =
      if l < width then lo.testBit (index l j) else hi.testBit (index (l-width) j) := by
  unfold mergePlane
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases side : l<width
  · have low : index l j < 17*width := by dsimp [index]; omega
    have high : ¬index l j ≥ 17*width := by omega
    simp [side,low,high]
  · have low : ¬index l j < 17*width := by dsimp [index]; omega
    have high : index l j ≥ 17*width := by omega
    have eq : index l j-17*width = index (l-width) j := by dsimp [index]; omega
    simp [side,low,high,eq]

private theorem merge_low {width l : Nat} (side : l<width) {lo hi : State} {w : List Nat}
    (r : Dense lo l w) : Dense (merge width lo hi) l w := by
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [merge,State.digit,mergePlane_bit _ _ _ _ _ hj,if_pos side] using r.2 j hj

private theorem merge_high {width l : Nat} (side : width≤l) {lo hi : State} {w : List Nat}
    (r : Dense hi (l-width) w) : Dense (merge width lo hi) l w := by
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [merge,State.digit,mergePlane_bit _ _ _ _ _ hj,if_neg (Nat.not_lt.mpr side)]
    using r.2 j hj

private def repeatPlane (lanes x : Nat) : Nat := tile lanes (x % 2^17)

private def repeatLane (lanes : Nat) (s : State) : State :=
  ⟨repeatPlane lanes s.b0, repeatPlane lanes s.b1, repeatPlane lanes s.b2,
    repeatPlane lanes s.b3, repeatPlane lanes s.occupied⟩

private theorem repeatPlane_bit {lanes l j : Nat} (hl : l<lanes) (hj : j<17) (x : Nat) :
    (repeatPlane lanes x).testBit (index l j) = x.testBit j := by
  unfold repeatPlane
  rw [tile_bit (Nat.mod_lt _ (by decide)) _ _ _ hj,Nat.testBit_mod_two_pow]
  simp [hl,hj]

private theorem repeatLane_dense {lanes l : Nat} (hl : l<lanes) {s : State} {w : List Nat}
    (r : Dense s 0 w) : Dense (repeatLane lanes s) l w := by
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [repeatLane, State.digit, repeatPlane_bit hl hj, index, Nat.mul_zero, Nat.zero_add]
    using r.2 j hj

private def empty : State := ⟨0,0,0,0,0⟩

private theorem pad_append {width lo digit : Nat} (low : lo < 10^width) (hd : digit < 10) :
    padDigits width lo ++ [digit] = padDigits (width+1) (10^width*digit+lo) := by
  by_cases z : digit = 0
  · subst digit
    simp only [Nat.mul_zero, Nat.zero_add]
    have len := (Nat.digits_length_le_iff (by decide : 1<10) lo).2 low
    have eq : width + 1 - (Nat.digits 10 lo).length = (width-(Nat.digits 10 lo).length)+1 := by omega
    simp only [padDigits, eq, List.replicate_succ', List.append_assoc]
  · have positive : 0 < digit := by omega
    have hl : Nat.digits 10 digit = [digit] := Nat.digits_of_lt 10 digit (by omega) hd
    have rep := digits_joined positive low
    rw [hl] at rep
    have len : (Nat.digits 10 (10^width*digit+lo)).length = width+1 := by
      rw [← rep, List.length_append, padDigits_length low]
      rfl
    simpa only [padDigits, len, Nat.sub_self, List.replicate_zero, List.append_nil] using rep

private def groups (width : Nat) (tail : State) : Nat → State
  | 0 => empty
  | digit+1 =>
    let lanes := 10^width
    forceState (groups width tail digit) fun prior =>
      merge (lanes*digit) prior (joinPacked lanes width tail (repeatLane lanes (pack [[digit]])))

private theorem groups_dense {width : Nat} (fit : width < 17) {s : State}
    (tail : ∀ lo < 10^width, Dense s lo (padDigits width lo))
    {k l : Nat} (kd : k ≤ 10) (hl : l < 10^width*k) :
    Dense (groups width s k) l (padDigits (width+1) l) := by
  induction k generalizing l with
  | zero => simp at hl
  | succ k ih =>
    simp only [groups, forceState_eq]
    by_cases low : l < 10^width*k
    · exact merge_low low (ih (by omega) low)
    · have high : 10^width*k ≤ l := Nat.le_of_not_gt low
      have sub : l - 10^width*k < 10^width := by rw [Nat.mul_succ] at hl; omega
      have small : k < 10 := by omega
      have head : Dense (pack [[k]]) 0 [k] :=
        pack_dense (by simp) (by simpa) (by simp)
      have r := joinPacked_dense sub (tail _ sub) (repeatLane_dense sub head)
        (padDigits_length sub) (by simpa using fit)
      rw [pad_append sub small, Nat.add_sub_cancel' high] at r
      exact merge_high high r

def packDecimal : Nat → State
  | 0 => empty
  | width+1 => forceState (packDecimal width) fun fixed => groups width fixed 10

theorem packDecimal_dense {width : Nat} (fit : width ≤ 17) {l : Nat}
    (hl : l < 10^width) : Dense (packDecimal width) l (padDigits width l) := by
  induction width generalizing l with
  | zero =>
    have z : l = 0 := by simpa using (Nat.eq_zero_of_le_zero (by simpa using Nat.le_of_lt_succ hl))
    subst l
    refine ⟨by simp [padDigits], fun j _ => ?_⟩
    simp [packDecimal, empty, padDigits, State.digit, nibble]
  | succ width ih =>
    simp only [packDecimal, forceState_eq]
    exact groups_dense (by omega) (fun _ h => ih (by omega) h) (by decide)
      (by simpa only [Nat.pow_succ] using hl)

end SinglePass.Packed
namespace SinglePass.Packed
open OMA.S_oeis_a306384
def blockState (width high : ℕ) : State :=
  let lanes := 10^width
  joinPacked lanes width (packDecimal width) (repeatLane lanes (pack [Nat.digits 10 high]))

theorem block_dense {w hi l : ℕ} (pos : 0 < hi) (fit : w+(Nat.digits 10 hi).length ≤ 17)
    (low : l < 10^w) : Dense (blockState w hi) l (Nat.digits 10 (10^w*hi+l)) := by
  let digits := Nat.digits 10 hi
  have one : Dense (pack [digits]) 0 digits :=
    pack_dense (by simp [digits]; omega) (by simp [digits]; exact fun x h => Nat.digits_lt_base (by decide : 2 ≤ 10) h) (by simp)
  have joined := joinPacked_dense low (packDecimal_dense (by omega) low) (repeatLane_dense low one)
    (padDigits_length low) fit
  rwa [digits_joined pos low] at joined

def fastStep (lanes : ℕ) (s : State) : Option State :=
  (twice lanes s).bind fun d => forceState d fun dd => strictPass lanes (hackerHints lanes) dd

theorem fastStep_rep {lanes lane n : ℕ} {s out : State} (hl : lane < lanes)
    (rep : RepresentsNat s lane n) (ok : fastStep lanes s = some out) :
    RepresentsNat out lane (f n) := by
  obtain ⟨w,dense,valid,rfl⟩ := rep
  cases ht : twice lanes s with
  | none => simp [fastStep,ht] at ok
  | some doubled =>
    simp only [fastStep,ht,Option.bind_some,forceState_eq,strictPass_eq] at ok
    let dw := doubleHeadLE 0 w
    have dv : ∀ d ∈ dw, d < 10 := doubleHeadLE_digits (by decide) valid
    refine ⟨localPass dw,passChecked_dense hl (twice_dense hl dense valid ht) ok,?_,?_⟩
    · intro d hd
      exact dv d ((scan_sublist none none dw).subset hd)
    · rw [pass_canonical_value dw dv,actual_step]
      simp only [dw,doubleHeadLE_value,Nat.add_zero,localPass]

def activeMask (goal active : ℕ) (s : State) : ℕ := active &&& (s.occupied >>> goal)
theorem activeMask_bit {s : State} {l goal : ℕ} {w : List ℕ}
    (hgoal : goal < 17) (r : Dense s l w) (active : ℕ) :
    (activeMask goal active s).testBit (index l 0) =
      (active.testBit (index l 0) && decide (goal < w.length)) := by
  unfold activeMask
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have eq : goal + index l 0 = index l goal := by dsimp [index]; omega
  rw [eq, (r.2 goal hgoal).1, slotOcc]

private def fastSpread : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x => forceNat (fastSpread k x) fun p => p ||| (p <<< 2^k)
private theorem fastSpread_eq (k x : ℕ) : fastSpread k x = spread k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [fastSpread,spread,forceNat_eq,ih]

private def cachedMoves (cells clipMask : ℕ) : List ℕ → ℕ → State → Option State
  | [],_,s => some s
  | h::hs,j,s =>
    if j<5 then
      forceNat (h &&& clipMask) fun mv =>
      let k := 2^j
      if (diff mv s.occupied == 0) && ((mv &&& ((2^k-1)*cells)) == 0) &&
          ((mv &&& (fastSpread j (diff s.occupied mv) <<< 1)) == 0)
      then forceState (moveState k mv s) (cachedMoves cells clipMask hs (j+1))
      else none
    else none
private theorem cachedMoves_eq (lanes : ℕ) (hs : List ℕ) (j : ℕ) (s : State) :
    cachedMoves (column lanes 0) (2^(17*lanes)-1) hs j s = strictMoves lanes hs j s := by
  induction hs generalizing j s with
  | nil => rfl
  | cons h hs ih =>
    simp only [strictMoves,cachedMoves,forceNat_eq,tryMove,clip,safeMove,fastSpread_eq,column,tile,
      pow_zero,one_mul]
    by_cases hj : j<5 <;> simp only [hj,if_true,if_false]
    split <;> rename_i guard <;> simp only [guard,Bool.false_eq_true,if_true,if_false,Option.bind_some,Option.bind_none,forceState_eq]
    simpa only [column,tile,pow_zero,one_mul] using ih (j+1) (moveState (2^j) (h &&& (2^(17*lanes)-1)) s)

private def preparedStep (cells mask : ℕ) (s : State) : Option State :=
  forceNat (carry s) fun c =>
  if c &&& (65536*cells) = 0 then
    forceNat (diff (c <<< 1) cells) fun e =>
    forceState ⟨e,s.b0 ^^^ c,s.b1 ^^^ diff c s.b0,s.b2 ^^^ ((s.b0 ||| s.b1) &&& c),s.occupied ||| e⟩ fun d =>
    forceNat (diff (d.occupied &&& (d.occupied >>> 1) &&& (65535*cells))
      ((d.b0 ^^^ (d.b0 >>> 1)) ||| (d.b1 ^^^ (d.b1 >>> 1)) |||
       (d.b2 ^^^ (d.b2 >>> 1)) ||| (d.b3 ^^^ (d.b3 >>> 1)))) fun adjacent =>
    forceState (eraseMask d (adjacent ||| (adjacent <<< 1))) fun sp =>
    let hints := suggestStages cells 5 1 sp.occupied (diff (131070*cells) (sp.occupied <<< 1))
    (cachedMoves cells mask hints 0 sp).bind fun final =>
      if diff final.occupied ((final.occupied <<< 1) ||| cells) == 0 then some final else none
  else none

private theorem preparedStep_eq (n : ℕ) (s : State) :
    preparedStep (column n 0) (2^(17*n)-1) s = fastStep n s := by
  have t (p : ℕ) : tile n p = p*(column n 0) := by simp [tile,column]
  simp only [preparedStep,fastStep,twice,overflow,show column n 16=65536*column n 0 from t 65536,
    doubled,incoming,strictPass,hackerHints,densityCheck,deleted,matchRight,rightMask,t (2^16-1),
    forceNat_eq,forceState_eq,cachedMoves_eq]
  split <;> rfl

private def visitPrepared (cells mask goal : ℕ) : ℕ → ℕ → State → Bool
  | 0,active,s => activeMask goal active s == 0
  | fuel+1,active,s =>
    forceNat (activeMask goal active s) fun live =>
      if live=0 then true else
      match preparedStep cells mask s with
      | none => false
      | some out => forceState out (visitPrepared cells mask goal fuel live)

def batchVisit (lanes goal fuel active : ℕ) (s : State) : Bool :=
  forceNat (column lanes 0) fun cells => forceNat (2^(17*lanes)-1) fun mask =>
    visitPrepared cells mask goal fuel active s

theorem batchVisit_zero (lanes goal active : ℕ) (s : State) :
    batchVisit lanes goal 0 active s = (activeMask goal active s == 0) := by
  simp [batchVisit,visitPrepared]

theorem batchVisit_succ (lanes goal fuel active : ℕ) (s : State) :
    batchVisit lanes goal (fuel+1) active s =
    (if activeMask goal active s = 0 then true else
      match fastStep lanes s with
      | none => false
      | some out => batchVisit lanes goal fuel (activeMask goal active s) out) := by
  simp only [batchVisit,forceNat_eq,visitPrepared,preparedStep_eq,forceState_eq]
theorem batchVisit_sound {lanes goal lane : ℕ} (hl : lane < lanes) (hg : goal < 17)
    (fuel : ℕ) {active n : ℕ} {s : State} (on : active.testBit (index lane 0) = true)
    (rep : RepresentsNat s lane n) (ok : batchVisit lanes goal fuel active s = true) :
    ∃ k : ℕ, f^[k] n < 10^goal := by
  obtain ⟨w,r,valid,eq⟩ := rep
  by_cases small : w.length ≤ goal
  · have pre := (canonical_prefix w valid).length_le
    rw [eq] at pre
    exact ⟨0,(Nat.digits_length_le_iff (by decide : 1 < 10) n).1 (pre.trans small)⟩
  have live := activeMask_bit hg r active
  simp only [on,Bool.true_and,decide_eq_true (Nat.lt_of_not_ge small)] at live
  have nz : activeMask goal active s ≠ 0 := by intro z; simp [z] at live
  induction fuel generalizing active n s w with
  | zero => simp [batchVisit_zero,nz] at ok
  | succ k ih =>
    simp only [batchVisit_succ,if_neg nz] at ok
    cases step : fastStep lanes s with
    | none => simp [step] at ok
    | some out =>
      simp only [step,forceState_eq] at ok
      obtain ⟨v,dense,dv,ev⟩ := fastStep_rep hl ⟨w,r,valid,eq⟩ step
      by_cases sv : v.length ≤ goal
      · have pre := (canonical_prefix v dv).length_le
        rw [ev] at pre
        exact ⟨1,by simpa using (Nat.digits_length_le_iff (by decide : 1 < 10) (f n)).1 (pre.trans sv)⟩
      have next := activeMask_bit hg dense (activeMask goal active s)
      simp only [live,Bool.true_and,decide_eq_true (Nat.lt_of_not_ge sv)] at next
      have ne : activeMask goal (activeMask goal active s) out ≠ 0 := by intro z; simp [z] at next
      obtain ⟨j,hj⟩ := ih live ok v dense dv ev sv next ne
      exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hj⟩

def checkBlock (w hi goal fuel : ℕ) : Bool :=
  forceState (blockState w hi) (batchVisit (10^w) goal fuel (column (10^w) 0))
end SinglePass.Packed

namespace SinglePass.Packed
open OMA.S_oeis_a306384

theorem block_reaches {w hi goal fuel l : ℕ} (pos : 0 < hi) (fit : w+(Nat.digits 10 hi).length ≤ 17)
    (low : l < 10^w) (hg : goal < 17) (ok : checkBlock w hi goal fuel = true) :
    ∃ k : ℕ, f^[k] (10^w*hi+l) < 10^goal := by
  simp only [checkBlock,forceState_eq] at ok
  have rep := block_dense pos fit low
  exact batchVisit_sound low hg fuel (by simpa only [decide_eq_true low,decide_true,Bool.true_and] using (column_bit (lanes:=10^w) (l:=l) (j:=0) (k:=0) (by decide) (by decide)))
    ⟨_,rep,fun a ha => Nat.digits_lt_base (by decide : 2 ≤ 10) ha,Nat.ofDigits_digits _ _⟩ ok

def reachesTarget : ℕ → ℕ → Bool
  | 0,n => n == 0 || n == 1 || n == 5
  | k+1,n => n == 0 || n == 1 || n == 5 || reachesTarget k (f n)

theorem reachesTarget_sound (k n : ℕ) (e : reachesTarget k n = true) : hits n := by
  induction k generalizing n with
  | zero =>
    exact ⟨0,by simpa [reachesTarget,or_assoc] using e⟩
  | succ k ih =>
    simp only [reachesTarget,Bool.or_eq_true,beq_iff_eq] at e
    rcases e with base | rec
    · exact ⟨0,by simpa [or_assoc] using base⟩
    · obtain ⟨j,hj⟩ := ih _ rec
      exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hj⟩

theorem small_ten (n : ℕ) (hn : n < 10) : hits n := by
  apply reachesTarget_sound 200
  interval_cases n <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_1_1 : (checkBlock 1 1 1 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_1_2 : PLift (checkBlock 1 2 1 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_1_3 : (checkBlock 1 3 1 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_1_4 : PLift (checkBlock 1 4 1 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_1_5 : (checkBlock 1 5 1 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_1_6 : PLift (checkBlock 1 6 1 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_1_7 : (checkBlock 1 7 1 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_1_8 : PLift (checkBlock 1 8 1 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_1_9 : (checkBlock 1 9 1 150 = true) := by decide +kernel
theorem cover_1 (i : ℕ) (lo : 1 ≤ i) (hi : i < 10) : checkBlock 1 i 1 150 = true := by
  have H : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1_1
  · exact block_1_2.down
  · exact block_1_3
  · exact block_1_4.down
  · exact block_1_5
  · exact block_1_6.down
  · exact block_1_7
  · exact block_1_8.down
  · exact block_1_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_2_1 : PLift (checkBlock 2 1 2 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_2_2 : (checkBlock 2 2 2 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_2_3 : PLift (checkBlock 2 3 2 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_2_4 : (checkBlock 2 4 2 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_2_5 : PLift (checkBlock 2 5 2 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_2_6 : (checkBlock 2 6 2 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_2_7 : PLift (checkBlock 2 7 2 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_2_8 : (checkBlock 2 8 2 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_2_9 : PLift (checkBlock 2 9 2 150 = true) := ⟨by decide +kernel⟩
theorem cover_2 (i : ℕ) (lo : 1 ≤ i) (hi : i < 10) : checkBlock 2 i 2 150 = true := by
  have H : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2_1.down
  · exact block_2_2
  · exact block_2_3.down
  · exact block_2_4
  · exact block_2_5.down
  · exact block_2_6
  · exact block_2_7.down
  · exact block_2_8
  · exact block_2_9.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_3_1 : (checkBlock 3 1 3 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_3_2 : PLift (checkBlock 3 2 3 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_3_3 : (checkBlock 3 3 3 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_3_4 : PLift (checkBlock 3 4 3 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_3_5 : (checkBlock 3 5 3 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_3_6 : PLift (checkBlock 3 6 3 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_3_7 : (checkBlock 3 7 3 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_3_8 : PLift (checkBlock 3 8 3 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_3_9 : (checkBlock 3 9 3 150 = true) := by decide +kernel
theorem cover_3 (i : ℕ) (lo : 1 ≤ i) (hi : i < 10) : checkBlock 3 i 3 150 = true := by
  have H : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3_1
  · exact block_3_2.down
  · exact block_3_3
  · exact block_3_4.down
  · exact block_3_5
  · exact block_3_6.down
  · exact block_3_7
  · exact block_3_8.down
  · exact block_3_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_4_1 : PLift (checkBlock 4 1 4 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_4_2 : (checkBlock 4 2 4 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_4_3 : PLift (checkBlock 4 3 4 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_4_4 : (checkBlock 4 4 4 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_4_5 : PLift (checkBlock 4 5 4 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_4_6 : (checkBlock 4 6 4 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_4_7 : PLift (checkBlock 4 7 4 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_4_8 : (checkBlock 4 8 4 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_4_9 : PLift (checkBlock 4 9 4 150 = true) := ⟨by decide +kernel⟩
theorem cover_4 (i : ℕ) (lo : 1 ≤ i) (hi : i < 10) : checkBlock 4 i 4 150 = true := by
  have H : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4_1.down
  · exact block_4_2
  · exact block_4_3.down
  · exact block_4_4
  · exact block_4_5.down
  · exact block_4_6
  · exact block_4_7.down
  · exact block_4_8
  · exact block_4_9.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_10 : (checkBlock 4 10 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_11 : PLift (checkBlock 4 11 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_12 : (checkBlock 4 12 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_13 : PLift (checkBlock 4 13 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_14 : (checkBlock 4 14 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_15 : PLift (checkBlock 4 15 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_16 : (checkBlock 4 16 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_17 : PLift (checkBlock 4 17 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_18 : (checkBlock 4 18 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_19 : PLift (checkBlock 4 19 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_20 : (checkBlock 4 20 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_21 : PLift (checkBlock 4 21 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_22 : (checkBlock 4 22 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_23 : PLift (checkBlock 4 23 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_24 : (checkBlock 4 24 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_25 : PLift (checkBlock 4 25 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_26 : (checkBlock 4 26 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_27 : PLift (checkBlock 4 27 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_28 : (checkBlock 4 28 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_29 : PLift (checkBlock 4 29 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_30 : (checkBlock 4 30 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_31 : PLift (checkBlock 4 31 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_32 : (checkBlock 4 32 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_33 : PLift (checkBlock 4 33 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_34 : (checkBlock 4 34 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_35 : PLift (checkBlock 4 35 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_36 : (checkBlock 4 36 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_37 : PLift (checkBlock 4 37 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_38 : (checkBlock 4 38 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_39 : PLift (checkBlock 4 39 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_40 : (checkBlock 4 40 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_41 : PLift (checkBlock 4 41 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_42 : (checkBlock 4 42 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_43 : PLift (checkBlock 4 43 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_44 : (checkBlock 4 44 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_45 : PLift (checkBlock 4 45 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_46 : (checkBlock 4 46 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_47 : PLift (checkBlock 4 47 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_48 : (checkBlock 4 48 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_49 : PLift (checkBlock 4 49 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_50 : (checkBlock 4 50 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_51 : PLift (checkBlock 4 51 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_52 : (checkBlock 4 52 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_53 : PLift (checkBlock 4 53 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_54 : (checkBlock 4 54 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_55 : PLift (checkBlock 4 55 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_56 : (checkBlock 4 56 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_57 : PLift (checkBlock 4 57 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_58 : (checkBlock 4 58 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_59 : PLift (checkBlock 4 59 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_60 : (checkBlock 4 60 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_61 : PLift (checkBlock 4 61 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_62 : (checkBlock 4 62 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_63 : PLift (checkBlock 4 63 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_64 : (checkBlock 4 64 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_65 : PLift (checkBlock 4 65 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_66 : (checkBlock 4 66 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_67 : PLift (checkBlock 4 67 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_68 : (checkBlock 4 68 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_69 : PLift (checkBlock 4 69 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_70 : (checkBlock 4 70 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_71 : PLift (checkBlock 4 71 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_72 : (checkBlock 4 72 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_73 : PLift (checkBlock 4 73 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_74 : (checkBlock 4 74 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_75 : PLift (checkBlock 4 75 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_76 : (checkBlock 4 76 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_77 : PLift (checkBlock 4 77 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_78 : (checkBlock 4 78 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_79 : PLift (checkBlock 4 79 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_80 : (checkBlock 4 80 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_81 : PLift (checkBlock 4 81 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_82 : (checkBlock 4 82 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_83 : PLift (checkBlock 4 83 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_84 : (checkBlock 4 84 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_85 : PLift (checkBlock 4 85 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_86 : (checkBlock 4 86 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_87 : PLift (checkBlock 4 87 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_88 : (checkBlock 4 88 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_89 : PLift (checkBlock 4 89 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_90 : (checkBlock 4 90 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_91 : PLift (checkBlock 4 91 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_92 : (checkBlock 4 92 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_93 : PLift (checkBlock 4 93 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_94 : (checkBlock 4 94 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_95 : PLift (checkBlock 4 95 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_96 : (checkBlock 4 96 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_97 : PLift (checkBlock 4 97 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_98 : (checkBlock 4 98 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_99 : PLift (checkBlock 4 99 5 150 = true) := ⟨by decide +kernel⟩
theorem cover_5 (i : ℕ) (lo : 10 ≤ i) (hi : i < 100) : checkBlock 4 i 5 150 = true := by
  interval_cases i
  · exact block_5_10
  · exact block_5_11.down
  · exact block_5_12
  · exact block_5_13.down
  · exact block_5_14
  · exact block_5_15.down
  · exact block_5_16
  · exact block_5_17.down
  · exact block_5_18
  · exact block_5_19.down
  · exact block_5_20
  · exact block_5_21.down
  · exact block_5_22
  · exact block_5_23.down
  · exact block_5_24
  · exact block_5_25.down
  · exact block_5_26
  · exact block_5_27.down
  · exact block_5_28
  · exact block_5_29.down
  · exact block_5_30
  · exact block_5_31.down
  · exact block_5_32
  · exact block_5_33.down
  · exact block_5_34
  · exact block_5_35.down
  · exact block_5_36
  · exact block_5_37.down
  · exact block_5_38
  · exact block_5_39.down
  · exact block_5_40
  · exact block_5_41.down
  · exact block_5_42
  · exact block_5_43.down
  · exact block_5_44
  · exact block_5_45.down
  · exact block_5_46
  · exact block_5_47.down
  · exact block_5_48
  · exact block_5_49.down
  · exact block_5_50
  · exact block_5_51.down
  · exact block_5_52
  · exact block_5_53.down
  · exact block_5_54
  · exact block_5_55.down
  · exact block_5_56
  · exact block_5_57.down
  · exact block_5_58
  · exact block_5_59.down
  · exact block_5_60
  · exact block_5_61.down
  · exact block_5_62
  · exact block_5_63.down
  · exact block_5_64
  · exact block_5_65.down
  · exact block_5_66
  · exact block_5_67.down
  · exact block_5_68
  · exact block_5_69.down
  · exact block_5_70
  · exact block_5_71.down
  · exact block_5_72
  · exact block_5_73.down
  · exact block_5_74
  · exact block_5_75.down
  · exact block_5_76
  · exact block_5_77.down
  · exact block_5_78
  · exact block_5_79.down
  · exact block_5_80
  · exact block_5_81.down
  · exact block_5_82
  · exact block_5_83.down
  · exact block_5_84
  · exact block_5_85.down
  · exact block_5_86
  · exact block_5_87.down
  · exact block_5_88
  · exact block_5_89.down
  · exact block_5_90
  · exact block_5_91.down
  · exact block_5_92
  · exact block_5_93.down
  · exact block_5_94
  · exact block_5_95.down
  · exact block_5_96
  · exact block_5_97.down
  · exact block_5_98
  · exact block_5_99.down

theorem from_block_range {width goal fuel n : ℕ} (hg : goal < 17)
    (hw : width ≤ goal) (pos : 10^goal ≤ n) (top : n < 10^(goal+1))
    (check : ∀ i, 10^(goal-width) ≤ i → i < 10^(goal+1-width) → checkBlock width i goal fuel = true) :
    ∃ k : ℕ, f^[k] n < 10^goal := by
  let hi := n/10^width
  let lo := n%10^width
  have den : 0 < 10^width := by positivity
  have loBound : lo < 10^width := Nat.mod_lt _ den
  have eq : 10^width*hi+lo = n := Nat.div_add_mod _ _
  have smaller : 10^(goal-width) ≤ hi := by
    apply (Nat.le_div_iff_mul_le den).2
    simpa [←pow_add,Nat.sub_add_cancel hw] using pos
  have larger : hi < 10^(goal+1-width) := by
    apply (Nat.div_lt_iff_lt_mul den).2
    simpa [←pow_add,Nat.sub_add_cancel (by omega : width ≤ goal+1)] using top
  have sz := (Nat.digits_length_le_iff (by decide : 1 < 10) hi).2 larger
  obtain ⟨k,h⟩ := block_reaches (show 0<hi from lt_of_lt_of_le (by positivity : 0 < 10^(goal-width)) smaller)
    (show width+(Nat.digits 10 hi).length ≤ 17 by omega) loBound hg (check hi smaller larger)
  exact ⟨k,by simpa only [eq] using h⟩

theorem small_million (n : ℕ) (bound : n < 1000000) : hits n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 10
    · exact small_ten n small
    by_cases d1 : n < 100
    · obtain ⟨j,hj⟩ := from_block_range (n:=n) (width:=1) (goal:=1) (by decide) (by decide) (by omega) d1 cover_1
      obtain ⟨k,hk⟩ := ih (f^[j] n) (by omega) (by omega)
      exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hk⟩
    by_cases d2 : n < 1000
    · obtain ⟨j,hj⟩ := from_block_range (n:=n) (width:=2) (goal:=2) (by decide) (by decide) (by omega) d2 cover_2
      obtain ⟨k,hk⟩ := ih (f^[j] n) (by omega) (by omega)
      exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hk⟩
    by_cases d3 : n < 10000
    · obtain ⟨j,hj⟩ := from_block_range (n:=n) (width:=3) (goal:=3) (by decide) (by decide) (by omega) d3 cover_3
      obtain ⟨k,hk⟩ := ih (f^[j] n) (by omega) (by omega)
      exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hk⟩
    by_cases d4 : n < 100000
    · obtain ⟨j,hj⟩ := from_block_range (n:=n) (width:=4) (goal:=4) (by decide) (by decide) (by omega) d4 cover_4
      obtain ⟨k,hk⟩ := ih (f^[j] n) (by omega) (by omega)
      exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hk⟩
    have d5 : n < 1000000 := bound
    obtain ⟨j,hj⟩ := from_block_range (n:=n) (width:=4) (goal:=5) (by decide) (by decide) (by omega) d5 cover_5
    obtain ⟨k,hk⟩ := ih (f^[j] n) (by omega) (by omega)
    exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hk⟩
end SinglePass.Packed

namespace SinglePass
open OMA.S_oeis_a306384

def paths (t : Table) : ℕ → ℕ → List (List ℕ)
  | fuel, node => if node < t.offset then [[]] else match fuel with
    | 0 => []
    | k+1 => (List.range 10).flatMap (fun d => (paths t k (child t node d)).map (d::·))

def fullPaths (t : Table) (k : ℕ) (front : Bool) : List (List ℕ) :=
  ((List.range 10).filter (fun d => !front || d != 0)).flatMap
    (fun d => (paths t k (child t t.root d)).map (d::·))

theorem authenticated_path {t : Table} {front : Bool} {k node : ℕ} {rev : List ℕ}
    (ok : validateAt t front k node rev = true) (digits : List ℕ)
    (valid : ∀ a ∈ digits, a < 10) (width : k ≤ digits.length) :
    ∃ word ∈ paths t k node, word <+: digits ∧ word.length ≤ k ∧
      let v := readNode t node word
      v < t.offset ∧ localCheck t front v (rev.reverse ++ word) = true := by
  induction k generalizing node rev digits with
  | zero =>
    by_cases h : node < t.offset
    · exact ⟨[],by simp [paths,h],List.nil_prefix,by simp,h,by simpa [validateAt,h,readNode] using ok⟩
    · simp [validateAt,h] at ok
  | succ k ih =>
    by_cases h : node < t.offset
    · exact ⟨[],by simp [paths,h],List.nil_prefix,by simp,h,by simpa [validateAt,h,readNode] using ok⟩
    · cases digits with
      | nil => simp at width
      | cons d rest =>
        have hd := valid d (by simp)
        rw [validateAt,if_neg h] at ok
        have childOK := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok d (List.mem_range.mpr hd))).2
        obtain ⟨u,mem,pre,sz,leaf,pass⟩ := ih childOK rest (fun a ha => valid a (by simp [ha])) (by simpa using width)
        refine ⟨d::u,?_,?_,by simpa using sz,?_,?_⟩
        · rw [paths,if_neg h]
          exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr hd,List.mem_map.mpr ⟨u,mem,rfl⟩⟩
        · obtain ⟨v,hv⟩ := pre
          exact ⟨v,congrArg (d::·) hv⟩
        · simpa only [readNode,if_neg h] using leaf
        · simpa [readNode,h,List.append_assoc] using pass

theorem concrete_window {t : Table} {front : Bool} {k d : ℕ} (r : List ℕ)
    (root : t.offset ≤ t.root) (headOK : (!front || d != 0) = true) (hd : d < 10)
    (cert : validateAt t front k (child t t.root d) [d] = true)
    (digits : ∀ a ∈ r, a < 10) (long : k ≤ r.length) :
    ∃ u ∈ fullPaths t k front, u <+: d::r ∧ u.length ≤ k+1 ∧
      localCheck t front (worst t (d::r)) u = true := by
  obtain ⟨u,mem,⟨v,eq⟩,sz,leaf,pass⟩ := authenticated_path cert r digits long
  refine ⟨d::u,List.mem_flatMap.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr hd,headOK⟩,List.mem_map.mpr ⟨u,mem,rfl⟩⟩,
    ⟨v,congrArg (d::·) eq⟩,by simpa using sz,?_⟩
  rw [←eq]
  have E : worst t (d::(u++v)) = readNode t (child t t.root d) u := by
    unfold worst
    rw [readNode,if_neg (by omega),read_join,read_leaf t leaf]
    simp [ceiling,leaf]
  simpa only [E,List.reverse_singleton,List.singleton_append] using pass

theorem windows_at (n : ℕ) (nz : n ≠ 0) :
    let w := Nat.digits 10 n
    ∃ h ∈ fullPaths head 5 true, ∃ t ∈ fullPaths tail 8 false,
      h <+: padded w.reverse ∧ t <+: padded w ∧ t.length ≤ 9 ∧
      localCheck head true (worst head (padded w.reverse)) h = true ∧
      localCheck tail false (worst tail (padded w)) t = true := by
  dsimp only
  let w := Nat.digits 10 n
  have digit : ∀ a ∈ w, a < 10 := fun a ha => Nat.digits_lt_base (by decide : 2 ≤ 10) ha
  have dne : w ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr nz
  obtain ⟨d,r,er⟩ := List.exists_cons_of_ne_nil dne
  obtain ⟨a,s,es⟩ := List.exists_cons_of_ne_nil (show w.reverse ≠ [] by simpa using dne)
  have top : a ≠ 0 := by
    have ne := Nat.getLast_digit_ne_zero 10 nz
    change w.getLast _ ≠ 0 at ne
    simpa [List.reverse_eq_iff.mp es] using ne
  have dh := padded_digits _ (fun b hb => digit b (List.mem_reverse.mp hb))
  have dt := padded_digits _ digit
  have eh : padded w.reverse = a::padded s := by simp [padded,es]
  have et : padded w = d::padded r := by simp [padded,er]
  rw [eh] at dh
  rw [et] at dt
  obtain ⟨h,hh,hp,_,hc⟩ := concrete_window (padded s) (by decide : head.offset ≤ head.root)
    (by simpa using top : (!true || a != 0) = true) (dh a (by simp))
    (head_valid a (by omega) (dh a (by simp))) (fun b hb => dh b (by simp [hb])) (by simp [padded])
  obtain ⟨t,th,tp,ts,tc⟩ := concrete_window (padded r) (by decide : tail.offset ≤ tail.root)
    (by simp : (!false || d != 0) = true) (dt d (by simp))
    (tail_valid d (dt d (by simp))) (fun b hb => dt b (by simp [hb])) (by simp [padded])
  exact ⟨h,hh,t,th,eh.symm ▸ hp,et.symm ▸ tp,ts,eh.symm ▸ hc,et.symm ▸ tc⟩

def alternative (n : ℕ) : Prop := hits n ∨ rank (f n) < rank n

def NearHead (p : List ℕ) : Prop :=
  ∃ h ∈ fullPaths head 5 true, p <+: h ∨ ∃ d < 10, p = h ++ [d]

theorem short_domain
    (tails : ∀ t ∈ fullPaths tail 8 false, ∀ k ≤ t.length, alternative (Nat.ofDigits 10 (t.take k)))
    (boxes : ∀ p, NearHead p → ∀ t ∈ fullPaths tail 8 false,
      7 ≤ p.length + t.length → p.length + t.length ≤ 16 →
      alternative (Nat.ofDigits 10 (t ++ p.reverse)))
    (n : ℕ) : hits n := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    by_cases sm : n < 1000000
    · exact Packed.small_million n sm
    suffices good : alternative n by
      obtain done | less := good
      · exact done
      · obtain ⟨j,hj⟩ := ih (f n) less
        exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hj⟩
    let w := Nat.digits 10 n
    have len : 7 ≤ w.length := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 (by omega)
    by_cases lg : 17 ≤ w.length
    · exact Or.inr (large_descent n lg)
    obtain ⟨h,hh,t,th,hp,tp,tw,hc,tc⟩ := windows_at n (by omega)
    have value : Nat.ofDigits 10 w = n := Nat.ofDigits_digits _ _
    have wp : w <+: padded w := List.prefix_append _ _
    by_cases st : w.length ≤ t.length
    · have eq := List.prefix_iff_eq_take.mp (List.prefix_of_prefix_length_le wp tp st)
      rw [←value,eq]
      exact tails t th w.length st
    obtain ⟨r,er⟩ := List.prefix_of_prefix_length_le tp wp (by omega)
    have rp : r.reverse <+: padded w.reverse := by
      have q := (show r <:+ w from ⟨t,er⟩).reverse
      exact q.trans (List.prefix_append _ _)
    have wl := congrArg List.length er
    simp only [List.length_append] at wl
    by_cases gap : h.length + 2 ≤ r.length
    · have pre := List.prefix_of_prefix_length_le hp rp (by simp; omega)
      obtain ⟨m,em⟩ := pre
      have dec := congrArg List.reverse em
      simp only [List.reverse_append,List.reverse_reverse] at dec
      have eq : w = t ++ m.reverse ++ h.reverse := by simpa only [List.append_assoc] using er.symm.trans (congrArg (t++·) dec.symm)
      have ml := congrArg List.length em
      simp only [List.length_append,List.length_reverse] at ml
      exact Or.inr (window_descent n h m.reverse t eq (by simp; omega) tw hc tc)
    have near : NearHead r.reverse := by
      refine ⟨h,hh,?_⟩
      by_cases sh : r.length ≤ h.length
      · exact Or.inl (List.prefix_of_prefix_length_le rp hp (by simpa using sh))
      · obtain ⟨z,ez⟩ := List.prefix_of_prefix_length_le hp rp (by simp; omega)
        have zl := congrArg List.length ez
        simp only [List.length_append,List.length_reverse] at zl
        have zlen : z.length = 1 := by omega
        obtain ⟨a,za⟩ := List.length_eq_one_iff.mp zlen
        subst z
        have ar : a ∈ r.reverse := by rw [←ez]; simp
        have aw : a ∈ Nat.digits 10 n := by change a ∈ w; rw [←er]; exact List.mem_append_right _ (List.mem_reverse.mp ar)
        exact Or.inr ⟨a,Nat.digits_lt_base (by decide) aw,ez.symm⟩
    have result := boxes _ near t th (by simp; omega) (by simp; omega)
    simpa only [List.reverse_reverse,er,value] using result
end SinglePass

namespace SinglePass.Packed
open OMA.S_oeis_a306384

def mergeBands (width : ℕ) (lo hi : State) : State :=
  ⟨mergePlane width lo.b0 hi.b0, mergePlane width lo.b1 hi.b1,
    mergePlane width lo.b2 hi.b2, mergePlane width lo.b3 hi.b3,
    mergePlane width lo.occupied hi.occupied⟩

theorem mergeBands_low {width l : ℕ} (side : l<width) {lo hi : State} {w : List ℕ}
    (r : Dense lo l w) : Dense (mergeBands width lo hi) l w := by
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [mergeBands,State.digit,mergePlane_bit _ _ _ _ _ hj,if_pos side] using r.2 j hj

theorem mergeBands_high {width l : ℕ} (side : width≤l) {lo hi : State} {w : List ℕ}
    (r : Dense hi (l-width) w) : Dense (mergeBands width lo hi) l w := by
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [mergeBands,State.digit,mergePlane_bit _ _ _ _ _ hj,if_neg (Nat.not_lt.mpr side)]
    using r.2 j hj

private def packSplit : ℕ → List (List ℕ) → State
  | 0, ws => pack ws
  | fuel+1, ws =>
    if ws.length ≤ 1 then pack ws
    else
      let mid := ws.length/2
      mergeBands mid (packSplit fuel (ws.take mid)) (packSplit fuel (ws.drop mid))

private theorem packSplit_dense (fuel : ℕ) {words : List (List ℕ)}
    (sizes : ∀ w ∈ words, w.length ≤ 17) (digits : ∀ w ∈ words, ∀ a ∈ w, a<10)
    {l : ℕ} (hl : l<words.length) : Dense (packSplit fuel words) l words[l] := by
  induction fuel generalizing words l with
  | zero => exact pack_dense sizes digits hl
  | succ fuel ih =>
    rw [packSplit]
    split
    · exact pack_dense sizes digits hl
    · let mid := words.length/2
      change Dense (mergeBands mid (packSplit fuel (words.take mid))
        (packSplit fuel (words.drop mid))) l words[l]
      have tSubset := (List.take_prefix mid words).sublist.subset
      have dSubset := (List.drop_suffix mid words).sublist.subset
      by_cases h : l < mid
      · have inTake : l < (words.take mid).length := by simp [List.length_take]; omega
        have low := ih (fun w hw => sizes w (tSubset hw))
          (fun w hw => digits w (tSubset hw)) inTake
        apply mergeBands_low h
        simpa only [List.getElem_take] using low
      · have sup : mid≤l := by omega
        have inDrop : (l-mid) < (words.drop mid).length := by simp; omega
        have high := ih (fun w hw => sizes w (dSubset hw))
          (fun w hw => digits w (dSubset hw)) inDrop
        apply mergeBands_high sup
        have eq : mid + (l-mid) = l := by omega
        simpa only [List.getElem_drop,eq] using high



def packBalanced (words : List (List ℕ)) : State :=
  packSplit (words.length.log2+1) words

theorem packBalanced_dense {words : List (List ℕ)}
    (sizes : ∀ w ∈ words, w.length ≤ 17) (digits : ∀ w ∈ words, ∀ a ∈ w, a<10)
    {l : ℕ} (hl : l<words.length) : Dense (packBalanced words) l words[l] :=
  packSplit_dense _ sizes digits hl

def fitWords (words : List (List ℕ)) : Bool := words.all fun w => decide (w.length ≤ 17) && w.all (fun a => decide (a < 10))

def checkWords (words : List (List ℕ)) : Bool :=
  fitWords words && forceState (packBalanced words)
    (batchVisit words.length 6 160 (column words.length 0))

theorem checkWords_sound {words : List (List ℕ)} (yes : checkWords words = true)
    (w : List ℕ) (mem : w ∈ words) : hits (Nat.ofDigits 10 w) := by
  obtain ⟨fits,packed⟩ := Bool.and_eq_true_iff.mp yes
  have good (x : List ℕ) (hx : x ∈ words) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fits x hx)
  obtain ⟨l,hl,eq⟩ := List.mem_iff_getElem.mp mem
  have rep := packBalanced_dense (fun x hx => of_decide_eq_true (good x hx).1)
    (fun x hx a ha => of_decide_eq_true (List.all_eq_true.mp (good x hx).2 a ha)) hl
  rw [eq] at rep
  simp only [forceState_eq] at packed
  have active := column_bit (lanes:=words.length) (l:=l) (j:=0) (k:=0) (by decide) (by decide)
  simp only [decide_eq_true hl,decide_true,Bool.true_and] at active
  have hd := fun a ha => of_decide_eq_true (List.all_eq_true.mp (good w mem).2 a ha)
  obtain ⟨k,hk⟩ := batchVisit_sound hl (by decide : 6<17) 160 active ⟨w,rep,hd,rfl⟩ packed
  obtain ⟨j,hj⟩ := small_million _ hk
  exact ⟨j+k,by simpa only [Function.iterate_add_apply] using hj⟩

end SinglePass.Packed
namespace SinglePass
open OMA.S_oeis_a306384
def tailPair (d e : ℕ) : List (List ℕ) :=
  (paths tail 7 (child tail (child tail tail.root d) e)).map (fun r => d::e::r)

def tailCandidates (d e : ℕ) : List (List ℕ) :=
  (tailPair d e).flatMap fun w => ((List.range (w.length+1)).filter (fun k => decide (7 ≤ k))).map fun k => w.take k

end SinglePass

namespace SinglePass
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin0_0 : (Packed.checkWords (tailCandidates 0 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin0_1 : PLift (Packed.checkWords (tailCandidates 0 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin0_2 : (Packed.checkWords (tailCandidates 0 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin0_3 : PLift (Packed.checkWords (tailCandidates 0 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin0_4 : (Packed.checkWords (tailCandidates 0 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin0_5 : PLift (Packed.checkWords (tailCandidates 0 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin0_6 : (Packed.checkWords (tailCandidates 0 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin0_7 : PLift (Packed.checkWords (tailCandidates 0 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin0_8 : (Packed.checkWords (tailCandidates 0 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin0_9 : PLift (Packed.checkWords (tailCandidates 0 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin0 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 0 e) = true := by
  match e with
  | 0 => exact tailBasin0_0
  | 1 => exact tailBasin0_1.down
  | 2 => exact tailBasin0_2
  | 3 => exact tailBasin0_3.down
  | 4 => exact tailBasin0_4
  | 5 => exact tailBasin0_5.down
  | 6 => exact tailBasin0_6
  | 7 => exact tailBasin0_7.down
  | 8 => exact tailBasin0_8
  | 9 => exact tailBasin0_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin1_0 : (Packed.checkWords (tailCandidates 1 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin1_1 : PLift (Packed.checkWords (tailCandidates 1 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin1_2 : (Packed.checkWords (tailCandidates 1 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin1_3 : PLift (Packed.checkWords (tailCandidates 1 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin1_4 : (Packed.checkWords (tailCandidates 1 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin1_5 : PLift (Packed.checkWords (tailCandidates 1 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin1_6 : (Packed.checkWords (tailCandidates 1 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin1_7 : PLift (Packed.checkWords (tailCandidates 1 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin1_8 : (Packed.checkWords (tailCandidates 1 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin1_9 : PLift (Packed.checkWords (tailCandidates 1 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin1 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 1 e) = true := by
  match e with
  | 0 => exact tailBasin1_0
  | 1 => exact tailBasin1_1.down
  | 2 => exact tailBasin1_2
  | 3 => exact tailBasin1_3.down
  | 4 => exact tailBasin1_4
  | 5 => exact tailBasin1_5.down
  | 6 => exact tailBasin1_6
  | 7 => exact tailBasin1_7.down
  | 8 => exact tailBasin1_8
  | 9 => exact tailBasin1_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin2_0 : (Packed.checkWords (tailCandidates 2 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin2_1 : PLift (Packed.checkWords (tailCandidates 2 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin2_2 : (Packed.checkWords (tailCandidates 2 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin2_3 : PLift (Packed.checkWords (tailCandidates 2 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin2_4 : (Packed.checkWords (tailCandidates 2 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin2_5 : PLift (Packed.checkWords (tailCandidates 2 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin2_6 : (Packed.checkWords (tailCandidates 2 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin2_7 : PLift (Packed.checkWords (tailCandidates 2 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin2_8 : (Packed.checkWords (tailCandidates 2 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin2_9 : PLift (Packed.checkWords (tailCandidates 2 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin2 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 2 e) = true := by
  match e with
  | 0 => exact tailBasin2_0
  | 1 => exact tailBasin2_1.down
  | 2 => exact tailBasin2_2
  | 3 => exact tailBasin2_3.down
  | 4 => exact tailBasin2_4
  | 5 => exact tailBasin2_5.down
  | 6 => exact tailBasin2_6
  | 7 => exact tailBasin2_7.down
  | 8 => exact tailBasin2_8
  | 9 => exact tailBasin2_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin3_0 : (Packed.checkWords (tailCandidates 3 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin3_1 : PLift (Packed.checkWords (tailCandidates 3 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin3_2 : (Packed.checkWords (tailCandidates 3 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin3_3 : PLift (Packed.checkWords (tailCandidates 3 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin3_4 : (Packed.checkWords (tailCandidates 3 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin3_5 : PLift (Packed.checkWords (tailCandidates 3 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin3_6 : (Packed.checkWords (tailCandidates 3 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin3_7 : PLift (Packed.checkWords (tailCandidates 3 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin3_8 : (Packed.checkWords (tailCandidates 3 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin3_9 : PLift (Packed.checkWords (tailCandidates 3 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin3 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 3 e) = true := by
  match e with
  | 0 => exact tailBasin3_0
  | 1 => exact tailBasin3_1.down
  | 2 => exact tailBasin3_2
  | 3 => exact tailBasin3_3.down
  | 4 => exact tailBasin3_4
  | 5 => exact tailBasin3_5.down
  | 6 => exact tailBasin3_6
  | 7 => exact tailBasin3_7.down
  | 8 => exact tailBasin3_8
  | 9 => exact tailBasin3_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin4_0 : (Packed.checkWords (tailCandidates 4 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin4_1 : PLift (Packed.checkWords (tailCandidates 4 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin4_2 : (Packed.checkWords (tailCandidates 4 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin4_3 : PLift (Packed.checkWords (tailCandidates 4 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin4_4 : (Packed.checkWords (tailCandidates 4 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin4_5 : PLift (Packed.checkWords (tailCandidates 4 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin4_6 : (Packed.checkWords (tailCandidates 4 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin4_7 : PLift (Packed.checkWords (tailCandidates 4 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin4_8 : (Packed.checkWords (tailCandidates 4 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin4_9 : PLift (Packed.checkWords (tailCandidates 4 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin4 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 4 e) = true := by
  match e with
  | 0 => exact tailBasin4_0
  | 1 => exact tailBasin4_1.down
  | 2 => exact tailBasin4_2
  | 3 => exact tailBasin4_3.down
  | 4 => exact tailBasin4_4
  | 5 => exact tailBasin4_5.down
  | 6 => exact tailBasin4_6
  | 7 => exact tailBasin4_7.down
  | 8 => exact tailBasin4_8
  | 9 => exact tailBasin4_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin5_0 : (Packed.checkWords (tailCandidates 5 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin5_1 : PLift (Packed.checkWords (tailCandidates 5 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin5_2 : (Packed.checkWords (tailCandidates 5 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin5_3 : PLift (Packed.checkWords (tailCandidates 5 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin5_4 : (Packed.checkWords (tailCandidates 5 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin5_5 : PLift (Packed.checkWords (tailCandidates 5 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin5_6 : (Packed.checkWords (tailCandidates 5 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin5_7 : PLift (Packed.checkWords (tailCandidates 5 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin5_8 : (Packed.checkWords (tailCandidates 5 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin5_9 : PLift (Packed.checkWords (tailCandidates 5 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin5 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 5 e) = true := by
  match e with
  | 0 => exact tailBasin5_0
  | 1 => exact tailBasin5_1.down
  | 2 => exact tailBasin5_2
  | 3 => exact tailBasin5_3.down
  | 4 => exact tailBasin5_4
  | 5 => exact tailBasin5_5.down
  | 6 => exact tailBasin5_6
  | 7 => exact tailBasin5_7.down
  | 8 => exact tailBasin5_8
  | 9 => exact tailBasin5_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin6_0 : (Packed.checkWords (tailCandidates 6 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin6_1 : PLift (Packed.checkWords (tailCandidates 6 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin6_2 : (Packed.checkWords (tailCandidates 6 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin6_3 : PLift (Packed.checkWords (tailCandidates 6 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin6_4 : (Packed.checkWords (tailCandidates 6 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin6_5 : PLift (Packed.checkWords (tailCandidates 6 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin6_6 : (Packed.checkWords (tailCandidates 6 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin6_7 : PLift (Packed.checkWords (tailCandidates 6 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin6_8 : (Packed.checkWords (tailCandidates 6 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin6_9 : PLift (Packed.checkWords (tailCandidates 6 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin6 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 6 e) = true := by
  match e with
  | 0 => exact tailBasin6_0
  | 1 => exact tailBasin6_1.down
  | 2 => exact tailBasin6_2
  | 3 => exact tailBasin6_3.down
  | 4 => exact tailBasin6_4
  | 5 => exact tailBasin6_5.down
  | 6 => exact tailBasin6_6
  | 7 => exact tailBasin6_7.down
  | 8 => exact tailBasin6_8
  | 9 => exact tailBasin6_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin7_0 : (Packed.checkWords (tailCandidates 7 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin7_1 : PLift (Packed.checkWords (tailCandidates 7 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin7_2 : (Packed.checkWords (tailCandidates 7 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin7_3 : PLift (Packed.checkWords (tailCandidates 7 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin7_4 : (Packed.checkWords (tailCandidates 7 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin7_5 : PLift (Packed.checkWords (tailCandidates 7 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin7_6 : (Packed.checkWords (tailCandidates 7 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin7_7 : PLift (Packed.checkWords (tailCandidates 7 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin7_8 : (Packed.checkWords (tailCandidates 7 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin7_9 : PLift (Packed.checkWords (tailCandidates 7 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin7 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 7 e) = true := by
  match e with
  | 0 => exact tailBasin7_0
  | 1 => exact tailBasin7_1.down
  | 2 => exact tailBasin7_2
  | 3 => exact tailBasin7_3.down
  | 4 => exact tailBasin7_4
  | 5 => exact tailBasin7_5.down
  | 6 => exact tailBasin7_6
  | 7 => exact tailBasin7_7.down
  | 8 => exact tailBasin7_8
  | 9 => exact tailBasin7_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin8_0 : (Packed.checkWords (tailCandidates 8 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin8_1 : PLift (Packed.checkWords (tailCandidates 8 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin8_2 : (Packed.checkWords (tailCandidates 8 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin8_3 : PLift (Packed.checkWords (tailCandidates 8 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin8_4 : (Packed.checkWords (tailCandidates 8 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin8_5 : PLift (Packed.checkWords (tailCandidates 8 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin8_6 : (Packed.checkWords (tailCandidates 8 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin8_7 : PLift (Packed.checkWords (tailCandidates 8 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin8_8 : (Packed.checkWords (tailCandidates 8 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin8_9 : PLift (Packed.checkWords (tailCandidates 8 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin8 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 8 e) = true := by
  match e with
  | 0 => exact tailBasin8_0
  | 1 => exact tailBasin8_1.down
  | 2 => exact tailBasin8_2
  | 3 => exact tailBasin8_3.down
  | 4 => exact tailBasin8_4
  | 5 => exact tailBasin8_5.down
  | 6 => exact tailBasin8_6
  | 7 => exact tailBasin8_7.down
  | 8 => exact tailBasin8_8
  | 9 => exact tailBasin8_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin9_0 : (Packed.checkWords (tailCandidates 9 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin9_1 : PLift (Packed.checkWords (tailCandidates 9 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin9_2 : (Packed.checkWords (tailCandidates 9 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin9_3 : PLift (Packed.checkWords (tailCandidates 9 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin9_4 : (Packed.checkWords (tailCandidates 9 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin9_5 : PLift (Packed.checkWords (tailCandidates 9 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin9_6 : (Packed.checkWords (tailCandidates 9 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin9_7 : PLift (Packed.checkWords (tailCandidates 9 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin9_8 : (Packed.checkWords (tailCandidates 9 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin9_9 : PLift (Packed.checkWords (tailCandidates 9 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin9 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 9 e) = true := by
  match e with
  | 0 => exact tailBasin9_0
  | 1 => exact tailBasin9_1.down
  | 2 => exact tailBasin9_2
  | 3 => exact tailBasin9_3.down
  | 4 => exact tailBasin9_4
  | 5 => exact tailBasin9_5.down
  | 6 => exact tailBasin9_6
  | 7 => exact tailBasin9_7.down
  | 8 => exact tailBasin9_8
  | 9 => exact tailBasin9_9.down
  | k+10 => omega
theorem allTailBasin (d e : ℕ) (hd : d < 10) (he : e < 10) : Packed.checkWords (tailCandidates d e) = true := by
  match d with
  | 0 => exact tailBasin0 e he
  | 1 => exact tailBasin1 e he
  | 2 => exact tailBasin2 e he
  | 3 => exact tailBasin3 e he
  | 4 => exact tailBasin4 e he
  | 5 => exact tailBasin5 e he
  | 6 => exact tailBasin6 e he
  | 7 => exact tailBasin7 e he
  | 8 => exact tailBasin8 e he
  | 9 => exact tailBasin9 e he
  | k+10 => omega
theorem paths_digits {t : Table} {node k : ℕ} {u : List ℕ} (mem : u ∈ paths t k node) :
    ∀ a ∈ u, a < 10 := by
  induction k generalizing node u with
  | zero =>
    by_cases h : node < t.offset <;> simp [paths,h] at mem
    subst u; simp
  | succ k ih =>
    by_cases h : node < t.offset
    · simp [paths,h] at mem
      subst u; simp
    · rw [paths,if_neg h] at mem
      obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      intro a ha
      obtain rfl | ha := List.mem_cons.mp ha
      · exact List.mem_range.mp hd
      · exact ih hv a ha

theorem tails_done (t : List ℕ) (mem : t ∈ fullPaths tail 8 false) (k : ℕ) (hk : k ≤ t.length) :
    alternative (Nat.ofDigits 10 (t.take k)) := by
  left
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have digit := List.mem_range.mp (List.mem_filter.mp hd).1
  by_cases small : k < 7
  · apply Packed.small_million
    have vd : ∀ a ∈ d::r, a < 10 := by
      intro a ha
      obtain rfl | ha := List.mem_cons.mp ha
      · exact digit
      · exact paths_digits hr a ha
    have bound := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
      (fun a ha => vd a ((List.take_sublist k (d::r)).subset ha))
    have len : ((d::r).take k).length ≤ 6 := by simp; omega
    exact bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) len)
  · have nonleaf : ¬child tail tail.root d < tail.offset := by
      intro h
      rw [paths,if_pos h] at hr
      have empty := List.mem_singleton.mp hr
      subst r; simp at hk; omega
    rw [paths,if_neg nonleaf] at hr
    obtain ⟨e,he,hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr'
    apply Packed.checkWords_sound (allTailBasin d e digit (List.mem_range.mp he))
    exact List.mem_flatMap.mpr ⟨d::e::v,List.mem_map.mpr ⟨v,hv,rfl⟩,
      List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩,rfl⟩⟩
end SinglePass

namespace SinglePass
theorem leaf_facts {t : Table} {front : Bool} {node k : ℕ} {rev w : List ℕ}
    (valid : validateAt t front k node rev = true) (mem : w ∈ paths t k node) :
    let v := readNode t node w
    v < t.offset ∧ localCheck t front v (rev.reverse++w) = true := by
  induction k generalizing node rev w with
  | zero =>
    by_cases h : node < t.offset
    · simp [paths,h] at mem
      simpa [mem,readNode,h,validateAt] using valid
    · simp [paths,h] at mem
  | succ k ih =>
    by_cases h : node < t.offset
    · simp [paths,h] at mem
      simpa [mem,readNode,h,validateAt] using valid
    · rw [validateAt,if_neg h] at valid
      rw [paths,if_neg h] at mem
      obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      have sub := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid d hd)).2
      simpa only [readNode,if_neg h,List.reverse_cons,List.append_assoc,List.singleton_append] using ih sub hv

theorem path_check {t : Table} {front : Bool} {k : ℕ} {w : List ℕ}
    (root : t.offset ≤ t.root)
    (cert : ∀ d < 10, (!front || d != 0) = true → validateAt t front k (child t t.root d) [d] = true)
    (mem : w ∈ fullPaths t k front) :
    readNode t t.root w < t.offset ∧ localCheck t front (lowBound t w) w = true := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨bound,nz⟩ := List.mem_filter.mp hd
  obtain ⟨leaf,checked⟩ := leaf_facts (cert d (List.mem_range.mp bound) nz) hv
  simpa only [lowBound,readNode,if_neg (show ¬t.root<t.offset by omega),if_pos leaf,List.reverse_singleton,
    List.singleton_append] using And.intro leaf checked

theorem head_path_check {w : List ℕ} (hm : w ∈ fullPaths head 5 true) :
    readNode head head.root w < head.offset ∧ localCheck head true (lowBound head w) w = true :=
  path_check (by decide : head.offset ≤ head.root)
    (fun d hd nz => head_valid d (by simp at nz; omega) hd) hm

theorem tail_path_check {w : List ℕ} (hm : w ∈ fullPaths tail 8 false) :
    readNode tail tail.root w < tail.offset ∧ localCheck tail false (lowBound tail w) w = true :=
  path_check (by decide : tail.offset ≤ tail.root) (fun d hd _ => tail_valid d hd) hm

theorem leaf_complete {t : Table} {u w : List ℕ} (leaf : readNode t t.root u < t.offset)
    (pre : u <+: w) : lowBound t u = worst t w := by
  obtain ⟨s,rfl⟩ := pre
  simp only [lowBound,worst,read_join,read_leaf t leaf,if_pos leaf,ceiling]
end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384
def oneJoined (h t : List ℕ) (u : ℕ) : Bool :=
  let tc := doubleColumns 0 t
  let z := 2*u+tc.2
  decide ((doubledPiece true (z/10) h).getLast? = some (z%10) ∧ tc.1.getLast? = some (z%10))

def zeroJoined (h t : List ℕ) : Bool :=
  decide ((doubledPiece true (doubleColumns 0 t).2 h).getLast? = (doubledPiece false 0 t).getLast?)

theorem one_descent (n : ℕ) (h t : List ℕ) (u : ℕ)
    (ew : Nat.digits 10 n = t ++ [u] ++ h.reverse)
    (different : oneJoined h t u = false) (tw : t.length ≤ 9)
    (headOK : localCheck head true (worst head (padded (Nat.digits 10 n).reverse)) h = true)
    (tailOK : localCheck tail false (worst tail (padded (Nat.digits 10 n))) t = true) :
    rank (f n) < rank n := by
  let m := [u]
  have nonempty : 0 < m.length := by simp [m]
  let tc := doubleColumns 0 t
  let mc := doubleColumns tc.2 m
  let hd := (doubleHeadLE mc.2 h.reverse).reverse
  let md := mc.1.reverse
  let td := tc.1.reverse
  have valid : ∀ a ∈ t++m++h.reverse, a < 10 := fun a ha =>
    Nat.digits_lt_base (by decide : 2 ≤ 10) (ew ▸ ha)
  have carryT : tc.2 ≤ 1 := doubleColumns_carry (by decide) (fun d ht => valid d (by simp [ht]))
  have carryM : mc.2 ≤ 1 := doubleColumns_carry carryT (fun d hm => valid d (by simp [hm]))
  have dbl : (doubleHeadLE 0 (Nat.digits 10 n)).reverse = hd ++ md ++ td := by
    rw [ew,List.append_assoc,doubleHeadLE_append,doubleHeadLE_append]
    simp only [List.reverse_append,hd,md,td,tc,mc,m]
  let full := scan none (hd++md++td) none
  let hout := trimLeading (scan none hd md.head?)
  let tout := scan none td.reverse md.getLast?
  have out : (Nat.digits 10 (f n)).reverse = trimLeading full := by
    rw [next_word,dbl]
  have ls : md.length = m.length := by simp [md,mc,doubleColumns_length]
  have lt : td.length = t.length := by simp [td,tc,doubleColumns_length]
  have plen : (Nat.digits 10 (f n)).length = (trimLeading full).length := by simpa using congrArg List.length out
  have parts := separated_pieces hd md td (by omega)
  have hr : hout <+: padded (Nat.digits 10 (f n)).reverse :=
    (show hout <+: (Nat.digits 10 (f n)).reverse by rw [out]; exact parts.1).trans (List.prefix_append _ _)
  have tlen : tout.length ≤ 9 := by
    have := (scan_sublist none md.getLast? td.reverse).length_le
    simp only [List.length_reverse] at this
    exact this.trans (lt ▸ tw)
  have tr : tout <+: padded (Nat.digits 10 (f n)) := by
    have rev := List.reverse_eq_iff.mp out
    unfold padded
    rw [rev]
    exact suffix_after_trim parts.2 tlen
  have vd : ∀ a ∈ Nat.digits 10 (f n), a < 10 := fun a ha => Nat.digits_lt_base (by decide) ha
  have hmax := worst_prefix head_bounds hr (padded_digits _ (fun d h => vd _ (List.mem_reverse.mp h)))
  have tmax := worst_prefix tail_bounds tr (padded_digits _ vd)
  have hh := check_piece head true _ h mc.2 (by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp carryM with z | o; exact Or.inl z; exact Or.inr ⟨rfl,o⟩) md.head? headOK
  have tt := check_piece tail false _ t 0 (Or.inl rfl) md.getLast? tailOK
  change decide (100*hout.length + worst head hout ≤ 100*(h.length + lostSingleton hd md.head?) +
    worst head (padded (Nat.digits 10 n).reverse) + 19) = true at hh
  have tdeq : td.reverse = (doubleColumns 0 t).1 := by simp [td,tc]
  have tineq : 5*tout.length + worst tail tout + 1 ≤ 5*(t.length + lostSingleton td.reverse md.getLast?) +
    worst tail (padded (Nat.digits 10 n)) := by
    simpa only [tout,tdeq,boundPiece,retainedPiece,doubledPiece,Bool.false_eq_true,if_false,decide_eq_true_eq] using tt
  have hineq := of_decide_eq_true hh
  let z := (2*u+tc.2)%10
  have em : md = [z] := by simp [md,mc,m,z,doubleColumns]
  have dh : hd.getLast? ≠ some z ∨ td.head? ≠ some z := by
    have neq := of_decide_eq_false different
    rw [not_and_or] at neq
    simpa only [td,List.head?_reverse,hd,mc,doubleColumns,m,z,tc,doubledPiece,if_true,if_false] using neq
  have loss := one_length hd td z dh

  have revscan := congrArg List.length (scan_reverse md.getLast? none td)
  simp only [List.length_reverse] at revscan
  change (scan none td.reverse md.getLast?).length = _ at revscan
  have budget : (trimLeading full).length + lostSingleton hd md.head? + lostSingleton td.reverse md.getLast? ≤ hout.length + md.length + (scan md.getLast? td none).length := by
    simpa only [full,hout,em,List.head?_cons,List.getLast?_singleton] using loss
  change tout.length = _ at revscan
  have inlen := congrArg List.length ew
  simp only [List.length_append,List.length_reverse] at inlen
  change (Nat.digits 10 n).length = t.length + m.length + h.length at inlen
  dsimp only [rank]
  omega

end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384
theorem zero_descent (n : ℕ) (h t : List ℕ) (ew : Nat.digits 10 n = t ++ h.reverse)
    (diff : zeroJoined h t = false) (tw : t.length ≤ 9)
    (hm : h ∈ fullPaths head 5 true) (tm : t ∈ fullPaths tail 8 false) :
    rank (f n) < rank n := by
  let c := (doubleColumns 0 t).2
  let dh := doubledPiece true c h
  let dt := doubledPiece false 0 t
  have hc : c ≤ 1 := doubleColumns_carry (by decide)
    (fun d ht => Nat.digits_lt_base (by decide) (ew ▸ List.mem_append_left _ ht))
  have nh : dh.getLast? ≠ dt.getLast? := of_decide_eq_false diff
  have hh := check_piece head true (lowBound head h) h c
    (by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with z | o; exact Or.inl z; exact Or.inr ⟨rfl,o⟩)
    dt.getLast? (head_path_check hm).2
  have tt := check_piece tail false (lowBound tail t) t 0 (Or.inl rfl) dh.getLast? (tail_path_check tm).2
  let hx := headKept h t
  let tx := tailKept h t
  change decide (100*(trimLeading hx).length + worst head (trimLeading hx) ≤
    100*(h.length + lostSingleton dh dt.getLast?) + lowBound head h + 19) = true at hh
  change decide (5*tx.length + worst tail tx + 1 ≤
    5*(t.length + lostSingleton dt dh.getLast?) + lowBound tail t) = true at tt
  rw [no_extra nh,Nat.add_zero] at hh
  rw [no_extra (Ne.symm nh),Nat.add_zero] at tt
  have H := of_decide_eq_true hh
  have T := of_decide_eq_true tt
  have len : tx.length ≤ 9 :=
    (scan_sublist none dh.getLast? dt).length_le.trans
      ((doubleColumns_length 0 t).le.trans tw)
  apply cut_descent n h t [] [] [] ew List.nil_prefix List.nil_prefix List.nil_prefix
  change 0 < cutHeadGain h hx [] [] + cutTailGain t tx []
  simp only [cutHeadGain,cutTailGain,List.append_nil,List.take_of_length_le len,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384
def OverlapClaim : Prop :=
  ∀ h ∈ fullPaths head 5 true, ∀ t ∈ fullPaths tail 8 false, ∀ g < h.length,
    let p := h.take g
    let raw := t ++ p.reverse
    7 ≤ raw.length → raw.length ≤ 16 → h <+: padded raw.reverse →
    alternative (Nat.ofDigits 10 raw)
def TouchClaim : Prop :=
  ∀ h ∈ fullPaths head 5 true, ∀ t ∈ fullPaths tail 8 false, zeroJoined h t = true →
    alternative (Nat.ofDigits 10 (t ++ h.reverse))
def MiddleClaim : Prop :=
  ∀ h ∈ fullPaths head 5 true, ∀ t ∈ fullPaths tail 8 false, ∀ u < 10, oneJoined h t u = true →
    alternative (Nat.ofDigits 10 (t ++ [u] ++ h.reverse))

theorem root_of_boundaries (overlap : OverlapClaim) (touch : TouchClaim) (middle : MiddleClaim)
    (n : ℕ) : hits n := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    by_cases sm : n < 1000000
    · exact Packed.small_million n sm
    suffices good : alternative n by
      obtain done | less := good
      · exact done
      · obtain ⟨j,hj⟩ := ih (f n) less
        exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hj⟩
    let w := Nat.digits 10 n
    have len : 7 ≤ w.length := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 (by omega)
    by_cases lg : 17 ≤ w.length
    · exact Or.inr (large_descent n lg)
    obtain ⟨h,hh,t,th,hp,tp,tw,hc,tc⟩ := windows_at n (by omega)
    have value : Nat.ofDigits 10 w = n := Nat.ofDigits_digits _ _
    have wp : w <+: padded w := List.prefix_append _ _
    by_cases st : w.length ≤ t.length
    · have eq := List.prefix_iff_eq_take.mp (List.prefix_of_prefix_length_le wp tp st)
      rw [←value,eq]
      exact tails_done t th w.length st
    obtain ⟨r,er⟩ := List.prefix_of_prefix_length_le tp wp (by omega)
    have rp : r.reverse <+: padded w.reverse := by
      have q := (show r <:+ w from ⟨t,er⟩).reverse
      exact q.trans (List.prefix_append _ _)
    have wl := congrArg List.length er
    simp only [List.length_append] at wl
    by_cases gap : h.length + 2 ≤ r.length
    · have pre := List.prefix_of_prefix_length_le hp rp (by simp; omega)
      obtain ⟨m,em⟩ := pre
      have dec := congrArg List.reverse em
      simp only [List.reverse_append,List.reverse_reverse] at dec
      have eq : w = t ++ m.reverse ++ h.reverse := by simpa only [List.append_assoc] using er.symm.trans (congrArg (t++·) dec.symm)
      have ml := congrArg List.length em
      simp only [List.length_append,List.length_reverse] at ml
      exact Or.inr (window_descent n h m.reverse t eq (by simp; omega) tw hc tc)
    by_cases inside : r.length < h.length
    · have pre := List.prefix_of_prefix_length_le rp hp (by simp; omega)
      have eq := List.prefix_iff_eq_take.mp pre
      simp only [List.length_reverse] at eq
      have result := overlap h hh t th r.length inside
      dsimp only at result
      rw [←eq,List.reverse_reverse,er] at result
      simpa only [value] using result len (by omega) hp
    by_cases same : r.length = h.length
    · have pre := List.prefix_of_prefix_length_le rp hp (by simp; omega)
      have eq := pre.eq_of_length_le (by simp; omega)
      have ew : w = t ++ h.reverse := by rw [←eq,List.reverse_reverse,er]
      cases check : zeroJoined h t with
      | false => exact Or.inr (zero_descent n h t ew check tw hh th)
      | true => simpa only [←ew,value] using touch h hh t th check
    obtain ⟨z,ez⟩ := List.prefix_of_prefix_length_le hp rp (by simp; omega)
    have zl := congrArg List.length ez
    simp only [List.length_append,List.length_reverse] at zl
    obtain ⟨a,za⟩ := List.length_eq_one_iff.mp (show z.length = 1 by omega)
    subst z
    have ar : a ∈ r.reverse := by rw [←ez]; simp
    have aw : a ∈ Nat.digits 10 n := by change a ∈ w; rw [←er]; exact List.mem_append_right _ (List.mem_reverse.mp ar)
    have ew : w = t ++ [a] ++ h.reverse := by
      have back := congrArg List.reverse ez
      simp only [List.reverse_append,List.reverse_singleton,List.reverse_reverse] at back
      simpa only [List.append_assoc] using er.symm.trans (congrArg (t++·) back.symm)
    cases check : oneJoined h t a with
    | false => exact Or.inr (one_descent n h t a ew check tw hc tc)
    | true => simpa only [←ew,value] using middle h hh t th a (Nat.digits_lt_base (by decide) aw) check
end SinglePass

namespace SinglePass.Packed
open OMA.S_oeis_a306384

def lanePart (x i : ℕ) := (x >>> (17*i)) % 2^17

theorem lanePart_bit (x i j : ℕ) (hj : j < 17) :
    (lanePart x i).testBit j = x.testBit (index i j) := by
  unfold lanePart
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hj,index]

structure LaneGroup where
  size : ℕ
  keys : ℕ
  bits : State

def spreadLane (lanes i : ℕ) (s : State) : State :=
  let part := fun x => tile lanes (lanePart x i)
  ⟨part s.b0,part s.b1,part s.b2,part s.b3,part s.occupied⟩

theorem spreadLane_dense {lanes i l : ℕ} {s : State} {w : List ℕ}
    (hl : l < lanes) (r : Dense s i w) : Dense (spreadLane lanes i s) l w := by
  have plane (x j : ℕ) (hj : j < 17) :
      (tile lanes (lanePart x i)).testBit (index l j) = x.testBit (index i j) := by
    have small : lanePart x i < 2^17 := Nat.mod_lt _ (by decide)
    rw [tile_bit small _ _ _ hj, lanePart_bit _ _ _ hj]
    simp [hl]
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [spreadLane,State.digit,plane _ j hj] using r.2 j hj

def gridRange (hs ts : LaneGroup) (width : ℕ) : ℕ → ℕ → ℕ → State
  | 0,start,_ => joinPacked ts.size width ts.bits (spreadLane ts.size start hs.bits)
  | fuel+1,start,count =>
    if count ≤ 1 then joinPacked ts.size width ts.bits (spreadLane ts.size start hs.bits) else
    forceNat (count/2) fun mid =>
    forceState (gridRange hs ts width fuel start mid) fun left =>
    forceState (gridRange hs ts width fuel (start+mid) (count-mid)) fun right =>
    mergeBands (mid*ts.size) left right

theorem gridRange_dense {hs ts : LaneGroup} {i j width : ℕ} {h t : List ℕ}
    (rh : Dense hs.bits i h) (rt : Dense ts.bits j t) (jt : j < ts.size)
    (len : t.length = width) (fit : width+h.length ≤ 17) (fuel start count : ℕ)
    (cap : count ≤ 2^fuel) (lo : start ≤ i) (hi : i < start+count) :
    Dense (gridRange hs ts width fuel start count) ((i-start)*ts.size+j) (t++h) := by
  induction fuel generalizing start count with
  | zero =>
    have eq : i=start := by simp at cap; omega
    subst i
    simpa [gridRange] using joinPacked_dense jt rt (spreadLane_dense jt rh) len fit
  | succ k ih =>
    rw [gridRange]
    split
    · have eq : i=start := by omega
      subst i
      simpa using joinPacked_dense jt rt (spreadLane_dense jt rh) len fit
    · simp only [forceNat_eq,forceState_eq]
      rw [pow_succ] at cap
      by_cases small : i < start+count/2
      · apply mergeBands_low _ (ih _ _ (by omega) lo small)
        have b := Nat.mul_le_mul_right ts.size (show i-start+1 ≤ count/2 by omega)
        rw [Nat.add_mul,Nat.one_mul] at b
        omega
      · have idx : i-start = count/2 + (i-(start+count/2)) := by omega
        have le := Nat.mul_le_mul_right ts.size (show count/2 ≤ i-start by omega)
        apply mergeBands_high (by omega)
        rw [idx,Nat.add_mul]
        simpa only [Nat.add_assoc,Nat.add_sub_cancel_left] using ih (start+count/2) (count-count/2) (by omega) (by omega) (by omega)
def grid (hs ts : LaneGroup) (width count : ℕ) :=
  gridRange hs ts width (Nat.log 2 count+1) 0 count

theorem grid_dense {hs ts : LaneGroup} {i j width : ℕ} {h t : List ℕ} (rh : Dense hs.bits i h)
    (rt : Dense ts.bits j t) (jt : j < ts.size) (len : t.length = width)
    (fit : width+h.length ≤ 17) (n : ℕ) (hi : i < n) :
    Dense (grid hs ts width n) (i*ts.size+j) (t++h) := by
  simpa only [grid,Nat.sub_zero] using gridRange_dense rh rt jt len fit (Nat.log 2 n+1) 0 n
    (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le (Nat.zero_le i) (by simpa using hi)
end SinglePass.Packed

namespace SinglePass.Packed
open OMA.S_oeis_a306384
structure Batch where
  size : ℕ
  bits : State
def Batch.has (b : Batch) (n : ℕ) := ∃ i < b.size, RepresentsNat b.bits i n

def Batch.join (a b : Batch) : Batch :=
  ⟨a.size+b.size,mergeBands a.size a.bits b.bits⟩

theorem batchLeft {a b : Batch} {n : ℕ} (mem : a.has n) : (a.join b).has n := by
  obtain ⟨i,hi,w,r,vd,eq⟩ := mem
  exact ⟨i,by change i < a.size+b.size; omega,w,mergeBands_low hi r,vd,eq⟩
theorem batchRight {a b : Batch} {n : ℕ} (mem : b.has n) : (a.join b).has n := by
  obtain ⟨i,hi,w,r,vd,eq⟩ := mem
  refine ⟨a.size+i,by change a.size+i < a.size+b.size; omega,w,mergeBands_high (by omega) ?_,vd,eq⟩
  simpa only [Nat.add_sub_cancel_left] using r

def withBatch (a : Batch) (k : Batch → α) : α :=
  forceNat a.size fun size => forceState a.bits fun bits => k ⟨size,bits⟩
@[simp] theorem withBatch_eq (a : Batch) (k : Batch → α) : withBatch a k = k a := by
  cases a; simp [withBatch]

def makeRect (h t : LaneGroup) (width : ℕ) : Batch :=
  if h.size == 0 || t.size == 0 then ⟨0,⟨0,0,0,0,0⟩⟩ else
    ⟨h.size*t.size,grid h t width h.size⟩

def batchDone (b : Batch) : Bool := withBatch b fun v => batchVisit v.size 6 160 (column v.size 0) v.bits
theorem batchDone_hits {b : Batch} {n : ℕ} (mem : b.has n) (ok : batchDone b = true) : hits n := by
  obtain ⟨i,hi,rep⟩ := mem
  simp only [batchDone,withBatch_eq] at ok
  have live := column_bit (lanes:=b.size) (l:=i) (j:=0) (k:=0) (by decide) (by decide)
  simp only [decide_eq_true hi,decide_true,Bool.true_and] at live
  obtain ⟨j,small⟩ := batchVisit_sound hi (by decide : 6<17) 160 live rep ok
  obtain ⟨k,hit⟩ := small_million _ small
  exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hit⟩

end SinglePass.Packed

namespace SinglePass.Packed

def GroupTracks (g : LaneGroup) (w : List ℕ) := ∃ i < g.size, Dense g.bits i w

def voidGroup : LaneGroup := ⟨0,0,⟨0,0,0,0,0⟩⟩
def consGroup (w : List ℕ) (g : LaneGroup) :=
  forceState (mergeBands 1 (pack [w]) g.bits) (fun bits => (⟨g.size+1,0,bits⟩ : LaneGroup))

theorem cons_tracks {w : List ℕ} (size : w.length ≤ 17) (valid : ∀ a ∈ w, a < 10) (g : LaneGroup) :
    GroupTracks (consGroup w g) w := by
  simp only [consGroup,forceState_eq]
  exact ⟨0,Nat.zero_lt_succ _, mergeBands_low (by decide : 0 < 1)
    (pack_dense (by simpa) (by simpa) (by simp : 0 < [w].length))⟩

theorem cons_keeps {w : List ℕ} {g : LaneGroup} (held : GroupTracks g w) (v : List ℕ) :
    GroupTracks (consGroup v g) w := by
  obtain ⟨i,hi,rep⟩ := held
  simp only [consGroup,forceState_eq]
  exact ⟨i+1,by dsimp only; omega, mergeBands_high (by omega : 1 ≤ i+1) (by simpa)⟩

inductive Buckets where
  | empty
  | leaf (group : LaneGroup)
  | fork (left right : Buckets)
def branchB (b : Buckets) : Buckets × Buckets :=
  match b with
  | .fork l r => (l,r)
  | _ => (.empty,.empty)
def leafB (b : Buckets) : LaneGroup :=
  match b with
  | .leaf g => g
  | _ => voidGroup

def readB : ℕ → ℕ → Buckets → LaneGroup
  | 0,_,b => leafB b
  | depth+1,key,b =>
    let p := branchB b
    readB depth (key/2) (if key%2=0 then p.1 else p.2)
def insertB (word : List ℕ) : ℕ → ℕ → Buckets → Buckets
  | 0,_,b => .leaf (consGroup word (leafB b))
  | depth+1,key,b =>
    let p := branchB b
    if key%2=0 then .fork (insertB word depth (key/2) p.1) p.2
    else .fork p.1 (insertB word depth (key/2) p.2)

theorem insert_tracks {w : List ℕ} (size : w.length ≤ 17) (valid : ∀ a ∈ w, a < 10)
    (depth key : ℕ) (b : Buckets) : GroupTracks (readB depth key (insertB w depth key b)) w := by
  induction depth generalizing key b with
  | zero => exact cons_tracks size valid _
  | succ depth ih =>
    by_cases h : key%2=0 <;> simp only [insertB,h,if_true,if_false,readB,branchB] <;> apply ih

theorem insert_keeps {w : List ℕ} (v : List ℕ) (depth old new : ℕ) (b : Buckets)
    (held : GroupTracks (readB depth old b) w) :
    GroupTracks (readB depth old (insertB v depth new b)) w := by
  induction depth generalizing old new b with
  | zero => exact cons_keeps held _
  | succ depth ih =>
    by_cases s : old%2=0 <;> by_cases q : new%2=0 <;>
      simp only [readB,insertB,s,q,if_true,if_false,branchB] at held ⊢ <;>
      first | exact held | exact ih _ _ _ held

def updateB (word : List ℕ) : ℕ → ℕ → Buckets → (Buckets → α) → α
  | 0,_,b,f =>
    let g := leafB b
    forceNat (g.size+1) fun count => forceState (mergeBands 1 (pack [word]) g.bits) fun bits =>
      f (.leaf ⟨count,0,bits⟩)
  | k+1,key,b,f =>
    let p := branchB b
    if key%2=0 then updateB word k (key/2) p.1 (fun s => f (.fork s p.2))
    else updateB word k (key/2) p.2 (fun s => f (.fork p.1 s))

theorem updateB_eq (word : List ℕ) (depth key : ℕ) (b : Buckets) (f : Buckets → α) :
    updateB word depth key b f = f (insertB word depth key b) := by
  induction depth generalizing key b f with
  | zero => simp [updateB,insertB,consGroup]
  | succ k ih => by_cases q : key%2=0 <;> simp only [updateB,insertB,q,if_true,if_false,ih]

abbrev Record := ℕ × List ℕ
def storeWith (depth : ℕ) : List Record → Buckets → (Buckets → α) → α
  | [],b,f => f b
  | r::rs,b,f => forceNat r.1 fun key => updateB r.2 depth key b (fun s => storeWith depth rs s f)

theorem storeWith_eq (depth : ℕ) (rows : List Record) (b : Buckets) (f : Buckets → α) :
    storeWith depth rows b f = f (rows.foldl (fun b r => insertB r.2 depth r.1 b) b) := by
  induction rows generalizing b with
  | nil => rfl
  | cons r rs ih => simp only [storeWith,forceNat_eq,updateB_eq,List.foldl_cons,ih]

def store (depth : ℕ) (rows : List Record) : Buckets :=
  rows.foldl (fun b r => insertB r.2 depth r.1 b) .empty

@[simp] theorem runStore (depth : ℕ) (rows : List Record) (f : Buckets → α) :
    storeWith depth rows .empty f = f (store depth rows) := storeWith_eq ..

theorem store_tracks {depth key : ℕ} {w : List ℕ} (rows : List Record)
    (mem : (key,w) ∈ rows) (size : w.length ≤ 17) (valid : ∀ a ∈ w, a < 10) :
    GroupTracks (readB depth key (store depth rows)) w := by
  suffices ∀ b : Buckets, GroupTracks (readB depth key b) w ∨ (key,w) ∈ rows →
      GroupTracks (readB depth key (rows.foldl (fun b r => insertB r.2 depth r.1 b) b)) w from this _ (.inr mem)
  clear mem
  induction rows with
  | nil => intro b h; simpa using h
  | cons r rs ih =>
    intro b h
    apply ih
    rcases h with held | member
    · exact .inl (insert_keeps _ _ _ _ _ held)
    rcases List.mem_cons.mp member with eq | hr
    · subst r; exact .inl (insert_tracks size valid ..)
    · exact .inr hr

theorem rect_tracks {h t : List ℕ} {a b : LaneGroup} {width : ℕ}
    (hm : GroupTracks a h) (tm : GroupTracks b t) (len : t.length = width)
    (fit : width+h.length ≤ 17) (dv : ∀ x ∈ h, x < 10) (tv : ∀ x ∈ t, x < 10) :
    (makeRect a b width).has (Nat.ofDigits 10 (t++h)) := by
  obtain ⟨i,hi,rh⟩ := hm
  obtain ⟨j,hj,rt⟩ := tm
  simp only [makeRect,beq_eq_false_iff_ne.mpr (show a.size ≠ 0 by omega),
    beq_eq_false_iff_ne.mpr (show b.size ≠ 0 by omega),Bool.false_or,Bool.false_eq_true,if_false]
  refine ⟨i*b.size+j,?_,_,grid_dense rh rt hj len fit _ hi,fun x mx => (List.mem_append.mp mx).elim (tv x) (dv x),rfl⟩
  have up : (i+1)*b.size ≤ a.size*b.size := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul,Nat.one_mul] at up
  dsimp only; omega
end SinglePass.Packed

namespace SinglePass.Packed

def halfKey (r : Record) : Record := (r.1/2,r.2)
def sideRows (rows : List Record) (side : Bool) :=
  ((rows.filter (fun r => (r.1%2 == 0) == side)).map halfKey).reverse

def splitRows : List Record → List Record → List Record → (List Record → List Record → α) → α
  | [],lo,hi,f => f lo hi
  | (key,w)::rs,lo,hi,f =>
    forceNat key fun k => forceNat (k/2) fun q =>
      if k%2=0 then splitRows rs ((q,w)::lo) hi f else splitRows rs lo ((q,w)::hi) f

theorem splitRows_eq (rows lo hi : List Record) (f : List Record → List Record → α) :
    splitRows rows lo hi f = f (sideRows rows true ++ lo) (sideRows rows false ++ hi) := by
  induction rows generalizing lo hi with
  | nil => simp [splitRows,sideRows]
  | cons r rs ih =>
    obtain ⟨key,w⟩ := r
    by_cases h : key%2=0 <;> simp [splitRows,h,ih,sideRows,halfKey,List.append_assoc]

def radixTree : ℕ → List Record → Buckets
  | 0,rs => store 0 rs
  | k+1,rs => if rs.isEmpty then .empty else
      .fork (radixTree k (sideRows rs true)) (radixTree k (sideRows rs false))

def radixWith : ℕ → List Record → (Buckets → α) → α
  | 0,rs,f => storeWith 0 rs .empty f
  | k+1,rs,f => if rs.isEmpty then f .empty else
      splitRows rs [] [] fun lo hi =>
      radixWith k lo fun l => radixWith k hi fun r => f (.fork l r)

theorem radixWith_eq (depth : ℕ) (rows : List Record) (f : Buckets → α) :
    radixWith depth rows f = f (radixTree depth rows) := by
  induction depth generalizing rows f with
  | zero => simp [radixWith,radixTree]
  | succ k ih => by_cases h : rows.isEmpty = true <;>
      simp only [radixWith,radixTree,h,if_true,Bool.false_eq_true,if_false,splitRows_eq,List.append_nil,ih]

theorem radix_tracks {depth key : ℕ} {w : List ℕ} (rows : List Record)
    (mem : (key,w) ∈ rows) (size : w.length ≤ 17) (valid : ∀ a ∈ w, a < 10) :
    GroupTracks (readB depth key (radixTree depth rows)) w := by
  induction depth generalizing rows key with
  | zero => exact store_tracks _ mem size valid
  | succ k ih =>
    have ne : rows.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem)
    simp only [radixTree,ne,Bool.false_eq_true,if_false,readB,branchB]
    by_cases h : key%2=0 <;> simp only [h,if_true,if_false] <;> apply ih <;>
      apply List.mem_reverse.mpr <;> apply List.mem_map.mpr <;>
      exact ⟨(key,w),List.mem_filter.mpr ⟨mem,by simp [h]⟩,rfl⟩
end SinglePass.Packed

namespace SinglePass.Packed

def groupsB : ℕ → Buckets → List (ℕ × LaneGroup)
  | 0,b => if (leafB b).size=0 then [] else [(0,leafB b)]
  | _+1,.empty => []
  | _+1,.leaf _ => []
  | k+1,.fork l r =>
    (groupsB k l).map (fun (i,g) => (2*i,g)) ++
    (groupsB k r).map (fun (i,g) => (2*i+1,g))

theorem empty_read (k i : ℕ) : readB k i .empty = voidGroup := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simpa [readB,branchB] using ih (i/2)

theorem groupsB_mem (depth key : ℕ) (b : Buckets) (bound : key < 2^depth)
    (live : (readB depth key b).size ≠ 0) : (key,readB depth key b) ∈ groupsB depth b := by
  induction depth generalizing key b with
  | zero =>
    have e : key=0 := by simp at bound; omega
    subst key
    simpa [groupsB,readB] using live
  | succ k ih =>
    cases b with
    | empty => simp [empty_read,voidGroup] at live
    | leaf g => simp [readB,branchB,empty_read,voidGroup] at live
    | fork l r =>
      have half : key/2 < 2^k := by rw [pow_succ] at bound; omega
      simp only [groupsB,List.mem_append,readB,branchB] at live ⊢
      by_cases even : key%2=0
      · simp only [if_pos even] at live ⊢
        left; exact List.mem_map.mpr ⟨_,ih _ _ half live,by simp; omega⟩
      · simp only [if_neg even] at live ⊢
        right; exact List.mem_map.mpr ⟨_,ih _ _ half live,by simp; omega⟩

def nilBatch : Batch := ⟨0,⟨0,0,0,0,0⟩⟩
def auditStream (limit : ℕ) : List Batch → Batch → Bool
  | [],buf => batchDone buf
  | b::bs,buf =>
    if b.size+buf.size>limit then batchDone buf && withBatch b (auditStream limit bs)
    else withBatch (buf.join b) (auditStream limit bs)

theorem auditStream_hits {limit n : ℕ} (ls : List Batch) (buf : Batch)
    (has : buf.has n ∨ ∃ b ∈ ls, b.has n) (ok : auditStream limit ls buf = true) : hits n := by
  induction ls generalizing buf with
  | nil =>
    have mem : buf.has n := by simpa using has
    exact batchDone_hits mem ok
  | cons b bs ih =>
    simp only [auditStream,withBatch_eq] at ok
    split at ok
    · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      rcases has with hold | ⟨v,hv,hold⟩
      · exact batchDone_hits hold left
      rcases List.mem_cons.mp hv with rfl | rest
      · exact ih _ (.inl hold) right
      · exact ih _ (.inr ⟨v,rest,hold⟩) right
    · apply ih _ _ ok
      rcases has with hold | ⟨v,hv,hold⟩
      · exact .inl (batchLeft hold)
      rcases List.mem_cons.mp hv with rfl | rest
      · exact .inl (batchRight hold)
      · exact .inr ⟨v,rest,hold⟩

end SinglePass.Packed

namespace SinglePass
open OMA.S_oeis_a306384
theorem path_size {table : Table} {node k : ℕ} {r : List ℕ} (mem : r ∈ paths table k node) :
    r.length ≤ k := by
  induction k generalizing node r with
  | zero =>
    by_cases h : node < table.offset <;> simp [paths,h] at mem
    simp [mem]
  | succ k ih =>
    by_cases h : node < table.offset
    · simp [paths,h] at mem; simp [mem]
    · rw [paths,if_neg h] at mem
      obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      simpa using ih hr

theorem full_info {table : Table} {k : ℕ} {front : Bool} {w : List ℕ}
    (mem : w ∈ fullPaths table k front) :
    w ≠ [] ∧ w.length ≤ k+1 ∧ (∀ a ∈ w, a < 10) ∧ (front = true → w.head? ≠ some 0) := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨dh,dz⟩ := List.mem_filter.mp hd
  refine ⟨by simp,by simpa using path_size hr,?_,?_⟩
  · intro a ha
    obtain rfl | ha := List.mem_cons.mp ha
    · exact List.mem_range.mp dh
    · exact paths_digits hr _ ha
  · rintro rfl; simpa using dz

theorem last_split (w : List ℕ) (nz : w ≠ []) : ∃ r a, w = r++[a] := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton r a _ => exact ⟨r,a,rfl⟩

theorem matchedDigits : ∀ x u : Fin 10, ∀ c : Fin 2,
    (2*x.val+(2*u.val+c.val)/10)%10 = (2*u.val+c.val)%10 →
    u.val = x.val%5+5*c.val ∧ (2*x.val+c.val)%10 = (2*u.val+c.val)%10 := by decide

theorem doubled_edge (h : List ℕ) (nz : h ≠ []) (carry : ℕ) :
    (doubledPiece true carry h).getLast? = some ((2*(h.getLast?.getD 0)+carry)%10) := by
  obtain ⟨r,a,eq⟩ := last_split h nz
  subst h
  simp [doubledPiece,List.reverse_append,doubleHeadLE,doubleColumns]

theorem canonical_halves (p t : List ℕ) (ne : p ≠ []) (nz : p.head? ≠ some 0)
    (vp : ∀ a ∈ p, a < 10) (vt : ∀ a ∈ t, a < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (t++p.reverse)) = t++p.reverse := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro a ha
    exact (List.mem_append.mp ha).elim (vt a) (fun h => vp a (List.mem_reverse.mp h))
  · obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil ne
    simpa [List.reverse_cons,List.append_assoc] using nz

end SinglePass

namespace SinglePass
theorem full_in_paths {t : Table} {k : ℕ} {front : Bool} {w : List ℕ}
    (root : t.offset ≤ t.root) (mem : w ∈ fullPaths t k front) : w ∈ paths t (k+1) t.root := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
  rw [paths,if_neg (by omega)]
  exact List.mem_flatMap.mpr ⟨d,(List.mem_filter.mp hd).1,hm⟩
end SinglePass

namespace SinglePass
theorem internal_before {t : Table} {node k : ℕ} {u v : List ℕ}
    (mem : u++v ∈ paths t k node) (nz : v ≠ []) : t.offset ≤ readNode t node u := by
  induction k generalizing node u with
  | zero =>
    by_cases h : node < t.offset <;> simp [paths,h,nz] at mem
  | succ k ih =>
    have h : ¬node < t.offset := by intro hl; simp [paths,hl,nz] at mem
    cases u with
    | nil => simpa [readNode] using Nat.le_of_not_gt h
    | cons d u =>
      rw [paths,if_neg h] at mem
      obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp mem
      obtain ⟨r,mr,eq⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      simpa only [readNode,if_neg h] using ih mr

def openEnds (t : Table) (s : List ℕ) : ℕ → ℕ → List (List ℕ)
  | k,node =>
    if node < t.offset then [] else
    let here := if t.offset ≤ readNode t node s then [[]] else []
    match k with
    | 0 => here
    | j+1 => here ++ (List.range 10).flatMap (fun d => (openEnds t s j (child t node d)).map (d::·))

theorem openEnds_mem {t : Table} {node k : ℕ} {p s : List ℕ}
    (deep : t.offset ≤ readNode t node (p++s)) (bound : p.length ≤ k)
    (digits : ∀ a ∈ p, a < 10) : p ∈ openEnds t s k node := by
  have n : ¬node < t.offset := by intro hl; rw [read_leaf _ hl] at deep; omega
  induction k generalizing node p with
  | zero =>
    have z : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    have here : t.offset ≤ readNode t node s := by simpa using deep
    rw [openEnds]
    simp [n,here]
  | succ k ih =>
    cases p with
    | nil =>
      have here : t.offset ≤ readNode t node s := by simpa using deep
      rw [openEnds]
      simp [n,here]
    | cons d p =>
      have step : t.offset ≤ readNode t (child t node d) (p++s) := by simpa [readNode,n] using deep
      have childOk : ¬child t node d < t.offset := by intro hl; rw [read_leaf _ hl] at step; omega
      rw [openEnds,if_neg n]
      apply List.mem_append.mpr
      right
      exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (digits _ (by simp)),List.mem_map.mpr
        ⟨p,ih step (by simpa using bound) (fun a ha => digits a (by simp [ha])) childOk,rfl⟩⟩
end SinglePass

namespace SinglePass.Parents
structure Directory where
  start : ℕ → ℕ
  stop : ℕ → ℕ
  value : ℕ → ℕ
  flags : ℕ → ℕ
def phStartPart0 (p : ℕ) := 0x1618b0c4f223f10006f82e612407202640a6000
def phStart (i : ℕ) :=
  let p := i/16
  ((phStartPart0 p) >>> (13*(i%16))) % 8192
def phValuePart0 (p : ℕ) := (if p < 8 then (if p < 4 then (if p < 2 then (if p < 1 then 0x18d8062c018880618017c0058c01608056e015900546014f00528014280500013b004d8012e804a6012480488011f80474011a804600113000b4002a800a000258008c002080078 else 0xd90833e00cee0335e0c82831560c4b830e80bc982f120bbd02eae0b6802d960b5e02d6e0b5902c060aff02bde0aca82b200ac08073001c98071c01c4806fe01bd00672019a0065e) else (if p < 3 then 0x129c049301224046b01184044d002d400a10025c008d0020c00790002e28a875e91c76471d41af2211eb8477211da046e6101583f160f4103b9c0ee483aca0e0d8373c0db8836d8 else 0xbbd42eaf0b6842d6f0b51c2d290b42c2c250b0442bdf0acac2b2101cc4071d01bfc06e101a940673019a4065f018b40619017c405c90163405650151c05290142c0501013b404e3)) else (if p < 6 then (if p < 5 then 0x2b000a200260008e00210007000031f48375e95c7516bee5af0f1259c476911ad446a1102ec40610ed343b430ebcc3ac10dd6c37150db6433e10cf3430f30c2b4308f0bd142f31 else 0xacb02b220ac1007b401ca006e201a98067401980064c018e0062e0186805e801750058401598055c014f80520013e004ee0139004bc012c804a801278048a01200044e0030000b6) else (if p < 7 then 0x71709b9426bc6847a610a203b440e838377a0dd7034c80cf3833c40cec0337e0c7e0313a0c4c030ae0bd182f320bca02f000bb102de80b6882d7a0b4f82cbc0b0c02c1c0b0202bfe else 0x1ccc071501a9c062f0186c05e90177c05d5016140571014ac04f9013bc04e50136c04b30122c04810118c044f002dc00ad0028c00990023c007b001c4000d8a2a9d77e72d39c770))) else (if p < 12 then (if p < 10 then (if p < 9 then 0x71d4dc645717adb9436e4e5af076b99c47a71022c3b950ebd43ad70e92c37530dbe436db0d93c33070c834313b0c44c30690bc542da30b40c2c8b0b0c42c270b0742c090affc2b23 else 0x15c8056801550052c014880518014380504013e804e6012f804b4012a804a001258048c01208046e011900450002e000ae00290009a00218007c001c8000e8a0f5e9597634dd829) else (if p < 11 then 0xdd7836fa0cf1833b20cdb032680c54030ec0bd202f2a0bb182e8a0b6182d040b2302c320b0a02c1e0ad582b2e0ac6807c001ca8071601a5006580193805f40178005d601618057c else 0x125c048d011e404650114400c3002e400af002940087001f400730003e285c896fa0ffc81391d5be717384d0c11f90476211c9842801023040500ffb03b6e0ed903af60eb383a4c)) else (if p < 14 then (if p < 13 then 0xbaa42d370b2342c330b07c2c010af3c2b570ac6c2b1101f0407b701d4c072b01c5c070301b9406d10198c064f017d405e10166c05910161c057d015cc052d0148c050f012d404ab else 0x1d000108a64e283f7af95d7956f645af636bc2447630eeac3b6f0ed443b470e0ec377d0dd7c37550dd0436fb0dbc436790cf9433b30cc4c31510c4a431010c3b42fa30bcd42ef9) else (if p < 15 then 0xac2007c201d5006be019e0066e01990063c017d805e20173805c401620057e014b805240146804e80137804b6012b004a20121004700119804520031000b000270009200220007e else 0xb276a62247f931ebe675db9b7fc6bd9047aa11de0476411b88405c0f4283b160da1034cc0cd9033140c548312a0c4082f360bc102dec0b6202d6a0b5802c8e0b0802be40ac702b12))))
def phValuePart1 (p : ℕ) := (if p < 19 then (if p < 17 then 0x19bc063d0182c05f7017b405cf016740589015fc0575014bc05250146c04df0130404b7012b4048f01214047b011c404670114c00c5002ec00a700274009300224007f001d40011 else (if p < 18 then 0x4a05eb76065d76f758bdae2f11fc4479711a9c40850fbfc3b710dd5c37390dc6c315d0c4fc31030c3bc2fa50bcdc2f050b5ac2d610b4442b590ac7407c301e94072301bec0679 else 0x1c90071001ba0067001948060c017b805e401718059e015100530014980512013f804ea0135804c2012e004ae012400486011a004540031800b2002a0009e00250008a002000076)) else (if p < 21 then (if p < 20 then 0x2a4009f00254008b0020400770004df46275669c2766bd7047ac0fef83d0c0edc837800dd10373a0cf2833b60c55031400c3482f240bb282dee0b6282d3a0b4482c360ac280756 else 0xaf4c2b2901f14075701c94071101bf406e901b04067b019c406490188405ef01794059f01604056d014c4051d013fc04eb0138404d70130c04af0121c047d011cc04690115400b3) else (if p < 22 then 0x813f5eba371d15bd816e485b8596b8744d8911eb446e5113ec40870ff243dc10f40c3b730eb2436050cf2c33670cbe432090c50430970bc942ec10b62c2d6d0b58c2d3b0b1a42bf1 else 0x2ca19a0ca650a7)))
def phValue (i : ℕ) :=
  let p := i/32
  (((if p < 16 then phValuePart0 p else phValuePart1 p)) >>> (18*(i%32))) % 262144
def phMaskPart0 (p : ℕ) := (if p < 8 then (if p < 4 then (if p < 2 then (if p < 1 then 0xffdffffffffbedbdf7f7fffffffffffbdff1cffffa7ffffffffff87f97ffffcfffc5ff21d0f4be03 else 0xfffffffffffffffffffffefffffffffffffffffffdfffffffffffff7ffeffffffff7ffffffffffff) else (if p < 3 then 0xfbfff4fec377ebaf1acb1cf0282c6a00bfffffffffffffffff7ffffffffffffffffffffffeffffff else 0xbffffffffffffffbffffffffffffffdffeffffffffd7fffeffffdff13ffffffffeefffffff6fffff)) else (if p < 6 then (if p < 5 then 0x6ffefc33dc01004013fffffffffffffffffffffffffffffdffffffff7fffffffffffffffffffffff else 0xff6ffdffefdfffffbfe77ff7ffffffafbbff9fff7fffffffffffe8fd3bfff73ffffd3ef9f9fffc7c) else (if p < 7 then 0xfffffffffffffffffffffffffffffffbffffffffe7fffffffff7ffffffffffffffffffffdff7ffff else 0xffffffefffffffffffff9ffffb2fffdfbfd7f73bff27def30ff2bffe63ff17cff4b008ffffffffff))) else (if p < 12 then (if p < 10 then (if p < 9 then 0xffffffffffffffffffffffffffffffffffffbffffffbfff7fffffffffffffffffffffffffffeff9f else 0xf7fffffffeffdffffffffff1fffffff7fffffffafffff7fdf0fd3df0f27fbe93657830ffffffffff) else (if p < 11 then 0xfffffffdfffffffffffffdffcfffff7ffff7fffffffffffffff5dff2cdbfffffffffff7f7ffb7bf4 else 0xaecaffeffffa37ffffff4e3fc28422083ffffffffffffffffffffbffffffffdfffffffffffffffff)) else (if p < 14 then (if p < 13 then 0xfffffffffffdffffffffff7fffffffffffeffbff7ffffffffefdbeefffffffffeefceb6fbfffdbfc else 0x90040ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffdffef) else (if p < 15 then 0xfffffffffffffeffbfffffbf7fefffd5fdffe7effdff7fe4ff7ffffff5fff4bffffcd97c3fffbff0 else 0xffffffffffffffffffffffffffffffffffffffeffffffffffffffffdfffffd3fffefdffcffffefff))))
def phMaskPart1 (p : ℕ) := (if p < 19 then (if p < 17 then 0xefbfffffdff67fffffc9f1ffffffffe7ffffffeabaffe37fffffff2fffdb27fffffabffece3f3082 else (if p < 18 then 0xd03ffffffffffffffffffffffffffffffd7fffffffffffdffffdffffffeffffffffbfffff8fffffd else 0xff37dffffdffffff77ffffffffffdcfeffffff9ffffffc67fffc3fbff7ff43d7efbff0cf5e8fb3ab)) else (if p < 21 then (if p < 20 then 0xfff3af8f46b300886ffffffffffffffffffffffffebffdffffffffffff3fffffbffbffffffffdfff else 0xfffffffffdefbfffffffffffffffffffffff97deffffeffffffeffabfff7d7fffff7fffff83d3fdc) else (if p < 22 then 0xfffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffeff7ffffffffff else 0x3fffffff)))
def phMask (i : ℕ) :=
  let p := i/32
  (((if p < 16 then phMaskPart0 p else phMaskPart1 p)) >>> (10*(i%32))) % 1024
def ph : Directory := ⟨phStart,fun i => phStart (i+1),phValue,phMask⟩
def ptStartPart0 (p : ℕ) := 0x30d986cb204f42260eb861a2700e984cc118000
def ptStart (i : ℕ) :=
  let p := i/16
  ((ptStartPart0 p) >>> (13*(i%16))) % 8192
def ptValuePart0 (p : ℕ) := (if p < 8 then (if p < 4 then (if p < 2 then (if p < 1 then 0x530c000a37000145a0002832000503c0009fd800039800007120000d340001a18000339000065e0000b68000163000028500004f6000099c000110800021c0000424000083400010400001fe00003f2000017c00002d00000500000096000011800001e0000037000000a else 0x3228000641b800c7f60018f2e0009650001290800247700048c60009128001204800236400046a00008d1800108b000205d0003ff20007fa8000fc30001cf700039800006e00000db60001b6700031ec0006360000c37800182e0002a580005474000a7080014d7000299a) else (if p < 3 then 0x48544008b8a80117010022c5e003f444007e7c000f8ed001e244003c1a4007710000ed7b001aab800352f0006a1f800d42b001a8240034f440069c0800d363001a61c0034c10006871800d0de001a0400033f040067b1000cf4e001997e0033220006630000cb48001965e else 0x25374404254f0084a3f01093980211b78041f500082951010430c0208104040c6a807ff8a00ffe5601ffc8403fa72807f3ff00fb5c201f6b2003ed07807d6bd00f9696005b33800b6378016bfc002d21c005834000b0608014b81002876c004ec14009d7380121ba00242b6)) else (if p < 6 then (if p < 5 then 0xd86000197c0002e4800058d0000a16000138c00026c8000439000084a000104400020380003fd000016a00002ac000050800008d000010600001e4000032800000b238906c3e72bf86136720a5c36e13fe08427fbeb04f8f8009befe2038de5c06f2ef80b4e010169b6c else 0x7e56000fc84001f7c800391d0006f92000ca5c00191480031c5000606a000c0840017c58002f770005e12000aaf400154a8002a6d00054b2000a9140014f5800298700051e2000a37400145a80028330005052000a05400140580007950000eda0001d14000398800071d) else (if p < 7 then 0x34c3a00686a400d0ca801a0f500340aa00680b400cfb78019ebb0033d1200662dc00cc5680197590032d36006489c00c8dc80191550031fb20063f1400c7d88018f1b0031dfa0063bcc0025128004859000903a0011b740023468004219000840a001031400204e8003fdf else 0x52d3e00a552c01463b8027f89004fde6009f5dc013b82802450500486ea0090adc0121568023d990047b0a008ea8401170b8022c9b0045616007e8b400fc30801f1c7003e262007c12c00f12c801dc7d003b8aa006c20400d4da801a7e90034f5a0069d4c00d336801a631))) else (if p < 12 then (if p < 10 then (if p < 9 then 0x2119d604215ac084256810523f020a1d6041205c081d948103a93020722e03ffbb407ff2b80ffe4d01ff27203fd90407f4db80fe6ab01f6b9a03ed00407d6b380fabeb01f3d1e03e77e407cc0e80f97f5005e0ee00b8ce4016bf2802d7bd005a2e600b452c0164e5802c791 else 0x9f0000134000025900004440000874000109800020900000c0000016c00002880000470000066000001995cb63c811a3c8f9e30f14b83be29601c45129088a251531449de227c88d40e36cf818fdd1031f56205737d409e1c4810b1f302128d60424e140849ae8108d13) else (if p < 11 then 0x606c000be800017bc0002b4000055a4000aa300015320002a5a0005478000a8c80014e2000299c00052e8000a3a000146f00028a200050400009fe00003d500007640000e780001cc800038a000070a0000d600001a7000033a000064c0000b9400017000002db000057a else 0x331840065d6800cba300196600032450006480000c8e2001917e00321800063f1800c7980018f0800315a000122580023d800047740008e9800108e00021030003ffe0007fe8000fc60001cf8000396400072b4000e4c8001bdb00037020006da0000ca6000193800031ee)) else (if p < 14 then (if p < 13 then 0x5a27000b28200164f0002966e005100800a1980013fe30027f76004eba00090dd801215c0022e2c003f434007e57000fc3b001f1dc003e368007a3a800f06a001d6840034e800069c1000d378001a6dc0034390006865800cfc70019f840033d50006660000cc7a00198ea else 0x26e28c042d4a0084f7701094ee021275c0424e6808466c01085a8020fc0004108000820420103b66020762c040c5c007ff8b00ffe5801ff27403fdc0007f4e600fb5ba01f69f803ed05807d6be00fad5401f491403e5c90017cc4002d99e005b1c000b6038016bfd002d3b8) else (if p < 15 then 0x97a000113c00021d8000431000084e0000ffc00005b80000ad0000146000023c00003d8000067000001b8fdb2d062d1c20a5c1a414a6cd829480005194430a3264c1449e0c28927004e63f409cc586038dac806f88b00de5e0019d20c031f58c063d6000b4db701373a8 else 0x7e5a000fbec001cee80037a30006ef6000dc340018e3800319f000606e000c08c0017c68002f3300054de000a91c0014ba80028f300051be000a2dc0014518002871000506a0009f940013bb80007470000e6600019d4000326800061b0000b9600015ec0002a4800050d))))
def ptValuePart1 (p : ℕ) := (if p < 24 then (if p < 20 then (if p < 18 then (if p < 17 then 0x3435600683dc00d067801a0070033ee20067af400cf598019e8b00332da00662bc00cb99801970b0032d3a006467400c8ab801912f0031fb60063f1c00c7d98018f1d000984a0012f5400259f8004883000903e0011d840021268004243000843600104fc001ff08003f9b else 0x1f57da03e5f3c016bdf802d14d005a24a00b3c4c0163c9802c01d0052a9a00a53f401433a802760d004859a008f6bc01170c8022b0d0044c06008910400fd17801f895003e266007c1d400f826801ab65003559e006a04c00d3d7801a6f10034dce00698cc00d0ee801a1d3) else (if p < 19 then 0x13a106a27318240e36d081c2ebd038050a063f74c0c7d59816a28b02b99d204f0e2c09e1b1813b3f5026e3920424d7c0846768108cc502115660420ccc082876810509d020842a040e3c40818d680ffe6d01ff29e03fa6e407f35680fe1a301f6b9e03ed0d407d66980fac15 else 0x9f4000134800025f00004b4000088c00010f0000214000040000007ec000030800005c00000a400000f800001c8000034000000ec46089387ef2670ba6888c5b9c9184e432297078452c17e8a556c514a6c26294bb1451277989ff6cb13e425227463144e8be589d17a3)) else (if p < 22 then (if p < 21 then 0x538c000a6c80014cf000298a0005300000a5d800148400028e00005170000a29000141b000282c00050440009fe80013f300027dc0000f080001c58000386000069e0000d1400019d800033100006580000c9c00017800002dc000059a0000b2000015f00002910000504 else 0x32e540065a5000c91500192020031fb80063cc800c7850004a4600093d800123c800246500048340008fc80011dd80023a700047260008d2000102f8001f8d0003a1a00073e4000e778001cae000390c0006e08000ca68001939000304c0005f44000aab000151f0002a34) else (if p < 23 then 0x52a7400a54480143310027fc8004fef0009d6f80121d00023d880045c5c007e7d000f8db001e39c003c490007888000ee22001a9d600352f8006a20800d42d001a7c40034ee80069c1800d36f001a6b60034c40006813800cf5500199aa003330400665b800cc76001989c else 0x31f54006271a009e2ac0137148026c60c04c64a0084aa00108d0c0210b540421608083e8e01050da020a1640410808081db40103b1802074b4040cca807ffa000ff72a01fd39c03fa0a807daca00fad5601f3e7803e77a007cee000f97e4005b34000b5ff00164f1002c3d4))) else (if p < 28 then (if p < 26 then (if p < 25 then 0xcda000198c00032780005cd0000a1e00013c400025f800043d000086600010a40002058000401000017200002bc000052800008700000fa00001a4000007e79a250cee08dc4715f4052ea2e0a24ee0143e15027c0ac84e8ccc09d18c61398b10272dd184e36b401c801c else 0x7e5e000fc94001cef80037cd0006efa000db4c00193980031dd0006392000c6840018088002f0d0005532000a9c400152e8002a530005492000a71c0014ca800298b00052ee000a3d400141b800282d00050320009f9c0003b880007490000e6a0001cac000390800069f) else (if p < 27 then 0x341a2006816400d018801a0090033e960067ad400ccb780198a70032eba0065c3400cb4f801920300322da006456400c8988018fb50031f420063ccc00c74e8004c27000968200120840023fc80047770008ec60011a44002334800424f0008282001032400203c8003fbb else 0x529fe00a51a401433b8028627004ff6a009fe34013f7b8027d7b004ee12009142401216780242a70047b62008ea9401170d8022605004484a007e7ac00fc4b801f865003e3e6007720400ee2c801dbc300358ea006aedc00d568801a7b10034f120069c1c00d379801a1df)) else (if p < 30 then (if p < 29 then 0x21422e0424d8408468b81088ad02109620414754082877810509f020a012041085c0820438103b55020765a040ea5c08006881000a901ffcde03ff91c07fca880ff70301fd37603f7f1407dac580fb40501f5b2603e608407cbfc802e577005af8200b45dc016686802954f else 0x9f800013a000026a00004b6000089000010f8000210000041600008040000fe000006200000ba0000138000024800003f000007400000d400000433cd92591c67cb1c4247a297140c514a0c89d1a0713a2f9a27315344df70d81c6da30327fb204f171c09e1c6813710d) else (if p < 31 then 0x6538000c9d00018f9000313400061c8000c0e80017be0002aae00054d0000a9780015250002a360005390000a6800014bc00028f60005174000a29800141700028240004ff80009f780003c300007400000e6c0001c8800038700006a00000ca000017380002c9000057e else 0x33f100067da800cf650019ccc00331dc006631800cc5e00196fa0032458006481000c8c100190c400320e80063f2800c7860004caa00096ac00127b800247a00048cc000913400120d80023f300047b40008e5000108280020470003ff80007fb4000f4f0001caf0003936))))
def ptValuePart2 (p : ℕ) := (if p < 40 then (if p < 36 then (if p < 34 then (if p < 33 then 0x1fd30003ed65807cee100f969c005954400b28300160ec002c1880052ce400a5450013fbd0027f0c0047b3c008b8200112c2001f9f6003e67c007abb000ed7e001ac3a00355cc006a5f800d442001a85c00350540069f1800d3bb001a7440034dc00069ae000d0cd001a01e else 0x14640e828a14b84ff7d909fef6213f7a382731f104e62c509cb74803be6f807200780e379a01c6d7c0385a1006748400ce61a0169b7202d3644059a37009b9d60137384026e29404d8c200842d60107d78020fa50041484808285a010435802083e0040ec68081d5600fe9a8) else (if p < 35 then 0xc8e000187c0002e7800057f0000a4a0001304000251800047b00008a600010fc0002158000417000081a000100c0000538000093000011200001fc0000358000011cbf3b519670833117be161fcf16204a65030a125853a3de0a5d45e14b8378296052051945e0a32650 else 0x6076000c04c0017878002a9b00054e6000a97c00152a8002a4b0005392000a6840014cb800298d00052f2000a5bc0014a380028f700051c6000a29c00142680027e90004f960009e8c0013bd80007730000e960001cdc00039680007230000d4200019e40003328000651)) else (if p < 38 then (if p < 37 then 0x32432006481400c8fd801915b00322660063f2c00c7db8018fa30031d3e0012f6400251580048e100090be0011a9c00210f80040a300080f6000ff94001f8480039e10007246000df3c001bd3800377f0006de6000ca74001944800327500064d6000c72c0018d18003117 else 0x52b7e00a5404014a3580286790050c52009d9fc0121bd80242bd0048552008f62c00fd19801e25f003c432007720c00ee2d801a9bb00350e20069fbc00d31b801a1af0034066006807c00d0058019f750033d6e0067a6400ccb880198b30032ebe0065cdc00cb87801922d) else (if p < 39 then 0x2127660424e2c0849b18108d1902119e2042332408455b8108571020a57a04142840828058104219020839203ffc6c07ff2e80ff92b01f6ba603ed45407d64380f9dff01f304600bfafc016c09802d7eb005af8600b45e40168a8802d1290059e2e00b27440160bf802971d else 0x9d4000135800025c000041800008080000fe800004f0000094000010000001d80000360000012c7ec5378dcd81c710c0d8a4e48714674b628ca5745168768a293671449dee27fdb3c4ff8a189cc6cb037208e067986c0cea8e8197cad031f56e05a8a3c09b945810ba5f))) else (if p < 44 then (if p < 42 then (if p < 41 then 0x5524000a9a80015300002a380005344000a6380014bd00028e40005178000a2c8001454000288a000504c000a0480013ff00027e00000f600001e200003b5000074c0000e840001ce0000388000067a0000ccc000197000032900005bc0000b2800016280002c000004fe else 0x3245c006452000c7f00018fcc0031e6c0063c3800c56b0004cac00091ec001233800241200047e80008ea40011ca8002368000423e00084180010240001ffd0003f1e000743c000e7d8001c88000329e0006370000c14000181e0002fa60005efc000ad1800156c0002ab0) else (if p < 43 then 0x485cc0090af8011eda0023da000477f8008b8c80117050022aea003f440007caa800f8f1001f1ba003e0cc007893000f112001dc480035878006a21800d42f001a7b40034ef00069b8800d35d001a660003439c006867000d0100019f8a0033d5c00666b800ccc300198a0 else 0x31f714063d6180b4e050169b2e02ad2f404dc490096bc1010951c0210c3804216180842b4010528202062c403ffa1807ff2f00ff95401ff28003fa74807f4d500fe68a01f5c9403eb56807d60300fabde01f3bd803e5fa0016cbe002cfc200593cc00a1998013f2800277de)) else (if p < 46 then (if p < 45 then 0xf3a0001c940002de80005810000a4e00013ac0002618000455000088200010b400020280000bd000015200002040000368000013cbf2a8995cd2c87cf5190a64aee14b0294295ac185129020a24fca144938c27fbdb84f5edd09cc5641385784073dab80e1685018fdc4 else 0x8d2a001092400211080040cd000814a00101f4001ff38003fbf0007e16000fc04001cf180039250006fa2000dea4001bc0800328b000634a000c0540017c98002f7f000558a000a9d400152680029a3000531e000a3e400147280028a900050260009fac0013d2800277d) else (if p < 47 then 0x350e6006a06400d3f8801a7b50034dee0069b8c00d312801a1d90034362006817400d01a801a00d0033eee0067d3c00cf4d8019e9100332e600662d400cbb080197390032e22006486c00c89a8018fa50031e460063c3c0025a280048e3000911200121840024128004767 else 0x2074e603ffc2407fc9680ff78901fee5e03ed6b407da1880fad9701f5ade03eafcc07ce8d80f97fd01f2cb200b66440143158028595004ff72009fe44013f7d8027ed3004eef60090da4011ec6801fa0d003f122007c7dc00f8e7801f053003c2a6007717400ed5c801aad5))))
def ptValuePart3 (p : ℕ) := 0x297141c52e19d8a2515b13fe28a27fc17c4f909789cc60f137e2a6071c31c0e377d819d51f031fa3605a74140b4e0f815cdd502b99de04f172c09b8e78129d13025372e04254c40846d881050df020839604104d4081dac8103a9b
def ptValue (i : ℕ) :=
  let p := i/32
  (((if p < 32 then (if p < 16 then ptValuePart0 p else ptValuePart1 p) else (if p < 48 then ptValuePart2 p else ptValuePart3 p))) >>> (27*(i%32))) % 134217728
def ptMaskPart0 (p : ℕ) := (if p < 8 then (if p < 4 then (if p < 2 then (if p < 1 then 0xffeef55f7f55d5fabfffae7d757fffbbd57dfd5757f5daaf7ffbc23abd77d76abdffef08eab5dc01 else 0xdfffffbff7ffffffff55ffffffbfffdff7ffffabbff7fffffff5ffffffbfffffffbeafffeb9f5d57) else (if p < 3 then 0xfffffffffffbff7dffffffffffffffffffbd57ffffefffffefffffffffffeafffffffdffdfffdfff else 0xfffafffffffff7fdfffffffefddfbfffffffffeffdfffdffffebffffffffdffffdfffffbfffddfbf)) else (if p < 6 then (if p < 5 then 0xffddf51fffc2fbefffea80effdfd47fabfb80eff5bd47abaaeffffffffefdffffdfffffbfffdffdf else 0xffffffbffffffdfffeebdfdfffffffffff7fbfffffeafffddf51fdffff0bfdfffefb77fbbffffeaf) else (if p < 7 then 0xeff57fffffefd7ffbfffbfdeffffbffffdfffeebffffffffffffffff7fffddfffefb57fffff57fff else 0xfffffdffffbeffffffffffeffffffffffff7dfffffddfffdf7fffffbffffffffff7fffddffffffff))) else (if p < 12 then (if p < 10 then (if p < 9 then 0xffffffdffffff7fffefbfffffbfffffffff7dfeff7fff7dfffffeffffffffffff7fffbffffffffff else 0xbfbf5ffeaf457efa92af476efab004013ffffffffffefbfffffffffffaffffffffffffffdfffefff) else (if p < 11 then 0xbbeee7fffdaffae5f7dfbffff5d63f7d7fe5d7ffbfb55affaf5f7dfbfbdfffd75afdf5ffffe5f7ff else 0xffffffffdfebbddffffffffafbbdffffffffffffffffffffff777ff7ffff5b6ffffffff7faef77ff)) else (if p < 14 then (if p < 13 then 0xfffffffffffffffbffeffffffffffffffffffffff7fefffffffffffbfffff7ffffffddffdffffd7f else 0xfffffffffffffffff7fffffffefefffbffffffffffffffffffffffffffdffbffffffffffffffffff) else (if p < 15 then 0xfffffd7ffd132aad7ffd933efaab5dd77ffffffffffffbfffffffffefffffffffffffdffffffffbf else 0xffffad7bfefffff7f7ffffffffffffabbfe5feeaef7effebff5fffdffeaefffff5ffffbabdaffd7f))))
def ptMaskPart1 (p : ℕ) := (if p < 24 then (if p < 20 then (if p < 18 then (if p < 17 then 0xebfffff7ff7ffffffffbf7bffffbfffffff7f6ffff7ffffffbfffffff7fffef7dffbfdebffd7ffff else 0xebfdfefebfffffffebffffffffffffbfbbfffffffffffffffffffffebffdffffffef7dffffbffbfd) else (if p < 19 then 0xfffffffffffffffffbfffffffffffffffbfaffffbfffbffffffffffffffeefffffffffffffffffff else 0xd5631fff5d7f618d7fff5fdfd843dfff77f8e230ffffffffffffffffffffffffffffffffffffffff)) else (if p < 22 then (if p < 21 then 0xffbf5577bfffffefffba5dfffffffdd5631ff75fffbfdffffeffd7defbffffbffeefff5dffeffffd else 0xfffff7fffbffdddfffffff6ffdf7fffffbffffffffbfef77ddde3fdaf7ffffdfffefff577feff7fe) else (if p < 23 then 0xffffff7ff5dd7fffffff7ffd5bffffffffffffffffeffdf5ffffffff77ffffbfefffdfdebfdbe7ff else 0xfffffffffffffffffffffffffffffbfffdfff775ffffffffffffffff5effffffffffffffffffffff))) else (if p < 28 then (if p < 26 then (if p < 25 then 0xffd75bafff8a7ff2e6bbffc2afdcfdaefff98bf72f7beafbffffffffffffffffffffbfffffffffff else 0xbfdff9e2bebfff7ffeffbe9f5ffffbffd7fffbbb2aefaffd75bafff8a7fbffcabffd7fffbbbbaefb) else (if p < 27 then 0xfffffefffffdfff9e3ffafeffffffebfffa7d5fffffffffffbfff75bffffbaffffdf7fffffffffff else 0xffffffffff7feffffffffffff7ffffffffffffffbffffffff7efdfffffffffffbfff75fffffbbf7f)) else (if p < 30 then (if p < 29 then 0xbffffffff7fffffdfffffffffffdfdbfffffffff7fffffffffffeffffff7efdffffeffffffffdd7f else 0xf7f7fbbfffbed55dfc60f77ffbee55ddceaf7fff50140ffffffffffffff7ffffffdfffffff7fefff) else (if p < 31 then 0xbedffffffffeeeeffdd77dcd5fddec7dffed5ffffeffffffdfb97ff75df7357ff731f7f77fffef7f else 0x77ffffffffb5fffffffffedffffffffeeefffffffffff7ffeaffffefffdffd75f7fddffffffb5fff))))
def ptMaskPart2 (p : ℕ) := (if p < 40 then (if p < 36 then (if p < 34 then (if p < 33 then 0xffbfffffffffffffffffffffffefffffffffffffffffffffffffffb7fffaffffefffdfffff7d7dff else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffdfffbfffff) else (if p < 35 then 0xfffbfbbfffffdf5fffffbeffffbbfbbfeaafbbfbffeaaf5fd5ffffffffffffffffffffffffffffff else 0xffffffffffabbffff5d3f5fefffebafd7ffefeeffffffffdf5fffffbefffabbffffdd7f5feeaebd5)) else (if p < 38 then (if p < 37 then 0xfeff7ffddfbffffffffffffffffffffeffffbeebffdddfffd7fffd5fffffefffefefd7ffddfbffbf else 0xfffbbefffffffffffffffffffffffffffff7ffffff7ffffdeffafffffdddfbffff5fdbf57efffffe) else (if p < 39 then 0x77ffefd7f7fffffffffbfffbbefffffffffffffffffffffffffffbf7ffbef57f7fffffffffbfffff else 0xffffefdd15e377ffff11fbf7f40180fffffffffffffbffffbffffffffffffffffeffffffffffffbf))) else (if p < 44 then (if p < 42 then (if p < 41 then 0xdf7beebf75777fbefbab567bffbbffeefffffbfffffbfdf7ffeebafdf9ddfeff7fffab577fffabba else 0xdd7f7fff7dd77fffff7ffab7bfff77ffffffffbbffffffaffffffeff7775fd7ffdf75dffffff7fbf) else (if p < 43 then 0x7ffbafffffffffdfffffffffffffabffffffffffdffeedefefddffffffffefffffffebfffdffbffd else 0xffffffffffffffffffffffffffdfffffd7fefbffffffdffffffffabfffffffffffffffffffffffff)) else (if p < 46 then (if p < 45 then 0xf5fcbfeff7fffbfbafffbef0af12fbc2bd4eabaaffffffffffffffffffffffffffffffffffffffff else 0xefffff57fbd5fffeffddffff6bffffbabfdfd7fffdffaf7fbef7ffff2bffffffffefd5eeecafffff) else (if p < 47 then 0xffbfffff5deafffefefff57ffd5fdaefffdffff6bffffbabfffd77ffdffffffbeffffafffffd77bb else 0xfffffffffffffe7ffffbfffffffffefffffffffffffffffffffffffffffffffbbfffffffffefffff))))
def ptMaskPart3 (p : ℕ) := 0x3dfffffdfefffffff7fffdffffffff7fffffffffffffdfffffffffffbfffffffffff
def ptMask (i : ℕ) :=
  let p := i/32
  (((if p < 32 then (if p < 16 then ptMaskPart0 p else ptMaskPart1 p) else (if p < 48 then ptMaskPart2 p else ptMaskPart3 p))) >>> (10*(i%32))) % 1024
def pt : Directory := ⟨ptStart,fun i => ptStart (i+1),ptValue,ptMask⟩
end SinglePass.Parents


namespace SinglePass.Parents
def encode (u : List ℕ) := 10^u.length+Nat.ofDigits 10 u.reverse
open Packed
def decode : ℕ → ℕ → List ℕ → List ℕ
  | 0,_,out => out
  | k+1,n,out => if n<10 then out else
    forceNat (n%10) fun d => forceNat (n/10) fun q => decode k q (d::out)
def readWord (dir : Directory) (i : ℕ) := forceNat (dir.value i) fun n => decode 9 n []
def bucket (u : List ℕ) := u.getLast?.getD 10
def lookup (dir : Directory) (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,lo,_ => lo
  | k+1,lo,hi =>
    if lo ≥ hi then lo else
    forceNat ((lo+hi)/2) fun m =>
    if dir.value m < v then lookup dir v k (m+1) hi else lookup dir v k lo m
def hasParent (dir : Directory) (w : List ℕ) :=
  let u := w.dropLast
  let d := w.getLast?.getD 10
  let b := bucket u
  let i := lookup dir (encode u) 15 (dir.start b) (dir.stop b)
  decide (dir.start b ≤ i ∧ i < dir.stop b ∧ readWord dir i = u) && (dir.flags i).testBit d

def enumer (dir : Directory) (b d : ℕ) : List (List ℕ) :=
  (List.range' (dir.start b) (dir.stop b-dir.start b)).filterMap fun i =>
    if (dir.flags i).testBit d then some (readWord dir i) else none

theorem included {dir : Directory} (u : List ℕ) (d : ℕ) (reg : hasParent dir (u++[d]) = true) :
    u ∈ enumer dir (bucket u) d := by
  simp only [hasParent,List.dropLast_append_of_ne_nil (by simp : [d] ≠ []),List.dropLast_singleton,
    List.append_nil,List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.getD_some] at reg
  obtain ⟨hb,hd⟩ := Bool.and_eq_true_iff.mp reg
  obtain ⟨lo,hi,w⟩ := of_decide_eq_true hb
  apply List.mem_filterMap.mpr
  refine ⟨_,List.mem_range'_1.mpr ⟨lo,by omega⟩,?_⟩
  simp only [hd,if_true,w]

def choices (dir : Directory) : List ℕ → List (List ℕ)
  | [d] => (List.range 11).flatMap (fun b => enumer dir b d)
  | [a,d] => (enumer dir a d).map List.dropLast
  | _ => []

theorem choices_mem {dir : Directory} {p s : List ℕ} (size : s.length = 1 ∨ s.length = 2)
    (digits : ∀ a ∈ p, a < 10) (reg : hasParent dir (p++s) = true) : p ∈ choices dir s := by
  rcases size with h | h
  · obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp h
    change p ∈ (List.range 11).flatMap _
    apply List.mem_flatMap.mpr
    refine ⟨bucket p,List.mem_range.mpr ?_,included p d reg⟩
    cases e : p.getLast? with
    | none => simp [bucket,e]
    | some a =>
      have bound := digits a (List.mem_of_getLast? e)
      simp [bucket,e]; omega
  · obtain ⟨a,d,rfl⟩ := List.length_eq_two.mp h
    have chk : hasParent dir ((p++[a])++[d]) = true := by simpa [List.append_assoc] using reg
    have got := included (p++[a]) d chk
    have eq : bucket (p++[a]) = a := by simp [bucket]
    rw [eq] at got
    exact List.mem_map.mpr ⟨p++[a],got,by simp⟩

end SinglePass.Parents

namespace SinglePass.CompactDeep
open SinglePass.Packed OMA.S_oeis_a306384
def hrows (s : List ℕ) := (openEnds head s 3 head.root).map (fun p => ((0,p.reverse) : Record))
def trows (s : List ℕ) := (Parents.choices Parents.pt s.reverse).map (fun p =>
  let t := p++s.reverse
  ((t.length,t) : Record))
def check (s : List ℕ) :=
  radixWith 1 (hrows s) fun hh =>
  radixWith 4 (trows s) fun tt =>
  let rect := fun w => makeRect (readB 1 0 hh) (readB 4 w tt) w
  auditStream 3072 ((List.range 10).map rect) nilBatch

def Claim := ∀ h ∈ fullPaths head 5 true, ∀ t ∈ fullPaths tail 8 false, ∀ g < h.length,
    3 ≤ h.length-g →
    let p := h.take g
    let raw := t ++ p.reverse
    7 ≤ raw.length → raw.length ≤ 16 → h <+: padded raw.reverse →
    alternative (Nat.ofDigits 10 raw)

theorem complete (treg : ∀ {w}, w ∈ fullPaths tail 8 false → Parents.hasParent Parents.pt w = true) (cert : ∀ s : List ℕ, s.length=2 → (∀ d ∈ s, d < 10) → check s = true) : Claim := by

  intro h hm t tm g hg deep
  dsimp only
  intro len ub pref
  by_cases zero : g = 0
  · subst g
    simpa using tails_done t tm t.length le_rfl
  obtain ⟨_,hs,hv,_⟩ := full_info hm
  obtain ⟨_,ts,tv,_⟩ := full_info tm
  let p := h.take g
  let s := h.drop g
  have plen : p.length = g := by simp [p,Nat.min_eq_left hg.le]
  have slen : s.length = h.length-g := List.length_drop ..
  have hps : h = p++s := (List.take_append_drop g h).symm
  have en : (t++p.reverse).reverse = p ++ t.reverse := by simp
  change h <+: padded (t++p.reverse).reverse at pref
  have pre : h <+: (t++p.reverse).reverse :=
    List.prefix_of_prefix_length_le pref (List.prefix_append _ _) (by simp; simp [p] at len; omega)
  rw [en,hps] at pre
  obtain ⟨suffix,eq⟩ := pre
  have tailEq : s++suffix = t.reverse := List.append_cancel_left (by simpa only [List.append_assoc] using eq)
  have st : s = t.reverse.take s.length := List.prefix_iff_eq_take.mp ⟨suffix,tailEq⟩
  let u := s.take 2
  have ul : u.length = 2 := by dsimp [u]; simp; omega
  have up : u <+: t.reverse := (List.take_prefix 2 s).trans ⟨suffix,tailEq⟩
  obtain ⟨rr,eqt⟩ := up
  have tr : t = rr.reverse++u.reverse := by rw [←List.reverse_append,eqt,List.reverse_reverse]
  have hvp (a : ℕ) (ma : a ∈ p) := hv a ((List.take_sublist g h).subset ma)
  have dn : s.drop 2 ≠ [] := by intro n; have L := congrArg List.length n; simp at L; omega
  have splitHead : h = (p++u)++s.drop 2 := by simpa only [u,List.append_assoc,List.take_append_drop] using hps
  have path := full_in_paths (by decide : head.offset ≤ head.root) hm
  have hi := internal_before (splitHead ▸ path) dn
  have hh : (0,p.reverse) ∈ hrows u := by
    exact List.mem_map.mpr ⟨p,openEnds_mem hi (by omega) hvp,rfl⟩
  have rv (a : ℕ) (ha : a ∈ rr.reverse) := tv a (tr ▸ List.mem_append_left u.reverse ha)
  have tailPath := Parents.choices_mem (Or.inr (by simpa using ul) : u.reverse.length = 1 ∨ u.reverse.length = 2)
    rv (tr ▸ treg tm)
  have ht : (t.length,t) ∈ trows u := by
    exact List.mem_map.mpr ⟨_,tailPath,by simp [←tr]⟩
  have dv (a : ℕ) (ma : a ∈ p.reverse) := hv a ((List.take_sublist g h).subset (List.mem_reverse.mp ma))
  have htrack := radix_tracks (depth:=1) _ hh (by simp; omega) dv
  have ttrack := radix_tracks (depth:=4) _ ht (by omega) tv
  have cover := rect_tracks htrack ttrack rfl (by simp; omega) dv tv
  have chk := cert u ul (fun d hd => hv d ((List.drop_sublist g h).subset ((List.take_sublist 2 s).subset hd)))
  simp only [check,radixWith_eq] at chk
  left
  apply auditStream_hits _ _ _ chk
  right
  exact ⟨_,List.mem_map.mpr ⟨t.length,List.mem_range.mpr (by omega),rfl⟩,cover⟩
end SinglePass.CompactDeep

namespace SinglePass.Parents
def endings (dir : Directory) (z : ℕ) := (choices dir [z]).map (·++[z])

theorem endings_mem {dir : Directory} {w : List ℕ} {z : ℕ}
    (digits : ∀ a ∈ w, a < 10) (reg : hasParent dir w = true)
    (last : w.getLast? = some z) : w ∈ endings dir z := by
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp last
  subst w
  exact List.mem_map.mpr ⟨p,choices_mem (Or.inl rfl) (fun a ha => digits a (List.mem_append_left _ ha)) reg,rfl⟩

def headEnds (d : ℕ) := endings ph (d/2) ++ endings ph (d/2+5)
def tailEnds (d : ℕ) := endings pt (d/2+5*(d%2))
end SinglePass.Parents

namespace SinglePass.CompactTouch
open SinglePass.Packed OMA.S_oeis_a306384
def grade (cap : ℕ) (offset v : ℤ) := if v < -offset then cap+1 else min cap ((offset+v).toNat/20)
def needed (cap a b : ℕ) := decide (cap < a ∨ cap < b ∨ a+b < cap)
theorem graded {cap : ℕ} {u v x y : ℤ} (off : x+y+1 = 20*(cap:ℤ))
    (ok : needed cap (grade cap x u) (grade cap y v) = false) : 0 < u+v := by
  have limits := of_decide_eq_false ok
  simp only [grade] at limits
  split at limits <;> split at limits <;> omega
def edge (h : List ℕ) (c : ℕ) := (2*h.getLast?.getD 0+c)%10
def tailEdge (t : List ℕ) := (doubledPiece false 0 t).getLast?.getD 0
def high (h : List ℕ) (d : ℕ) :=
  cutHeadGain h (scan none (doubledPiece true (d%2) h) (some d)) [] []
def low (t : List ℕ) (d : ℕ) :=
  cutTailGain t (scan none (doubledPiece false 0 t) (some d)) []
def headRec (d : ℕ) (h : List ℕ) : List Record :=
  if edge h (d%2) = d then [(grade 10 119 (high h d),h.reverse)] else []
def tailRec (d : ℕ) (t : List ℕ) : List Record :=
  if tailEdge t = d ∧ (doubleColumns 0 t).2 = d%2 then [(10*grade 10 80 (low t d)+t.length,t)] else []
def hStore (d : ℕ) := radixTree 4 ((Parents.headEnds d).flatMap (headRec d))
def tStore (d : ℕ) := radixTree 7 ((Parents.tailEnds d).flatMap (tailRec d))
def cellsToCheck (hh tt : Buckets) :=
  (List.range 12).flatMap fun a => (List.range 12).flatMap fun b =>
    if needed 10 a b then (List.range 10).map fun w => makeRect (readB 4 a hh) (readB 7 (10*b+w) tt) w else []
def tileCheck (d : ℕ) :=
  radixWith 4 ((Parents.headEnds d).flatMap (headRec d)) fun hh =>
  radixWith 7 ((Parents.tailEnds d).flatMap (tailRec d)) fun tt =>
  auditStream 6144 ((cellsToCheck hh tt).filter (fun b => b.size != 0)) nilBatch

theorem done (hreg : ∀ {w}, w ∈ fullPaths head 5 true → Parents.hasParent Parents.ph w = true)
    (treg : ∀ {w}, w ∈ fullPaths tail 8 false → Parents.hasParent Parents.pt w = true) (cert : ∀ d, d < 10 → tileCheck d = true) : TouchClaim := by
  intro h hm t tm joined
  let c := (doubleColumns 0 t).2
  obtain ⟨hne,hw,hv,hnz⟩ := full_info hm
  obtain ⟨tne,tw,tv,_⟩ := full_info tm
  have hc : c ≤ 1 := doubleColumns_carry (by decide) tv
  let d := edge h c
  have dig : d < 10 := Nat.mod_lt _ (by decide)
  have both := of_decide_eq_true joined
  change (doubledPiece true c h).getLast? = (doubledPiece false 0 t).getLast? at both
  have hp : (doubledPiece true c h).getLast? = some d := doubled_edge h hne c
  have et : (doubledPiece false 0 t).getLast? = some d := both.symm.trans hp
  have dc : d%2 = c := by dsimp [d,edge]; omega
  let a := grade 10 119 (high h d)
  let b := grade 10 80 (low t d)
  have abound (v o : ℤ) : grade 10 o v < 12 := by unfold grade; split <;> omega
  let n := Nat.ofDigits 10 (t++h.reverse)
  change alternative n
  cases keep : needed 10 a b with
  | false =>
    right
    have raw := canonical_halves h t hne (hnz rfl) hv tv
    apply cut_descent n h t [] [] [] raw List.nil_prefix List.nil_prefix List.nil_prefix
    have gh := graded (by decide : (119:ℤ)+80+1 = 20*((10:ℕ):ℤ)) keep
    have hp2 : (doubledPiece true (doubleColumns 0 t).2 h).getLast? = some d := hp
    simpa only [high,low,headKept,tailKept,dc,hp2,et] using gh
  | true =>
    left
    have hm' : h ∈ Parents.headEnds d := by
      obtain ⟨r,z,eq⟩ := last_split h hne
      have last : h.getLast? = some z := by simp [eq]
      have zbound := hv z (List.mem_of_getLast? last)
      have hd : d = (2*z+c)%10 := by simp [d,edge,last]
      have ends := Parents.endings_mem hv (hreg hm) last
      apply List.mem_append.mpr
      rcases (show z = d/2 ∨ z = d/2+5 by omega) with hz | hz
      · exact Or.inl (hz ▸ ends)
      · exact Or.inr (hz ▸ ends)
    have tm' : t ∈ Parents.tailEnds d := by
      obtain ⟨r,z,eq⟩ := last_split t tne
      have last : t.getLast? = some z := by simp [eq]
      have zbound := tv z (List.mem_of_getLast? last)
      have carry := doubleColumns_carry (by decide : 0 ≤ 1) (fun x hx => tv x (eq ▸ List.mem_append_left [z] hx))
      have ctop : c = (2*z + (doubleColumns 0 r).2)/10 := by simp [c,eq,doubleColumns_append,doubleColumns]
      have dtop : (2*z + (doubleColumns 0 r).2)%10 = d := by simpa [eq,doubledPiece,doubleColumns_append,doubleColumns] using et
      have hz : z = d/2+5*(d%2) := by omega
      simpa only [Parents.tailEnds,←hz] using Parents.endings_mem tv (treg tm) last
    have hh : (a,h.reverse) ∈ (Parents.headEnds d).flatMap (headRec d) := by
      exact List.mem_flatMap.mpr ⟨h,hm',by simp [headRec,dc,a,d]⟩
    have tt : (10*b+t.length,t) ∈ (Parents.tailEnds d).flatMap (tailRec d) := by
      exact List.mem_flatMap.mpr ⟨t,tm',by simp [tailRec,tailEdge,et,dc,b,c]⟩
    have vr (x : ℕ) (mx : x ∈ h.reverse) := hv x (List.mem_reverse.mp mx)
    have htrack := radix_tracks (depth:=4) _ hh (by simp; omega) vr
    have ttrack := radix_tracks (depth:=7) _ tt (by omega) tv
    have cover := rect_tracks htrack ttrack rfl (by simp; omega) vr tv
    have valid := cert d dig
    simp only [tileCheck,radixWith_eq] at valid
    apply auditStream_hits _ _ _ valid
    right
    refine ⟨_,List.mem_filter.mpr ⟨?_,?_⟩,cover⟩
    · apply List.mem_flatMap.mpr
      refine ⟨a,List.mem_range.mpr (abound ..),?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨b,List.mem_range.mpr (abound ..),?_⟩
      simp only [keep,if_true]
      exact List.mem_map.mpr ⟨t.length,List.mem_range.mpr (by omega),rfl⟩
    · obtain ⟨i,hi,_⟩ := cover
      exact bne_iff_ne.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hi))
end SinglePass.CompactTouch

namespace SinglePass.FastGain
def hint (y : ℕ) : List ℕ := if y=0 then [] else [y-1]
def lastCredit (n : ℕ) (empty : Bool) (y : ℕ) :=
  if y=0 ∨ (empty ∧ y=1) then ceiling head n else
    ceiling head (if n < head.offset then n else child head n (y-1))

theorem credit_eq (hx : List ℕ) (y : ℕ) :
    worst head (trimLeading (hx++hint y)) =
    lastCredit (readNode head head.root (trimLeading hx)) (trimLeading hx).isEmpty y := by
  cases y with
  | zero => simp [hint,lastCredit,worst]
  | succ z =>
    change worst head (trimLeading (hx++[z])) = _
    by_cases empty : trimLeading hx = []
    · change hx.dropWhile (· == 0) = [] at empty
      cases z with
      | zero => simp [trimLeading,empty,List.dropWhile_append,lastCredit,worst,readNode]
      | succ z => simp [trimLeading,empty,List.dropWhile_append,lastCredit,worst,readNode]
    · have hne : ¬hx.dropWhile (· == 0) = [] := empty
      simp only [trimLeading,List.dropWhile_append,hne,if_false,worst,read_join,readNode,lastCredit,
        List.isEmpty_eq_false_iff.mpr hne,Bool.false_eq_true,false_and,Nat.succ_ne_zero,false_or,
        if_false,Nat.add_sub_cancel]
end SinglePass.FastGain

namespace SinglePass.CompactShallow
open SinglePass.Packed
def slots (b : ℕ) := if b>30 then 2^32-1 else (2^(30-b)-1) ||| 2^31
theorem slots_live (a b : Fin 32) : CompactTouch.needed 30 a b → (slots b).testBit a := by
  revert a b
  decide +kernel
def gates : List (ℕ × LaneGroup) → ℕ
  | [] => 0
  | (key,_)::ls => ((slots (key/10%32)) <<< (32*(key/10/32))) ||| gates ls

theorem gates_live (key a : ℕ) {g : LaneGroup} {ls : List (ℕ × LaneGroup)}
    (mem : (key,g) ∈ ls) (bnd : a<32) (ok : CompactTouch.needed 30 a (key/10%32)) :
    (gates ls).testBit (32*(key/10/32)+a) := by
  induction ls with
  | nil => simp at mem
  | cons r rs ih =>
    obtain ⟨k,v⟩ := r
    simp only [gates,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp mem with e|rest
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      left
      rw [Nat.testBit_shiftLeft]
      have h := slots_live ⟨a,bnd⟩ ⟨key/10%32,Nat.mod_lt _ (by decide)⟩ ok
      simpa using h
    · exact Or.inr (ih rest)
end SinglePass.CompactShallow

namespace SinglePass.CompactShallow
open SinglePass.Packed OMA.S_oeis_a306384
open CompactTouch (grade needed graded)
def top (s : List ℕ) := s.head?.getD 0
def hint (y : ℕ) : List ℕ := if y=0 then [] else [y-1]
def firstCode (r : List ℕ) := (r.head?.map (·+1)).getD 0
theorem tailTop {s t : List ℕ} (sn : s ≠ []) (pr : s <+: t.reverse) (tn : t ≠ [])
    (vt : ∀ a ∈ t, a < 10) : ∃ k < 2, (doubleColumns 0 t).2 = top s / 5 ∧
    (doubledPiece false 0 t).getLast? = some ((2*top s+k)%10) := by
  obtain ⟨r,d,rfl⟩ := last_split t tn
  obtain ⟨v,a,rfl⟩ := List.exists_cons_of_ne_nil sn
  obtain ⟨u,eq⟩ := pr
  have eqd : v = d := by simpa using congrArg List.head? eq
  subst v
  have rk := doubleColumns_carry (by decide : 0 ≤ 1) (fun x hx => vt x (List.mem_append_left _ hx))
  refine ⟨(doubleColumns 0 r).2,by omega,?_,?_⟩
  · simp only [top,List.head?_cons,Option.getD_some,doubleColumns_append,doubleColumns]
    omega
  · simp [doubledPiece,top,doubleColumns_append,doubleColumns]

theorem getHint (w : List ℕ) (valid : ∀ d ∈ w, d < 10) :
    firstCode w < 11 ∧ hint (firstCode w) <+: w := by
  cases w with
  | nil => simp [firstCode,hint]
  | cons d w =>
    have hd := valid d (by simp)
    simp [firstCode,hint,Nat.succ_ne_zero]
    omega


def digit (s : List ℕ) (k : ℕ) := (2*top s+k)%10
def signature (m : Bool) (y : ℕ) := m.toNat*11+y
def hKey (m : Bool) (y a : ℕ) := 32*signature m y + a
def tKey (m : Bool) (y b width : ℕ) := 10*(32*signature m y + b) + width

def headRows (s : List ℕ) (k : ℕ) (p : List ℕ) : List Record :=
  if p.isEmpty then [] else
    let e := digit s k
    let dh := doubledPiece true (top s/5) p
    let m := dh.getLast? == some e
    let hx := scan none dh (some e)
    (List.range 11).map (fun y => (hKey m y (grade 30 519 (cutHeadGain p hx s (hint y))),p.reverse))

def tailRecord (s : List ℕ) (t dt : List ℕ) (m : Bool) : Record :=
  let tx := scan none dt (if m then dt.getLast? else none)
  (tKey m (firstCode tx.reverse) (grade 30 80 (cutTailGain t tx [])) t.length,t)
def tailRows (s : List ℕ) (k : ℕ) (r : List ℕ) : List Record :=
  let t := r++s.reverse
  let dt := doubledPiece false 0 t
  if dt.getLast? = some (digit s k) then [tailRecord s t dt false,tailRecord s t dt true] else []
def heads (s : List ℕ) (k : ℕ) := (Parents.choices Parents.ph s).flatMap (headRows s k)
def fastRows (mask : ℕ) (s : List ℕ) (k : ℕ) (p : List ℕ) : List Record :=
  if p.isEmpty then [] else
    let e := digit s k
    let dh := doubledPiece true (top s/5) p
    let m := dh.getLast? == some e
    let hx := trimLeading (scan none dh (some e))
    forceNat (100*p.length + lowBound head (p++s)) fun base =>
    forceNat (100*hx.length) fun cost =>
    forceNat (readNode head head.root hx) fun node =>
    (List.range 11).filterMap fun y =>
      let a := grade 30 519 ((base : ℤ) - ((cost + FastGain.lastCredit node hx.isEmpty y : ℕ) : ℤ))
      let key := hKey m y a
      if mask.testBit key then some (key,p.reverse) else none

def gatedHeads (mask : ℕ) (s : List ℕ) (k : ℕ) :=
  (Parents.choices Parents.ph s).flatMap (fastRows mask s k)

theorem gated_mem {mask key : ℕ} {word s : List ℕ} {k : ℕ}
    (hm : (key,word) ∈ heads s k) (allow : mask.testBit key = true) :
    (key,word) ∈ gatedHeads mask s k := by
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hm
  refine List.mem_flatMap.mpr ⟨p,hp,?_⟩
  by_cases empty : p.isEmpty = true
  · simp [headRows,empty] at hr
  simp only [headRows,empty,if_false] at hr
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp hr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  simp only [fastRows,empty,if_false,forceNat_eq]
  apply List.mem_filterMap.mpr
  use y,hy
  simp only [cutHeadGain,show hint y = FastGain.hint y from rfl,FastGain.credit_eq] at allow ⊢
  simp only [allow,if_true]

def tails (s : List ℕ) (k : ℕ) := (Parents.choices Parents.pt s.reverse).flatMap (tailRows s k)
def pairBatch (h t : ℕ × LaneGroup) : List Batch :=
  if h.1/32 = t.1/10/32 ∧ needed 30 (h.1%32) (t.1/10%32) then [makeRect h.2 t.2 (t.1%10)] else []
def allPairs (hh tt : List (ℕ × LaneGroup)) := hh.flatMap fun h => tt.flatMap (pairBatch h)
def selectRows (matchKey : ℕ → Bool) : List (ℕ × LaneGroup) → List (ℕ × LaneGroup) →
    (List (ℕ × LaneGroup) → α) → α
  | [],acc,f => f acc
  | r::rs,acc,f =>
    if matchKey r.1 then selectRows matchKey rs (r::acc) f else selectRows matchKey rs acc f

theorem selectRows_eq (p : ℕ → Bool) (rs acc : List (ℕ × LaneGroup)) (f : List (ℕ × LaneGroup) → α) :
    selectRows p rs acc f = f ((rs.filter (fun r => p r.1)).reverse ++ acc) := by
  induction rs generalizing acc with
  | nil => simp [selectRows]
  | cons r rs ih => cases h : p r.1 <;> simp [selectRows,h,ih,List.append_assoc]

def matchingPairs (hh tt : List (ℕ × LaneGroup)) := (List.range 22).flatMap fun sig =>
  selectRows (fun i => i/32 == sig) hh [] fun heads =>
  selectRows (fun i => i/10/32 == sig) tt [] fun tails => allPairs heads tails

theorem matchingPairs_mem {hh tt : List (ℕ × LaneGroup)} {h t : ℕ × LaneGroup} {batch : Batch}
    (hi : h ∈ hh) (ti : t ∈ tt) (same : h.1/32 = t.1/10/32) (bounded : h.1/32 < 22)
    (b : batch ∈ pairBatch h t) : batch ∈ matchingPairs hh tt := by
  apply List.mem_flatMap.mpr
  use h.1/32,List.mem_range.mpr bounded
  simp only [selectRows_eq,List.append_nil]
  apply List.mem_flatMap.mpr
  exact ⟨h,List.mem_reverse.mpr (List.mem_filter.mpr ⟨hi,by simp⟩),
    List.mem_flatMap.mpr ⟨t,List.mem_reverse.mpr (List.mem_filter.mpr ⟨ti,by simp [same]⟩),b⟩⟩
def check (s : List ℕ) (k : ℕ) :=
  radixWith 13 (tails s k) fun tt =>
  let gs := groupsB 13 tt
  forceNat (gates gs) fun mask =>
  if mask=0 then true else
    radixWith 10 (gatedHeads mask s k) fun hh =>
    auditStream 3072 (matchingPairs (groupsB 10 hh) gs) nilBatch

theorem pair_hits {s p t : List ℕ} {k y a b : ℕ} {m : Bool}
    (hm : (hKey m y a,p.reverse) ∈ heads s k) (tm : (tKey m y b t.length,t) ∈ tails s k)
    (yb : y < 11) (ab : a < 32) (bb : b < 32) (tw : t.length < 10)
    (active : needed 30 a b = true) (dv : ∀ x ∈ p.reverse, x < 10) (tv : ∀ x ∈ t, x < 10)
    (fit : t.length+p.reverse.length ≤ 17) (ok : check s k = true) : hits (Nat.ofDigits 10 (t++p.reverse)) := by
  let hi := hKey m y a
  let ti := tKey m y b t.length
  let tt := readB 13 ti (radixTree 13 (tails s k))
  have ttrack : GroupTracks tt t := radix_tracks _ tm (by omega) tv
  have hb : m.toNat ≤ 1 := by cases m <;> decide
  have hfit : hi < 2^10 := by dsimp [hi,hKey,signature]; omega
  have tfit : ti < 2^13 := by dsimp [ti,tKey,signature]; omega
  have tl : tt.size ≠ 0 := by obtain ⟨i,hi,_⟩ := ttrack; omega
  have tp := groupsB_mem _ _ _ tfit tl
  have hsig : hi/32 = ti/10/32 := by dsimp [hi,ti,hKey,tKey]; omega
  have hg : hi%32 = a := by dsimp [hi,hKey]; omega
  have tg : ti/10%32 = b := by dsimp [ti,tKey]; omega
  have width : ti%10 = t.length := by dsimp [ti,tKey]; omega
  let mask := gates (groupsB 13 (radixTree 13 (tails s k)))
  have bit := gates_live ti a tp ab (tg ▸ active)
  have heq : 32*(ti/10/32)+a = hi := by omega
  have kept : (hi,p.reverse) ∈ gatedHeads mask s k := gated_mem hm (heq ▸ bit)
  let hh := readB 10 hi (radixTree 10 (gatedHeads mask s k))
  have htrack : GroupTracks hh p.reverse := radix_tracks _ kept (by omega) dv
  have hl : hh.size ≠ 0 := by obtain ⟨i,hi,_⟩ := htrack; omega
  have hp := groupsB_mem _ _ _ hfit hl
  have nonzero : mask ≠ 0 := by intro z; rw [←heq] at kept; change (gates _).testBit _ = true at bit; change mask.testBit _ = true at bit; rw [z] at bit; simp at bit
  simp only [check,radixWith_eq,forceNat_eq,show gates (groupsB 13 (radixTree 13 (tails s k))) ≠ 0 from nonzero,if_false] at ok
  apply auditStream_hits _ _ _ ok
  right
  refine ⟨makeRect hh tt t.length,matchingPairs_mem hp tp hsig (by dsimp [hi,hKey,signature]; omega) ?_,
    rect_tracks htrack ttrack rfl fit dv tv⟩
  change _ ∈ pairBatch (hi,hh) (ti,tt)
  simp [pairBatch,hsig,hg,tg,width,active]
def Claim := ∀ h ∈ fullPaths head 5 true, ∀ t ∈ fullPaths tail 8 false, ∀ g < h.length,
    h.length-g ≤ 2 →
    let p := h.take g
    let raw := t ++ p.reverse
    7 ≤ raw.length → raw.length ≤ 16 → h <+: padded raw.reverse →
    alternative (Nat.ofDigits 10 raw)

theorem complete (hreg : ∀ {w}, w ∈ fullPaths head 5 true → Parents.hasParent Parents.ph w = true)
    (treg : ∀ {w}, w ∈ fullPaths tail 8 false → Parents.hasParent Parents.pt w = true) (cert : ∀ s : List ℕ, (s.length = 1 ∨ s.length = 2) → (∀ d ∈ s, d < 10) → ∀ k < 2, check s k = true) : Claim := by
  intro h hm t tm g hg shallow
  dsimp only
  intro len ub pref
  by_cases zero : g = 0
  · subst g
    simpa using tails_done t tm t.length le_rfl
  obtain ⟨hne,hs,hv,hnz⟩ := full_info hm
  obtain ⟨tne,ts,tv,_⟩ := full_info tm
  let p := h.take g
  let s := h.drop g
  have plen : p.length = g := by simp [p,Nat.min_eq_left hg.le]
  have slen : s.length = h.length-g := List.length_drop ..
  have hps : h = p++s := (List.take_append_drop g h).symm
  have en : (t++p.reverse).reverse = p ++ t.reverse := by simp
  change h <+: padded (t++p.reverse).reverse at pref
  have pre : h <+: (t++p.reverse).reverse :=
    List.prefix_of_prefix_length_le pref (List.prefix_append _ _) (by simp; simp [p] at len; omega)
  rw [en,hps] at pre
  obtain ⟨suffix,eq⟩ := pre
  have tailEq : s++suffix = t.reverse := List.append_cancel_left (by simpa only [List.append_assoc] using eq)
  have ss : s <+: t.reverse := ⟨suffix,tailEq⟩
  have st : s = t.reverse.take s.length := List.prefix_iff_eq_take.mp ss
  have sn : s ≠ [] := by intro e; rw [e] at slen; simp at slen; omega
  have pn : p ≠ [] := by intro e; rw [e] at plen; simp at plen; omega
  have vp (a : ℕ) (ma : a ∈ p) := hv a ((List.take_sublist g h).subset ma)
  have nz : p.head? ≠ some 0 := by
    have hz := hnz rfl
    rw [hps] at hz
    obtain ⟨d,r,e⟩ := List.exists_cons_of_ne_nil pn
    simpa only [e,List.cons_append,List.head?_cons] using hz
  have raw := canonical_halves p t pn nz vp tv
  obtain ⟨k,hk,carry,last⟩ := tailTop sn ss tne tv
  let e := (2*top s+k)%10
  let dh := doubledPiece true (top s/5) p
  let dt := doubledPiece false 0 t
  change dt.getLast? = some e at last
  let m := dh.getLast? == some e
  let hx := scan none dh (some e)
  let tx := scan none dt (if m then dt.getLast? else none)
  have sameH : headKept p t = hx := by
    unfold headKept
    rw [carry]
    change scan none dh dt.getLast? = hx
    rw [last]
  have sameT : tailKept p t = tx := by
    unfold tailKept
    rw [carry]
    change scan none dt dh.getLast? = tx
    by_cases mm : m = true
    · have eq' : dh.getLast? = some e := beq_iff_eq.mp mm
      simp only [tx,mm,if_true,last,eq']
    · have dif : dh.getLast? ≠ dt.getLast? := by
        intro q
        exact mm (beq_iff_eq.mpr (q.trans last))
      simpa only [tx,if_neg mm] using (boundary_modes dt dh.getLast?).resolve_right dif
  let y := firstCode tx.reverse
  have ⟨yb,ypr⟩ := getHint tx.reverse (fun d hd => doubleColumns_digits 0 t d
    ((scan_sublist _ _ _).subset (List.mem_reverse.mp hd)))
  change y < 11 at yb
  change hint y <+: tx.reverse at ypr

  let vh := cutHeadGain p hx s (hint y)
  let vt := cutTailGain t tx []
  let a := grade 30 519 vh
  let b := grade 30 80 vt
  cases live : needed 30 a b with
  | false =>
    right
    apply cut_descent _ p t s (hint y) [] raw ss (sameT ▸ ypr) List.nil_prefix
    rw [sameH,sameT]
    exact graded (by decide : (519:ℤ)+80+1 = 20*((30:ℕ):ℤ)) live
  | true =>
    left
    have tsplit : t = suffix.reverse++s.reverse := by rw [←List.reverse_append,tailEq,List.reverse_reverse]
    have headPath := Parents.choices_mem (show s.length=1 ∨ s.length=2 by omega) vp (hps ▸ hreg hm)
    have tailPath := Parents.choices_mem (show s.reverse.length=1 ∨ s.reverse.length=2 by simp; omega)
      (fun x hx => tv x (tsplit ▸ List.mem_append_left s.reverse hx)) (tsplit ▸ treg tm)
    have mh : (hKey m y a,p.reverse) ∈ heads s k := by
      apply List.mem_flatMap.mpr
      refine ⟨p,headPath,?_⟩
      simp only [headRows,List.isEmpty_eq_false_iff.mpr pn,Bool.false_eq_true,if_false]
      exact List.mem_map.mpr ⟨y,List.mem_range.mpr yb,rfl⟩
    have mt : (tKey m y b t.length,t) ∈ tails s k := by
      apply List.mem_flatMap.mpr
      refine ⟨suffix.reverse,tailPath,?_⟩
      have eq' : (doubledPiece false 0 t).getLast? = some (digit s k) := last
      simp only [tailRows,←tsplit,eq',if_true]
      change tailRecord s t dt m ∈ [tailRecord s t dt false,tailRecord s t dt true]
      cases m <;> simp
    have bounded (offset v : ℤ) : grade 30 offset v < 32 := by unfold CompactTouch.grade; split <;> omega
    apply pair_hits mh mt yb (bounded ..) (bounded ..) (by omega) live
        (fun x mx => vp x (List.mem_reverse.mp mx)) tv (by simp; omega)
    exact cert s (by omega) (fun d hd => hv d ((List.drop_sublist g h).subset hd)) k hk
end SinglePass.CompactShallow

namespace SinglePass
open OMA.S_oeis_a306384
theorem hits_forward {n : ℕ} (hit : hits n) : hits (f n) := by
  obtain ⟨j,hj⟩ := hit
  cases j with
  | zero =>
    simp only [Function.iterate_zero_apply] at hj
    rcases hj with rfl | rfl | rfl <;> apply Packed.small_million <;> decide
  | succ k => exact ⟨k,by simpa only [Function.iterate_succ_apply] using hj⟩

theorem hits_prev {n : ℕ} (hit : hits (f n)) : hits n := by
  obtain ⟨j,hj⟩ := hit
  exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hj⟩

theorem leaf_rank (n : ℕ) {h t : List ℕ} (hm : h ∈ fullPaths head 5 true)
    (tm : t ∈ fullPaths tail 8 false) (hp : h <+: (Nat.digits 10 n).reverse)
    (tp : t <+: Nat.digits 10 n) :
    rank n = 100*(Nat.digits 10 n).length+lowBound head h+20*lowBound tail t := by
  dsimp only [rank,padded]
  rw [←leaf_complete (head_path_check hm).1 (hp.trans (List.prefix_append _ (List.replicate 9 0))),
    ←leaf_complete (tail_path_check tm).1 (tp.trans (List.prefix_append _ (List.replicate 9 0)))]

theorem middle_of_touch (touch : TouchClaim) : MiddleClaim := by
  intro h hm t tm u hu joined
  let c := (doubleColumns 0 t).2
  obtain ⟨hne,hw,hv,hnz⟩ := full_info hm
  obtain ⟨_,_,tv,_⟩ := full_info tm
  have hc : c ≤ 1 := doubleColumns_carry (by decide) tv
  have hdigit : h.getLast?.getD 0 < 10 := by
    obtain ⟨r,a,eq⟩ := last_split h hne
    subst h; simpa using hv a (by simp)
  have both := of_decide_eq_true joined
  let d := (2*u+c)%10
  change (doubledPiece true ((2*u+c)/10) h).getLast? = some d ∧
    (doubledPiece false 0 t).getLast? = some d at both
  have facts := both.1
  rw [doubled_edge h hne,Option.some_inj] at facts
  have uf := (matchedDigits ⟨_,hdigit⟩ ⟨u,hu⟩ ⟨c,by omega⟩ facts).1
  change u = (h.getLast?.getD 0)%5+5*c at uf
  have carry : (2*u+c)/10 = c := by omega
  rw [carry] at both
  have matched : zeroJoined h t = true := decide_eq_true (both.1.trans both.2.symm)
  let p := h++[u]
  have dp : doubledPiece true c p = doubledPiece true c h ++ [d] := by
    unfold doubledPiece
    simp only [if_true,p,List.reverse_append,List.reverse_singleton,doubleHeadLE_append,
      List.reverse_append,doubleColumns,List.reverse_cons,List.reverse_nil,List.nil_append,carry,d]
  have plen : p ≠ [] := by simp [p]
  have pn : p.head? ≠ some 0 := by
    obtain ⟨a,r,eq⟩ := List.exists_cons_of_ne_nil hne
    simpa [p,eq] using hnz rfl
  have pv : ∀ a ∈ p, a < 10 := by
    intro a ha
    obtain inH | single := List.mem_append.mp ha
    · exact hv _ inH
    · simpa [List.mem_singleton.mp single] using hu
  let n₀ := Nat.ofDigits 10 (t++h.reverse)
  let n₁ := Nat.ofDigits 10 (t++p.reverse)
  have r₀ : Nat.digits 10 n₀ = t++h.reverse := canonical_halves h t hne (hnz rfl) hv tv
  have r₁ : Nat.digits 10 n₁ = t++p.reverse := canonical_halves p t plen pn pv tv
  have hmatch : headKept p t = headKept h t := by
    change scan none (doubledPiece true c p) _ = scan none (doubledPiece true c h) _
    rw [dp,scan_append]
    simp only [List.head?_cons,Option.some_or,both.1,both.2,scan,List.head?_nil,
      Option.none_or,or_true,if_true,List.append_nil]
  have tmatch : tailKept p t = tailKept h t := by
    change scan none _ (doubledPiece true c p).getLast? = scan none _ (doubledPiece true c h).getLast?
    rw [dp,List.getLast?_append,List.getLast?_singleton,Option.some_or,both.1]
  have same : f n₁ = f n₀ := by
    apply (Nat.digits.injective 10)
    apply List.reverse_inj.mp
    rw [next_halves n₁ p t r₁,next_halves n₀ h t r₀,hmatch,tmatch]
  have one : h <+: (Nat.digits 10 n₁).reverse := by
    rw [r₁,List.reverse_append,List.reverse_reverse]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have zero : h <+: (Nat.digits 10 n₀).reverse := by
    rw [r₀,List.reverse_append,List.reverse_reverse]; exact List.prefix_append _ _
  have rank0 := leaf_rank n₀ hm tm zero (r₀ ▸ List.prefix_append _ _)
  have rank1 := leaf_rank n₁ hm tm one (r₁ ▸ List.prefix_append _ _)
  have more : rank n₀ ≤ rank n₁ := by
    rw [rank0,rank1,r₀,r₁]
    simp [p,List.length_append]
  have orig : Nat.ofDigits 10 (t++[u]++h.reverse) = n₁ := by simp [n₁,p,List.reverse_append,List.append_assoc]
  rw [orig]
  rcases touch h hm t tm matched with hit | drop
  · left; apply hits_prev; rw [same]; exact hits_forward hit
  · right; rw [same]; exact drop.trans_le more
end SinglePass

namespace SinglePass.Parents
open Packed

def wordFlags (dir : Directory) (p : List ℕ) :=
  let b := bucket p
  let i := lookup dir (encode p) 15 (dir.start b) (dir.stop b)
  if dir.start b ≤ i ∧ i < dir.stop b ∧ readWord dir i = p then dir.flags i else 0

theorem wordFlags_iff {dir : Directory} (p : List ℕ) (d : ℕ) :
    (wordFlags dir p).testBit d = hasParent dir (p++[d]) := by
  simp only [wordFlags,hasParent,List.dropLast_append_of_ne_nil (by simp : [d]≠[]),List.dropLast_singleton,
    List.append_nil,List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.getD_some]
  split <;> simp_all

def checkedSub (dir : Directory) (t : Table) : ℕ → ℕ → List ℕ → Bool
  | 0,_,_ => true
  | k+1,node,p =>
    forceNat (wordFlags dir p) fun flags =>
    (List.range 10).all fun d =>
      let next := child t node d
      if next < t.offset then flags.testBit d else checkedSub dir t k next (p++[d])

theorem checkedSub_ok {dir : Directory} {t : Table} {node k : ℕ} {p v : List ℕ}
    (internal : t.offset ≤ node) (ok : checkedSub dir t k node p = true) (mem : v ∈ paths t k node) :
    hasParent dir (p++v) = true := by
  induction k generalizing node p v with
  | zero => simp [paths,show ¬node < t.offset by omega] at mem
  | succ k ih =>
    rw [paths,if_neg (by omega)] at mem
    obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    simp only [checkedSub,forceNat_eq] at ok
    have chk := List.all_eq_true.mp ok d hd
    by_cases leaf : child t node d < t.offset
    · have eq : r=[] := by cases k <;> simpa [paths,leaf] using hr
      subst r
      simpa only [leaf,if_true,wordFlags_iff] using chk
    · have sub := ih (p:=p++[d]) (Nat.le_of_not_gt leaf) (by simpa only [if_neg leaf] using chk) hr
      simpa [List.append_assoc] using sub

def fastDigit (t : Table) (k d : ℕ) (dir : Directory) :=
  let next := child t t.root d
  if next < t.offset then hasParent dir [d] else checkedSub dir t k next [d]

theorem fastRegistered {t : Table} {k : ℕ} {front : Bool} {dir : Directory}
    (chk : ∀ d ∈ (List.range 10).filter (fun d => !front || d != 0), fastDigit t k d dir = true)
    {w : List ℕ} (hm : w ∈ fullPaths t k front) : hasParent dir w = true := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have ok := chk d hd
  by_cases leaf : child t t.root d < t.offset
  · have eq : r=[] := by cases k <;> simpa [paths,leaf] using hr
    subst r
    simpa [fastDigit,leaf] using ok
  · exact checkedSub_ok (Nat.le_of_not_gt leaf) (by simpa [fastDigit,leaf] using ok) hr
end SinglePass.Parents

namespace SinglePass.Parents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ph1 : (fastDigit head 5 1 ph = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph2 : PLift (fastDigit head 5 2 ph = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph3 : PLift (fastDigit head 5 3 ph = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ph4 : (fastDigit head 5 4 ph = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph5 : PLift (fastDigit head 5 5 ph = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph6 : PLift (fastDigit head 5 6 ph = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ph7 : (fastDigit head 5 7 ph = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph8 : PLift (fastDigit head 5 8 ph = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph9 : PLift (fastDigit head 5 9 ph = true) := ⟨by decide +kernel⟩
theorem head_registered {w : List ℕ} (h : w ∈ fullPaths head 5 true) : hasParent ph w = true := by
  apply fastRegistered _ h
  intro d hd
  obtain ⟨bound,nz⟩ := List.mem_filter.mp hd
  have le := List.mem_range.mp bound
  match d with
  | 0 => simp at nz
  | 1 => exact ph1
  | 2 => exact ph2.down
  | 3 => exact ph3.down
  | 4 => exact ph4
  | 5 => exact ph5.down
  | 6 => exact ph6.down
  | 7 => exact ph7
  | 8 => exact ph8.down
  | 9 => exact ph9.down
  | n+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pt0 : (fastDigit tail 8 0 pt = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt1 : PLift (fastDigit tail 8 1 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt2 : PLift (fastDigit tail 8 2 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pt3 : (fastDigit tail 8 3 pt = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt4 : PLift (fastDigit tail 8 4 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt5 : PLift (fastDigit tail 8 5 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pt6 : (fastDigit tail 8 6 pt = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt7 : PLift (fastDigit tail 8 7 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt8 : PLift (fastDigit tail 8 8 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pt9 : (fastDigit tail 8 9 pt = true) := by decide +kernel
theorem tail_registered {w : List ℕ} (h : w ∈ fullPaths tail 8 false) : hasParent pt w = true := by
  apply fastRegistered _ h
  intro d hd
  obtain ⟨bound,nz⟩ := List.mem_filter.mp hd
  have le := List.mem_range.mp bound
  match d with
  | 0 => exact pt0
  | 1 => exact pt1.down
  | 2 => exact pt2.down
  | 3 => exact pt3
  | 4 => exact pt4.down
  | 5 => exact pt5.down
  | 6 => exact pt6
  | 7 => exact pt7.down
  | 8 => exact pt8.down
  | 9 => exact pt9
  | n+10 => omega
end SinglePass.Parents

namespace SinglePass.CompactAll
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t0 : (CompactTouch.tileCheck 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t1 : PLift (CompactTouch.tileCheck 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t2 : PLift (CompactTouch.tileCheck 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t3 : (CompactTouch.tileCheck 3 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t4 : PLift (CompactTouch.tileCheck 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t5 : PLift (CompactTouch.tileCheck 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t6 : (CompactTouch.tileCheck 6 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t7 : PLift (CompactTouch.tileCheck 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t8 : PLift (CompactTouch.tileCheck 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t9 : (CompactTouch.tileCheck 9 = true) := by decide +kernel
theorem tvalid (d : ℕ) (hd : d < 10) : CompactTouch.tileCheck d = true := by
  match d with
  | 0 => exact t0
  | 1 => exact t1.down
  | 2 => exact t2.down
  | 3 => exact t3
  | 4 => exact t4.down
  | 5 => exact t5.down
  | 6 => exact t6
  | 7 => exact t7.down
  | 8 => exact t8.down
  | 9 => exact t9
  | n+10 => omega
theorem touch : TouchClaim := CompactTouch.done Parents.head_registered Parents.tail_registered tvalid
def both (s : List ℕ) := CompactShallow.check s 0 && CompactShallow.check s 1
theorem pair_member {f : ℕ → Bool} {start e : ℕ} (a : (List.range' start 2).all f = true)
    (lo : start ≤ e) (hi : e < start+2) : f e = true :=
  List.all_eq_true.mp a e (List.mem_range'_1.mpr ⟨lo,hi⟩)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep0_0 : ((List.range' 0 2).all (fun e => CompactDeep.check [0,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep0_2 : PLift ((List.range' 2 2).all (fun e => CompactDeep.check [0,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep0_4 : ((List.range' 4 2).all (fun e => CompactDeep.check [0,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep0_6 : PLift ((List.range' 6 2).all (fun e => CompactDeep.check [0,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep0_8 : ((List.range' 8 2).all (fun e => CompactDeep.check [0,e]) = true) := by decide +kernel
theorem deep0 (e : ℕ) (he : e < 10) : CompactDeep.check [0,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep0_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep0_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep0_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep0_6.down (by omega) (by omega)
  exact pair_member deep0_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep1_0 : PLift ((List.range' 0 2).all (fun e => CompactDeep.check [1,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep1_2 : ((List.range' 2 2).all (fun e => CompactDeep.check [1,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep1_4 : PLift ((List.range' 4 2).all (fun e => CompactDeep.check [1,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep1_6 : ((List.range' 6 2).all (fun e => CompactDeep.check [1,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep1_8 : PLift ((List.range' 8 2).all (fun e => CompactDeep.check [1,e]) = true) := ⟨by decide +kernel⟩
theorem deep1 (e : ℕ) (he : e < 10) : CompactDeep.check [1,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep1_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep1_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep1_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep1_6 (by omega) (by omega)
  exact pair_member deep1_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep2_0 : ((List.range' 0 2).all (fun e => CompactDeep.check [2,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep2_2 : PLift ((List.range' 2 2).all (fun e => CompactDeep.check [2,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep2_4 : ((List.range' 4 2).all (fun e => CompactDeep.check [2,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep2_6 : PLift ((List.range' 6 2).all (fun e => CompactDeep.check [2,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep2_8 : ((List.range' 8 2).all (fun e => CompactDeep.check [2,e]) = true) := by decide +kernel
theorem deep2 (e : ℕ) (he : e < 10) : CompactDeep.check [2,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep2_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep2_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep2_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep2_6.down (by omega) (by omega)
  exact pair_member deep2_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep3_0 : PLift ((List.range' 0 2).all (fun e => CompactDeep.check [3,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep3_2 : ((List.range' 2 2).all (fun e => CompactDeep.check [3,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep3_4 : PLift ((List.range' 4 2).all (fun e => CompactDeep.check [3,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep3_6 : ((List.range' 6 2).all (fun e => CompactDeep.check [3,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep3_8 : PLift ((List.range' 8 2).all (fun e => CompactDeep.check [3,e]) = true) := ⟨by decide +kernel⟩
theorem deep3 (e : ℕ) (he : e < 10) : CompactDeep.check [3,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep3_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep3_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep3_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep3_6 (by omega) (by omega)
  exact pair_member deep3_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep4_0 : ((List.range' 0 2).all (fun e => CompactDeep.check [4,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep4_2 : PLift ((List.range' 2 2).all (fun e => CompactDeep.check [4,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep4_4 : ((List.range' 4 2).all (fun e => CompactDeep.check [4,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep4_6 : PLift ((List.range' 6 2).all (fun e => CompactDeep.check [4,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep4_8 : ((List.range' 8 2).all (fun e => CompactDeep.check [4,e]) = true) := by decide +kernel
theorem deep4 (e : ℕ) (he : e < 10) : CompactDeep.check [4,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep4_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep4_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep4_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep4_6.down (by omega) (by omega)
  exact pair_member deep4_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep5_0 : PLift ((List.range' 0 2).all (fun e => CompactDeep.check [5,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep5_2 : ((List.range' 2 2).all (fun e => CompactDeep.check [5,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep5_4 : PLift ((List.range' 4 2).all (fun e => CompactDeep.check [5,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep5_6 : ((List.range' 6 2).all (fun e => CompactDeep.check [5,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep5_8 : PLift ((List.range' 8 2).all (fun e => CompactDeep.check [5,e]) = true) := ⟨by decide +kernel⟩
theorem deep5 (e : ℕ) (he : e < 10) : CompactDeep.check [5,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep5_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep5_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep5_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep5_6 (by omega) (by omega)
  exact pair_member deep5_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep6_0 : ((List.range' 0 2).all (fun e => CompactDeep.check [6,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep6_2 : PLift ((List.range' 2 2).all (fun e => CompactDeep.check [6,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep6_4 : ((List.range' 4 2).all (fun e => CompactDeep.check [6,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep6_6 : PLift ((List.range' 6 2).all (fun e => CompactDeep.check [6,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep6_8 : ((List.range' 8 2).all (fun e => CompactDeep.check [6,e]) = true) := by decide +kernel
theorem deep6 (e : ℕ) (he : e < 10) : CompactDeep.check [6,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep6_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep6_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep6_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep6_6.down (by omega) (by omega)
  exact pair_member deep6_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep7_0 : PLift ((List.range' 0 2).all (fun e => CompactDeep.check [7,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep7_2 : ((List.range' 2 2).all (fun e => CompactDeep.check [7,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep7_4 : PLift ((List.range' 4 2).all (fun e => CompactDeep.check [7,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep7_6 : ((List.range' 6 2).all (fun e => CompactDeep.check [7,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep7_8 : PLift ((List.range' 8 2).all (fun e => CompactDeep.check [7,e]) = true) := ⟨by decide +kernel⟩
theorem deep7 (e : ℕ) (he : e < 10) : CompactDeep.check [7,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep7_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep7_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep7_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep7_6 (by omega) (by omega)
  exact pair_member deep7_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep8_0 : ((List.range' 0 2).all (fun e => CompactDeep.check [8,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep8_2 : PLift ((List.range' 2 2).all (fun e => CompactDeep.check [8,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep8_4 : ((List.range' 4 2).all (fun e => CompactDeep.check [8,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep8_6 : PLift ((List.range' 6 2).all (fun e => CompactDeep.check [8,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep8_8 : ((List.range' 8 2).all (fun e => CompactDeep.check [8,e]) = true) := by decide +kernel
theorem deep8 (e : ℕ) (he : e < 10) : CompactDeep.check [8,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep8_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep8_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep8_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep8_6.down (by omega) (by omega)
  exact pair_member deep8_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep9_0 : PLift ((List.range' 0 2).all (fun e => CompactDeep.check [9,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep9_2 : ((List.range' 2 2).all (fun e => CompactDeep.check [9,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep9_4 : PLift ((List.range' 4 2).all (fun e => CompactDeep.check [9,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep9_6 : ((List.range' 6 2).all (fun e => CompactDeep.check [9,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep9_8 : PLift ((List.range' 8 2).all (fun e => CompactDeep.check [9,e]) = true) := ⟨by decide +kernel⟩
theorem deep9 (e : ℕ) (he : e < 10) : CompactDeep.check [9,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep9_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep9_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep9_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep9_6 (by omega) (by omega)
  exact pair_member deep9_8.down (by omega) (by omega)
theorem deepTwo (d e : ℕ) (hd : d < 10) (he : e < 10) : CompactDeep.check [d,e] = true := by
  match d with
  | 0 => exact deep0 e he
  | 1 => exact deep1 e he
  | 2 => exact deep2 e he
  | 3 => exact deep3 e he
  | 4 => exact deep4 e he
  | 5 => exact deep5 e he
  | 6 => exact deep6 e he
  | 7 => exact deep7 e he
  | 8 => exact deep8 e he
  | 9 => exact deep9 e he
  | n+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small0_0 : ((List.range' 0 2).all (fun e => both [0,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small0_2 : PLift ((List.range' 2 2).all (fun e => both [0,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small0_4 : ((List.range' 4 2).all (fun e => both [0,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small0_6 : PLift ((List.range' 6 2).all (fun e => both [0,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small0_8 : ((List.range' 8 2).all (fun e => both [0,e]) = true) := by decide +kernel
theorem small0 (e : ℕ) (he : e < 10) : both [0,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small0_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small0_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small0_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small0_6.down (by omega) (by omega)
  exact pair_member small0_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small1_0 : PLift ((List.range' 0 2).all (fun e => both [1,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small1_2 : ((List.range' 2 2).all (fun e => both [1,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small1_4 : PLift ((List.range' 4 2).all (fun e => both [1,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small1_6 : ((List.range' 6 2).all (fun e => both [1,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small1_8 : PLift ((List.range' 8 2).all (fun e => both [1,e]) = true) := ⟨by decide +kernel⟩
theorem small1 (e : ℕ) (he : e < 10) : both [1,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small1_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small1_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small1_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small1_6 (by omega) (by omega)
  exact pair_member small1_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small2_0 : ((List.range' 0 2).all (fun e => both [2,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small2_2 : PLift ((List.range' 2 2).all (fun e => both [2,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small2_4 : ((List.range' 4 2).all (fun e => both [2,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small2_6 : PLift ((List.range' 6 2).all (fun e => both [2,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small2_8 : ((List.range' 8 2).all (fun e => both [2,e]) = true) := by decide +kernel
theorem small2 (e : ℕ) (he : e < 10) : both [2,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small2_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small2_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small2_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small2_6.down (by omega) (by omega)
  exact pair_member small2_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small3_0 : PLift ((List.range' 0 2).all (fun e => both [3,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small3_2 : ((List.range' 2 2).all (fun e => both [3,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small3_4 : PLift ((List.range' 4 2).all (fun e => both [3,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small3_6 : ((List.range' 6 2).all (fun e => both [3,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small3_8 : PLift ((List.range' 8 2).all (fun e => both [3,e]) = true) := ⟨by decide +kernel⟩
theorem small3 (e : ℕ) (he : e < 10) : both [3,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small3_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small3_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small3_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small3_6 (by omega) (by omega)
  exact pair_member small3_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small4_0 : ((List.range' 0 2).all (fun e => both [4,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small4_2 : PLift ((List.range' 2 2).all (fun e => both [4,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small4_4 : ((List.range' 4 2).all (fun e => both [4,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small4_6 : PLift ((List.range' 6 2).all (fun e => both [4,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small4_8 : ((List.range' 8 2).all (fun e => both [4,e]) = true) := by decide +kernel
theorem small4 (e : ℕ) (he : e < 10) : both [4,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small4_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small4_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small4_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small4_6.down (by omega) (by omega)
  exact pair_member small4_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small5_0 : PLift ((List.range' 0 2).all (fun e => both [5,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small5_2 : ((List.range' 2 2).all (fun e => both [5,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small5_4 : PLift ((List.range' 4 2).all (fun e => both [5,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small5_6 : ((List.range' 6 2).all (fun e => both [5,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small5_8 : PLift ((List.range' 8 2).all (fun e => both [5,e]) = true) := ⟨by decide +kernel⟩
theorem small5 (e : ℕ) (he : e < 10) : both [5,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small5_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small5_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small5_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small5_6 (by omega) (by omega)
  exact pair_member small5_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small6_0 : ((List.range' 0 2).all (fun e => both [6,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small6_2 : PLift ((List.range' 2 2).all (fun e => both [6,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small6_4 : ((List.range' 4 2).all (fun e => both [6,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small6_6 : PLift ((List.range' 6 2).all (fun e => both [6,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small6_8 : ((List.range' 8 2).all (fun e => both [6,e]) = true) := by decide +kernel
theorem small6 (e : ℕ) (he : e < 10) : both [6,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small6_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small6_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small6_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small6_6.down (by omega) (by omega)
  exact pair_member small6_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small7_0 : PLift ((List.range' 0 2).all (fun e => both [7,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small7_2 : ((List.range' 2 2).all (fun e => both [7,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small7_4 : PLift ((List.range' 4 2).all (fun e => both [7,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small7_6 : ((List.range' 6 2).all (fun e => both [7,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small7_8 : PLift ((List.range' 8 2).all (fun e => both [7,e]) = true) := ⟨by decide +kernel⟩
theorem small7 (e : ℕ) (he : e < 10) : both [7,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small7_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small7_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small7_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small7_6 (by omega) (by omega)
  exact pair_member small7_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small8_0 : ((List.range' 0 2).all (fun e => both [8,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small8_2 : PLift ((List.range' 2 2).all (fun e => both [8,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small8_4 : ((List.range' 4 2).all (fun e => both [8,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small8_6 : PLift ((List.range' 6 2).all (fun e => both [8,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small8_8 : ((List.range' 8 2).all (fun e => both [8,e]) = true) := by decide +kernel
theorem small8 (e : ℕ) (he : e < 10) : both [8,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small8_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small8_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small8_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small8_6.down (by omega) (by omega)
  exact pair_member small8_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small9_0 : PLift ((List.range' 0 2).all (fun e => both [9,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small9_2 : ((List.range' 2 2).all (fun e => both [9,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small9_4 : PLift ((List.range' 4 2).all (fun e => both [9,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small9_6 : ((List.range' 6 2).all (fun e => both [9,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small9_8 : PLift ((List.range' 8 2).all (fun e => both [9,e]) = true) := ⟨by decide +kernel⟩
theorem small9 (e : ℕ) (he : e < 10) : both [9,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small9_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small9_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small9_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small9_6 (by omega) (by omega)
  exact pair_member small9_8.down (by omega) (by omega)
theorem smallTwo (d e : ℕ) (hd : d < 10) (he : e < 10) : both [d,e] = true := by
  match d with
  | 0 => exact small0 e he
  | 1 => exact small1 e he
  | 2 => exact small2 e he
  | 3 => exact small3 e he
  | 4 => exact small4 e he
  | 5 => exact small5 e he
  | 6 => exact small6 e he
  | 7 => exact small7 e he
  | 8 => exact small8 e he
  | 9 => exact small9 e he
  | n+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem single0 : (both [0] = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def single1 : PLift (both [1] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def single2 : PLift (both [2] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem single3 : (both [3] = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def single4 : PLift (both [4] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def single5 : PLift (both [5] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem single6 : (both [6] = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def single7 : PLift (both [7] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def single8 : PLift (both [8] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem single9 : (both [9] = true) := by decide +kernel
theorem one (d : ℕ) (hd : d < 10) : both [d] = true := by
  match d with
  | 0 => exact single0
  | 1 => exact single1.down
  | 2 => exact single2.down
  | 3 => exact single3
  | 4 => exact single4.down
  | 5 => exact single5.down
  | 6 => exact single6
  | 7 => exact single7.down
  | 8 => exact single8.down
  | 9 => exact single9
  | n+10 => omega
theorem listTwo {p : List ℕ → Prop} (rows : ∀ a b, a < 10 → b < 10 → p [a,b])
    (s : List ℕ) (l : s.length = 2) (v : ∀ d ∈ s, d < 10) : p s := by
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp l
  exact rows a b (v _ (by simp)) (v _ (by simp))
theorem deep : CompactDeep.Claim := CompactDeep.complete Parents.tail_registered (listTwo deepTwo)
theorem small : CompactShallow.Claim := by
  apply CompactShallow.complete Parents.head_registered Parents.tail_registered
  intro s len v k hk
  have yes : both s = true := by
    rcases len with len | len
    · obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp len
      exact one d (v _ (by simp))
    · exact listTwo (p:=fun w => both w = true) smallTwo s len v
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
  interval_cases k <;> assumption
theorem overlap : OverlapClaim := by
  intro h hm t tm g hg
  by_cases large : 3 ≤ h.length-g
  · exact deep h hm t tm g hg large
  · exact small h hm t tm g hg (by omega)
end SinglePass.CompactAll
theorem OMA.solution : type_of% @OMA.S_oeis_a306384.main :=
  SinglePass.root_of_boundaries SinglePass.CompactAll.overlap SinglePass.CompactAll.touch
    (SinglePass.middle_of_touch SinglePass.CompactAll.touch)
