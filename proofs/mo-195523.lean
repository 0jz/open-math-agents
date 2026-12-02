import OMAStatements.S_mo_195523
import Mathlib

namespace OMA.W243

def El : Type := {p : ℕ × ℚ // 0 ≤ p.2}

def El.n (x : El) : ℕ := x.1.1
def El.b (x : El) : ℚ := x.1.2
theorem El.hb (x : El) : 0 ≤ x.b := x.2

def mk (n : ℕ) (b : ℚ) (hb : 0 ≤ b) : El := ⟨(n, b), hb⟩

theorem El_ext (x y : El) (h1 : x.n = y.n) (h2 : x.b = y.b) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

def emul (x y : El) : El :=
  mk (x.n + y.n) (x.b * 2 ^ y.n + y.b)
    (add_nonneg (mul_nonneg x.hb (by positivity)) y.hb)

instance : Semigroup El where
  mul := emul
  mul_assoc := by
    intro x y z
    apply El_ext
    · show x.n + y.n + z.n = x.n + (y.n + z.n)
      omega
    · show (x.b * 2 ^ y.n + y.b) * 2 ^ z.n + z.b = x.b * 2 ^ (y.n + z.n) + (y.b * 2 ^ z.n + z.b)
      rw [pow_add]; ring

theorem mul_n (x y : El) : (x * y).n = x.n + y.n := rfl
theorem mul_b (x y : El) : (x * y).b = x.b * 2 ^ y.n + y.b := rfl

theorem lcancel (a b c : El) (h : a * b = a * c) : b = c := by
  have h1 := congrArg El.n h
  have h2 := congrArg El.b h
  rw [mul_n, mul_n] at h1
  rw [mul_b, mul_b] at h2
  have h3 : b.n = c.n := by omega
  rw [h3] at h2
  exact El_ext _ _ h3 (by linarith)

theorem rcancel (a b c : El) (h : b * a = c * a) : b = c := by
  have h1 := congrArg El.n h
  have h2 := congrArg El.b h
  rw [mul_n, mul_n] at h1
  rw [mul_b, mul_b] at h2
  have h3 : b.n = c.n := by omega
  have hp : (0:ℚ) < 2 ^ a.n := by positivity
  have h4 : b.b * 2 ^ a.n = c.b * 2 ^ a.n := by linarith
  exact El_ext _ _ h3 (mul_right_cancel₀ hp.ne' h4)

instance : IsCancelMul El where
  mul_left_cancel := fun a _ _ h => lcancel a _ _ h
  mul_right_cancel := fun a b c h => rcancel a b c h

open OMA.S_mo_195523 in
theorem noRC (A : Set El) (a1 a2 : El) (h1 : a1 ∈ A) (h2 : a2 ∈ A) (h12 : a2 ≠ a1)
    (hR : ∀ B C : Set El, B.Nonempty → C.Nonempty → setMul B A = setMul C A → B = C) : False := by
  have hb1 := a1.hb
  have hb2 := a2.hb
  let x : El := mk (a1.n + a2.n) (a1.b + a2.b) (add_nonneg hb1 hb2)
  have key : ∀ a ∈ A, ∃ a' ∈ A, a' ≠ a ∧ ∃ y : El, y * a' = x * a := by
    intro a ha
    have hba := a.hb
    by_cases h : a = a1
    · have h2n : (1:ℚ) ≤ 2 ^ a1.n := one_le_pow₀ (by norm_num)
      have e2 : a2.b ≤ a2.b * 2 ^ a1.n := le_mul_of_one_le_right hb2 h2n
      have e1 : 0 ≤ a1.b * 2 ^ a1.n := by positivity
      refine ⟨a2, h2, by rw [h]; exact h12,
        mk (2 * a1.n) (((a1.b + a2.b) * 2 ^ a1.n + a1.b - a2.b) / 2 ^ a2.n)
          (div_nonneg (by linarith) (by positivity)), ?_⟩
      rw [h]
      apply El_ext
      · show 2 * a1.n + a2.n = a1.n + a2.n + a1.n
        omega
      · show ((a1.b + a2.b) * 2 ^ a1.n + a1.b - a2.b) / 2 ^ a2.n * 2 ^ a2.n + a2.b
            = (a1.b + a2.b) * 2 ^ a1.n + a1.b
        field_simp
        ring
    · have h2n : (1:ℚ) ≤ 2 ^ a.n := one_le_pow₀ (by norm_num)
      have e1 : a1.b ≤ a1.b * 2 ^ a.n := le_mul_of_one_le_right hb1 h2n
      have e2 : 0 ≤ a2.b * 2 ^ a.n := by positivity
      refine ⟨a1, h1, fun hh => h hh.symm,
        mk (a2.n + a.n) (((a1.b + a2.b) * 2 ^ a.n + a.b - a1.b) / 2 ^ a1.n)
          (div_nonneg (by linarith) (by positivity)), ?_⟩
      apply El_ext
      · show a2.n + a.n + a1.n = a1.n + a2.n + a.n
        omega
      · show ((a1.b + a2.b) * 2 ^ a.n + a.b - a1.b) / 2 ^ a1.n * 2 ^ a1.n + a1.b
            = (a1.b + a2.b) * 2 ^ a.n + a.b
        field_simp
        ring
  have hyx : ∀ a ∈ A, ∀ a' : El, a' ≠ a → ∀ y : El, y * a' = x * a → y ≠ x := by
    intro a _ a' hne y hy hyx
    rw [hyx] at hy
    exact hne (lcancel x _ _ hy)
  have hC : ({y : El | y ≠ x} : Set El).Nonempty := by
    obtain ⟨a', _, hne, y, hy⟩ := key a1 h1
    exact ⟨y, hyx a1 h1 a' hne y hy⟩
  have heq : setMul (Set.univ : Set El) A = setMul {y : El | y ≠ x} A := by
    ext z
    constructor
    · rintro ⟨b, -, a, ha, rfl⟩
      by_cases hb : b = x
      · obtain ⟨a', ha', hne, y, hy⟩ := key a ha
        rw [hb]
        exact ⟨y, hyx a ha a' hne y hy, a', ha', hy⟩
      · exact ⟨b, hb, a, ha, rfl⟩
    · rintro ⟨b, -, a, ha, rfl⟩
      exact ⟨b, trivial, a, ha, rfl⟩
  have hBC := hR Set.univ {y : El | y ≠ x} ⟨x, trivial⟩ hC heq
  have hx : x ∈ ({y : El | y ≠ x} : Set El) := by rw [← hBC]; trivial
  exact hx rfl

open OMA.S_mo_195523 in
theorem p2 : P2 El := by
  rintro A ⟨_, ⟨hne, hR⟩⟩
  obtain ⟨a0, ha0⟩ := hne
  refine ⟨a0, ?_⟩
  ext a
  constructor
  · intro ha
    by_contra hne'
    exact noRC A a0 a ha0 ha hne' hR
  · intro h
    rw [h]; exact ha0

def A0 : Set El := {a | ∃ i : ℕ, a = mk (i * i) 1 zero_le_one}

open OMA.S_mo_195523 in
theorem sub0 (B C : Set El) (h : setMul A0 B = setMul A0 C) : B ⊆ C := by
  intro x hx
  obtain ⟨i, hik, hil⟩ : ∃ i : ℕ, x.n < i ∧ x.b < i := by
    refine ⟨⌈x.b⌉₊ + x.n + 1, by omega, ?_⟩
    have := Nat.le_ceil x.b
    push_cast
    linarith
  have hmem : mk (i * i) 1 zero_le_one * x ∈ setMul A0 C := by
    rw [← h]; exact ⟨mk (i * i) 1 zero_le_one, ⟨i, rfl⟩, x, hx, rfl⟩
  obtain ⟨a, ⟨j, rfl⟩, c, hc, hcx⟩ := hmem
  have hn : j * j + c.n = i * i + x.n := congrArg El.n hcx
  have hb : 1 * 2 ^ c.n + c.b = 1 * 2 ^ x.n + x.b := congrArg El.b hcx
  have hc0 := c.hb
  have hij : j = i := by
    rcases lt_trichotomy j i with hlt | heq | hgt
    · exfalso
      have h1 : j * j + i ≤ i * i := by nlinarith
      have hk' : x.n + i ≤ c.n := by omega
      have hp : (2:ℚ) ^ (x.n + i) ≤ 2 ^ c.n := pow_le_pow_right₀ (by norm_num) hk'
      have h2i : (i:ℚ) + 1 ≤ 2 ^ i := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := i))
      have h2k : (1:ℚ) ≤ 2 ^ x.n := one_le_pow₀ (by norm_num)
      rw [pow_add] at hp
      have hi0 : (0:ℚ) ≤ i := Nat.cast_nonneg i
      have m1 := mul_le_mul_of_nonneg_left h2i (by positivity : (0:ℚ) ≤ 2 ^ x.n)
      have m2 := mul_le_mul_of_nonneg_right h2k hi0
      linarith
    · exact heq
    · exfalso
      have h1 : i * i + 2 * i + 1 ≤ j * j := by nlinarith
      omega
  rw [hij] at hcx
  have : c = x := lcancel _ _ _ hcx
  rw [← this]; exact hc

open OMA.S_mo_195523 in
theorem notP1 : ¬ P1 El := by
  intro h
  have hl : IsLeftCancellableInPower A0 :=
    ⟨⟨mk (0 * 0) 1 zero_le_one, 0, rfl⟩,
      fun B C _ _ hBC => Set.Subset.antisymm (sub0 B C hBC) (sub0 C B hBC.symm)⟩
  obtain ⟨x, hx⟩ := h A0 hl
  have m0 : mk (0 * 0) 1 zero_le_one ∈ A0 := ⟨0, rfl⟩
  have m1 : mk (1 * 1) 1 zero_le_one ∈ A0 := ⟨1, rfl⟩
  rw [hx] at m0 m1
  have e : mk (0 * 0) 1 zero_le_one = mk (1 * 1) 1 zero_le_one := m0.trans m1.symm
  have := congrArg El.n e
  exact absurd this (by decide)

end OMA.W243

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195523.main) := by
  intro h
  exact OMA.W243.notP1 ((h OMA.W243.El).mpr OMA.W243.p2)
