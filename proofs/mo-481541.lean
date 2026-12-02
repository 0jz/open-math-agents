import OMAStatements.S_mo_481541
import Mathlib

namespace OMA.P481541

def D : AddSubgroup ℚ where
  carrier := {x | ∃ k : ℕ, ∃ m : ℤ, x = m / 2 ^ k}
  add_mem' := by
    rintro x y ⟨k, m, rfl⟩ ⟨k', m', rfl⟩
    refine ⟨k + k', m * 2 ^ k' + m' * 2 ^ k, ?_⟩
    push_cast
    field_simp
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨k, m, rfl⟩
    exact ⟨k, -m, by push_cast; ring⟩

lemma int_mem_D (a : ℤ) : (a : ℚ) ∈ D := ⟨0, a, by simp⟩

def B : AddSubgroup (Fin 2 → ℚ) where
  carrier := {v | (∃ a : ℤ, v 0 = a) ∧ v 1 ∈ D}
  add_mem' := by
    rintro x y ⟨⟨a, ha⟩, hx⟩ ⟨⟨b, hb⟩, hy⟩
    exact ⟨⟨a + b, by simp [ha, hb]⟩, D.add_mem hx hy⟩
  zero_mem' := ⟨⟨0, by simp⟩, D.zero_mem⟩
  neg_mem' := by
    rintro x ⟨⟨a, ha⟩, hx⟩
    exact ⟨⟨-a, by simp [ha]⟩, D.neg_mem hx⟩

lemma memB (v : B) : (∃ a : ℤ, v.1 0 = a) ∧ v.1 1 ∈ D := v.2

def f : ℤ →+ B := AddMonoidHom.mk'
  (fun a => ⟨![-3 * (a : ℚ), a], ⟨⟨-3 * a, by simp⟩, int_mem_D a⟩⟩)
  (by intro a b; apply Subtype.ext; ext i; fin_cases i <;> simp <;> ring)

lemma g_mem (v : B) : v.1 0 + 3 * v.1 1 ∈ D := by
  obtain ⟨⟨a, ha⟩, hv⟩ := v.2
  rw [ha]
  refine D.add_mem (int_mem_D a) ?_
  have : (3 : ℚ) * v.1 1 = v.1 1 + v.1 1 + v.1 1 := by ring
  rw [this]
  exact D.add_mem (D.add_mem hv hv) hv

def g : B →+ D := AddMonoidHom.mk' (fun v => ⟨v.1 0 + 3 * v.1 1, g_mem v⟩)
  (by intro a b; apply Subtype.ext; simp; ring)

def iso0 : ℤ × D →+ B := AddMonoidHom.mk'
  (fun p => ⟨![(p.1 : ℚ), p.2.1], ⟨⟨p.1, by simp⟩, by simpa using p.2.2⟩⟩)
  (by intro a b; apply Subtype.ext; ext i; fin_cases i <;> simp)

lemma iso0_bij : Function.Bijective iso0 := by
  constructor
  · intro p q h
    have h0 := congrArg (fun v : B => v.1 0) h
    have h1 := congrArg (fun v : B => v.1 1) h
    simp [iso0] at h0 h1
    exact Prod.ext h0 h1
  · intro v
    obtain ⟨⟨a, ha⟩, hv⟩ := v.2
    refine ⟨(a, ⟨v.1 1, hv⟩), ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · simp [iso0, ha]
    · simp [iso0]

lemma three_dvd {a : ℤ} {k : ℕ} {m : ℤ} (h : (a : ℚ) * 2 ^ k = 3 * m) : (3 : ℤ) ∣ a := by
  have h' : a * 2 ^ k = 3 * m := by exact_mod_cast h
  have h3 : ((a * 2 ^ k : ℤ) : ZMod 3) = 0 := by
    rw [h']; push_cast
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]
  push_cast at h3
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h4
  · exfalso
    have := pow_eq_zero_iff (M₀ := ZMod 3) (a := 2) (n := k)
    by_cases hk : k = 0
    · subst hk; simp at h4
    · rw [this hk] at h4
      exact absurd h4 (by decide)

lemma not_third : (1 / 3 : ℚ) ∉ D := by
  rintro ⟨k, m, hm⟩
  have h : ((1 : ℤ) : ℚ) * 2 ^ k = 3 * m := by
    field_simp at hm
    push_cast
    linarith
  have := three_dvd h
  norm_num at this

lemma eq_zero_of_dvd (a : ℤ) (h : ∀ k : ℕ, (2 : ℤ) ^ k ∣ a) : a = 0 := by
  by_contra ha
  obtain ⟨b, hb⟩ := h a.natAbs
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact ha hb
  have h1 : a.natAbs = 2 ^ a.natAbs * b.natAbs := by
    conv_lhs => rw [hb]
    rw [Int.natAbs_mul, Int.natAbs_pow]
    rfl
  have h2 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb0
  have h3 : a.natAbs < 2 ^ a.natAbs := Nat.lt_two_pow_self
  have : 2 ^ a.natAbs ≤ 2 ^ a.natAbs * b.natAbs := Nat.le_mul_of_pos_right _ h2
  omega

end OMA.P481541

open OMA.P481541 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481541.main) := by
  intro h
  have hinj : Function.Injective f := by
    intro a b hab
    have := congrArg (fun v : B => v.1 1) hab
    simpa [f] using this
  have hsurj : Function.Surjective g := by
    rintro ⟨x, k, m, rfl⟩
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (4 : ℤ) 1 k
    norm_num at hc
    let d : ℚ := -(m * c) / 2 ^ k
    have hd : d ∈ D := ⟨k, -(m * c), by simp [d]⟩
    refine ⟨⟨![(m * 2 ^ k : ℤ), d], ⟨⟨m * 2 ^ k, by simp⟩, by simpa using hd⟩⟩, ?_⟩
    apply Subtype.ext
    simp only [g, AddMonoidHom.mk'_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, d]
    have hc' : (3 : ℚ) * c = 4 ^ k - 1 := by exact_mod_cast hc.symm
    have h4 : (4 : ℚ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    field_simp
    push_cast
    rw [show (3 : ℚ) * m * c = m * (3 * c) by ring, hc', h4]
    ring
  have hrange : f.range = g.ker := by
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      simp [g, f]
    · intro hv
      have hv' : v.1 0 + 3 * v.1 1 = 0 := by
        have := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hv)
        simpa [g] using this
      obtain ⟨⟨a, ha⟩, ⟨k, m, hm⟩⟩ := v.2
      have h3 : (a : ℚ) * 2 ^ k = 3 * (-m) := by
        rw [ha, hm] at hv'
        field_simp at hv'
        push_cast
        linarith
      obtain ⟨c, rfl⟩ := three_dvd h3
      refine ⟨-c, ?_⟩
      apply Subtype.ext
      ext i
      fin_cases i
      · simp [f, ha]
      · simp [f]
        push_cast at ha
        linarith
  obtain ⟨s, hs⟩ := h 2 B ℤ D f g hinj hsurj hrange
    ⟨(AddEquiv.ofBijective iso0 iso0_bij).symm⟩
  have hk : ∀ k : ℕ, (2 : ℤ) ^ k ∣ ((memB (s ⟨1, int_mem_D 1⟩)).1).choose := by
    intro k
    have hdk : (1 / 2 ^ k : ℚ) ∈ D := ⟨k, 1, by simp⟩
    have hmul : s ⟨1, int_mem_D 1⟩ = (2 ^ k : ℕ) • s ⟨1 / 2 ^ k, hdk⟩ := by
      rw [← map_nsmul]
      congr 1
      apply Subtype.ext
      simp
    obtain ⟨b, hb⟩ := (memB (s ⟨1 / 2 ^ k, hdk⟩)).1
    refine ⟨b, ?_⟩
    have e1 := (memB (s ⟨1, int_mem_D 1⟩)).1.choose_spec
    have e2 := congrArg (fun v : B => v.1 0) hmul
    rw [e1] at e2
    rw [AddSubgroup.coe_nsmul, Pi.smul_apply, hb] at e2
    simp at e2
    exact_mod_cast e2
  have h0 := eq_zero_of_dvd _ hk
  have e1 := (memB (s ⟨1, int_mem_D 1⟩)).1.choose_spec
  rw [h0] at e1
  have hg := congrArg (fun x : D => x.1) (DFunLike.congr_fun hs ⟨1, int_mem_D 1⟩)
  simp [g] at hg
  rw [e1] at hg
  have hthird : (s ⟨1, int_mem_D 1⟩).1 1 = 1 / 3 := by
    push_cast at hg
    linarith
  exact not_third (hthird ▸ (memB (s ⟨1, int_mem_D 1⟩)).2)
