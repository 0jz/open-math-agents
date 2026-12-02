import OMAStatements.S_mo_72634
import Mathlib

lemma OMA.S_mo_72634.aux_no {m a b : ℕ} (h : OMA.S_mo_72634.IsFactorable 2 m) (ha : Odd a) (hb : Odd b)
    (ha1 : 1 < a) (hb1 : 1 < b) (hd : a * b ∣ m) : False := by
  obtain ⟨P, n, rfl, ⟨hn0, hn⟩, hP⟩ := h
  have hcop : Nat.Coprime (a * b) n := by
    apply Nat.coprime_of_dvd
    intro k hk hka hkn
    have h2 : k ≤ 2 := hn k hk hkn
    have hk2 : k = 2 := le_antisymm h2 hk.two_le
    subst hk2
    have : Odd (a * b) := ha.mul hb
    exact (Nat.not_even_iff_odd.mpr this) (even_iff_two_dvd.mpr hka)
  have hdP : a * b ∣ P := hcop.dvd_of_dvd_mul_right hd
  rcases hP with rfl | ⟨hPp, _⟩
  · have := Nat.eq_one_of_dvd_one hdP
    nlinarith
  · have haP : a ∣ P := Dvd.dvd.trans (Dvd.intro b rfl) hdP
    rcases hPp.eq_one_or_self_of_dvd a haP with h1 | h1
    · omega
    · subst h1
      have : a * b ≤ a := Nat.le_of_dvd hPp.pos hdP
      nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72634.main) := by
  intro h
  obtain ⟨m, h1, h2, h3⟩ := h 2325 (by norm_num)
  have hc : Nat.clog 2 2325 = 12 := by
    have h1 : Nat.clog 2 2325 ≤ 12 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
    have h2 : ¬ Nat.clog 2 2325 ≤ 11 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]; norm_num
    omega
  rw [hc] at h1
  norm_num at h1
  interval_cases m
  · exact OMA.S_mo_72634.aux_no h3 (a := 3) (b := 771) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 13) (b := 89) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 5) (b := 463) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 3) (b := 193) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 7) (b := 331) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 19) (b := 61) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 3) (b := 773) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 5) (b := 29) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 11) (b := 211) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 3) (b := 387) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 23) (b := 101) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 7) (b := 83) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_mo_72634.aux_no h3 (a := 3) (b := 775) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

