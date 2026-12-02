import OMAStatements.S_mo_123025

open Set Filter
open scoped Topology

namespace OMA.EllipticMesh

def cubic {K : Type*} [Field K] (t : K) : K := t ^ 3 / 3 - t

def jouk {K : Type*} [Field K] (t : K) : K := t + t⁻¹

def disk : Set ℂ := {t | t ≠ 0 ∧ ‖t‖ < 1}

lemma disk_open : IsOpen disk := by
  change IsOpen ({0}ᶜ ∩ {t : ℂ | ‖t‖ < 1})
  exact isClosed_singleton.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)

lemma disk_nonempty : disk.Nonempty := by
  refine ⟨(2 : ℂ)⁻¹, ?_⟩
  change (2 : ℂ)⁻¹ ≠ 0 ∧ ‖(2 : ℂ)⁻¹‖ < 1
  norm_num [norm_inv]

lemma cubic_deriv (t : ℂ) : HasStrictDerivAt cubic (t ^ 2 - 1) t := by
  have hd : HasStrictDerivAt cubic (((3 : ℕ) : ℂ) * t ^ (3 - 1) * 1 / 3 - 1) t :=
    (((hasStrictDerivAt_id t).pow 3).div_const (3 : ℂ)).sub (hasStrictDerivAt_id t)
  have he : ((3 : ℕ) : ℂ) * t ^ (3 - 1) * 1 / 3 - 1 = t ^ 2 - 1 := by
    norm_num
  rwa [he] at hd

lemma cubic_deriv_ne {t : ℂ} (ht : t ∈ disk) : t ^ 2 - 1 ≠ 0 := by
  intro h
  have hn := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h)
  simp only [norm_pow, norm_one] at hn
  have hlt := mul_lt_mul_of_pos_left ht.2 (norm_pos_iff.mpr ht.1)
  nlinarith [ht.2]

lemma cubic_inj : InjOn cubic disk := by
  intro a ha b hb hab
  have hprod : (a - b) * (a ^ 2 + a * b + b ^ 2 - 3) = 0 := by
    calc
      _ = 3 * (cubic a - cubic b) := by unfold cubic; ring
      _ = 0 := by rw [hab, sub_self, mul_zero]
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · have hn := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h)
    have hbound := norm_add_le (a ^ 2 + a * b) (b ^ 2)
    have hbound' := norm_add_le (a ^ 2) (a * b)
    simp only [norm_pow, norm_mul] at hbound hbound'
    norm_num at hn
    have ha' := ha.2
    have hb' := hb.2
    have h₁ := mul_lt_mul_of_pos_left ha' (norm_pos_iff.mpr ha.1)
    have h₂ := mul_lt_mul_of_pos_left hb' (norm_pos_iff.mpr hb.1)
    have h₃ := mul_lt_mul_of_pos_left hb' (norm_pos_iff.mpr ha.1)
    exact False.elim (by nlinarith)

lemma jouk_inj : InjOn jouk disk := by
  intro a ha b hb hab
  have hprod : (a - b) * (a * b - 1) = 0 := by
    calc
      _ = (a * b) * (jouk a - jouk b) := by unfold jouk; field_simp [ha.1, hb.1]; ring
      _ = 0 := by rw [hab, sub_self, mul_zero]
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · have hn := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h)
    simp only [norm_mul, norm_one] at hn
    have hlt := mul_lt_mul_of_pos_left hb.2 (norm_pos_iff.mpr ha.1)
    exact False.elim (by linarith [ha.2])

lemma cubic_open : IsOpen (cubic '' disk) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t, ht, rfl⟩
  rw [← (cubic_deriv t).map_nhds_eq (cubic_deriv_ne ht)]
  exact Filter.mem_map'.mpr (Filter.mem_of_superset (disk_open.mem_nhds ht)
    (fun x hx => ⟨x, hx, rfl⟩))

lemma transport_deriv (g : ℂ → ℂ) (hg : ∀ t ∈ disk, g (cubic t) = t)
    {t : ℂ} (ht : t ∈ disk) : HasDerivAt (jouk ∘ g) (t ^ 2)⁻¹ (cubic t) := by
  have hmem : ∀ᶠ x in 𝓝 t, x ∈ disk := disk_open.mem_nhds ht
  have hg' : HasStrictDerivAt g (t ^ 2 - 1)⁻¹ (cubic t) :=
    (cubic_deriv t).to_local_left_inverse (cubic_deriv_ne ht) (hmem.mono hg)
  have hj : HasDerivAt jouk (1 + -(t ^ 2)⁻¹) (g (cubic t)) := by
    rw [hg t ht]
    exact (hasDerivAt_id t).add (hasDerivAt_inv ht.1)
  have he : (1 + -(t ^ 2)⁻¹) * (t ^ 2 - 1)⁻¹ = (t ^ 2)⁻¹ := by
    field_simp [ht.1, cubic_deriv_ne ht]; ring
  simpa only [he] using hj.comp (cubic t) hg'.hasDerivAt

lemma distance_sum {t : ℂ} (ht : t ≠ 0) :
    dist (jouk t) 2 + dist (jouk t) (-2) = 2 * (‖t‖ + ‖t‖⁻¹) := by
  have h₁ : jouk t - 2 = (t - 1) ^ 2 / t := by unfold jouk; field_simp [ht]; ring
  have h₂ : jouk t - (-2) = (t + 1) ^ 2 / t := by unfold jouk; field_simp [ht]; ring
  rw [dist_eq_norm, dist_eq_norm, h₁, h₂, norm_div, norm_div, norm_pow, norm_pow]
  have h : ‖t - 1‖ ^ 2 + ‖t + 1‖ ^ 2 = 2 * (‖t‖ ^ 2 + 1) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  rw [← add_div, h]
  field_simp [norm_ne_zero_iff.mpr ht]

lemma small_root (w : ℂ) : ∃ t : ℂ, t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ jouk t = w := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - 4) (by norm_num : 0 < (2 : ℕ))
  let t := (w + s) / 2
  have ht : t ^ 2 - w * t + 1 = 0 := by
    dsimp [t]
    linear_combination hs / 4
  have hne : t ≠ 0 := by
    intro h
    simp [h] at ht
  have hj : jouk t = w := by
    unfold jouk
    field_simp [hne]
    linear_combination ht
  by_cases h : ‖t‖ ≤ 1
  · exact ⟨t, hne, h, hj⟩
  · refine ⟨t⁻¹, inv_ne_zero hne, ?_, ?_⟩
    · rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge h))
    · simpa [jouk, add_comm] using hj

lemma radius_eq {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (hu' : u ≤ 1) (hr' : r < 1)
    (h : u + u⁻¹ = r + r⁻¹) : u = r := by
  have hp : (u - r) * (u * r - 1) = 0 := by
    field_simp [hu.ne', hr.ne'] at h
    linear_combination h
  have hlt := mul_lt_mul_of_pos_right hr' hu
  rcases mul_eq_zero.mp hp with h₀ | h₀
  · exact sub_eq_zero.mp h₀
  · exact False.elim (by linarith [mul_comm r u])

lemma focal_lt {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    dist (2 : ℂ) (-2) < 2 * (r + r⁻¹) := by
  have h : 2 - r < r⁻¹ := by
    rw [← one_div, lt_div_iff₀ hr]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hr'.ne)]
  have hd : dist (2 : ℂ) (-2) = 4 := by
    rw [dist_eq_norm]
    have he : (2 : ℂ) - (-2) = 4 := by norm_num
    rw [he]
    norm_num
  linarith

lemma density {t : ℂ} {f : ℂ → ℂ} {z : ℂ}
    (h : HasDerivAt f (t ^ 2)⁻¹ z) : (‖deriv f z‖ ^ 2)⁻¹ = ‖t‖ ^ 4 := by
  rw [h.deriv, norm_inv, norm_pow, inv_pow, inv_inv]
  ring

end OMA.EllipticMesh

open OMA.EllipticMesh

theorem OMA.solution : type_of% @OMA.S_mo_123025.main := by
  classical
  let g : ℂ → ℂ := Function.invFunOn cubic disk
  let f : ℂ → ℂ := jouk ∘ g
  have hg : ∀ t ∈ disk, g (cubic t) = t := fun _ ht => cubic_inj.leftInvOn_invFunOn ht
  have hf (t : ℂ) (ht : t ∈ disk) : f (cubic t) = jouk t := by
    change jouk (g (cubic t)) = jouk t
    rw [hg t ht]
  have hd (t : ℂ) (ht : t ∈ disk) : HasDerivAt f (t ^ 2)⁻¹ (cubic t) := transport_deriv g hg ht
  refine ⟨cubic '' disk, f, disk_nonempty.image cubic, cubic_open, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩ h
    rw [hf t ht, hf s hs] at h
    exact congrArg cubic (jouk_inj ht hs h)
  · rintro _ ⟨t, ht, rfl⟩
    rw [(hd t ht).deriv]
    exact ⟨hd t ht, inv_ne_zero (pow_ne_zero _ ht.1)⟩
  · intro c
    change (f '' {z | z ∈ cubic '' disk ∧ (‖deriv f z‖ ^ 2)⁻¹ = c}).Nonempty → _
    intro hL
    obtain ⟨_, z, hz, _⟩ := hL
    change z ∈ cubic '' disk ∧ (‖deriv f z‖ ^ 2)⁻¹ = c at hz
    obtain ⟨⟨s, hs, rfl⟩, hc⟩ := hz
    rw [density (hd s hs)] at hc
    refine ⟨2, -2, 2 * (‖s‖ + ‖s‖⁻¹), by norm_num,
      focal_lt (norm_pos_iff.mpr hs.1) hs.2, ?_⟩
    apply Set.ext
    intro w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change z ∈ cubic '' disk ∧ (‖deriv f z‖ ^ 2)⁻¹ = c at hz
      obtain ⟨⟨t, ht, rfl⟩, htc⟩ := hz
      rw [density (hd t ht), ← hc] at htc
      have hr := (pow_left_inj₀ (norm_nonneg t) (norm_nonneg s) (by norm_num : (4 : ℕ) ≠ 0)).mp htc
      change dist (f (cubic t)) 2 + dist (f (cubic t)) (-2) = _
      rw [hf t ht, distance_sum ht.1, hr]
    · intro hw
      change dist w 2 + dist w (-2) = 2 * (‖s‖ + ‖s‖⁻¹) at hw
      obtain ⟨t, ht0, ht1, htw⟩ := small_root w
      rw [← htw, distance_sum ht0] at hw
      have hr := radius_eq (norm_pos_iff.mpr ht0) (norm_pos_iff.mpr hs.1) ht1 hs.2 (by linarith)
      have ht : t ∈ disk := ⟨ht0, hr.trans_lt hs.2⟩
      exact ⟨cubic t, ⟨⟨t, ht, rfl⟩, (density (hd t ht)).trans (by rw [hr, hc])⟩,
        (hf t ht).trans htw⟩