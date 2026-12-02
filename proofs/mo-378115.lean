import OMAStatements.S_mo_378115
import Mathlib

noncomputable def OMA.W230.f (c : ℝ) : (ℝ × ℝ) →ₗ[ℝ] QuaternionAlgebra ℝ c 0 c where
  toFun v := ⟨0, v.1, v.2, 0⟩
  map_add' := by intro a b; ext <;> simp
  map_smul' := by intro a b; ext <;> simp

theorem OMA.W230.fcond (q : QuadraticForm ℝ (ℝ × ℝ)) (c : ℝ)
    (hq : ∀ v, q v = c * (v.1 * v.1 + v.2 * v.2)) (m : ℝ × ℝ) :
    OMA.W230.f c m * OMA.W230.f c m = algebraMap ℝ (QuaternionAlgebra ℝ c 0 c) (q m) := by
  ext <;> simp [OMA.W230.f, hq, QuaternionAlgebra.algebraMap_eq] <;> ring

theorem OMA.W230.key (q : QuadraticForm ℝ (ℝ × ℝ)) (c : ℝ)
    (hq : ∀ v, q v = c * (v.1 * v.1 + v.2 * v.2)) (x : CliffordAlgebra q)
    (hx : x ∈ OMA.S_mo_378115.pinElements q) (hxx : x * x = 1)
    (hconj : ∀ v, CliffordAlgebra.ι q (-v) * x = CliffordAlgebra.involute x * CliffordAlgebra.ι q v) :
    False := by
  let F : CliffordAlgebra q →ₐ[ℝ] QuaternionAlgebra ℝ c 0 c :=
    CliffordAlgebra.lift q ⟨OMA.W230.f c, OMA.W230.fcond q c hq⟩
  have hF : ∀ v, F (CliffordAlgebra.ι q v) = ⟨0, v.1, v.2, 0⟩ := by
    intro v
    exact CliffordAlgebra.lift_ι_apply _ _ v
  have inv : ∀ y ∈ OMA.S_mo_378115.pinElements q,
      (CliffordAlgebra.involute y = y ∧ (F y).imI = 0 ∧ (F y).imJ = 0) ∨
      (CliffordAlgebra.involute y = -y ∧ (F y).re = 0 ∧ (F y).imK = 0) := by
    intro y hy
    unfold OMA.S_mo_378115.pinElements at hy
    induction hy using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨v, _, rfl⟩
      · left; simp
      · right; simp [hF]
    | one => left; simp
    | mul a b _ _ ha hb =>
      rcases ha with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases hb with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
      · left; simp [a1, a2, a3, b1, b2, b3]
      · right; simp [a1, a2, a3, b1, b2, b3]
      · right; simp [a1, a2, a3, b1, b2, b3]
      · left; simp [a1, a2, a3, b1, b2, b3]
  have hFxx : F x * F x = 1 := by rw [← map_mul, hxx, map_one]
  have e1 := congrArg F (hconj (1, 0))
  have e2 := congrArg F (hconj (0, 1))
  simp only [map_mul, map_neg, hF] at e1 e2
  rcases inv x hx with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · rw [a1] at e1
    have h1 := congrArg QuaternionAlgebra.imI e1
    have h2 := congrArg QuaternionAlgebra.re hFxx
    simp [a2, a3] at h1 h2
    have h3 : (F x).re = 0 := by linarith
    rw [h3] at h2
    nlinarith [mul_self_nonneg (c * (F x).imK)]
  · rw [a1, map_neg] at e1 e2
    have h1 := congrArg QuaternionAlgebra.imK e1
    have h1' := congrArg QuaternionAlgebra.imK e2
    have h2 := congrArg QuaternionAlgebra.re hFxx
    simp [a2, a3] at h1 h1' h2
    have h3 : (F x).imJ = 0 := by linarith
    have h4 : (F x).imI = 0 := by linarith
    rw [h3, h4] at h2
    simp at h2

noncomputable def OMA.W230.Q : QuadraticForm ℝ (ℝ × ℝ) :=
  (QuadraticMap.sq (R := ℝ)).prod QuadraticMap.sq

theorem OMA.W230.Q_apply (v : ℝ × ℝ) : OMA.W230.Q v = v.1 * v.1 + v.2 * v.2 := by
  simp [OMA.W230.Q]

noncomputable def OMA.W230.g : OMA.S_mo_378115.orthogonal OMA.W230.Q :=
  ⟨LinearEquiv.neg ℝ, by intro v; simp [OMA.W230.Q_apply]⟩

noncomputable def OMA.W230.S : GroupExtension ℤˣ (ℤˣ × OMA.S_mo_378115.orthogonal OMA.W230.Q)
    (OMA.S_mo_378115.orthogonal OMA.W230.Q) where
  inl := MonoidHom.inl _ _
  rightHom := MonoidHom.snd _ _
  inl_injective := fun a b hab => (Prod.ext_iff.mp hab).1
  range_inl_eq_ker_rightHom := by
    ext ⟨a, b⟩
    simp [MonoidHom.mem_range, Subgroup.mem_prod, eq_comm]
  rightHom_surjective := fun b => ⟨(1, b), rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_378115.main := by
  intro h
  have hpos : OMA.W230.Q.PosDef := by
    intro v hv
    rw [OMA.W230.Q_apply]
    by_contra hcon
    apply hv
    have h1 : v.1 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
    exact Prod.ext h1 h2
  obtain ⟨q, hq, j, hinj, hneg, hrange, hconj⟩ := h (ℝ × ℝ) OMA.W230.Q (Or.inl hpos)
    (ℤˣ × OMA.S_mo_378115.orthogonal OMA.W230.Q) OMA.W230.S (by
      rintro _ ⟨u, rfl⟩
      rw [Subgroup.mem_center_iff]
      rintro ⟨a, b⟩
      ext <;> simp [OMA.W230.S, mul_comm])
  have hgg : ((1 : ℤˣ), OMA.W230.g) * ((1 : ℤˣ), OMA.W230.g) = 1 := by
    ext v <;> simp [OMA.W230.g]
  have hx : j ((1 : ℤˣ), OMA.W230.g) ∈ OMA.S_mo_378115.pinElements q := by
    have : j ((1 : ℤˣ), OMA.W230.g) ∈ Set.range j := ⟨_, rfl⟩
    rw [hrange] at this
    exact this
  have hxx : j ((1 : ℤˣ), OMA.W230.g) * j ((1 : ℤˣ), OMA.W230.g) = 1 := by
    rw [← map_mul, hgg, map_one]
  have hc := hconj ((1 : ℤˣ), OMA.W230.g)
  have hc' : ∀ v, CliffordAlgebra.ι q (-v) * j ((1 : ℤˣ), OMA.W230.g) =
      CliffordAlgebra.involute (j ((1 : ℤˣ), OMA.W230.g)) * CliffordAlgebra.ι q v := hc
  rcases hq with rfl | rfl
  · exact OMA.W230.key _ 1 (by intro v; rw [OMA.W230.Q_apply]; ring) _ hx hxx hc'
  · exact OMA.W230.key _ (-1)
      (by intro v; show -(OMA.W230.Q v) = _; rw [OMA.W230.Q_apply]; ring) _ hx hxx hc'

