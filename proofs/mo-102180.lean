import OMAStatements.S_mo_102180

namespace OMA.X_mo_102180

variable {ι A : Type*} [Ring A] [Algebra ℂ A]

theorem key (G : ι → A) (g : ι → ι → ℂ)
    (h : ∀ a b, G a * G b + G b * G a = (2 * g a b) • (1 : A)) (a b c : ι) :
    G a * G b * G c - G c * (G a * G b) = (2 * g b c) • G a - (2 * g a c) • G b := by
  have e : G a * G b * G c - G c * (G a * G b)
      = G a * (G b * G c + G c * G b) - (G a * G c + G c * G a) * G b := by noncomm_ring
  rw [e, h, h]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem key2 (G : ι → A) (g : ι → ι → ℂ)
    (h : ∀ a b, G a * G b + G b * G a = (2 * g a b) • (1 : A)) (a b c d : ι) :
    G a * G b * (G c * G d) - G c * G d * (G a * G b)
      = (2 * g b c) • (G a * G d) - (2 * g a c) • (G b * G d)
        + (2 * g b d) • (G c * G a) - (2 * g a d) • (G c * G b) := by
  have e : G a * G b * (G c * G d) - G c * G d * (G a * G b)
      = (G a * G b * G c - G c * (G a * G b)) * G d
        + G c * (G a * G b * G d - G d * (G a * G b)) := by noncomm_ring
  rw [e, key G g h, key G g h]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  abel

theorem gen (G : ι → A) (g : ι → ι → ℂ)
    (h : ∀ a b, G a * G b + G b * G a = (2 * g a b) • (1 : A)) (a b c d : ι) :
    let S : ι → ι → A := fun x y => (Complex.I / 4) • (G x * G y - G y * G x)
    S a b * S c d - S c d * S a b =
      Complex.I • (g a d • S b c + g b c • S a d - g a c • S b d - g b d • S a c) := by
  intro S
  have hS : ∀ x y, S x y = (Complex.I / 2) • (G x * G y) - (Complex.I / 2 * g x y) • (1 : A) := by
    intro x y
    have hyx : G y * G x = (2 * g x y) • (1 : A) - G x * G y := by
      rw [← h x y]; abel
    simp only [S, hyx]
    module
  have hc := key2 G g h a b c d
  have hca : G c * G a = (2 * g a c) • (1 : A) - G a * G c := by rw [← h a c]; abel
  have hcb : G c * G b = (2 * g b c) • (1 : A) - G b * G c := by rw [← h b c]; abel
  rw [hca, hcb] at hc
  rw [hS a b, hS c d, hS b c, hS a d, hS b d, hS a c]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub] at hc ⊢
  linear_combination (norm := module) (Complex.I / 2 * (Complex.I / 2)) • hc

end OMA.X_mo_102180

theorem OMA.solution : type_of% @OMA.S_mo_102180.main := by
  intro m n N Γ h μ ν l r
  exact OMA.X_mo_102180.gen Γ (OMA.S_mo_102180.g m n) h μ ν l r
