import OMAStatements.S_mo_43201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_43201.main := by
  intro G A _ _ f hf
  have key : ∀ a b h : G, f (a + b) h - f h (a + b) = (f a h - f h a) + (f b h - f h b) := by
    intro a b h
    have h1 := hf a b h
    have h2 := hf a h b
    have h3 := hf h a b
    rw [add_comm h b] at h2
    rw [add_comm h a] at h3
    rw [← sub_eq_zero] at h1 h2 h3 ⊢
    have e : f (a + b) h - f h (a + b) - (f a h - f h a + (f b h - f h b)) =
        -((f a (b + h) + f b h - (f (a + b) h + f a b)) -
          (f a (b + h) + f h b - (f (a + h) b + f a h)) +
          (f h (a + b) + f a b - (f (a + h) b + f h a))) := by abel
    rw [e, h1, h2, h3]; simp
  refine ⟨fun g => sub_self _, key, ?_⟩
  intro g h₁ h₂
  have k := key h₁ h₂ g
  have e1 : f g (h₁ + h₂) - f (h₁ + h₂) g = -(f (h₁ + h₂) g - f g (h₁ + h₂)) := by abel
  rw [e1, k]; abel

