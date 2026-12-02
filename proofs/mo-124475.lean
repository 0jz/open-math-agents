import OMAStatements.S_mo_124475
import Mathlib

namespace OMA.W247

def chkAux (n : ℕ) : ℕ → List ℕ → Bool
  | 0, t => decide (OMA.S_mo_124475.reform n t = OMA.S_mo_124475.classical n t)
  | l + 1, t => (List.range n).all (fun x => chkAux n l (x :: t))

theorem chkAux_sound (n : ℕ) : ∀ (l : ℕ) (t : List ℕ), chkAux n l t = true →
    ∀ a : List ℕ, a.length = l → (∀ x ∈ a, x < n) →
      OMA.S_mo_124475.reform n (a.reverse ++ t) = OMA.S_mo_124475.classical n (a.reverse ++ t)
  | 0, t, h, a, hl, _ => by
    have : a = [] := List.length_eq_zero_iff.mp hl
    subst this
    simpa [chkAux] using h
  | l + 1, t, h, a, hl, hx => by
    cases a with
    | nil => simp at hl
    | cons x a' =>
      simp only [chkAux, List.all_eq_true, List.mem_range] at h
      have h1 := chkAux_sound n l (x :: t) (h x (hx x List.mem_cons_self)) a'
        (by simpa using hl) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      simpa [List.reverse_cons, List.append_assoc] using h1

theorem chk5 : ∀ n : Fin 6, chkAux n.val n.val [] = true := by decide +kernel

theorem chk6_0 : ∀ x : Fin 6, chkAux 6 4 [x.val, 0] = true := by decide +kernel

theorem chk6_1 : ∀ x : Fin 6, chkAux 6 4 [x.val, 1] = true := by decide +kernel

theorem chk6_2 : ∀ x : Fin 6, chkAux 6 4 [x.val, 2] = true := by decide +kernel

theorem chk6_3 : ∀ x : Fin 6, chkAux 6 4 [x.val, 3] = true := by decide +kernel

theorem chk6_4 : ∀ x : Fin 6, chkAux 6 4 [x.val, 4] = true := by decide +kernel

theorem chk6_5 : ∀ x : Fin 6, chkAux 6 4 [x.val, 5] = true := by decide +kernel

theorem chk6 : ∀ c : Fin 6, chkAux 6 5 [c.val] = true := by
  intro c
  show (List.range 6).all (fun x => chkAux 6 4 [x, c.val]) = true
  rw [List.all_eq_true]
  intro x hx'
  have hx := List.mem_range.mp hx'
  fin_cases c
  · exact chk6_0 ⟨x, hx⟩
  · exact chk6_1 ⟨x, hx⟩
  · exact chk6_2 ⟨x, hx⟩
  · exact chk6_3 ⟨x, hx⟩
  · exact chk6_4 ⟨x, hx⟩
  · exact chk6_5 ⟨x, hx⟩

end OMA.W247

theorem OMA.solution : type_of% @OMA.S_mo_124475.main := by
  intro n hn a hl hx
  have key : OMA.W247.chkAux n n [] = true := by
    rcases Nat.lt_or_ge n 6 with h | h
    · exact OMA.W247.chk5 ⟨n, h⟩
    · have h6 : n = 6 := by omega
      subst h6
      show (List.range 6).all (fun x => OMA.W247.chkAux 6 5 [x]) = true
      rw [List.all_eq_true]
      intro x hx6
      exact OMA.W247.chk6 ⟨x, List.mem_range.mp hx6⟩
  have h := OMA.W247.chkAux_sound n n [] key a.reverse (by simpa using hl)
    (fun x hx' => hx x (by simpa using hx'))
  simpa using h
