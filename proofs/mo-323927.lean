import OMAStatements.S_mo_323927

namespace OMA323927
open Complex MvPolynomial UniversalEnvelopingAlgebra
abbrev L := Fin 6 → ℂ

def br (a b : L) : L :=
  ![0, a 0 * b 1 - b 0 * a 1,
    I * (a 0 * b 2 - b 0 * a 2),
    (1 + I) * (a 0 * b 3 - b 0 * a 3) + (a 1 * b 2 - b 1 * a 2),
    (2 + I) * (a 0 * b 4 - b 0 * a 4) + (a 1 * b 3 - b 1 * a 3),
    (3 + I) * (a 0 * b 5 - b 0 * a 5) + (a 1 * b 4 - b 1 * a 4)]

instance : LieRing L where
  bracket := br
  add_lie a b c := by
    funext i
    change br (a+b) c i = br a c i + br b c i
    fin_cases i <;> simp [br] <;> ring
  lie_add a b c := by
    funext i
    change br a (b+c) i = br a b i + br a c i
    fin_cases i <;> simp [br] <;> ring
  lie_self a := by
    funext i
    change br a a i = 0
    fin_cases i <;> simp [br]
  leibniz_lie a b c := by
    funext i
    change br a (br b c) i = (br (br a b) c + br b (br a c)) i
    fin_cases i <;> simp [br] <;> ring

instance : LieAlgebra ℂ L where
  lie_smul s a b := by
    funext i
    change br a (s • b) i = s * br a b i
    fin_cases i <;> simp [br] <;> ring

abbrev b (i : Fin 6) : L := Pi.single i 1

lemma coords (x : L) : (∑ j : Fin 6, x j • b j) = x := by
  simpa [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin 6)).sum_repr x

lemma tr (i : Fin 6) : LinearMap.trace ℂ L (LieAlgebra.ad ℂ L (b i)) =
    if i = 0 then 7 + 4*I else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 6))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    LieAlgebra.ad_apply]
  fin_cases i <;> simp [Fin.sum_univ_succ, b, Pi.single, br, show ∀ a b : L, ⁅a,b⁆ = br a b from fun _ _ => rfl] <;> ring

abbrev U := UniversalEnvelopingAlgebra ℂ L
abbrev g (i : Fin 6) : U := ι ℂ (b i)
instance : LieRing U := LieRing.ofAssociativeRing

lemma adjoin_g : Algebra.adjoin ℂ (Set.range g) = ⊤ := by
  let A := Algebra.adjoin ℂ (Set.range g)
  have hb (x : L) : ι ℂ x ∈ A := by
    rw [← coords x, map_sum]
    apply Subalgebra.sum_mem
    intro i hi
    rw [map_smul]
    exact A.smul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) _
  apply top_unique
  intro x hx
  clear hx
  change x ∈ A
  obtain ⟨y, rfl⟩ := RingCon.mk'_surjective (UniversalEnvelopingAlgebra.ringCon ℂ L) x
  change mkAlgHom ℂ L y ∈ A
  induction y using TensorAlgebra.induction with
  | algebraMap r => rw [(mkAlgHom ℂ L).commutes]; exact A.algebraMap_mem r
  | ι y => exact hb y
  | add a b ha hb => rw [map_add]; exact A.add_mem ha hb
  | mul a b ha hb => rw [map_mul]; exact A.mul_mem ha hb

abbrev P := MvPolynomial (Fin 6) ℂ
abbrev E := Module.End ℂ P
abbrev Ex := Fin 6 →₀ ℕ
noncomputable instance : LieRing E := LieRing.ofAssociativeRing

def w : Fin 6 → ℂ := ![0, 1, I, 1+I, 2+I, 3+I]
noncomputable def W : Derivation ℂ P P := mkDerivation ℂ fun i => w i • X i
noncomputable def dgen : Fin 6 → P := ![0, 0, X 3, X 4, X 5, 0]
noncomputable def D : Derivation ℂ P P := mkDerivation ℂ dgen
noncomputable def pd (i : Fin 6) : Derivation ℂ P P := pderiv i
noncomputable def M (p : P) : E := LinearMap.mulLeft ℂ p
noncomputable def A (i : Fin 6) : E := M (X i) + (![W.toLinearMap, D.toLinearMap, 0, 0, 0, 0] : Fin 6 → E) i
@[local simp] lemma M_app (x y : P) : M x y = x*y := rfl
@[local simp] lemma W_X (i : Fin 6) : W (X i) = w i • X i := mkDerivation_X _ _ _
@[local simp] lemma D_X (i : Fin 6) : D (X i) = dgen i := mkDerivation_X _ _ _
@[local simp] lemma pd_X (i j : Fin 6) : pd i (X j) = (Pi.single i (1 : P) : Fin 6 → P) j := by
  simp [pd, pderiv_X]

lemma WD (p : P) : W (D p) - D (W p) = D p := by
  have h : ⁅W,D⁆ = D := by
    apply derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;> simp [dgen, w, ← sub_smul] <;>
      (convert one_smul ℂ (_ : P) using 2 <;> ring)
  exact DFunLike.congr_fun h p

noncomputable def ρlin : L →ₗ[ℂ] E := (Pi.basisFun ℂ (Fin 6)).constr ℂ A
@[local simp] lemma ρlin_b (i : Fin 6) : ρlin (b i) = A i := by
  simpa [ρlin, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin 6)).constr_basis ℂ A i

set_option maxHeartbeats 4000000 in
lemma ρbr_basis (i j : Fin 6) : ρlin ⁅b i,b j⁆ = ⁅ρlin (b i), ρlin (b j)⁆ := by
  simp only [ρlin_b]
  have h (i j : Fin 6) : ⁅b i,b j⁆ =
      (if i = 0 then w j • b j else 0) - (if j = 0 then w i • b i else 0) +
      (if i = 1 then (![0,0,b 3,b 4,b 5,0] : Fin 6 → L) j else 0) -
      (if j = 1 then (![0,0,b 3,b 4,b 5,0] : Fin 6 → L) i else 0) := by
    funext k
    change br (b i) (b j) k = _
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [br, w, b, Pi.single]
  rw [h]
  apply LinearMap.ext
  intro p
  fin_cases i <;> fin_cases j <;>
    simp [A, LieRing.of_associative_ring_bracket, Module.End.mul_apply, Derivation.leibniz, dgen, w] <;>
    first | (ring <;> done) | (linear_combination WD p <;> done) | linear_combination - WD p

noncomputable def ρlie : L →ₗ⁅ℂ⁆ E where
  toLinearMap := ρlin
  map_lie' := by
    intro x y
    change ρlin ⁅x,y⁆ = ⁅ρlin x,ρlin y⁆
    have h (a c : L) : ρlin ⁅∑ i : Fin 6, a i • b i, ∑ j : Fin 6, c j • b j⁆ =
        ⁅ρlin (∑ i : Fin 6, a i • b i), ρlin (∑ j : Fin 6, c j • b j)⁆ := by
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, ρbr_basis]
    simpa only [coords] using h x y

noncomputable def ρ : U →ₐ[ℂ] E := lift ℂ ρlie
lemma ρ_g (i : Fin 6) : ρ (g i) = A i := (lift_ι_apply ℂ ρlie _).trans (ρlin_b i)

section Order
variable {V : Type*} [Ring V] [Algebra ℂ V] (v : Fin 6 → V)
def word (l : List (Fin 6)) : V := (l.map v).prod

def ordered (m : Ex) : List (Fin 6) :=
  List.replicate (m 5) 5 ++ List.replicate (m 4) 4 ++ List.replicate (m 3) 3 ++
  List.replicate (m 2) 2 ++ List.replicate (m 1) 1 ++ List.replicate (m 0) 0

lemma perm_ordered (l : List (Fin 6)) : l.Perm (ordered ((l : Multiset (Fin 6)).toFinsupp)) := by
  apply List.perm_iff_count.mpr
  intro i
  fin_cases i <;> simp [ordered, List.count_replicate, Multiset.toFinsupp_apply, List.count_append]

lemma order_span (hj : ∀ i j, v i * v j - v j * v i ∈ Submodule.span ℂ (Set.range v))
    (hu : Algebra.adjoin ℂ (Set.range v) = ⊤) : Submodule.span ℂ (Set.range (word v ∘ ordered)) = ⊤ := by
  classical
  let S := Submodule.span ℂ (Set.range (word v ∘ ordered))
  have hword : ∀ l, word v l ∈ S := by
    suffices h : ∀ n : ℕ, ∀ l : List (Fin 6), l.length = n → word v l ∈ S from fun l => h _ l rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hl
      have hperm {l₁ l₂ : List (Fin 6)} (h : l₁.Perm l₂) : ∀ pre : List (Fin 6),
          pre.length + l₁.length = n → word v (pre ++ l₁) - word v (pre ++ l₂) ∈ S := by
        induction h with
        | nil => simp
        | cons a h ihp =>
          intro pre hpre
          simpa [List.append_assoc] using ihp (pre ++ [a]) (by simp at hpre ⊢; omega)
        | swap a b l =>
          intro pre hpre
          have heq : word v (pre ++ b :: a :: l) - word v (pre ++ a :: b :: l) =
              word v pre * (v b * v a - v a * v b) * word v l := by
            simp only [word, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
            noncomm_ring
          rw [heq]
          have hlin : ∀ x ∈ Submodule.span ℂ (Set.range v), word v pre * x * word v l ∈ S := by
            intro x hx
            induction hx using Submodule.span_induction with
            | mem x hx =>
              obtain ⟨j, rfl⟩ := hx
              simpa [word, List.prod_append, mul_assoc] using ih (pre ++ j :: l).length (by simp at hpre ⊢; omega) (pre ++ j :: l) rfl
            | zero => simp
            | add x y hx hy h₁ h₂ => simpa only [mul_add, add_mul] using S.add_mem h₁ h₂
            | smul r x hx h₁ => simpa only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using S.smul_mem r h₁
          exact hlin _ (hj _ _)
        | trans h₁ h₂ ih₁ ih₂ =>
          intro pre hpre
          have ha := ih₁ pre hpre
          have hb := ih₂ pre (by simpa only [← h₁.length_eq] using hpre)
          simpa only [sub_add_sub_cancel] using S.add_mem ha hb
      have hd := hperm (perm_ordered l) [] (by simpa using hl)
      have hm : word v (ordered ((l : Multiset (Fin 6)).toFinsupp)) ∈ S := Submodule.subset_span ⟨_, rfl⟩
      simpa using S.add_mem hd hm
  have hspan := Algebra.adjoin_eq_span ℂ (Set.range v)
  rw [hu, Algebra.top_toSubmodule] at hspan
  apply top_unique
  rw [hspan]
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨l, hmem, hprod⟩ := Submonoid.exists_list_of_mem_closure hy
  have hmap : ∃ l' : List (Fin 6), l'.map v = l := by
    clear hprod
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons a l ih =>
      obtain ⟨i, rfl⟩ := hmem a (by simp)
      obtain ⟨l', hl'⟩ := ih (by intro z hz; exact hmem z (by simp [hz]))
      exact ⟨i::l', by simp [hl']⟩
  obtain ⟨l', rfl⟩ := hmap
  rw [← hprod]
  exact hword l'
end Order

lemma ord_span : Submodule.span ℂ (Set.range (word g ∘ ordered)) = ⊤ := by
  refine order_span g (fun i j => ?_) adjoin_g
  have h (x : L) : ι ℂ x ∈ Submodule.span ℂ (Set.range g) := by
    rw [← coords x, map_sum]
    apply Submodule.sum_mem
    intro k hk
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [← LieRing.of_associative_ring_bracket, ← (ι ℂ (L := L)).map_lie (b i) (b j)]
  exact h _

lemma act_pow (J : Derivation ℂ P P) (i : Fin 6) (p : P) (hi : J (X i) = 0) (hp : J p = 0) (n : ℕ) :
    ((M (X i) + J.toLinearMap)^n : E) p = X i ^ n * p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ']
    simp [Derivation.leibniz, Derivation.leibniz_pow, hi, hp, mul_assoc]
lemma pow0 (n : ℕ) : (A 0 ^ n : E) 1 = X 0 ^ n := by
  simpa [A] using act_pow W 0 1 (by simp [w]) (by simp) n
lemma pow1 (n k : ℕ) : (A 1 ^ n : E) (X 0 ^ k) = X 1 ^ n * X 0 ^ k := by
  simpa [A] using act_pow D 1 (X 0 ^ k) (by simp [dgen]) (by simp [Derivation.leibniz_pow, dgen]) n
lemma pow_other (i : Fin 6) (h0 : i ≠ 0) (h1 : i ≠ 1) (n : ℕ) (p : P) :
    (A i ^ n : E) p = X i ^ n * p := by
  have h : A i = M (X i) := by fin_cases i <;> simp_all [A]
  simpa [h] using act_pow (0 : Derivation ℂ P P) i p (by simp) (by simp) n

lemma sym_word (m : Ex) : word A (ordered m) 1 = monomial m (1 : ℂ) := by
  simp only [word, ordered, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate,
    Module.End.mul_apply]
  rw [pow0, pow1]
  simp only [pow_other 2 (by decide) (by decide), pow_other 3 (by decide) (by decide),
    pow_other 4 (by decide) (by decide), pow_other 5 (by decide) (by decide)]
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change _ = (X 0 : P)^m 0 * (X 1 ^ m 1 * (X 2 ^ m 2 * (X 3 ^ m 3 * (X 4 ^ m 4 * X 5 ^ m 5))))
  ring

noncomputable def sym : U →ₗ[ℂ] P := (LinearMap.applyₗ (R := ℂ) (1 : P)).comp ρ.toLinearMap
lemma sym_eval (e : U) : sym e = ρ e 1 := rfl

lemma sym_corr (m : Ex) : sym (word g (ordered m)) = monomial m (1 : ℂ) := by
  rw [sym_eval]
  have h (l : List (Fin 6)) : ρ (word g l) = word A l := by
    induction l with
    | nil => simp [word]
    | cons i l ih => simpa only [word, List.map_cons, List.prod_cons, map_mul, ρ_g] using congrArg (A i * ·) ih
  rw [h, sym_word]

noncomputable def unpack : P →ₗ[ℂ] U := (basisMonomials (Fin 6) ℂ).constr ℂ (word g ∘ ordered)
lemma unpack_mon (m : Ex) : unpack (monomial m (1 : ℂ)) = word g (ordered m) := by
  simpa [unpack] using (basisMonomials (Fin 6) ℂ).constr_basis ℂ (word g ∘ ordered) m

lemma sym_unpack (p : P) : sym (unpack p) = p := by
  have h : sym.comp unpack = LinearMap.id := by
    apply (basisMonomials (Fin 6) ℂ).ext
    intro m
    simp [unpack_mon, sym_corr]
  exact DFunLike.congr_fun h p

lemma unpack_sym (e : U) : unpack (sym e) = e := by
  have hz : e ∈ unpack.range := by
    have hs : Submodule.span ℂ (Set.range (word g ∘ ordered)) ≤ unpack.range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl⟩
      exact ⟨monomial m 1, unpack_mon m⟩
    rw [ord_span] at hs
    exact hs Submodule.mem_top
  obtain ⟨p, rfl⟩ := hz
  rw [sym_unpack]

lemma sym_mem (e : U) (hm : ∀ m : Ex, coeff m (sym e) ≠ 0 → m 0 = 0) :
    e ∈ Algebra.adjoin ℂ (g '' {i : Fin 6 | i ≠ 0}) := by
  let S := Algebra.adjoin ℂ (g '' {i : Fin 6 | i ≠ 0})
  have h (m : Ex) (h0 : m 0 = 0) : word g (ordered m) ∈ S := by
    apply Subalgebra.list_prod_mem
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    apply Algebra.subset_adjoin
    refine ⟨j, ?_, rfl⟩
    intro hh
    subst j
    simp [ordered, h0, List.mem_replicate] at hj
  have ha (p : P) : unpack p = ∑ m ∈ p.support, coeff m p • word g (ordered m) := by
    have hm (m : Ex) (a : ℂ) : monomial m a = a • monomial m (1 : ℂ) := by rw [smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [← support_sum_monomial_coeff p]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [hm m (coeff m p), map_smul, unpack_mon]
  rw [← unpack_sym e, ha]
  apply Subalgebra.sum_mem
  intro m hm'
  exact S.smul_mem (h m (hm m (MvPolynomial.mem_support_iff.mp hm'))) _

noncomputable def shift (c : ℂ) : P →ₐ[ℂ] P := aeval fun i => X i + if i = 0 then C c else 0
@[local simp] lemma shift_X (c : ℂ) (i : Fin 6) : shift c (X i) = X i + if i = 0 then C c else 0 := aeval_X _ _

lemma shift_add (c d : ℂ) : (shift c).comp (shift d) = shift (c+d) := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i = 0 <;> simp [hi, add_assoc, map_add]
lemma shift_zero : shift 0 = AlgHom.id ℂ P := by
  apply MvPolynomial.algHom_ext
  intro i
  simp

lemma single_le (m : Ex) (i : Fin 6) (h : m i ≠ 0) : Finsupp.single i 1 ≤ m := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Finsupp.single_eq_same] using (show 1 ≤ m i by omega)
  · simp [hj]

lemma pd_support (p : P) (i : Fin 6) (hp : pderiv i p = 0) :
    ∀ m : Ex, coeff m p ≠ 0 → m i = 0 := by
  intro m hm
  by_contra h0
  let n := m - Finsupp.single i 1
  have hn : n + Finsupp.single i 1 = m := tsub_add_cancel_of_le (single_le m i h0)
  have h := congrArg (coeff n) hp
  rw [coeff_pderiv, hn, coeff_zero] at h
  have h' : (↑(n i) + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n i))
  exact hm ((mul_eq_zero.mp h).resolve_right h')

lemma shift_support (p : P) (c : ℂ) (hc : c ≠ 0) (hp : shift c p = p) :
    ∀ m : Ex, coeff m p ≠ 0 → m 0 = 0 := by
  have h (n : ℕ) : shift (n • c) p = p := by
    induction n with
    | zero => simp [shift_zero]
    | succ n ih => rw [succ_nsmul, ← shift_add, AlgHom.comp_apply, hp, ih]
  let f : P →ₐ[ℂ] Polynomial P := aeval fun i => Polynomial.C (X i) + if i = 0 then Polynomial.X else 0
  have H (d : ℂ) (q : P) : (f q).eval (C d) = shift d q := by
    have heq : ((Polynomial.evalRingHom (C d)).comp f.toRingHom) = (shift d).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change Polynomial.eval (C d) (f (C r)) = shift d (C r)
        rw [show f (C r) = Polynomial.C (C r) from (f.commutes r), show shift d (C r) = C r from (shift d).commutes r, Polynomial.eval_C]
      · intro i
        change Polynomial.eval (C d) (f (X i)) = shift d (X i)
        by_cases hi : i = 0 <;> simp [f, hi]
    exact DFunLike.congr_fun heq q
  have hinf : {x : P | (f p).eval x = (Polynomial.C p).eval x}.Infinite := by
    have hinj : Function.Injective (fun n : ℕ => (C (n • c) : P)) := by
      intro a b hab
      apply Nat.cast_injective (R := ℂ)
      exact mul_right_cancel₀ hc (by simpa [nsmul_eq_mul] using (C_injective (Fin 6) ℂ) hab)
    apply (Set.infinite_range_of_injective hinj).mono
    rintro x ⟨n,rfl⟩
    change (f p).eval (C (n • c)) = (Polynomial.C p).eval (C (n • c))
    rw [H, Polynomial.eval_C, h]
  have heq := Polynomial.eq_of_infinite_eval_eq (f p) (Polynomial.C p) hinf
  have H0 (q : P) : (f q).coeff 0 = q := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [shift_zero] using H 0 q
  have H1 (q : P) : (f q).coeff 1 = pderiv (0 : Fin 6) q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [show f (C a) = Polynomial.C (C a) from f.commutes a]
    | add p q hp hq => simp [hp, hq]
    | mul_X q i ih =>
      have hX1 : (f (X i)).coeff 1 = pderiv (0 : Fin 6) (X i : P) := by
        by_cases hi : i = 0 <;> simp [f, hi, pderiv_X]
      rw [map_mul, Polynomial.coeff_mul, pderiv_mul, Finset.Nat.sum_antidiagonal_succ]
      simp [H0, ih, hX1, add_comm, pderiv_X]
  apply pd_support
  rw [← H1, heq]
  simp

noncomputable def B5 : E := M (X 5) * (shift (3+I)).toLinearMap
noncomputable def B4 : E := M (X 4) + M (X 5) * (pd 1).toLinearMap

lemma shift_der (J : Derivation ℂ P P) (c : ℂ) (hj : ∀ i, shift c (J (X i)) = J (X i)) (p : P) :
    J (shift c p) = shift c (J p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [show shift c (C a) = C a from (shift c).commutes a]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have hX : J (shift c (X i)) = J (X i) := by
      by_cases hi : i = 0 <;> simp [hi]
    rw [map_mul, J.leibniz, hp, hX, J.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hj]
lemma shift_W (c : ℂ) (p : P) : W (shift c p) = shift c (W p) := by
  apply shift_der
  intro i
  fin_cases i <;> simp [w]
lemma shift_D (c : ℂ) (p : P) : D (shift c p) = shift c (D p) := by
  apply shift_der
  intro i
  fin_cases i <;> simp [dgen]

lemma comm0 (i : Fin 6) : Commute (A i) (M (X 0)) := by
  apply LinearMap.ext
  intro p
  fin_cases i <;> simp [A, Module.End.mul_apply, Derivation.leibniz, w, dgen] <;> ring

lemma comm5 (i : Fin 6) : Commute (A i) B5 := by
  apply LinearMap.ext
  intro p
  fin_cases i
  · change X 0 * (X 5 * shift (3+I) p) + W (X 5 * shift (3+I) p) =
      X 5 * shift (3+I) (X 0 * p + W p)
    rw [W.leibniz, W_X, show w 5 = 3+I from rfl, map_add, map_mul, shift_X, if_pos rfl, shift_W]
    simp only [smul_eq_mul, smul_eq_C_mul]
    ring
  all_goals simp [A, B5, Module.End.mul_apply, Derivation.leibniz, shift_D, dgen] <;> ring

lemma comm1 (i : Fin 6) (hi : i ≠ 0) : Commute (A i) (M (X 1)) := by
  apply LinearMap.ext
  intro p
  fin_cases i <;> simp_all [A, Module.End.mul_apply, Derivation.leibniz, dgen] <;> ring

lemma Dpd (p : P) : D (pd 1 p) = pd 1 (D p) := by
  have h : ⁅D, pd 1⁆ = 0 := by
    apply derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;> simp [dgen, pd_X, Pi.single]
  have hh : ⁅D, pd 1⁆ p = (0 : Derivation ℂ P P) p := DFunLike.congr_fun h p
  rwa [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at hh

lemma comm4 (i : Fin 6) (hi : i ≠ 0) : Commute (A i) B4 := by
  apply LinearMap.ext
  intro p
  fin_cases i <;>
    simp_all [B4, A, Module.End.mul_apply, Derivation.leibniz, Dpd, dgen, pd_X, Pi.single] <;> ring

lemma commute_from (B : E) {s : Set U} {e : U} (he : e ∈ Algebra.adjoin ℂ s)
    (hB : ∀ x ∈ s, Commute (ρ x) B) : Commute (ρ e) B := by
  induction he using Algebra.adjoin_induction with
  | mem x hx => exact hB x hx
  | algebraMap r => rw [ρ.commutes]; exact Algebra.commutes r B
  | add x y _ _ hx hy => rw [map_add]; exact hx.add_left hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_left hy

lemma sym_lie (e : U) (i : Fin 6) (B : E) (hB : Commute (ρ e) B) (hB' : B 1 = A i 1) :
    sym (g i * e - e * g i) = A i (sym e) - B (sym e) := by
  have ht := DFunLike.congr_fun hB.eq (1 : P)
  simp only [Module.End.mul_apply, hB'] at ht
  simp only [sym_eval, map_sub, map_mul, Module.End.mul_apply, ρ_g, ht]

lemma polynomial_conditions (e : U) (h : ∀ i : Fin 6,
    g i * e - e * g i = (if i = 0 then 7 + 4*I else 0 : ℂ) • e) :
    W (sym e) = (7+4*I : ℂ) • sym e ∧ D (sym e) = 0 ∧
      ∀ m : Ex, coeff m (sym e) ≠ 0 → m 0 = 0 ∧ m 1 = 0 := by
  have htop : e ∈ Algebra.adjoin ℂ (Set.range g) := by rw [adjoin_g]; trivial
  have h5 := sym_lie e 5 B5 (commute_from B5 htop (by rintro _ ⟨i,rfl⟩; rw [ρ_g]; exact comm5 i)) (by simp [B5,A,Module.End.mul_apply])
  rw [h 5] at h5
  have hS : shift (3+I) (sym e) = sym e := by
    have hx : 0 = X 5 * sym e - X 5 * shift (3+I) (sym e) := by
      simpa [A,B5,Module.End.mul_apply] using h5
    exact (mul_left_cancel₀ (X_ne_zero 5) (sub_eq_zero.mp hx.symm)).symm
  have hw := shift_support (sym e) (3+I) (by
    intro H; have := congrArg Complex.im H; simp [Complex.add_im] at this) hS
  have hsub := sym_mem e hw
  have h0 := sym_lie e 0 (M (X 0)) (commute_from _ htop (by rintro _ ⟨i,rfl⟩; rw [ρ_g]; exact comm0 i)) (by simp [A])
  have h1 := sym_lie e 1 (M (X 1)) (commute_from _ hsub (by rintro _ ⟨i,hi,rfl⟩; rw [ρ_g]; exact comm1 i hi)) (by simp [A])
  have h4 := sym_lie e 4 B4 (commute_from _ hsub (by rintro _ ⟨i,hi,rfl⟩; rw [ρ_g]; exact comm4 i hi)) (by simp [B4,A,Module.End.mul_apply])
  rw [h 0] at h0
  rw [h 1] at h1
  rw [h 4] at h4
  have hh : pd 1 (sym e) = 0 := by
    have hz : 0 = X 4 * sym e - (X 4 * sym e + X 5 * pd 1 (sym e)) := by
      simpa [A, B4, Module.End.mul_apply] using h4
    have hc : X 5 * pd 1 (sym e) = 0 := by linear_combination hz
    exact (mul_eq_zero.mp hc).resolve_left (X_ne_zero 5)
  exact ⟨by simpa [A] using h0.symm, by simpa [A] using h1.symm,
    fun m hm => ⟨hw m hm, pd_support _ 1 hh m hm⟩⟩

def ex (a b c d : ℕ) : Ex := ⟨Finset.univ.filter (fun i => (![0,0,a,b,c,d] : Fin 6 → ℕ) i ≠ 0), ![0,0,a,b,c,d], by simp⟩

@[local simp] lemma ex_apply (a b c d : ℕ) :
    ex a b c d 0 = 0 ∧ ex a b c d 1 = 0 ∧ ex a b c d 2 = a ∧ ex a b c d 3 = b ∧
    ex a b c d 4 = c ∧ ex a b c d 5 = d := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

lemma coeffD (p : P) (m : Ex) :
    coeff m (D p) =
      (if m 3 = 0 then 0 else coeff (m - Finsupp.single 3 1 + Finsupp.single 2 1) p * ((m 2 + 1 : ℕ) : ℂ)) +
      (if m 4 = 0 then 0 else coeff (m - Finsupp.single 4 1 + Finsupp.single 3 1) p * ((m 3 + 1 : ℕ) : ℂ)) +
      (if m 5 = 0 then 0 else coeff (m - Finsupp.single 5 1 + Finsupp.single 4 1) p * ((m 4 + 1 : ℕ) : ℂ)) := by
  have HD : D = (X 3 : P) • pd 2 + (X 4 : P) • pd 3 + (X 5 : P) • pd 4 := by
    apply derivation_ext
    intro i
    fin_cases i <;> simp [dgen, pd_X, Pi.single]
  rw [HD]
  simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, coeff_add,
    pd, coeff_X_mul', coeff_pderiv, Finsupp.tsub_apply]
  simp [Finsupp.mem_support_iff, ite_not]

lemma coeffW (p : P) (m : Ex) : coeff m (W p) =
    ((m 1 : ℂ) + I * m 2 + (1+I) * m 3 + (2+I) * m 4 + (3+I) * m 5) * coeff m p := by
  have HW : W = (X 1 : P) • pd 1 + (I • X 2 : P) • pd 2 +
      ((1+I : ℂ) • X 3 : P) • pd 3 + ((2+I : ℂ) • X 4 : P) • pd 4 + ((3+I : ℂ) • X 5 : P) • pd 5 := by
    apply derivation_ext
    intro i
    fin_cases i <;> simp [w, pd_X, Pi.single]
  have h (i : Fin 6) : coeff m (X i * pd i p) = (m i : ℂ) * coeff m p := by
    by_cases hi : m i = 0
    · simp [coeff_X_mul', Finsupp.mem_support_iff, hi]
    · rw [coeff_X_mul', if_pos (Finsupp.mem_support_iff.mpr hi), pd, coeff_pderiv,
        tsub_add_cancel_of_le (single_le m i hi)]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), mul_comm]
  rw [HW]
  simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, coeff_add, smul_mul_assoc,
    coeff_smul, h]
  change (m 1 : ℂ) * coeff m p + I * ((m 2 : ℂ) * coeff m p) +
    (1+I) * ((m 3 : ℂ) * coeff m p) + (2+I) * ((m 4 : ℂ) * coeff m p) +
    (3+I) * ((m 5 : ℂ) * coeff m p) = _
  ring

set_option maxHeartbeats 4000000 in
lemma obstruction (p : P) (hW : W p = (7+4*I : ℂ) • p) (hD : D p = 0)
    (hp : ∀ m : Ex, coeff m p ≠ 0 → m 0 = 0 ∧ m 1 = 0) : p = 0 := by
  have hw (m : Ex) (hm : coeff m p ≠ 0) :
      m 2 + m 3 + m 4 + m 5 = 4 ∧ m 3 + 2 * m 4 + 3 * m 5 = 7 := by
    have h := congrArg (coeff m) hW
    rw [coeffW, coeff_smul, smul_eq_mul] at h
    have h' := mul_right_cancel₀ hm h
    have hr := congrArg Complex.re h'
    have hi := congrArg Complex.im h'
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, (hp m hm).2] at hr hi
    exact ⟨by exact_mod_cast hi, by exact_mod_cast hr⟩
  have hs (m : Ex) (hm : coeff m p ≠ 0) :
      m = ex 0 1 3 0 ∨ m = ex 0 2 1 1 ∨ m = ex 1 0 2 1 ∨ m = ex 1 1 0 2 := by
    obtain ⟨h0,h1⟩ := hp m hm
    obtain ⟨h2,h3⟩ := hw m hm
    have hn : (m 2 = 0 ∧ m 3 = 1 ∧ m 4 = 3 ∧ m 5 = 0) ∨
        (m 2 = 0 ∧ m 3 = 2 ∧ m 4 = 1 ∧ m 5 = 1) ∨
        (m 2 = 1 ∧ m 3 = 0 ∧ m 4 = 2 ∧ m 5 = 1) ∨
        (m 2 = 1 ∧ m 3 = 1 ∧ m 4 = 0 ∧ m 5 = 2) := by omega
    rcases hn with h|h|h|h
    · left; rcases h with ⟨ha,hb,hc,hd⟩; apply Finsupp.ext; intro i; fin_cases i <;> simpa [ex] using ‹_›
    · right; left; rcases h with ⟨ha,hb,hc,hd⟩; apply Finsupp.ext; intro i; fin_cases i <;> simpa [ex] using ‹_›
    · right; right; left; rcases h with ⟨ha,hb,hc,hd⟩; apply Finsupp.ext; intro i; fin_cases i <;> simpa [ex] using ‹_›
    · right; right; right; rcases h with ⟨ha,hb,hc,hd⟩; apply Finsupp.ext; intro i; fin_cases i <;> simpa [ex] using ‹_›
  have hc (m : Ex) : coeff m (D p) = 0 := by rw [hD, coeff_zero]
  have ea : ex 0 0 4 0 - Finsupp.single 4 1 + Finsupp.single 3 1 = ex 0 1 3 0 := by
    apply Finsupp.ext; intro i; fin_cases i <;> simp [ex, Finsupp.add_apply, Finsupp.tsub_apply]
  have eb₁ : ex 0 1 2 1 - Finsupp.single 3 1 + Finsupp.single 2 1 = ex 1 0 2 1 := by
    apply Finsupp.ext; intro i; fin_cases i <;> simp [ex, Finsupp.add_apply, Finsupp.tsub_apply]
  have eb₂ : ex 0 1 2 1 - Finsupp.single 4 1 + Finsupp.single 3 1 = ex 0 2 1 1 := by
    apply Finsupp.ext; intro i; fin_cases i <;> simp [ex, Finsupp.add_apply, Finsupp.tsub_apply]
  have eb₃ : ex 0 1 2 1 - Finsupp.single 5 1 + Finsupp.single 4 1 = ex 0 1 3 0 := by
    apply Finsupp.ext; intro i; fin_cases i <;> simp [ex, Finsupp.add_apply, Finsupp.tsub_apply]
  have ec₁ : ex 0 2 0 2 - Finsupp.single 3 1 + Finsupp.single 2 1 = ex 1 1 0 2 := by
    apply Finsupp.ext; intro i; fin_cases i <;> simp [ex, Finsupp.add_apply, Finsupp.tsub_apply]
  have ec₂ : ex 0 2 0 2 - Finsupp.single 5 1 + Finsupp.single 4 1 = ex 0 2 1 1 := by
    apply Finsupp.ext; intro i; fin_cases i <;> simp [ex, Finsupp.add_apply, Finsupp.tsub_apply]
  have ed₁ : ex 1 0 1 2 - Finsupp.single 4 1 + Finsupp.single 3 1 = ex 1 1 0 2 := by
    apply Finsupp.ext; intro i; fin_cases i <;> simp [ex, Finsupp.add_apply, Finsupp.tsub_apply]
  have ed₂ : ex 1 0 1 2 - Finsupp.single 5 1 + Finsupp.single 4 1 = ex 1 0 2 1 := by
    apply Finsupp.ext; intro i; fin_cases i <;> simp [ex, Finsupp.add_apply, Finsupp.tsub_apply]
  have eA := hc (ex 0 0 4 0)
  have eB := hc (ex 0 1 2 1)
  have eC := hc (ex 0 2 0 2)
  have eE := hc (ex 1 0 1 2)
  norm_num [coeffD, ea, eb₁, eb₂, eb₃, ec₁, ec₂, ed₁, ed₂] at eA eB eC eE
  have h3 : coeff (ex 1 0 2 1) p = 0 := by linear_combination (eB - 3*eA - 2*eC + 2*eE) / 5
  have h4 : coeff (ex 1 1 0 2) p = 0 := by linear_combination eE - 2*h3
  have h2 : coeff (ex 0 2 1 1) p = 0 := by linear_combination eC-h4
  apply MvPolynomial.eq_zero_iff.mpr
  intro m
  by_contra hn
  rcases hs m hn with rfl|rfl|rfl|rfl <;> contradiction

end OMA323927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323927.main) := by
  intro h
  obtain ⟨e, he, H⟩ := h OMA323927.L
  have hh (i : Fin 6) : OMA323927.g i * e - e * OMA323927.g i = (if i = 0 then 7 + 4*Complex.I else 0 : ℂ) • e := by
    simpa only [OMA323927.tr] using H (OMA323927.b i)
  obtain ⟨hW,hD,hp⟩ := OMA323927.polynomial_conditions e hh
  have hz := OMA323927.obstruction (OMA323927.sym e) hW hD hp
  apply he
  rw [← OMA323927.unpack_sym e, hz, map_zero]