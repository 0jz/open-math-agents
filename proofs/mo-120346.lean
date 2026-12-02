import OMAStatements.S_mo_120346
import Mathlib

namespace OMA.W211

open MeasureTheory ProbabilityTheory Matrix

def Good {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℂ) : Prop :=
  ∀ r : ENNReal, r ≠ ⊤ → MemLp f r P

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma good_const [IsFiniteMeasure P] (c : ℂ) : Good P (fun _ => c) :=
  fun _ _ => memLp_const c

lemma good_add {f g : Ω → ℂ} (hf : Good P f) (hg : Good P g) :
    Good P (fun ω => f ω + g ω) := fun r hr => (hf r hr).add (hg r hr)

lemma good_mul {f g : Ω → ℂ} (hf : Good P f) (hg : Good P g) :
    Good P (fun ω => f ω * g ω) := fun r hr => by
  have h2 : 2 * r ≠ ⊤ := ENNReal.mul_ne_top (by simp) hr
  have : ENNReal.HolderTriple (2 * r) (2 * r) r := ⟨by
    rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]⟩
  exact (hg _ h2).mul' (hf _ h2)

lemma good_star {f : Ω → ℂ} (hf : Good P f) : Good P (fun ω => star (f ω)) :=
  fun r hr => (hf r hr).star

lemma good_sum [IsFiniteMeasure P] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Ω → ℂ) (h : ∀ i ∈ s, Good P (f i)) :
    Good P (fun ω => ∑ i ∈ s, f i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using good_const (P := P) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact good_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def GoodM {m n : Type*} (P : Measure Ω) (M : Ω → Matrix m n ℂ) : Prop :=
  ∀ i j, Good P (fun ω => M ω i j)

lemma goodM_const [IsFiniteMeasure P] {m n : Type*} (C : Matrix m n ℂ) :
    GoodM P (fun _ => C) := fun i j => good_const (C i j)

lemma goodM_add {m n : Type*} {M N : Ω → Matrix m n ℂ} (hM : GoodM P M) (hN : GoodM P N) :
    GoodM P (fun ω => M ω + N ω) := fun i j => by
  simpa only [Matrix.add_apply] using good_add (hM i j) (hN i j)

lemma goodM_mul [IsFiniteMeasure P] {m n l : Type*} [Fintype n] [DecidableEq n]
    {M : Ω → Matrix m n ℂ} {N : Ω → Matrix n l ℂ} (hM : GoodM P M) (hN : GoodM P N) :
    GoodM P (fun ω => M ω * N ω) := fun i j => by
  simp only [Matrix.mul_apply]
  exact good_sum _ _ (fun k _ => good_mul (hM i k) (hN k j))

lemma goodM_conj {m n : Type*} {M : Ω → Matrix m n ℂ} (hM : GoodM P M) :
    GoodM P (fun ω => (M ω)ᴴ) := fun i j => by
  simp only [Matrix.conjTranspose_apply]
  exact good_star (hM j i)

lemma goodM_pow [IsFiniteMeasure P] {m : Type*} [Fintype m] [DecidableEq m]
    {M : Ω → Matrix m m ℂ} (hM : GoodM P M) (k : ℕ) :
    GoodM P (fun ω => M ω ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using goodM_const (P := P) (1 : Matrix m m ℂ)
  | succ k ih =>
    simp only [pow_succ]
    exact goodM_mul ih hM

end OMA.W211

open MeasureTheory ProbabilityTheory Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_120346.main := by
  intro Ω _ P _ N K _ A _ μ Y hY _ _ n i j
  have hYg : OMA.W211.GoodM P Y := fun a b r hr => (hY a b).memLp hr
  have hZ : OMA.W211.GoodM P (fun ω => μ + Y ω) :=
    OMA.W211.goodM_add (OMA.W211.goodM_const μ) hYg
  have hB : OMA.W211.GoodM P (fun ω => A * ((μ + Y ω) * (μ + Y ω)ᴴ)) :=
    OMA.W211.goodM_mul (OMA.W211.goodM_const A)
      (OMA.W211.goodM_mul hZ (OMA.W211.goodM_conj hZ))
  have h := OMA.W211.goodM_pow hB n i j 1 (by simp)
  exact memLp_one_iff_integrable.1 h
