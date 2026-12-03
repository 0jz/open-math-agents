import OMAStatements.S_mo_8865

namespace OMA.S_mo_8865

open scoped Quotient

universe u v w

variable {R A B M : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup M] [Module R M]

private theorem product_baer {R : Type u} {I : Type v} {E : Type w}
    [Ring R] [AddCommGroup E] [Module R E] {j : R →ₗ[R] E}
    (hj : IsInjectiveHull j) : Module.Baer R (I → E) := by
  have : Small.{w} R := small_of_injective hj.1.1
  have hE := Module.Baer.of_injective hj.2
  intro J a
  choose b hb using fun k : I ↦ hE J ((LinearMap.proj k).comp a)
  exact ⟨LinearMap.pi b, fun r hr ↦ funext fun k ↦ hb k r hr⟩

private theorem quotient_injective
    (hR : ∀ J : Ideal R, Module.Projective R J) (hB : Module.Baer R B)
    (g : B →ₗ[R] M) (hg : Function.Surjective g) : Module.Injective R M := by
  apply Module.Baer.injective
  intro J a
  have : Module.Projective R J := hR J
  obtain ⟨b, hb⟩ := Module.projective_lifting_property g a hg
  obtain ⟨b', hb'⟩ := hB J b
  refine ⟨g.comp b', fun r hr ↦ ?_⟩
  change g (b' r) = a ⟨r, hr⟩
  rw [hb' r hr]
  exact DFunLike.congr_fun hb ⟨r, hr⟩

private theorem pushout_criterion {i : A →ₗ[R] B} (hi : Function.Injective i)
    (p : A →ₗ[R] M) (hp : Function.Surjective p)
    (hN : Module.Injective R (PushoutModule i p)) :
    IsInjectiveHull (pushoutInclusion i p hp) ↔
      ∀ e : B, e ∉ LinearMap.range i → ∃ (r : R) (x : A), r • e = i x ∧ p x ≠ 0 := by
  let K := (LinearMap.ker p).map i
  let q := K.mkQ
  let f := pushoutInclusion i p hp
  change IsInjectiveHull f ↔ _
  have hcomm (x : A) : f (p x) = q (i x) := by
    simp [f, pushoutInclusion, q, Submodule.mkQ_apply]
  have hzero (e : B) : q e = 0 ↔ e ∈ K := Submodule.Quotient.mk_eq_zero K
  have hpreimage {e : B} {x : A} (he : q e = q (i x)) :
      ∃ y : A, i y = e ∧ p y = p x := by
    have hdiff : e - i x ∈ K := (hzero _).mp (by rw [map_sub, he, sub_self])
    obtain ⟨k, hk, hke⟩ := Submodule.mem_map.mp hdiff
    refine ⟨k + x, ?_, ?_⟩
    · rw [map_add, hke, sub_add_cancel]
    · rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  constructor
  · intro hf e he
    have hne : q e ≠ 0 := by
      intro h
      obtain ⟨x, _, hx⟩ := Submodule.mem_map.mp ((hzero _).mp h)
      exact he ⟨x, hx⟩
    obtain ⟨r, m, hr, hm⟩ := hf.1.2 (q e) hne
    obtain ⟨x, rfl⟩ := hp m
    have hq : q (r • e) = q (i x) := by rw [map_smul, hr, hcomm]
    obtain ⟨y, hy, hpy⟩ := hpreimage hq
    exact ⟨r, y, hy.symm, hpy.symm ▸ hm⟩
  · intro h
    refine ⟨⟨?_, ?_⟩, hN⟩
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro m hm
      obtain ⟨x, rfl⟩ := hp m
      have hq : q (i x) = q (i 0) := by simpa [hcomm] using hm
      obtain ⟨y, hy, hpy⟩ := hpreimage hq
      simpa only [hi hy, map_zero] using hpy
    · intro n hn
      obtain ⟨e, rfl⟩ := K.mkQ_surjective n
      by_cases he : e ∈ LinearMap.range i
      · obtain ⟨x, rfl⟩ := he
        refine ⟨1, p x, by rw [one_smul, hcomm], ?_⟩
        intro hz
        exact hn (by rw [← hcomm, hz, map_zero])
      · obtain ⟨r, x, hr, hx⟩ := h e he
        exact ⟨r, p x, by rw [hcomm, ← map_smul, hr], hx⟩

private theorem criterion_of_injective_ker {i : A →ₗ[R] B} {p : A →ₗ[R] M}
    (hi : EssentialEmbedding i) (hK : Module.Baer R (LinearMap.ker p)) :
    ∀ e : B, e ∉ LinearMap.range i → ∃ (r : R) (x : A), r • e = i x ∧ p x ≠ 0 := by
  let k := (LinearMap.ker p).subtype
  obtain ⟨s, hs⟩ := hK.extension_property (i.comp k)
    (hi.1.comp Subtype.val_injective) LinearMap.id
  have hrestrict (x : LinearMap.ker p) : s (i (x : A)) = x :=
    DFunLike.congr_fun hs x
  intro e he
  let d := e - i (s e : A)
  have hd : d ≠ 0 := fun h ↦ he ⟨s e, (sub_eq_zero.mp h).symm⟩
  have hsd : s d = 0 := by simp [d, hrestrict]
  obtain ⟨r, x, hr, hx⟩ := hi.2 d hd
  have hpx : p x ≠ 0 := by
    intro hz
    let xK : LinearMap.ker p := ⟨x, LinearMap.mem_ker.mpr hz⟩
    have hsx : s (i x) = 0 := by rw [← hr, map_smul, hsd, smul_zero]
    have hxK : xK = 0 := (hrestrict xK).symm.trans hsx
    exact hx (congrArg Subtype.val hxK)
  refine ⟨r, x + r • (s e : A), ?_, ?_⟩
  · have hsub : r • e - r • i (s e : A) = i x := by
      simpa only [d, smul_sub] using hr
    simpa only [map_add, map_smul] using sub_eq_iff_eq_add.mp hsub
  · have hz : p (s e : A) = 0 := LinearMap.mem_ker.mp (s e).property
    simpa only [map_add, map_smul, hz, smul_zero, add_zero] using hpx

end OMA.S_mo_8865

open OMA.S_mo_8865 in
theorem OMA.solution : type_of% @OMA.S_mo_8865.main := by
  intro R _ hR I E _ _ j hj M _ _ p hp
  let i := j.compLeft I
  have hi : Function.Injective i :=
    fun _ _ h ↦ funext fun k ↦ hj.1.1 (congrFun h k)
  have hN : Module.Injective R (PushoutModule i p) :=
    quotient_injective hR (product_baer hj) _ (Submodule.mkQ_surjective _)
  have hiff := pushout_criterion hi p hp hN
  exact ⟨hiff, fun hEss hK ↦ hiff.mpr
    (criterion_of_injective_ker hEss (Module.Baer.of_injective hK))⟩
