import OMAStatements.S_mo_291032
import Mathlib

open MeasureTheory Filter Topology OMA.S_mo_291032

theorem OMA.solution : type_of% @OMA.S_mo_291032.main := by
  intro X _ μ H _ _ _ _ _ _ F
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℂ (Lp H 2 μ),
      ∀ f : Lp H 2 μ, f ∈ S ↔ ∀ᵐ x ∂μ, F.P x (f x) = f x :=
    ⟨{ carrier := {f | ∀ᵐ x ∂μ, F.P x (f x) = f x}
       zero_mem' := by
         show ∀ᵐ x ∂μ, F.P x ((0 : Lp H 2 μ) x) = (0 : Lp H 2 μ) x
         filter_upwards [Lp.coeFn_zero H 2 μ] with x hx
         rw [hx]
         simp
       add_mem' := by
         intro f g hf hg
         show ∀ᵐ x ∂μ, F.P x ((f + g) x) = (f + g) x
         filter_upwards [Lp.coeFn_add f g, hf, hg] with x hx hfx hgx
         rw [hx, Pi.add_apply, map_add, hfx, hgx]
       smul_mem' := by
         intro c f hf
         show ∀ᵐ x ∂μ, F.P x ((c • f) x) = (c • f) x
         filter_upwards [Lp.coeFn_smul c f, hf] with x hx hfx
         rw [hx, Pi.smul_apply, map_smul, hfx] }, fun f => Iff.rfl⟩
  refine ⟨S, ?_, hS, ?_⟩
  · apply IsSeqClosed.isClosed
    intro u f hu huf
    obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp huf).exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂μ, ∀ n, F.P x (u n x) = u n x :=
      ae_all_iff.2 (fun n => (hS (u n)).1 (hu n))
    refine (hS f).2 ?_
    filter_upwards [hns, hall] with x hx hax
    have h1 : Tendsto (fun i => F.P x (u (ns i) x)) atTop (𝓝 (F.P x (f x))) :=
      ((F.P x).continuous.tendsto _).comp hx
    have h2 : (fun i => F.P x (u (ns i) x)) = fun i => u (ns i) x :=
      funext fun i => hax (ns i)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hx
  · intro f g
    rw [Submodule.coe_inner, MeasureTheory.L2.inner_def]
