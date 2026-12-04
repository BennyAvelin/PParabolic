/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- Dominated Lp convergence along all positive real parameters. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dominated_Lp_nhdsWithin_positive
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ⊤)
    (f : ℝ → α → E) (g h : α → E)
    (hf : ∀ δ : ℝ, 0 < δ → AEStronglyMeasurable (f δ) μ)
    (hg : MemLp g p μ) (hh : MemLp h p μ)
    (hbound : ∀ δ : ℝ, 0 < δ → ∀ᵐ x ∂μ, ‖f δ x‖ ≤ ‖h x‖)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun δ => f δ x) (nhdsWithin 0 (Ioi 0)) (𝓝 (g x))) :
    Tendsto (fun δ : ℝ => eLpNorm (fun x => f δ x - g x) p μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro seq hseq
  have hpos : ∀ᶠ n in atTop, 0 < seq n := hseq.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hpos
  have hshift : Tendsto (fun n : ℕ => seq (n+N)) atTop (nhdsWithin 0 (Ioi 0)) :=
    hseq.comp (tendsto_add_atTop_nat N)
  have hpos' (n : ℕ) : 0 < seq (n+N) := hN (n+N) (Nat.le_add_left N n)
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => f (seq (n+N)) x) atTop (𝓝 (g x)) :=
    hfg.mono fun _ hx => hx.comp hshift
  have hlim := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    hp0 hpTop (fun n => hf (seq (n+N)) (hpos' n)) hg hh
    (fun n => hbound (seq (n+N)) (hpos' n)) hpoint
  apply (tendsto_add_atTop_iff_nat N).1
  exact hlim

end Wiener.Resolutivity.Dirichlet
end
