/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Density.Nonnegative
public import PParabolic.Analysis.SmoothApproximation.UniformConvolution
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Weak.Density
namespace Wiener

theorem _root_.PParabolic.Equation.Internal.tendstoUniformlyOn_jointSmooth_of_continuousOn
    {n : ℕ} {q : ℝ≥0∞} {U K : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f q volume)
    (hfc : ContinuousOn f U)
    {r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius}
    (hr : Tendsto (fun k => (r k).val) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun k z => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (r k) f z) f atTop K := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fc : PParabolic.Space (n + 1) → ℝ := fun y => f (e.symm y)
  let Uc : Set (PParabolic.Space (n + 1)) := e '' U
  let Kc : Set (PParabolic.Space (n + 1)) := e '' K
  have hUc : IsOpen Uc := e.toHomeomorph.isOpenMap U hU
  have hKc : IsCompact Kc := hK.image e.continuous
  have hKcU : Kc ⊆ Uc := Set.image_mono hKU
  have hmap : MapsTo e.symm Uc U := by
    rintro y ⟨x, hx, hxy⟩
    have heq : e.symm y = x := by
      apply e.injective
      simpa [e] using hxy.symm
    simpa [heq] using hx
  have hfccont : ContinuousOn fc Uc := by
    exact hfc.comp e.symm.continuousOn hmap
  have hfcoord : MemLp fc q volume := by
    simpa only [fc, e] using PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hconv := PParabolic.Analysis.Internal.tendstoUniformlyOn_smooth_of_continuousOn hfcoord hUc hKc hKcU hfccont hr
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  filter_upwards [hconv ε hε] with k hk
  intro z hz
  have hze : e z ∈ Kc := ⟨z, hz, rfl⟩
  have hpoint := hk (e z) hze
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth, PParabolic.Analysis.Internal.SpatialLpMollification.smooth, fc, e,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using hpoint

end Wiener
end
