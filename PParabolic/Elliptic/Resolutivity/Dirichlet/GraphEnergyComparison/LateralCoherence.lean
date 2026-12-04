/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.LateralEnergy
public import PParabolic.Equation.Weak.OpenDomain
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- The fixed lateral barrier has its original smooth spatial gradient as a
coherent gradient on every open space-time domain. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_coherent_gradient {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (B : PParabolic.Space n → ℝ)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (c ε A L t₀ : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω
      (fun y => c+ε+A*B y.1+L*|y.2-t₀|)
      (fun y => A • PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ B y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
  constructor
  · apply Continuous.aestronglyMeasurable
    have hf : Continuous (fun y : PParabolic.Space n × ℝ => y.1) := continuous_fst
    have hgrad : Continuous (fun y : PParabolic.Space n × ℝ =>
        PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ B y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))) :=
      (PParabolic.HilbertVec.ofVecL n).continuous.comp
        (continuous_pi fun i : Fin n => ((hB.continuous_fderiv (by simp)).clm_apply continuous_const).comp hf)
    exact (continuous_const : Continuous (fun _ : PParabolic.Space n × ℝ => A)).smul hgrad
  · intro V hV s T hst hc _hsub
    have hb : Bornology.IsBounded V := PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hst hc
    let b : PParabolic.FunctionSpaces.W1pFunction V p.q := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p hV hb B (hB.of_le (by norm_num))
    have he := PParabolic.Elliptic.Internal.Comparison.source_lateral_barrier_energy p hV hb b (c+ε) A L t₀ s T
    simpa [b, PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p, add_assoc] using he
end Wiener.Resolutivity.Dirichlet
end
