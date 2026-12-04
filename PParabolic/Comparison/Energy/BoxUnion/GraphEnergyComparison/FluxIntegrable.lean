/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
public import PParabolic.Equation.Operator.Euler.FluxPairing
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

/-- A C¹ spatial flux paired with a compact smooth joint test is integrable. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_c1_flux_compact_test_integrable {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) :
    Integrable (fun y : PParabolic.Space n × ℝ => inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y)) ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) := by
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))
  let V := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
  have hG : Continuous G := (PParabolic.HilbertVec.ofVecL n).continuous.comp
    (continuous_pi fun i => ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp continuous_fst)
  have hV : Continuous V := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
    (hψ.of_le (by norm_num))
  have hcV : HasCompactSupport V := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hc
  have hcH : HasCompactSupport (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y)) (V y)) := by
    apply HasCompactSupport.intro hcV.isCompact
    intro y hy
    have hv : V y = 0 := image_eq_zero_of_notMem_tsupport hy
    rw [hv,inner_zero_right]
  have hI : Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y)) (V y)) volume :=
    (((PParabolic.Equation.Internal.continuous_pFlux p).comp hG).inner hV).integrable_of_hasCompactSupport hcH
  apply hI.mono_measure
  rw [Measure.volume_eq_prod]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl
end Wiener.Resolutivity.Dirichlet
end
