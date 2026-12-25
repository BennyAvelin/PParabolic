/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
namespace Wiener
end Wiener

public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener

/-- Literal C1 composition is continuous on the actual scalar Lq classes. -/
theorem _root_.PParabolic.Comparison.Internal.continuous_scalar_composition_class {alpha : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    (A : ℝ) (hA : ∀ s, |deriv F s| ≤ A) :
    Continuous (fun z : Lp ℝ q mu =>
      (PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound (Lp.memLp z) hF hF0 hA).toLp (fun x => F (z x))) := by
  have hc := (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hF hA).continuous_compLp (p := q) (μ := mu) hF0
  apply hc.congr
  intro z
  apply Lp.ext
  exact ((PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hF hA).coeFn_compLp hF0 z).trans
    (PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound (Lp.memLp z) hF hF0 hA).coeFn_toLp.symm

/-- The literal derivative multiplier is jointly continuous in its two actual Lp inputs. -/
theorem _root_.PParabolic.Comparison.Internal.continuous_derivative_multiplier_class {alpha X : Type*} [MeasurableSpace alpha]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (mu : Measure alpha) (p : PParabolic.Exponent)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (A : ℝ) (hA : ∀ s, |deriv F s| ≤ A) :
    Continuous (fun z : Lp ℝ p.q mu × Lp X p.q mu =>
      (PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound (Lp.aestronglyMeasurable z.1) (Lp.memLp z.2) hF hA).toLp
        (fun x => deriv F (z.1 x) • z.2 x)) := by
  apply continuous_iff_seqContinuous.mpr
  intro zs z hseq
  have hv := continuous_fst.tendsto z |>.comp hseq
  have hg := continuous_snd.tendsto z |>.comp hseq
  have hraw := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p
    (fun k => Lp.aestronglyMeasurable (zs k).1) (Lp.aestronglyMeasurable z.1)
    (fun k => Lp.memLp (zs k).2) (Lp.memLp z.2)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hv)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hg) hF hA
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  apply hraw.congr
  intro k
  exact eLpNorm_congr_ae
    ((PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound (Lp.aestronglyMeasurable (zs k).1) (Lp.memLp (zs k).2) hF hA).coeFn_toLp.sub
      (PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound (Lp.aestronglyMeasurable z.1) (Lp.memLp z.2) hF hA).coeFn_toLp).symm
end Wiener
