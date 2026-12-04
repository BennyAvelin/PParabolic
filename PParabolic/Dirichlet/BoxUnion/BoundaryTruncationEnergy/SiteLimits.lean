/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyLimits
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceGradientLp
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Equation.Operator.Euler.FluxPairing
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Assuming `hu` gives graph integrability, `hsolution` and `hG` give the weak solution and
coherent gradient, `hGident` identifies the gradient with the graph and lifting, and `hM` bounds
the solution, the entropy primitive and flux errors tend to zero in `L¹` as the smoothing
parameter tends to zero. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_L1_limits {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) uraw G)
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a b), |uraw z| ≤ M)
    (k : ℝ) (Q : Set (PParabolic.Space n × ℝ)) (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
    let E := PParabolic.spaceTimeCylinder D a b
    Tendsto (fun ε : ℝ => eLpNorm (fun y =>
      (∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) - max (uraw y-k) 0)
        1 (volume.restrict (tsupport φ.val ∩ E))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ y, |(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)| ≤ |uraw y-k|) ∧
    Tendsto (fun ε : ℝ => eLpNorm (fun y =>
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) -
        (if k < uraw y then inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) else 0))
        1 (volume.restrict (tsupport φ.val ∩ E))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict (tsupport φ.val ∩ PParabolic.spaceTimeCylinder D a b)
  have hμle : μ ≤ volume.restrict (PParabolic.spaceTimeCylinder D a b) :=
    Measure.restrict_mono inter_subset_right le_rfl
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_of_lt ((measure_mono inter_subset_left).trans_lt φ.property.2.1.measure_lt_top))
  have hvmeas : AEStronglyMeasurable (fun z => uraw z-k) μ :=
    (hsolution.1.1.mono_measure hμle).sub aestronglyMeasurable_const
  have hvbound : ∀ᵐ z ∂μ, ‖uraw z-k‖ ≤ |M|+|k| := by
    filter_upwards [ae_mono hμle hM] with z hz
    calc
      ‖uraw z-k‖ ≤ ‖uraw z‖+‖k‖ := norm_sub_le _ _
      _ ≤ |M|+|k| := by simpa only [Real.norm_eq_abs] using add_le_add (hz.trans (le_abs_self M)) (le_refl |k|)
  have hv : Integrable (fun z => uraw z-k) μ :=
    (MemLp.of_bound hvmeas (|M|+|k|) hvbound : MemLp (fun z => uraw z-k) 1 μ).integrable le_rfl
  have hg : MemLp G p.q μ :=
    (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_gradient_memLp_of_graph p hD hDb F u hu uraw G hG hGident).mono_measure hμle
  have hφ : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) p.q μ := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1
      (φ.property.1.of_le (by norm_num)) φ.property.2.1 p.q volume
    exact h.mono_measure Measure.restrict_le_self
  have hb : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hg hφ
  simpa only [sub_pos] using PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_primitive_flux_L1_limits μ
    (fun z => uraw z-k) (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) hv hb
end Wiener.Resolutivity.Dirichlet
