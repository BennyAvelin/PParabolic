/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyAction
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
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_action_tendsto {n : ℕ} (p : PParabolic.Exponent)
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
    Tendsto (fun ε : ℝ => ∫ y in E,
      -(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ y in E, -max (uraw y-k) 0 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        (if k < uraw y then inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) else 0))) := by
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict (PParabolic.spaceTimeCylinder D a b)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure (volume.restrict (D ×ˢ Ioo a b))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    infer_instance
  have hvmeas : AEStronglyMeasurable (fun z => uraw z-k) μ := hsolution.1.1.sub aestronglyMeasurable_const
  have hvbound : ∀ᵐ z ∂μ, ‖uraw z-k‖ ≤ |M|+|k| := by
    filter_upwards [hM] with z hz
    calc
      ‖uraw z-k‖ ≤ ‖uraw z‖+‖k‖ := norm_sub_le _ _
      _ ≤ |M|+|k| := by simpa only [Real.norm_eq_abs] using add_le_add (hz.trans (le_abs_self M)) (le_refl |k|)
  have hv : Integrable (fun z => uraw z-k) μ :=
    (MemLp.of_bound hvmeas (|M|+|k|) hvbound : MemLp (fun z => uraw z-k) 1 μ).integrable le_rfl
  have hg : MemLp G p.q μ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_gradient_memLp_of_graph p hD hDb F u hu uraw G hG hGident
  have hφgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) p.q μ := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1
      (φ.property.1.of_le (by norm_num)) φ.property.2.1 p.q volume
    exact h.mono_measure Measure.restrict_le_self
  have hb : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hg hφgrad
  have hcont : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    (φ.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) := φ.property.2.1.fderiv_apply ℝ (0,1)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hcont
  simpa only [sub_pos] using PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_action_integral_tendsto μ (fun z => uraw z-k)
    (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z))
    (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) hv hb hcont.aestronglyMeasurable C hC
end Wiener.Resolutivity.Dirichlet
