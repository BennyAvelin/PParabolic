/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceTimePairing
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PairingLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PhysicalTestPairing
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set Wiener Evolution
open scoped ENNReal Topology
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_time_test_tendsto {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hU : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k)
      (R.solution g data (aseq.fields k) (δs k))) atTop (𝓝 (F.limit g data a).U))
    (hAgreement : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g (F.limit g data a).u (F.limit g data a).U)
    (φ : PParabolic.Analysis.smoothTestSubmodule g.Q) :
    Tendsto (fun k => ∫ y,
      (R.solution g data (aseq.fields k) (δs k)).maps.P
        (R.solution g data (aseq.fields k) (δs k)).lim.u y *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂g.μ) atTop
      (𝓝 (∫ y, F.valueMap g (F.limit g data a).u y *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂g.μ)) := by
  let z := fun k => R.solution g data (aseq.fields k) (δs k)
  let Ua := fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k) (z k)
  let w := F.limit g data a
  have hx := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_test_value_path g φ
  let Q : ℝ → PParabolic.FunctionSpaces.ValueLp g.D := Classical.choose hx
  have hQc : ContDiff ℝ 1 Q := (Classical.choose_spec hx).1
  have hQd : ∀ t, ((deriv Q t : PParabolic.FunctionSpaces.ValueLp g.D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure g.D]
      fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t) :=
    (Classical.choose_spec hx).2.2.1
  have hOrig := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_time_product_identity p g (F.valueMap g) (F.valueSections g)
    w.u w.U hAgreement φ Q hQd
  have hTime := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_time_derivative_pair_tendsto g Q hQc Ua w.U hU
  have he : (fun k => ∫ y,
      (z k).maps.P (z k).lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂g.μ) =
      (fun k => ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, inner ℝ (deriv Q τ.val) ((Ua k).interior τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T) := by
    apply funext
    intro k
    exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_physical_time_product_identity g data (aseq.fields k) (δs k) (z k)
      φ Q hQd).2
  exact Eq.mpr (congrArg₂ (fun (f : ℕ → ℝ) (x : ℝ) => Tendsto f atTop (𝓝 x))
    he hOrig.2) hTime

end Wiener.Resolutivity.Obstacle
end
