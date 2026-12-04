/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FSourceTestIntegrability
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.ShiftedMinty
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
private theorem sourceDistribution_adapter {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (φ : PParabolic.Space n × ℝ → ℝ) :
    let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ
    let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
    let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
    let phys := F.limit g data a
    (fun z => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a phys φ z) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) φ := by
  dsimp only
  let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ
  let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
  let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
  let phys := F.limit g data a
  have hf := PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp p a (phys.G phys.u)
  filter_upwards [hf] with z hz
  exact congrArg (fun ξ : PParabolic.HilbertVec n =>
    -F.valueMap g phys.u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
      inner ℝ ξ (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) - data.q z * φ z) hz

private theorem c30_source_inequality {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F)
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) (hφ : ∀ z, 0 ≤ φ.val z) :
    Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) φ.val)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    0 ≤ ∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) φ.val z
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ
  let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
  let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
  have hi := (PParabolic.Perron.Internal.Resolutivity.Argument.source_test_integrability d q a (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a)
    φ.val φ.property.1 φ.property.2.1).2.2
  have hineq := (h30.1 g data a).2.2.2.2.2.2.2.1 φ.val
    φ.property.1 φ.property.2.1 φ.property.2.2 hφ
  refine ⟨hi, ?_⟩
  have heq : (∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) φ.val z
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ z, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a (F.limit g data a) φ.val z ∂g.μ :=
    integral_congr_ae (sourceDistribution_adapter d F q ψ a φ.val).symm
  exact heq ▸ hineq

/-- The inherited supersolution inequality for both actual finite negative corrections. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_finite_inequalities {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) :
    PParabolic.Perron.Internal.Resolutivity.Argument.negativeFiniteInequalityBody d D c W H ns := by
  intro j m φ hφ
  have h₁ := Wiener.Resolutivity.Argument.c30_source_inequality d Cen Cst F h30.1 c.q (c.ψ (ns m))
    (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) φ hφ
  have h₂ := Wiener.Resolutivity.Argument.c30_source_inequality d Cen Cst F h30.1 c.q (c.ψ (ns m))
    (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) φ hφ
  change _ ∧ _ ∧ _ ∧ _
  have hp₁ : (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 =
      PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) := by
    change W c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) = _
    rw [hW]
  have hp₂ : (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 =
      PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) := by
    change W c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) = _
    rw [hW]
  rw [hp₁,hp₂]
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩
end Wiener.Resolutivity.Argument
end
