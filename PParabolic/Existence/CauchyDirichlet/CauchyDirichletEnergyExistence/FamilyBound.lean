/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Supporting estimates for the Dirichlet evolution energy bound. -/
module
import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSupport
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.DerivativeWeak
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.AffineWeak
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointAdapter
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.FamilyScaled
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakLimits
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakPayload
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Endpoint
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Unique
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.SourceBound
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.UniqueSource
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Integrable
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
open MeasureTheory Filter Set Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundGraphAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundExponentLower (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundDualLower (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundTimeGraphAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedAddCommGroup (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) ⟨p.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundTimeGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedSpace ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) ℝ inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundTimeDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedAddCommGroup (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundDualAdd p hD) ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundTimeDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedSpace ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD)) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundDualAdd p hD) ℝ inferInstance
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyBoundDualSpace p hD) ⟨p.dual.q_one_lt.le⟩

private theorem dd12_family_knot_bound {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (he : (∀ N, knots N 0 = 0) ∧ ∀ (N : ℕ) (k : Fin (N + 1)) (v : PParabolic.MixedGraph p hD),
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.succ - knots N k.castSucc))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots N k.succ) v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) : ∃ C : ℝ, ∀ N k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k)‖ ≤ C := by
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_family_knot_bound hn p hD hDb hab F knots
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_family_source_scaled hn p hD hDb hab F knots he)

end Wiener.Resolutivity.Dirichlet
end
