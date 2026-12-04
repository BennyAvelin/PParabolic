/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Supporting estimates for the Dirichlet evolution energy bound. -/
module
import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSupport
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.DerivativeWeak
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.AffineWeak
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointAdapter
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.FamilyScaled
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakLimits
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakPayload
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

local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistGraphAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistExponentLower (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistDualLower (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistTimeGraphAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedAddCommGroup (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) ⟨p.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistTimeGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedSpace ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) ℝ inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistTimeDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedAddCommGroup (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistDualAdd p hD) ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistTimeDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedSpace ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD)) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistDualAdd p hD) ℝ inferInstance
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamilyDistDualSpace p hD) ⟨p.dual.q_one_lt.le⟩

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_family_distributional {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (he : (∀ N, knots N 0 = 0) ∧ ∀ (N : ℕ) (k : Fin (N + 1)) (v : PParabolic.MixedGraph p hD),
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.succ - knots N k.castSucc))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots N k.succ) v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) :
    let S := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_weak_payload hn p hD hDb hab F knots he.1 he.2)
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (S.2.2.2.2.2.2.2.2.1) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((S.2.2.2.2.2.2.1) t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  intro S
  have hSpec := Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_weak_payload hn p hD hDb hab F knots he.1 he.2)
  intro v φ hφ hc hs
  have hh := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v φ hφ hc hs
  linarith only [hh]

end Wiener.Resolutivity.Dirichlet
end
