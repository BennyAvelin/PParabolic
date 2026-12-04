/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Supporting estimates for the Dirichlet evolution energy bound. -/
module
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPaths
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.DerivativeProfile
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakLimits
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointHelper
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

local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakGraphAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakExponentLower (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakDualLower (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakTimeGraphAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedAddCommGroup (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakTimeGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedSpace ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakTimeDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedAddCommGroup (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakDualAdd p hD) ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakTimeDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedSpace ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD)) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakDualAdd p hD) ℝ inferInstance
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakDualSpace p hD) ⟨p.dual.q_one_lt.le⟩

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_derivative_weak {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (dN : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (d : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (σ : ℕ → ℕ)
    (hdN : ∀ m, dN m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m))
    (hweak : ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)), Tendsto (fun j => L (dN (σ j))) atTop (𝓝 (L d))) :
    ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab
        (Nat.succ_pos (σ j)) (knots (σ j)))) atTop (𝓝 (L d)) := by
  intro L
  have heq : ∀ m, dN m = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab
      (Nat.succ_pos m) (knots m) := fun m =>
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_derivative_profile p hD hab m knots (dN m) (hdN m)
  simpa only [heq] using hweak L

end Wiener.Resolutivity.Dirichlet
end
