/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Splicing two fixed solutions in the comparison argument, using the source-cylinder product measure. -/
module
import PParabolic.Analysis.Exponent
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.PairAlgebra
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.FinitePairings
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Obstacle.Shifted.SourceGraphLattice
import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18C15TestXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18C15TestVNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedAddCommGroup (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18C15TestVNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18C15TestSpatialFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18C15TestTimeFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem c18_integrable_of_ae_neg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (hf : Integrable f μ)
    (heq : f =ᵐ[μ] fun x => -g x) : Integrable g μ := by
  apply hf.neg.congr
  filter_upwards [heq] with x hx
  exact (congrArg Neg.neg hx).trans (neg_neg (g x))

private theorem c18_time_pair_neg_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (du : d.XStar) (r : d.X) :
    (fun t => du t ((-r).1 t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun t => -(du t (r.1 t)) := by
  filter_upwards [Lp.coeFn_neg r] with t ht
  exact (congrArg (fun z : d.V => du t z) ht).trans (map_neg (du t) (r.1 t))

private theorem c18_flux_pair_neg_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u r : d.X) :
    (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
      (G (-r) y)) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G r y)) := by
  have hmap : G (-r) = -G r := map_neg G r
  have hcoe : (G (-r) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(G r y) := by
    exact (Lp.ext_iff.mp hmap).trans (Lp.coeFn_neg (G r))
  filter_upwards [hcoe] with y hy
  exact (congrArg (fun z : PParabolic.HilbertVec n => inner ℝ
    (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) z) hy).trans (inner_neg_right _ _)

@[irreducible] private def c18VITest {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) (du : d.XStar) (z : d.X) : Prop :=
  (∫ t, du t (z.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
      (G z y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
    ∫ y, d.q y * P z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

@[irreducible] private def c18TimeTestIntegrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (du : d.XStar) (z : d.X) : Prop :=
  Integrable (fun t => du t (z.1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T)

@[irreducible] private def c18FluxTestIntegrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u z : d.X) : Prop :=
  Integrable (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
    (G z y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

/-- The two variational-inequality test inequalities cancel the common source term. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_add_C15_tests {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 r v1 v2 : d.X) (du1 du2 : d.XStar)
    (htest1 :
      ((∫ t, du1 t ((v1-u1).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y))
          (G (v1-u1) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v1-u1) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (htest2 :
      ((∫ t, du2 t ((v2-u2).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y))
          (G (v2-u2) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v2-u2) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hv1 : v1 = u1-r) (hv2 : v2 = u2+r) :
    ((∫ t, du1 t ((v1-u1).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y))
        (G (v1-u1) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
      ∫ y, d.q y * P (v1-u1) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    ((∫ t, du2 t ((v2-u2).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y))
        (G (v2-u2) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
      ∫ y, d.q y * P (v2-u2) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    ((∫ t, (du1-du2) t (r.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y) -
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y)) (G r y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ 0) := by
  have hs1 : v1-u1 = -r := by rw [hv1]; abel
  have hs2 : v2-u2 = r := by rw [hv2]; abel
  have hvi1a : Wiener.Resolutivity.Obstacle.c18VITest d P G u1 du1 (v1-u1) := by
    unfold Wiener.Resolutivity.Obstacle.c18VITest
    exact htest1
  have hvi2a : Wiener.Resolutivity.Obstacle.c18VITest d P G u2 du2 (v2-u2) := by
    unfold Wiener.Resolutivity.Obstacle.c18VITest
    exact htest2
  have hvi1 : Wiener.Resolutivity.Obstacle.c18VITest d P G u1 du1 (-r) :=
    (congrArg (Wiener.Resolutivity.Obstacle.c18VITest d P G u1 du1) hs1).mp hvi1a
  have hvi2 : Wiener.Resolutivity.Obstacle.c18VITest d P G u2 du2 r :=
    (congrArg (Wiener.Resolutivity.Obstacle.c18VITest d P G u2 du2) hs2).mp hvi2a
  have ht1a : Wiener.Resolutivity.Obstacle.c18TimeTestIntegrable d du1 (v1-u1) := by
    unfold Wiener.Resolutivity.Obstacle.c18TimeTestIntegrable
    exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_finite_pairings d G u1 (v1-u1) du1).1
  have ht2a : Wiener.Resolutivity.Obstacle.c18TimeTestIntegrable d du2 (v2-u2) := by
    unfold Wiener.Resolutivity.Obstacle.c18TimeTestIntegrable
    exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_finite_pairings d G u2 (v2-u2) du2).1
  have hf1a : Wiener.Resolutivity.Obstacle.c18FluxTestIntegrable d G u1 (v1-u1) := by
    unfold Wiener.Resolutivity.Obstacle.c18FluxTestIntegrable
    exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_finite_pairings d G u1 (v1-u1) du1).2
  have hf2a : Wiener.Resolutivity.Obstacle.c18FluxTestIntegrable d G u2 (v2-u2) := by
    unfold Wiener.Resolutivity.Obstacle.c18FluxTestIntegrable
    exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_finite_pairings d G u2 (v2-u2) du2).2
  have ht1n : Wiener.Resolutivity.Obstacle.c18TimeTestIntegrable d du1 (-r) :=
    (congrArg (Wiener.Resolutivity.Obstacle.c18TimeTestIntegrable d du1) hs1).mp ht1a
  have ht2 : Wiener.Resolutivity.Obstacle.c18TimeTestIntegrable d du2 r :=
    (congrArg (Wiener.Resolutivity.Obstacle.c18TimeTestIntegrable d du2) hs2).mp ht2a
  have hf1n : Wiener.Resolutivity.Obstacle.c18FluxTestIntegrable d G u1 (-r) :=
    (congrArg (Wiener.Resolutivity.Obstacle.c18FluxTestIntegrable d G u1) hs1).mp hf1a
  have hf2 : Wiener.Resolutivity.Obstacle.c18FluxTestIntegrable d G u2 r :=
    (congrArg (Wiener.Resolutivity.Obstacle.c18FluxTestIntegrable d G u2) hs2).mp hf2a
  unfold Wiener.Resolutivity.Obstacle.c18VITest at hvi1 hvi2
  unfold Wiener.Resolutivity.Obstacle.c18TimeTestIntegrable at ht1n ht2
  unfold Wiener.Resolutivity.Obstacle.c18FluxTestIntegrable at hf1n hf2
  have ht1 : Integrable (fun t => du1 t (r.1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    Wiener.Resolutivity.Obstacle.c18_integrable_of_ae_neg _ _ _ ht1n (Wiener.Resolutivity.Obstacle.c18_time_pair_neg_ae d du1 r)
  have hf1 : Integrable (fun y => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y)) (G r y))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Wiener.Resolutivity.Obstacle.c18_integrable_of_ae_neg _ _ _ hf1n (Wiener.Resolutivity.Obstacle.c18_flux_pair_neg_ae d G u1 r)
  have hsum := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_add_spliced_variational_inequalities d P G u1 u2 r du1 du2
    hvi1 hvi2 ht1 ht2 hf1 hf2
  exact ⟨htest1, htest2, hsum⟩


end Wiener.Resolutivity.Obstacle
end
