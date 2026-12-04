/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerEnergyCore
import PParabolic.Obstacle.Shifted.EulerUniformGraphPower
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGraphEnergyGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGraphEnergyGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGraphEnergyDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGraphEnergyDualNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformControlledGraphEnergy (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧ ∀ {n : ℕ} (_hn : 1 ≤ n)
      (center : PParabolic.Space n) (radius A Delta QH : ℝ) (_hA : 0 ≤ A) (_hDelta : 0 ≤ Delta),
    ∃ K B C : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius → (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A) →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, |d.q y| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤ QH) →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
      ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧
      (∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
      (∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
        (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k) ∧
      (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) ∧
      (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
        C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
  have hbase := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformControlledEnergy p
  obtain ⟨cp, Cp, hcp, hCp, hbase⟩ := hbase
  refine ⟨cp, Cp, hcp, hCp, ?_⟩
  intro n hn center radius A Delta QH hA hDelta
  have he0 := hbase hn center radius A Delta QH hA hDelta
  obtain ⟨K, B, hK, hB, he⟩ := he0
  have hg0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGraphPowerControl hn p center radius
  obtain ⟨C, hC, hg⟩ := hg0
  refine ⟨K, B, C, hK, hB, hC, ?_⟩
  intro d hc hr hdel ha hprod epsilon hp N hN
  have hu0 := he d hc hr hdel ha hprod epsilon hp N hN
  obtain ⟨u, hu, hstep, hcell, hknot, hjump, hgrad⟩ := hu0
  refine ⟨u, hu, hstep, hcell, hknot, hjump, hgrad, ?_⟩
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGraphWeightedBudget d C cp (d.T * (B + K)) hC hcp N hN u (hg d hc hr) hknot hgrad

end Wiener.Resolutivity.Obstacle
end
