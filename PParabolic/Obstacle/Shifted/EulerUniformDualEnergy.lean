/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerEnergyCore
import PParabolic.Obstacle.Shifted.EulerUniformGraphEnergy
import PParabolic.Existence.Rothe.Variational.AffineInterpolantBudget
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformDualEnergyGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformDualEnergyGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformDualEnergyDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformDualEnergyDualNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

/-- Uniform same-witness primal and dual energy budgets. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformControlledDualEnergy (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧ ∀ {n : ℕ} (_hn : 1 ≤ n)
      (center : PParabolic.Space n) (radius A Delta H QH : ℝ) (_hA : 0 ≤ A) (_hDelta : 0 ≤ Delta) (_hH : 0 ≤ H),
    ∃ K B C D E F : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F ∧
      ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius → (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A ∧ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y‖ ≤ H) →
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
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
        MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
        MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val =
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          D * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          E * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          (2 : ℝ) ^ p.conjugate *
            ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F *
              (d.T + C * ((d.T * (B + K)) / (cp / 2) +
                d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)))) ∧
        (∀ t : Set.Ioc (0 : ℝ) d.T,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u t =
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDualDifference d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t)) := by
  have hbase := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformControlledGraphEnergy p
  obtain ⟨cp, Cp, hcp, hCp, hbase⟩ := hbase
  refine ⟨cp, Cp, hcp, hCp, ?_⟩
  intro n hn center radius A Delta H QH hA hDelta hH
  have henergy0 := hbase hn center radius A Delta QH hA hDelta
  obtain ⟨K, B, C, hK, hB, hC, henergy⟩ := henergy0
  have hdp0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformPAtBarIntegralGrowth p center radius A Delta H hA hDelta hH
  obtain ⟨D, hD, hdg⟩ := hdp0
  have hbp0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformBAtBarIntegralGrowth p center radius A Delta H hA hDelta hH
  obtain ⟨E, hE, hbg⟩ := hbp0
  have hdd0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformDStepIntegralGrowth p center radius A Delta H hA hDelta hH
  obtain ⟨F, hF, hdd⟩ := hdd0
  refine ⟨K, B, C, D, E, F, hK, hB, hC, hD, hE, hF, ?_⟩
  intro d hc hr hdel hprod hload epsilon hp N hN
  have ha : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A := hprod.mono fun _ h => h.1
  have hseq := henergy d hc hr hdel ha hload epsilon hp N hN
  obtain ⟨u, hu0, hstep, hcell, hknots, hjump, hgrad, hgraph⟩ := hseq
  refine ⟨u, hu0, hstep, hcell, hknots, hjump, hgrad, hgraph,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarGraphMemLp d N hN u,
    PParabolic.Existence.Internal.Evolution.memLp_affineProfile d.T_pos hN u p.q,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHatPath_eq_graphAffine d N hN u, ?_⟩
  have hbar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarGraphIntegral d N hN u
  have hbarbound : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    rw [hbar]
    exact hgraph
  have hsum : d.T + (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      d.T + C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    linarith only [hbarbound]
  have hdd' := hdd d hc hr hdel hprod epsilon hp N hN u hstep
  have h2 : 0 ≤ (2 : ℝ) ^ p.conjugate := Real.rpow_nonneg (by norm_num) _
  have hbound := mul_le_mul_of_nonneg_left hsum hF
  have hqsum : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
      F * (d.T + (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ≤
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
      F * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) := by
    linarith only [hbound]
  have hderiv := hdd'.trans (mul_le_mul_of_nonneg_left hqsum h2)
  refine ⟨(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGraphAffineBoundByRightKnots d N hN u hu0).trans hgraph,
    (hdg d hc hr hdel hprod epsilon hp N hN u).trans (mul_le_mul_of_nonneg_left hsum hD),
    (hbg d hc hr hdel hprod epsilon hp N hN u).trans (mul_le_mul_of_nonneg_left hsum hE), hderiv, ?_⟩
  intro t
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDerivativeIdentity d epsilon hp N hN u hstep t

end Wiener.Resolutivity.Obstacle
end
