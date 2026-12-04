/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerUniformGraphEnergy
public import PParabolic.Existence.Rothe.EulerDualTimeProvider
public import PParabolic.Existence.Rothe.EulerEnergyCoreInterpolation
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Uniform primal and dual estimates for the actual abstract Euler family. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
open scoped Wiener.Existence.Rothe
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformDualEnergyGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformDualEnergyGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformDualEnergyDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformDualEnergyDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

set_option maxHeartbeats 10000000 in
/-- Uniform primal and dual energy bounds for the actual Euler schemes of one
evolution record. The graph and dual constants work for every penalty parameter
and time mesh. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformControlledDualEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ cp Cp C K B D E F : ℝ, cp = d.c ∧ Cp = d.C ∧
      0 < cp ∧ 0 < Cp ∧ 0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        ∃ s : PParabolic.Existence.Internal.Existence.Rothe.EulerBudgetedScheme d epsilon he N hN K B,
        (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖s.u k.succ‖ ^ p.val) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
        MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
          PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN s.u t.val) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
        MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN s.u
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN s.u t.val =
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN s.u
                (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN s.u
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN s.u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          D * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN s.u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          E * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN s.u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          (2 : ℝ) ^ p.conjugate *
            ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
              F * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
                d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)))) ∧
        (∀ t : Set.Ioc (0 : ℝ) d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN s.u t =
            PParabolic.Existence.Internal.Existence.Rothe.eulerDualDifference d
              (PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
                  d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) t)
              (PParabolic.Existence.Internal.Existence.Rothe.eulerBSource d epsilon he N hN s.u t)) := by
  obtain ⟨cp, Cp, C, K, B, hcp, hCp, hcp_pos, hCp_pos, hC, hK, hB,
    hfamily⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformControlledGraphEnergy d
  obtain ⟨D, E, F, hD, hE, hF, hP, hBeta, hDStep⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerDualIntegralProviders d
  refine ⟨cp, Cp, C, K, B, D, E, F, hcp, hCp, hcp_pos, hCp_pos,
    hC, hK, hB, hD, hE, hF, ?_⟩
  intro epsilon he N hN
  obtain ⟨s, hgraph⟩ := hfamily epsilon he N hN
  have hbar := PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarGraphIntegral d N hN s.u
  have hbarbound :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN s.u t.val‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        C * ((d.T * (B + K)) / (cp / 2) +
          d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    rw [hbar]
    exact hgraph
  have hsum : d.T +
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN s.u t.val‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      d.T + C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    linarith only [hbarbound]
  have hDbar := hP epsilon he N hN s.u
  have hEbar := hBeta epsilon he N hN s.u
  have hFbar := hDStep epsilon he N hN s.u s.step
  have hFmul := mul_le_mul_of_nonneg_left hsum hF
  have hqsum :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        F * (d.T +
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN s.u t.val‖ ^ p.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ≤
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        F * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
          d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) := by
    linarith only [hFmul]
  have htwo : 0 ≤ (2 : ℝ) ^ p.conjugate :=
    Real.rpow_nonneg (by norm_num) _
  have hDStep' := hFbar.trans (mul_le_mul_of_nonneg_left hqsum htwo)
  refine ⟨s, hgraph, PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarGraphMemLp d N hN s.u,
    PParabolic.Existence.Internal.Evolution.memLp_affineProfile d.T_pos hN s.u p.q,
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine d N hN s.u, ?_, ?_, ?_, hDStep', ?_⟩
  · exact (PParabolic.Existence.Internal.Existence.Rothe.eulerGraphAffineBoundByRightKnots d N hN s.u s.initial).trans hgraph
  · exact hDbar.trans (mul_le_mul_of_nonneg_left hsum hD)
  · exact hEbar.trans (mul_le_mul_of_nonneg_left hsum hE)
  · intro t
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerDerivativeIdentity d epsilon he N hN s.u s.step t

end Wiener.Existence.Rothe
end
