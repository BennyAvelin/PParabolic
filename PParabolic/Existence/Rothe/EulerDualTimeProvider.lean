/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerBarDualBound
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Bundled growth providers for the abstract Euler dual budget. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualProvidersT15GraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualProvidersT15GraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

set_option maxHeartbeats 10000000 in
/-- The three integral growth bounds needed by the abstract Euler dual budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualIntegralProviders {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∃ D E F : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F ∧
      (∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
        (u : Fin (N+1) → d.V),
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        D * (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
      (∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
        (u : Fin (N+1) → d.V),
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        E * (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
      (∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
        (u : Fin (N+1) → d.V),
        (∀ k : Fin N,
          PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
                d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        (2 : ℝ) ^ p.conjugate *
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F *
            (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))) := by
  obtain ⟨D, hD, hP⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformPAtBarIntegralGrowth d
  obtain ⟨E, hE, hB⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarIntegralGrowth d
  obtain ⟨F, hF, hStep⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformDStepIntegralGrowth d
  exact ⟨D, E, F, hD, hE, hF, hP, hB, hStep⟩

end Wiener.Existence.Rothe
end
