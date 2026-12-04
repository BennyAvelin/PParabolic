/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellSolver
public import PParabolic.Existence.Rothe.EulerCellPairing
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The Sobolev gradient bound and complete abstract Euler-cell clause. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellOperatorT10GraphNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellOperatorT10GraphNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellOperatorT10DualNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellOperatorT10DualNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- The graph norm of the zero-trace component is controlled by the norm of its
spatial gradient. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_sobolev_gradient_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ A : ℝ, 0 < A ∧ ∀ v : d.V,
      ‖v.val.fst‖ ≤ A * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ := by
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt d.dimension_pos)⟩
  have hselected :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : PParabolic.FunctionSpaces.ZeroTraceClass p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius),
        ‖w‖ ≤ C * ‖w.val.snd‖ :=
    PParabolic.FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)
  obtain ⟨C, hC, hbound⟩ := hselected
  refine ⟨C + 1, by linarith, ?_⟩
  intro v
  have hv := hbound v.val.fst
  have heq : PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v = v.val.fst.val.snd := PParabolic.Existence.Internal.Existence.Rothe.gradientMap_apply d v
  rw [heq]
  calc
    _ ≤ C * ‖v.val.fst.val.snd‖ := hv
    _ ≤ (C + 1) * ‖v.val.fst.val.snd‖ := by
      have hh : 0 ≤ ‖v.val.fst.val.snd‖ := norm_nonneg _
      nlinarith only [hh]

private theorem eulerCellAverage_pairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v w : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k w =
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
        ∫ t, (∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
          ∂((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)) := by
  let μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
  have hB : Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) μ :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerB_integrable d epsilon he v).mono_measure Measure.restrict_le_self
  have happly := PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_apply d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k hB w
  rw [happly]
  have hrep : ∀ᵐ t ∂μ,
      PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t w =
        ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
    have hrep' : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t w =
          ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
      filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerB_aePairing d epsilon he v] with t ht
      exact (ht w).2
    exact ae_restrict_of_ae (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) hrep'
  rw [integral_congr_ae hrep]

/-- All averaged cell properties needed by the Euler construction, with the
coercivity constant supplied by the uniform cell lower bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_cell_clause {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon)
        (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        Continuous (fun v : d.V =>
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k) ∧
        (∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V, ‖v‖ ≤ R →
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k‖ ≤ M) ∧
        (∀ v w : d.V, 0 ≤
          (PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k -
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w) k) (v-w)) ∧
        (∀ v w : d.V,
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k w =
            (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
              ∫ t, (∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x
                ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
                ∂((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))) ∧
        (∀ v : d.V,
          (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
              ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 +
            d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val -
              C * (1 + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ≤
          ((PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k) v) ∧
        (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : d.V, R ≤ ‖v‖ →
          M ≤ (((PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k) v) / ‖v‖) ∧
        (∀ g : PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius), ∃ u : d.V,
          (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u - g) +
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he u) k =
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) := by
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_cell_coercive_lower_uniform d
  refine ⟨C, hC, ?_⟩
  intro epsilon he N hN k
  refine ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_continuous_actual d epsilon he N hN k,
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_bounded d epsilon he N hN k,
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_monotone d epsilon he N hN k,
    ?_, ?_, ?_, PParabolic.Existence.Internal.Existence.Rothe.euler_exists_cell d epsilon he N hN k⟩
  · intro v w
    exact Wiener.Existence.Rothe.eulerCellAverage_pairing d epsilon he N hN k v w
  · intro v
    rw [PParabolic.Existence.Internal.Existence.Rothe.euler_cell_operator_pairing d epsilon he N hN k v]
    exact hbound epsilon he N hN k v
  · intro M
    have hselected := PParabolic.Existence.Internal.Existence.Rothe.euler_cell_coercive d epsilon he N hN k M
    rcases hselected with ⟨R, hR, hco⟩
    refine ⟨R, hR, ?_⟩
    intro v hv
    rw [PParabolic.Existence.Internal.Existence.Rothe.euler_cell_operator_pairing d epsilon he N hN k v]
    exact hco v hv

end Wiener.Existence.Rothe
end
