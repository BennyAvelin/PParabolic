/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellProperties
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The common-time clause and complete averaged Euler-cell operator package. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellOperatorT43GraphNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellOperatorT43GraphNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellOperatorT43DualNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ d.V ℝ
    (inferInstance : NormedAddCommGroup d.V) inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellOperatorT43DualNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ d.V ℝ
    (inferInstance : SeminormedAddCommGroup d.V)
    inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-! Proposition-level aliases allow these theorem providers to be assembled in
the complete operator package below. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellClauseStatement {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Prop :=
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
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonClauseStatement {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) : Prop :=
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∃ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
      (∀ v w : d.V,
        Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t)
          (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v w =
          ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v w t x
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      Continuous (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht) ∧
      (∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V,
        ‖v‖ ≤ R → ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤ M) ∧
      (∀ v w : d.V, 0 ≤
        (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v -
          PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht w) (v-w)) ∧
      (∀ (vs : ℕ → d.V) (v : d.V),
        Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (vs j)) atTop
          (𝓝 (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)) →
        Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht (vs j)) atTop
          (𝓝 (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v)))

/-- On almost every time slice, the common-time Euler operator has an
integrable pairing representation, continuity and boundedness on graph balls,
monotonicity, and the flux continuity needed for the cell argument. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_common_clause {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonClauseStatement d epsilon he := by
  obtain ⟨K, hK, hgrowth⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_uniform_growth d epsilon he
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d, hgrowth] with t ht hgrowth_t
  refine ⟨ht, PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_apply d epsilon he t ht, ?_, ?_, ?_, ?_⟩
  · exact PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_continuous d epsilon he t ht
  · intro R hR
    refine ⟨K * (1 + R ^ (p.val - 1)), by positivity, ?_⟩
    intro v hv
    have hp := Real.rpow_le_rpow (norm_nonneg v) hv
      (sub_nonneg.mpr p.one_lt.le)
    exact (hgrowth_t ht v).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) hK)
  · intro v w
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_monotone d epsilon he t ht v w
  · intro vs v hgrad
    obtain ⟨F, hF, hFspec⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_flux_gradient_factorization d t ht
    have hf := (hF.tendsto (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)).comp hgrad
    simpa only [Function.comp_def, ← hFspec] using hf

/-- The fixed-operator Euler construction has its time representatives,
common-time clause, graph bounds, averaged-cell properties, and successor-scheme
existence, all unconditionally from `EvolutionData`. The cell properties are
collected in `euler_cell_clause` and the time-slice properties in
`euler_common_clause`. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_cell_operator {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellClauseStatement d ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon),
        (∀ v : d.V,
          Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) (PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
        (∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
            PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v = PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t) ∧
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonClauseStatement d epsilon he ∧
        (Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ d.V) ∧
          Nonempty (TopologicalSpace.SeparableSpace d.V)) ∧
        (∃ A : ℝ, 0 < A ∧ ∀ v : d.V,
          ‖v.val.fst‖ ≤ A * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖) ∧
        (∃ A : ℝ, 0 < A ∧ ∀ v : d.V,
          ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ +
            ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ∧
        (∀ (N : ℕ) (hN : 1 ≤ N),
          ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧ ∀ k : Fin N,
            PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
              PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
                  (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) := by
  refine ⟨PParabolic.Existence.Internal.Existence.Rothe.euler_cell_clause d, ?_⟩
  intro epsilon he
  exact ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerB_integrable d epsilon he,
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_eq_operator_ae d epsilon he,
    PParabolic.Existence.Internal.Existence.Rothe.euler_common_clause d epsilon he,
    PParabolic.Existence.Internal.Existence.Rothe.euler_graph_reflexive_separable d,
    PParabolic.Existence.Internal.Existence.Rothe.euler_sobolev_gradient_bound d,
    PParabolic.Existence.Internal.Existence.Rothe.euler_graph_gradient_bound d,
    PParabolic.Existence.Internal.Existence.Rothe.euler_exists_scheme d epsilon he⟩

end Wiener.Existence.Rothe
end
